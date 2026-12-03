import ctypes
import gzip
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import urllib.request
from pathlib import Path
from tkinter import filedialog, messagebox

import lz4.block
import pystray
from Crypto.Cipher import AES
from PIL import Image, ImageDraw, ImageEnhance, ImageTk

APP_VERSION = "0.1.6"
GITHUB_REPO = "devdipe/azur-promilia-ru-patcher"
YOSTAR_GAME_CONFIG_URL = "https://api-launcher-jp.yo-star.com/api/launcher/game/config"
YOSTAR_GAME_TAG = "AZUPRO_JP"
YOSTAR_LAUNCHER_VERSION = "1.8.1"
YOSTAR_CONFIG_SIGNATURE_SALT = "DE7108E9B2842FD460F4777702727869"
YOSTAR_LAUNCHER_EXE = "AZUPRO_JP_Gamelauncher.exe"
LEGACY_PATCH_GAME_VERSION = "1.0.2"
APP_TITLE_PREFIX = "Azur Promilia — Русификатор (JP PC)"
APP_TITLE = f"{APP_TITLE_PREFIX} v{APP_VERSION}"
MUTEX_NAME = "Local\\AzurPromilia_RU_Patcher_SingleInstance_v2"
UNITYCN_KEY = b"z4l23bh5#35h&321"
UNITYCN_SIG = b"#$manjuuunity*!@"
STATIC_UI_CAB_NAME = "CAB-d373fa6fedc5b221683a433ac01d8eb0"


def resource_path(rel: str) -> Path:
    base = Path(getattr(sys, "_MEIPASS", Path(__file__).parent / "exe_assets"))
    return base / rel


def align4(n: int) -> int:
    return (n + 3) & ~3


def align8(n: int) -> int:
    return (n + 7) & ~7


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def xor_mmap(buf: bytearray, file_start_offset: int, key4096: bytes):
    """C-speed page-wise XOR (~0.5s for 103 MB, bit-exact)."""
    n = len(buf)
    i = 0
    while i < n:
        pos = file_start_offset + i
        page_off = pos & 0xFFF
        take = min(4096 - page_off, n - i)
        shift = key4096[(pos >> 12) & 0xFF]
        kstart = (page_off + shift) & 0xFFF
        if kstart + take <= 4096:
            mask = key4096[kstart : kstart + take]
        else:
            p1 = 4096 - kstart
            mask = key4096[kstart:] + key4096[: take - p1]
        a = int.from_bytes(buf[i : i + take], "little")
        b = int.from_bytes(mask, "little")
        buf[i : i + take] = (a ^ b).to_bytes(take, "little")
        i += take


def aes_ecb_encrypt16(key: bytes, block: bytes) -> bytes:
    return AES.new(key, AES.MODE_ECB).encrypt(block)


def xor16(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))


class UnityCnCipher:
    def __init__(self, info_bytes: bytes, info_key: bytes):
        dec16 = xor16(aes_ecb_encrypt16(UNITYCN_KEY, info_key), info_bytes)
        self.index = [0] * 16
        self.inv_index = [0] * 16
        for i in range(8):
            self.index[2 * i] = dec16[i] >> 4
            self.index[2 * i + 1] = dec16[i] & 0xF
        for i in range(16):
            self.inv_index[self.index[i]] = i
        self.S = [0] * 16
        for i in range(4):
            b0, b1 = dec16[8 + 2 * i], dec16[8 + 2 * i + 1]
            self.S[0 + i] = b0 >> 4
            self.S[4 + i] = b0 & 0xF
            self.S[8 + i] = b1 >> 4
            self.S[12 + i] = b1 & 0xF

    def _r9(self, idx: int) -> int:
        S = self.S
        return (S[12 + ((idx >> 6) & 3)] + S[8 + ((idx >> 4) & 3)] + S[4 + ((idx >> 2) & 3)] + S[idx & 3]) & 0xFF

    def decrypt_block_inplace(self, buf: bytearray, block_index: int):
        p = 0
        seq = block_index
        n = len(buf)
        idx_t = self.index
        while p < n:
            bi = seq
            seq += 1
            b = buf[p]
            r9 = self._r9(bi)
            token = (((idx_t[b >> 4] - r9) & 0xF) << 4) | ((idx_t[b & 0xF] - r9) & 0xF)
            buf[p] = token
            p += 1
            bi += 1
            lit_len = token >> 4
            if lit_len == 15:
                while p < n:
                    b = buf[p]
                    r9 = self._r9(bi)
                    extra = (((idx_t[b >> 4] - r9) & 0xF) << 4) | ((idx_t[b & 0xF] - r9) & 0xF)
                    buf[p] = extra
                    p += 1
                    bi += 1
                    lit_len += extra
                    if extra != 255:
                        break
            p += lit_len
            if p >= n:
                break
            for _ in range(2):
                b = buf[p]
                r9 = self._r9(bi)
                buf[p] = (((idx_t[b >> 4] - r9) & 0xF) << 4) | ((idx_t[b & 0xF] - r9) & 0xF)
                p += 1
                bi += 1
            if (token & 0xF) == 15:
                while p < n:
                    b = buf[p]
                    r9 = self._r9(bi)
                    extra = (((idx_t[b >> 4] - r9) & 0xF) << 4) | ((idx_t[b & 0xF] - r9) & 0xF)
                    buf[p] = extra
                    p += 1
                    bi += 1
                    if extra != 255:
                        break

    def encrypt_block_inplace(self, buf: bytearray, block_index: int):
        p = 0
        seq = block_index
        n = len(buf)
        inv = self.inv_index
        while p < n:
            bi = seq
            seq += 1
            token = buf[p]
            r9 = self._r9(bi)
            buf[p] = (inv[((token >> 4) + r9) & 0xF] << 4) | inv[((token & 0xF) + r9) & 0xF]
            p += 1
            bi += 1
            lit_len = token >> 4
            if lit_len == 15:
                while p < n:
                    extra = buf[p]
                    r9 = self._r9(bi)
                    buf[p] = (inv[((extra >> 4) + r9) & 0xF] << 4) | inv[((extra & 0xF) + r9) & 0xF]
                    p += 1
                    bi += 1
                    lit_len += extra
                    if extra != 255:
                        break
            p += lit_len
            if p >= n:
                break
            for _ in range(2):
                val = buf[p]
                r9 = self._r9(bi)
                buf[p] = (inv[((val >> 4) + r9) & 0xF] << 4) | inv[((val & 0xF) + r9) & 0xF]
                p += 1
                bi += 1
            if (token & 0xF) == 15:
                while p < n:
                    extra = buf[p]
                    r9 = self._r9(bi)
                    buf[p] = (inv[((extra >> 4) + r9) & 0xF] << 4) | inv[((extra & 0xF) + r9) & 0xF]
                    p += 1
                    bi += 1
                    if extra != 255:
                        break


class UnityCnBundle:
    def __init__(self, sub: bytes):
        self.sub = sub
        o = 0

        def read_cstr():
            nonlocal o
            e = sub.index(0, o)
            s = sub[o:e].decode("utf-8", errors="ignore")
            o = e + 1
            return s

        self.sig = read_cstr()
        self.ver = struct.unpack_from(">I", sub, o)[0]
        o += 4
        self.pver = read_cstr()
        self.ever = read_cstr()
        self.fsize_off = o
        self.fsize = struct.unpack_from(">q", sub, o)[0]
        o += 8
        self.cinfo_off = o
        self.cinfo, self.uinfo, self.flags = struct.unpack_from(">III", sub, o)
        o += 12
        if self.ver >= 7:
            o = (o + 15) & ~15
        info_bytes = sub[o : o + 16]
        info_key = sub[o + 16 : o + 32]
        sig_bytes = sub[o + 33 : o + 49]
        sig_key = sub[o + 49 : o + 65]
        if xor16(aes_ecb_encrypt16(UNITYCN_KEY, sig_key), sig_bytes) != UNITYCN_SIG:
            raise ValueError("Invalid UnityCN signature")
        self.cipher = UnityCnCipher(info_bytes, info_key)
        self.blocks_info_off = (o + 65 + 15) & ~15
        self.header_prefix = sub[: self.blocks_info_off]
        bi = lz4.block.decompress(
            sub[self.blocks_info_off : self.blocks_info_off + self.cinfo],
            uncompressed_size=self.uinfo,
        )
        self.data_start = (self.blocks_info_off + self.cinfo + 15) & ~15
        self.data_hash = bi[:16]
        bp = 16
        b_count = struct.unpack_from(">i", bi, bp)[0]
        bp += 4
        self.blocks = []
        cur_off = self.data_start
        for i in range(b_count):
            u_sz, c_sz, b_fl = struct.unpack_from(">IIH", bi, bp)
            self.blocks.append({"index": i, "uSize": u_sz, "cSize": c_sz, "flags": b_fl, "fileOff": cur_off})
            cur_off += c_sz
            bp += 10
        d_count = struct.unpack_from(">i", bi, bp)[0]
        bp += 4
        self.dirs = []
        for _ in range(d_count):
            d_off, d_sz, d_fl = struct.unpack_from(">qqI", bi, bp)
            bp += 20
            end = bi.index(0, bp)
            d_name = bi[bp:end].decode("utf-8", errors="ignore")
            bp = end + 1
            self.dirs.append({"off": d_off, "size": d_sz, "flags": d_fl, "name": d_name})

    def read_all(self) -> bytes:
        chunks = []
        for i, blk in enumerate(self.blocks):
            cbuf = bytearray(self.sub[blk["fileOff"] : blk["fileOff"] + blk["cSize"]])
            if blk["flags"] & 0x100:
                self.cipher.decrypt_block_inplace(cbuf, i)
            ct = blk["flags"] & 0x3F
            if ct == 0:
                chunks.append(bytes(cbuf))
            else:
                chunks.append(lz4.block.decompress(bytes(cbuf), uncompressed_size=blk["uSize"]))
        return b"".join(chunks)


def lz4_compress_exact(src: bytes, target_size: int) -> bytes:
    full = lz4.block.compress(src, mode="high_compression", compression=9, store_size=False)
    if len(full) == target_size:
        return full
    if len(full) > target_size:
        full = lz4.block.compress(src, mode="high_compression", compression=12, store_size=False)
        if len(full) == target_size:
            return full
        if len(full) > target_size:
            raise ValueError(f"Min compressed {len(full)} > target {target_size}")

    seqs = []
    sp = 0
    dp = 0
    n = len(full)
    while sp < n:
        tok = full[sp]
        sp += 1
        lit_len = tok >> 4
        if lit_len == 15:
            while True:
                b = full[sp]
                sp += 1
                lit_len += b
                if b != 255:
                    break
        lit_start = dp
        sp += lit_len
        dp += lit_len
        if sp >= n:
            break
        m_off = full[sp] | (full[sp + 1] << 8)
        sp += 2
        m_len = (tok & 0xF) + 4
        if (tok & 0xF) == 15:
            while True:
                b = full[sp]
                sp += 1
                m_len += b
                if b != 255:
                    break
        seqs.append([lit_start, lit_len, m_off, m_len])
        dp += m_len

    def _extra_len(v):
        return 0 if v < 15 else ((v - 15) // 255) + 1

    def seq_encoded_len(seq_list, tail_start):
        total = 0
        for _, ll, _, ml in seq_list:
            total += 1 + _extra_len(ll) + ll + 2 + _extra_len(ml - 4)
        tl = len(src) - tail_start
        total += 1 + _extra_len(tl) + tl
        return total

    def encode_seqs(seq_list, tail_start):
        out = bytearray()
        for ls, ll, mo, ml in seq_list:
            ml_code = ml - 4
            out.append(((min(ll, 15)) << 4) | min(ml_code, 15))
            if ll >= 15:
                r = ll - 15
                while r >= 255:
                    out.append(255)
                    r -= 255
                out.append(r)
            out.extend(src[ls : ls + ll])
            out.append(mo & 0xFF)
            out.append((mo >> 8) & 0xFF)
            if ml_code >= 15:
                r = ml_code - 15
                while r >= 255:
                    out.append(255)
                    r -= 255
                out.append(r)
        tl = len(src) - tail_start
        out.append(min(tl, 15) << 4)
        if tl >= 15:
            r = tl - 15
            while r >= 255:
                out.append(255)
                r -= 255
            out.append(r)
        out.extend(src[tail_start:])
        return bytes(out)

    def tail_for(k):
        if k == 0:
            return 0
        ls, ll, _, ml = seqs[k - 1]
        return ls + ll + ml

    lo, hi = 0, len(seqs)
    while lo < hi:
        mid = (lo + hi) // 2
        if seq_encoded_len(seqs[:mid], tail_for(mid)) <= target_size:
            hi = mid
        else:
            lo = mid + 1

    use_seqs = [list(s) for s in seqs[:lo]]
    tail_start = tail_for(lo)
    cur_len = seq_encoded_len(use_seqs, tail_start)

    if use_seqs and cur_len < target_size:
        while use_seqs[-1][3] > 4 and cur_len < target_size:
            old_ml = use_seqs[-1][3]
            old_tl = len(src) - tail_start
            new_ml = old_ml - 1
            new_tl = old_tl + 1
            delta = (_extra_len(new_ml - 4) - _extra_len(old_ml - 4)) + (_extra_len(new_tl) - _extra_len(old_tl)) + 1
            if cur_len + delta <= target_size:
                use_seqs[-1][3] = new_ml
                tail_start -= 1
                cur_len += delta
            else:
                break
        for j in range(len(use_seqs) - 2, -1, -1):
            while use_seqs[j][3] > 4 and cur_len < target_size:
                old_ml = use_seqs[j][3]
                old_ll = use_seqs[j + 1][1]
                new_ml = old_ml - 1
                new_ll = old_ll + 1
                delta = (_extra_len(new_ml - 4) - _extra_len(old_ml - 4)) + (_extra_len(new_ll) - _extra_len(old_ll)) + 1
                if cur_len + delta <= target_size:
                    use_seqs[j][3] = new_ml
                    use_seqs[j + 1][0] -= 1
                    use_seqs[j + 1][1] = new_ll
                    cur_len += delta
                else:
                    break

    cur = encode_seqs(use_seqs, tail_start)
    if len(cur) != target_size:
        raise ValueError(f"Could not hit exact size {target_size} (got {len(cur)})")
    if lz4.block.decompress(cur, uncompressed_size=len(src)) != src:
        raise ValueError("Exact LZ4 round-trip mismatch")
    return cur


def is_game_running() -> bool:
    try:
        out = subprocess.check_output(
            ["tasklist", "/FI", "IMAGENAME eq AzurPromiliaJP.exe"],
            creationflags=0x08000000,
            text=True,
            errors="ignore",
        )
        return "AzurPromiliaJP.exe" in out
    except Exception:
        return False


def auto_detect_game_dir() -> str:
    candidates = [
        r"C:\Games\YostarGames\AZUPRO_JP",
        r"D:\Games\YostarGames\AZUPRO_JP",
        r"E:\Games\YostarGames\AZUPRO_JP",
        r"C:\Program Files\YostarGames\AZUPRO_JP",
        r"C:\YostarGames\AZUPRO_JP",
        r"D:\YostarGames\AZUPRO_JP",
    ]
    for c in candidates:
        if (Path(c) / "AzurPromiliaJP_Data").is_dir():
            return c
    return ""


def find_vstring_bundle(game_data: Path, key4096: bytes) -> Path | None:
    search_dirs = [
        game_data / ".res" / "raw_base_package" / "BundleFiles",
        game_data / "StreamingAssets" / ".res" / "raw_base_package",
    ]
    for d in search_dirs:
        if not d.is_dir():
            continue
        for f in sorted(d.glob("*.r"), key=lambda x: x.stat().st_size, reverse=True):
            if f.stat().st_size < 50_000_000:
                continue
            try:
                with f.open("rb") as fp:
                    fp.seek(4120)
                    h1 = bytearray(fp.read(24))
                xor_mmap(h1, 4120, key4096)
                _, hash_start = struct.unpack_from("<II", h1, 0)
                if hash_start == 4120:
                    return f
            except Exception:
                continue
    return None


def find_static_ui_bundle(game_data: Path):
    search_dirs = [
        game_data / ".res" / "default_package" / "BundleFiles",
        game_data / "StreamingAssets" / ".res" / "default_package",
    ]
    magic = b"UnityFS\x00"
    for d in search_dirs:
        if not d.is_dir():
            continue
        files = [f for f in d.glob("*.r") if 1_000_000 <= f.stat().st_size <= 20_000_000]
        for f in files:
            buf = f.read_bytes()
            pos = 0
            while pos + 8 <= len(buf):
                off = buf.find(magic, pos)
                if off < 0:
                    break
                pos = off + 8
                try:
                    b = UnityCnBundle(buf[off:])
                    if len(b.dirs) == 1 and b.dirs[0]["name"] == STATIC_UI_CAB_NAME:
                        return f, off, b.fsize
                except Exception:
                    continue
    return None


def read_patch_state(path: Path) -> dict:
    try:
        state = json.loads(path.read_bytes())
        return state if isinstance(state, dict) else {}
    except (OSError, ValueError):
        return {}


def write_patch_state(path: Path, state: dict):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as temporary:
        temporary_path = Path(temporary.name)
    try:
        temporary_path.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
        temporary_path.replace(path)
    finally:
        temporary_path.unlink(missing_ok=True)


def patch_state_files(state: dict) -> list[dict]:
    files = state.get("files")
    if not isinstance(files, list):
        return []
    valid = []
    for item in files:
        if not isinstance(item, dict):
            continue
        for key in ("rel", "backup"):
            value = item.get(key)
            if not isinstance(value, str) or not value:
                break
            path = Path(value)
            if path.anchor or not path.parts or ".." in path.parts:
                break
        else:
            valid.append(item)
    return valid


def file_sha256(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def remember_legacy_patch_files(game_dir: Path):
    if game_version_key(installed_game_version(game_dir)) != game_version_key(LEGACY_PATCH_GAME_VERSION):
        return
    game_data = game_dir / "AzurPromiliaJP_Data"
    backup_dir = game_data / "_ENPatchBackup"
    state_file = backup_dir / "_ru_patch_state.json"
    state = read_patch_state(state_file)
    if not state.get("installed") or state.get("game_version"):
        return
    snapshot_file = backup_dir / "_legacy_patch_hashes.json"
    try:
        state_hash = file_sha256(state_file)
        if read_patch_state(snapshot_file).get("state_hash") == state_hash:
            return
        hashes = {}
        for entry in patch_state_files(state):
            relative = Path(entry["rel"])
            target = game_data / relative
            if target.is_file() and (backup_dir / entry["backup"]).is_file():
                hashes[str(relative)] = file_sha256(target)
        if (
            game_version_key(installed_game_version(game_dir)) == game_version_key(LEGACY_PATCH_GAME_VERSION)
            and file_sha256(state_file) == state_hash
        ):
            write_patch_state(snapshot_file, {"state_hash": state_hash, "hashes": hashes})
    except OSError:
        pass


def detect_patch_status(game_dir_str: str) -> tuple[str, str, bool]:
    """Returns (label_text, color_hex, is_installed)."""
    if not game_dir_str:
        return ("✕ Папка игры не указана", "#f87171", False)
    gd = Path(game_dir_str) / "AzurPromiliaJP_Data"
    if not gd.is_dir():
        return ("✕ В этой папке нет AzurPromiliaJP_Data", "#f87171", False)
    bak_dir = gd / "_ENPatchBackup"
    state_file = bak_dir / "_ru_patch_state.json"
    baks = list(bak_dir.glob("*.original")) if bak_dir.is_dir() else []
    has_baks = len(baks) > 0

    st = read_patch_state(state_file)
    installed_version = game_version_key(installed_game_version(Path(game_dir_str)))
    patched_version = game_version_key(st.get("game_version") or LEGACY_PATCH_GAME_VERSION)
    if st.get("installed"):
        if installed_version and installed_version != patched_version:
            return ("⚠ Игра обновилась — переустановите русский патч", "#fb923c", False)
        vs_rel = st.get("vstring_rel")
        vs_size = st.get("vstring_size")
        if vs_rel and vs_size:
            try:
                if (gd / vs_rel).stat().st_size != vs_size:
                    return ("⚠ Игровые файлы изменились — переустановите русский патч", "#fb923c", False)
            except OSError:
                return ("⚠ Файл перевода не найден — переустановите русский патч", "#fb923c", False)
        return (f"● Патч установлен (RU · файлов: {len(patch_state_files(st))})", "#4ade80", True)

    # Heuristic check even if state file is missing: compare VStringPool size vs .original
    if has_baks and not st and installed_version in (None, game_version_key(LEGACY_PATCH_GAME_VERSION)):
        for b in baks:
            orig_name = b.name[:-9]
            if orig_name.endswith(".r") and b.stat().st_size > 50_000_000:
                matches = [p for p in gd.rglob(orig_name) if "_ENPatchBackup" not in p.parts]
                if matches and matches[0].stat().st_size != b.stat().st_size:
                    return ("● Патч установлен (RU · обнаружен по файлам)", "#4ade80", True)

    return ("○ Оригинал (JP) — русский патч не установлен", "#fbbf24", False)


def _config_file() -> Path:
    base = Path(os.environ.get("LOCALAPPDATA") or tempfile.gettempdir()) / "AzurPromiliaRUPatcher"
    base.mkdir(parents=True, exist_ok=True)
    return base / "config.json"


def load_user_config() -> dict:
    try:
        p = _config_file()
        if p.is_file():
            return json.loads(p.read_text(encoding="utf-8"))
    except Exception:
        pass
    return {}


def save_user_config(cfg: dict):
    try:
        _config_file().write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception:
        pass


def find_launcher_exe(game_dir: Path, *, official_only: bool = False) -> Path | None:
    cfg = load_user_config()
    saved = cfg.get("launcher_exe")
    if isinstance(saved, str) and saved:
        saved_path = Path(saved)
        if saved_path.is_file() and (not official_only or saved_path.name.casefold() == YOSTAR_LAUNCHER_EXE.casefold()):
            return saved_path

    candidates = [
        game_dir.parent / "AZUPRO_JP_Gamelauncher" / "AZUPRO_JP_Gamelauncher.exe",
        game_dir / "AZUPRO_JP_Gamelauncher.exe",
        Path(r"C:\Games\YostarGames\AZUPRO_JP_Gamelauncher\AZUPRO_JP_Gamelauncher.exe"),
        Path(r"D:\Games\YostarGames\AZUPRO_JP_Gamelauncher\AZUPRO_JP_Gamelauncher.exe"),
        Path(r"E:\Games\YostarGames\AZUPRO_JP_Gamelauncher\AZUPRO_JP_Gamelauncher.exe"),
    ]
    for c in candidates:
        if c.is_file():
            return c

    if not official_only and game_dir.parent.is_dir():
        for d in game_dir.parent.iterdir():
            if d.is_dir() and "launcher" in d.name.lower():
                for exe in d.glob("*.exe"):
                    if "uninstall" not in exe.name.lower() and "elevate" not in exe.name.lower():
                        return exe
    return None


def launch_exe_windows(exe_path: Path, params: list[str] | None = None):
    """Launch a Windows executable cleanly via ShellExecuteW (handles UAC manifests, params, and working dir)."""
    param_str = subprocess.list2cmdline(params) if params else None
    rc = ctypes.windll.shell32.ShellExecuteW(None, "open", str(exe_path), param_str, str(exe_path.parent), 1)
    if rc <= 32:
        raise RuntimeError(f"Не удалось запустить {exe_path.name} (код ShellExecute: {rc}).")


def read_game_launcher_config(game_dir: Path) -> dict:
    try:
        data = json.loads((game_dir / "game-launcher-config.json").read_text(encoding="utf-8-sig"))
        if isinstance(data, dict):
            return data
    except (OSError, ValueError):
        pass
    return {}


def get_game_launch_params(game_dir: Path) -> list[str]:
    params = read_game_launcher_config(game_dir).get("params")
    if isinstance(params, list) and params:
        return [str(x) for x in params]
    return ["-start=azurpromilia_launcher"]


def game_version_key(value: object) -> tuple[int, int, int, int] | None:
    if not isinstance(value, str):
        return None
    parts = value.split(".")
    if not 2 <= len(parts) <= 4 or any(
        not part.isascii() or not part.isdecimal() or len(part) > 9 for part in parts
    ):
        return None
    parts += ["0"] * (4 - len(parts))
    return int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])


def installed_game_version(game_dir: Path) -> str | None:
    config = read_game_launcher_config(game_dir)
    version = config.get("version")
    if config.get("tag", YOSTAR_GAME_TAG) == YOSTAR_GAME_TAG and game_version_key(version):
        return version
    return None


def fetch_latest_game_version() -> str | None:
    # The launcher signs its public catalog request with its embedded app metadata.
    head = {"game_tag": YOSTAR_GAME_TAG, "time": int(time.time()), "version": YOSTAR_LAUNCHER_VERSION}
    compact = json.dumps(head, separators=(",", ":"))
    signature = hashlib.md5(
        (compact + YOSTAR_CONFIG_SIGNATURE_SALT).encode("ascii"), usedforsecurity=False
    ).hexdigest()
    request = urllib.request.Request(
        YOSTAR_GAME_CONFIG_URL,
        headers={
            "Authorization": json.dumps({"head": head, "sign": signature}, separators=(",", ":")),
            "Accept": "application/json",
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=5) as response:
            body = json.loads(response.read(256 * 1024))
    except (OSError, ValueError):
        return None
    if not isinstance(body, dict) or body.get("code") != 200 or not isinstance(body.get("data"), dict):
        return None
    version = body["data"].get("game_latest_version")
    return version if game_version_key(version) else None


def patch_static_pkg_fonts(target: Path, backup: Path, ttf_reg: bytes, ttf_bold: bytes):
    if not target.is_file():
        return False
    if not backup.is_file():
        shutil.copy2(target, backup)
    out = bytearray(backup.read_bytes())
    b = UnityCnBundle(bytes(out))
    orig_sf = b.read_all()
    sf = bytearray(orig_sf)

    pos_otto = 0
    swapped = 0
    while True:
        pos_otto = sf.find(b"OTTO", pos_otto)
        if pos_otto < 0:
            break
        data_len = struct.unpack_from("<I", sf, pos_otto - 4)[0]
        if data_len in (4749472, 6550784) and len(ttf_reg) <= data_len:
            sf[pos_otto : pos_otto + len(ttf_reg)] = ttf_reg
            swapped += 1
        elif data_len in (4781040, 6530232) and len(ttf_bold) <= data_len:
            sf[pos_otto : pos_otto + len(ttf_bold)] = ttf_bold
            swapped += 1
        pos_otto += 4
    if swapped == 0:
        return False

    pos = 0
    for i, blk in enumerate(b.blocks):
        u_sz = blk["uSize"]
        if orig_sf[pos : pos + u_sz] != sf[pos : pos + u_sz]:
            c = bytearray(lz4_compress_exact(bytes(sf[pos : pos + u_sz]), blk["cSize"]))
            if blk["flags"] & 0x100:
                b.cipher.encrypt_block_inplace(c, i)
            out[blk["fileOff"] : blk["fileOff"] + len(c)] = c
            time.sleep(0)
        pos += u_sz

    target.write_bytes(out)
    return True


def patch_font_bundle(target: Path, backup: Path, ttf_bytes: bytes):
    if not target.is_file():
        return False
    if not backup.is_file():
        shutil.copy2(target, backup)
    orig_buf = backup.read_bytes()
    b = UnityCnBundle(orig_buf)
    orig_sf = b.read_all()
    sf = bytearray(orig_sf)
    otto_idx = sf.find(b"OTTO")
    if otto_idx < 4:
        return False
    data_len = struct.unpack_from("<I", sf, otto_idx - 4)[0]
    if len(ttf_bytes) > data_len:
        return False
    sf[otto_idx : otto_idx + len(ttf_bytes)] = ttf_bytes

    total_budget = b.fsize - b.data_start
    chunks = []
    pos = 0
    used = 0
    for i, blk in enumerate(b.blocks):
        u_sz = blk["uSize"]
        if orig_sf[pos : pos + u_sz] == sf[pos : pos + u_sz]:
            c = orig_buf[blk["fileOff"] : blk["fileOff"] + blk["cSize"]]
        else:
            c_arr = bytearray(lz4.block.compress(bytes(sf[pos : pos + u_sz]), mode="high_compression", compression=9, store_size=False))
            b.cipher.encrypt_block_inplace(c_arr, i)
            c = bytes(c_arr)
        pos += u_sz
        chunks.append(c)
        used += len(c)
    if used > total_budget:
        return False

    bi_parts = [b.data_hash, struct.pack(">i", len(b.blocks))]
    for blk, c in zip(b.blocks, chunks):
        bi_parts.append(struct.pack(">IIH", blk["uSize"], len(c), blk["flags"]))
    bi_parts.append(struct.pack(">i", len(b.dirs)))
    for d in b.dirs:
        bi_parts.append(struct.pack(">qqI", d["off"], d["size"], d["flags"]) + d["name"].encode("utf-8") + b"\x00")
    bi_plain = b"".join(bi_parts)
    bi_comp = lz4.block.compress(bi_plain, mode="high_compression", compression=12, store_size=False)

    new_sub = bytearray(b.fsize)
    new_sub[: len(b.header_prefix)] = b.header_prefix
    struct.pack_into(">q", new_sub, b.fsize_off, b.fsize)
    struct.pack_into(">II", new_sub, b.cinfo_off, len(bi_comp), len(bi_plain))
    new_sub[b.blocks_info_off : b.blocks_info_off + len(bi_comp)] = bi_comp
    wp = b.data_start
    for c in chunks:
        new_sub[wp : wp + len(c)] = c
        wp += len(c)
    target.write_bytes(new_sub)
    return True


def install_russian_patch(game_dir: Path, progress_cb):
    game_data = game_dir / "AzurPromiliaJP_Data"
    if not game_data.is_dir():
        raise RuntimeError("В указанной папке не найдена AzurPromiliaJP_Data!")

    bak_dir = game_data / "_ENPatchBackup"
    bak_dir.mkdir(parents=True, exist_ok=True)
    state_file = bak_dir / "_ru_patch_state.json"
    prior_state = read_patch_state(state_file)
    version = installed_game_version(game_dir)
    version_key = game_version_key(version)
    prior_version = game_version_key(prior_state.get("game_version") or LEGACY_PATCH_GAME_VERSION)
    legacy_version = game_version_key(LEGACY_PATCH_GAME_VERSION)
    if not version_key and prior_version != legacy_version:
        raise RuntimeError("Не удалось определить версию игры. Проверьте файлы игры в лаунчере Yostar.")
    build_backups = bak_dir
    if version_key and version_key != legacy_version:
        build_backups /= "game-" + ".".join(str(part) for part in version_key)
        build_backups.mkdir(exist_ok=True)
    prior_files = {str(Path(item["rel"])): item for item in patch_state_files(prior_state)}
    legacy_hashes = {}
    snapshot = read_patch_state(bak_dir / "_legacy_patch_hashes.json")
    if (
        isinstance(snapshot.get("hashes"), dict) and state_file.is_file()
        and snapshot.get("state_hash") == file_sha256(state_file)
    ):
        legacy_hashes = snapshot["hashes"]

    key4096 = resource_path("mmap_key_4096.bin").read_bytes()
    patched_files: list[dict] = []

    def prepare_backup(target: Path) -> Path | None:
        if not target.is_file():
            return None
        backup = build_backups / f"{target.name}.original"
        if backup.is_file():
            return backup
        source = target
        if version_key and prior_version != version_key and prior_state.get("installed") is not False:
            relative = str(target.relative_to(game_data))
            prior = prior_files.get(relative, {})
            previous_backup = bak_dir / prior.get("backup", backup.name)
            was_patched = bool(prior) or previous_backup.is_file()
            if was_patched:
                patched_hash = prior.get("sha256") or legacy_hashes.get(relative)
                if not patched_hash:
                    return None
                if file_sha256(target) == patched_hash:
                    if not previous_backup.is_file():
                        return None
                    source = previous_backup
        with tempfile.NamedTemporaryFile(dir=backup.parent, delete=False) as temporary:
            temporary_path = Path(temporary.name)
        try:
            shutil.copy2(source, temporary_path)
            temporary_path.replace(backup)
        finally:
            temporary_path.unlink(missing_ok=True)
        return backup

    def record_file(target: Path, backup: Path):
        rel = str(target.relative_to(game_data))
        patched_files.append({
            "rel": rel,
            "backup": str(backup.relative_to(bak_dir)),
            "sha256": file_sha256(target),
        })

    # 1. VStringPool
    progress_cb(6, "Поиск файла текстов (VStringPool)...")
    vs_target = find_vstring_bundle(game_data, key4096)
    if not vs_target:
        raise RuntimeError("Не удалось найти файл VStringPool (*.r) в папке игры.")
    progress_cb(12, "Проверка резервной копии VStringPool...")
    vs_bak = prepare_backup(vs_target)
    if vs_bak is None:
        raise RuntimeError(
            "Не удалось подтвердить исходный файл перевода для этой версии игры.\n"
            "Проверьте файлы в лаунчере Yostar и повторите установку."
        )

    progress_cb(20, "Распаковка русского словаря (76 180 строк)...")
    raw_rz = gzip.decompress(resource_path("vstring_ru.rzru.gz").read_bytes())
    assert raw_rz[:4] == b"RZRU"
    rz_cnt = struct.unpack_from("<I", raw_rz, 4)[0]
    ru_by_fp = {}
    p = 8
    for _ in range(rz_cnt):
        jp_h, jp_l, tr_l = struct.unpack_from("<QII", raw_rz, p)
        p += 16
        ru_by_fp[(jp_h, jp_l)] = raw_rz[p : p + tr_l]
        p += tr_l

    progress_cb(30, "Расшифровка VStringPool (быстрый режим)...")
    orig_bytes = vs_bak.read_bytes()
    orig_size = len(orig_bytes)
    h1 = bytearray(orig_bytes[4120:4144])
    xor_mmap(h1, 4120, key4096)
    hash_bytes, _ = struct.unpack_from("<II", h1, 0)
    str_sec_off = 4120 + hash_bytes
    str_buf = bytearray(orig_bytes[str_sec_off:])
    xor_mmap(str_buf, str_sec_off, key4096)
    _, _, _, _, count = struct.unpack_from("<IIIII", str_buf, 0)
    offsets = struct.unpack_from(f"<{count}I", str_buf, 20)

    progress_cb(42, "Сопоставление строк VStringPool...")
    matched = {}
    for sid in range(count):
        o_rel = offsets[sid] - str_sec_off
        o_len = struct.unpack_from("<i", str_buf, o_rel)[0]
        if o_len < 0:
            continue
        raw_str = bytes(str_buf[o_rel + 4 : o_rel + 4 + o_len])
        fp = (fnv1a64(raw_str), o_len)
        if fp in ru_by_fp:
            matched[sid] = ru_by_fp[fp]
        if (sid & 0x3FFFF) == 0:
            time.sleep(0)

    if len(matched) < 2:
        raise RuntimeError("Для этой версии игры требуется обновлённый перевод.")
    progress_cb(52, f"Упаковка {len(matched):,} русских строк в VStringPool...")
    matched_ids = sorted(matched.keys())
    spans = []
    s = e = matched_ids[0]
    for sid in matched_ids[1:]:
        if sid - e <= 4096:
            e = sid
        else:
            if e - s + 1 >= 2:
                spans.append((s, e))
            s = e = sid
    if e - s + 1 >= 2:
        spans.append((s, e))

    new_str_buf = bytearray(str_buf)
    appended_chunks = []
    append_cursor = orig_size
    for start, end in spans:
        span_start_abs = offsets[start]
        span_end_abs = offsets[end + 1] if (end + 1 < count) else orig_size
        capacity = span_end_abs - span_start_abs
        chunks = []
        cursor = span_start_abs
        used = 0
        for sid in range(start, end + 1):
            if sid in matched:
                payload = matched[sid]
            else:
                o_rel = offsets[sid] - str_sec_off
                o_len = struct.unpack_from("<i", str_buf, o_rel)[0]
                payload = b"" if o_len < 0 else bytes(str_buf[o_rel + 4 : o_rel + 4 + o_len])
            rec = struct.pack("<i", len(payload)) + payload
            if used + len(rec) <= capacity:
                struct.pack_into("<I", new_str_buf, 20 + sid * 4, cursor)
                chunks.append(rec)
                cursor += len(rec)
                used += len(rec)
            else:
                struct.pack_into("<I", new_str_buf, 20 + sid * 4, append_cursor)
                appended_chunks.append(rec)
                append_cursor += len(rec)
        packed = b"".join(chunks)
        rel_start = span_start_abs - str_sec_off
        new_str_buf[rel_start : rel_start + len(packed)] = packed
        if len(packed) < capacity:
            new_str_buf[rel_start + len(packed) : rel_start + capacity] = b"\x00" * (capacity - len(packed))

    if appended_chunks:
        new_str_buf.extend(b"".join(appended_chunks))
    struct.pack_into("<I", new_str_buf, 0, len(new_str_buf))
    out_buf = bytearray(orig_bytes[:str_sec_off])
    xor_mmap(new_str_buf, str_sec_off, key4096)
    out_buf.extend(new_str_buf)
    vs_target.write_bytes(out_buf)
    record_file(vs_target, vs_bak)

    # 2. Static UI
    progress_cb(65, "Патч Static UI (LZ4HC-12)...")
    try:
        ui_found = find_static_ui_bundle(game_data)
        if ui_found:
            ui_target, sub_off, sub_size = ui_found
            ui_bak = prepare_backup(ui_target)
            if ui_bak is None:
                raise ValueError("Не удалось подтвердить исходный пакет интерфейса.")
            ui_data = json.loads(gzip.decompress(resource_path("static_ui_ru.json.gz").read_bytes()).decode("utf-8"))
            ru_map = ui_data["ru"]
            en_map = ui_data["en"]

            orig_ui_buf = ui_bak.read_bytes()
            bundle = UnityCnBundle(orig_ui_buf[sub_off : sub_off + sub_size])
            orig_sf = bundle.read_all()
            marker = orig_sf.find(b"ast_staticTextKeyConfig\x00")
            if marker >= 32:
                mb_name_off = marker - 4
                data_off = mb_name_off - 28
                obj0_size_off = data_off - 172
                obj1_start_off = obj0_size_off + 16
                obj1_orig_start = struct.unpack_from("<Q", orig_sf, obj1_start_off)[0]
                cur = mb_name_off + 28
                lang_len = struct.unpack_from("<i", orig_sf, cur)[0]
                cur += 4
                lang = orig_sf[cur : cur + lang_len].decode("utf-8")
                cur = align4(cur + lang_len)
                ui_count = struct.unpack_from("<i", orig_sf, cur)[0]
                cur += 4
                pairs = []
                for _ in range(ui_count):
                    kl = struct.unpack_from("<i", orig_sf, cur)[0]
                    cur += 4
                    k = orig_sf[cur : cur + kl].decode("utf-8")
                    cur = align4(cur + kl)
                    vl = struct.unpack_from("<i", orig_sf, cur)[0]
                    cur += 4
                    v = orig_sf[cur : cur + vl].decode("utf-8")
                    cur = align4(cur + vl)
                    pairs.append((k, v))

                cands = sorted(
                    [
                        (k, len(ru_map[k].encode("utf-8")) - len(en_map.get(k, v).encode("utf-8")))
                        for k, v in pairs
                        if k in ru_map
                    ],
                    key=lambda x: x[1],
                )
                obj1_bytes = orig_sf[data_off + obj1_orig_start :]
                total_budget = sub_size - bundle.data_start

                def try_build(max_ru):
                    allowed = {k for k, _ in cands[:max_ru]}
                    parts = [orig_sf[data_off : mb_name_off + 28]]

                    def push(s):
                        b = s.encode("utf-8")
                        pad = align4(len(b)) - len(b)
                        parts.append(struct.pack("<i", len(b)) + b + (b"\x00" * pad))

                    push(lang)
                    parts.append(struct.pack("<i", ui_count))
                    for k, v in pairs:
                        push(k)
                        push(ru_map[k] if k in allowed else en_map.get(k, v))
                    mb = b"".join(parts)
                    obj1_new = align8(len(mb))
                    sf_len = data_off + obj1_new + len(obj1_bytes)
                    blk1_sz = sf_len - 131072
                    if blk1_sz <= 0 or blk1_sz > 131072:
                        return None
                    sf_buf = bytearray(sf_len)
                    sf_buf[:data_off] = orig_sf[:data_off]
                    sf_buf[data_off : data_off + len(mb)] = mb
                    sf_buf[data_off + obj1_new :] = obj1_bytes
                    struct.pack_into(">Q", sf_buf, 24, sf_len)
                    struct.pack_into("<I", sf_buf, obj0_size_off, len(mb))
                    struct.pack_into("<Q", sf_buf, obj1_start_off, obj1_new)
                    c0 = lz4.block.compress(bytes(sf_buf[:131072]), mode="high_compression", compression=12, store_size=False)
                    c1 = lz4.block.compress(bytes(sf_buf[131072:]), mode="high_compression", compression=12, store_size=False)
                    if len(c0) + len(c1) > total_budget:
                        return None
                    return sf_len, blk1_sz, bytearray(c0), bytearray(c1)

                lo, hi, best = 0, len(cands), None
                while lo <= hi:
                    mid = (lo + hi) // 2
                    res = try_build(mid)
                    if res:
                        best = res
                        lo = mid + 1
                    else:
                        hi = mid - 1
                if best:
                    sf_len, blk1_sz, c0, c1 = best
                    bundle.cipher.encrypt_block_inplace(c0, 0)
                    bundle.cipher.encrypt_block_inplace(c1, 1)
                    bi_parts = [
                        bundle.data_hash,
                        struct.pack(">i", 2),
                        struct.pack(">IIH", 131072, len(c0), bundle.blocks[0]["flags"]),
                        struct.pack(">IIH", blk1_sz, len(c1), bundle.blocks[1]["flags"]),
                        struct.pack(">i", len(bundle.dirs)),
                    ]
                    for d in bundle.dirs:
                        bi_parts.append(struct.pack(">qqI", d["off"], sf_len, d["flags"]) + d["name"].encode("utf-8") + b"\x00")
                    bi_plain = b"".join(bi_parts)
                    bi_comp = lz4.block.compress(bi_plain, mode="high_compression", compression=12, store_size=False)
                    new_sub = bytearray(sub_size)
                    new_sub[: len(bundle.header_prefix)] = bundle.header_prefix
                    struct.pack_into(">q", new_sub, bundle.fsize_off, sub_size)
                    struct.pack_into(">II", new_sub, bundle.cinfo_off, len(bi_comp), len(bi_plain))
                    new_sub[bundle.blocks_info_off : bundle.blocks_info_off + len(bi_comp)] = bi_comp
                    new_sub[bundle.data_start : bundle.data_start + len(c0)] = c0
                    new_sub[bundle.data_start + len(c0) : bundle.data_start + len(c0) + len(c1)] = c1
                    out_ui = bytearray(orig_ui_buf)
                    out_ui[sub_off : sub_off + sub_size] = new_sub
                    ui_target.write_bytes(out_ui)
                    record_file(ui_target, ui_bak)
    except Exception:
        pass

    # 3. Fonts (Segoe UI Regular & Bold everywhere)
    progress_cb(76, "Установка шрифтов Segoe UI (основные бандлы)...")
    reg_font = Path(r"C:\Windows\Fonts\segoeui.ttf")
    bold_font = Path(r"C:\Windows\Fonts\segoeuib.ttf")
    if reg_font.is_file() and bold_font.is_file():
        ttf_reg = reg_font.read_bytes()
        ttf_bold = bold_font.read_bytes()
        def_pkg = game_data / "StreamingAssets" / ".res" / "default_package"
        for fn, ttf in [
            ("xlpsyuxnoz1cjmawi1wcxa.r", ttf_reg),
            ("0cisenmukjlgwwq2lypujw.r", ttf_reg),
            ("awcxxitzquckttvmx0c5q.r", ttf_bold),
        ]:
            t_p = def_pkg / fn
            b_p = prepare_backup(t_p)
            if b_p is not None and patch_font_bundle(t_p, b_p, ttf):
                record_file(t_p, b_p)

        progress_cb(84, "Патч шрифтов катсцен и HUD (StaticPackage)...")
        static_pkg = game_data / "StreamingAssets" / ".res" / "static_package" / "6pq4a7hlp7zidu91dvvww.r"
        static_bak = prepare_backup(static_pkg)
        if static_bak is not None and patch_static_pkg_fonts(static_pkg, static_bak, ttf_reg, ttf_bold):
            record_file(static_pkg, static_bak)

        progress_cb(94, "Патч шрифтов sharedassets0 и resources.assets...")
        sa0 = game_data / "sharedassets0.assets"
        sa0_bak = prepare_backup(sa0)
        if sa0_bak is not None:
            sf = bytearray(sa0_bak.read_bytes())
            oi = sf.find(b"OTTO")
            if oi >= 4 and len(ttf_reg) <= struct.unpack_from("<I", sf, oi - 4)[0]:
                sf[oi : oi + len(ttf_reg)] = ttf_reg
                sa0.write_bytes(sf)
                record_file(sa0, sa0_bak)

        res_a = game_data / "resources.assets"
        res_bak = prepare_backup(res_a)
        if res_bak is not None:
            rbuf = bytearray(res_bak.read_bytes())
            rpos = 0
            rchanged = False
            while True:
                rpos = rbuf.find(b"OTTO", rpos)
                if rpos < 0:
                    break
                dlen = struct.unpack_from("<I", rbuf, rpos - 4)[0]
                if dlen == 17002512 and len(ttf_bold) <= dlen:
                    rbuf[rpos : rpos + len(ttf_bold)] = ttf_bold
                    rchanged = True
                elif dlen == 16437608 and len(ttf_reg) <= dlen:
                    rbuf[rpos : rpos + len(ttf_reg)] = ttf_reg
                    rchanged = True
                rpos += 4
            if rchanged:
                res_a.write_bytes(rbuf)
                record_file(res_a, res_bak)

    state = {
        "installed": True,
        "version": APP_VERSION,
        "game_version": version,
        "vstring_rel": str(vs_target.relative_to(game_data)),
        "vstring_size": vs_target.stat().st_size,
        "files": patched_files,
    }
    write_patch_state(state_file, state)
    progress_cb(100, "Готово! Русский язык и шрифты успешно установлены.")


def rollback_to_jp(game_dir: Path, progress_cb):
    game_data = game_dir / "AzurPromiliaJP_Data"
    bak_dir = game_data / "_ENPatchBackup"
    if not bak_dir.is_dir():
        raise RuntimeError(
            "Папка резервных копий (_ENPatchBackup) не найдена.\n"
            "Если оригинальные файлы уже были перезаписаны без бэкапа, запустите проверку/восстановление файлов (修復) в лаунчере Yostar."
        )

    state_file = bak_dir / "_ru_patch_state.json"
    state = read_patch_state(state_file)
    version = installed_game_version(game_dir)
    version_key = game_version_key(version)
    legacy_version = game_version_key(LEGACY_PATCH_GAME_VERSION)
    patched_version = game_version_key(state.get("game_version") or LEGACY_PATCH_GAME_VERSION)
    if (version_key or legacy_version) != patched_version:
        raise RuntimeError(
            "Резервные копии относятся к другой версии игры.\n"
            "Для восстановления текущей версии воспользуйтесь лаунчером Yostar."
        )
    restored = 0
    restored_names = set()

    if state_file.is_file():
        try:
            files = patch_state_files(state)
            for idx, item in enumerate(files, 1):
                bak = bak_dir / item["backup"]
                tgt = game_data / item["rel"]
                pct = int(idx * 50 / max(len(files), 1))
                progress_cb(pct, f"Восстановление {tgt.name}...")
                if bak.is_file() and tgt.parent.is_dir():
                    shutil.copy2(bak, tgt)
                    restored += 1
                    restored_names.add(bak.name)
        except Exception:
            pass

    # Also restore any other *.original backups found in _ENPatchBackup
    baks = (
        [b for b in bak_dir.glob("*.original") if b.name not in restored_names]
        if patched_version == legacy_version else []
    )
    for idx, bak in enumerate(baks, 1):
        orig_name = bak.name[:-9]
        pct = 50 + int(idx * 50 / max(len(baks), 1))
        progress_cb(pct, f"Восстановление {orig_name}...")
        targets = [p for p in game_data.rglob(orig_name) if "_ENPatchBackup" not in p.parts]
        for t in targets:
            shutil.copy2(bak, t)
            restored += 1

    if restored == 0:
        raise RuntimeError("Не найдено файлов для восстановления в _ENPatchBackup.")
    if state_file.is_file():
        write_patch_state(state_file, {"installed": False, "game_version": version, "files": []})
    progress_cb(100, f"Откат завершён! Восстановлено базовых файлов: {restored}.")


def parse_semver(v: str) -> tuple[int, ...]:
    nums = []
    for part in v.strip().lstrip("vV").split("."):
        digits = "".join(ch for ch in part if ch.isdigit())
        nums.append(int(digits) if digits else 0)
    return tuple(nums)


LOCAL_CHANGELOG = [
    (
        "v0.1.6",
        "2026-12-03",
        "• Фоновый мониторинг файлов перевода (каждые 8 сек): если игра скачала хотфикс и сбросила перевод, патчер сразу пришлёт уведомление «Закройте игру — патчер сам переустановит язык».\n"
        "• Полная авто-переустановка после закрытия игры или обновления через лаунчер: как только игра закрывается (или если она не запущена), патчер сам накатывает русский перевод на новые файлы и уведомляет о готовности.\n"
        "• Перед нажатием «▶ Запустить игру» файл языка перепроверяется и при сбросе переустанавливается автоматически без лишних вопросов.",
    ),
    (
        "v0.1.5",
        "2026-12-02",
        "• Автоматическое обновление перевода: при первом запуске новой версии патчера он сам переустанавливает обновлённый русский патч в игру.",
    ),
    (
        "v0.1.4",
        "2026-11-29",
        "• При открытии патчера и перед запуском игры проверяется версия японского клиента.\n"
        "• Если доступно обновление, патчер показывает нужную версию и открывает лаунчер Yostar.\n"
        "• После обновления можно переустановить русский перевод перед запуском.",
    ),
    (
        "v0.1.3",
        "2026-11-29",
        "• Добавлены кнопки «▶ Запустить игру» (передаёт официальный параметр -start=azurpromilia_launcher из game-launcher-config.json — игра запускается и подключается к серверу напрямую без лаунчера!) и «🚀 Открыть лаунчер».\n"
        "• Умная проверка перед запуском: если игра обновилась и снесла перевод, патчер предложит переустановить русский в 1 клик прямо перед стартом.\n"
        "• Полноценная работа в системном трее Windows (справа у часов): закрытие окна сворачивает приложение в трей, а через меню трея можно открыть окно, запустить игру/лаунчер или полностью выйти.\n"
        "• Добавлена фирменная иконка приложения с героиней в стиле Azur Promilia (в .exe, окне, панели задач и трее).",
    ),
    (
        "v0.1.2",
        "2026-11-29",
        "• Добавлен встроенный Changelog (кнопка «Изменения» в шапке) — автоматически подтягивает список обновлений с GitHub Releases.\n"
        "• При наличии новой версии список изменений показывается прямо перед обновлением.\n"
        "• Сохранена полная совместимость автообновления с предыдущими версиями.",
    ),
    (
        "v0.1.1",
        "2026-11-29",
        "• Исправлены повторяющиеся строки текста («Главная / Главная / ...»): 138 проблемных строк перепереведены, 0 дубликатов.\n"
        "• Исправлена ошибка автообновления (Failed to load Python DLL ...\\_MEI...\\python314.dll) с полной изоляцией загрузчика.\n"
        "• Патчер переведён на нативное тёмное окно Windows — больше не пропадает при сворачивании и всегда виден в панели задач и Alt+Tab.",
    ),
    (
        "v0.1.0",
        "2026-11-29",
        "• Первый релиз русификатора Azur Promilia (JP PC).\n"
        "• Перевод ~99.7% строк VStringPool (76 180 строк) + Static UI (LZ4HC-12) + шрифты Segoe UI (включая катсцены и HUD).\n"
        "• Автоматический бэкап оригинальных файлов, откат в 1 клик, защита от повторного запуска и автообновление через GitHub Releases.",
    ),
]


def fetch_github_changelog() -> list[tuple[str, str, str]]:
    """Fetch release history from GitHub Releases API: [(tag, date, body), ...]."""
    url = f"https://api.github.com/repos/{GITHUB_REPO}/releases?per_page=15"
    req = urllib.request.Request(url, headers={"User-Agent": f"AzurPromiliaRUPatcher/{APP_VERSION}"})
    with urllib.request.urlopen(req, timeout=8) as resp:
        items = json.loads(resp.read().decode("utf-8"))
    out = []
    for rel in items:
        if rel.get("draft"):
            continue
        tag = str(rel.get("tag_name", "")).strip()
        pub = str(rel.get("published_at") or rel.get("created_at") or "")[:10]
        body = str(rel.get("body") or "").strip()
        if tag:
            out.append((tag, pub, body))
    return out


def check_github_update():
    """Returns (latest_tag, download_url, body) if a newer version exists on GitHub Releases, else None."""
    url = f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest"
    req = urllib.request.Request(url, headers={"User-Agent": f"AzurPromiliaRUPatcher/{APP_VERSION}"})
    with urllib.request.urlopen(req, timeout=8) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    tag = str(data.get("tag_name", "")).strip()
    if not tag or parse_semver(tag) <= parse_semver(APP_VERSION):
        return None
    body = str(data.get("body") or "").strip()
    for asset in data.get("assets", []):
        name = str(asset.get("name", ""))
        if name.lower().endswith(".exe"):
            return tag, asset["browser_download_url"], body
    return None


def _clean_env_for_child() -> dict[str, str]:
    """Strip PyInstaller _MEI / _PYI variables so a restarted --onefile exe never loads DLLs from a deleted _MEI dir."""
    env = os.environ.copy()
    meipass = getattr(sys, "_MEIPASS", None)
    bad_prefixes = ("_MEI", "_PYI_", "_PY2_")
    bad_exact = {"TCL_LIBRARY", "TK_LIBRARY", "PYTHONHOME", "PYTHONPATH"}
    for k in list(env.keys()):
        if k in bad_exact or k.startswith(bad_prefixes):
            env.pop(k, None)
    if "PATH" in env:
        parts = env["PATH"].split(os.pathsep)
        clean_parts = []
        for p in parts:
            pl = p.lower()
            if meipass and os.path.normcase(p) == os.path.normcase(meipass):
                continue
            if "\\_mei" in pl or "/_mei" in pl:
                continue
            clean_parts.append(p)
        env["PATH"] = os.pathsep.join(clean_parts)
    return env


def download_and_apply_update(download_url: str, progress_cb):
    if not getattr(sys, "frozen", False):
        raise RuntimeError("Автообновление работает только в собранном .exe файле.")
    cur_exe = Path(sys.executable).resolve()
    new_exe = cur_exe.with_suffix(".exe.new")
    req = urllib.request.Request(download_url, headers={"User-Agent": f"AzurPromiliaRUPatcher/{APP_VERSION}"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        total = int(resp.headers.get("Content-Length") or 0)
        done = 0
        with new_exe.open("wb") as fp:
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    break
                fp.write(chunk)
                done += len(chunk)
                if total > 0:
                    pct = min(99, int(done * 100 / total))
                    progress_cb(pct, f"Скачивание обновления... {done / 1048576:.1f} / {total / 1048576:.1f} МБ")
    progress_cb(100, "Перезапуск обновлённого патчера...")
    pid = os.getpid()
    bat_path = Path(tempfile.gettempdir()) / "azur_ru_patcher_update.bat"
    bat_content = (
        "@echo off\r\n"
        "chcp 65001 >nul\r\n"
        'set "_MEIPASS="\r\n'
        'set "_MEIPASS2="\r\n'
        'set "_PYI_APPLICATION_HOME_DIR="\r\n'
        'set "_PYI_ARCHIVE_FILE="\r\n'
        'set "_PYI_PARENT_PROCESS_LEVEL="\r\n'
        'set "_PYI_SPLASH_IPC="\r\n'
        'set "_PY2_APPLICATION_HOME_DIR="\r\n'
        'set "_PY2_ARCHIVE_FILE="\r\n'
        'set "_PY2_PARENT_PROCESS_LEVEL="\r\n'
        'set "_PY2_SPLASH_IPC="\r\n'
        'set "TCL_LIBRARY="\r\n'
        'set "TK_LIBRARY="\r\n'
        'set "PYTHONHOME="\r\n'
        'set "PYTHONPATH="\r\n'
        ":waitpid\r\n"
        f'tasklist /FI "PID eq {pid}" 2>nul | find "{pid}" >nul\r\n'
        "if not errorlevel 1 (\r\n"
        "  timeout /t 1 /nobreak >nul\r\n"
        "  goto waitpid\r\n"
        ")\r\n"
        "set /a tries=0\r\n"
        ":retry\r\n"
        f'move /y "{new_exe}" "{cur_exe}" >nul 2>&1\r\n'
        "if errorlevel 1 (\r\n"
        "  set /a tries+=1\r\n"
        "  if %tries% GEQ 20 goto launch\r\n"
        "  timeout /t 1 /nobreak >nul\r\n"
        "  goto retry\r\n"
        ")\r\n"
        ":launch\r\n"
        f'explorer.exe "{cur_exe}"\r\n'
        'del "%~f0"\r\n'
    )
    bat_path.write_text(bat_content, encoding="utf-8")
    subprocess.Popen(
        ["cmd", "/c", str(bat_path)],
        env=_clean_env_for_child(),
        creationflags=0x08000000 | 0x00000200,  # CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP
        close_fds=True,
    )


def _find_existing_patcher_hwnd() -> int:
    user32 = ctypes.windll.user32
    found = [0]

    @ctypes.WINFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p)
    def enum_cb(hwnd, _lparam):
        length = user32.GetWindowTextLengthW(hwnd)
        if length > 0:
            buf = ctypes.create_unicode_buffer(length + 1)
            user32.GetWindowTextW(hwnd, buf, length + 1)
            if buf.value.startswith(APP_TITLE_PREFIX):
                found[0] = hwnd
                return False
        return True

    user32.EnumWindows(enum_cb, 0)
    return found[0]


def ensure_single_instance():
    kernel32 = ctypes.windll.kernel32
    user32 = ctypes.windll.user32
    mutex = kernel32.CreateMutexW(None, False, MUTEX_NAME)
    if kernel32.GetLastError() == 183:  # ERROR_ALREADY_EXISTS
        hwnd = _find_existing_patcher_hwnd() or user32.FindWindowW(None, APP_TITLE)
        if hwnd:
            user32.ShowWindow(hwnd, 5)  # SW_SHOW (unhides if in tray)
            user32.ShowWindow(hwnd, 9)  # SW_RESTORE
            user32.SetForegroundWindow(hwnd)
        sys.exit(0)
    return mutex


def enable_dark_titlebar(root: tk.Tk):
    """Enable native Windows 11/10 dark title bar while keeping full native taskbar & minimize behavior."""
    try:
        root.update_idletasks()
        hwnd = ctypes.windll.user32.GetParent(root.winfo_id())
        if not hwnd:
            hwnd = root.winfo_id()
        val = ctypes.c_int(1)
        for attr in (20, 19):  # DWMWA_USE_IMMERSIVE_DARK_MODE (Win11 / Win10 1903+)
            res = ctypes.windll.dwmapi.DwmSetWindowAttribute(
                ctypes.c_void_p(hwnd), ctypes.c_uint(attr), ctypes.byref(val), ctypes.sizeof(val)
            )
            if res == 0:
                break
    except Exception:
        pass


class PatcherApp:
    def __init__(self, root: tk.Tk, mutex=None):
        self.root = root
        self.mutex = mutex
        self.W, self.H = 680, 515
        root.title(APP_TITLE)
        root.configure(bg="#0d1326")
        root.resizable(False, False)
        self._center_window()
        enable_dark_titlebar(root)
        self._apply_window_icon()

        self.busy = False
        self.progress_val = 0.0
        self.target_progress = 0.0
        self.shimmer_x = 0
        self.tray_icon = None
        self._tray_notified = False
        self.minimize_on_launch = tk.BooleanVar(value=True)
        self._checking_game_version = False
        self._game_version_check_finished = False
        self._pending_game_launch = None
        self._latest_game_version = None
        self._opened_game_update = None

        self.canvas = tk.Canvas(root, width=self.W, height=self.H, highlightthickness=0, bd=0, bg="#0d1326")
        self.canvas.pack(fill="both", expand=True)

        self._build_background()
        self._build_ui()
        self._setup_tray()
        self.root.protocol("WM_DELETE_WINDOW", self._hide_to_tray)
        self.root.bind("<FocusIn>", lambda _e: self._refresh_status())
        self._refresh_status()
        self.root.after_idle(self._check_game_version)
        self._start_update_check()
        self._animate()
        self.root.after(450, self._auto_apply_on_new_version)
        self._hotfix_notified = False
        self._start_hotfix_watcher()

    def _apply_window_icon(self):
        try:
            ico_p = resource_path("app_icon.ico")
            if ico_p.is_file():
                self.root.iconbitmap(default=str(ico_p))
            png_p = resource_path("app_icon.png")
            if png_p.is_file():
                self._icon_photo = ImageTk.PhotoImage(Image.open(png_p).resize((64, 64), Image.LANCZOS))
                self.root.iconphoto(True, self._icon_photo)
        except Exception:
            pass

    def _setup_tray(self):
        try:
            png_p = resource_path("app_icon.png")
            tray_img = Image.open(png_p).convert("RGBA").resize((64, 64), Image.LANCZOS) if png_p.is_file() else Image.new("RGBA", (64, 64), (29, 111, 165, 255))
            menu = pystray.Menu(
                pystray.MenuItem("Открыть окно", lambda _icon, _item: self.root.after(0, self._restore_from_tray), default=True),
                pystray.MenuItem("▶ Запустить игру", lambda _icon, _item: self.root.after(0, self._on_launch_game)),
                pystray.MenuItem("🚀 Открыть лаунчер", lambda _icon, _item: self.root.after(0, self._on_launch_launcher)),
                pystray.MenuItem("📋 История изменений", lambda _icon, _item: self.root.after(0, lambda: (self._restore_from_tray(), self._open_changelog()))),
                pystray.Menu.SEPARATOR,
                pystray.MenuItem("Выход", lambda _icon, _item: self.root.after(0, self._quit_app)),
            )
            self.tray_icon = pystray.Icon("AzurPromiliaRUPatcher", tray_img, APP_TITLE, menu)
            threading.Thread(target=self.tray_icon.run, daemon=True).start()
        except Exception:
            self.tray_icon = None

    def _hide_to_tray(self):
        if self.tray_icon is not None:
            self.root.withdraw()
            if not self._tray_notified:
                self._tray_notified = True
                try:
                    self.tray_icon.notify("Приложение свёрнуто в трей. Нажмите на иконку, чтобы вернуть окно.", "Azur Promilia — Русификатор")
                except Exception:
                    pass
        else:
            self._quit_app()

    def _restore_from_tray(self):
        self.root.deiconify()
        self.root.state("normal")
        self.root.lift()
        self.root.focus_force()
        self._refresh_status()

    def _quit_app(self):
        if self.tray_icon is not None:
            try:
                self.tray_icon.stop()
            except Exception:
                pass
            self.tray_icon = None
        if self.mutex:
            try:
                ctypes.windll.kernel32.CloseHandle(self.mutex)
            except Exception:
                pass
            self.mutex = None
        try:
            self.root.destroy()
        except Exception:
            pass

    def _center_window(self):
        sw = self.root.winfo_screenwidth()
        sh = self.root.winfo_screenheight()
        self.root.geometry(f"{self.W}x{self.H}+{(sw - self.W)//2}+{(sh - self.H)//2}")

    def _build_background(self):
        bg_path = resource_path("patcher_bg.jpg")
        img = Image.open(bg_path).convert("RGBA")
        ratio = max(self.W / img.width, self.H / img.height)
        nw, nh = int(img.width * ratio), int(img.height * ratio)
        img = img.resize((nw, nh), Image.LANCZOS)
        left = (nw - self.W) // 2
        top = (nh - self.H) // 2
        img = img.crop((left, top, left + self.W, top + self.H))
        img = ImageEnhance.Brightness(img).enhance(0.76)

        overlay = Image.new("RGBA", (self.W, self.H), (0, 0, 0, 0))
        d = ImageDraw.Draw(overlay)
        d.rounded_rectangle([10, 10, self.W - 11, self.H - 11], radius=16, fill=(10, 16, 36, 158), outline=(110, 210, 255, 195), width=2)
        d.rounded_rectangle([16, 16, self.W - 17, self.H - 17], radius=12, outline=(235, 200, 120, 165), width=1)
        d.rounded_rectangle([17, 17, self.W - 18, 62], radius=11, fill=(14, 24, 54, 205))
        d.rounded_rectangle([38, 124, self.W - 38, 242], radius=10, fill=(12, 20, 46, 198), outline=(90, 175, 240, 125), width=1)
        d.rounded_rectangle([38, 254, self.W - 38, 330], radius=10, fill=(12, 20, 46, 188), outline=(90, 175, 240, 95), width=1)

        combined = Image.alpha_composite(img, overlay)
        self.bg_photo = ImageTk.PhotoImage(combined)
        self.canvas.create_image(0, 0, anchor="nw", image=self.bg_photo)

        for cx, cy in [(28, 28), (self.W - 28, 28), (28, self.H - 28), (self.W - 28, self.H - 28)]:
            self.canvas.create_text(cx, cy, text="✦", fill="#f0d38c", font=("Segoe UI", 10, "bold"))

    def _build_ui(self):
        self.canvas.create_text(
            36, 40, anchor="w", text=f"✦  AZUR PROMILIA · РУСИФИКАТОР v{APP_VERSION}",
            fill="#f5e7c4", font=("Segoe UI Semibold", 10)
        )

        self.changelog_win = None
        self.btn_changelog = tk.Button(
            self.root, text="📋 Изменения", command=self._open_changelog, bg="#162447", fg="#cfe8ff",
            activebackground="#233a6e", activeforeground="#ffffff", bd=0,
            font=("Segoe UI Semibold", 8), cursor="hand2"
        )
        self.canvas.create_window(self.W - 80, 40, window=self.btn_changelog, width=96, height=24)

        self.update_info = None
        self.btn_update = tk.Button(
            self.root, text="", command=self._on_update, bg="#15803d", fg="#ffffff",
            activebackground="#16a34a", activeforeground="#ffffff", bd=0,
            font=("Segoe UI Semibold", 8), cursor="hand2"
        )
        self.update_btn_win = None

        self.canvas.create_text(
            self.W // 2, 88, text="Полный перевод диалогов и интерфейса + шрифты Segoe UI",
            fill="#d9f0ff", font=("Segoe UI", 11)
        )
        self.canvas.create_text(
            self.W // 2, 108, text="Автоматический бэкап оригинальных файлов · Безопасный откат в 1 клик",
            fill="#8fb8de", font=("Segoe UI", 9)
        )

        self.canvas.create_text(54, 144, anchor="w", text="ПУТЬ К ПАПКЕ ИГРЫ (AZUPRO_JP):", fill="#f0d38c", font=("Segoe UI Semibold", 9))
        self.path_var = tk.StringVar(value=auto_detect_game_dir())
        self.path_var.trace_add("write", lambda *_: self._refresh_status())
        self.path_entry = tk.Entry(
            self.root, textvariable=self.path_var, bg="#0b132b", fg="#eef6ff",
            insertbackground="#6fd3ff", relief="flat", font=("Segoe UI", 10),
            highlightthickness=1, highlightbackground="#3b6ea5", highlightcolor="#70d6ff"
        )
        self.canvas.create_window(295, 178, window=self.path_entry, width=482, height=30)

        self.btn_browse = tk.Button(
            self.root, text="Обзор...", command=self._browse, bg="#1e3c72", fg="#ffffff",
            activebackground="#2a5298", activeforeground="#ffffff", bd=0,
            font=("Segoe UI Semibold", 9), cursor="hand2"
        )
        self.canvas.create_window(590, 178, window=self.btn_browse, width=82, height=30)

        # Live patch status badge
        self.patch_badge_id = self.canvas.create_text(
            54, 218, anchor="w", text="Проверка статуса...", fill="#93c5fd", font=("Segoe UI Semibold", 9)
        )
        self.game_version_id = self.canvas.create_text(
            54, 241, anchor="w", text="", fill="#93c5fd", font=("Segoe UI", 9)
        )

        self.status_id = self.canvas.create_text(
            54, 276, anchor="w", text="Готов к работе. Закройте игру перед установкой.",
            fill="#e3f2ff", font=("Segoe UI", 9)
        )
        self.pct_id = self.canvas.create_text(
            self.W - 54, 276, anchor="e", text="0%",
            fill="#70e1ff", font=("Segoe UI Semibold", 10)
        )

        self.bar_x1, self.bar_y1, self.bar_x2, self.bar_y2 = 54, 296, self.W - 54, 312
        self.canvas.create_rectangle(self.bar_x1, self.bar_y1, self.bar_x2, self.bar_y2, fill="#091024", outline="#2e5c8a", width=1)
        self.bar_fill = self.canvas.create_rectangle(self.bar_x1 + 1, self.bar_y1 + 1, self.bar_x1 + 1, self.bar_y2 - 1, fill="#38bdf8", outline="")
        self.bar_glow = self.canvas.create_rectangle(self.bar_x1 + 1, self.bar_y1 + 1, self.bar_x1 + 1, self.bar_y2 - 1, fill="#bae6fd", outline="")

        self.btn_install = tk.Button(
            self.root, text="✦  Накатить русский язык", command=self._on_install,
            bg="#1d6fa5", fg="#ffffff", activebackground="#2589cc", activeforeground="#ffffff",
            bd=0, font=("Segoe UI Semibold", 11), cursor="hand2"
        )
        self.btn_rollback = tk.Button(
            self.root, text="↺  Вернуть стандартный (JP)", command=self._on_rollback,
            bg="#2b334e", fg="#e2e8f0", activebackground="#3d496e", activeforeground="#ffffff",
            bd=0, font=("Segoe UI Semibold", 10), cursor="hand2"
        )
        self.canvas.create_window(205, 366, window=self.btn_install, width=290, height=40)
        self.canvas.create_window(500, 366, window=self.btn_rollback, width=260, height=40)

        self.btn_play = tk.Button(
            self.root, text="▶  Запустить игру", command=self._on_launch_game,
            bg="#0f766e", fg="#ffffff", activebackground="#0d9488", activeforeground="#ffffff",
            bd=0, font=("Segoe UI Semibold", 11), cursor="hand2"
        )
        self.btn_launcher = tk.Button(
            self.root, text="🚀  Открыть лаунчер", command=self._on_launch_launcher,
            bg="#312e81", fg="#e0e7ff", activebackground="#4338ca", activeforeground="#ffffff",
            bd=0, font=("Segoe UI Semibold", 10), cursor="hand2"
        )
        self.canvas.create_window(205, 420, window=self.btn_play, width=290, height=40)
        self.canvas.create_window(500, 420, window=self.btn_launcher, width=260, height=40)

        self.chk_min = tk.Checkbutton(
            self.root, text="Сворачивать в трей после запуска игры", variable=self.minimize_on_launch,
            bg="#0d1326", fg="#a8c7e8", selectcolor="#162447", activebackground="#0d1326",
            activeforeground="#ffffff", bd=0, highlightthickness=0, font=("Segoe UI", 8), cursor="hand2"
        )
        self.canvas.create_window(195, 462, window=self.chk_min)

        self.canvas.create_text(
            self.W // 2, 488, text="VStringPool ~99.7% RU  ·  Static UI (LZ4HC-12)  ·  Segoe UI · Работает в трее Windows",
            fill="#7a99bd", font=("Segoe UI", 8)
        )

    def _refresh_status(self):
        path = self.path_var.get().strip()
        text, color, _ = detect_patch_status(path)
        self.canvas.itemconfig(self.patch_badge_id, text=text, fill=color)
        self._refresh_game_version_status(path)

    def _refresh_game_version_status(self, path):
        installed = installed_game_version(Path(path)) if path else None
        latest = self._latest_game_version
        text, color = "", "#93c5fd"
        if path and (Path(path) / "AzurPromiliaJP.exe").is_file():
            if installed:
                text = f"Версия игры: {installed}"
            else:
                text = "Установленная версия игры не определена"
            if self._checking_game_version:
                text += " · Проверяем обновления…"
            elif installed and latest:
                if game_version_key(latest) > game_version_key(installed):
                    text += f" · Обновите игру до {latest}"
                    color = "#fb923c"
                else:
                    text += " · Обновление не требуется"
            elif self._game_version_check_finished and not latest:
                text += " · Yostar: проверка недоступна"
        self.canvas.itemconfig(self.game_version_id, text=text, fill=color)

    def _browse(self):
        d = filedialog.askdirectory(title="Выберите папку игры AZUPRO_JP")
        if d:
            self.path_var.set(d)
            self._check_game_version()

    def _set_progress(self, pct: float, text: str):
        self.root.after(0, self._apply_progress_ui, pct, text)

    def _apply_progress_ui(self, pct: float, text: str):
        self.target_progress = max(0.0, min(100.0, float(pct)))
        self.canvas.itemconfig(self.status_id, text=text)
        self.canvas.itemconfig(self.pct_id, text=f"{int(self.target_progress)}%")

    def _animate(self):
        if abs(self.progress_val - self.target_progress) > 0.2:
            self.progress_val += (self.target_progress - self.progress_val) * 0.22
        else:
            self.progress_val = self.target_progress

        full_w = (self.bar_x2 - self.bar_x1) - 2
        cur_w = int(full_w * (self.progress_val / 100.0))
        self.canvas.coords(self.bar_fill, self.bar_x1 + 1, self.bar_y1 + 1, self.bar_x1 + 1 + cur_w, self.bar_y2 - 1)

        if self.busy and cur_w > 24:
            self.shimmer_x = (self.shimmer_x + 7) % max(cur_w, 1)
            gx1 = self.bar_x1 + 1 + self.shimmer_x
            gx2 = min(gx1 + 36, self.bar_x1 + 1 + cur_w)
            self.canvas.coords(self.bar_glow, gx1, self.bar_y1 + 1, gx2, self.bar_y2 - 1)
        else:
            self.canvas.coords(self.bar_glow, 0, 0, 0, 0)

        self.root.after(25, self._animate)

    def _set_busy(self, busy: bool):
        self.busy = busy
        st = "disabled" if busy else "normal"
        self.btn_install.config(state=st)
        self.btn_rollback.config(state=st)
        self.btn_browse.config(state=st)
        self.path_entry.config(state=st)
        self.btn_play.config(state=st)
        self.btn_launcher.config(state=st)

    def _run_worker(self, fn, done_title: str, on_success=None, silent: bool = False):
        path_str = self.path_var.get().strip()
        if not path_str or not Path(path_str).is_dir():
            if not silent:
                messagebox.showwarning("Путь не указан", "Укажите существующую папку с игрой (AZUPRO_JP).")
            return
        if is_game_running():
            if not silent:
                messagebox.showwarning("Игра запущена", "Сначала закройте AzurPromiliaJP.exe, затем повторите.")
            return
        self._set_busy(True)
        self.progress_val = 0.0
        self.target_progress = 0.0

        def worker():
            try:
                fn(Path(path_str), self._set_progress)
                if on_success:
                    self.root.after(0, lambda: (self._refresh_status(), on_success()))
                elif silent:
                    self.root.after(0, self._refresh_status)
                else:
                    self.root.after(0, lambda: (self._refresh_status(), messagebox.showinfo(done_title, "Операция успешно завершена!")))
            except Exception as ex:
                msg = str(ex)
                if silent:
                    self.root.after(0, lambda: (self._refresh_status(), self._apply_progress_ui(0, f"Ошибка авто-патча: {msg[:60]}")))
                else:
                    self.root.after(0, lambda: (self._refresh_status(), self._apply_progress_ui(0, f"Ошибка: {msg[:70]}"), messagebox.showerror("Ошибка", msg)))
            finally:
                self.root.after(0, lambda: self._set_busy(False))

        threading.Thread(target=worker, daemon=True).start()

    def _start_game_version_check(self):
        self.game_update_info = None
        path_str = self.path_var.get().strip()
        if not path_str or not Path(path_str).is_dir():
            return

        def worker():
            try:
                res = check_yostar_game_version(Path(path_str))
                if res:
                    local_v, latest_v, need_upd = res
                    if need_upd:
                        self.game_update_info = (local_v, latest_v)
                        self.root.after(
                            0,
                            lambda: self._apply_progress_ui(
                                0, f"⚠ Доступно обновление игры ({local_v} → {latest_v}). Откройте лаунчер!"
                            ),
                        )
            except Exception:
                pass

        threading.Thread(target=worker, daemon=True).start()

    def _notify_tray(self, title: str, message: str):
        if self.tray_icon is not None:
            try:
                self.tray_icon.notify(message, title)
            except Exception:
                pass

    @staticmethod
    def _was_patch_wanted(game_dir_str: str) -> bool:
        try:
            sf = Path(game_dir_str) / "AzurPromiliaJP_Data" / "_ENPatchBackup" / "_ru_patch_state.json"
            if sf.is_file():
                return bool(json.loads(sf.read_text(encoding="utf-8")).get("installed"))
        except Exception:
            pass
        return False

    def _start_hotfix_watcher(self):
        def loop():
            while True:
                time.sleep(8)
                try:
                    if self.busy:
                        continue
                    path_str = self.path_var.get().strip()
                    if not path_str or not (Path(path_str) / "AzurPromiliaJP_Data").is_dir():
                        continue
                    if not self._was_patch_wanted(path_str):
                        self._hotfix_notified = False
                        continue
                    _, _, is_installed = detect_patch_status(path_str)
                    if is_installed:
                        self._hotfix_notified = False
                        continue
                    if is_game_running():
                        if not self._hotfix_notified:
                            self._hotfix_notified = True
                            self.root.after(0, lambda: (
                                self._refresh_status(),
                                self._apply_progress_ui(0, "⚠ Хотфикс обновил файлы! Закройте игру для авто-патча."),
                                self._notify_tray(
                                    "Обнаружено обновление файлов игры!",
                                    "Хотфикс сбросил русский язык. Закройте игру — патчер сам переустановит перевод.",
                                ),
                            ))
                    else:
                        self._hotfix_notified = False
                        self.root.after(0, self._auto_repatch_after_hotfix)
                except Exception:
                    pass

        threading.Thread(target=loop, daemon=True).start()

    def _auto_repatch_after_hotfix(self):
        if self.busy or is_game_running():
            return
        path_str = self.path_var.get().strip()
        if not path_str or not self._was_patch_wanted(path_str):
            return
        _, _, is_installed = detect_patch_status(path_str)
        if is_installed:
            return
        self._apply_progress_ui(5, "Файлы игры обновились — автоматическая переустановка перевода...")
        self._run_worker(
            install_russian_patch,
            "Перевод восстановлен",
            on_success=lambda: (
                self._apply_progress_ui(100, "✓ Перевод автоматически восстановлен после обновления игры!"),
                self._notify_tray(
                    "Русский перевод восстановлен ✦",
                    "Файлы игры обновились — патчер автоматически переустановил перевод. Можно запускать игру!",
                ),
            ),
            silent=True,
        )

    def _auto_apply_on_new_version(self):
        cfg = load_user_config()
        last_ver = str(cfg.get("last_patcher_version") or "").strip()
        if last_ver == APP_VERSION:
            return
        cfg["last_patcher_version"] = APP_VERSION
        save_user_config(cfg)
        path_str = self.path_var.get().strip()
        if not path_str or not (Path(path_str) / "AzurPromiliaJP_Data").is_dir():
            return
        if is_game_running() or self.busy:
            return
        self._apply_progress_ui(5, f"Обновление патчера до v{APP_VERSION} — авто-установка перевода...")
        self._run_worker(install_russian_patch, f"Перевод обновлён до v{APP_VERSION}")

    def _start_update_check(self):
        def worker():
            try:
                res = check_github_update()
                if res:
                    tag, url, body = res
                    self.root.after(0, lambda: self._show_update_available(tag, url, body))
            except Exception:
                pass

        threading.Thread(target=worker, daemon=True).start()

    def _show_update_available(self, tag: str, url: str, body: str = ""):
        self.update_info = (tag, url, body)
        self.btn_update.config(text=f"⬇ Обновить до {tag}")
        if self.update_btn_win is None:
            self.update_btn_win = self.canvas.create_window(self.W - 200, 40, window=self.btn_update, width=130, height=24)

    @staticmethod
    def _clean_md_lines(body: str) -> list[str]:
        lines = []
        for raw in (body or "").splitlines():
            s = raw.strip()
            if not s:
                continue
            if s.startswith("#"):
                s = s.lstrip("#").strip()
                if s.lower().startswith("что нового"):
                    continue
            s = s.replace("**", "").replace("`", "")
            if s.startswith("- "):
                s = "• " + s[2:]
            elif s.startswith("> "):
                s = "ℹ " + s[2:]
            lines.append(s)
        return lines

    def _open_changelog(self):
        if self.changelog_win is not None and self.changelog_win.winfo_exists():
            self.changelog_win.lift()
            self.changelog_win.focus_force()
            return

        win = tk.Toplevel(self.root)
        self.changelog_win = win
        win.title(f"История изменений — Azur Promilia RU")
        win.configure(bg="#0d1326")
        w, h = 560, 420
        rx = self.root.winfo_x() + (self.W - w) // 2
        ry = self.root.winfo_y() + (self.H - h) // 2
        win.geometry(f"{w}x{h}+{max(0, rx)}+{max(0, ry)}")
        win.resizable(True, True)
        win.minsize(440, 300)
        enable_dark_titlebar(win)

        hdr = tk.Frame(win, bg="#111c3a", height=42)
        hdr.pack(fill="x")
        tk.Label(
            hdr, text="✦  ИСТОРИЯ ИЗМЕНЕНИЙ (CHANGELOG)", bg="#111c3a", fg="#f0d38c",
            font=("Segoe UI Semibold", 10), padx=14, pady=10
        ).pack(side="left")
        status_lbl = tk.Label(
            hdr, text="Загрузка с GitHub...", bg="#111c3a", fg="#7aa2c9",
            font=("Segoe UI", 8), padx=12
        )
        status_lbl.pack(side="right")

        body_frame = tk.Frame(win, bg="#0d1326", padx=12, pady=10)
        body_frame.pack(fill="both", expand=True)

        scroll = tk.Scrollbar(body_frame)
        scroll.pack(side="right", fill="y")

        txt = tk.Text(
            body_frame, wrap="word", bg="#0a1022", fg="#dceeff", relief="flat",
            font=("Segoe UI", 9), padx=12, pady=10, spacing1=2, spacing3=4,
            yscrollcommand=scroll.set, highlightthickness=1, highlightbackground="#264573"
        )
        txt.pack(side="left", fill="both", expand=True)
        scroll.config(command=txt.yview)

        txt.tag_config("ver", foreground="#f0d38c", font=("Segoe UI Semibold", 11))
        txt.tag_config("cur", foreground="#4ade80", font=("Segoe UI Semibold", 9))
        txt.tag_config("date", foreground="#7aa2c9", font=("Segoe UI", 9))
        txt.tag_config("bullet", foreground="#e6f2ff", font=("Segoe UI", 9), lmargin1=8, lmargin2=20)
        txt.tag_config("sep", foreground="#223b66", font=("Segoe UI", 8))

        def render(entries: list[tuple[str, str, str]], source_text: str):
            if not win.winfo_exists():
                return
            txt.config(state="normal")
            txt.delete("1.0", "end")
            for idx, (tag, pub, body) in enumerate(entries):
                if idx > 0:
                    txt.insert("end", "─" * 58 + "\n", "sep")
                txt.insert("end", f"{tag}", "ver")
                if parse_semver(tag) == parse_semver(APP_VERSION):
                    txt.insert("end", "  (установлена)", "cur")
                if pub:
                    txt.insert("end", f"   ·   {pub}", "date")
                txt.insert("end", "\n")
                for line in self._clean_md_lines(body):
                    txt.insert("end", f"{line}\n", "bullet")
                txt.insert("end", "\n")
            txt.config(state="disabled")
            status_lbl.config(text=source_text)

        render(LOCAL_CHANGELOG, "Загрузка с GitHub...")

        def fetch_worker():
            try:
                gh_entries = fetch_github_changelog()
                if gh_entries:
                    self.root.after(0, lambda: render(gh_entries, "GitHub Releases ✓"))
                else:
                    self.root.after(0, lambda: status_lbl.config(text="Встроенная история") if win.winfo_exists() else None)
            except Exception:
                self.root.after(0, lambda: status_lbl.config(text="Офлайн-история") if win.winfo_exists() else None)

        threading.Thread(target=fetch_worker, daemon=True).start()

        ftr = tk.Frame(win, bg="#0d1326", pady=8)
        ftr.pack(fill="x")
        tk.Button(
            ftr, text="Закрыть", command=win.destroy, bg="#1e3c72", fg="#ffffff",
            activebackground="#2a5298", activeforeground="#ffffff", bd=0,
            font=("Segoe UI Semibold", 9), width=14, pady=4, cursor="hand2"
        ).pack()

    def _finish_update_exit(self):
        self._quit_app()

    def _on_launch_game(self):
        if self.busy:
            return
        path_str = self.path_var.get().strip()
        if not path_str or not Path(path_str).is_dir():
            self._restore_from_tray()
            messagebox.showwarning("Путь не указан", "Укажите папку с игрой (AZUPRO_JP).")
            return
        game_dir = Path(path_str)
        game_exe = game_dir / "AzurPromiliaJP.exe"
        if not game_exe.is_file():
            self._restore_from_tray()
            messagebox.showwarning("Файл не найден", f"Не найден файл игры:\n{game_exe}")
            return
        if is_game_running():
            self._restore_from_tray()
            messagebox.showinfo("Игра уже запущена", "AzurPromiliaJP.exe уже работает.")
            return

        self._pending_game_launch = path_str
        self._check_game_version()

    def _check_game_version(self):
        path = self.path_var.get().strip()
        if self._checking_game_version or not path or not (Path(path) / "AzurPromiliaJP.exe").is_file():
            return
        self._checking_game_version = True
        self._refresh_game_version_status(path)

        def worker():
            remember_legacy_patch_files(Path(path))
            latest = fetch_latest_game_version()
            try:
                self.root.after(0, self._finish_game_version_check, path, latest)
            except (RuntimeError, tk.TclError):
                pass

        threading.Thread(target=worker, daemon=True).start()

    def _finish_game_version_check(self, checked_path, latest):
        self._checking_game_version = False
        self._game_version_check_finished = True
        self._latest_game_version = latest
        path = self.path_var.get().strip()
        play_requested = self._pending_game_launch == path
        self._pending_game_launch = None
        self._refresh_status()
        if self.busy or not path or (not play_requested and checked_path != path):
            return
        game_dir = Path(path)
        if not (game_dir / "AzurPromiliaJP.exe").is_file():
            return
        installed = installed_game_version(game_dir)
        if latest and installed and game_version_key(latest) > game_version_key(installed):
            update = (game_dir, latest)
            if self._opened_game_update != update or play_requested:
                self._restore_from_tray()
                if self._on_launch_launcher(official_only=True):
                    self._opened_game_update = update
                    self._apply_progress_ui(0, f"Обновите игру до {latest} в лаунчере Yostar.")
                    messagebox.showinfo(
                        "Обновите игру",
                        f"Установлена версия {installed}. Доступна версия {latest}.\n\n"
                        "Лаунчер Yostar открыт. Обновите игру в лаунчере, затем вернитесь в патчер.",
                        parent=self.root,
                    )
            return
        if not play_requested:
            return
        if not latest or not installed:
            self._restore_from_tray()
            use_launcher = messagebox.askyesnocancel(
                "Не удалось проверить версию игры",
                "Да — открыть лаунчер Yostar для проверки.\n"
                "Нет — запустить установленную игру.\n"
                "Отмена — вернуться к патчеру.",
                parent=self.root,
            )
            if use_launcher is not False:
                if use_launcher:
                    self._on_launch_launcher()
                return
        self._launch_checked_game(game_dir)

    def _launch_checked_game(self, game_dir):
        if is_game_running():
            self._restore_from_tray()
            messagebox.showinfo("Игра уже запущена", "AzurPromiliaJP.exe уже работает.")
            return
        game_exe = game_dir / "AzurPromiliaJP.exe"
        launch_params = get_game_launch_params(game_dir)

        def do_launch():
            try:
                launch_exe_windows(game_exe, params=launch_params)
                self._apply_progress_ui(100, "Игра запущена! Приятной игры ✦")
                if self.minimize_on_launch.get():
                    self.root.after(600, self._hide_to_tray)
            except Exception as ex:
                self._restore_from_tray()
                messagebox.showerror("Ошибка запуска игры", str(ex))

        _, _, is_installed = detect_patch_status(str(game_dir))
        if not is_installed:
            if self._was_patch_wanted(str(game_dir)):
                self._apply_progress_ui(5, "Файлы игры обновились — авто-переустановка перевода перед запуском...")
                self._run_worker(install_russian_patch, "Установка завершена", on_success=do_launch, silent=True)
                return
            self._restore_from_tray()
            ans = messagebox.askyesnocancel(
                "Русский патч не установлен",
                "Русский перевод сейчас не установлен.\n\n"
                "• Да — установить русский перевод и сразу запустить игру\n"
                "• Нет — запустить игру как есть (JP)",
            )
            if ans is None:
                return
            if ans:
                self._run_worker(install_russian_patch, "Установка завершена", on_success=do_launch)
                return
        do_launch()

    def _on_launch_launcher(self, *, official_only=False):
        if self.busy:
            return False
        path_str = self.path_var.get().strip()
        game_dir = Path(path_str) if path_str else Path(auto_detect_game_dir() or ".")
        launcher_exe = find_launcher_exe(game_dir, official_only=official_only)
        if not launcher_exe:
            self._restore_from_tray()
            picked = filedialog.askopenfilename(
                title="Укажите файл лаунчера Yostar (AZUPRO_JP_Gamelauncher.exe)",
                filetypes=[("Исполняемые файлы", "*.exe")],
            )
            if not picked:
                return False
            launcher_exe = Path(picked)
            if official_only and launcher_exe.name.casefold() != YOSTAR_LAUNCHER_EXE.casefold():
                messagebox.showwarning("Лаунчер Yostar", f"Выберите файл {YOSTAR_LAUNCHER_EXE}.", parent=self.root)
                return False
            cfg = load_user_config()
            cfg["launcher_exe"] = str(launcher_exe)
            save_user_config(cfg)
        try:
            launch_exe_windows(launcher_exe)
            self._apply_progress_ui(0, f"Лаунчер запущен ({launcher_exe.name}).")
            return True
        except Exception as ex:
            self._restore_from_tray()
            messagebox.showerror("Ошибка запуска лаунчера", str(ex))
            return False

    def _on_update(self):
        if not self.update_info or self.busy:
            return
        tag, url, body = self.update_info
        notes_lines = self._clean_md_lines(body)[:6]
        notes_preview = ("\n\nЧто нового:\n" + "\n".join(notes_lines)) if notes_lines else ""
        if not messagebox.askyesno(
            "Обновление доступно",
            f"Найдена новая версия {tag} на GitHub.{notes_preview}\n\nСкачать и перезапустить патчер сейчас?",
        ):
            return
        self._set_busy(True)
        self.progress_val = 0.0
        self.target_progress = 0.0

        def worker():
            try:
                download_and_apply_update(url, self._set_progress)
                self.root.after(200, self._finish_update_exit)
            except Exception as ex:
                msg = str(ex)
                self.root.after(0, lambda: (self._apply_progress_ui(0, f"Ошибка обновления: {msg[:60]}"), messagebox.showerror("Ошибка обновления", msg), self._set_busy(False)))

        threading.Thread(target=worker, daemon=True).start()

    def _on_install(self):
        path = self.path_var.get().strip()
        installed = installed_game_version(Path(path)) if path else None
        latest = self._latest_game_version
        if installed and latest and game_version_key(latest) > game_version_key(installed):
            self._apply_progress_ui(0, f"Сначала обновите игру до {latest} в лаунчере Yostar.")
            self._check_game_version()
            return
        self._run_worker(install_russian_patch, "Установка завершена")

    def _on_rollback(self):
        self._run_worker(rollback_to_jp, "Откат завершён")


def main():
    mutex = ensure_single_instance()
    root = tk.Tk()
    PatcherApp(root, mutex=mutex)
    root.mainloop()


if __name__ == "__main__":
    main()
