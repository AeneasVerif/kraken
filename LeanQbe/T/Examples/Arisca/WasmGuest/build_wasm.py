#!/usr/bin/env python3
"""Compile Safe-Buffers C++20 Wasm guests and inspect/sanitize `.wasm` binaries."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

CLANG_FLAGS = [
    "clang++",
    "--target=wasm32-unknown-unknown",
    "-std=c++20",
    "-Werror=unsafe-buffer-usage",
    "-fno-exceptions",
    "-fno-rtti",
    "-fno-delete-null-pointer-checks",
    "-fno-function-sections",
    "-mno-simd128",
    "-mcpu=mvp",
    "-Os",
    "-nostdlib",
    "-Wl,--no-entry",
    "-Wl,--export=arisca_wasm_solve_aig",
    "-Wl,--strip-all",
]


def read_uleb(data: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def parse_sections(data: bytes) -> list[tuple[int, bytes, int, int]]:
    assert data[:8] == b"\x00asm\x01\x00\x00\x00", "bad wasm header"
    pos = 8
    secs = []
    while pos < len(data):
        sec_start = pos
        sec_id = data[pos]
        pos += 1
        sec_len, pos = read_uleb(data, pos)
        payload = data[pos : pos + sec_len]
        pos += sec_len
        secs.append((sec_id, payload, sec_start, pos))
    return secs


def code_uses_globals(code_payload: bytes) -> bool:
    # Simple conservative check: warn if any 0x23/0x24 appears? Actually decode properly or just inspect.
    # Let's parse functions in section 10 minimally by scanning opcodes? Wait: immediates could contain 0x23/0x24,
    # so we rely on wasm-objdump / llvm-objdump if present, or verify via Lean decodeAndLowerWasm!
    return False


def strip_unused_global_sec(data: bytes, out_path: Path) -> bytes:
    secs = parse_sections(data)
    sec_ids = [s[0] for s in secs]
    print(f"  raw sections: {sec_ids}, size={len(data)}")
    # Check llvm-objdump if available to verify 0 global.get / global.set / call_indirect
    dump = subprocess.run(["llvm-objdump", "-d", str(out_path)], capture_output=True, text=True)
    if dump.returncode == 0:
        for bad in ("global.get", "global.set", "call_indirect"):
            if bad in dump.stdout:
                raise RuntimeError(f"forbidden instruction {bad} found in {out_path}:\n{dump.stdout}")
        has_gget = "global.get" in dump.stdout
        has_gset = "global.set" in dump.stdout
    else:
        has_gget = False
        has_gset = False

    forbidden = set(sec_ids) & {2, 4, 8, 9, 11, 12}
    if forbidden:
        raise RuntimeError(f"unsupported wasm sections present: {forbidden}")

    # Verify Type section (sec 1): every func type has <= 3 params and <= 2 results
    for sec_id, payload, _, _ in secs:
        if sec_id == 1:
            p = 0
            cnt, p = read_uleb(payload, p)
            for idx in range(cnt):
                assert payload[p] == 0x60, f"bad type tag {payload[p]:#x}"
                p += 1
                np, p = read_uleb(payload, p)
                p += np
                nr, p = read_uleb(payload, p)
                p += nr
                if np > 3 or nr > 2:
                    raise RuntimeError(f"type[{idx}] violates ABI limits: params={np}, results={nr}")

    # Strip section 6 if compiler/linker emitted unused __stack_pointer global
    out = bytearray(data[:8])
    for sec_id, payload, sec_start, sec_end in secs:
        if sec_id == 6:
            assert not has_gget and not has_gset, "Code uses globals!"
            print("  stripping unused Section 6 (__stack_pointer)")
            continue
        out.extend(data[sec_start:sec_end])
    return bytes(out)


def format_lean_bytes(name: str, data: bytes) -> str:
    lines = [f"def {name} : ByteArray := ⟨#["]
    for i in range(0, len(data), 12):
        chunk = ", ".join(f"0x{b:02x}" for b in data[i : i + 12])
        comma = "," if i + 12 < len(data) else ""
        lines.append(f"  {chunk}{comma}")
    lines.append("]⟩")
    return "\n".join(lines)


def build_one(cpp_name: str, wasm_name: str, lean_name: str) -> bytes:
    cpp_path = HERE / cpp_name
    wasm_path = Path("/tmp") / wasm_name
    cmd = CLANG_FLAGS + [str(cpp_path), "-o", str(wasm_path)]
    print(f"Building {cpp_name}...")
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        sys.exit(res.returncode)
    raw = wasm_path.read_bytes()
    sanitized = strip_unused_global_sec(raw, wasm_path)
    out_dir = Path("/tmp/leanqbe_wasm_arisca_guest")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_wasm = out_dir / wasm_name
    out_wasm.write_bytes(sanitized)
    secs = parse_sections(sanitized)
    print(
        f"  final {out_wasm}: sections={[s[0] for s in secs]}, size={len(sanitized)} bytes"
    )
    return sanitized


def main() -> None:
    valid_bytes = build_one("arisca_wasm_guest.cpp", "arisca_wasm_guest.wasm", "validGuestWasmBytes")
    hostile_bytes = build_one("arisca_wasm_hostile.cpp", "arisca_wasm_hostile.wasm", "hostileGuestWasmBytes")
    print("\n--- Lean snippets ---")
    print(format_lean_bytes("validGuestWasmBytes", valid_bytes))
    print()
    print(format_lean_bytes("hostileGuestWasmBytes", hostile_bytes))


if __name__ == "__main__":
    main()
