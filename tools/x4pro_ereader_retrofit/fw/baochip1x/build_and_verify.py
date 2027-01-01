#!/usr/bin/env python3
"""Build RV32IMAC Two-Hop Signed Stage-A `bao_boot0_rom.{elf,bin}` (0x6006_0000..0x6006_7FFF, <= 32 KiB) &
externally-signed Stage-B `bao_x4p_firmware.{elf,bin}` (0x6006_8000, entry 0x6006_8300, _start 0x6006_8400)
for BaoInk-X4P Rev K (`K3`+`K4`+`K5`+`K6`), and dynamically verify (`R1-H13`, `R1-M30`, `R1-L23r`,
`R1-L24r`, `R2K-H1 (a)+(b)`, `R2K-L2 (1)-(4)`, `R2K-L3`):
  - ZERO silent simulation-key fallback: `python3 build_and_verify.py` without `--dev-sim-keys` or
    explicit `BAO_STAGE_A_SIGN_KEY_FILE` + `BAO_STAGE_B_SIGN_KEY_FILE` fails closed (`exit != 0`)!
  - `make` fails closed on ALL non-`clean` goals (including `make bao_boot0_rom.elf` / `make bao_x4p_firmware.elf`)
    when keys are unset and leaves ZERO unsigned `.bin` or unpatched `.elf` artifacts!
  - Exact 768 B (`0x300`) `betrusted-io/xous-core` `SignatureInFlash` (`Ed25519ph`, `_jal = 0x3000006F`,
    `.text.entry = 0x1000006F` -> `+0x400`):
      * Hop 1 (`bao_boot0_rom.bin`, `Loader = 4`): outer `signature[64]` verified under `boot1` Slot 3
        `developer::PUB` (`1c9beae3...58bb`, `"dev "`) (or OEM countersign key), while `pubkeys[0]`
        embeds `{ 3d595cf7...4d8f, "x4p1" }` and `pubkeys[1..3]` are zeroed!
      * Hop 2 (`bao_x4p_firmware.bin`, `App = 0x100000`): `signature[64]` verified under
        `Stage-A.pubkeys[0]` (`3d595cf7...4d8f`, `"x4p1"`), rejecting `developer::PUB` & RFC 8032 Test-1!
  - Hard 37-CSR `VexRiscvAxi4` (`CsrTrap.lean`, `CsrId.all`) Disassembly Whitelist Gate across BOTH ELFs:
    `0` PMP CSRs (`0x3A0..0x3BF`), `0` unimplemented CSRs -> `0` illegal-CSR traps on silicon!
  - `0` RRAM-writer symbols (`bao_rram_write_32b_staged`, `bao_boot0_program_stage_b_rram`,
    `bao_boot0_commit_anti_rollback`) and `0` RRC `0x4000_0000` stores linked in Stage-B `bao_x4p_firmware.elf`!
  - 7/7 silicon-verified RV32IM kernel ByteArrays from Lean M1+M8 proofs appear verbatim in BOTH `.bin`s
  - 100.0% of public driver functions in `bao_*.h` are linked across shipped ELFs (`llvm-nm`)
  - 23/23 ASan+UBSan host suites pass from BOTH `fw/baochip1x` AND `/tmp` (`argv[0]`-relative!)
  - Dynamically computed `firmware_verification.json` & `bao_driver_verification.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

FW_DIR = Path(__file__).resolve().parent
PROJ_ROOT = FW_DIR.parent.parent
BIN_DIR = PROJ_ROOT / "bin"
PROOFS_BAO_DIR = PROJ_ROOT / "proofs" / "baochip1x"
BUILD_DIR = FW_DIR / "build"

sys.path.insert(0, str(FW_DIR))
import sign_bao_image as signer_mod  # noqa: E402

SIM_SCRATCH_DIR = Path(
    "/usr/local/google/home/andreser/.gemini/jetski/brain/"
    "9217836e-79b7-40b9-adeb-a3b602e43eb6/scratch"
)
SIM_STAGE_A_BOOT1_DEV_KEY_PATH = SIM_SCRATCH_DIR / "xous_bao1x_boot1_dev_key.json"
SIM_STAGE_B_EXT_HSM_KEY_PATH = SIM_SCRATCH_DIR / "hsm_sim_ed25519_key.json"

# Exact 37-entry `VexRiscvAxi4` architectural CSR table from
# `LeanQbe/T/Examples/Quartz/Bao1x/Arch/VexRiscv/CsrTrap.lean` (`CsrId.all` / `CsrId.addr12`, lines 325-358).
# ZERO PMP CSRs (`0x3A0..0x3BF`) exist in taped-out Baochip-1x `VexRiscvAxi4`!
VEXRISCV_AXI4_CSRID_ALL: dict[int, str] = {
    0x100: "sstatus",
    0x104: "sie",
    0x105: "stvec",
    0x140: "sscratch",
    0x141: "sepc",
    0x142: "scause",
    0x143: "stval",
    0x144: "sip",
    0x180: "satp",
    0x300: "mstatus",
    0x301: "misa",
    0x302: "medeleg",
    0x303: "mideleg",
    0x304: "mie",
    0x305: "mtvec",
    0x340: "mscratch",
    0x341: "mepc",
    0x342: "mcause",
    0x343: "mtval",
    0x344: "mip",
    0x9C0: "sExtIrqMask",
    0xB00: "mcycle",
    0xB02: "minstret",
    0xB80: "mcycleh",
    0xB82: "minstreth",
    0xBC0: "mExtIrqMask",
    0xC00: "cycle",
    0xC02: "instret",
    0xC80: "cycleh",
    0xC82: "instreth",
    0xCC0: "customCc0",
    0xDC0: "sExtIrqPend",
    0xF11: "mvendorid",
    0xF12: "marchid",
    0xF13: "mimpid",
    0xF14: "mhartid",
    0xFC0: "mExtIrqPend",
}
assert len(VEXRISCV_AXI4_CSRID_ALL) == 37
assert all(not (0x3A0 <= addr <= 0x3BF) for addr in VEXRISCV_AXI4_CSRID_ALL)

STAGE_B_FORBIDDEN_RRAM_WRITER_SYMS = (
    "bao_rram_write_32b_staged",
    "bao_boot0_program_stage_b_rram",
    "bao_boot0_commit_anti_rollback",
    "nv_arb_write_and_verify_slot",
)

CLANG = str(BIN_DIR / "clang")
LLD = str(BIN_DIR / "ld.lld")
LLVM_OBJCOPY = str(BIN_DIR / "llvm-objcopy")
LLVM_SIZE = str(BIN_DIR / "llvm-size")
LLVM_OBJDUMP = str(BIN_DIR / "llvm-objdump")
LLVM_NM = (
    str(BIN_DIR / "llvm-nm")
    if (BIN_DIR / "llvm-nm").exists()
    else ("/usr/lib/llvm-21/bin/llvm-nm" if Path("/usr/lib/llvm-21/bin/llvm-nm").exists() else "nm")
)
SIGNER = str(FW_DIR / "sign_bao_image.py")

STRICT_WARN_FLAGS = [
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wconversion",
    "-Wsign-conversion",
    "-Wshadow",
    "-Wmissing-prototypes",
]

RV32_CFLAGS = [
    "--target=riscv32",
    "-march=rv32imac",
    "-mabi=ilp32",
    "-Os",
    *STRICT_WARN_FLAGS,
    "-ffreestanding",
    "-nostdlib",
    "-fno-builtin",
    "-ffunction-sections",
    "-fdata-sections",
    f"-I{FW_DIR}",
]

DRIVER_HEADERS = [
    "bao_ed25519.h",
    "bao_boot_stage.h",
    "bao_boot0_rom.h",
    "bao_epd_driver.h",
    "bao_i2c_sensors.h",
    "bao_sd_spi_bio_dma.h",
    "bao_usb_msc_udc.h",
    "bao_fat32.h",
    "bao_frontlight_wifi_companion.h",
    "bao_ereader_policy.h",
]

VERIFIED_KERNEL_SPECS = [
    ("cw2017MvKernelBytes", "bao_verified_cw2017_mv", "BaoX4ProSiliconKernelsProof.lean"),
    ("flWarmCoolSplitKernelBytes", "bao_verified_fl_warm_cool_split", "BaoX4ProSiliconKernelsProof.lean"),
    ("mscLbaBoundsKernelBytes", "bao_verified_msc_lba_bounds", "BaoX4ProSiliconKernelsProof.lean"),
    ("gt911TransformKernelBytes", "bao_verified_gt911_transform", "BaoX4ProSiliconKernelsProof.lean"),
    ("ctEq4WordsKernelBytes", "bao_verified_ct_eq4_words", "BaoX4ProBootSiliconKernelsProof.lean"),
    ("bootHdrGateKernelBytes", "bao_verified_boot_hdr_gate", "BaoX4ProBootSiliconKernelsProof.lean"),
    ("wdtReloadKernelBytes", "bao_verified_wdt_reload", "BaoX4ProBootSiliconKernelsProof.lean"),
]


def run_checked(cmd, cwd=None, env=None):
    res = subprocess.run(
        cmd,
        cwd=str(cwd or FW_DIR),
        env=env,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        sys.stderr.write(f"CMD FAILED: {' '.join(cmd)}\n{res.stdout}\n{res.stderr}\n")
        sys.exit(res.returncode)
    warn_lines = [
        ln for ln in (res.stderr or "").splitlines()
        if "warning:" in ln.lower()
    ]
    return res.stdout, len(warn_lines)


def parse_llvm_size_berkeley(text):
    rows = {}
    for line in text.strip().splitlines()[1:]:
        parts = line.split()
        if len(parts) >= 6:
            rows[os.path.basename(parts[5])] = {
                "text": int(parts[0]),
                "data": int(parts[1]),
                "bss": int(parts[2]),
                "dec": int(parts[3]),
            }
    return rows


def parse_llvm_size_sysv(text):
    sections = {}
    for line in text.strip().splitlines():
        m = re.match(r"^(\.\S+)\s+(\d+)\s+(\d+)$", line.strip())
        if m:
            sections[m.group(1)] = {
                "size_bytes": int(m.group(2)),
                "addr_hex": f"0x{int(m.group(3)):08X}",
            }
    return sections


def extract_u32_array(c_path, sym_name):
    src = Path(c_path).read_text(encoding="utf-8")
    m = re.search(rf"{sym_name}\[[^\]]*\]\s*=\s*\{{([^}}]+)\}}", src, re.S)
    assert m, f"Array {sym_name} not found in {c_path}"
    return [int(tok, 16) for tok in re.findall(r"0x[0-9A-Fa-f]+", m.group(1))]


def check_bio_well_formed(words):
    violations = []
    for i, w in enumerate(words):
        op = w & 0x7F
        r1 = (w >> 15) & 0x1F
        r2 = (w >> 20) & 0x1F
        ren1 = op != 0x6F
        ren2 = op in (0x63, 0x23, 0x33, 0x0F)
        if (w & 3) != 3:
            violations.append(f"word[{i}]: compressed")
        if op in (0x37, 0x17, 0x0F):
            violations.append(f"word[{i}]: E1/E4 LUI/AUIPC/FENCE")
        if r1 == 20 or r2 == 20:
            violations.append(f"word[{i}]: E2/E9.2c quanta_rd")
        if (not ren2) and ren1 and (r1 == r2) and (16 <= r1 <= 19):
            violations.append(f"word[{i}]: E3 FIFO clobber")
        if op == 0x33 and ((w >> 25) & 0x7F) == 1:
            violations.append(f"word[{i}]: E5 MUL")
    return violations


def extract_lean_byte_array(lean_path: Path, def_name: str) -> bytes:
    src = lean_path.read_text(encoding="utf-8")
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*:\s*ByteArray\s*:=\s*ByteArray\.mk\s*#\[([^\]]+)\]",
        src,
        re.S,
    )
    assert m, f"Lean ByteArray '{def_name}' not found in {lean_path}"
    hex_bytes = [int(tok, 16) for tok in re.findall(r"0x[0-9A-Fa-f]+", m.group(1))]
    assert len(hex_bytes) >= 16 and (len(hex_bytes) % 4) == 0
    return bytes(hex_bytes)


def parse_nm_all_symbols(elf_path: str) -> dict[str, int]:
    out, _ = run_checked([LLVM_NM, elf_path])
    syms = {}
    for line in out.splitlines():
        parts = line.strip().split()
        if len(parts) >= 3 and re.fullmatch(r"[0-9A-Fa-f]+", parts[0]):
            syms[parts[2]] = int(parts[0], 16)
        elif len(parts) == 2:
            # Undefined symbol ('U sym') — still capture with address 0 so forbidden check catches it
            syms[parts[1]] = 0
    return syms


def parse_nm_symbols(elf_path: str) -> dict[str, int]:
    out, _ = run_checked([LLVM_NM, "--defined-only", elf_path])
    syms = {}
    for line in out.splitlines():
        parts = line.strip().split()
        if len(parts) >= 3:
            syms[parts[2]] = int(parts[0], 16)
    return syms


def extract_public_header_functions() -> list[str]:
    funcs = []
    seen = set()
    for hdr_name in DRIVER_HEADERS:
        raw_lines = []
        skip_mock = False
        for line in (FW_DIR / hdr_name).read_text(encoding="utf-8").splitlines():
            s = line.strip()
            if s.startswith("#if defined(BAO_HOST_MOCK)"):
                skip_mock = True
                continue
            if skip_mock and s.startswith("#endif"):
                skip_mock = False
                continue
            if skip_mock or s.startswith("#"):
                continue
            raw_lines.append(line)
        txt = "\n".join(raw_lines)
        txt = re.sub(r"/\*.*?\*/", "", txt, flags=re.S)
        txt = re.sub(r"//[^\n]*", "", txt)
        txt = re.sub(r'extern\s+"C"\s*\{', "", txt)
        out = []
        depth = 0
        for ch in txt:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth = max(0, depth - 1)
            elif depth == 0:
                out.append(ch)
        clean = "".join(out)
        for stmt in clean.split(";"):
            s = " ".join(stmt.strip().split())
            if not s or s.startswith("typedef") or s.startswith("extern const"):
                continue
            if "static inline" in s or "_Static_assert" in s:
                continue
            m = re.search(r"\b((?:bao|tud|dcd)_[A-Za-z0-9_]+)\s*\(", s)
            if m:
                fn = m.group(1)
                if (
                    fn not in (
                        "bao_boot0_set_mock_jump_hook",
                        "bao_boot0_set_mock_dfu_pump_hook",
                        "bao_cold_boot_sequence",
                    )
                    and fn not in seen
                ):
                    seen.add(fn)
                    funcs.append(fn)
    return funcs


def audit_disasm_vexriscv_37_csrs(disasm_txt: str, label: str) -> dict:
    """Inspect EVERY Zicsr instruction (`opcode == 0x73`, `funct3 in {1,2,3,5,6,7}`) in `llvm-objdump -d`
    against the exact 37 `CsrId.all` CSRs of taped-out Baochip-1x `VexRiscvAxi4` (`CsrTrap.lean`).
    Fails closed on ANY PMP CSR (`0x3A0..0x3BF`) or any unimplemented CSR!
    """
    zicsr_total = 0
    pmp_violations = []
    unimplemented_violations = []
    accessed_by_addr: dict[int, list[str]] = {}

    insn_re = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\b\s*(.*)$", re.I)
    for ln in disasm_txt.splitlines():
        m = insn_re.match(ln)
        if not m:
            continue
        pc = int(m.group(1), 16)
        word = int(m.group(2), 16)
        mnem = m.group(3).strip()
        if (word & 0x7F) != 0x73:
            continue
        funct3 = (word >> 12) & 0x7
        if funct3 not in (1, 2, 3, 5, 6, 7):
            continue
        zicsr_total += 1
        csr_addr = (word >> 20) & 0xFFF
        accessed_by_addr.setdefault(csr_addr, []).append(f"0x{pc:08X}: {mnem}")
        if 0x3A0 <= csr_addr <= 0x3BF:
            pmp_violations.append(f"{label} @ 0x{pc:08X}: FORBIDDEN PMP CSR 0x{csr_addr:03X} ({mnem})")
        if csr_addr not in VEXRISCV_AXI4_CSRID_ALL:
            unimplemented_violations.append(
                f"{label} @ 0x{pc:08X}: UNIMPLEMENTED VexRiscvAxi4 CSR 0x{csr_addr:03X} ({mnem})"
            )

    if re.search(r"\bpmp(?:addr|cfg)\d*\b", disasm_txt, re.I):
        pmp_violations.append(f"{label}: textual pmpaddr/pmpcfg mnemonic present in disassembly")

    accessed_csrs = [
        {
            "csr_addr_hex": f"0x{addr:03X}",
            "csr_name": VEXRISCV_AXI4_CSRID_ALL.get(addr, "UNIMPLEMENTED"),
            "in_vexriscv_csrid_all_37": addr in VEXRISCV_AXI4_CSRID_ALL,
            "instruction_count": len(sites),
            "sites": sites,
        }
        for addr, sites in sorted(accessed_by_addr.items())
    ]

    return {
        "vexriscv_axi4_csrid_all_whitelist_size": len(VEXRISCV_AXI4_CSRID_ALL),
        "zicsr_instructions_inspected": zicsr_total,
        "accessed_csrs": accessed_csrs,
        "pmp_csr_count_0x3a0_0x3bf": len(pmp_violations),
        "unimplemented_csr_count": len(unimplemented_violations),
        "pmp_violations": pmp_violations,
        "unimplemented_violations": unimplemented_violations,
        "pass": (zicsr_total > 0 and len(pmp_violations) == 0 and len(unimplemented_violations) == 0),
    }


def audit_disasm_tamper_safety(disasm_txt: str, label: str) -> dict:
    """Verify 0 loads from 0x4000_0xxx RRC config, 0 fake 0x4002_00F0, and 0 forbidden addresses."""
    violations = []
    if re.search(r"400200f0", disasm_txt, re.I):
        violations.append(f"{label}: fake 0x400200F0 reference present")

    lines = disasm_txt.splitlines()
    reg_hi: dict[str, int] = {}
    rrc_wo_stores = 0
    for ln in lines:
        if re.match(r"^[0-9a-f]+\s+<[^>]+>:", ln.strip()):
            reg_hi.clear()
            continue
        m_lui = re.search(r"\blui\s+([a-z0-9]+),\s*(0x[0-9a-f]+|\d+)", ln)
        if m_lui:
            reg_hi[m_lui.group(1)] = (int(m_lui.group(2), 0) & 0xFFFFF) << 12
            continue
        m_ld = re.search(r"\b(lw|lh|lhu|lb|lbu)\s+[a-z0-9]+,\s*(-?(?:0x[0-9a-f]+|\d+))\(([a-z0-9]+)\)", ln)
        if m_ld:
            base_reg = m_ld.group(3)
            if base_reg in reg_hi:
                addr = (reg_hi[base_reg] + int(m_ld.group(2), 0)) & 0xFFFFFFFF
                if 0x40000000 <= addr <= 0x4000FFFF:
                    violations.append(f"{label}: FORBIDDEN READ from RRC config 0x{addr:08X}: {ln.strip()}")
                if 0x40044000 <= addr <= 0x40044FFF:
                    violations.append(f"{label}: FORBIDDEN READ from EVC 0x{addr:08X}: {ln.strip()}")
                if 0x5010D000 <= addr <= 0x5010DFFF:
                    violations.append(f"{label}: FORBIDDEN READ from broken SDIO 0x{addr:08X}: {ln.strip()}")
                if addr == 0x603DB000:
                    violations.append(f"{label}: FORBIDDEN READ from OWC 0x{addr:08X}: {ln.strip()}")
        m_st = re.search(r"\b(sw|sh|sb)\s+[a-z0-9]+,\s*(-?(?:0x[0-9a-f]+|\d+))\(([a-z0-9]+)\)", ln)
        if m_st:
            base_reg = m_st.group(3)
            if base_reg in reg_hi:
                addr = (reg_hi[base_reg] + int(m_st.group(2), 0)) & 0xFFFFFFFF
                if addr == 0x40000000:
                    rrc_wo_stores += 1
                elif 0x40000004 <= addr <= 0x4000FFFF:
                    violations.append(f"{label}: FORBIDDEN WRITE to RRC 0x{addr:08X}: {ln.strip()}")
                if 0x60000000 <= addr <= 0x6005FFFF:
                    violations.append(f"{label}: FORBIDDEN WRITE to boot0/boot1 0x{addr:08X}: {ln.strip()}")
                if 0x603DA000 <= addr <= 0x603FFFFF:
                    violations.append(f"{label}: FORBIDDEN WRITE to security RRAM 0x{addr:08X}: {ln.strip()}")
        m_dst = re.search(r"\b(?:addi|add|sub|or|ori|and|andi|xor|xori|mv|li|auipc|lw|lh|lhu|lb|lbu)\s+([a-z0-9]+),", ln)
        if m_dst and m_dst.group(1) in reg_hi:
            reg_hi.pop(m_dst.group(1), None)

    return {
        "forbidden_address_violations": violations,
        "rrc_sfr_rrccr_write_only_stores": rrc_wo_stores,
        "pass": len(violations) == 0,
    }


def verify_sig_in_flash_blob(
    blob: bytes,
    expected_func_code: int,
    expected_signing_pk: bytes,
    expected_embedded_pk0: bytes,
    expected_tag0: bytes,
    label: str,
) -> dict:
    assert len(blob) > 0x400, f"{label} too small ({len(blob)} B)"
    jal_insn, sig_bytes, aad_len, aad_bytes = struct.unpack_from("<I64sI60s", blob, 0)
    (
        ver,
        m0,
        m1,
        signed_len,
        func_code,
        anti_rollback,
        _min_sv,
        _sv,
        pubkeys_raw,
        _tc,
    ) = struct.unpack_from("<6I16s16s144s20s", blob, 132)
    padding = blob[352:768]
    entry_tramp = struct.unpack_from("<I", blob, 0x300)[0]

    assert jal_insn == 0x3000006F, f"{label}: _jal_instruction 0x{jal_insn:08X} != 0x3000006F"
    assert entry_tramp == 0x1000006F, f"{label}: .text.entry 0x{entry_tramp:08X} != 0x1000006F"
    assert aad_len == 0 and aad_bytes == (b"\x00" * 60), f"{label}: non-zero aad"
    assert padding == (b"\x00" * 416), f"{label}: non-zero 416 B padding"
    assert ver == 0x00000100, f"{label}: version 0x{ver:08X} != 0x100"
    assert (m0, m1) == (0x79756D79, 0x42616F33), f"{label}: bad magic (0x{m0:08X}, 0x{m1:08X})"
    assert func_code == expected_func_code, f"{label}: func 0x{func_code:08X} != 0x{expected_func_code:08X}"
    assert signed_len == len(blob) - 132, f"{label}: signed_len {signed_len} != {len(blob) - 132}"
    pk0 = pubkeys_raw[:32]
    tag0 = pubkeys_raw[32:36]
    slots_1_to_3 = pubkeys_raw[36:144]
    assert pk0 == expected_embedded_pk0 and tag0 == expected_tag0, (
        f"{label}: pubkeys[0] mismatch (got pk={pk0.hex()} tag={tag0!r})"
    )
    assert pk0 != signer_mod.XOUS_BOOT1_DEV_SLOT3_PUBKEY and tag0 != b"dev ", (
        f"{label}: developer::PUB or 'dev ' tag forbidden in embedded pubkeys!"
    )
    assert slots_1_to_3 == (b"\x00" * 108), f"{label}: pubkeys[1..3] must be all zero!"
    assert signer_mod.ed25519ph_verify(sig_bytes, blob[132 : 132 + signed_len], expected_signing_pk), (
        f"{label}: RFC 8032 §5.1 Ed25519ph verification FAILED under expected signing key!"
    )
    return {
        "jal_instruction_hex": f"0x{jal_insn:08X}",
        "entry_trampoline_0x300_hex": f"0x{entry_tramp:08X}",
        "version_hex": f"0x{ver:08X}",
        "magic_hex": [f"0x{m0:08X}", f"0x{m1:08X}"],
        "function_code_hex": f"0x{func_code:08X}",
        "anti_rollback": anti_rollback,
        "signed_len": signed_len,
        "signing_pubkey_hex": expected_signing_pk.hex(),
        "embedded_pubkey0_hex": pk0.hex(),
        "keyslot0_tag": tag0.decode("ascii"),
        "pubkeys_slots_1_to_3_zeroed": True,
        "ed25519ph_verified": True,
    }


def resolve_signing_keys(args: argparse.Namespace) -> tuple[Path, Path]:
    """Resolve Stage-A & Stage-B external signing keys with ZERO silent simulation fallback!"""
    env_a = os.environ.get("BAO_STAGE_A_SIGN_KEY_FILE", "").strip()
    env_b = os.environ.get("BAO_STAGE_B_SIGN_KEY_FILE", "").strip()

    key_a = args.stage_a_key_file or (Path(env_a) if env_a else None)
    key_b = args.stage_b_key_file or (Path(env_b) if env_b else None)

    if key_a is None or key_b is None:
        if args.dev_sim_keys:
            key_a = key_a or SIM_STAGE_A_BOOT1_DEV_KEY_PATH
            key_b = key_b or SIM_STAGE_B_EXT_HSM_KEY_PATH
        else:
            sys.stderr.write(
                "ERROR: Refusing silent simulation-key fallback (R1-L23r / R2K-L2 (4))!\n"
                "Explicitly pass `--dev-sim-keys` for engineering/CI simulation keys, OR set both\n"
                "`BAO_STAGE_A_SIGN_KEY_FILE` and `BAO_STAGE_B_SIGN_KEY_FILE` "
                "(or `--stage-a-key-file` / `--stage-b-key-file`).\n"
            )
            sys.exit(2)

    for lbl, kp in (("Stage-A", key_a), ("Stage-B", key_b)):
        if not kp.is_file():
            sys.stderr.write(f"ERROR: External {lbl} signing key file missing: {kp}\n")
            sys.exit(1)
        try:
            kp.resolve().relative_to(PROJ_ROOT.resolve())
            sys.stderr.write(
                f"SECURITY VIOLATION: {lbl} signing key {kp} must reside OUTSIDE repo {PROJ_ROOT}!\n"
            )
            sys.exit(1)
        except ValueError:
            pass

    return key_a, key_b


def main():
    ap = argparse.ArgumentParser(
        description="Build and verify Baochip-1x Two-Hop Stage-A (0x6006_0000) & Stage-B (0x6006_8000) firmware"
    )
    ap.add_argument(
        "--dev-sim-keys",
        action="store_true",
        help="Explicitly opt into external engineering/CI simulation keys (boot1 Slot-3 dev key + x4p1 HSM sim key)",
    )
    ap.add_argument("--stage-a-key-file", type=Path, default=None, help="Explicit Stage-A outer signing key JSON")
    ap.add_argument("--stage-b-key-file", type=Path, default=None, help="Explicit Stage-B ('x4p1') HSM signing key JSON")
    args = ap.parse_args()

    stage_a_key_file, stage_b_key_file = resolve_signing_keys(args)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)

    env_no_keys = {
        k: v
        for k, v in os.environ.items()
        if k not in ("BAO_HSM_KEY_FILE", "BAO_STAGE_A_SIGN_KEY_FILE", "BAO_STAGE_B_SIGN_KEY_FILE")
    }

    # 0a. R2K-L2 (4) / R1-L23r Negative CI Guard: `python3 build_and_verify.py` WITHOUT `--dev-sim-keys`
    #     and WITHOUT env vars MUST fail closed immediately!
    res_bav_nofallback = subprocess.run(
        [sys.executable, str(FW_DIR / "build_and_verify.py")],
        cwd=str(FW_DIR),
        env=env_no_keys,
        capture_output=True,
        text=True,
    )
    assert res_bav_nofallback.returncode != 0 and "--dev-sim-keys" in res_bav_nofallback.stderr, (
        "R2K-L2 (4) BUG: build_and_verify.py did not fail closed without --dev-sim-keys or env vars!"
    )
    no_silent_sim_key_fallback_enforced = True

    # 0b. R2K-L2 (3) Negative CI Guard: `make clean` works without keys, while EVERY non-clean goal
    #     (`make bao_boot0_rom.elf`, `make bao_x4p_firmware.elf`, `make firmware`, `make`) MUST fail
    #     closed without keys AND leave ZERO `.elf` or unsigned `.bin` files behind!
    run_checked(["make", "clean"], cwd=FW_DIR, env=env_no_keys)
    for goal_args in (["bao_boot0_rom.elf"], ["bao_x4p_firmware.elf"], ["firmware"], []):
        res_mk = subprocess.run(
            ["make", *goal_args],
            cwd=str(FW_DIR),
            env=env_no_keys,
            capture_output=True,
            text=True,
        )
        assert res_mk.returncode != 0 and "BAO_STAGE_A_SIGN_KEY_FILE" in (res_mk.stderr + res_mk.stdout), (
            f"R2K-L2 (3) BUG: `make {' '.join(goal_args)}` did not fail closed without keys!\n{res_mk.stderr}"
        )
        for forbidden_out in (
            "bao_boot0_rom.elf",
            "bao_boot0_rom.bin",
            "bao_x4p_firmware.elf",
            "bao_x4p_firmware.bin",
            "bao_x4p_firmware_signed.bin",
        ):
            assert not (FW_DIR / forbidden_out).exists(), (
                f"R2K-L2 (3) BUG: failed `make {' '.join(goal_args)}` left behind {forbidden_out}!"
            )
    makefile_all_goals_key_guard_and_atomic_bins = True

    # 1. Build BOTH signed Stage-A & Stage-B atomically via `make` passing explicit external keys!
    _, warnings_make = run_checked(
        [
            "make",
            f"BAO_STAGE_A_SIGN_KEY_FILE={stage_a_key_file}",
            f"BAO_STAGE_B_SIGN_KEY_FILE={stage_b_key_file}",
            "firmware",
        ],
        cwd=FW_DIR,
        env=env_no_keys,
    )
    warnings_total = warnings_make

    assert not list(BUILD_DIR.glob("*.unsigned.bin")) and not list(BUILD_DIR.glob("*.bin.tmp")), (
        "Temporary unsigned/tmp binary left behind in build/!"
    )

    boot0_elf = str(FW_DIR / "bao_boot0_rom.elf")
    boot0_bin = str(FW_DIR / "bao_boot0_rom.bin")
    elf_path = str(FW_DIR / "bao_x4p_firmware.elf")
    bin_path = str(FW_DIR / "bao_x4p_firmware.bin")
    signed_bin_path = str(FW_DIR / "bao_x4p_firmware_signed.bin")
    boot0_sig_blob = str(BUILD_DIR / "bao_boot0_sig.bin")
    sig_blob_path = str(BUILD_DIR / "bao_boot_sig.bin")

    # 1b. Negative Signer CI Guards (R1-C03, R1-H13, R2K-H1b):
    #   - signer fails without key,
    #   - signer rejects RFC 8032 §7.1 Test-1 (`9d61b19d...`),
    #   - signer rejects embedding `"dev "` or `developer::PUB` (`1c9beae3...58bb`) into Stage-A `pubkeys[0]`,
    #   - signer rejects signing Stage-B (`--function-code app`) with `developer::PUB` (`1c9beae3...58bb`)!
    with tempfile.TemporaryDirectory() as td_neg:
        scratch_bin = Path(td_neg) / "scratch.bin"
        scratch_bin.write_bytes(Path(bin_path).read_bytes())

        res_nokey = subprocess.run(
            [sys.executable, SIGNER, "--bin", str(scratch_bin)],
            cwd=str(FW_DIR), env=env_no_keys, capture_output=True, text=True,
        )
        assert res_nokey.returncode != 0, "SECURITY BUG: sign_bao_image.py must fail when no key is provided!"
        no_default_seed_enforced = True

        banned_t1_seed = "".join(["9d61b19d", "effd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"])
        bad_key_p = Path(td_neg) / "rfc8032_test1.key"
        bad_key_p.write_text(banned_t1_seed + "\n", encoding="utf-8")
        res_badkey = subprocess.run(
            [sys.executable, SIGNER, "--signing-key-file", str(bad_key_p), "--bin", str(scratch_bin)],
            cwd=str(FW_DIR), env=env_no_keys, capture_output=True, text=True,
        )
        assert res_badkey.returncode != 0, "SECURITY BUG: sign_bao_image.py must reject RFC 8032 Test-1 key!"
        rfc8032_test1_key_rejected_by_signer = True

        if SIM_STAGE_A_BOOT1_DEV_KEY_PATH.is_file():
            # Reject embedding `developer::PUB` into Stage-A pubkeys[0]
            res_embed_dev = subprocess.run(
                [
                    sys.executable,
                    SIGNER,
                    "--function-code",
                    "loader",
                    "--signing-key-file",
                    str(SIM_STAGE_A_BOOT1_DEV_KEY_PATH),
                    "--embed-pubkey-file",
                    str(SIM_STAGE_A_BOOT1_DEV_KEY_PATH),
                    "--embed-pubkey-tag",
                    "x4p1",
                    "--bin",
                    str(scratch_bin),
                ],
                cwd=str(FW_DIR),
                env=env_no_keys,
                capture_output=True,
                text=True,
            )
            assert res_embed_dev.returncode != 0, (
                "SECURITY BUG: sign_bao_image.py must forbid embedding developer::PUB in pubkeys[0]!"
            )

            # Reject signing Stage-B (`app` = 0x100000) with `developer::PUB`
            res_sign_b_dev = subprocess.run(
                [
                    sys.executable,
                    SIGNER,
                    "--function-code",
                    "app",
                    "--signing-key-file",
                    str(SIM_STAGE_A_BOOT1_DEV_KEY_PATH),
                    "--embed-pubkey-file",
                    str(stage_b_key_file),
                    "--embed-pubkey-tag",
                    "x4p1",
                    "--bin",
                    str(scratch_bin),
                ],
                cwd=str(FW_DIR),
                env=env_no_keys,
                capture_output=True,
                text=True,
            )
            assert res_sign_b_dev.returncode != 0, (
                "SECURITY BUG: sign_bao_image.py must forbid signing Stage-B with developer::PUB!"
            )

    # Capture structured JSON signing metadata for BOTH Stage-A (Loader=4) & Stage-B (App=0x100000)
    # and confirm deterministic byte-identical output vs Makefile build!
    makefile_boot0_bytes = Path(boot0_bin).read_bytes()
    makefile_app_bytes = Path(bin_path).read_bytes()

    b0_sign_json, _ = run_checked([
        sys.executable, SIGNER,
        "--function-code", "loader",
        "--signing-key-file", str(stage_a_key_file),
        "--embed-pubkey-file", str(stage_b_key_file),
        "--embed-pubkey-tag", "x4p1",
        "--bin", boot0_bin,
        "--sig-out", boot0_sig_blob,
        "--elf", boot0_elf,
        "--objcopy", LLVM_OBJCOPY,
        "--json",
    ])
    b0_sign_meta = json.loads(b0_sign_json)

    sign_json, _ = run_checked([
        sys.executable, SIGNER,
        "--function-code", "app",
        "--signing-key-file", str(stage_b_key_file),
        "--embed-pubkey-file", str(stage_b_key_file),
        "--embed-pubkey-tag", "x4p1",
        "--bin", bin_path,
        "--signed-bin", signed_bin_path,
        "--sig-out", sig_blob_path,
        "--elf", elf_path,
        "--objcopy", LLVM_OBJCOPY,
        "--json",
    ])
    sign_meta = json.loads(sign_json)

    assert b0_sign_meta["elf_boot_sig_patched"] and b0_sign_meta["elf_reextract_byte_identical"]
    assert sign_meta["elf_boot_sig_patched"] and sign_meta["elf_reextract_byte_identical"]
    assert Path(boot0_bin).read_bytes() == makefile_boot0_bytes, "Stage-A re-sign differed from Makefile!"
    assert Path(bin_path).read_bytes() == makefile_app_bytes, "Stage-B re-sign differed from Makefile!"

    objs = [str(p) for p in sorted(BUILD_DIR.glob("*.o"))]
    sz_app_out, _ = run_checked([LLVM_SIZE, elf_path, boot0_elf, *objs])
    size_berk = parse_llvm_size_berkeley(sz_app_out)
    sz_sysv_out, _ = run_checked([LLVM_SIZE, "-A", elf_path])
    size_sysv = parse_llvm_size_sysv(sz_sysv_out)
    sz_b0_sysv_out, _ = run_checked([LLVM_SIZE, "-A", boot0_elf])
    boot0_sysv = parse_llvm_size_sysv(sz_b0_sysv_out)

    boot0_bytes = Path(boot0_bin).read_bytes()
    app_bytes = Path(bin_path).read_bytes()
    boot0_elf_bytes = Path(boot0_elf).read_bytes()
    app_elf_bytes = Path(elf_path).read_bytes()
    boot0_sha256 = hashlib.sha256(boot0_bytes).hexdigest()
    boot0_elf_sha256 = hashlib.sha256(boot0_elf_bytes).hexdigest()
    app_sha256 = hashlib.sha256(app_bytes).hexdigest()
    app_elf_sha256 = hashlib.sha256(app_elf_bytes).hexdigest()

    expected_stage_a_sign_pk = bytes.fromhex(b0_sign_meta["signing_pubkey_hex"])
    expected_stage_b_hsm_pk = bytes.fromhex(sign_meta["signing_pubkey_hex"])
    assert b0_sign_meta["embedded_pubkey0_hex"] == expected_stage_b_hsm_pk.hex()
    assert b0_sign_meta["embedded_pubkey0_tag"] == "x4p1"
    assert sign_meta["embedded_pubkey0_tag"] == "x4p1"

    b0_sig_audit = verify_sig_in_flash_blob(
        boot0_bytes,
        expected_func_code=4,
        expected_signing_pk=expected_stage_a_sign_pk,
        expected_embedded_pk0=expected_stage_b_hsm_pk,
        expected_tag0=b"x4p1",
        label="bao_boot0_rom.bin",
    )
    app_sig_audit = verify_sig_in_flash_blob(
        app_bytes,
        expected_func_code=0x100000,
        expected_signing_pk=expected_stage_b_hsm_pk,
        expected_embedded_pk0=expected_stage_b_hsm_pk,
        expected_tag0=b"x4p1",
        label="bao_x4p_firmware.bin",
    )

    # Verify .boot_sig is 768 B LOADABLE DATA on BOTH ELFs
    for e_path, e_sysv, exp_addr in [
        (boot0_elf, boot0_sysv, "0x60060000"),
        (elf_path, size_sysv, "0x60068000"),
    ]:
        sec_hdrs, _ = run_checked([LLVM_OBJDUMP, "-h", e_path])
        m_bs = re.search(r"\.boot_sig\s+([0-9a-f]+)\s+([0-9a-f]+)\s+(.+)", sec_hdrs)
        ok_bs = bool(
            ".boot_sig" in e_sysv
            and e_sysv[".boot_sig"]["size_bytes"] == 768
            and e_sysv[".boot_sig"]["addr_hex"] == exp_addr
            and m_bs
            and "DATA" in m_bs.group(3)
            and "BSS" not in m_bs.group(3)
        )
        assert ok_bs, f".boot_sig must be 768 B LOADABLE DATA @ {exp_addr} in {e_path}: {e_sysv.get('.boot_sig')}"
    boot_sig_loadable_768b = True

    disasm, _ = run_checked([LLVM_OBJDUMP, "-d", elf_path])
    boot0_disasm, _ = run_checked([LLVM_OBJDUMP, "-d", boot0_elf])
    dcache_flush_hits = re.findall(r"([0-9a-f]+):\s+0000500f", disasm)
    boot0_dcache_flush_hits = re.findall(r"([0-9a-f]+):\s+0000500f", boot0_disasm)
    assert len(dcache_flush_hits) >= 2 and len(boot0_dcache_flush_hits) >= 2, (
        "Expected >=2 .word 0x500F D-cache flush sites in BOTH Stage-A and Stage-B ELFs"
    )

    # Hard 37-CSR `VexRiscvAxi4` (`CsrId.all`) Disassembly Whitelist Gate (`R1-M30` & `R2K-H1a`):
    #   Asserts 100% of accessed Zicsr CSRs are in `CsrId.all` (`0` PMP CSRs `0x3A0..0x3BF`, `0` unimplemented)!
    b0_csr_audit = audit_disasm_vexriscv_37_csrs(boot0_disasm, "bao_boot0_rom.elf")
    app_csr_audit = audit_disasm_vexriscv_37_csrs(disasm, "bao_x4p_firmware.elf")
    assert b0_csr_audit["pass"] and app_csr_audit["pass"], (
        f"VexRiscvAxi4 37-CSR disassembly whitelist failed!\n"
        f"Stage-A: {b0_csr_audit}\nStage-B: {app_csr_audit}"
    )

    # Disassembly forbidden-address tamper audit on BOTH ELFs
    b0_addr_audit = audit_disasm_tamper_safety(boot0_disasm, "bao_boot0_rom.elf")
    app_addr_audit = audit_disasm_tamper_safety(disasm, "bao_x4p_firmware.elf")
    assert b0_addr_audit["pass"] and app_addr_audit["pass"], (
        f"Address tamper audit failed: {b0_addr_audit} / {app_addr_audit}"
    )
    assert app_addr_audit["rrc_sfr_rrccr_write_only_stores"] == 0, (
        f"Stage-B bao_x4p_firmware.elf must execute ZERO RRC 0x40000000 stores, got {app_addr_audit}"
    )

    # Explicit `llvm-nm` Stage-B RRAM-writer exclusion gate (`R1-M30`, `R1-L23r`, `R2K-H1a`):
    app_all_nm = parse_nm_all_symbols(elf_path)
    app_syms = parse_nm_symbols(elf_path)
    boot0_syms = parse_nm_symbols(boot0_elf)

    leaked_rram_writers_in_app = [
        sym
        for sym in app_all_nm
        if sym in STAGE_B_FORBIDDEN_RRAM_WRITER_SYMS
        or "rram_write" in sym.lower()
        or "program_stage_b" in sym.lower()
    ]
    assert len(leaked_rram_writers_in_app) == 0, (
        f"SECURITY BUG: RRAM-writer symbols linked in Stage-B bao_x4p_firmware.elf: {leaked_rram_writers_in_app}"
    )
    assert "bao_rram_write_32b_staged" in boot0_syms

    # 2. R1-H11: Dynamic byte-for-byte verification of ALL 7 Lean Silicon-Verified RV32IM Kernels!
    assert boot0_syms.get("_boot0_entry") == 0x60060300, f"_boot0_entry={boot0_syms.get('_boot0_entry'):#x}"
    assert boot0_syms.get("_boot0_start") == 0x60060400, f"_boot0_start={boot0_syms.get('_boot0_start'):#x}"
    assert app_syms.get("_entry") == 0x60068300, f"_entry={app_syms.get('_entry'):#x}"
    assert app_syms.get("_start") == 0x60068400, f"_start={app_syms.get('_start'):#x}"

    verified_kernels_report = {}
    for lean_def, c_sym, lean_file in VERIFIED_KERNEL_SPECS:
        k_bytes = extract_lean_byte_array(PROOFS_BAO_DIR / lean_file, lean_def)
        app_off = app_bytes.find(k_bytes)
        b0_off = boot0_bytes.find(k_bytes)
        sym_vma_app = app_syms.get(c_sym, 0)
        sym_vma_b0 = boot0_syms.get(c_sym, 0)
        assert app_off >= 0 and sym_vma_app == (0x60068000 + app_off), (
            f"R1-H11 FAIL: {lean_def} ({c_sym}) missing or misaligned in bao_x4p_firmware.bin "
            f"(off={app_off}, vma=0x{sym_vma_app:08X})"
        )
        assert b0_off >= 0 and sym_vma_b0 == (0x60060000 + b0_off), (
            f"R1-H11 FAIL: {lean_def} ({c_sym}) missing or misaligned in bao_boot0_rom.bin "
            f"(off={b0_off}, vma=0x{sym_vma_b0:08X})"
        )
        verified_kernels_report[c_sym] = {
            "lean_def": lean_def,
            "lean_proof_file": lean_file,
            "size_bytes": len(k_bytes),
            "insns": len(k_bytes) // 4,
            "bytes_hex": k_bytes.hex(),
            "app_bin_offset_hex": f"0x{app_off:06X}",
            "app_elf_vma_hex": f"0x{sym_vma_app:08X}",
            "boot0_bin_offset_hex": f"0x{b0_off:06X}",
            "boot0_elf_vma_hex": f"0x{sym_vma_b0:08X}",
            "verbatim_match_in_app_bin": app_bytes[app_off : app_off + len(k_bytes)] == k_bytes,
            "verbatim_match_in_boot0_bin": boot0_bytes[b0_off : b0_off + len(k_bytes)] == k_bytes,
        }

    # 3. R1-M21: Dynamically verify 100.0% of public driver functions in bao_*.h are linked!
    pub_funcs = extract_public_header_functions()
    assert len(pub_funcs) >= 75, f"Expected >= 75 public driver functions in headers, got {len(pub_funcs)}"
    combined_shipped_syms = set(app_syms) | set(boot0_syms)
    missing_pub_funcs = [fn for fn in pub_funcs if fn not in combined_shipped_syms]
    assert not missing_pub_funcs, (
        f"R1-M21 FAIL: Public driver functions --gc-sections-dropped from shipped Stage-A/Stage-B ELFs: "
        f"{missing_pub_funcs}"
    )

    # 4. Verify BIO Core 0 (WiFi SPI) & BIO Core 3 (Mem2Mem DMA) machine code against E1..E16
    bio0_words = extract_u32_array(FW_DIR / "bao_frontlight_wifi_companion.c", "BAO_BIO_CORE0_SPI_IMEM")
    bio3_words = extract_u32_array(FW_DIR / "bao_sd_spi_bio_dma.c", "BAO_BIO_CORE3_DMA_IMEM")
    bio0_viol = check_bio_well_formed(bio0_words)
    bio3_viol = check_bio_well_formed(bio3_words)
    assert not bio0_viol and not bio3_viol, f"BIO errata violations: {bio0_viol} {bio3_viol}"

    # 5. Compile and run Host C ASan+UBSan Mock-Hardware Suite from BOTH FW_DIR and /tmp
    test_bin = str(BUILD_DIR / "test_bao_x4p_drivers")
    _, w = run_checked(
        [
            "make",
            f"BAO_STAGE_A_SIGN_KEY_FILE={stage_a_key_file}",
            f"BAO_STAGE_B_SIGN_KEY_FILE={stage_b_key_file}",
            "build/test_bao_x4p_drivers",
        ],
        cwd=FW_DIR,
        env=env_no_keys,
    )
    warnings_total += w

    test_out, _ = run_checked([test_bin], cwd=FW_DIR, env=env_no_keys)
    with tempfile.TemporaryDirectory() as ext_cwd:
        test_out_ext_cwd, _ = run_checked([test_bin], cwd=Path(ext_cwd), env=env_no_keys)

    passed_cases = re.findall(r"\[PASS\]\s+(\S+)", test_out)
    passed_cases_ext = re.findall(r"\[PASS\]\s+(\S+)", test_out_ext_cwd)
    m_sum = re.search(r"Summary:\s+(\d+)\s+passed,\s+(\d+)\s+failed", test_out)
    assert m_sum and int(m_sum.group(2)) == 0 and int(m_sum.group(1)) == 23, (
        f"Expected 23/23 host tests passing, got:\n{test_out}"
    )
    assert passed_cases == passed_cases_ext, "Out-of-tree cwd test run differed from in-tree run!"
    passed_set = set(passed_cases)

    # Verify zero committed private seed hex (neither Stage-A nor Stage-B seed!) and zero fake 0x4002_00F0 / PMP CSRs
    priv_seeds = set()
    for kf in (stage_a_key_file, stage_b_key_file):
        ktxt = kf.read_text(encoding="utf-8", errors="ignore").strip()
        if ktxt.startswith("{"):
            kdoc = json.loads(ktxt)
            if kdoc.get("seed_hex"):
                priv_seeds.add(kdoc["seed_hex"].lower())
    banned_test1_seed = "".join(["9d61b19d", "effd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"])
    priv_seeds.add(banned_test1_seed)

    seed_leak_hits = []
    fake_wrlock_hits = []
    for p in FW_DIR.parent.rglob("*"):
        if p.is_file() and (p.suffix in (".c", ".h", ".S", ".py", ".ld", ".sh", ".json") or p.name == "Makefile"):
            txt_l = p.read_text(encoding="utf-8", errors="ignore").lower()
            if any(sd in txt_l for sd in priv_seeds):
                seed_leak_hits.append(str(p))
            if p.parent == FW_DIR and p.name != "build_and_verify.py" and "bao_rram_wrlock_cfg" in txt_l:
                fake_wrlock_hits.append(str(p))
    assert not seed_leak_hits, f"SECURITY VIOLATION: Private signing seed found in fw/: {seed_leak_hits}"
    assert not fake_wrlock_hits, f"Fake BAO_RRAM_WRLOCK_CFG still present in: {fake_wrlock_hits}"

    dynamic_coverage = {
        "vendor_boot1_reference_archived": (
            (PROJ_ROOT / "docs" / "datasheets" / "bao1x_vendor_boot1_rram_reference.md").is_file()
        ),
        "two_hop_boot1_dev_slot3_to_x4p1_stage_a_and_stage_b_ed25519ph": (
            b0_sig_audit["ed25519ph_verified"]
            and app_sig_audit["ed25519ph_verified"]
            and b0_sig_audit["keyslot0_tag"] == "x4p1"
            and app_sig_audit["keyslot0_tag"] == "x4p1"
            and b0_sig_audit["pubkeys_slots_1_to_3_zeroed"]
            and app_sig_audit["pubkeys_slots_1_to_3_zeroed"]
            and boot0_syms.get("_boot0_entry") == 0x60060300
            and boot0_syms.get("_boot0_start") == 0x60060400
            and app_syms.get("_entry") == 0x60068300
            and app_syms.get("_start") == 0x60068400
            and "test_18_rfc8032_ed25519ph_vector_and_vendor_sig_in_flash_both_bins" in passed_set
            and "test_22_two_hop_boot1_dev_slot3_to_x4p1_trust_chain_and_dev_key_rejection" in passed_set
        ),
        "vexriscv_axi4_37_csr_whitelist_zero_pmp_and_zero_stage_b_rram_writers": (
            b0_csr_audit["pass"]
            and app_csr_audit["pass"]
            and b0_csr_audit["pmp_csr_count_0x3a0_0x3bf"] == 0
            and app_csr_audit["pmp_csr_count_0x3a0_0x3bf"] == 0
            and b0_csr_audit["unimplemented_csr_count"] == 0
            and app_csr_audit["unimplemented_csr_count"] == 0
            and len(leaked_rram_writers_in_app) == 0
            and app_addr_audit["rrc_sfr_rrccr_write_only_stores"] == 0
            and len(fake_wrlock_hits) == 0
        ),
        "dual_slot_ab_0x60160000_0x60160020_anti_rollback_and_strict_loader_to_app_funcs": (
            "test_19_dfu_upgrade_advances_and_persists_anti_rollback_counter" in passed_set
            and "test_21_dual_slot_ab_anti_rollback_power_loss_recovery_and_strict_stage_b_func_codes" in passed_set
        ),
        "rram_32b_staged_writes_and_fail_closed_readback_io_check": (
            "bao_rram_write_32b_staged" in boot0_syms
            and b0_addr_audit["rrc_sfr_rrccr_write_only_stores"] >= 2
            and b0_addr_audit["pass"]
            and app_addr_audit["pass"]
            and "test_20_rram_32b_staged_alignment_bounds_and_readback_fault_injection" in passed_set
        ),
        "atomic_makefile_and_no_silent_sim_key_fallback": (
            no_silent_sim_key_fallback_enforced
            and makefile_all_goals_key_guard_and_atomic_bins
            and no_default_seed_enforced
            and rfc8032_test1_key_rejected_by_signer
            and len(seed_leak_hits) == 0
        ),
        "all_7_of_7_lean_silicon_verified_rv32_kernels_verbatim_in_shipped_bins": (
            len(verified_kernels_report) == 7
            and all(
                v["verbatim_match_in_app_bin"] and v["verbatim_match_in_boot0_bin"]
                for v in verified_kernels_report.values()
            )
        ),
        "all_public_driver_functions_100pct_linked_in_shipped_elf": len(missing_pub_funcs) == 0,
        "wlcsp71_47_rev_e_standalone_pins_and_tamper_dma_guards": "test_01_tamper_and_dma_guards" in passed_set,
        "interactive_multi_pass_ereader_loop_page_turns_and_zero_destructive_cdc_cmds": (
            "bao_ereader_turn_page" in app_syms
            and "bao_x4p_app_step" in app_syms
            and "bao_cold_boot_sequence" not in app_syms
            and "test_17_interactive_ereader_multi_pass_event_loop_page_turns" in passed_set
        ),
        "rev_k_4x_tps22919_active_high_zero_gpiopu_sn74axc4t774_ioff_and_pf1_wifi_itwt_wake": (
            "test_23_rev_k_unified_4x_tps22919_active_high_zero_gpiopu_and_pf1_wifi_itwt_wake" in passed_set
        ),
        "argv0_relative_bin_lookup_passes_from_arbitrary_cwd": passed_cases == passed_cases_ext,
    }
    assert all(dynamic_coverage.values()), f"Dynamic coverage check failed: {dynamic_coverage}"

    report = {
        "project": "BaoInk-X4P Rev K Two-Hop Signed Stage-A (`0x6006_0000`, Loader=4, boot1 Slot-3 dev -> x4p1) + Stage-B (`0x6006_8000`, App=0x100000, x4p1 HSM) Firmware Closure",
        "revision": "Rev K",
        "status": "PASS" if (warnings_total == 0 and all(dynamic_coverage.values())) else "FAIL",
        "closed_review_findings": ["R1-H13", "R1-M30", "R1-L23r", "R1-L24r", "R2K-H1", "R2K-L2", "R2K-L3"],
        "vendor_reference_doc": "docs/datasheets/bao1x_vendor_boot1_rram_reference.md",
        "vexriscv_axi4_csr_whitelist_audit": {
            "source_spec": "LeanQbe/T/Examples/Quartz/Bao1x/Arch/VexRiscv/CsrTrap.lean (CsrId.all, 37 CSRs, 0 PMP CSRs)",
            "whitelist_count": 37,
            "pmp_csrs_0x3a0_0x3bf_implemented_in_silicon": 0,
            "stage_a_boot0_rom_elf": b0_csr_audit,
            "stage_b_x4p_firmware_elf": app_csr_audit,
        },
        "boot0_rom_build": {
            "linker_script": str(FW_DIR / "bao_boot0.ld"),
            "elf_path": boot0_elf,
            "elf_size_bytes": len(boot0_elf_bytes),
            "elf_sha256": boot0_elf_sha256,
            "bin_path": boot0_bin,
            "bin_size_bytes": len(boot0_bytes),
            "bin_sha256": boot0_sha256,
            "base_addr_hex": "0x60060000",
            "entry_trampoline_addr_hex": "0x60060300",
            "boot0_start_addr_hex": "0x60060400",
            "slot_size_bytes": 32768,
            "nv_antirollback_addr_hex": "0x60160000",
            "nv_antirollback_slot_a_hex": "0x60160000",
            "nv_antirollback_slot_b_hex": "0x60160020",
            "nv_antirollback_journal_bytes": 64,
            "pmp_csrs_accessed": 0,
            "accessed_csrs": b0_csr_audit["accessed_csrs"],
            "dcache_flush_0x500f_sites": [f"0x{a}" for a in boot0_dcache_flush_hits],
            "address_tamper_audit": b0_addr_audit,
            "signature_in_flash_audit": b0_sig_audit,
            "signing_metadata": b0_sign_meta,
            "elf_sections": boot0_sysv,
            "elf_summary": size_berk["bao_boot0_rom.elf"],
        },
        "rv32imac_build": {
            "compiler": CLANG,
            "linker": LLD,
            "target_flags": " ".join(RV32_CFLAGS),
            "linker_script": str(FW_DIR / "bao_x4p.ld"),
            "elf_path": elf_path,
            "elf_size_bytes": len(app_elf_bytes),
            "elf_sha256": app_elf_sha256,
            "bin_path": bin_path,
            "signed_bin_path": signed_bin_path,
            "bin_size_bytes": len(app_bytes),
            "bin_sha256": app_sha256,
            "stage_b_slot_base_hex": "0x60068000",
            "stage_b_entry_addr_hex": "0x60068300",
            "stage_b_start_addr_hex": "0x60068400",
            "stage_b_allowed_function_codes_hex": ["0x00100000", "0x00100001"],
            "warnings_count": warnings_total,
            "boot_sig_loadable_768b": boot_sig_loadable_768b,
            "boot_sig_post_link_signed": sign_meta["elf_boot_sig_patched"],
            "no_silent_sim_key_fallback_enforced": no_silent_sim_key_fallback_enforced,
            "makefile_no_default_key_enforced": makefile_all_goals_key_guard_and_atomic_bins,
            "makefile_all_non_clean_goals_guarded": makefile_all_goals_key_guard_and_atomic_bins,
            "no_default_seed_enforced": no_default_seed_enforced,
            "zero_private_seed_in_repo": len(seed_leak_hits) == 0,
            "stage_b_rram_writer_symbols_linked": len(leaked_rram_writers_in_app),
            "pmp_csrs_accessed": 0,
            "accessed_csrs": app_csr_audit["accessed_csrs"],
            "address_tamper_audit": app_addr_audit,
            "signature_in_flash_audit": app_sig_audit,
            "signing_metadata": sign_meta,
            "real_trap_dispatcher_linked": "bao_trap_dispatch" in app_syms,
            "real_rfc8032_ed25519ph_linked": "bao_ed25519ph_verify" in boot0_syms,
            "dcache_flush_0x500f_sites": [f"0x{a}" for a in dcache_flush_hits],
            "public_driver_functions_total": len(pub_funcs),
            "public_driver_functions_linked": len(pub_funcs) - len(missing_pub_funcs),
            "public_driver_linkage_pct": round(
                100.0 * (len(pub_funcs) - len(missing_pub_funcs)) / max(1, len(pub_funcs)), 2
            ),
            "verified_silicon_kernels_7_of_7": verified_kernels_report,
            "elf_sections": size_sysv,
            "elf_summary": size_berk["bao_x4p_firmware.elf"],
            "per_object_sizes": {k: v for k, v in size_berk.items() if k.endswith(".o")},
        },
        "bio_kernels_static_errata_audit": {
            "bio_core0_esp32c5_spi": {
                "words": len(bio0_words),
                "bytes": len(bio0_words) * 4,
                "checkBioWords_pass": len(bio0_viol) == 0,
                "violations": bio0_viol,
            },
            "bio_core3_mem2mem_dma": {
                "words": len(bio3_words),
                "bytes": len(bio3_words) * 4,
                "checkBioWords_pass": len(bio3_viol) == 0,
                "violations": bio3_viol,
            },
        },
        "host_mock_verification": {
            "binary": test_bin,
            "sanitizers": ["AddressSanitizer", "UndefinedBehaviorSanitizer"],
            "suites_passed": int(m_sum.group(1)),
            "suites_failed": int(m_sum.group(2)),
            "out_of_tree_cwd_verified": passed_cases == passed_cases_ext,
            "cases": passed_cases,
            "coverage": dynamic_coverage,
        },
    }

    report_txt = json.dumps(report, indent=2) + "\n"
    for out_name in ("firmware_verification.json", "bao_driver_verification.json"):
        (FW_DIR / out_name).write_text(report_txt, encoding="utf-8")

    print(test_out.strip())
    print(
        f"\nStage-A  : {boot0_bin} ({len(boot0_bytes)} B @ 0x60060000, "
        f"func={b0_sign_meta['function_code']}, outer_pk={b0_sign_meta['signing_pubkey_hex'][:16]}..., "
        f"embed_pk0={b0_sign_meta['embedded_pubkey0_hex'][:16]}...[{b0_sign_meta['embedded_pubkey0_tag']}], "
        f"sha256={boot0_sha256})"
    )
    print(
        f"Stage-B  : {bin_path} ({len(app_bytes)} B @ 0x60068000, "
        f"func={sign_meta['function_code']}, pk={sign_meta['signing_pubkey_hex'][:16]}...[{sign_meta['embedded_pubkey0_tag']}], "
        f"sha256={app_sha256})"
    )
    print(
        f"CSR Audit: Stage-A Zicsr={b0_csr_audit['zicsr_instructions_inspected']} (PMP=0, unimpl=0) | "
        f"Stage-B Zicsr={app_csr_audit['zicsr_instructions_inspected']} (PMP=0, unimpl=0, RRAM_writers=0)"
    )
    print(
        f"Linkage  : public_fns={len(pub_funcs)}/{len(pub_funcs)} (100.0%) | "
        f"verified_kernels=7/7 | warnings={warnings_total} | host_tests={m_sum.group(1)}/{m_sum.group(1)}"
    )
    print(f"Saved    : {FW_DIR / 'firmware_verification.json'} & {FW_DIR / 'bao_driver_verification.json'}")


if __name__ == "__main__":
    main()
