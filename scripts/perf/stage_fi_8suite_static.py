#!/usr/bin/env python3
"""Stage dual-arch (x86_64 / aarch64) static 3-lane FastInterp 8-suite bundles.

Stages zero-dependency static benchmark bundles comparing ALL THREE lanes:
  1. `clang -O3` (`bin/*_c`)
  2. `LeanQbe` native (`bin/*_qbe`)
  3. `FastInterp Pack64VM` 100% pure-bytecode interpreter (`bin/fi_pack64` + `bin/*_fi`
     interpreting external `checkPacked`-validated `bytecode/*.p64` data files)
across all 8 verified C0 suites (29 workloads, including 18 Kissat CNFs):
  Collatz, LRAT, UnionFind, BigNum, Arisca, Bitblast, Cec, Kissat

Also compiles the zero-dependency static 3-lane C99 runner `bin/fi_suite_runner`,
stages deterministic input fixtures (`wk/`, `cnfs/`, `canaries/`), verifies every
staged ELF (`PT_INTERP=False`, `PT_DYNAMIC=False`, `readelf -h`, `readelf -d` 0
dynamic deps), and writes `workloads.tsv`, `workloads_fi_vs_c.tsv`,
`workloads_fi_vs_qbe.tsv`, and `manifest.json`.

Pure Python 3 stdlib only.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import datetime
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import analyze_c0_8suite as ana  # noqa: E402
import asm_census as ac  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402
import stage_c0_8suite_static as stg_c0  # noqa: E402
from _common import find_lean_toolchain_dir  # noqa: E402

DEFAULT_GRTE_ARM_SYSROOT = pathlib.Path(
    "/google/src/head/depot/google3/third_party/grte/v5_arm/release/usr/grte/v5"
)
DEFAULT_CROSSTOOL_CLANG = pathlib.Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/clang"
)

FI6_TAILDUP_FLAGS: list[str] = [
    "-mllvm", "-tail-dup-placement-threshold=12",
    "-mllvm", "-tail-dup-indirect-size=20",
]

LAKE_TAILDUP_FLAGS: list[str] = [
    "-mllvm", "-tail-dup-pred-size=500",
    "-mllvm", "-tail-dup-indirect-size=100",
    "-mllvm", "-tail-dup-placement-threshold=100",
    "-mllvm", "-tail-dup-size=100",
    "-mllvm", "-enable-tail-merge=false",
]

PACK64_VM_CLOSURE_MODULES: list[str] = [
    "LeanQbe.T.FastInterp.Pack64VM",
    "LeanQbe.T.FastInterp.Pack64VMStep",
    "LeanQbe.T.FastInterp.CallBank",
    "LeanQbe.T.FastInterp.VMStep",
    "LeanQbe.T.FastInterp.VM",
    "LeanQbe.T.FastInterp.VMTypes",
    "LeanQbe.T.FastInterp.LimbKernel",
    "LeanQbe.T.FastInterp.NatDivKernel",
    "LeanQbe.T.FastInterp.Pack64NatDiv",
    "LeanQbe.T.FastInterp.Frame",
    "LeanQbe.T.FastInterp.Mem",
    "LeanQbe.T.FastInterp.ByteArrayLE",
    "LeanQbe.T.FastInterp.Descr",
    "LeanQbe.T.FastInterp.Word",
    "LeanQbe.T.FastInterp.Instr",
    "LeanQbe.T.FastInterp.Pack64StdKernel",
    "LeanQbe.T.FastInterp.Pack64NatGcd",
    "LeanQbe.T.FastInterp.MemKernel",
    "LeanQbe.T.FastInterp.MemKernelLin",
    "LeanQbe.T.FastInterp.LimbAddKernel",
    "LeanQbe.T.FastInterp.ScanKernel",
    "LeanQbe.T.FastInterp.ScanKernelLin",
    "LeanQbe.T.FastInterp.Leb128Kernel",
    "LeanQbe.T.FastInterp.MemBitKernel",
    "LeanQbe.T.FastInterp.NatGcdKernel",
    "LeanQbe.T.FastInterp.IndirectScanKernel",
    "LeanQbe.T.FastInterp.SortShiftKernel",
    "LeanQbe.T.FastInterp.Pack64Float64",
]

VM_ENGINE_CHOICES: tuple[str, ...] = (
    "raw",
    "v6",
    "v6-zen5",
    "v6-arm64-v2",
    "v6-arm64",
    "v6-arm64-k8",
    "threaded256",
)


def resolve_vm_opt_mode(arch: str, vm_engine: str) -> str:
    """Map `(arch, --vm-engine)` to `'raw'` (unmodified `leanc` C) or legacy `opt_pack64_c` mode."""
    if vm_engine == "raw":
        return "raw"
    if vm_engine == "threaded256":
        return "256"
    if vm_engine == "v6":
        return "v6-arm64-v2" if arch == "aarch64" else "v6-zen5"
    if vm_engine in ("v6-zen5", "v6-arm64-v2", "v6-arm64", "v6-arm64-k8"):
        return vm_engine
    raise ValueError(f"Unsupported --vm-engine '{vm_engine}'")


def audit_v6_vm_obj(obj_path: pathlib.Path, arch: str) -> dict[str, Any]:
    """Audit `.text.vm_hot` / `.text.vm_cold` size, spills, `bl`/`call`, and indirect jumps."""
    crosstool_llvm = pathlib.Path(
        "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
    )
    readelf_bin = str(crosstool_llvm / "llvm-readelf") if (crosstool_llvm / "llvm-readelf").is_file() else (shutil.which("llvm-readelf") or shutil.which("readelf") or "readelf")
    objdump_bin = str(crosstool_llvm / "llvm-objdump") if (crosstool_llvm / "llvm-objdump").is_file() else ac.find_objdump(arch)
    sec_out = subprocess.check_output([readelf_bin, "-SW", str(obj_path)], text=True)
    hot_bytes = 0
    cold_bytes = 0
    for ln in sec_out.splitlines():
        m = re.search(r"\.text\.vm_(hot|cold)\s+PROGBITS\s+\S+\s+\S+\s+([0-9a-fA-F]+)", ln)
        if m:
            if m.group(1) == "hot":
                hot_bytes = int(m.group(2), 16)
            else:
                cold_bytes = int(m.group(2), 16)
    dis = subprocess.check_output([objdump_bin, "-d", "-j", ".text.vm_hot", str(obj_path)], text=True)
    hot_addrs = [int(m.group(1), 16) for m in re.finditer(r"^([0-9a-fA-F]+)\s+<[^>]+>:", dis, re.M)]
    hot_fns = len(hot_addrs)
    hot_align16_pct = round(100.0 * sum(1 for a in hot_addrs if (a & 15) == 0) / max(1, hot_fns), 1)
    if arch == "aarch64":
        hot_spills = sum(1 for ln in dis.splitlines() if re.search(r"\bsp\b", ln))
        hot_calls = sum(1 for ln in dis.splitlines() if re.search(r"\bbl\s", ln))
        hot_ind_br = sum(1 for ln in dis.splitlines() if re.search(r"\bbr\s+x[0-9]+", ln))
    else:
        hot_spills = sum(1 for ln in dis.splitlines() if re.search(r"\b(?:sub\s+\$0x[0-9a-f]+,%rsp|push[ql]?)\b", ln))
        hot_calls = sum(1 for ln in dis.splitlines() if re.search(r"\bcallq?\b", ln))
        hot_ind_br = sum(1 for ln in dis.splitlines() if re.search(r"\bjmpq?\s+\*", ln))
    return {
        "vm_hot_bytes": hot_bytes,
        "vm_hot_kib": round(hot_bytes / 1024.0, 2),
        "vm_cold_bytes": cold_bytes,
        "vm_cold_kib": round(cold_bytes / 1024.0, 2),
        "vm_hot_fns": hot_fns,
        "vm_hot_align16_pct": hot_align16_pct,
        "vm_hot_spills": hot_spills,
        "vm_hot_calls": hot_calls,
        "vm_hot_indirect_br": hot_ind_br,
    }

SUITE_P64_STEMS: dict[str, list[str]] = {
    "Collatz": ["collatz_sweep", "collatz"],
    "LRAT": ["lrat"],
    "UnionFind": ["uf"],
    "BigNum": ["bignum"],
    "Arisca": ["arisca"],
    "Bitblast": ["bv"],
    "Cec": ["cec"],
    "Kissat": ["kissat"],
}


PORTABLE_ARM64_FLAGS: tuple[str, ...] = ("-march=armv8.2-a+lse", "-mtune=neoverse-v2")
DEFAULT_ARM64_MCPU = "portable"


def resolve_arm64_target_flags(
    arch: str,
    arm64_mcpu: str = DEFAULT_ARM64_MCPU,
) -> list[str]:
    """Return AArch64 ISA/tuning flags; default and `neoverse-v2` emit portable ARMv8.2-A+LSE."""
    if arch != "aarch64" or not arm64_mcpu:
        return []
    # Keep DevRez Ampere Altra (Neoverse-N1, ARMv8.2-A) nodes compatible by default while
    # still tuning scheduling for Neoverse-V2; explicit CPU overrides still pass -mcpu=.
    if arm64_mcpu in ("portable", "armv8.2-a+lse", "neoverse-v2"):
        return list(PORTABLE_ARM64_FLAGS)
    return [f"-mcpu={arm64_mcpu}"]


def resolve_vm_flags(
    arch: str,
    mode: str,
    arm64_mcpu: str = DEFAULT_ARM64_MCPU,
    vm_engine: str = "raw",
) -> list[str]:
    """Return target tuning + tail-duplication flags for `Pack64VM` / `Pack64VMStep`."""
    flags = resolve_arm64_target_flags(arch, arm64_mcpu)

    if mode == "o3":
        return flags
    if mode == "fi6":
        return [*flags, *FI6_TAILDUP_FLAGS]
    if mode == "default":
        return [*flags, *LAKE_TAILDUP_FLAGS]
    if mode == "auto":
        if vm_engine == "raw":
            # Unmodified `leanc` C defaults to standard `-O3 -flto=thin -fno-semantic-interposition`
            # (plus portable ARMv8.2-A+LSE tuned for Neoverse-V2 on AArch64) without pre-Tier62 bloat.
            return flags
        if arch == "aarch64":
            # On AArch64, JumpTableDest16 is non-duplicable (ind_br=1), so -enable-tail-merge=false
            # only inflates .text; portable FI-6 flags keep runPackedLoop at ~10.1 KiB (15.4% of 64K L1i).
            return [*flags, *FI6_TAILDUP_FLAGS]
        return [*flags, *LAKE_TAILDUP_FLAGS, *FI6_TAILDUP_FLAGS]
    raise ValueError(f"Unsupported --vm-flags '{mode}' (expected auto|default|fi6|o3)")


def build_3lane_workload_specs(suites: list[str]) -> list[dict[str, str]]:
    """Build 3-lane (`clang`, `leanqbe`, `fastinterp`) relocatable workload specs."""
    base = stg_c0.build_workload_specs(suites)
    out: list[dict[str, str]] = []
    for sp in base:
        pfx = stg_c0.SUITE_BIN_PREFIX[sp["suite"]]
        out.append({
            "suite": sp["suite"],
            "workload": sp["workload"],
            "kind": sp["kind"],
            "clang_bin": sp["clang_bin"],
            "leanqbe_bin": sp["leanqbe_bin"],
            "fastinterp_bin": f"bin/{pfx}_fi",
            "args": sp["args"],
        })
    return out


def format_3lane_workloads_tsv(specs: list[dict[str, str]]) -> str:
    lines = ["#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\tfastinterp_bin\targs"]
    for sp in specs:
        lines.append(
            f"{sp['suite']}\t{sp['workload']}\t{sp['kind']}\t"
            f"{sp['clang_bin']}\t{sp['leanqbe_bin']}\t{sp['fastinterp_bin']}\t{sp['args']}"
        )
    return "\n".join(lines) + "\n"


def format_2lane_compat_tsv(specs: list[dict[str, str]], base_key: str, cand_key: str) -> str:
    lines = ["#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\targs"]
    for sp in specs:
        lines.append(
            f"{sp['suite']}\t{sp['workload']}\t{sp['kind']}\t"
            f"{sp[base_key]}\t{sp[cand_key]}\t{sp['args']}"
        )
    return "\n".join(lines) + "\n"


def parse_instr_constructors(instr_lean_path: pathlib.Path) -> list[tuple[str, list[tuple[str, str]]]]:
    """Parse `inductive Instr where` from `Instr.lean` into `(ctor_name, [(arg_name, type_name)])`."""
    text = instr_lean_path.read_text(encoding="utf-8")
    in_ind = False
    ctors: list[tuple[str, list[tuple[str, str]]]] = []
    for raw_ln in text.splitlines():
        if raw_ln.startswith("inductive Instr where"):
            in_ind = True
            continue
        if in_ind and raw_ln.startswith("  deriving"):
            break
        ln = raw_ln.strip()
        if not in_ind or not ln.startswith("| "):
            continue
        rest = ln[2:].strip()
        parts = rest.split(None, 1)
        cname = parts[0]
        args_spec = parts[1] if len(parts) > 1 else ""
        params: list[tuple[str, str]] = []
        for grp in re.finditer(r"\(([^()]+)\)", args_spec):
            names_s, ty_s = grp.group(1).split(":", 1)
            ty = ty_s.strip()
            for v in names_s.split():
                params.append((v.strip(), ty))
        ctors.append((cname, params))
    if not ctors:
        raise RuntimeError(f"Failed parsing Instr constructors from {instr_lean_path}")
    return ctors


def render_instr_codec_lean(ctors: list[tuple[str, list[tuple[str, str]]]]) -> tuple[str, str]:
    """Generate matching 40-byte Lean encoder and decoder functions for `Instr`."""
    enc_arms: list[str] = []
    dec_arms: list[str] = []

    for tag, (cname, params) in enumerate(ctors):
        b_vars: list[str] = []
        u32_vars: list[str] = []
        s_vars: list[str] = []
        u64_vars: list[str] = []
        pat_vars = [f"x{i}" for i in range(len(params))]
        ctor_call_args: list[str] = []

        for idx, (_, ty) in enumerate(params):
            pv = pat_vars[idx]
            if ty in ("UInt8", "CmpCode"):
                ctor_call_args.append(f"b{len(b_vars)}")
                b_vars.append(pv)
            elif ty == "UInt32":
                ctor_call_args.append(f"u32_{len(u32_vars)}")
                u32_vars.append(pv)
            elif ty in ("Slot", "UInt16"):
                ctor_call_args.append(f"s{len(s_vars)}")
                s_vars.append(pv)
            elif ty == "UInt64":
                ctor_call_args.append(f"imm{len(u64_vars)}")
                u64_vars.append(pv)
            else:
                raise ValueError(f"Unsupported Instr field type '{ty}' in {cname}")

        assert len(b_vars) <= 2 and len(u32_vars) <= 1 and len(s_vars) <= 5 and len(u64_vars) <= 2
        b0 = b_vars[0] if len(b_vars) > 0 else "0"
        b1 = b_vars[1] if len(b_vars) > 1 else "0"
        u32_0 = u32_vars[0] if len(u32_vars) > 0 else "0"
        sv = [s_vars[j] if j < len(s_vars) else "0" for j in range(5)]
        im0 = u64_vars[0] if len(u64_vars) > 0 else "0"
        im1 = u64_vars[1] if len(u64_vars) > 1 else "0"

        pat = f".{cname}" + ("" if not pat_vars else (" " + " ".join(pat_vars)))
        enc_arms.append(
            f"  | {pat} => pushInstrRec out {tag} {b0} {b1} {u32_0} "
            f"{sv[0]} {sv[1]} {sv[2]} {sv[3]} {sv[4]} {im0} {im1}"
        )
        call_s = f".{cname}" + ("" if not ctor_call_args else (" " + " ".join(ctor_call_args)))
        dec_arms.append(f"  | {tag} => some ({call_s})")

    enc_fn = "\n".join([
        "def encodeInstr (out : ByteArray) (ins : Instr) : ByteArray :=",
        "  match ins with",
        *enc_arms,
    ])
    dec_fn = "\n".join([
        "def decodeInstrTag (tag b0 b1 : UInt8) (u32_0 : UInt32)",
        "    (s0 s1 s2 s3 s4 : Slot) (imm0 imm1 : UInt64) : Option Instr :=",
        "  match tag.toNat with",
        *dec_arms,
        "  | _ => none",
    ])
    return enc_fn, dec_fn


LOADER_PREAMBLE = """import LeanQbe.T.FastInterp.Pack64

set_option autoImplicit false

namespace FiPack64Codec

open LeanQbe.T.FastInterp

@[inline] def rdU8 (b : ByteArray) (o : Nat) : UInt8 :=
  if h : o < b.size then b[o]'h else 0

@[inline] def rdU16 (b : ByteArray) (o : Nat) : UInt16 :=
  (rdU8 b o).toUInt16 ||| ((rdU8 b (o + 1)).toUInt16 <<< 8)

@[inline] def rdU32 (b : ByteArray) (o : Nat) : UInt32 :=
  (rdU16 b o).toUInt32 ||| ((rdU16 b (o + 2)).toUInt32 <<< 16)

@[inline] def rdU64 (b : ByteArray) (o : Nat) : UInt64 :=
  (rdU32 b o).toUInt64 ||| ((rdU32 b (o + 4)).toUInt64 <<< 32)

def pushU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  pushU16 (pushU16 b v.toUInt16) (v >>> 16).toUInt16

def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32 (pushU32 b v.toUInt32) (v >>> 32).toUInt32

def pushInstrRec (out : ByteArray) (tag b0 b1 : UInt8) (u32_0 : UInt32)
    (s0 s1 s2 s3 s4 : Slot) (imm0 imm1 : UInt64) : ByteArray :=
  let o := (((out.push tag).push b0).push b1).push 0
  let o := pushU32 o u32_0
  let o := pushU16 (pushU16 (pushU16 (pushU16 (pushU16 o s0) s1) s2) s3) s4
  let o := (((((o.push 0).push 0).push 0).push 0).push 0).push 0
  pushU64 (pushU64 o imm0) imm1
"""

LOADER_POSTAMBLE = """
def decodeLimbSrc (k : UInt8) (ptr len : Slot) : Option LimbSrc :=
  match k.toNat with
  | 0 => some .zero
  | 1 => some (.uncond ptr)
  | 2 => some (.cond ptr len)
  | _ => none

def decodeFnsLoop (b : ByteArray) (base cnt idx : Nat) (acc : Array FnInfo) : Array FnInfo :=
  if idx < cnt then
    let o := base + idx * 16
    let fn : FnInfo := {
      entry := rdU32 b o
      codeLen := rdU32 b (o + 4)
      arity := rdU16 b (o + 8)
      retCount := rdU16 b (o + 10)
      numSlots := rdU16 b (o + 12)
    }
    decodeFnsLoop b base cnt (idx + 1) (acc.push fn)
  else acc
termination_by cnt - idx

def decodeColdLoop (b : ByteArray) (base cnt idx : Nat) (acc : Array Instr) :
    Option (Array Instr) :=
  if idx < cnt then
    let o := base + idx * 40
    match decodeInstrTag (rdU8 b o) (rdU8 b (o + 1)) (rdU8 b (o + 2)) (rdU32 b (o + 4))
        (rdU16 b (o + 8)) (rdU16 b (o + 10)) (rdU16 b (o + 12)) (rdU16 b (o + 14))
        (rdU16 b (o + 16)) (rdU64 b (o + 24)) (rdU64 b (o + 32)) with
    | none => none
    | some ins => decodeColdLoop b base cnt (idx + 1) (acc.push ins)
  else some acc
termination_by cnt - idx

def decodeLimbsLoop (b : ByteArray) (base cnt idx : Nat) (acc : Array LimbKernelDesc) :
    Option (Array LimbKernelDesc) :=
  if idx < cnt then
    let o := base + idx * 32
    let op : CarryOp := if rdU8 b o == 0 then .add else .sub
    match decodeLimbSrc (rdU8 b (o + 1)) (rdU16 b (o + 4)) (rdU16 b (o + 6)),
          decodeLimbSrc (rdU8 b (o + 2)) (rdU16 b (o + 8)) (rdU16 b (o + 10)) with
    | some sA, some sB =>
      let d : LimbKernelDesc := {
        op := op
        srcA := sA
        srcB := sB
        sOut := rdU16 b (o + 12)
        sIdx := rdU16 b (o + 14)
        sLim := rdU16 b (o + 16)
        sCarry := rdU16 b (o + 18)
        headerOff := (rdU32 b (o + 20)).toNat
        bodyOff := (rdU32 b (o + 24)).toNat
        exitOff := (rdU32 b (o + 28)).toNat
        isRotated := rdU8 b (o + 3) != 0
      }
      decodeLimbsLoop b base cnt (idx + 1) (acc.push d)
    | _, _ => none
  else some acc
termination_by cnt - idx

@[export fi_p64_decode_prog]
def decodeP64Prog (b : ByteArray) : Option PackedProg :=
  if b.size < 40 then none
  else if rdU8 b 0 != 76 || rdU8 b 1 != 81 || rdU8 b 2 != 80 || rdU8 b 3 != 54 ||
          rdU8 b 4 != 52 || rdU8 b 5 != 86 || rdU8 b 6 != 48 || rdU8 b 7 != 49 then none
  else
    let dirtyOk := rdU32 b 12 != 0
    let wLen := (rdU32 b 16).toNat
    let cLen := (rdU32 b 20).toNat
    let fCnt := (rdU32 b 24).toNat
    let coldCnt := (rdU32 b 28).toNat
    let limbCnt := (rdU32 b 32).toNat
    let stdCnt := (rdU32 b 36).toNat
    let oWords := 40
    let oConsts := oWords + wLen
    let oFns := oConsts + cLen
    let oCold := oFns + fCnt * 16
    let oLimbs := oCold + coldCnt * 40
    let oStd := oLimbs + limbCnt * 32
    if oStd > b.size then none
    else
      let words := b.extract oWords oConsts
      let consts := b.extract oConsts oFns
      let fns := decodeFnsLoop b oFns fCnt 0 (Array.mkEmpty fCnt)
      match decodeColdLoop b oCold coldCnt 0 (Array.mkEmpty coldCnt),
            decodeLimbsLoop b oLimbs limbCnt 0 (Array.mkEmpty limbCnt),
            decodeStdKernelsLoop b stdCnt 0 oStd (Array.mkEmpty stdCnt) with
      | some cold, some limbs, some (stdKernels, oEnd) =>
        if oEnd != b.size then none
        else
          some {
            words := words
            consts := consts
            cold := cold
            fns := fns
            fnNames := #[]
            limbs := limbs
            stdKernels := stdKernels
            dirtyOk := dirtyOk
          }
      | _, _, _ => none

end FiPack64Codec
"""


def render_stage_emit_p64_lean(
    enc_fn: str,
    dec_fn: str,
    suites: list[str],
    bytecode_dir: pathlib.Path,
    meta_json_path: pathlib.Path,
) -> str:
    """Render `StageEmitP64.lean` compiling selected C0 suites to validated `.p64` files."""
    imports = [
        "import LeanQbe.T.FastInterp.Pack64",
        "import LeanQbe.T.FastInterp.ParallelCompile",
        "import LeanQbe.T.FastInterp.IrPrepass",
        "import LeanQbe.T.Inline",
        "import LeanQbe.T.InlinePlan",
        "import LeanQbe.T.Notation",
    ]
    if "Collatz" in suites:
        imports += [
            "import LeanQbe.T.Examples.FastInterp.BenchCollatz",
            "import LeanQbe.T.Examples.Native.Collatz",
        ]
    if "UnionFind" in suites:
        imports += ["import LeanQbe.T.Examples.UnionFindProg"]
    if "LRAT" in suites:
        imports += ["import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module"]
    if "BigNum" in suites:
        imports += ["import LeanQbe.T.LeanLCNF.LcnfC0Full"]
    if "Arisca" in suites:
        imports += ["import LeanQbe.T.Examples.FastInterp.AriscaFi"]
    if "Bitblast" in suites:
        imports += [
            "import LeanQbe.T.Examples.Bitblast.Src.Full",
            "import LeanQbe.T.Examples.FastInterp.BvFi",
            "import LeanQbe.T.Examples.Kissat.Src.Full",
            "import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan",
        ]
    if "Cec" in suites:
        imports += [
            "import LeanQbe.T.Examples.FastInterp.CecFi",
            "import LeanQbe.T.Examples.Cec.KissatLinkMod",
        ]
    if "Kissat" in suites:
        imports += [
            "import LeanQbe.T.Examples.Kissat.Src.Full",
            "import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan",
            "import LeanQbe.T.Examples.FastInterp.KissatFi",
        ]

    wrappers: list[str] = ["""
def dedupPlanSyms : List Sym → List Sym → List Sym
  | seen, [] => seen.reverse
  | seen, x :: xs => if seen.contains x then dedupPlanSyms seen xs else dedupPlanSyms (x :: seen) xs

def extraTargetsForSym (extra : InlPlan) (caller : Sym) : List Sym :=
  extra.foldl (fun acc (k, cs) => if k == caller then acc ++ cs else acc) []

def mergePlan (base extra : InlPlan) : InlPlan :=
  let baseSyms := base.map Prod.fst
  let mergedBase := base.map fun (caller, cs) =>
    (caller, dedupPlanSyms [] (cs ++ extraTargetsForSym extra caller))
  let newCallers := dedupPlanSyms [] ((extra.map Prod.fst).filter fun k => !baseSyms.contains k)
  mergedBase ++ newCallers.map fun k => (k, dedupPlanSyms [] (extraTargetsForSym extra k))
"""]
    emit_calls: list[str] = []
    bdir_esc = str(bytecode_dir).replace("\\", "\\\\").replace('"', '\\"')
    meta_esc = str(meta_json_path).replace("\\", "\\\\").replace('"', '\\"')

    if "Collatz" in suites:
        wrappers.append("""
open LeanQbe.T.Examples.Native.Collatz in
open LeanQbe.T.Examples.FastInterp in
def stageCollatzSweepFn : Fn :=
  tqbe $collatz_sweep_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %lim =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      loop @sw(%k:l = %lim) {
        %done =b ceql %k, 0
        jnz %done, { ret 1 }, {
          %r =l call $collatz_check(%k, %fuel)
          %bad =b ceql %r, 0
          jnz %bad, { ret 0 }, {
            %k1 =l sub %k, 1
            continue @sw(%k1)
          }
        }
      }
    }
  }

open LeanQbe.T.Examples.Native.Collatz in
open LeanQbe.T.Examples.FastInterp in
def stageCollatzSweepMod : Module :=
  fiPrepassPar [("collatz_sweep_fi", ["collatz_check"])]
    (linkEntry collatzMod stageCollatzSweepFn collatzFiExtern)
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "collatz_sweep" stageCollatzSweepMod '
            f'"collatz_sweep_fi" "{bdir_esc}/collatz_sweep.p64")'
        )
        emit_calls.append(
            f'  rows := rows.push (← emitOne "collatz" '
            f'LeanQbe.T.Examples.FastInterp.collatzFiMod "collatz_fi" "{bdir_esc}/collatz.p64")'
        )

    if "LRAT" in suites:
        wrappers.append("""
def stageLratMod : Module :=
  let m0 := LeanQbe.T.Examples.LratBytes.lratBytesModule
  fiPrepassPar (policyToInlPlan InlinePolicy.b5 m0) m0
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "lrat" stageLratMod '
            f'"lrat_check_bytes" "{bdir_esc}/lrat.p64")'
        )

    if "UnionFind" in suites:
        wrappers.append("""
def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (seed mask : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %ns =l add %seed, 0x9e3779b97f4a7c15
    %t1 =l shr %ns, 30
    %t2 =l xor %ns, %t1
    %t3 =l mul %t2, 0xbf58476d1ce4e5b9
    %t4 =l shr %t3, 27
    %t5 =l xor %t3, %t4
    %t6 =l mul %t5, 0x94d049bb133111eb
    %t7 =l shr %t6, 31
    %z =l xor %t6, %t7
    %idx =l and %z, %mask
    ⟨k ns idx⟩
  }

def stageUfFiFn : Fn :=
  tqbe $uf_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 24
    jnz %short, { ret 0 }, {
      %cnt =l load %p1
      %p1_8 =l add %p1, 8
      %rounds =l load %p1_8
      %p1_16 =l add %p1, 16
      %use_inl =l load %p1_16
      %zcnt =b ceql %cnt, 0
      jnz %zcnt, { ret 0 }, {
        %mask =l sub %cnt, 1
        %p2chk =l and %cnt, %mask
        %notp2 =b cnel %p2chk, 0
        jnz %notp2, { ret 0 }, {
          %cap =l shr %n, 3
          %badCap =b cultl %cap, %cnt
          jnz %badCap, { ret 0 }, {
            %pairs =l shr %cnt, 1
            %queries =l shl %cnt, 1
            loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
              %rdone =b ceql %remR, 0
              jnz %rdone, { ret %chk }, {
                loop @ilp(%i:l = 0) {
                  %ilt =b cultl %i, %cnt
                  jnz %ilt, {
                    %ioff =l shl %i, 3
                    %ia =l add %po, %ioff
                    store %i, %ia
                    %i1 =l add %i, 1
                    continue @ilp(%i1)
                  }, {
                    loop @ulp(%remU:l = %pairs, %sU:l = %seed) {
                      %udone =b ceql %remU, 0
                      jnz %udone, {
                        loop @flp(%remF:l = %queries, %sF:l = %sU, %cF:l = %chk) {
                          %fdone =b ceql %remF, 0
                          jnz %fdone, {
                            %remR1 =l sub %remR, 1
                            continue @rlp(%remR1, %sF, %cF)
                          }, {
                            %nsF:l, %x:l <- ufSplitMixK(%sF, %mask)
                            %root =l call $find(%po, %x)
                            %cm =l mul %cF, 1315423911
                            %cF1 =l xor %cm, %root
                            %remF1 =l sub %remF, 1
                            continue @flp(%remF1, %nsF, %cF1)
                          }
                        }
                      }, {
                        %s1:l, %a:l <- ufSplitMixK(%sU, %mask)
                        %s2:l, %b:l <- ufSplitMixK(%s1, %mask)
                        %remU1 =l sub %remU, 1
                        %isinl =b cnel %use_inl, 0
                        jnz %isinl, {
                          call $unionInline(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }, {
                          call $union(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

def stageUfMod : Module :=
  fiPrepassNoInlPar { fns := LeanQbe.T.Examples.UnionFind.ufFns ++ [stageUfFiFn], externs := [], exits := [] }
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "uf" stageUfMod "uf_fi" "{bdir_esc}/uf.p64")'
        )

    if "BigNum" in suites:
        wrappers.append("""
def stageBignumFiFn : Fn :=
  tqbe $bignum_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %b1 =l sub %len1, 16
      %m1 =l and %b1, 7
      %bad1 =b cnel %m1, 0
      jnz %bad1, { ret 0 }, {
        %m2 =l and %len2, 7
        %bad2 =b cnel %m2, 0
        jnz %bad2, { ret 0 }, {
          %po63 =l add %po, 63
          %w =l and %po63, 18446744073709551552
          %pad =l sub %w, %po
          %badn =b cultl %n, %pad
          jnz %badn, { ret 0 }, {
            %avail =l sub %n, %pad
            %cap =l shr %avail, 3
            %na =l shr %b1, 3
            %nb =l shr %len2, 3
            %a =l add %p1, 16
            %op =l load %p1
            %isMul =b ceql %op, 0
            jnz %isMul, {
              %need =l add %na, %nb
              %badOut =b cultl %cap, %need
              jnz %badOut, { ret 0 }, {
                %tn =l call $bn_mul(%a, %na, %p2, %nb, %w)
                ret %tn
              }
            }, {
              %isAdd =b ceql %op, 1
              jnz %isAdd, {
                %na1 =l add %na, 1
                %badA =b cultl %cap, %na1
                jnz %badA, { ret 0 }, {
                  %nb1 =l add %nb, 1
                  %badB =b cultl %cap, %nb1
                  jnz %badB, { ret 0 }, {
                    %tn =l call $bn_add(%a, %na, %p2, %nb, %w)
                    ret %tn
                  }
                }
              }, {
                %isDiv =b ceql %op, 2
                jnz %isDiv, {
                  %za =b ceql %na, 0
                  jnz %za, { ret 0 }, {
                    %zb =b ceql %nb, 0
                    jnz %zb, { ret 0 }, {
                      %need =l add %na, %nb
                      %badOut =b cultl %cap, %need
                      jnz %badOut, { ret 0 }, {
                        %nb1 =l sub %nb, 1
                        %offB =l shl %nb1, 3
                        %topPtr =l add %p2, %offB
                        %topB =l load %topPtr
                        %zeroTop =b ceql %topB, 0
                        jnz %zeroTop, { ret 0 }, {
                          %qOff =l shl %na, 3
                          %rPtr =l add %w, %qOff
                          call $bn_divmod(%a, %na, %p2, %nb, %w, %rPtr)
                          ret 1
                        }
                      }
                    }
                  }
                }, {
                  ret 0
                }
              }
            }
          }
        }
      }
    }
  }

def stageBignumFiMod : Module :=
  { fns := LeanQbe.T.LeanLCNF.rtC0CoreMod.fns ++ [stageBignumFiFn]
    externs := []
    exits := LeanQbe.T.LeanLCNF.rtC0CoreMod.exits }

def stageBignumFiPlan : InlPlan :=
  [ ("bn_nat_from_limbs", ["bn_trim", "bn_copy"])
  , ("bn_int_from_limbs", ["bn_trim", "bn_copy"])
  , ("bn_load_nat", ["bn_copy"])
  , ("bn_load_int", ["bn_copy"])
  , ("bn_cmp", ["bn_trim", "bn_cmp_fixed"])
  , ("bn_add", ["bn_trim"])
  , ("bn_add_one", ["bn_trim"])
  , ("bn_sub", ["bn_trim"])
  , ("bn_sub_one", ["bn_trim"])
  , ("bn_mul", ["bn_zero", "bn_trim"])
  , ("bn_bitwise", ["bn_trim"])
  , ("bn_shl", ["bn_zero", "bn_copy", "bn_trim"])
  , ("bn_shr", ["bn_copy", "bn_trim"])
  , ("bn_divmod", ["bn_zero", "bn_cmp_fixed"])
  , ("bn_nat_pow", ["bn_nat_len", "bn_copy"])
  , ("bn_nat_gcd", ["bn_nat_len", "bn_require_scratch", "bn_copy", "bn_trim"])
  , ("lcnf_nat_arith", ["bn_nat_len", "bn_require_scratch"])
  , ("lcnf_nat_bits", ["bn_trim", "bn_nat_len", "bn_require_scratch"])
  , ("lcnf_int_conv", ["bn_nat_len", "bn_require_scratch", "bn_int_len"])
  , ("lcnf_int_addsub_cmp", ["bn_int_len", "bn_require_scratch"])
  , ("lcnf_int_muldiv", ["bn_int_len", "bn_require_scratch", "bn_copy", "bn_trim"])
  ]
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "bignum" '
            f'(fiPrepassPar stageBignumFiPlan stageBignumFiMod) '
            f'"bignum_fi" "{bdir_esc}/bignum.p64")'
        )

    if "Arisca" in suites:
        wrappers.append("""
def stageAriscaExtraPlan : InlPlan :=
  [ ("ar_parse_art_header_and_tables", ["ar_next_word"])
  , ("ar_sort_combine", ["ar_mcmp"])
  , ("ar_gallop", ["ar_mcmp"])
  , ("ar_merge_products", ["ar_gallop", "ar_mcmp"])
  , ("ar_apply", ["ar_cmul", "ar_munion", "ar_mvanish"])
  , ("ar_build_R", ["ar_mcmp"])
  , ("ar_dmul", ["ar_dzero"])
  , ("ar_dcanon", ["ar_mcmp"])
  , ("ar_install_rule", ["ar_mvanish"])
  , ("ar_do_gate", ["ar_next_word", "ar_dmul"])
  , ("ar_do_cone", ["ar_next_word"])
  , ("arisca_check_aig", ["ar_next_word"])
  ]

def stageAriscaMod : Module :=
  let m0 := LeanQbe.T.Examples.FastInterp.ariscaFiMod
  fiPrepassPar (mergePlan (policyToInlPlan (InlinePolicy.const 40) m0) stageAriscaExtraPlan) m0
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "arisca" stageAriscaMod '
            f'"arisca_check_fi" "{bdir_esc}/arisca.p64")'
        )

    if "Bitblast" in suites:
        wrappers.append("""
def stageBvMod : Module :=
  let kInl := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan
  let kb : Module := {
    fns := kInl.fns ++ LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns
    externs := []
    exits := []
  }
  let m0 := LeanQbe.T.Examples.FastInterp.bvFiModOf kb
  let plan := mergePlan (policyToInlPlan (InlinePolicy.const 40) m0)
    [("bv_dimacs_write", ["bv_write_lit"])]
  fiPrepassPar plan m0
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "bv" stageBvMod '
            f'"bv_solve_fi" "{bdir_esc}/bv.p64")'
        )

    if "Cec" in suites:
        wrappers.append("""
def stageCecMod : Module :=
  let m0 := LeanQbe.T.Examples.FastInterp.cecFiModOf
    LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
  fiPrepassPar (policyToInlPlan (InlinePolicy.const 40) m0) m0
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "cec" stageCecMod "cec_check_fi" "{bdir_esc}/cec.p64")'
        )

    if "Kissat" in suites:
        wrappers.append("""
def stageKissatExtraPlan : InlPlan :=
  [ ("kitten_add_clause", ["kitten_watch_clause"])
  , ("kitten_propagate", ["kitten_assign"])
  , ("kitten_analyze", ["kitten_move_to_front", "kitten_analyze_clause"])
  , ("kitten_solve", ["kitten_propagate", "kitten_analyze", "kitten_assign", "kitten_backtrack"])
  , ("kissat_new_clause", ["kissat_push_watch"])
  , ("kissat_parse_clause", ["kissat_next_lit"])
  , ("kissat_minimize_literal", ["kissat_minimize_mark"])
  , ("kissat_shrink_lower_literal", ["kissat_minimize_mark"])
  , ("kissat_shrink_block", ["kissat_minimize_mark", "kissat_shrink_lower_literal"])
  , ("kissat_shrink_and_minimize_impl", ["kissat_minimize_mark"])
  ]

def stageKissatMod : Module :=
  let m0 := LeanQbe.T.Examples.FastInterp.kissatFiModOfMod
    LeanQbe.T.Examples.Kissat.Src.Full.kissatModule
  let plan := mergePlan LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan stageKissatExtraPlan
  fiPrepassPar plan m0
""")
        emit_calls.append(
            f'  rows := rows.push (← emitOne "kissat" stageKissatMod '
            f'"kissat_solve_fi" "{bdir_esc}/kissat.p64")'
        )

    uniq_imports = "\n".join(dict.fromkeys(imports))
    return f"""{uniq_imports}

set_option autoImplicit false

namespace FiStageEmit

open LeanQbe.T
open LeanQbe.T.FastInterp

@[inline] def rdU8 (b : ByteArray) (o : Nat) : UInt8 :=
  if h : o < b.size then b[o]'h else 0

@[inline] def rdU16 (b : ByteArray) (o : Nat) : UInt16 :=
  (rdU8 b o).toUInt16 ||| ((rdU8 b (o + 1)).toUInt16 <<< 8)

@[inline] def rdU32 (b : ByteArray) (o : Nat) : UInt32 :=
  (rdU16 b o).toUInt32 ||| ((rdU16 b (o + 2)).toUInt32 <<< 16)

@[inline] def rdU64 (b : ByteArray) (o : Nat) : UInt64 :=
  (rdU32 b o).toUInt64 ||| ((rdU32 b (o + 4)).toUInt64 <<< 32)

def pushU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  pushU16 (pushU16 b v.toUInt16) (v >>> 16).toUInt16

def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32 (pushU32 b v.toUInt32) (v >>> 32).toUInt32

def pushInstrRec (out : ByteArray) (tag b0 b1 : UInt8) (u32_0 : UInt32)
    (s0 s1 s2 s3 s4 : Slot) (imm0 imm1 : UInt64) : ByteArray :=
  let o := (((out.push tag).push b0).push b1).push 0
  let o := pushU32 o u32_0
  let o := pushU16 (pushU16 (pushU16 (pushU16 (pushU16 o s0) s1) s2) s3) s4
  let o := (((((o.push 0).push 0).push 0).push 0).push 0).push 0
  pushU64 (pushU64 o imm0) imm1

{enc_fn}

{dec_fn}

{LOADER_POSTAMBLE.replace("namespace FiPack64Codec", "").replace("end FiPack64Codec", "").replace("@[export fi_p64_decode_prog]", "")}

def encodeSrcKind : LimbSrc → UInt8
  | .zero => 0 | .uncond _ => 1 | .cond _ _ => 2

def serializeP64 (pp : PackedProg) (entryIdx : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (40 + pp.words.size + pp.consts.size + pp.fns.size * 16)
  for ch in [76, 81, 80, 54, 52, 86, 48, 49] do
    out := out.push (UInt8.ofNat ch)
  out := pushU32 out (UInt32.ofNat entryIdx)
  out := pushU32 out (if pp.dirtyOk then 1 else 0)
  out := pushU32 out (UInt32.ofNat pp.words.size)
  out := pushU32 out (UInt32.ofNat pp.consts.size)
  out := pushU32 out (UInt32.ofNat pp.fns.size)
  out := pushU32 out (UInt32.ofNat pp.cold.size)
  out := pushU32 out (UInt32.ofNat pp.limbs.size)
  out := pushU32 out (UInt32.ofNat pp.stdKernels.size)
  out := out ++ pp.words
  out := out ++ pp.consts
  for fn in pp.fns do
    out := pushU32 out fn.entry
    out := pushU32 out fn.codeLen
    out := pushU16 out fn.arity
    out := pushU16 out fn.retCount
    out := pushU16 out fn.numSlots
    out := pushU16 out 0
  for ins in pp.cold do
    out := encodeInstr out ins
  for d in pp.limbs do
    out := out.push (match d.op with | .add => 0 | .sub => 1)
    out := out.push (encodeSrcKind d.srcA)
    out := out.push (encodeSrcKind d.srcB)
    out := out.push (if d.isRotated then 1 else 0)
    out := pushU16 out d.srcA.ptrSlot
    out := pushU16 out d.srcA.lenSlot
    out := pushU16 out d.srcB.ptrSlot
    out := pushU16 out d.srcB.lenSlot
    out := pushU16 out d.sOut
    out := pushU16 out d.sIdx
    out := pushU16 out d.sLim
    out := pushU16 out d.sCarry
    out := pushU32 out (UInt32.ofNat d.headerOff)
    out := pushU32 out (UInt32.ofNat d.bodyOff)
    out := pushU32 out (UInt32.ofNat d.exitOff)
  for sk in pp.stdKernels do
    out := encodeStdKernelEntry out sk
  return out

def countSubop (ks : Array StdKernelEntry) (sub : UInt8) : Nat :=
  ks.foldl (fun acc e => if e.desc.subop == sub then acc + 1 else acc) 0

def emitOne (name : String) (M : Module) (entrySym : String) (outPath : String) : IO String := do
  let P0 ← match compilePar M with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"compile {{name}} failed: {{reprStr e}}")
  let P := fusePar (slotAllocPar P0)
  let pp := packProg P
  if !(checkPacked P pp) then
    throw (IO.userError s!"checkPacked validation failed on {{name}}")
  let entryIdx ← match P.findFn entrySym with
    | some idx => pure idx
    | none => throw (IO.userError s!"missing entry '{{entrySym}}' in {{name}}")
  let blob := serializeP64 pp entryIdx
  match decodeP64Prog blob with
  | none => throw (IO.userError s!"decodeP64Prog roundtrip returned none on {{name}}")
  | some pp2 =>
    if pp2.words != pp.words || pp2.consts != pp.consts || pp2.cold != pp.cold ||
       pp2.fns != pp.fns || pp2.limbs != pp.limbs || pp2.stdKernels != pp.stdKernels ||
       pp2.dirtyOk != pp.dirtyOk then
      throw (IO.userError s!"decodeP64Prog roundtrip mismatch on {{name}}")
  IO.FS.writeBinFile outPath blob
  return "{{\\"stem\\":\\"" ++ name ++ "\\",\\"entry\\":\\"" ++ entrySym ++
    "\\",\\"fns\\":" ++ toString pp.fns.size ++
    ",\\"insns\\":" ++ toString P.code.size ++
    ",\\"words_bytes\\":" ++ toString pp.words.size ++
    ",\\"consts_bytes\\":" ++ toString pp.consts.size ++
    ",\\"cold_count\\":" ++ toString pp.cold.size ++
    ",\\"limb_kernels\\":" ++ toString pp.limbs.size ++
    ",\\"std_kernels\\":" ++ toString pp.stdKernels.size ++
    ",\\"mem_kernels\\":" ++ toString (countSubop pp.stdKernels 0) ++
    ",\\"limb_add_kernels\\":" ++ toString (countSubop pp.stdKernels 1) ++
    ",\\"scan_kernels\\":" ++ toString (countSubop pp.stdKernels 2) ++
    ",\\"leb128_kernels\\":" ++ toString (countSubop pp.stdKernels 3) ++
    ",\\"mem_bit_kernels\\":" ++ toString (countSubop pp.stdKernels 4) ++
    ",\\"nat_gcd_kernels\\":" ++ toString (countSubop pp.stdKernels 5) ++
    ",\\"indirect_scan_kernels\\":" ++ toString (countSubop pp.stdKernels 6) ++
    ",\\"sort_shift_kernels\\":" ++ toString (countSubop pp.stdKernels 7) ++
    ",\\"float64_kernels\\":" ++ toString (countSubop pp.stdKernels 8) ++
    ",\\"dirty_ok\\":" ++ (if pp.dirtyOk then "true" else "false") ++
    ",\\"p64_bytes\\":" ++ toString blob.size ++ "}}"

{"".join(wrappers)}

end FiStageEmit

open LeanQbe.T LeanQbe.T.FastInterp FiStageEmit in
def main : IO UInt32 := do
  let mut rows : Array String := #[]
{chr(10).join("  " + c.lstrip() for c in emit_calls)}
  let js := "[" ++ String.intercalate ",\\n" rows.toList ++ "]\\n"
  IO.FS.writeFile "{meta_esc}" js
  return 0
"""


def ensure_fi_artifacts(root: pathlib.Path, arches: list[str], suites: list[str],
                        work_dir: pathlib.Path, jobs: int, fi_only: bool) -> None:
    """Restore/build missing Lean `.olean`, `.c`, and `.c.o.export` artifacts via `build_bounded.sh`."""
    if not fi_only:
        stg_c0.ensure_export_objs(root, arches, work_dir, jobs=jobs)
    need_mods = [
        *PACK64_VM_CLOSURE_MODULES,
        "LeanQbe.T.FastInterp.ParallelCompile",
        "LeanQbe.T.FastInterp.IrPrepass",
        "LeanQbe.T.Inline",
        "LeanQbe.T.InlinePlan",
        "LeanQbe.T.Notation",
    ]
    if not fi_only:
        need_mods += ["LeanQbe.T.MainInline", "LeanQbe.T.Driver"]
        for arch in arches:
            if arch == "x86_64":
                need_mods += ["LeanQbe.T.Amd64.Isa", "LeanQbe.T.Amd64.PrintATTAlign"]
            else:
                need_mods += ["LeanQbe.T.Arm64.Isa", "LeanQbe.T.Arm64.PrintAlign"]

    if "Collatz" in suites:
        need_mods += ["LeanQbe.T.Examples.FastInterp.BenchCollatz", "LeanQbe.T.Examples.Native.Collatz"]
    if "LRAT" in suites:
        need_mods += ["LeanQbe.T.Examples.LratBytes.Spec.Lib.Module"]
    if "UnionFind" in suites:
        need_mods += ["LeanQbe.T.Examples.UnionFindProg"]
    if "BigNum" in suites:
        need_mods += ["LeanQbe.T.LeanLCNF.LcnfC0Full"]
    if "Arisca" in suites:
        need_mods += ["LeanQbe.T.Examples.Arisca.Src.Module", "LeanQbe.T.Examples.FastInterp.AriscaFi"]
    if "Bitblast" in suites:
        need_mods += ["LeanQbe.T.Examples.Bitblast.Src.Full", "LeanQbe.T.Examples.FastInterp.BvFi",
                      "LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan"]
    if "Cec" in suites:
        need_mods += ["LeanQbe.T.Examples.Cec.Src.Module", "LeanQbe.T.Examples.FastInterp.CecFi",
                      "LeanQbe.T.Examples.Cec.KissatLinkMod"]
    if "Kissat" in suites:
        need_mods += ["LeanQbe.T.Examples.Kissat.Src.Full", "LeanQbe.T.Examples.Kissat.Src.InlPolicy",
                      "LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan"]

    unique_mods = list(dict.fromkeys(need_mods))
    subprocess.run(["bash", str(root / "scripts/beam_bounded.sh"), "stop"],
                   cwd=str(root), stdin=subprocess.DEVNULL, capture_output=True, check=False)
    prof._run(
        [
            "env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
            "bash", str(root / "scripts/build_bounded.sh"),
            "-j", str(min(8, max(1, jobs))), "-m", "24G", "-t", "1200", "--wfail",
            *unique_mods,
        ],
        cwd=root, timeout=1200.0,
    )


def stage_p64_bytecode_and_loader_c(
    root: pathlib.Path,
    suites: list[str],
    shared_wdir: pathlib.Path,
    jobs: int = 8,
    emit_bin_cache: pathlib.Path | None = None,
) -> tuple[pathlib.Path, pathlib.Path, list[dict[str, Any]]]:
    """Emit `.p64` pure-bytecode programs + `FiPack64Loader.c` once for all target arches."""
    bc_cache = shared_wdir / "bytecode_shared"
    bc_cache.mkdir(parents=True, exist_ok=True)
    emit_obj_dir = shared_wdir / "emit_obj"
    emit_obj_dir.mkdir(parents=True, exist_ok=True)
    meta_json = shared_wdir / "p64_meta.json"
    loader_lean = shared_wdir / "FiPack64Loader.lean"
    loader_c = shared_wdir / "FiPack64Loader.c"

    clean_env = {
        k: v for k, v in os.environ.items()
        if k not in ("CC", "LEAN_CC", "AARCH64_CC", "C_INCLUDE_PATH", "CPATH")
    }

    ctors = parse_instr_constructors(root / "LeanQbe/T/FastInterp/Instr.lean")
    enc_fn, dec_fn = render_instr_codec_lean(ctors)
    loader_lean.write_text(
        f"{LOADER_PREAMBLE}\n{dec_fn}\n{LOADER_POSTAMBLE}",
        encoding="utf-8",
    )

    if not loader_c.is_file():
        prof._run(
            ["lake", "env", "lean", "-R", str(shared_wdir), "-c", str(loader_c), str(loader_lean)],
            cwd=root, env=clean_env, timeout=120.0,
        )

    expected_stems = [st for s in suites for st in SUITE_P64_STEMS[s]]
    if meta_json.is_file() and all((bc_cache / f"{st}.p64").is_file() for st in expected_stems):
        meta = json.loads(meta_json.read_text(encoding="utf-8"))
        return bc_cache, loader_c, meta

    emit_lean = shared_wdir / "StageEmitP64.lean"
    emit_c = emit_obj_dir / "StageEmitP64.c"
    emit_o = emit_obj_dir / "StageEmitP64.o"
    key = hashlib.sha256(",".join(suites).encode("utf-8")).hexdigest()[:10]
    emit_bin = (
        emit_bin_cache.with_name(f"{emit_bin_cache.name}_p64_{key}")
        if emit_bin_cache is not None
        else (emit_obj_dir / f"stage_emit_p64_{key}")
    )
    emit_lean.write_text(
        render_stage_emit_p64_lean(enc_fn, dec_fn, suites, bc_cache, meta_json),
        encoding="utf-8",
    )

    if not (emit_bin.is_file() and os.access(emit_bin, os.X_OK)):
        prof._run(
            ["lake", "env", "lean", "-R", str(shared_wdir), "-c", str(emit_c), str(emit_lean)],
            cwd=root, env=clean_env, timeout=180.0,
        )
        prof._run(
            ["lake", "env", "leanc", "-O2", "-c", str(emit_c), "-o", str(emit_o)],
            cwd=root, env=clean_env, timeout=120.0,
        )
        probe = shared_wdir / "StageEmitLinkProbe.lean"
        imp_lines = [
            ln for ln in emit_lean.read_text(encoding="utf-8").splitlines()
            if ln.startswith("import ") and ln.strip() != "import LeanQbe.T.Notation"
        ]
        probe.write_text(
            "\n".join([
                "import Lean",
                *imp_lines,
                "open Lean in",
                "#eval show CoreM Unit from do",
                '  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"',
            ]),
            encoding="utf-8",
        )
        pr = prof._run(["lake", "env", "lean", str(probe)], cwd=root, env=clean_env, timeout=180.0)
        mods = [ln[4:].strip() for ln in pr.stdout.splitlines() if ln.startswith("MOD ")]
        ir_dir = root / ".lake/build/ir"
        obj_list = [str(emit_o)]
        cc_jobs: list[tuple[pathlib.Path, pathlib.Path, str]] = []
        missing_c: list[str] = []
        for m in mods:
            if not m.startswith(("LeanQbe", "Kraken")):
                continue
            rel = m.replace(".", "/")
            csrc = ir_dir / f"{rel}.c"
            if csrc.is_file():
                ko = emit_obj_dir / f"{m.replace('.', '_')}.o"
                obj_list.append(str(ko))
                needs, digest = prof._csrc_needs_cc(csrc, ko)
                if needs:
                    cc_jobs.append((csrc, ko, digest))
            else:
                missing_c.append(f"+{m}:c")

        if missing_c:
            prof._run(
                ["env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
                 "bash", str(root / "scripts/build_bounded.sh"),
                 "-j", str(min(8, max(1, jobs))), "-m", "24G", "-t", "600", "--wfail", *missing_c],
                cwd=root, timeout=600.0,
            )
            for m_spec in missing_c:
                m = m_spec[1:-2]
                rel = m.replace(".", "/")
                csrc = ir_dir / f"{rel}.c"
                ko = emit_obj_dir / f"{m.replace('.', '_')}.o"
                obj_list.append(str(ko))
                needs, digest = prof._csrc_needs_cc(csrc, ko)
                if needs:
                    cc_jobs.append((csrc, ko, digest))

        if cc_jobs:
            leanc_bin = str(find_lean_toolchain_dir(root) / "bin/leanc")
            with ThreadPoolExecutor(max_workers=jobs) as ex:
                futs = [
                    ex.submit(
                        prof._compile_csrc_o1,
                        leanc_bin,
                        csrc,
                        ko,
                        digest,
                        root,
                        clean_env,
                        300.0,
                    )
                    for csrc, ko, digest in cc_jobs
                ]
                for fut in futs:
                    fut.result()

        rsp = shared_wdir / "stage_emit_p64.rsp"
        rsp.write_text("\n".join(obj_list) + "\n", encoding="utf-8")
        leanc_bin = str(find_lean_toolchain_dir(root) / "bin/leanc")
        prof._run([leanc_bin, f"@{rsp}", "-o", str(emit_bin)],
                  cwd=root, env=clean_env, timeout=240.0)

    prof._run([str(emit_bin)], cwd=root, env=clean_env, timeout=600.0)
    meta = json.loads(meta_json.read_text(encoding="utf-8"))
    for row in meta:
        p = bc_cache / f"{row['stem']}.p64"
        data = p.read_bytes()
        row["sha256"] = hashlib.sha256(data).hexdigest()
        row["relpath"] = f"bytecode/{p.name}"
    meta_json.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return bc_cache, loader_c, meta


def compile_static_fi_pack64(
    arch: str,
    tc_dir: pathlib.Path,
    cc_bin: str,
    base_link_cmd: list[str],
    loader_c: pathlib.Path,
    out_bin: pathlib.Path,
    work_dir: pathlib.Path,
    vm_flags_mode: str,
    arm64_mcpu: str,
    jobs: int,
    vm_engine: str = "raw",
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Cross-compile pure-bytecode `Pack64VM` closure + `fi_pack64_rt.c` into static `bin/fi_pack64`."""
    clang23 = tc_dir / "bin/clang"
    if not clang23.is_file():
        raise FileNotFoundError(f"Missing Lean toolchain Clang 23 at {clang23}")

    opt_mode = resolve_vm_opt_mode(arch, vm_engine)
    is_raw = opt_mode == "raw"

    ir_dir = ROOT / ".lake/build/ir"
    obj_dir = work_dir / f"fi_vm_obj_{arch}_{vm_engine}_{vm_flags_mode}"
    obj_dir.mkdir(parents=True, exist_ok=True)

    raw_vm_c = ir_dir / "LeanQbe/T/FastInterp/Pack64VM.c"
    if not raw_vm_c.is_file():
        raise FileNotFoundError(f"Missing generated C source: {raw_vm_c}")
    raw_vm_bytes = raw_vm_c.read_bytes()
    raw_vm_sha256 = hashlib.sha256(raw_vm_bytes).hexdigest()

    is_v6 = False
    vm_opt_c: pathlib.Path | None = None
    opt_num_arms = 0
    if is_raw:
        if b"opt_pack64_c:" in raw_vm_bytes:
            raise RuntimeError(
                f"Refusing modified Pack64VM.c in --vm-engine raw mode (found opt_pack64_c marker in {raw_vm_c})"
            )
        stale_opt = obj_dir / "Pack64VM.opt.c"
        if stale_opt.exists():
            stale_opt.unlink()
    else:
        import opt_pack64_c as opc  # Lazy import: never loaded in default `--vm-engine raw` mode

        is_v6 = opt_mode in opc.V6_MODES
        vm_opt, opt_stats = opc.transform_pack64_c(
            raw_vm_bytes.decode("utf-8"), allow_already_transformed=True, mode=opt_mode
        )
        opt_num_arms = opt_stats.num_arms
        vm_opt_c = obj_dir / "Pack64VM.opt.c"
        vm_opt_c.write_text(vm_opt, encoding="utf-8")

    vm_extra = resolve_vm_flags(arch, vm_flags_mode, arm64_mcpu=arm64_mcpu, vm_engine=vm_engine)
    arm64_target_flags = resolve_arm64_target_flags(arch, arm64_mcpu)
    raw_lto_flags = ["-flto=thin", "-fno-semantic-interposition"] if is_raw else []
    if arch == "aarch64":
        if not DEFAULT_GRTE_ARM_SYSROOT.is_dir():
            raise FileNotFoundError(f"Missing AArch64 sysroot at {DEFAULT_GRTE_ARM_SYSROOT}")
        tgt_flags = [
            "--target=aarch64-linux-gnu",
            "--sysroot", str(DEFAULT_GRTE_ARM_SYSROOT),
            "-nostdinc",
            "-isystem", str(tc_dir / "include/clang"),
            "-isystem", str(DEFAULT_GRTE_ARM_SYSROOT / "include"),
        ]
    else:
        tgt_flags = [
            "--target=x86_64-linux-gnu",
            "--sysroot", str(tc_dir),
            "-nostdinc",
            "-isystem", str(tc_dir / "include/clang"),
        ]

    common_flags = [
        *tgt_flags,
        "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-Wno-unused-command-line-argument",
        "-I", str(tc_dir / "include"),
        *raw_lto_flags,
    ]
    v6_opt_level = "-O2" if (arch == "aarch64" and opt_mode in ("v6-arm64-v2", "v6-arm64")) else "-Os"
    v6_vm_flags = [
        *tgt_flags,
        v6_opt_level, "-DNDEBUG", "-DLEAN_EXPORTING",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-Wno-unused-command-line-argument",
        "-I", str(tc_dir / "include"),
        *arm64_target_flags,
    ]

    compile_tasks: list[tuple[str, list[str], pathlib.Path]] = []
    for mod in PACK64_VM_CLOSURE_MODULES:
        stem = mod.rsplit(".", 1)[-1]
        if stem == "Pack64VM":
            if is_raw:
                c_src = ir_dir / f"{mod.replace('.', '/')}.c"
                if c_src != raw_vm_c:
                    raise AssertionError(f"Expected unmodified Pack64VM.c at {raw_vm_c}, got {c_src}")
            else:
                assert vm_opt_c is not None
                c_src = vm_opt_c
        else:
            c_src = ir_dir / f"{mod.replace('.', '/')}.c"
        if not c_src.is_file():
            raise FileNotFoundError(f"Missing generated C source: {c_src}")
        o_out = obj_dir / f"{stem}.o"
        if stem == "Pack64VM" and is_v6:
            compile_tasks.append((stem, [str(clang23), *v6_vm_flags, "-c", str(c_src), "-o", str(o_out)], o_out))
        else:
            xfl = vm_extra if stem in ("Pack64VM", "Pack64VMStep") else arm64_target_flags
            compile_tasks.append((stem, [str(clang23), *common_flags, *xfl, "-c", str(c_src), "-o", str(o_out)], o_out))

    loader_o = obj_dir / "FiPack64Loader.o"
    compile_tasks.append((
        "FiPack64Loader",
        [str(clang23), *common_flags, *arm64_target_flags, "-c", str(loader_c), "-o", str(loader_o)],
        loader_o,
    ))

    rt_c = PERF_DIR / "fi_pack64_rt.c"
    rt_o = obj_dir / "fi_pack64_rt.o"
    rt_tgt_flags = (
        tgt_flags
        if arch == "aarch64"
        else ["--target=x86_64-linux-gnu", "-isystem", str(tc_dir / "include/clang")]
    )
    rt_flags = [
        *rt_tgt_flags,
        "-std=gnu11", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
        "-Wall", "-Wextra", "-Werror", "-Wno-unused-command-line-argument",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-I", str(tc_dir / "include"),
        *arm64_target_flags,
        *raw_lto_flags,
    ]
    compile_tasks.append(("fi_pack64_rt", [str(clang23), *rt_flags, "-c", str(rt_c), "-o", str(rt_o)], rt_o))

    defined_init_syms: list[str] = []
    referenced_init_syms: set[str] = set()
    closure_c_sources = [
        (raw_vm_c if is_raw else vm_opt_c) if mod.endswith(".Pack64VM")
        else (ir_dir / f"{mod.replace('.', '/')}.c")
        for mod in PACK64_VM_CLOSURE_MODULES
    ]
    for c_file in [*closure_c_sources, loader_c]:
        assert c_file is not None
        c_txt = c_file.read_text(encoding="utf-8")
        for d_sym in re.findall(r"lean_object\*\s+(runtime_initialize_\w+)\s*\(\s*uint8_t\s+\w+\s*\)\s*\{", c_txt):
            if d_sym not in defined_init_syms:
                defined_init_syms.append(d_sym)
        for r_sym in re.findall(r"\b(runtime_initialize_\w+)\s*\(", c_txt):
            referenced_init_syms.add(r_sym)
    stub_init_syms = sorted(referenced_init_syms - set(defined_init_syms))
    init_stub_lines = [
        f"LEAN_EXPORT lean_object *{sym}(uint8_t builtin) {{ (void)builtin; return lean_io_result_mk_ok(lean_box(0u)); }}"
        for sym in stub_init_syms
    ]
    init_decl_lines = [f"extern lean_object *{sym}(uint8_t builtin);" for sym in defined_init_syms]
    init_call_lines = [
        f"  {{ lean_object *r = {sym}(1u); if (!lean_is_scalar(r)) lean_dec_ref(r); }}"
        for sym in defined_init_syms
    ]
    init_glue_c = "\n".join([
        *init_stub_lines,
        *init_decl_lines,
        "LEAN_EXPORT void fi_init_pack64_vm_modules(void) {",
        *init_call_lines,
        "}",
    ])

    rt_compat_c = obj_dir / "fi_pack64_rt_compat.c"
    rt_compat_c.write_text(
        """\
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
  lean_object m_header;
  unsigned __int128 m_val;
} fi_compat_mpz_object;

static unsigned __int128 fi_compat_unbox_u128(b_lean_obj_arg o) {
  if (lean_is_scalar(o)) return (unsigned __int128)lean_unbox(o);
  return ((const fi_compat_mpz_object *)o)->m_val;
}

static lean_obj_res fi_compat_box_u128(unsigned __int128 v) {
  if (v <= (unsigned __int128)LEAN_MAX_SMALL_NAT) {
    return lean_box((size_t)v);
  }
  fi_compat_mpz_object *o =
      (fi_compat_mpz_object *)lean_alloc_small_object(sizeof(fi_compat_mpz_object));
  lean_set_st_header((lean_object *)o, LeanMPZ, 0u);
  o->m_val = v;
  return (lean_object *)o;
}

LEAN_EXPORT uint32_t lean_uint32_of_big_nat(b_lean_obj_arg a) {
  return (uint32_t)fi_compat_unbox_u128(a);
}

LEAN_EXPORT size_t lean_usize_of_big_nat(b_lean_obj_arg a) {
  return (size_t)fi_compat_unbox_u128(a);
}

LEAN_EXPORT lean_obj_res lean_nat_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  unsigned __int128 v1 = fi_compat_unbox_u128(a1);
  if (v1 == 0u) return lean_box(0u);
  unsigned __int128 sh = fi_compat_unbox_u128(a2);
  if (sh >= 128u) lean_internal_panic("fi_pack64_rt_compat: nat_shiftl >= 128");
  return fi_compat_box_u128(v1 << (unsigned)sh);
}

LEAN_EXPORT lean_object *lean_nat_big_lor(lean_object *a1, lean_object *a2) {
  return fi_compat_box_u128(fi_compat_unbox_u128(a1) | fi_compat_unbox_u128(a2));
}

LEAN_EXPORT lean_object *lean_nat_big_div(lean_object *a1, lean_object *a2) {
  unsigned __int128 v2 = fi_compat_unbox_u128(a2);
  if (v2 == 0u) return lean_box(0u);
  return fi_compat_box_u128(fi_compat_unbox_u128(a1) / v2);
}

LEAN_EXPORT lean_object *lean_apply_1(lean_object *f, lean_object *a1) {
  lean_closure_object *c = lean_to_closure(f);
  unsigned arity = c->m_arity;
  unsigned nf = c->m_num_fixed;
  void *fn = c->m_fun;
  bool excl = lean_is_exclusive(f);
  if (nf + 1u < arity) {
    lean_object *r = lean_alloc_closure(fn, arity, nf + 1u);
    for (unsigned i = 0u; i < nf; i++) {
      lean_object *v = c->m_objs[i];
      if (!excl) lean_inc(v);
      lean_closure_set(r, i, v);
    }
    lean_closure_set(r, nf, a1);
    if (excl) lean_free_object(f);
    else lean_dec_ref(f);
    return r;
  }
  if (arity == 0u || arity > 16u || nf + 1u != arity) {
    lean_internal_panic("fi_pack64_rt_compat: unsupported closure arity in lean_apply_1");
  }
  lean_object *a[16];
  for (unsigned i = 0u; i < nf; i++) {
    lean_object *v = c->m_objs[i];
    if (!excl) lean_inc(v);
    a[i] = v;
  }
  a[nf] = a1;
  if (excl) lean_free_object(f);
  else lean_dec_ref(f);
  switch (arity) {
    case 1: return ((lean_object *(*)(lean_object *))fn)(a[0]);
    case 2: return ((lean_object *(*)(lean_object *, lean_object *))fn)(a[0], a[1]);
    case 3: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2]);
    case 4: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3]);
    case 5: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4]);
    case 6: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5]);
    case 7: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
    case 8: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    case 9: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]);
    case 10: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
    case 11: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
    case 12: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
    case 13: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
    case 14: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13]);
    case 15: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14]);
    default: return ((lean_object *(*)(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *))fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]);
  }
}
"""
        + "\n"
        + init_glue_c
        + "\n",
        encoding="utf-8",
    )
    rt_compat_o = obj_dir / "fi_pack64_rt_compat.o"
    compile_tasks.append((
        "fi_pack64_rt_compat",
        [str(clang23), *rt_flags, "-c", str(rt_compat_c), "-o", str(rt_compat_o)],
        rt_compat_o,
    ))

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(prof._run, cmd, timeout=240.0) for _, cmd, _ in compile_tasks]
        for fut in futs:
            fut.result()

    all_objs = [str(o_path) for _, _, o_path in compile_tasks]
    link_attempts: list[list[str]] = []
    if is_raw:
        lto_mllvm_link_flags: list[str] = []
        i_fl = 0
        while i_fl < len(vm_extra):
            if vm_extra[i_fl] == "-mllvm" and i_fl + 1 < len(vm_extra):
                lto_mllvm_link_flags.append(f"-Wl,-mllvm,{vm_extra[i_fl + 1]}")
                i_fl += 2
            else:
                i_fl += 1
        lto_common = [
            "-fuse-ld=lld",
            "-flto=thin",
            "-O3",
            "-fno-semantic-interposition",
            "-Wno-unused-command-line-argument",
            *lto_mllvm_link_flags,
            "-static",
        ]
        if arch == "x86_64":
            link_attempts.append([
                str(clang23), "--target=x86_64-linux-gnu", f"-B{tc_dir / 'bin'}",
                *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
            ])
            link_attempts.append([
                cc_bin, *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
            ])
            link_attempts.append([
                str(clang23), "--target=x86_64-linux-gnu", f"-B{tc_dir / 'bin'}",
                *lto_common, "-rtlib=compiler-rt", "--unwindlib=libunwind",
                f"-L{tc_dir / 'lib'}",
                "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
            ])
            if "clang" not in pathlib.Path(cc_bin).name:
                link_attempts.append([
                    cc_bin, *lto_common, "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
                ])
        else:
            a64_mcpu_fl = arm64_target_flags
            link_attempts.append([
                cc_bin, *a64_mcpu_fl, *lto_common,
                "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
            ])
            link_attempts.append([
                cc_bin, *a64_mcpu_fl, *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
            ])
            if DEFAULT_CROSSTOOL_CLANG.is_file() and DEFAULT_GRTE_ARM_SYSROOT.is_dir():
                link_attempts.append([
                    str(DEFAULT_CROSSTOOL_CLANG),
                    "--target=aarch64-grtev4-linux-gnu",
                    f"--sysroot={DEFAULT_GRTE_ARM_SYSROOT}",
                    f"-B{DEFAULT_GRTE_ARM_SYSROOT / 'lib64'}",
                    f"-L{DEFAULT_GRTE_ARM_SYSROOT / 'lib64'}",
                    f"-L{DEFAULT_CROSSTOOL_CLANG.parent.parent / 'lib/aarch64-grtev4-linux-gnu'}",
                    *a64_mcpu_fl,
                    *lto_common,
                    "-rtlib=compiler-rt",
                    "-unwindlib=libunwind",
                    "-Wl,--gc-sections", *all_objs, "-o", str(out_bin),
                ])
    elif arch == "x86_64":
        gcc_hit = shutil.which("gcc")
        if gcc_hit:
            link_attempts.append([gcc_hit, "-static", "-Wl,--gc-sections", *all_objs, "-o", str(out_bin)])
        link_attempts.append([*base_link_cmd, "-Wl,--gc-sections", *all_objs, "-o", str(out_bin)])
    else:
        link_attempts.append([cc_bin, "-static", "-Wl,--gc-sections", *all_objs, "-o", str(out_bin)])
        link_attempts.append([*base_link_cmd, "-Wl,--gc-sections", *all_objs, "-o", str(out_bin)])

    link_errs: list[str] = []
    linked = False
    for idx, lcmd in enumerate(link_attempts, 1):
        res = subprocess.run(lcmd, capture_output=True, text=True, check=False)
        if res.returncode == 0:
            linked = True
            break
        err_msg = (res.stderr or res.stdout).strip()
        link_errs.append(f"[attempt {idx}: {lcmd[0]}]\n{err_msg}")
    if not linked:
        raise RuntimeError(f"Failed linking static fi_pack64 for {arch}:\n" + "\n---\n".join(link_errs))

    bin_info = stg_c0.verify_static_binary(out_bin, arch)

    # Disassembly census of `runPackedLoop___redArg` (from ThinLTO `out_bin` in raw mode, or `.o` in legacy mode)
    od_bin = ac.find_objdump(arch)
    if is_raw:
        bin_rep = ac.census_files([out_bin], arch=arch, objdump_bin=od_bin)
        loop_fc = (
            bin_rep.functions.get("lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg")
            or bin_rep.functions["lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg"]
        )
        step_fc = bin_rep.functions.get("lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg")
    else:
        vm_rep = ac.census_files([obj_dir / "Pack64VM.o"], arch=arch, objdump_bin=od_bin)
        step_rep = ac.census_files([obj_dir / "Pack64VMStep.o"], arch=arch, objdump_bin=od_bin)
        loop_fc = vm_rep.functions["lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg"]
        step_fc = step_rep.functions["lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg"]
    vm_codegen: dict[str, Any] = {
        "clang23": str(clang23),
        "vm_engine": vm_engine,
        "vm_opt_mode": opt_mode,
        "unmodified_leanc_c": is_raw,
        "opt_pack64_c_invoked": not is_raw,
        "lto": "thin" if is_raw else "none",
        "pack64_vm_c_src": str(raw_vm_c if is_raw else vm_opt_c),
        "pack64_vm_c_sha256": raw_vm_sha256,
        "vm_flags_mode": vm_flags_mode,
        "vm_extra_flags": arm64_target_flags if is_v6 else [*raw_lto_flags, *vm_extra],
        "opt_pack64_arms": opt_num_arms,
        "runPackedLoop_symbol": loop_fc.name,
        "runPackedLoop_text_bytes": loop_fc.text_bytes,
        "runPackedLoop_l1i_64k_pct": round(loop_fc.text_bytes * 100.0 / 65536.0, 2),
        "runPackedLoop_insns": loop_fc.insns,
        "runPackedLoop_indirect_br": loop_fc.indirect_br,
        "runPackedLoop_uncond_br": loop_fc.uncond_br,
        "runPackedLoop_stack_mem_ops": loop_fc.stack_mem_ops,
        "runPackedLoop_non_callee_sp_ops": loop_fc.non_callee_sp_ops,
        "stepPacked_text_bytes": step_fc.text_bytes if step_fc is not None else 0,
        "stepPacked_indirect_br": step_fc.indirect_br if step_fc is not None else 0,
    }
    if is_v6:
        v6_audit = audit_v6_vm_obj(obj_dir / "Pack64VM.o", arch)
        vm_codegen.update(v6_audit)
        if v6_audit["vm_hot_spills"] != 0 or v6_audit["vm_hot_calls"] != 0 or v6_audit["vm_hot_bytes"] > 32768:
            raise RuntimeError(
                f"V6 .text.vm_hot audit failed for {arch}/{opt_mode}: {v6_audit}"
            )
    return bin_info, vm_codegen


def compile_static_fi_runner(
    arch: str,
    cc_bin: str,
    base_link_cmd: list[str],
    out_bin: pathlib.Path,
    runner_cc_override: str | None = None,
) -> dict[str, Any]:
    """Compile `scripts/perf/fi_suite_runner.c` statically for `arch`."""
    src = PERF_DIR / "fi_suite_runner.c"
    c_flags = ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-command-line-argument"]
    attempts: list[list[str]] = []
    if runner_cc_override:
        attempts.append([runner_cc_override, *c_flags, "-static", str(src), "-lm", "-o", str(out_bin)])
    elif arch == "x86_64":
        gcc_hit = shutil.which("gcc")
        if gcc_hit:
            attempts.append([gcc_hit, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                             "-static", str(src), "-lm", "-o", str(out_bin)])
        attempts.append([*base_link_cmd, *c_flags, str(src), "-lm", "-o", str(out_bin)])
    else:
        attempts.append([cc_bin, *c_flags, "-static", str(src), "-lm", "-o", str(out_bin)])
        attempts.append([*base_link_cmd, *c_flags, str(src), "-lm", "-o", str(out_bin)])

    last_err = ""
    for cmd in attempts:
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if res.returncode == 0:
            return stg_c0.verify_static_binary(out_bin, arch)
        last_err = res.stderr or res.stdout
    raise RuntimeError(f"Failed compiling static fi_suite_runner for {arch}: {last_err}")


def stage_fi_arch_bundle(
    arch: str,
    suites: list[str],
    out_dir: pathlib.Path,
    shared_wdir: pathlib.Path,
    bc_cache: pathlib.Path,
    loader_c: pathlib.Path,
    p64_meta: list[dict[str, Any]],
    jobs: int,
    vm_flags_mode: str = "auto",
    arm64_mcpu: str = DEFAULT_ARM64_MCPU,
    vm_engine: str = "raw",
    cc_override: str | None = None,
    runner_cc_override: str | None = None,
    opt_flags: str = "",
    no_loop_align: bool = False,
    lrat_policy: str = "b5",
    emit_bin_cache: pathlib.Path | None = None,
    fi_only: bool = False,
    run_host_selftest: bool = True,
) -> dict[str, Any]:
    """Stage a complete static 3-lane (`clang`, `leanqbe`, `fastinterp`) bundle for `arch`."""
    out_dir = out_dir.resolve()
    bin_dir = out_dir / "bin"
    bc_out = out_dir / "bytecode"
    bin_dir.mkdir(parents=True, exist_ok=True)
    bc_out.mkdir(parents=True, exist_ok=True)

    if not fi_only:
        c0_manifest = stg_c0.stage_arch_bundle(
            arch=arch,
            suites=suites,
            out_dir=out_dir,
            jobs=jobs,
            cc_override=cc_override,
            runner_cc_override=runner_cc_override,
            opt_flags=opt_flags,
            no_loop_align=no_loop_align,
            lrat_policy=lrat_policy,
            emit_bin_cache=emit_bin_cache,
            build_runner=True,
            work_dir=shared_wdir,
        )
        binaries = dict(c0_manifest["binaries"])
        fixtures = list(c0_manifest["fixtures"])
        cc_bin = c0_manifest["cc"]
        base_link_cmd = list(c0_manifest["static_link_cmd"])
    else:
        cc_bin = stg_c0.resolve_cc_for_arch(arch, cc_override)
        base_link_cmd, _ = stg_c0.probe_static_linker(cc_bin, arch, shared_wdir)
        fixtures = stg_c0.stage_fixtures(ROOT, suites, out_dir)
        binaries = {}

    for row in p64_meta:
        src_p64 = bc_cache / f"{row['stem']}.p64"
        shutil.copy2(src_p64, bc_out / src_p64.name)

    tc_dir = find_lean_toolchain_dir(ROOT)
    fi_pack64_bin = bin_dir / "fi_pack64"
    fi_bin_info, vm_codegen = compile_static_fi_pack64(
        arch=arch,
        tc_dir=tc_dir,
        cc_bin=cc_bin,
        base_link_cmd=base_link_cmd,
        loader_c=loader_c,
        out_bin=fi_pack64_bin,
        work_dir=shared_wdir,
        vm_flags_mode=vm_flags_mode,
        arm64_mcpu=arm64_mcpu,
        jobs=jobs,
        vm_engine=vm_engine,
    )
    binaries["fi_pack64"] = fi_bin_info

    # Hardlink `bin/<prefix>_fi` -> `bin/fi_pack64` so all 8 suites share ONE pure-bytecode VM ELF
    for s in suites:
        pfx = stg_c0.SUITE_BIN_PREFIX[s]
        alias_bin = bin_dir / f"{pfx}_fi"
        if alias_bin.exists() or alias_bin.is_symlink():
            alias_bin.unlink()
        os.link(fi_pack64_bin, alias_bin)
        binaries[alias_bin.name] = stg_c0.verify_static_binary(alias_bin, arch)

    fi_runner_out = bin_dir / "fi_suite_runner"
    binaries["fi_suite_runner"] = compile_static_fi_runner(
        arch, cc_bin, base_link_cmd, fi_runner_out, runner_cc_override=runner_cc_override
    )

    host_arch = ac.normalize_arch(os.uname().machine)
    selftest_status = "skipped_cross_arch"
    if run_host_selftest and arch == host_arch:
        st_res = prof._run([str(fi_pack64_bin), "self-test", "--fi-bundle-dir", str(out_dir)], timeout=120.0)
        selftest_status = st_res.stdout.strip()

    specs = build_3lane_workload_specs(suites)
    (out_dir / "workloads.tsv").write_text(format_3lane_workloads_tsv(specs), encoding="utf-8")
    (out_dir / "workloads_fi_vs_c.tsv").write_text(
        format_2lane_compat_tsv(specs, "clang_bin", "fastinterp_bin"), encoding="utf-8"
    )
    (out_dir / "workloads_fi_vs_qbe.tsv").write_text(
        format_2lane_compat_tsv(specs, "leanqbe_bin", "fastinterp_bin"), encoding="utf-8"
    )

    git_rev = prof._run(["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"]).stdout.strip()
    cc_ver = prof._run([cc_bin, "--version"]).stdout.splitlines()[0].strip()
    manifest = {
        "schema_version": 1,
        "kit": "W3-FI-ARM64-READY",
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arch": arch,
        "git_rev": git_rev,
        "pure_bytecode_only": True,
        "unmodified_leanc_c": bool(vm_codegen["unmodified_leanc_c"]),
        "opt_pack64_c_invoked": bool(vm_codegen["opt_pack64_c_invoked"]),
        "cc": cc_bin,
        "cc_version": cc_ver,
        "pack64_vm_codegen": vm_codegen,
        "host_selftest": selftest_status,
        "suites": suites,
        "workloads_tsv": "workloads.tsv",
        "workloads_fi_vs_c_tsv": "workloads_fi_vs_c.tsv",
        "workloads_fi_vs_qbe_tsv": "workloads_fi_vs_qbe.tsv",
        "workloads": specs,
        "bytecode_programs": p64_meta,
        "fixtures": fixtures,
        "binaries": binaries,
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def summarize_3lane_jsonl(path: pathlib.Path, metric: str = "internal", floor_ms: float = 0.05) -> dict[str, Any]:
    """Summarize 3-lane (`clang`, `leanqbe`, `fastinterp`) JSONL rows from `fi_suite_runner`."""
    rows = ana.load_jsonl_rows(path)
    grouped: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = {}
    order: list[tuple[str, str]] = []
    for r in rows:
        key = (str(r["suite"]), str(r["workload"]))
        if key not in grouped:
            order.append(key)
            grouped[key] = {"clang": [], "leanqbe": [], "fastinterp": []}
        lane = str(r["lane"]).lower()
        grouped[key].setdefault(lane, []).append(r)

    def pick_ms(r: dict[str, Any]) -> float:
        if metric == "internal" and r.get("has_internal_ms") and float(r["internal_ms"]) >= 0.0:
            return float(r["internal_ms"])
        return float(r["wall_ms"])

    workloads_out: list[dict[str, Any]] = []
    suite_buckets: dict[str, dict[str, list[float]]] = {
        s: {"qbe_vs_c": [], "fi_vs_c": [], "fi_vs_qbe": []} for s in ana.SUITE_ORDER
    }
    all_parity_ok = True

    for suite, wl in order:
        lanes = grouped[(suite, wl)]
        sigs = {
            (r.get("bench_rc"), str(r.get("verdict", "")), str(r.get("checksum", "")))
            for lr in lanes.values() for r in lr
        }
        runs_ok = all(
            bool(r.get("parity_ok", True)) and int(r.get("exit_code", -1)) == 0 and not bool(r.get("timed_out", False))
            for lr in lanes.values() for r in lr
        )
        w_ok = runs_ok and len(sigs) == 1
        if not w_ok:
            all_parity_ok = False

        meds: dict[str, float | None] = {}
        mins: dict[str, float | None] = {}
        for ln in ("clang", "leanqbe", "fastinterp"):
            xs = [pick_ms(r) for r in lanes.get(ln, [])]
            meds[ln] = statistics.median(xs) if xs else None
            mins[ln] = min(xs) if xs else None

        mc, mq, mf = meds["clang"], meds["leanqbe"], meds["fastinterp"]
        r_qc = (mq / mc) if (mc is not None and mq is not None and mc >= floor_ms) else None
        r_fc = (mf / mc) if (mc is not None and mf is not None and mc >= floor_ms) else None
        r_fq = (mf / mq) if (mq is not None and mf is not None and mq >= floor_ms) else None

        if suite in suite_buckets:
            if r_qc is not None:
                suite_buckets[suite]["qbe_vs_c"].append(r_qc)
            if r_fc is not None:
                suite_buckets[suite]["fi_vs_c"].append(r_fc)
            if r_fq is not None:
                suite_buckets[suite]["fi_vs_qbe"].append(r_fq)

        workloads_out.append({
            "suite": suite,
            "workload": wl,
            "parity_ok": w_ok,
            "clang_median_ms": mc,
            "leanqbe_median_ms": mq,
            "fastinterp_median_ms": mf,
            "clang_min_ms": mins["clang"],
            "leanqbe_min_ms": mins["leanqbe"],
            "fastinterp_min_ms": mins["fastinterp"],
            "qbe_vs_clang": r_qc,
            "fi_vs_clang": r_fc,
            "fi_vs_qbe": r_fq,
        })

    suites_out: dict[str, dict[str, float | None]] = {}
    for s in ana.SUITE_ORDER:
        if any(suite_buckets[s].values()):
            suites_out[s] = {
                "geomean_qbe_vs_clang": ana.geomean(suite_buckets[s]["qbe_vs_c"]),
                "geomean_fi_vs_clang": ana.geomean(suite_buckets[s]["fi_vs_c"]),
                "geomean_fi_vs_qbe": ana.geomean(suite_buckets[s]["fi_vs_qbe"]),
            }

    return {
        "metric": metric,
        "all_parity_ok": all_parity_ok,
        "total_rows": len(rows),
        "workloads": workloads_out,
        "suites": suites_out,
        "overall": {
            "geomean_8suite_qbe_vs_clang": ana.geomean(
                [v["geomean_qbe_vs_clang"] for v in suites_out.values() if v["geomean_qbe_vs_clang"] is not None]
            ),
            "geomean_8suite_fi_vs_clang": ana.geomean(
                [v["geomean_fi_vs_clang"] for v in suites_out.values() if v["geomean_fi_vs_clang"] is not None]
            ),
            "geomean_8suite_fi_vs_qbe": ana.geomean(
                [v["geomean_fi_vs_qbe"] for v in suites_out.values() if v["geomean_fi_vs_qbe"] is not None]
            ),
        },
    }


def format_3lane_markdown(doc: dict[str, Any]) -> str:
    lines = [
        f"### 3-Lane 8-Suite Summary (`metric={doc['metric']}`, `all_parity_ok={doc['all_parity_ok']}`)",
        "",
        "| Suite | LeanQbe / clang -O3 | FastInterp / clang -O3 | FastInterp / LeanQbe |",
        "|---|---:|---:|---:|",
    ]
    for s, vals in doc["suites"].items():
        qc = f"{vals['geomean_qbe_vs_clang']:.3f}x" if vals["geomean_qbe_vs_clang"] is not None else "n/a"
        fc = f"{vals['geomean_fi_vs_clang']:.3f}x" if vals["geomean_fi_vs_clang"] is not None else "n/a"
        fq = f"{vals['geomean_fi_vs_qbe']:.3f}x" if vals["geomean_fi_vs_qbe"] is not None else "n/a"
        lines.append(f"| {s} | {qc} | {fc} | {fq} |")
    ov = doc["overall"]
    oqc = f"{ov['geomean_8suite_qbe_vs_clang']:.3f}x" if ov["geomean_8suite_qbe_vs_clang"] is not None else "n/a"
    ofc = f"{ov['geomean_8suite_fi_vs_clang']:.3f}x" if ov["geomean_8suite_fi_vs_clang"] is not None else "n/a"
    ofq = f"{ov['geomean_8suite_fi_vs_qbe']:.3f}x" if ov["geomean_8suite_fi_vs_qbe"] is not None else "n/a"
    lines.append(f"| **Suite Geomean** | **{oqc}** | **{ofc}** | **{ofq}** |")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Stage dual-arch static 3-lane FastInterp Pack64VM 8-suite benchmark bundles."
    )
    ap.add_argument("--arch", default="x86_64", help="Target arch: x86_64|aarch64|both (default: x86_64)")
    ap.add_argument("--suites", default="all", help="Comma-separated suite list or 'all'")
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output bundle directory")
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8), help="Parallel workers")
    ap.add_argument("--vm-flags", choices=["auto", "default", "fi6", "o3"], default="auto",
                    help="Pack64VM Clang tuning profile (default: auto)")
    ap.add_argument(
        "--vm-engine",
        choices=list(VM_ENGINE_CHOICES),
        default="raw",
        help=(
            "Pure-bytecode VM engine profile: raw (default: 100%% unmodified leanc C with "
            "-O3 -flto=thin -fno-semantic-interposition, 0 opt_pack64_c.py), "
            "v6, v6-zen5, v6-arm64-v2, v6-arm64, v6-arm64-k8, or threaded256"
        ),
    )
    ap.add_argument(
        "--arm64-mcpu",
        default=DEFAULT_ARM64_MCPU,
        help=(
            "AArch64 target tuning/CPU override "
            "(default/portable/neoverse-v2: -march=armv8.2-a+lse -mtune=neoverse-v2; "
            "other values emit -mcpu=<val>)"
        ),
    )
    ap.add_argument("--cc", default=None, help="Optional C compiler override for target arch")
    ap.add_argument("--runner-cc", default=None, help="Optional C compiler override for fi_suite_runner.c")
    ap.add_argument("--opt-flags", default="", help="Optional LeanQbe --opt-flags spec")
    ap.add_argument("--no-loop-align", action="store_true", help="Disable LeanQbe loop-header alignment")
    ap.add_argument("--lrat-policy", choices=["b5", "const40"], default="b5", help="LRAT inline policy")
    ap.add_argument("--emit-bin-cache", type=pathlib.Path, default=None, help="Reusable Lean emitter cache prefix")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Shared scratch dir for fast reuse")
    ap.add_argument("--skip-build", action="store_true", help="Skip pre-restoring Lean artifacts via build_bounded.sh")
    ap.add_argument("--fi-only", action="store_true", help="Stage only FastInterp VM + .p64 + fixtures + fi_suite_runner")
    ap.add_argument("--no-self-test", action="store_true", help="Skip running host fi_pack64 self-test after linking")
    ap.add_argument("--summarize", type=pathlib.Path, default=None, help="Summarize an existing 3-lane JSONL file and exit")
    ap.add_argument("--metric", choices=["internal", "wall"], default="internal", help="Metric for --summarize")
    ap.add_argument("--dry-run", action="store_true", help="Print staging plan without compiling")
    args = ap.parse_args(argv)

    if args.summarize is not None:
        doc = summarize_3lane_jsonl(args.summarize, metric=args.metric)
        print(format_3lane_markdown(doc))
        return 0 if doc["all_parity_ok"] else 1

    arches = prof.parse_arches(args.arch)
    suites = prof.parse_suites(args.suites)

    if args.dry_run:
        is_raw = args.vm_engine == "raw"
        plan = {
            "mode": "dry_run",
            "kit": "W3-FI-ARM64-READY",
            "pure_bytecode_only": True,
            "unmodified_leanc_c": is_raw,
            "opt_pack64_c_invoked": not is_raw,
            "arches": arches,
            "suites": suites,
            "build_suites": stg_c0.expand_build_suites(suites),
            "workloads_count": len(build_3lane_workload_specs(suites)),
            "p64_stems": [st for s in suites for st in SUITE_P64_STEMS[s]],
            "vm_engine": args.vm_engine,
            "vm_opt_modes": {a: resolve_vm_opt_mode(a, args.vm_engine) for a in arches},
            "vm_flags": {
                a: resolve_vm_flags(a, args.vm_flags, args.arm64_mcpu, vm_engine=args.vm_engine)
                for a in arches
            },
            "fi_only": args.fi_only,
        }
        print(json.dumps(plan, indent=2))
        return 0

    wdir_ctx = (
        contextlib.nullcontext(str(args.work_dir.resolve()))
        if args.work_dir is not None
        else tempfile.TemporaryDirectory(prefix="stage_fi_shared_")
    )
    with wdir_ctx as shared_str:
        shared_path = pathlib.Path(shared_str)
        shared_path.mkdir(parents=True, exist_ok=True)
        if not args.skip_build:
            ensure_fi_artifacts(ROOT, arches, suites, shared_path, jobs=args.jobs, fi_only=args.fi_only)

        bc_cache, loader_c, p64_meta = stage_p64_bytecode_and_loader_c(
            ROOT, suites, shared_path, jobs=args.jobs, emit_bin_cache=args.emit_bin_cache
        )

        for arch in arches:
            if args.out_dir is None:
                dest = pathlib.Path(f"/tmp/fi_8suite_{arch}")
            elif len(arches) > 1:
                dest = args.out_dir / arch
            else:
                dest = args.out_dir

            manifest = stage_fi_arch_bundle(
                arch=arch,
                suites=suites,
                out_dir=dest,
                shared_wdir=shared_path,
                bc_cache=bc_cache,
                loader_c=loader_c,
                p64_meta=p64_meta,
                jobs=args.jobs,
                vm_flags_mode=args.vm_flags,
                arm64_mcpu=args.arm64_mcpu,
                vm_engine=args.vm_engine,
                cc_override=args.cc,
                runner_cc_override=args.runner_cc,
                opt_flags=args.opt_flags,
                no_loop_align=args.no_loop_align,
                lrat_policy=args.lrat_policy,
                emit_bin_cache=args.emit_bin_cache,
                fi_only=args.fi_only,
                run_host_selftest=not args.no_self_test,
            )
            vm_cg = manifest["pack64_vm_codegen"]
            hot_desc = (
                f"vm_hot={vm_cg['vm_hot_bytes']}B({vm_cg['vm_hot_kib']}KiB) "
                f"spills={vm_cg['vm_hot_spills']} ind_br={vm_cg['vm_hot_indirect_br']}"
                if "vm_hot_bytes" in vm_cg
                else f"loop_text={vm_cg['runPackedLoop_text_bytes']}B ({vm_cg['runPackedLoop_l1i_64k_pct']}% of 64K L1i) ind_br={vm_cg['runPackedLoop_indirect_br']}"
            )
            print(
                f"[staged {arch}] dir={dest} engine={vm_cg.get('vm_opt_mode', args.vm_engine)} "
                f"suites={len(manifest['suites'])} workloads={len(manifest['workloads'])} "
                f"binaries={len(manifest['binaries'])} p64={len(manifest['bytecode_programs'])} "
                f"{hot_desc} selftest='{manifest['host_selftest']}'"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
