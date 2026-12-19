#!/usr/bin/env bash
# Build static pure-Lean `Pack64VM` full-archive Kissat worker (`kissat_fi_archive_worker`)
# for `x86_64`, `aarch64`, or `both` using raw unmodified `leanc` C + ThinLTO + static `liblzma.a`,
# and verify the linked ELF with `bench_verify_static_elf` and `scripts/check_pack64_vm.py --elf`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
# shellcheck source=scripts/perf/bench_util.sh
source "$ROOT/scripts/perf/bench_util.sh"

HOST_UNAME="$(uname -m)"
case "$HOST_UNAME" in
  x86_64|amd64) DEFAULT_ARCH="x86_64" ;;
  aarch64|arm64) DEFAULT_ARCH="aarch64" ;;
  *) DEFAULT_ARCH="x86_64" ;;
esac

ARCH="$DEFAULT_ARCH"
OUT_PATH=""
EMIT_P64=""
VM_IR="rb64"
WORK_DIR="${FI_ARCHIVE_BUILD_DIR:-/tmp/fi_archive_worker_build}"
JOBS=""
SKIP_LEAN_BUILD=0

usage() {
  cat <<'EOF'
usage: bash bench/kissat/build_fi_archive_worker.sh [options]
  --arch <x86_64|aarch64|both>   Target architecture (default: host arch)
  -o, --out <path>               Output ELF path (or output directory when --arch both)
  --emit-p64 <path>              Also emit and checkPacked-verify kissat.p64 to <path>
  --vm-ir <fi|rb64>              FastInterp frontend IR when --emit-p64 is set (default: rb64)
  --work-dir <dir>               Scratch build cache directory (default: /tmp/fi_archive_worker_build)
  -j, --jobs <N>                 Parallel compile jobs (default: min(16, nproc))
  --skip-lean-build              Reuse existing .lake/build/ir or warm-main-wt C IR without Lake build
  -h, --help                     Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --arch) ARCH="${2:?missing --arch value}"; shift 2 ;;
    -o|--out) OUT_PATH="${2:?missing --out value}"; shift 2 ;;
    --emit-p64) EMIT_P64="${2:?missing --emit-p64 value}"; shift 2 ;;
    --vm-ir) VM_IR="${2:?missing --vm-ir value}"; shift 2 ;;
    --work-dir) WORK_DIR="${2:?missing --work-dir value}"; shift 2 ;;
    -j|--jobs) JOBS="${2:?missing --jobs value}"; shift 2 ;;
    --skip-lean-build) SKIP_LEAN_BUILD=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

case "$ARCH" in
  x86_64|aarch64|both) ;;
  *) echo "ERROR: unsupported --arch '$ARCH' (expected x86_64, aarch64, or both)" >&2; exit 2 ;;
esac

case "$VM_IR" in
  fi|rb64) ;;
  *) echo "ERROR: unsupported --vm-ir '$VM_IR' (expected fi or rb64)" >&2; exit 2 ;;
esac

if [[ -z "$JOBS" ]]; then
  NPROC="$(nproc 2>/dev/null || echo 8)"
  JOBS="$(( NPROC > 16 ? 16 : NPROC ))"
fi

mkdir -p "$WORK_DIR"

BUILD_MANIFEST="$WORK_DIR/last_build_manifest.json"

python3 -B - "$ROOT" "$ARCH" "$OUT_PATH" "$EMIT_P64" "$VM_IR" "$WORK_DIR" "$JOBS" "$SKIP_LEAN_BUILD" "$BUILD_MANIFEST" <<'PY'
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

root = pathlib.Path(sys.argv[1]).resolve()
arch_arg = sys.argv[2]
out_arg = sys.argv[3]
emit_p64_arg = sys.argv[4]
vm_ir = sys.argv[5]
work_dir = pathlib.Path(sys.argv[6]).resolve()
jobs = max(1, int(sys.argv[7]))
skip_lean_build = int(sys.argv[8]) != 0
manifest_out = pathlib.Path(sys.argv[9]).resolve()

sys.path.insert(0, str(root / "scripts/perf"))
sys.path.insert(0, str(root / "scripts"))

import asm_census as ac
import c0_8suite_profile as prof
import stage_c0_8suite_static as stg_c0
import stage_fi_8suite_static as stg_fi
from _common import (
    artifact_mtime,
    find_lean_toolchain_dir,
    load_git_freshness_index,
    source_freshness_mtime,
)
from lean_imports import parse_imports

arches = ["x86_64", "aarch64"] if arch_arg == "both" else [arch_arg]
tc_dir = find_lean_toolchain_dir(root)
clang23 = tc_dir / "bin/clang"
if not clang23.is_file():
    raise FileNotFoundError(f"Missing Lean toolchain Clang at {clang23}")

llvm_ar = tc_dir / "bin/llvm-ar"
ar_bin = str(llvm_ar) if llvm_ar.is_file() else (shutil.which("llvm-ar") or shutil.which("ar") or "ar")

local_ir = root / ".lake/build/ir"
warm_wt_env = os.environ.get("WARM_MAIN_CACHE_WT", "").strip()
if warm_wt_env:
    warm_wt = pathlib.Path(warm_wt_env)
else:
    xdg_cache = os.environ.get("XDG_CACHE_HOME", "").strip()
    cache_root = pathlib.Path(xdg_cache) if xdg_cache else (pathlib.Path.home() / ".cache")
    warm_wt = cache_root / "lean-qbe" / "warm-main-wt"
warm_ir = warm_wt / ".lake/build/ir"

git_idx = load_git_freshness_index(root)
_imp_cache: dict[str, list] = {}
_closure_deps_memo: dict[str, set[str]] = {}
_closure_mtime_memo: dict[str, float] = {}


def module_closure_deps(mod: str) -> set[str]:
    memo = _closure_deps_memo.get(mod)
    if memo is not None:
        return memo
    deps: set[str] = set()
    visited: set[str] = set()
    work = [mod]
    while work:
        cur = work.pop()
        if cur in visited:
            continue
        visited.add(cur)
        cached = _closure_deps_memo.get(cur)
        if cached is not None:
            deps.update(cached)
            continue
        src_path = root / f"{cur.replace('.', '/')}.lean"
        if not src_path.is_file():
            continue
        deps.add(cur)
        imps = _imp_cache.get(cur)
        if imps is None:
            _, imps = parse_imports(src_path)
            _imp_cache[cur] = imps
        for imp in imps:
            if imp.module not in visited:
                work.append(imp.module)
    _closure_deps_memo[mod] = deps
    return deps


def module_closure_mtime(mod: str) -> float:
    if mod in _closure_mtime_memo:
        return _closure_mtime_memo[mod]
    best = 0.0
    for dep in module_closure_deps(mod):
        src_path = root / f"{dep.replace('.', '/')}.lean"
        exists, mtime = source_freshness_mtime(src_path, git_idx)
        if exists and mtime is not None and mtime > best:
            best = mtime
    _closure_mtime_memo[mod] = best
    return best


def is_artifact_fresh(art_path: pathlib.Path, req_mtime: float, *, stem_trace: bool = False) -> bool:
    if not art_path.is_file():
        return False
    return artifact_mtime(art_path, stem_trace=stem_trace) >= req_mtime


def is_export_o_fresh(o_path: pathlib.Path, sib_c: pathlib.Path, req_mtime: float) -> bool:
    if not is_artifact_fresh(o_path, req_mtime):
        return False
    if sib_c.is_file() and sib_c.stat().st_mtime > artifact_mtime(o_path):
        return False
    return True


def sources_fingerprint(
    mods: list[str],
    extra_paths: list[pathlib.Path] | None = None,
    extra_tag: str = "",
) -> tuple[str, float]:
    src_set: set[pathlib.Path] = set()
    for mod in mods:
        for dep in module_closure_deps(mod):
            p = root / f"{dep.replace('.', '/')}.lean"
            if p.is_file():
                src_set.add(p)
    for ep in extra_paths or ():
        if ep.is_file():
            src_set.add(ep)
    items: list[tuple[str, pathlib.Path]] = []
    for p in src_set:
        try:
            rel = p.resolve().relative_to(root).as_posix()
        except ValueError:
            rel = p.as_posix()
        items.append((rel, p))
    items.sort(key=lambda kv: kv[0])
    h = hashlib.sha256()
    if extra_tag:
        h.update(extra_tag.encode("utf-8"))
        h.update(b"\0")
    max_mtime = 0.0
    for rel, p in items:
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(hashlib.sha256(p.read_bytes()).digest())
        exists, mt = source_freshness_mtime(p, git_idx)
        if exists and mt is not None and mt > max_mtime:
            max_mtime = mt
    return h.hexdigest(), max_mtime


def have_all_closure_c(ir_base: pathlib.Path) -> bool:
    return all(
        (ir_base / f"{m.replace('.', '/')}.c").is_file()
        for m in stg_fi.PACK64_VM_CLOSURE_MODULES
    )


def have_fresh_closure_c(ir_base: pathlib.Path) -> bool:
    return all(
        is_artifact_fresh(ir_base / f"{m.replace('.', '/')}.c", module_closure_mtime(m))
        for m in stg_fi.PACK64_VM_CLOSURE_MODULES
    )


CODE_ONLY_EMIT_MODULES = [
    *stg_fi.PACK64_VM_CLOSURE_MODULES,
    "LeanQbe.T.FastInterp.Pack64",
    "LeanQbe.T.FastInterp.ParallelCompile",
    "LeanQbe.T.FastInterp.IrPrepass",
    "LeanQbe.T.Inline",
    "LeanQbe.T.InlinePlan",
    "LeanQbe.T.Examples.FastInterp.KissatFi",
    "LeanQbe.T.Examples.Kissat.Src.Full",
    "LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan",
]
if vm_ir == "rb64":
    CODE_ONLY_EMIT_MODULES.append("LeanQbe.T.FastInterp.RB64")


def ensure_code_only_targets(mods: list[str]) -> None:
    uniq = list(dict.fromkeys(mods))
    subprocess.run(
        ["bash", str(root / "scripts/beam_bounded.sh"), "stop"],
        cwd=str(root), stdin=subprocess.DEVNULL, capture_output=True, check=False,
    )
    prof._run(
        [
            "env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
            "bash", str(root / "scripts/build_bounded.sh"),
            "-j", str(min(8, max(1, jobs))), "-m", "24G", "-t", "600", "--wfail",
            *uniq,
        ],
        cwd=root, timeout=600.0,
    )


def extract_kissat_fi_plan_defs() -> str:
    """Extract pure data definitions (`dedupSyms` .. `kissatFiPlan`) from `KissatFiPrepass.lean`
    so `.p64` emission reflects `kissatFiPlan` verbatim without compiling `Kissat.Proofs.Full`."""
    prepass_txt = (root / "LeanQbe/T/Examples/FastInterp/KissatFiPrepass.lean").read_text(
        encoding="utf-8"
    )
    start_marker = "@[expose] public def dedupSyms"
    end_marker = "public def kissatFiOptDualMod :"
    i0 = prepass_txt.find(start_marker)
    i1 = prepass_txt.find(end_marker, max(0, i0))
    if i0 < 0 or i1 < 0 or i1 <= i0:
        raise RuntimeError("Failed locating kissatFiPlan block in KissatFiPrepass.lean")
    blk = prepass_txt[i0:i1]
    # Trim trailing doc comment belonging to kissatFiOptDualMod.
    doc_idx = blk.rfind("/--")
    if doc_idx > 0 and "kissatFiPlan" not in blk[doc_idx:]:
        blk = blk[:doc_idx]
    blk = blk.replace("@[expose] public def ", "def ").replace("public def ", "def ")
    return blk.strip()


def emit_kissat_p64_code_only(
    enc_fn: str, dec_fn: str, dst_p64: pathlib.Path, clean_env: dict[str, str]
) -> dict:
    emit_dir = work_dir / f"kissat_p64_emit_{vm_ir}"
    emit_dir.mkdir(parents=True, exist_ok=True)
    meta_json = emit_dir / "kissat_p64_meta.json"
    out_p64 = emit_dir / "kissat.p64"
    plan_defs = extract_kissat_fi_plan_defs()
    plan_sha = hashlib.sha256(plan_defs.encode("utf-8")).hexdigest()[:12]

    rb64_imp = "\nimport LeanQbe.T.FastInterp.RB64" if vm_ir == "rb64" else ""
    if vm_ir == "rb64":
        frontend_lean = """  let R ← match LeanQbe.T.FastInterp.QbeToRB64.compileModulePar M with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"rb64 compile failed: {reprStr e}")
  let Rsa := LeanQbe.T.FastInterp.RB64.slotAllocPar R
  let Ropt := LeanQbe.T.FastInterp.RB64.optProgPar Rsa true LeanQbe.T.FastInterp.RB64.fiKernelProt
  let P := Ropt.toFI"""
    else:
        frontend_lean = """  let P0 ← match compilePar M with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"compile failed: {reprStr e}")
  let P := fusePar (slotAllocPar P0)"""

    post = (
        stg_fi.LOADER_POSTAMBLE
        .replace("namespace FiPack64Codec", "")
        .replace("end FiPack64Codec", "")
        .replace("@[export fi_p64_decode_prog]", "")
    )
    out_esc = str(out_p64).replace("\\", "\\\\").replace('"', '\\"')
    meta_esc = str(meta_json).replace("\\", "\\\\").replace('"', '\\"')

    emit_lean_src = f"""import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan{rb64_imp}

set_option autoImplicit false

namespace FiKissatArchiveEmit

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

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

{post}

def serializeP64 (pp : PackedProg) (entryIdx : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (40 + pp.words.size + pp.consts.size + pp.fns.size * 16)
  for ch in [76, 81, 80, 54, 52, 86, 48, 49] do
    out := out.push (UInt8.ofNat ch)
  out := pushU32 out (UInt32.ofNat entryIdx)
  out := pushU32 out 1
  out := pushU32 out (UInt32.ofNat pp.words.size)
  out := pushU32 out (UInt32.ofNat pp.consts.size)
  out := pushU32 out (UInt32.ofNat pp.fns.size)
  out := pushU32 out (UInt32.ofNat pp.cold.size)
  out := pushU32 out 0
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
  for sk in pp.stdKernels do
    out := encodeStdKernelEntry out sk
  return out

{plan_defs}

def stageKissatFiMod : Module :=
  fiPrepassPar kissatFiPlan (kissatFiModOfMod kissatModule)

end FiKissatArchiveEmit

open LeanQbe.T LeanQbe.T.FastInterp FiKissatArchiveEmit in
def main : IO UInt32 := do
  let M := stageKissatFiMod
{frontend_lean}
  let pp := packProg P
  if !(checkPacked P pp) then
    throw (IO.userError "checkPacked validation failed on kissat")
  let entryIdx ← match P.findFn "kissat_solve_fi" with
    | some idx => pure idx
    | none => throw (IO.userError "missing entry kissat_solve_fi")
  let blob := serializeP64 pp entryIdx
  match decodeP64Prog blob with
  | none => throw (IO.userError "decodeP64Prog roundtrip returned none")
  | some pp2 =>
    if pp2.words != pp.words || pp2.consts != pp.consts || pp2.cold != pp.cold ||
       pp2.fns != pp.fns || pp2.stdKernels != pp.stdKernels then
      throw (IO.userError "decodeP64Prog roundtrip mismatch")
  IO.FS.writeBinFile "{out_esc}" blob
  let js := "{{\\"stem\\":\\"kissat\\",\\"entry\\":\\"kissat_solve_fi\\",\\"vm_ir\\":\\"{vm_ir}\\"" ++
    ",\\"fns\\":" ++ toString pp.fns.size ++
    ",\\"insns\\":" ++ toString P.code.size ++
    ",\\"words_bytes\\":" ++ toString pp.words.size ++
    ",\\"consts_bytes\\":" ++ toString pp.consts.size ++
    ",\\"std_kernels\\":" ++ toString pp.stdKernels.size ++
    ",\\"p64_bytes\\":" ++ toString blob.size ++ "}}\\n"
  IO.FS.writeFile "{meta_esc}" js
  return 0
"""

    emit_lean = emit_dir / f"EmitKissatP64_{plan_sha}.lean"
    emit_c = emit_dir / f"EmitKissatP64_{plan_sha}.c"
    emit_o = emit_dir / f"EmitKissatP64_{plan_sha}.o"
    emit_bin = emit_dir / f"emit_kissat_p64_{plan_sha}"

    prepass_lean = root / "LeanQbe/T/Examples/FastInterp/KissatFiPrepass.lean"
    instr_lean = root / "LeanQbe/T/FastInterp/Instr.lean"
    emit_sha, emit_max_mtime = sources_fingerprint(
        CODE_ONLY_EMIT_MODULES,
        [prepass_lean, instr_lean],
        extra_tag=f"{vm_ir}\n{emit_lean_src}",
    )

    p64_cache_fresh = False
    if (
        out_p64.is_file()
        and meta_json.is_file()
        and emit_lean.is_file()
        and emit_lean.read_text(encoding="utf-8") == emit_lean_src
        and out_p64.stat().st_mtime >= emit_max_mtime
    ):
        try:
            cached_meta = json.loads(meta_json.read_text(encoding="utf-8"))
            p64_cache_fresh = cached_meta.get("inputs_sha256") == emit_sha
        except (OSError, json.JSONDecodeError):
            p64_cache_fresh = False

    if not p64_cache_fresh:
        lean_lib = root / ".lake/build/lib/lean"
        stale_oleans = [
            m for m in CODE_ONLY_EMIT_MODULES
            if not is_artifact_fresh(
                lean_lib / f"{m.replace('.', '/')}.olean",
                module_closure_mtime(m),
                stem_trace=True,
            )
        ]
        if stale_oleans and not skip_lean_build:
            ensure_code_only_targets(stale_oleans)
        emit_lean.write_text(emit_lean_src, encoding="utf-8")
        prof._run(
            ["lake", "env", "lean", "-R", str(emit_dir), "-c", str(emit_c), str(emit_lean)],
            cwd=root, env=clean_env, timeout=180.0,
        )
        prof._run(
            ["lake", "env", "leanc", "-O2", "-c", str(emit_c), "-o", str(emit_o)],
            cwd=root, env=clean_env, timeout=120.0,
        )
        probe = emit_dir / "LinkProbe.lean"
        imp_lines = [ln for ln in emit_lean_src.splitlines() if ln.startswith("import ")]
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
        pr = prof._run(["lake", "env", "lean", str(probe)], cwd=root, env=clean_env, timeout=120.0)
        mods = [ln[4:].strip() for ln in pr.stdout.splitlines() if ln.startswith("MOD ")]
        repo_ir = root / ".lake/build/ir"
        obj_list = [str(emit_o)]
        cc_jobs = []
        missing_c = []
        for m in mods:
            if not m.startswith(("LeanQbe", "Kraken")):
                continue
            rel = m.replace(".", "/")
            req_t = module_closure_mtime(m)
            repo_o = repo_ir / f"{rel}.c.o.export"
            repo_c = repo_ir / f"{rel}.c"
            warm_o = warm_ir / f"{rel}.c.o.export"
            warm_c = warm_ir / f"{rel}.c"
            if is_export_o_fresh(repo_o, repo_c, req_t):
                obj_list.append(str(repo_o))
                continue
            if is_artifact_fresh(repo_c, req_t):
                csrc = repo_c
            elif is_export_o_fresh(warm_o, warm_c, req_t):
                obj_list.append(str(warm_o))
                continue
            elif is_artifact_fresh(warm_c, req_t):
                csrc = warm_c
            elif skip_lean_build and (repo_o.is_file() or warm_o.is_file()):
                obj_list.append(str(repo_o if repo_o.is_file() else warm_o))
                continue
            elif skip_lean_build and (repo_c.is_file() or warm_c.is_file()):
                csrc = repo_c if repo_c.is_file() else warm_c
            else:
                missing_c.append(f"+{m}:c")
                continue
            ko = emit_dir / f"{m.replace('.', '_')}.o"
            obj_list.append(str(ko))
            needs, digest = prof._csrc_needs_cc(csrc, ko)
            if needs:
                cc_jobs.append((csrc, ko, digest))
        if missing_c:
            ensure_code_only_targets(missing_c)
            for m_spec in missing_c:
                m = m_spec[1:-2]
                csrc = repo_ir / f"{m.replace('.', '/')}.c"
                ko = emit_dir / f"{m.replace('.', '_')}.o"
                obj_list.append(str(ko))
                needs, digest = prof._csrc_needs_cc(csrc, ko)
                if needs:
                    cc_jobs.append((csrc, ko, digest))
        leanc_bin = str(tc_dir / "bin/leanc")
        if cc_jobs:
            with ThreadPoolExecutor(max_workers=jobs) as ex:
                for fut in [
                    ex.submit(prof._compile_csrc_o1, leanc_bin, cs, ko, dg, root, clean_env, 300.0)
                    for cs, ko, dg in cc_jobs
                ]:
                    fut.result()
        rsp = emit_dir / "link.rsp"
        rsp.write_text("\n".join(obj_list) + "\n", encoding="utf-8")
        prof._run([leanc_bin, f"@{rsp}", "-o", str(emit_bin)], cwd=root, env=clean_env, timeout=240.0)
        prof._run([str(emit_bin)], cwd=root, env=clean_env, timeout=300.0)
        meta_doc = json.loads(meta_json.read_text(encoding="utf-8"))
        meta_doc["inputs_sha256"] = emit_sha
        meta_json.write_text(json.dumps(meta_doc) + "\n", encoding="utf-8")

    dst_p64.parent.mkdir(parents=True, exist_ok=True)
    if out_p64.resolve() != dst_p64.resolve():
        shutil.copy2(out_p64, dst_p64)
    return {
        "path": str(dst_p64),
        "bytes": dst_p64.stat().st_size,
        "sha256": hashlib.sha256(dst_p64.read_bytes()).hexdigest(),
        "meta": json.loads(meta_json.read_text(encoding="utf-8")),
    }


closure_mods = list(stg_fi.PACK64_VM_CLOSURE_MODULES)
closure_sha, closure_max_mtime = sources_fingerprint(closure_mods)
closure_stamp_path = work_dir / "closure_c_stamp.json"


def local_closure_stamp_valid() -> bool:
    if not (closure_stamp_path.is_file() and have_all_closure_c(local_ir)):
        return False
    try:
        st = json.loads(closure_stamp_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    if (
        st.get("ir_dir") != str(local_ir)
        or st.get("inputs_sha256") != closure_sha
        or st.get("max_src_mtime") != closure_max_mtime
    ):
        return False
    c_hashes = st.get("c_sha256")
    if not isinstance(c_hashes, dict):
        return False
    for m in closure_mods:
        c_file = local_ir / f"{m.replace('.', '/')}.c"
        if hashlib.sha256(c_file.read_bytes()).hexdigest() != c_hashes.get(m):
            return False
    return True


if have_fresh_closure_c(local_ir) or local_closure_stamp_valid():
    ir_dir = local_ir
elif have_fresh_closure_c(warm_ir):
    ir_dir = warm_ir
elif skip_lean_build:
    if have_all_closure_c(local_ir):
        ir_dir = local_ir
    elif have_all_closure_c(warm_ir):
        ir_dir = warm_ir
    else:
        raise FileNotFoundError(
            f"Missing Pack64VM closure C files under {local_ir} and {warm_ir} (--skip-lean-build)"
        )
else:
    ensure_code_only_targets(closure_mods)
    if not have_all_closure_c(local_ir):
        raise FileNotFoundError(f"Missing Pack64VM closure C files under {local_ir}")
    closure_stamp_path.write_text(
        json.dumps({
            "ir_dir": str(local_ir),
            "inputs_sha256": closure_sha,
            "max_src_mtime": closure_max_mtime,
            "c_sha256": {
                m: hashlib.sha256((local_ir / f"{m.replace('.', '/')}.c").read_bytes()).hexdigest()
                for m in closure_mods
            },
        }) + "\n",
        encoding="utf-8",
    )
    ir_dir = local_ir

# Emit FiPack64Loader.c (and kissat.p64 when requested).
loader_lean = work_dir / "FiPack64Loader.lean"
loader_c = work_dir / "FiPack64Loader.c"
loader_stamp = work_dir / "FiPack64Loader.stamp.json"
p64_info = None

clean_env = {
    k: v for k, v in os.environ.items()
    if k not in ("CC", "LEAN_CC", "AARCH64_CC", "C_INCLUDE_PATH", "CPATH")
}
instr_lean = root / "LeanQbe/T/FastInterp/Instr.lean"
ctors = stg_fi.parse_instr_constructors(instr_lean)
enc_fn, dec_fn = stg_fi.render_instr_codec_lean(ctors)
loader_src = f"{stg_fi.LOADER_PREAMBLE}\n{dec_fn}\n{stg_fi.LOADER_POSTAMBLE}"
loader_sha, loader_max_mtime = sources_fingerprint(
    ["LeanQbe.T.FastInterp.Pack64"], [instr_lean], extra_tag=loader_src
)

loader_fresh = False
if (
    loader_lean.is_file()
    and loader_c.is_file()
    and loader_stamp.is_file()
    and loader_lean.read_text(encoding="utf-8") == loader_src
    and is_artifact_fresh(loader_c, loader_max_mtime)
):
    try:
        lst = json.loads(loader_stamp.read_text(encoding="utf-8"))
        loader_fresh = lst.get("inputs_sha256") == loader_sha
    except (OSError, json.JSONDecodeError):
        loader_fresh = False

if not loader_fresh:
    pack64_olean = root / ".lake/build/lib/lean/LeanQbe/T/FastInterp/Pack64.olean"
    if not skip_lean_build and not is_artifact_fresh(
        pack64_olean, module_closure_mtime("LeanQbe.T.FastInterp.Pack64"), stem_trace=True
    ):
        ensure_code_only_targets(["LeanQbe.T.FastInterp.Pack64"])
    loader_lean.write_text(loader_src, encoding="utf-8")
    prof._run(
        ["lake", "env", "lean", "-R", str(work_dir), "-c", str(loader_c), str(loader_lean)],
        cwd=root, env=clean_env, timeout=180.0,
    )
    loader_stamp.write_text(
        json.dumps({"inputs_sha256": loader_sha, "max_src_mtime": loader_max_mtime}) + "\n",
        encoding="utf-8",
    )

if emit_p64_arg:
    p64_info = emit_kissat_p64_code_only(
        enc_fn, dec_fn, pathlib.Path(emit_p64_arg).resolve(), clean_env
    )

raw_vm_c = ir_dir / "LeanQbe/T/FastInterp/Pack64VM.c"
raw_vm_bytes = raw_vm_c.read_bytes()
if b"opt_pack64_c:" in raw_vm_bytes:
    raise RuntimeError(f"Refusing modified Pack64VM.c (found opt_pack64_c marker in {raw_vm_c})")
raw_vm_sha256 = hashlib.sha256(raw_vm_bytes).hexdigest()


def target_cflags(arch: str) -> tuple[list[str], list[str]]:
    arm_fl = stg_fi.resolve_arm64_target_flags(arch, stg_fi.DEFAULT_ARM64_MCPU)
    if arch == "aarch64":
        if not stg_fi.DEFAULT_GRTE_ARM_SYSROOT.is_dir():
            raise FileNotFoundError(
                f"Missing AArch64 sysroot at {stg_fi.DEFAULT_GRTE_ARM_SYSROOT}"
            )
        tfl = [
            "--target=aarch64-linux-gnu",
            "--sysroot", str(stg_fi.DEFAULT_GRTE_ARM_SYSROOT),
            "-nostdinc",
            "-isystem", str(tc_dir / "include/clang"),
            "-isystem", str(stg_fi.DEFAULT_GRTE_ARM_SYSROOT / "include"),
        ]
    else:
        tfl = [
            "--target=x86_64-linux-gnu",
            "--sysroot", str(tc_dir),
            "-nostdinc",
            "-isystem", str(tc_dir / "include/clang"),
        ]
    return tfl, arm_fl


def archive_matches_arch(lib_a: pathlib.Path, arch: str) -> bool:
    if not lib_a.is_file() or lib_a.stat().st_size < 64:
        return False
    readelf_bin = shutil.which("llvm-readelf") or shutil.which("readelf")
    if not readelf_bin:
        return True
    res = subprocess.run([readelf_bin, "-h", str(lib_a)], capture_output=True, text=True, check=False)
    if res.returncode != 0:
        return False
    want = "Advanced Micro Devices X86-64" if arch == "x86_64" else "AArch64"
    return want in res.stdout


def resolve_or_build_liblzma(arch: str) -> tuple[pathlib.Path, pathlib.Path, str]:
    env_a = os.environ.get("LIBLZMA_A", "").strip()
    env_inc = os.environ.get("LIBLZMA_INC", "").strip()
    if env_a and env_inc:
        pa, pinc = pathlib.Path(env_a), pathlib.Path(env_inc)
        if archive_matches_arch(pa, arch) and (pinc / "lzma.h").is_file():
            return pa, pinc, "env"

    if arch == "x86_64":
        sys_cands = [
            (pathlib.Path("/usr/lib/x86_64-linux-gnu/liblzma.a"), pathlib.Path("/usr/include")),
            (pathlib.Path("/usr/lib64/liblzma.a"), pathlib.Path("/usr/include")),
            (pathlib.Path("/usr/lib/liblzma.a"), pathlib.Path("/usr/include")),
        ]
    else:
        grte = stg_fi.DEFAULT_GRTE_ARM_SYSROOT
        sys_cands = [
            (pathlib.Path("/usr/lib/aarch64-linux-gnu/liblzma.a"), pathlib.Path("/usr/include")),
            (grte / "lib64/liblzma.a", grte / "include"),
        ]
    for pa, pinc in sys_cands:
        if archive_matches_arch(pa, arch) and (pinc / "lzma.h").is_file():
            return pa, pinc, "system"

    src_root = pathlib.Path(
        os.environ.get("LIBLZMA_SRC_DIR", "/google/src/head/depot/google3/third_party/liblzma")
    )
    api_inc = src_root / "src/liblzma/api"
    if not (src_root / "config.h").is_file() or not (api_inc / "lzma.h").is_file():
        raise FileNotFoundError(
            f"Static liblzma.a not installed for {arch} and LIBLZMA_SRC_DIR not found at {src_root}"
        )

    lz_build = work_dir / f"liblzma_{arch}"
    lz_obj = lz_build / "obj"
    lz_obj.mkdir(parents=True, exist_ok=True)
    out_a = lz_build / "liblzma.a"
    if archive_matches_arch(out_a, arch):
        return out_a, api_inc, "built_cached"

    rel_srcs = [
        "src/common/tuklib_cpucores.c",
        "src/common/tuklib_physmem.c",
        "src/liblzma/check/check.c",
        "src/liblzma/check/crc32_fast.c",
        "src/liblzma/check/crc64_fast.c",
        "src/liblzma/check/sha256.c",
        "src/liblzma/common/alone_decoder.c",
        "src/liblzma/common/auto_decoder.c",
        "src/liblzma/common/block_buffer_decoder.c",
        "src/liblzma/common/block_decoder.c",
        "src/liblzma/common/block_header_decoder.c",
        "src/liblzma/common/block_util.c",
        "src/liblzma/common/common.c",
        "src/liblzma/common/easy_decoder_memusage.c",
        "src/liblzma/common/file_info.c",
        "src/liblzma/common/filter_buffer_decoder.c",
        "src/liblzma/common/filter_common.c",
        "src/liblzma/common/filter_decoder.c",
        "src/liblzma/common/filter_flags_decoder.c",
        "src/liblzma/common/hardware_cputhreads.c",
        "src/liblzma/common/hardware_physmem.c",
        "src/liblzma/common/index.c",
        "src/liblzma/common/index_decoder.c",
        "src/liblzma/common/index_hash.c",
        "src/liblzma/common/lzip_decoder.c",
        "src/liblzma/common/stream_buffer_decoder.c",
        "src/liblzma/common/stream_decoder.c",
        "src/liblzma/common/stream_flags_common.c",
        "src/liblzma/common/stream_flags_decoder.c",
        "src/liblzma/common/string_conversion.c",
        "src/liblzma/common/vli_decoder.c",
        "src/liblzma/common/vli_size.c",
        "src/liblzma/delta/delta_common.c",
        "src/liblzma/delta/delta_decoder.c",
        "src/liblzma/lz/lz_decoder.c",
        "src/liblzma/lzma/fastpos_table.c",
        "src/liblzma/lzma/lzma2_decoder.c",
        "src/liblzma/lzma/lzma_decoder.c",
        "src/liblzma/simple/arm.c",
        "src/liblzma/simple/arm64.c",
        "src/liblzma/simple/armthumb.c",
        "src/liblzma/simple/ia64.c",
        "src/liblzma/simple/powerpc.c",
        "src/liblzma/simple/simple_coder.c",
        "src/liblzma/simple/simple_decoder.c",
        "src/liblzma/simple/sparc.c",
        "src/liblzma/simple/x86.c",
    ]
    tfl, arm_fl = target_cflags(arch)
    inc_dirs = [
        str(src_root),
        str(src_root / "src/common"),
        str(src_root / "src/liblzma/api"),
        str(src_root / "src/liblzma/check"),
        str(src_root / "src/liblzma/common"),
        str(src_root / "src/liblzma/delta"),
        str(src_root / "src/liblzma/lz"),
        str(src_root / "src/liblzma/lzma"),
        str(src_root / "src/liblzma/rangecoder"),
        str(src_root / "src/liblzma/simple"),
    ]
    inc_flags = [x for d in inc_dirs for x in ("-I", d)]
    if arch == "x86_64":
        # Allow host glibc headers for standard C99 headers while targeting x86_64-linux-gnu.
        lz_tfl = ["--target=x86_64-linux-gnu", "-isystem", str(tc_dir / "include/clang")]
    else:
        lz_tfl = tfl
    base_cmd = [
        str(clang23), *lz_tfl, *arm_fl,
        "-std=c99", "-O3", "-DNDEBUG", "-DHAVE_CONFIG_H", "-DLZMA_API_STATIC",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-Wno-unused-command-line-argument",
        *inc_flags,
    ]
    objs = []
    cmds = []
    for rel in rel_srcs:
        cpath = src_root / rel
        if not cpath.is_file():
            continue
        opath = lz_obj / (rel.replace("/", "_")[:-2] + ".o")
        objs.append(str(opath))
        cmds.append([*base_cmd, "-c", str(cpath), "-o", str(opath)])

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for fut in [ex.submit(prof._run, c, timeout=180.0) for c in cmds]:
            fut.result()

    if out_a.exists():
        out_a.unlink()
    prof._run([ar_bin, "rcs", str(out_a), *objs], timeout=60.0)
    return out_a, api_inc, "built_source"


# Generate runtime module initializer + compat shim once (identical to stage_fi_8suite_static.py).
defined_init_syms: list[str] = []
referenced_init_syms: set[str] = set()
closure_c_files = [ir_dir / f"{m.replace('.', '/')}.c" for m in stg_fi.PACK64_VM_CLOSURE_MODULES]
for c_file in [*closure_c_files, loader_c]:
    c_txt = c_file.read_text(encoding="utf-8")
    for d_sym in re.findall(r"lean_object\*\s+(runtime_initialize_\w+)\s*\(\s*uint8_t\s+\w+\s*\)\s*\{", c_txt):
        if d_sym not in defined_init_syms:
            defined_init_syms.append(d_sym)
    for r_sym in re.findall(r"\b(runtime_initialize_\w+)\s*\(", c_txt):
        referenced_init_syms.add(r_sym)
stub_init_syms = sorted(referenced_init_syms - set(defined_init_syms))
init_glue_c = "\n".join([
    *[
        f"LEAN_EXPORT lean_object *{sym}(uint8_t builtin) {{ (void)builtin; return lean_io_result_mk_ok(lean_box(0u)); }}"
        for sym in stub_init_syms
    ],
    *[f"extern lean_object *{sym}(uint8_t builtin);" for sym in defined_init_syms],
    "LEAN_EXPORT void fi_init_pack64_vm_modules(void) {",
    *[
        f"  {{ lean_object *r = {sym}(1u); if (!lean_is_scalar(r)) lean_dec_ref(r); }}"
        for sym in defined_init_syms
    ],
    "}",
])

compat_body = """\
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
  lean_object m_header;
  __extension__ unsigned __int128 m_val;
} fi_compat_mpz_object;

__extension__ static unsigned __int128 fi_compat_unbox_u128(b_lean_obj_arg o) {
  if (lean_is_scalar(o)) return (unsigned __int128)lean_unbox(o);
  return ((const fi_compat_mpz_object *)o)->m_val;
}

__extension__ static lean_obj_res fi_compat_box_u128(unsigned __int128 v) {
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

LEAN_EXPORT lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  __extension__ unsigned __int128 v1 = fi_compat_unbox_u128(a1);
  if (v1 == 0u) return lean_box(0u);
  __extension__ unsigned __int128 sh = fi_compat_unbox_u128(a2);
  if (sh >= 128u) lean_internal_panic("fi_pack64_rt_compat: nat_shiftl >= 128");
  return fi_compat_box_u128(v1 << (unsigned)sh);
}

LEAN_EXPORT lean_object *lean_nat_big_lor(lean_object *a1, lean_object *a2) {
  return fi_compat_box_u128(fi_compat_unbox_u128(a1) | fi_compat_unbox_u128(a2));
}

LEAN_EXPORT lean_object *lean_nat_big_div(lean_object *a1, lean_object *a2) {
  __extension__ unsigned __int128 v2 = fi_compat_unbox_u128(a2);
  if (v2 == 0u) return lean_box(0u);
  return fi_compat_box_u128(fi_compat_unbox_u128(a1) / v2);
}

LEAN_EXPORT lean_object *l_List_reverse___redArg(lean_object *xs) {
  lean_object *acc = lean_box(0u);
  while (!lean_is_scalar(xs)) {
    lean_object *next = lean_ctor_get(xs, 1);
    if (lean_is_exclusive(xs)) {
      lean_ctor_set(xs, 1, acc);
      acc = xs;
      xs = next;
    } else {
      lean_object *val = lean_ctor_get(xs, 0);
      lean_inc(val);
      lean_inc(next);
      lean_dec_ref(xs);
      lean_object *cell = lean_alloc_ctor(1u, 2u, 0u);
      lean_ctor_set(cell, 0, val);
      lean_ctor_set(cell, 1, acc);
      acc = cell;
      xs = next;
    }
  }
  return acc;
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
""" + "\n" + init_glue_c + "\n"

built_results = {}

for arch in arches:
    if not out_arg:
        out_bin = pathlib.Path(f"/tmp/kissat_fi_archive_worker_{arch}")
    elif len(arches) > 1:
        out_dir = pathlib.Path(out_arg).resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
        out_bin = out_dir / f"kissat_fi_archive_worker_{arch}"
    else:
        out_bin = pathlib.Path(out_arg).resolve()
        out_bin.parent.mkdir(parents=True, exist_ok=True)

    liblzma_a, lzma_inc, lzma_origin = resolve_or_build_liblzma(arch)
    tfl, arm_fl = target_cflags(arch)
    lto_flags = ["-flto=thin", "-fno-semantic-interposition"]

    obj_dir = work_dir / f"worker_obj_{arch}_raw"
    obj_dir.mkdir(parents=True, exist_ok=True)

    lean_common_flags = [
        *tfl, *arm_fl,
        "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-Wno-unused-command-line-argument",
        "-I", str(tc_dir / "include"),
        *lto_flags,
    ]

    worker_rt_tfl = (
        tfl if arch == "aarch64"
        else ["--target=x86_64-linux-gnu", "-isystem", str(tc_dir / "include/clang")]
    )
    c99_strict_flags = [
        *worker_rt_tfl, *arm_fl,
        "-std=c99", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
        "-Wall", "-Wextra", "-Werror", "-Wno-unknown-warning-option",
        "-Wno-gcc-install-dir-libstdcxx", "-Wno-unused-command-line-argument",
        "-ffunction-sections", "-fdata-sections", "-fPIC",
        "-I", str(tc_dir / "include"),
        "-I", str(lzma_inc),
        "-I", str(root / "bench/kissat"),
        *lto_flags,
    ]

    vm_noinline_cc, vm_noinline_ld = stg_fi.pack64_noinline_mllvm_flags(raw_vm_c)
    compile_tasks: list[tuple[str, list[str], pathlib.Path]] = []
    for mod in stg_fi.PACK64_VM_CLOSURE_MODULES:
        stem = mod.rsplit(".", 1)[-1]
        c_src = ir_dir / f"{mod.replace('.', '/')}.c"
        o_out = obj_dir / f"{stem}.o"
        extra_cc = vm_noinline_cc if stem in ("Pack64VM", "Pack64VMStep", "CallBank") else []
        compile_tasks.append((stem, [str(clang23), *lean_common_flags, *extra_cc, "-c", str(c_src), "-o", str(o_out)], o_out))

    loader_o = obj_dir / "FiPack64Loader.o"
    compile_tasks.append((
        "FiPack64Loader",
        [str(clang23), *lean_common_flags, "-c", str(loader_c), "-o", str(loader_o)],
        loader_o,
    ))

    compat_c = obj_dir / "fi_pack64_rt_compat.c"
    compat_c.write_text(compat_body, encoding="utf-8")
    compat_o = obj_dir / "fi_pack64_rt_compat.o"
    compile_tasks.append((
        "fi_pack64_rt_compat",
        [str(clang23), *c99_strict_flags, "-c", str(compat_c), "-o", str(compat_o)],
        compat_o,
    ))

    worker_c = root / "bench/kissat/kissat_fi_archive_worker.c"
    worker_o = obj_dir / "kissat_fi_archive_worker.o"
    compile_tasks.append((
        "kissat_fi_archive_worker",
        [str(clang23), *c99_strict_flags, "-c", str(worker_c), "-o", str(worker_o)],
        worker_o,
    ))

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for fut in [ex.submit(prof._run, cmd, timeout=240.0) for _, cmd, _ in compile_tasks]:
            fut.result()

    all_objs = [str(o_path) for _, _, o_path in compile_tasks]
    cc_bin = stg_c0.resolve_cc_for_arch(arch, None)
    host_arch = ac.normalize_arch(os.uname().machine)
    if arch == host_arch and shutil.which("objdump"):
        objdump_bin = "objdump"
    else:
        objdump_bin = ac.find_objdump(arch)

    def try_link(extra_lto_flags: list[str]) -> None:
        lto_common = [
            "-fuse-ld=lld",
            "-flto=thin",
            "-O3",
            "-fno-semantic-interposition",
            "-Wno-unused-command-line-argument",
            *vm_noinline_ld,
            *extra_lto_flags,
            "-static",
        ]
        attempts: list[list[str]] = []
        if arch == "x86_64":
            attempts.append([
                str(clang23), "--target=x86_64-linux-gnu", f"-B{tc_dir / 'bin'}",
                *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
            ])
            attempts.append([
                cc_bin, *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
            ])
            attempts.append([
                str(clang23), "--target=x86_64-linux-gnu", f"-B{tc_dir / 'bin'}",
                *lto_common, "-rtlib=compiler-rt", "--unwindlib=libunwind",
                f"-L{tc_dir / 'lib'}",
                "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
            ])
        else:
            attempts.append([
                cc_bin, *arm_fl, *lto_common,
                "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
            ])
            attempts.append([
                cc_bin, *arm_fl, *lto_common, "-rtlib=libgcc", "--unwindlib=libgcc",
                "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
            ])
            if stg_fi.DEFAULT_CROSSTOOL_CLANG.is_file() and stg_fi.DEFAULT_GRTE_ARM_SYSROOT.is_dir():
                grte = stg_fi.DEFAULT_GRTE_ARM_SYSROOT
                ct = stg_fi.DEFAULT_CROSSTOOL_CLANG
                attempts.append([
                    str(ct),
                    "--target=aarch64-grtev4-linux-gnu",
                    f"--sysroot={grte}",
                    f"-B{grte / 'lib64'}",
                    f"-L{grte / 'lib64'}",
                    f"-L{ct.parent.parent / 'lib/aarch64-grtev4-linux-gnu'}",
                    *arm_fl, *lto_common,
                    "-rtlib=compiler-rt", "-unwindlib=libunwind",
                    "-Wl,--gc-sections", *all_objs, str(liblzma_a), "-o", str(out_bin),
                ])

        errs = []
        for idx, cmd in enumerate(attempts, 1):
            res = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if res.returncode == 0:
                return
            errs.append(f"[attempt {idx}: {cmd[0]}]\n{(res.stderr or res.stdout).strip()}")
        raise RuntimeError(f"Failed linking static kissat_fi_archive_worker ({arch}):\n" + "\n---\n".join(errs))

    try_link([])
    chk = subprocess.run(
        [sys.executable, "-B", str(root / "scripts/check_pack64_vm.py"),
         "--root", str(root), "--elf", str(out_bin), "--objdump", objdump_bin],
        capture_output=True, text=True, check=False,
    )
    if chk.returncode != 0 and arch == "x86_64" and "STRADDLE_64B=YES" in (chk.stderr + chk.stdout):
        for retry_fl in (
            ["-Wl,-mllvm,-align-all-functions=6"],
            ["-Wl,-mllvm,-align-all-functions=5"],
            ["-Wl,-mllvm,-x86-experimental-pref-innermost-loop-alignment=5"],
        ):
            try_link(retry_fl)
            chk = subprocess.run(
                [sys.executable, "-B", str(root / "scripts/check_pack64_vm.py"),
                 "--root", str(root), "--elf", str(out_bin), "--objdump", objdump_bin],
                capture_output=True, text=True, check=False,
            )
            if chk.returncode == 0 or "STRADDLE_64B=YES" not in (chk.stderr + chk.stdout):
                break

    if chk.returncode != 0:
        sys.stderr.write(chk.stdout)
        sys.stderr.write(chk.stderr)
        raise RuntimeError(f"check_pack64_vm.py --elf failed on {out_bin}")

    bin_info = stg_c0.verify_static_binary(out_bin, arch)
    chk_line = chk.stdout.strip().splitlines()[-1] if chk.stdout.strip() else ""
    built_results[arch] = {
        "out_bin": str(out_bin),
        "elf_bytes": out_bin.stat().st_size,
        "sha256": bin_info["sha256"],
        "liblzma_a": str(liblzma_a),
        "liblzma_origin": lzma_origin,
        "pack64_vm_c_src": str(raw_vm_c),
        "pack64_vm_c_sha256": raw_vm_sha256,
        "unmodified_leanc_c": True,
        "opt_pack64_c_invoked": False,
        "check_pack64_vm": chk_line,
    }
    print(chk.stdout.strip())
    print(
        f"[built {arch}] {out_bin} ({out_bin.stat().st_size} B, static ELF64, "
        f"liblzma={lzma_origin}, raw_leanc_lto=True)"
    )

manifest_doc = {
    "arches": built_results,
    "p64": p64_info,
    "vm_ir": vm_ir,
}
manifest_out.write_text(json.dumps(manifest_doc, indent=2) + "\n", encoding="utf-8")
PY

# Shell-level static ELF64 verification via scripts/perf/bench_util.sh
if [[ "$ARCH" == "both" ]]; then
  OUT_DIR_EFF="${OUT_PATH:-/tmp}"
  if [[ -n "$OUT_PATH" ]]; then
    bench_verify_static_elf "x86_64" "$OUT_DIR_EFF/kissat_fi_archive_worker_x86_64"
    bench_verify_static_elf "aarch64" "$OUT_DIR_EFF/kissat_fi_archive_worker_aarch64"
  else
    bench_verify_static_elf "x86_64" "/tmp/kissat_fi_archive_worker_x86_64"
    bench_verify_static_elf "aarch64" "/tmp/kissat_fi_archive_worker_aarch64"
  fi
else
  OUT_BIN_EFF="${OUT_PATH:-/tmp/kissat_fi_archive_worker_${ARCH}}"
  bench_verify_static_elf "$ARCH" "$OUT_BIN_EFF"
fi
