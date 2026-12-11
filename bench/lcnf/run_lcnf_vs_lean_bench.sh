#!/usr/bin/env bash
# Head-to-Head Native Compiler Benchmark Suite:
#   Verified `LeanLCNF -> LeanQbe` (native x86-64 + 80-fn C0 runtime `rtC0CoreMod`)
#     vs
#   Lean 4's Built-In Compiler (`lean -c` -> `clang -O3`).
#
# Compiles the exact same 6 first-order Lean 4 benchmark kernels (`bench/lcnf/BenchKernels.lean`)
# through both backends, measures `.text` code sizes (whole kernel object + matched kernel symbols +
# verified runtime object), verifies 100% checksum parity and zero memory leaks (`live == persistent`),
# and runs pinned multi-round interleaved timing via `bench/fastinterp/ab_robust.py`.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"
BDIR="$ROOT/bench/lcnf"
TDIR="$ROOT/test/lcnf"
KIR="${KRAKEN_IR:-$ROOT/.lake/build/ir}"
export ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-$(tr -d ' \t\r\n' < "$ROOT/lean-toolchain")}"

ROUNDS="${LCNF_BENCH_ROUNDS:-7}"
TOL="${LCNF_BENCH_TOL:-0.05}"
CPU_SPEC="${LCNF_BENCH_CPU:-auto}"
QUICK=0
SKIP_BUILD="${SKIP_BUILD:-0}"
JSON_OUT=""
KEEP_OUT="${KEEP_OUT:-}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --rounds)
      ROUNDS="$2"; shift 2 ;;
    --tol)
      TOL="$2"; shift 2 ;;
    --cpu)
      CPU_SPEC="$2"; shift 2 ;;
    --quick)
      QUICK=1; shift ;;
    --skip-build)
      SKIP_BUILD=1; shift ;;
    --json-out)
      JSON_OUT="$2"; shift 2 ;;
    --keep-out)
      KEEP_OUT=1; shift ;;
    -h|--help)
      echo "usage: $0 [--rounds N] [--tol F] [--cpu auto|ID] [--quick] [--skip-build] [--json-out PATH]"
      exit 0 ;;
    *)
      echo "ERROR: unknown argument '$1'" >&2
      exit 2 ;;
  esac
done

OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-lcnf-bench.XXXXXX")}"
cleanup() { if [ -z "$KEEP_OUT" ]; then rm -rf "$OUT"; fi; }
trap cleanup EXIT
mkdir -p "$OUT/bin" "$OUT/obj" "$OUT/logs"
echo "== W3-LCNF-E2E-BENCH: outputs in $OUT =="

if [ "$SKIP_BUILD" != "1" ]; then
  echo "== 1. Bounded build of LeanLCNF + x86-64 codegen + C0 runtime modules =="
  "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 1200 --wfail \
    LeanQbe.T.LeanLCNF.BasicElab \
    LeanQbe.T.LeanLCNF.Lower1Fast \
    LeanQbe.T.LeanLCNF.Sem.LowerSound0 \
    LeanQbe.T.LeanLCNF.LcnfC0Full \
    LeanQbe.T.Driver \
    LeanQbe.T.Amd64.Isa \
    LeanQbe.T.Amd64.PrintATTAlign
fi

echo "== 2. Prepare shared verbatim Lean 4 benchmark module (BenchKernelsMod.lean) =="
{
  echo "namespace LcnfBench"
  sed -n '/^-- BEGIN LCNF BENCH KERNELS$/,/^-- END LCNF BENCH KERNELS$/p' "$BDIR/BenchKernels.lean"
  echo "end LcnfBench"
} > "$OUT/BenchKernelsMod.lean"

{
  cat <<'EOF'
import LeanQbe.T.LeanLCNF.Basic
import LeanQbe.T.LeanLCNF.BasicElab
import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.LeanLCNF.Sem.LowerSound0
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign

set_option autoImplicit false

namespace LcnfBench
EOF
  sed -n '/^-- BEGIN LCNF BENCH KERNELS$/,/^-- END LCNF BENCH KERNELS$/p' "$BDIR/BenchKernels.lean"
  cat <<'EOF'
end LcnfBench

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Amd64

lcnf_of_lean! benchLcMod
  [ LcnfBench.astEvalBench
  , LcnfBench.listPipeBench
  , LcnfBench.arrayStencilBench
  , LcnfBench.collatzSweepBench
  , LcnfBench.byteParserBench
  , LcnfBench.bignatLucasBench ]

private def emitAsmFile (tag : String) (fns : List Fn) (out : System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let dirs ← IO.ofExcept (Driver.compileFns x64Isa x64LegalTarget fns)
  IO.FS.writeFile out (Driver.emitAsm (fun c => toATTAligned c ++ "\n") fns dirs)
  IO.eprintln s!"emit_x64 ({tag}): {fns.length} fns in {(← IO.monoMsNow) - t0} ms"

def main (args : List String) : IO Unit := do
  match args with
  | [kernOut, rtOut, metaOut] =>
    let tfs ← IO.ofExcept (lowerModuleFast benchLcMod)
    let kernFns := Frontend.C0.tflatFnsToFns tfs
    if kernFns.isEmpty then
      throw (IO.userError "benchLcMod lowered 0 functions!")
    emitAsmFile "kernels_leanqbe" kernFns kernOut
    emitAsmFile "rtC0Core" rtC0CoreMod.fns rtOut
    let foDecls := benchLcMod.decls.filter (fun d => d.inFirstOrder benchLcMod.decls)
    IO.FS.writeFile metaOut
      s!"lc_decls={benchLcMod.decls.length}\nfo_decls={foDecls.length}\nlowered_fns={kernFns.length}\nrt_fns={rtC0CoreMod.fns.length}\n"
  | _ => throw (IO.userError "usage: emit_bench_x64 <kernels.s> <rt_c0.s> <meta.txt>")
EOF
} > "$OUT/EmitBenchX64.lean"

echo "== 3. Compile BenchKernelsMod (Lean 4 -> clang -O3) & native LeanQbe x86-64 emitter =="
# Compile BenchKernelsMod.lean once in $OUT (produces .olean for bench_lean_main and .c for clang -O3)
timeout 180 lake env lean -R "$OUT" -o "$OUT/BenchKernelsMod.olean" -c "$OUT/kernels_lean.c" "$OUT/BenchKernelsMod.lean"

# Discover import closure for EmitBenchX64
cat > "$OUT/probe_closure.lean" <<'EOF'
import Lean
import LeanQbe.T.LeanLCNF.Basic
import LeanQbe.T.LeanLCNF.BasicElab
import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.LeanLCNF.Sem.LowerSound0
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
open Lean in
#eval show CoreM Unit from do
  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"
EOF
timeout 180 lake env lean "$OUT/probe_closure.lean" | sed -n 's/^MOD //p' > "$OUT/closure.txt"

mapfile -t union_leanqbe < <(grep -E '^LeanQbe(Test)?\.' "$OUT/closure.txt" | sort -u)
mapfile -t union_kraken < <(grep '^Kraken' "$OUT/closure.txt" | sort -u || true)

lake_o_targets=()
for m in "${union_leanqbe[@]}"; do
  p="$(echo "$m" | tr . /)"
  if [ ! -f "$KIR/$p.c.o.export" ]; then
    lake_o_targets+=("+$m:o")
  fi
done
for m in "${union_kraken[@]}"; do
  p="$(echo "$m" | tr . /)"
  if [ ! -f "$KIR/$p.c.o.export" ]; then
    lake_o_targets+=("+$m:o")
  fi
done
if [ "${#lake_o_targets[@]}" -gt 0 ]; then
  "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 1200 --wfail "${lake_o_targets[@]}"
fi

timeout 180 lake env lean -R "$OUT" -c "$OUT/obj/EmitBenchX64.c" "$OUT/EmitBenchX64.lean"
timeout 180 lake env leanc -c -O2 "$OUT/obj/EmitBenchX64.c" -o "$OUT/obj/EmitBenchX64.o"

emit_objs=("$OUT/obj/EmitBenchX64.o")
for m in "${union_leanqbe[@]}" "${union_kraken[@]}"; do
  p="$(echo "$m" | tr . /)"
  emit_objs+=("$KIR/$p.c.o.export")
done
timeout 180 lake env leanc -o "$OUT/bin/emit_bench_x64" "${emit_objs[@]}"

echo "== 4. Emit LeanLCNF -> LeanQbe x86-64 assembly & build both benchmark binaries =="
timeout 120 "$OUT/bin/emit_bench_x64" "$OUT/kernels_leanqbe.s" "$OUT/rt_c0_x64.s" "$OUT/meta.txt"
cat "$OUT/meta.txt"

# (a) Build Verified LeanLCNF -> LeanQbe native x86-64 binary
CC_CMD=()
leanqbe_resolve_cc_cmd CC_CMD "$ROOT"
timeout 60 "${CC_CMD[@]}" -Wno-unused-command-line-argument -c "$OUT/kernels_leanqbe.s" -o "$OUT/obj/kernels_leanqbe.o"
timeout 60 "${CC_CMD[@]}" -Wno-unused-command-line-argument -c "$OUT/rt_c0_x64.s" -o "$OUT/obj/rt_c0_x64.o"
CFLAGS_C0RT=(-O3 -Wall -Wextra -Werror -DLCNF_C0RT "-I$TDIR")
timeout 60 "${CC_CMD[@]}" "${CFLAGS_C0RT[@]}" -c "$TDIR/lcnf_c0rt_shim.c" -o "$OUT/obj/c0rt_shim.o"
timeout 60 "${CC_CMD[@]}" "${CFLAGS_C0RT[@]}" -c "$BDIR/bench_leanqbe_main.c" -o "$OUT/obj/bench_leanqbe_main.o"
timeout 60 "${CC_CMD[@]}" -O3 -no-pie -Wl,-z,noexecstack \
  "$OUT/obj/bench_leanqbe_main.o" \
  "$OUT/obj/kernels_leanqbe.o" \
  "$OUT/obj/rt_c0_x64.o" \
  "$OUT/obj/c0rt_shim.o" \
  -o "$OUT/bin/bench_leanqbe"

# Verify zero unverified C runtime symbols in shim + 80 verified C0 runtime fns
rt_cnt="$(nm -g --defined-only "$OUT/obj/rt_c0_x64.o" | wc -l)"
rt_undef="$(nm -u "$OUT/obj/rt_c0_x64.o" | awk '{print $NF}' | tr '\n' ' ')"
if [ "$rt_cnt" -ne 80 ] || [ "$rt_undef" != "lcnf_panic " ]; then
  echo "FAIL: unexpected rt_c0_x64.o symbols (cnt=$rt_cnt, undef='$rt_undef')" >&2
  exit 1
fi

# (b) Build Lean 4 built-in C backend -> clang -O3 binary (via toolchain leanc / clang -O3)
CLANG_VER="$(lake env leanc --version | head -n 1)"
echo "leanc (clang): $CLANG_VER"
timeout 120 lake env leanc -c -O3 -DNDEBUG -DLEAN_EXPORTING \
  "$OUT/kernels_lean.c" -o "$OUT/obj/kernels_lean.o"

timeout 120 lake env env LEAN_PATH="$OUT:$(lake env printenv LEAN_PATH)" lean \
  -c "$OUT/obj/bench_lean_main.c" "$BDIR/bench_lean_main.lean"
timeout 120 lake env leanc -c -O3 -DNDEBUG \
  "$OUT/obj/bench_lean_main.c" -o "$OUT/obj/bench_lean_main.o"
timeout 120 lake env leanc -O3 \
  "$OUT/obj/kernels_lean.o" "$OUT/obj/bench_lean_main.o" \
  -o "$OUT/bin/bench_lean_clang"

echo "== 5. Run pinned multi-round interleaved benchmarks & verify 100% output + leak parity =="
RUN_ARGS=()
if [ "$QUICK" -eq 1 ]; then
  RUN_ARGS+=("--quick")
fi

# Telemetry & zero-leak check pass on bench_leanqbe
timeout 180 "$OUT/bin/bench_leanqbe" "${RUN_ARGS[@]}" > "$OUT/qbe_smoke.out" 2> "$OUT/qbe_smoke.err"
timeout 180 "$OUT/bin/bench_lean_clang" "${RUN_ARGS[@]}" > "$OUT/lean_smoke.out"
grep -q '^LEAKCHECK ok' "$OUT/qbe_smoke.err" || {
  echo "FAIL: LEAKCHECK missing in qbe_smoke.err:" >&2
  cat "$OUT/qbe_smoke.err" >&2
  exit 1
}

echo "== 6. Pinned Interleaved Timing (ab_robust) + .text Code Size Census =="
python3 -B - "$ROOT" "$OUT" "$ROUNDS" "$TOL" "$CPU_SPEC" "${JSON_OUT:-}" "$CLANG_VER" "${RUN_ARGS[@]}" <<'PY'
import json, math, os, re, statistics, subprocess, sys
from pathlib import Path

root_dir = Path(sys.argv[1])
out_dir = Path(sys.argv[2])
rounds = int(sys.argv[3])
tol = float(sys.argv[4])
cpu_spec = sys.argv[5]
json_out = sys.argv[6]
clang_ver = sys.argv[7]
run_args = sys.argv[8:]

sys.path.insert(0, str(root_dir / "bench" / "fastinterp"))
import ab_robust

lean_bin = str(out_dir / "bin" / "bench_lean_clang")
qbe_bin = str(out_dir / "bin" / "bench_leanqbe")
labels = ["Lean4-clang-O3", "LeanQbe-x64"]

strict_kept, tries, kept = ab_robust.run_interleaved(
    bins=[lean_bin, qbe_bin],
    labels=labels,
    run_args=run_args,
    rounds=max(1, rounds),
    max_tries=max(4, rounds * 4),
    tol=tol,
    cpu_spec=cpu_spec,
    pin=True,
    sample_sec=0.10,
    timeout_sec=180,
    tag_hint="lcnf",
)
ab_summary = ab_robust.print_summary(labels, strict_kept, tries, kept, quiet=False)

def text_section_bytes(obj: Path) -> int:
    res = subprocess.check_output(["size", "-A", str(obj)], text=True)
    tot = 0
    for ln in res.splitlines():
        ps = ln.split()
        if len(ps) >= 2 and (ps[0] == ".text" or ps[0].startswith(".text.")):
            tot += int(ps[1])
    return tot

def sym_sizes(obj: Path, text_tot: int) -> dict[str, int]:
    res = subprocess.check_output(["nm", "-S", "--defined-only", str(obj)], text=True)
    d: dict[str, int] = {}
    addrs: list[tuple[int, str]] = []
    for ln in res.splitlines():
        ps = ln.split()
        if len(ps) >= 4 and ps[2] in ("T", "t"):
            sz = int(ps[1], 16)
            if sz > 0:
                d[ps[3]] = sz
            else:
                addrs.append((int(ps[0], 16), ps[3]))
        elif len(ps) == 3 and ps[1] in ("T", "t"):
            addrs.append((int(ps[0], 16), ps[2]))
    if addrs:
        addrs.sort(key=lambda x: x[0])
        for idx, (addr, name) in enumerate(addrs):
            nxt = addrs[idx + 1][0] if idx + 1 < len(addrs) else text_tot
            if nxt > addr:
                d[name] = nxt - addr
    return d

WORKLOAD_PREFIXES = {
    "ast_eval":      ("buildAst", "evalAst", "astEvalLoop", "astEvalBench"),
    "list_pipeline": ("mkRandList", "filterListMod3", "mapListMix", "foldListHash", "listPipeIter", "listPipeBench"),
    "array_stencil": ("fillArrLoop", "stencilStepLoop", "stencilRounds", "foldFilterArr", "arrayStencilBench"),
    "collatz_sweep": ("collatzLen", "collatzOuter", "collatzReps", "collatzSweepBench"),
    "byte_parser":   ("pushVarint", "buildPacketStream", "decodeVarint", "parseStreamLoop", "parseStreamReps", "byteParserBench"),
    "bignat_lucas":  ("bigLucasStep", "bigLucasReps", "bignatLucasBench"),
}

qbe_obj = out_dir / "obj" / "kernels_leanqbe.o"
lean_obj = out_dir / "obj" / "kernels_lean.o"
rt_obj = out_dir / "obj" / "rt_c0_x64.o"

qbe_text_tot = text_section_bytes(qbe_obj)
lean_text_tot = text_section_bytes(lean_obj)
rt_text_tot = text_section_bytes(rt_obj)

qbe_syms = sym_sizes(qbe_obj, qbe_text_tot)
lean_syms = sym_sizes(lean_obj, lean_text_tot)

def sum_workload_bytes(syms: dict[str, int], wl: str, exclude_boxed: bool = False) -> int:
    pfxs = WORKLOAD_PREFIXES[wl]
    tot = 0
    for name, sz in syms.items():
        if name.startswith("initialize_"):
            continue
        if exclude_boxed and (name.endswith("___boxed") or "_boxed" in name):
            continue
        if any(f"LcnfBench_{p}" in name for p in pfxs):
            tot += sz
    return tot

stats_map: dict[str, dict[str, int]] = {}
for ln in (out_dir / "qbe_smoke.err").read_text().splitlines():
    if ln.startswith("STAT "):
        ps = ln.split()
        case = ps[1]
        kv = dict(p.split("=", 1) for p in ps[2:])
        stats_map[case] = {k: int(v) for k, v in kv.items()}

chk_map: dict[str, str] = {}
for ln in (out_dir / "qbe_smoke.out").read_text().splitlines():
    kv = dict(re.findall(r"(\w+)=([^\s]+)", ln))
    if "case" in kv and "chk" in kv:
        chk_map[kv["case"]] = kv["chk"]
lean_chk_map: dict[str, str] = {}
for ln in (out_dir / "lean_smoke.out").read_text().splitlines():
    kv = dict(re.findall(r"(\w+)=([^\s]+)", ln))
    if "case" in kv and "chk" in kv:
        lean_chk_map[kv["case"]] = kv["chk"]
assert chk_map == lean_chk_map, f"checksum mismatch: {chk_map} vs {lean_chk_map}"

# Build per-case sample lists from kept rounds: kept[round_idx][bin_idx][row_idx]
case_samples: dict[str, tuple[list[float], list[float]]] = {}
nrows = len(kept[0][0])
for ri in range(nrows):
    key = kept[0][0][ri][0]
    wl = key[len("lcnf_"):] if key.startswith("lcnf_") else key
    s_lean = [rnd[0][ri][2] for rnd in kept]
    s_qbe = [rnd[1][ri][2] for rnd in kept]
    case_samples[wl] = (s_lean, s_qbe)

print("\n=== Per-Workload Wall-Clock (p25 / median ms) & .text Code Size Summary ===")
hdr = (f"{'Workload':<15} {'Lean4 p25':>10} {'LeanQbe p25':>12} {'p25 Ratio':>10} "
       f"{'Med Ratio':>10} {'Lean4 B':>9} {'LeanQbe B':>10} {'Text Ratio':>11} "
       f"{'Allocs / Reused':>18} {'Checksum':>20}")
print(hdr)
print("-" * len(hdr))

summary_rows = []
p25_ratios = []
med_ratios = []
text_ratios = []

for wl in WORKLOAD_PREFIXES:
    s_lean, s_qbe = case_samples[wl]
    lean_p25 = ab_robust.p25(s_lean)
    qbe_p25 = ab_robust.p25(s_qbe)
    lean_med = statistics.median(s_lean)
    qbe_med = statistics.median(s_qbe)
    r_p25 = qbe_p25 / lean_p25
    r_med = qbe_med / lean_med
    p25_ratios.append(r_p25)
    med_ratios.append(r_med)

    lb = sum_workload_bytes(lean_syms, wl, exclude_boxed=True)
    qb = sum_workload_bytes(qbe_syms, wl, exclude_boxed=True)
    xr = qb / lb if lb > 0 else float("nan")
    text_ratios.append(xr)

    st = stats_map.get(wl, {})
    ar = f"{st.get('allocs', 0)}/{st.get('reused', 0)}"
    chk = chk_map[wl]
    print(f"{wl:<15} {lean_p25:10.3f} {qbe_p25:12.3f} {r_p25:9.3f}x "
          f"{r_med:9.3f}x {lb:9d} {qb:10d} {xr:10.3f}x {ar:>18} {chk:>20}")
    summary_rows.append({
        "workload": wl,
        "lean_clang_o3_min_ms": round(min(s_lean), 4),
        "leanqbe_x64_min_ms": round(min(s_qbe), 4),
        "lean_clang_o3_p25_ms": round(lean_p25, 4),
        "leanqbe_x64_p25_ms": round(qbe_p25, 4),
        "lean_clang_o3_med_ms": round(lean_med, 4),
        "leanqbe_x64_med_ms": round(qbe_med, 4),
        "p25_ratio_qbe_over_lean": round(r_p25, 4),
        "med_ratio_qbe_over_lean": round(r_med, 4),
        "lean_clang_o3_kernel_bytes": lb,
        "leanqbe_x64_kernel_bytes": qb,
        "kernel_text_ratio_qbe_over_lean": round(xr, 4),
        "lean_clang_o3_all_sym_bytes": sum_workload_bytes(lean_syms, wl, exclude_boxed=False),
        "leanqbe_x64_all_sym_bytes": sum_workload_bytes(qbe_syms, wl, exclude_boxed=False),
        "allocs": st.get("allocs", 0),
        "frees": st.get("frees", 0),
        "reused": st.get("reused", 0),
        "live_after": st.get("live", 0),
        "checksum": int(chk),
        "samples_lean_ms": [round(x, 4) for x in s_lean],
        "samples_leanqbe_ms": [round(x, 4) for x in s_qbe],
    })

gm_p25 = math.exp(sum(math.log(x) for x in p25_ratios) / len(p25_ratios))
gm_med = math.exp(sum(math.log(x) for x in med_ratios) / len(med_ratios))
gm_text = math.exp(sum(math.log(x) for x in text_ratios) / len(text_ratios))
sum_lb = sum(r["lean_clang_o3_kernel_bytes"] for r in summary_rows)
sum_qb = sum(r["leanqbe_x64_kernel_bytes"] for r in summary_rows)

print("-" * len(hdr))
print(f"{'GEOMEAN / SUM':<15} {'-':>10} {'-':>12} {gm_p25:9.3f}x "
      f"{gm_med:9.3f}x {sum_lb:9d} {sum_qb:10d} {gm_text:10.3f}x")
print(f"\nWhole-object .text: kernels_lean.o={lean_text_tot} B (incl. boxed wrappers & module init), "
      f"kernels_leanqbe.o={qbe_text_tot} B ({qbe_text_tot/lean_text_tot:.3f}x), "
      f"verified rt_c0_x64.o (80 fns)={rt_text_tot} B")

meta_kv = {}
meta_path = out_dir / "meta.txt"
if meta_path.is_file():
    for ln in meta_path.read_text().splitlines():
        if "=" in ln:
            k, v = ln.split("=", 1)
            meta_kv[k.strip()] = int(v.strip())

report_obj = {
    "toolchain": os.environ.get("ELAN_TOOLCHAIN", ""),
    "clang_version": clang_ver,
    "strict_kept_rounds": strict_kept,
    "total_tries": tries,
    "used_rounds": len(kept),
    "geomean_p25_ratio_qbe_over_lean": round(gm_p25, 4),
    "geomean_med_ratio_qbe_over_lean": round(gm_med, 4),
    "geomean_kernel_text_ratio_qbe_over_lean": round(gm_text, 4),
    "sum_lean_kernel_bytes": sum_lb,
    "sum_leanqbe_kernel_bytes": sum_qb,
    "sum_kernel_text_ratio_qbe_over_lean": round(sum_qb / sum_lb, 4),
    "whole_obj_lean_text_bytes": lean_text_tot,
    "whole_obj_leanqbe_text_bytes": qbe_text_tot,
    "whole_obj_text_ratio_qbe_over_lean": round(qbe_text_tot / lean_text_tot, 4),
    "verified_rt_c0_x64_text_bytes": rt_text_tot,
    "module_meta": meta_kv,
    "suite_totals": ab_summary,
    "workloads": summary_rows,
}
if json_out:
    Path(json_out).parent.mkdir(parents=True, exist_ok=True)
    Path(json_out).write_text(json.dumps(report_obj, indent=2) + "\n")
    print(f"Wrote JSON benchmark telemetry to {json_out}")
PY

echo "== bench/lcnf/run_lcnf_vs_lean_bench.sh: ALL CHECKS PASSED =="
