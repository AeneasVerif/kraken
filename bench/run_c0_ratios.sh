#!/usr/bin/env bash
# Unified Multi-C0-Program Benchmark: Native C (clang -O3) vs LeanQbe (x86-64) vs FastInterp.
#
# Measures wall-clock runtime and exact speedup/slowdown ratios side-by-side across all 8
# verified C0 / QBE benchmark suites on a pinned single CPU core (`taskset`) with best-of-R
# timing (`--reps`, default 3), asserting 100% return-code & checksum parity across all 3 lanes:
#   1. Collatz   (`collatz_sweep(1..200000, 1000)`)
#   2. LRAT      (`lrat_check_bytes` on 2000-step RUP+deletion chain x50)
#   3. UnionFind (`uf_bench` N=65536, rounds=40: `call` and `inline`)
#   4. BigNum    (`81`-fn `LcnfC0BigNum`: `bn_mul_16`, `bn_mul_64`, `bn_add_64`, `bn_divmod_64_32`)
#   5. Arisca    (`46`-fn `ariscaFiMod`: `16x16` unsigned array multiplier `u_array_16` x20)
#   6. Bitblast  (`519`-fn `bvFiMod`: 5-bit `a*(b+c) != a*b + a*c` `BVP1` UNSAT)
#   7. CEC v2    (`557`-fn `cecFiMod`: 5-bit Wallace-vs-array multiplier `mul5_fraig` x5)
#   8. Kissat    (`455`-fn `kissatFiMod`: 18 SAT/UNSAT + canary CNFs, model-checked)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

FI_BIN="${FI_BIN:-$ROOT/.lake/build/bin/fastinterp_bench}"
LQBE_BIN="${LQBE_BIN:-$ROOT/.lake/build/bin/leanqbe}"
MEM_MAX="${FI_BENCH_MEM:-16G}"
WORK_MIB="${FI_BENCH_WORK_MIB:-4}"
WORK_BYTES="$((WORK_MIB * 1024 * 1024))"
FUEL="${FI_BENCH_FUEL:-1000000000}"
REPS="${FI_BENCH_REPS:-3}"
CPU_SPEC="${FI_BENCH_CPU:-auto}"
INL_POLICY="${LQBE_INLINE_POLICY:-generic}"
KISSAT_INL="${LQBE_KISSAT_INLINE:-pgo}"
PIN_ENABLE=1
SAVE_OUT=""

FI_FLAGS=()
HAS_PAR_FLAG=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --serial|--parallel)
      HAS_PAR_FLAG=1
      FI_FLAGS+=("$1")
      shift
      ;;
    --no-prepass|--prepass|--no-slot-alloc|--slot-alloc|--no-fuse|--fuse|--no-pack64|--pack64)
      FI_FLAGS+=("$1")
      shift
      ;;
    --reps)
      [ "$#" -ge 2 ] || { echo "ERROR: --reps requires an integer" >&2; exit 2; }
      REPS="$2"
      shift 2
      ;;
    --cpu)
      [ "$#" -ge 2 ] || { echo "ERROR: --cpu requires <id|auto>" >&2; exit 2; }
      CPU_SPEC="$2"
      PIN_ENABLE=1
      shift 2
      ;;
    --no-pin)
      PIN_ENABLE=0
      shift
      ;;
    --save)
      [ "$#" -ge 2 ] || { echo "ERROR: --save requires a path" >&2; exit 2; }
      SAVE_OUT="$2"
      shift 2
      ;;
    --inline-policy)
      [ "$#" -ge 2 ] || { echo "ERROR: --inline-policy requires <generic|const40>" >&2; exit 2; }
      INL_POLICY="$2"
      shift 2
      ;;
    --kissat-inline)
      [ "$#" -ge 2 ] || { echo "ERROR: --kissat-inline requires <pgo|generic>" >&2; exit 2; }
      KISSAT_INL="$2"
      shift 2
      ;;
    -h|--help)
      echo "usage: $0 [--reps <R>] [--cpu <id|auto> | --no-pin] [--inline-policy <generic|const40>] [--kissat-inline <pgo|generic>] [--save <path>]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument '$1'" >&2
      exit 2
      ;;
  esac
done

INLPOL_OLEAN="$ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/Kissat/Src/InlPolicy.olean"
if [ "${SKIP_BUILD:-0}" != "1" ] || [ ! -x "$FI_BIN" ] || [ ! -x "$LQBE_BIN" ] || [ ! -f "$INLPOL_OLEAN" ]; then
  echo "== 0. Ensuring fastinterp_bench, leanqbe, and Kissat InlPolicy are built (bounded) =="
  bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
  env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
    -j "${FI_BUILD_JOBS:-2}" -m "${FI_BUILD_MEM:-18G}" -t 1200 --wfail \
    fastinterp_bench leanqbe \
    LeanQbe.T.MainInline LeanQbe.T.InlinePlan LeanQbe.T.Examples.Kissat.Src.InlPolicy \
    LeanQbe.T.Amd64.Targ LeanQbe.T.Amd64.PrintATTAlign
fi

pick_idle_cpu() {
  python3 -B - <<'PY'
import os, pathlib, time

allowed = sorted(os.sched_getaffinity(0))
def read_stat():
    out = {}
    for ln in pathlib.Path("/proc/stat").read_text().splitlines():
        if ln.startswith("cpu") and ln[3:4].isdigit():
            ps = ln.split()
            cid = int(ps[0][3:])
            vals = [int(x) for x in ps[1:9]]
            idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
            out[cid] = (idle, sum(vals))
    return out

s0 = read_stat()
time.sleep(0.10)
s1 = read_stat()
idle_frac = {
    c: ((s1[c][0] - s0[c][0]) / (s1[c][1] - s0[c][1]) if (s1[c][1] - s0[c][1]) > 0 else 1.0)
    for c in allowed if c in s0 and c in s1
}
best_cpu, best_score = allowed[0], (-1.0, -1.0)
for c in allowed:
    sib_p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
    sibs = [c]
    if sib_p.is_file():
        sibs = []
        for part in sib_p.read_text().strip().split(","):
            if "-" in part:
                a, b = part.split("-", 1)
                sibs.extend(range(int(a), int(b) + 1))
            else:
                sibs.append(int(part))
    sc = (min(idle_frac.get(x, 0.5) for x in sibs), idle_frac.get(c, 0.5))
    if sc > best_score:
        best_score, best_cpu = sc, c
print(f"{best_cpu} {idle_frac.get(best_cpu, 1.0) * 100.0:.1f}")
PY
}

PIN_PREFIX=()
refresh_pin() {
  if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
    if [ "$CPU_SPEC" = "auto" ]; then
      local info cpu pct
      info="$(pick_idle_cpu)"
      read -r cpu pct <<<"$info"
      PIN_PREFIX=(taskset -c "$cpu")
    else
      PIN_PREFIX=(taskset -c "$CPU_SPEC")
    fi
  else
    PIN_PREFIX=()
  fi
}

if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
  if [ "$HAS_PAR_FLAG" -eq 0 ]; then
    FI_FLAGS=(--serial "${FI_FLAGS[@]}")
  fi
  refresh_pin
  echo "== Pinning benchmark processes via taskset (${PIN_PREFIX[*]}, cpu=${CPU_SPEC}, best-of-${REPS}) =="
else
  echo "== Running unpinned (best-of-${REPS}) =="
fi

USE_SYSTEMD=0
if command -v systemd-run >/dev/null 2>&1 \
    && systemd-run --user --scope --quiet --slice=leanqbe-builds.slice true >/dev/null 2>&1; then
  USE_SYSTEMD=1
fi

run_bounded() {
  local tsec="$1"
  shift
  if [ "$USE_SYSTEMD" -eq 1 ]; then
    timeout "$tsec" systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
      -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill "${PIN_PREFIX[@]}" "$@"
  else
    timeout "$tsec" "${PIN_PREFIX[@]}" "$@"
  fi
}

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0-ratios.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/c0_ext" "$TMP/qbe_asm" "$TMP/bin" "$TMP/wk" "$TMP/cnfs" "$TMP/canaries"

CC="${CC:-clang}"
export CC
C0_CFLAGS=(-std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror
  -Wno-unused-variable -Wno-unused-parameter "-I$ROOT/LeanQbe/T/Frontend/C0")
DRV_CFLAGS=(-std=c99 -O3 -Wall -Wextra -Werror)
DRV="$ROOT/bench/fastinterp/c0_bench_driver.c"

echo ""
echo "== 1. Building Native C (clang -O3) binaries across all 8 C0 programs =="
timeout 120 bash "$ROOT/bench/kissat/build_c0_direct.sh" \
  --out-dir "$TMP/kissat_c0" --out "$TMP/bin/kissat_c"
timeout 30 python3 -B "$ROOT/bench/fastinterp/extract_c0_prog.py" \
  --root "$ROOT" --out-dir "$TMP/c0_ext" --target all

for src in arisca_c0.c bignum_r0.c bignum_r1.c bitblast_c0.c cec_c0.c; do
  timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/$src" -o "$TMP/c0_ext/${src%.c}.o"
done
timeout 30 "$CC" "${C0_CFLAGS[@]}" -c "$ROOT/bench/fastinterp/lrat_bytes_c.c" \
  -o "$TMP/c0_ext/lrat_bytes_c.o"

timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_COLLATZ -DCOLLATZ_IN_C "$DRV" -o "$TMP/bin/collatz_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_UF -DUF_IN_C "$DRV" -o "$TMP/bin/uf_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_LRAT "$DRV" \
  "$TMP/c0_ext/lrat_bytes_c.o" -o "$TMP/bin/lrat_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BIGNUM "$DRV" \
  "$TMP/c0_ext/bignum_r0.o" "$TMP/c0_ext/bignum_r1.o" -o "$TMP/bin/bignum_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_ARISCA "$DRV" \
  "$TMP/c0_ext/arisca_c0.o" -o "$TMP/bin/arisca_c"
timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BV "$DRV" \
  "$TMP/c0_ext/bitblast_c0.o" "$TMP/kissat_c0/obj_fidelity"/src_*.o -o "$TMP/bin/bv_c"
timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_CEC "$DRV" \
  "$TMP/c0_ext/cec_c0.o" "$TMP/c0_ext/bitblast_c0.o" "$TMP/kissat_c0/obj_fidelity"/src_*.o \
  -o "$TMP/bin/cec_c"

echo ""
echo "== 2. Emitting & linking LeanQbe x86-64 native binaries (policy=$INL_POLICY, kissat=$KISSAT_INL) =="
if [ "$INL_POLICY" = "const40" ]; then
  timeout 60 "$LQBE_BIN" lrat_bytes >"$TMP/qbe_asm/lrat_qbe.s"
fi

cat >"$TMP/EmitAllX64.lean" <<'LEAN'
import LeanQbe.T.Notation
import LeanQbe.T.MainInline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.UnionFind
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.InlPolicy

private def collatzSweepFn : Fn :=
  tqbe $collatz_sweep(%lim:l, %fuel:l) -> l {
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

private def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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

private def ufBenchRunFn : Fn :=
  tqbe $uf_bench_run(%p:l, %cnt:l, %rounds:l, %use_inl:l) -> l {
    %zcnt =b ceql %cnt, 0
    jnz %zcnt, { ret 0 }, {
      %mask =l sub %cnt, 1
      %p2chk =l and %cnt, %mask
      %notp2 =b cnel %p2chk, 0
      jnz %notp2, { ret 0 }, {
        %pairs =l shr %cnt, 1
        %queries =l shl %cnt, 1
        loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
          %rdone =b ceql %remR, 0
          jnz %rdone, { ret %chk }, {
            loop @ilp(%i:l = 0) {
              %ilt =b cultl %i, %cnt
              jnz %ilt, {
                %ioff =l shl %i, 3
                %ia =l add %p, %ioff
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
                        %root =l call $find(%p, %x)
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
                      call $unionInline(%p, %a, %b)
                      continue @ulp(%remU1, %s2)
                    }, {
                      call $union(%p, %a, %b)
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

private def emitOne (tag : String) (fns : List Fn) (outPath : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFns x64Target.toIsa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns {tag}: {e}")
  IO.FS.writeFile outPath (Driver.emitAsm (fun c => toATTAligned c ++ "\n") fns dirs)
  IO.println s!"  emitted {tag} ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"

private def applyC0Inl (pol : String) (M : Module) : Module :=
  if pol == "const40" then M.optInline else M.optInlineGeneric

def main (args : List String) : IO Unit := do
  let [outDir, pol, kPol] := args
    | throw (IO.userError "usage: EmitAllX64 <out_dir> <generic|const40> <pgo|generic>")
  if pol != "const40" then
    emitOne "lrat" (applyC0Inl pol { fns := lratBytesFns }).fns s!"{outDir}/lrat_qbe.s"
  emitOne "collatz" (applyC0Inl pol { fns := [collatzCheckFn, collatzSweepFn] }).fns
    s!"{outDir}/collatz_qbe.s"
  emitOne "uf" (ufFns ++ [ufBenchRunFn]) s!"{outDir}/uf_qbe.s"
  emitOne "bignum" (applyC0Inl pol bignumFiMod).fns s!"{outDir}/bignum_qbe.s"
  emitOne "arisca" (applyC0Inl pol ariscaFiMod).fns s!"{outDir}/arisca_qbe.s"
  let bvMod : Module := { bitblastModule with fns := bitblastModule.fns ++ [bv_solve_fi] }
  let cecMod : Module := { cecCoreModule with fns := cecCoreModule.fns ++ [cec_check_fi] }
  if pol == "const40" then
    emitOne "bitblast" ((bitblastModule.optInline).fns ++ [bv_solve_fi])
      s!"{outDir}/bitblast_qbe.s"
    emitOne "cec" ((cecCoreModule.optInline).fns ++ [cec_check_fi]) s!"{outDir}/cec_qbe.s"
  else
    emitOne "bitblast" (applyC0Inl pol bvMod).fns s!"{outDir}/bitblast_qbe.s"
    emitOne "cec" (applyC0Inl pol cecMod).fns s!"{outDir}/cec_qbe.s"
  let kMod :=
    if kPol == "generic" then kissatModule.optInlineGeneric
    else kissatModule.optInlinePolicy kissatInlPolicy
  emitOne "kissat" kMod.fns s!"{outDir}/kissat_qbe.s"
LEAN

# Compile EmitAllX64 to a native binary in $TMP linking existing `.lake/build/ir` objects so
# emitting all 650+ x86-64 functions takes ~2-3s instead of interpreted `lean --run`.
cat >"$TMP/ClosureProbe.lean" <<'LEAN'
import Lean
import LeanQbe.T.MainInline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
open Lean in
#eval show CoreM Unit from do
  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"
LEAN

timeout 180 lake env lean "$TMP/ClosureProbe.lean" | sed -n 's/^MOD //p' >"$TMP/closure.txt"
KIR="$ROOT/.lake/build/ir"
missing_o=()
while IFS= read -r m; do
  [ -n "$m" ] || continue
  case "$m" in
    LeanQbe*|Kraken*)
      p="$(echo "$m" | tr . /)"
      if [ ! -f "$KIR/$p.c.o.export" ] && [ ! -f "$KIR/$p.c" ]; then
        missing_o+=("+$m:o")
      fi
      ;;
  esac
done <"$TMP/closure.txt"
if [ "${#missing_o[@]}" -gt 0 ]; then
  env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
    -j "${FI_BUILD_JOBS:-2}" -m "${FI_BUILD_MEM:-18G}" -t 600 --wfail "${missing_o[@]}"
fi

emit_objs=()
mkdir -p "$TMP/emit_obj"
while IFS= read -r m; do
  [ -n "$m" ] || continue
  case "$m" in
    LeanQbe*|Kraken*)
      p="$(echo "$m" | tr . /)"
      if [ -f "$KIR/$p.c.o.export" ]; then
        emit_objs+=("$KIR/$p.c.o.export")
      else
        ko="$TMP/emit_obj/$(echo "$m" | tr . _).o"
        timeout 120 leanc -c -O0 -DLEAN_EXPORTING "$KIR/$p.c" -o "$ko"
        emit_objs+=("$ko")
      fi
      ;;
  esac
done <"$TMP/closure.txt"

timeout 120 lake env lean -R "$TMP" -c "$TMP/emit_obj/EmitAllX64.c" "$TMP/EmitAllX64.lean"
timeout 120 leanc -c -O2 "$TMP/emit_obj/EmitAllX64.c" -o "$TMP/emit_obj/EmitAllX64.o"
timeout 120 leanc -o "$TMP/bin/EmitAllX64" "${emit_objs[@]}" "$TMP/emit_obj/EmitAllX64.o"
timeout 180 "$TMP/bin/EmitAllX64" "$TMP/qbe_asm" "$INL_POLICY" "$KISSAT_INL"

cat >"$TMP/qbe_asm/lcnf_panic_stub.c" <<'EOF'
#include <stdint.h>
void lcnf_panic(uint64_t rt, uint64_t code) { (void)rt; (void)code; __builtin_trap(); }
EOF
timeout 30 "$CC" -std=c99 -O3 -c "$TMP/qbe_asm/lcnf_panic_stub.c" \
  -o "$TMP/qbe_asm/lcnf_panic_stub.o"

for q in collatz lrat uf bignum arisca bitblast cec kissat; do
  timeout 60 "$CC" -c "$TMP/qbe_asm/${q}_qbe.s" -o "$TMP/qbe_asm/${q}_qbe.o" 2>"$TMP/as.log" || {
    cat "$TMP/as.log" >&2; exit 1;
  }
done

QBE_LINK_FLAGS=("${DRV_CFLAGS[@]}" -no-pie)
timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_COLLATZ "$DRV" \
  "$TMP/qbe_asm/collatz_qbe.o" -o "$TMP/bin/collatz_qbe"
timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_UF "$DRV" \
  "$TMP/qbe_asm/uf_qbe.o" -o "$TMP/bin/uf_qbe"
timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_LRAT "$DRV" \
  "$TMP/qbe_asm/lrat_qbe.o" -o "$TMP/bin/lrat_qbe"
timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_BIGNUM "$DRV" \
  "$TMP/qbe_asm/bignum_qbe.o" "$TMP/qbe_asm/lcnf_panic_stub.o" -o "$TMP/bin/bignum_qbe"
timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_ARISCA "$DRV" \
  "$TMP/qbe_asm/arisca_qbe.o" -o "$TMP/bin/arisca_qbe"
timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_BV "$DRV" \
  "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" -o "$TMP/bin/bv_qbe"
timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_CEC "$DRV" \
  "$TMP/qbe_asm/cec_qbe.o" "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" \
  -o "$TMP/bin/cec_qbe"
timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" "-I$ROOT/test/kissat" \
  "$ROOT/bench/kissat/bench_main.c" "$TMP/qbe_asm/kissat_qbe.o" -o "$TMP/bin/kissat_qbe"

echo ""
echo "== 3. Generating deterministic workloads across all 8 C0 programs =="
timeout 60 python3 -B "$ROOT/bench/fastinterp/gen_c0_workloads.py" \
  --root "$ROOT" --out-dir "$TMP/wk"
timeout 30 python3 -B "$ROOT/bench/kissat/gen_canary_cnfs.py" "$TMP/canaries" >/dev/null
timeout 30 python3 -B - "$ROOT" "$TMP/cnfs" <<'PY'
import sys
root, out_dir = sys.argv[1], sys.argv[2]
sys.path.insert(0, f"{root}/bench/kissat")
from cnf_families import gen_php, gen_rand3sat, write_cnf

for p in (4, 5, 6, 7):
    nv, cls = gen_php(p, p - 1)
    write_cnf(f"{out_dir}/php_{p}_{p-1}.cnf", nv, cls)

for n, m, seed, tag in [
    (50, 200, 1, "r3sat_50_200_sat"),
    (75, 320, 3, "r3sat_75_320_sat"),
    (50, 230, 2, "r3sat_50_230_unsat"),
    (100, 426, 7, "r3sat_100_426_unsat"),
]:
    nv, cls = gen_rand3sat(n, m, seed)
    write_cnf(f"{out_dir}/{tag}.cnf", nv, cls)
PY

KISSAT_CNFS=(
  "$TMP/cnfs/php_4_3.cnf"
  "$TMP/cnfs/php_5_4.cnf"
  "$TMP/cnfs/php_6_5.cnf"
  "$TMP/cnfs/php_7_6.cnf"
  "$TMP/cnfs/r3sat_50_200_sat.cnf"
  "$TMP/cnfs/r3sat_75_320_sat.cnf"
  "$TMP/cnfs/r3sat_50_230_unsat.cnf"
  "$TMP/cnfs/r3sat_100_426_unsat.cnf"
  "$TMP/canaries/c01_bva_prod6_8x32.cnf"
  "$TMP/canaries/c02_miter_add16.cnf"
  "$TMP/canaries/c03_sweep_cone230.cnf"
  "$TMP/canaries/c04_xor3_sys_n60.cnf"
  "$TMP/canaries/c04_urquhart_u4.cnf"
  "$TMP/canaries/c06_deep_chrono_180.cnf"
  "$TMP/canaries/c08_pebbling_h8.cnf"
  "$TMP/canaries/c08_schur_3_14.cnf"
  "$TMP/canaries/c08_mycielski5_4col.cnf"
  "$TMP/canaries/c09_big_backbone_500.cnf"
)

echo ""
echo "== 4. Running pinned best-of-${REPS} measurements (clang -O3 vs LeanQbe vs FastInterp) =="
C_LOG="$TMP/c.log"
QBE_LOG="$TMP/qbe.log"
FI_LOG="$TMP/fi.log"
: >"$C_LOG"; : >"$QBE_LOG"; : >"$FI_LOG"

FI_CMD=("$FI_BIN" "${FI_FLAGS[@]}" --reps "$REPS")

# 1. Collatz long-loop sweep (1..200000, fuel=1000)
refresh_pin
printf 'collatz_sweep\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/collatz_c" --reps "$REPS" --sweep 200000 1000 1)" >>"$C_LOG"
printf 'collatz_sweep\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/collatz_qbe" --reps "$REPS" --sweep 200000 1000 1)" >>"$QBE_LOG"
run_bounded 120 "${FI_CMD[@]}" collatz --sweep --n 200000 --fuel 1000 --iters 1 >>"$FI_LOG"

# 2. LRAT 2000-step RUP+del chain (x50)
refresh_pin
printf 'lrat_chain\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/lrat_c" --reps "$REPS" \
    --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
    --work-bytes 2097152 --iters 50)" >>"$C_LOG"
printf 'lrat_chain\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/lrat_qbe" --reps "$REPS" \
    --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
    --work-bytes 2097152 --iters 50)" >>"$QBE_LOG"
run_bounded 180 "${FI_CMD[@]}" lrat \
  --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
  --work-bytes 2097152 --iters 50 >>"$FI_LOG"

# 3. UnionFind (call + inline, N=65536, rounds=40)
for m in call inline; do
  refresh_pin
  printf 'uf_%s\t%s\n' "$m" \
    "$(run_bounded 60 "$TMP/bin/uf_c" --reps "$REPS" "$m" 65536 40)" >>"$C_LOG"
  printf 'uf_%s\t%s\n' "$m" \
    "$(run_bounded 60 "$TMP/bin/uf_qbe" --reps "$REPS" "$m" 65536 40)" >>"$QBE_LOG"
  run_bounded 180 "${FI_CMD[@]}" uf --mode "$m" --n 65536 --rounds 40 --iters 1 >>"$FI_LOG"
done

# 4. BigNum (4 kernels)
refresh_pin
while IFS= read -r ln; do [ -n "$ln" ] && printf 'bignum\t%s\n' "$ln" >>"$C_LOG"; done \
  < <(run_bounded 60 "$TMP/bin/bignum_c" --reps "$REPS")
while IFS= read -r ln; do [ -n "$ln" ] && printf 'bignum\t%s\n' "$ln" >>"$QBE_LOG"; done \
  < <(run_bounded 60 "$TMP/bin/bignum_qbe" --reps "$REPS")
run_bounded 180 "${FI_CMD[@]}" bignum >>"$FI_LOG"

# 5. Arisca (`u_array_16` x20)
refresh_pin
printf 'arisca_u16\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/arisca_c" --reps "$REPS" \
    --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
    --work-bytes 4194304 --iters 20)" >>"$C_LOG"
printf 'arisca_u16\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/arisca_qbe" --reps "$REPS" \
    --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
    --work-bytes 4194304 --iters 20)" >>"$QBE_LOG"
run_bounded 180 "${FI_CMD[@]}" arisca \
  --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
  --work-bytes 4194304 --iters 20 >>"$FI_LOG"

# 6. Bitblast (`bv_mul_dist5` x1)
refresh_pin
printf 'bv_dist5\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/bv_c" --reps "$REPS" \
    --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1)" >>"$C_LOG"
printf 'bv_dist5\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/bv_qbe" --reps "$REPS" \
    --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1)" >>"$QBE_LOG"
run_bounded 180 "${FI_CMD[@]}" bv \
  --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1 >>"$FI_LOG"

# 7. CEC v2 (`cec_mul5_fraig` x5)
refresh_pin
printf 'cec_mul5\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/cec_c" --reps "$REPS" \
    --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
    --work-bytes 4194304 --iters 5)" >>"$C_LOG"
printf 'cec_mul5\t%s\n' \
  "$(run_bounded 60 "$TMP/bin/cec_qbe" --reps "$REPS" \
    --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
    --work-bytes 4194304 --iters 5)" >>"$QBE_LOG"
run_bounded 180 "${FI_CMD[@]}" cec \
  --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
  --work-bytes 4194304 --iters 5 >>"$FI_LOG"

# 8. Kissat (18 SAT/UNSAT + canary CNFs)
refresh_pin
for ((rep = 1; rep <= REPS; rep++)); do
  run_bounded 60 "$TMP/bin/kissat_c" "$WORK_BYTES" "$FUEL" "${KISSAT_CNFS[@]}" >>"$C_LOG"
  run_bounded 60 "$TMP/bin/kissat_qbe" "$WORK_BYTES" "$FUEL" "${KISSAT_CNFS[@]}" >>"$QBE_LOG"
done
run_bounded 300 "${FI_CMD[@]}" kissat --work-mib "$WORK_MIB" --fuel "$FUEL" \
  --check-model "${KISSAT_CNFS[@]}" >>"$FI_LOG"

echo ""
REPORT_TXT="$(timeout 30 python3 -B - "$C_LOG" "$QBE_LOG" "$FI_LOG" <<'PY'
import math, os, re, sys

c_path, q_path, fi_path = sys.argv[1], sys.argv[2], sys.argv[3]

def parse_kv(line: str) -> dict[str, str]:
    return dict(re.findall(r"(\w+)=([^\s]+)", line))

def load_native_log(path: str) -> dict[str, tuple[int, float, str]]:
    rows: dict[str, tuple[int, float, str]] = {}
    for ln in open(path, encoding="utf-8"):
        ln = ln.strip()
        if not ln:
            continue
        parts = ln.split("\t")
        if len(parts) == 2:
            kv = parse_kv(parts[1])
            key = f"bignum_{kv['case']}" if parts[0] == "bignum" else parts[0]
            rc, ms, chk = int(kv["rc"]), float(kv["ms"]), kv.get("chk", "")
        else:
            key = f"kissat:{os.path.basename(parts[0])}"
            rc, ms, chk = int(parts[1]), float(parts[2]), ""
        if key in rows:
            prc, pms, pchk = rows[key]
            if prc != rc:
                raise RuntimeError(f"{path}: rc mismatch on {key}: {prc} vs {rc}")
            rows[key] = (rc, min(pms, ms), chk or pchk)
        else:
            rows[key] = (rc, ms, chk)
    return rows

c_rows = load_native_log(c_path)
q_rows = load_native_log(q_path)

fi_rows: list[tuple[str, str, str, int, float, str]] = []
for ln in open(fi_path, encoding="utf-8"):
    ln = ln.strip()
    if not ln:
        continue
    kv = parse_kv(ln)
    b = kv["bench"]
    rc = int(kv["rc"])
    ms = float(kv["runSafe_ms"])
    iters = int(kv["iters"])
    chk = kv.get("got_chk") or kv.get("chk", "")
    if b == "collatz":
        fi_rows.append(("Collatz", "collatz_sweep", f"collatz_sweep(1..{kv['n']},{kv['fuel']})", rc, ms, chk))
    elif b == "lrat":
        fi_rows.append(("LRAT", "lrat_chain", f"lrat(chain2000) x{iters}", rc, ms, chk))
    elif b == "uf":
        m = kv["mode"]
        fi_rows.append(("UnionFind", f"uf_{m}", f"uf({m}, N={kv['n']}, R={kv['rounds']})", rc, ms, chk))
    elif b == "bignum":
        cnm = kv["case"]
        fi_rows.append(("BigNum", f"bignum_{cnm}", f"bignum:{cnm} x{iters}", rc, ms, chk))
    elif b == "arisca":
        fi_rows.append(("Arisca", "arisca_u16", f"arisca(u_array_16) x{iters}", rc, ms, chk))
    elif b == "bv":
        fi_rows.append(("Bitblast", "bv_dist5", f"bv(mul_dist5, 519-fn) x{iters}", rc, ms, chk))
    elif b == "cec":
        fi_rows.append(("Cec", "cec_mul5", f"cec(mul5_fraig, 557-fn) x{iters}", rc, ms, chk))
    elif b == "kissat":
        fnm = os.path.basename(kv["file"])
        fi_rows.append(("Kissat", f"kissat:{fnm}", f"kissat:{fnm}", rc, ms, chk))

def gmean(xs: list[float]) -> float:
    return math.exp(sum(math.log(x) for x in xs) / len(xs))

failures: list[str] = []
by_prog: dict[str, list[tuple[float, float, float, float, float, float]]] = {}

print("### Per-Workload Comparison (clang -O3 vs LeanQbe x86-64 vs FastInterp)")
print("")
print("| Program | Workload | Check | clang -O3 (ms) | LeanQbe x64 (ms) | FastInterp (ms) | LeanQbe / C | FastInterp / C | FastInterp / LeanQbe |")
print("|---|---|---|---|---:|---:|---:|---:|---:|---:|")

for prog, key, label, fi_rc, fi_ms, fi_chk in fi_rows:
    if key not in c_rows or key not in q_rows:
        failures.append(f"missing native row for {key}")
        continue
    c_rc, c_ms, c_chk = c_rows[key]
    q_rc, q_ms, q_chk = q_rows[key]
    if not (c_rc == q_rc == fi_rc):
        failures.append(f"{label}: rc mismatch (C={c_rc}, LeanQbe={q_rc}, FI={fi_rc})")
    if fi_chk and (c_chk.lower() != fi_chk.lower() or q_chk.lower() != fi_chk.lower()):
        failures.append(f"{label}: chk mismatch (C={c_chk}, LeanQbe={q_chk}, FI={fi_chk})")
    chk_str = f"rc={fi_rc}" + (f" ({fi_chk})" if fi_chk else "")
    r_qc = q_ms / c_ms if c_ms > 0 else float("inf")
    r_fc = fi_ms / c_ms if c_ms > 0 else float("inf")
    r_fq = fi_ms / q_ms if q_ms > 0 else float("inf")
    print(f"| {prog} | {label} | {chk_str} | {c_ms:.3f} | {q_ms:.3f} | {fi_ms:.3f} | {r_qc:.2f}x | {r_fc:.2f}x | {r_fq:.2f}x |")
    if c_ms >= 0.05 and q_ms >= 0.05:
        by_prog.setdefault(prog, []).append((c_ms, q_ms, fi_ms, r_qc, r_fc, r_fq))

print("")
print("### Per-Program Summary Across All 8 C0 Suites")
print("")
print("| C0 Program | Workloads | Total C -O3 (ms) | Total LeanQbe (ms) | Total FastInterp (ms) | LeanQbe / C (geomean) | FastInterp / C (geomean) | FastInterp / LeanQbe (geomean) |")
print("|---|---:|---:|---:|---:|---:|---:|---:|")

prog_order = ["Collatz", "LRAT", "UnionFind", "BigNum", "Arisca", "Bitblast", "Cec", "Kissat"]
suite_qc, suite_fc, suite_fq = [], [], []
for p in prog_order:
    items = by_prog.get(p, [])
    if not items:
        continue
    tc = sum(x[0] for x in items)
    tq = sum(x[1] for x in items)
    tf = sum(x[2] for x in items)
    g_qc = gmean([x[3] for x in items])
    g_fc = gmean([x[4] for x in items])
    g_fq = gmean([x[5] for x in items])
    suite_qc.append(g_qc)
    suite_fc.append(g_fc)
    suite_fq.append(g_fq)
    print(f"| **{p}** | {len(items)} | {tc:.3f} | {tq:.3f} | {tf:.3f} | {g_qc:.2f}x | {g_fc:.2f}x | {g_fq:.2f}x |")

if suite_fc:
    print(f"| **8-Suite Geomean** | {len(suite_fc)} suites | - | - | - | **{gmean(suite_qc):.2f}x** | **{gmean(suite_fc):.2f}x** | **{gmean(suite_fq):.2f}x** |")

if failures:
    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    sys.exit(1)
PY
)"

printf '%s\n' "$REPORT_TXT"
if [ -n "$SAVE_OUT" ]; then
  mkdir -p "$(dirname "$SAVE_OUT")"
  printf '%s\n' "$REPORT_TXT" >"$SAVE_OUT"
  echo ""
  echo "Saved baseline report to $SAVE_OUT"
fi
echo "== Multi-C0-Program Ratio Suite (clang -O3 vs LeanQbe vs FastInterp): ALL PASSED =="
