#!/usr/bin/env bash
# Unified Multi-C0-Program Benchmark: Native C (clang -O3) vs LeanQbe (x86-64) vs FastInterp.
#
# Measures wall-clock runtime and exact speedup/slowdown ratios side-by-side across all 8
# verified C0 / QBE benchmark suites on a pinned single CPU core (`taskset`), using multi-round
# interleaved symmetric-burst-rejected native timing (`ab_robust.py`, `--rounds`) and asserting
# 100% return-code & checksum parity across all lanes:
#   1. Collatz   (`collatz_sweep(1..200000, 1000)`)
#   2. LRAT      (`lrat_check_bytes` via `optInlinePolicy .b5` on 2000-step chain x50)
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
AB_PY="$ROOT/bench/fastinterp/ab_robust.py"
MEM_MAX="${FI_BENCH_MEM:-16G}"
WORK_MIB="${FI_BENCH_WORK_MIB:-4}"
WORK_BYTES="$((WORK_MIB * 1024 * 1024))"
FUEL="${FI_BENCH_FUEL:-1000000000}"
REPS="${FI_BENCH_REPS:-3}"
ROUNDS="${FI_BENCH_ROUNDS:-5}"
ROUNDS_SET=0
ALIGN_NORM="${FI_BENCH_ALIGN_NORM:-0}"
CPU_SPEC="${FI_BENCH_CPU:-auto}"
INL_POLICY="${LQBE_INLINE_POLICY:-generic}"
KISSAT_INL="${LQBE_KISSAT_INLINE:-pgo}"
PIN_ENABLE=1
NATIVE_ONLY=0
ONLY_CSV="all"
SAVE_OUT=""
KEEP_DIR=""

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
    --rounds)
      [ "$#" -ge 2 ] || { echo "ERROR: --rounds requires an integer" >&2; exit 2; }
      ROUNDS="$2"
      ROUNDS_SET=1
      shift 2
      ;;
    --align-norm)
      [ "$#" -ge 2 ] || { echo "ERROR: --align-norm requires <0|4|5|6>" >&2; exit 2; }
      ALIGN_NORM="$2"
      shift 2
      ;;
    --native-only)
      NATIVE_ONLY=1
      shift
      ;;
    --only)
      [ "$#" -ge 2 ] || { echo "ERROR: --only requires comma-separated suite names" >&2; exit 2; }
      ONLY_CSV="$2"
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
    --keep-dir)
      [ "$#" -ge 2 ] || { echo "ERROR: --keep-dir requires a directory path" >&2; exit 2; }
      KEEP_DIR="$2"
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
      echo "usage: $0 [--reps <R>] [--rounds <N>] [--align-norm <0|5|6>] [--native-only]"
      echo "          [--only <csv>] [--cpu <id|auto> | --no-pin] [--inline-policy <generic|const40>]"
      echo "          [--kissat-inline <pgo|generic>] [--save <path>] [--keep-dir <dir>]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument '$1'" >&2
      exit 2
      ;;
  esac
done

if [ "$ROUNDS_SET" -eq 0 ] && [ "$REPS" -gt "$ROUNDS" ]; then
  ROUNDS="$REPS"
fi

want_suite() {
  local s="$1"
  [ "$ONLY_CSV" = "all" ] && return 0
  case ",$ONLY_CSV," in
    *,"$s",*) return 0 ;;
    *) return 1 ;;
  esac
}

REQ_MODS=(
  leanqbe
  +LeanQbe.T.MainInline
  +LeanQbe.T.Driver
  +LeanQbe.T.Amd64.Isa
  +LeanQbe.T.Amd64.PrintATTAlign
)
want_suite collatz  && REQ_MODS+=(+LeanQbe.T.Examples.Native.Collatz)
want_suite lrat     && REQ_MODS+=(+LeanQbe.T.Examples.LratBytes.Spec.Lib.Module)
want_suite uf       && REQ_MODS+=(+LeanQbe.T.Examples.UnionFindProg)
want_suite bignum   && REQ_MODS+=(+LeanQbe.T.LeanLCNF.LcnfC0Full +LeanQbe.T.Examples.FastInterp.BigNumFiPrepass)
want_suite arisca   && REQ_MODS+=(+LeanQbe.T.Examples.Arisca.Src.Module +LeanQbe.T.Examples.FastInterp.AriscaFi)
if want_suite bitblast || want_suite cec; then
  REQ_MODS+=(+LeanQbe.T.Examples.Bitblast.Src.Full +LeanQbe.T.Examples.FastInterp.BvFi)
fi
want_suite cec      && REQ_MODS+=(+LeanQbe.T.Examples.Cec.Src.Module +LeanQbe.T.Examples.FastInterp.CecFi)
if want_suite kissat || want_suite bitblast || want_suite cec; then
  REQ_MODS+=(+LeanQbe.T.Examples.Kissat.Src.Full +LeanQbe.T.Examples.Kissat.Src.InlPolicy)
fi
[ "$NATIVE_ONLY" -eq 0 ] && REQ_MODS+=(fastinterp_bench)

NEED_BUILD=0
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  NEED_BUILD=1
elif [ "$NATIVE_ONLY" -eq 0 ] && [ ! -x "$FI_BIN" ]; then
  NEED_BUILD=1
elif [ ! -f "$ROOT/.lake/build/lib/lean/LeanQbe/T/Amd64/PrintATTAlign.olean" ]; then
  NEED_BUILD=1
fi

if [ "$NEED_BUILD" -eq 1 ]; then
  echo "== 0. Ensuring required compiler & benchmark targets are built (bounded) =="
  bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
  env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
    -j "${FI_BUILD_JOBS:-4}" -m "${FI_BUILD_MEM:-20G}" -t 1200 --wfail \
    +LeanQbe.T.InlinePlan "${REQ_MODS[@]}"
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
AB_PIN_ARGS=()
refresh_pin() {
  if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
    if [ "$CPU_SPEC" = "auto" ]; then
      local info cpu pct
      info="$(pick_idle_cpu)"
      read -r cpu pct <<<"$info"
      PIN_PREFIX=(taskset -c "$cpu")
      AB_PIN_ARGS=(--cpu auto)
    else
      PIN_PREFIX=(taskset -c "$CPU_SPEC")
      AB_PIN_ARGS=(--cpu "$CPU_SPEC")
    fi
  else
    PIN_PREFIX=()
    AB_PIN_ARGS=(--no-pin)
  fi
}

if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
  if [ "$HAS_PAR_FLAG" -eq 0 ]; then
    FI_FLAGS=(--serial "${FI_FLAGS[@]}")
  fi
  refresh_pin
  echo "== Pinning benchmark processes via taskset (${PIN_PREFIX[*]}, cpu=${CPU_SPEC}, interleaved rounds=${ROUNDS}, fi-reps=${REPS}) =="
else
  AB_PIN_ARGS=(--no-pin)
  echo "== Running unpinned (interleaved rounds=${ROUNDS}, fi-reps=${REPS}) =="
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

run_ab_pair() {
  local tag="$1" c_bin="$2" q_bin="$3"
  shift 3
  local tsec="$((ROUNDS * 60 + 60))"
  if [ "$USE_SYSTEMD" -eq 1 ]; then
    timeout "$tsec" systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
      -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill \
      python3 -B "$AB_PY" --rounds "$ROUNDS" "${AB_PIN_ARGS[@]}" \
      --tag "$tag" --labels "clang_O3:${tag},leanqbe:${tag}" \
      --emit-logs "$C_LOG,$QBE_LOG" "$c_bin" "$q_bin" -- "$@"
  else
    timeout "$tsec" python3 -B "$AB_PY" --rounds "$ROUNDS" "${AB_PIN_ARGS[@]}" \
      --tag "$tag" --labels "clang_O3:${tag},leanqbe:${tag}" \
      --emit-logs "$C_LOG,$QBE_LOG" "$c_bin" "$q_bin" -- "$@"
  fi
}

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0-ratios.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/c0_ext" "$TMP/qbe_asm" "$TMP/bin" "$TMP/wk" "$TMP/cnfs" "$TMP/canaries"

CC="${CC:-clang}"
export CC
C0_CFLAGS=(-std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror
  -Wno-unused-variable -Wno-unused-parameter "-I$ROOT/LeanQbe/T/Frontend/C0")
DRV_CFLAGS=(-std=c99 -O3 -Wall -Wextra -Werror -no-pie)
DRV="$ROOT/bench/fastinterp/c0_bench_driver.c"

echo ""
echo "== 1. Building Native C (clang -O3) binaries for selected C0 suites (${ONLY_CSV}) =="
if want_suite kissat || want_suite bitblast || want_suite cec; then
  timeout 120 bash "$ROOT/bench/kissat/build_c0_direct.sh" \
    --out-dir "$TMP/kissat_c0" --out "$TMP/bin/kissat_c"
fi

if want_suite arisca || want_suite bignum || want_suite bitblast || want_suite cec; then
  timeout 30 python3 -B "$ROOT/bench/fastinterp/extract_c0_prog.py" \
    --root "$ROOT" --out-dir "$TMP/c0_ext" --target all
fi

want_suite arisca && timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/arisca_c0.c" -o "$TMP/c0_ext/arisca_c0.o"
if want_suite bignum; then
  timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/bignum_r0.c" -o "$TMP/c0_ext/bignum_r0.o"
  timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/bignum_r1.c" -o "$TMP/c0_ext/bignum_r1.o"
fi
if want_suite bitblast || want_suite cec; then
  timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/bitblast_c0.c" -o "$TMP/c0_ext/bitblast_c0.o"
fi
want_suite cec && timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/cec_c0.c" -o "$TMP/c0_ext/cec_c0.o"
want_suite lrat && timeout 30 "$CC" "${C0_CFLAGS[@]}" -c "$ROOT/bench/fastinterp/lrat_bytes_c.c" \
  -o "$TMP/c0_ext/lrat_bytes_c.o"

want_suite collatz && timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_COLLATZ -DCOLLATZ_IN_C "$DRV" -o "$TMP/bin/collatz_c"
want_suite uf      && timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_UF -DUF_IN_C "$DRV" -o "$TMP/bin/uf_c"
want_suite lrat    && timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_LRAT "$DRV" \
  "$TMP/c0_ext/lrat_bytes_c.o" -o "$TMP/bin/lrat_c"
want_suite bignum  && timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BIGNUM "$DRV" \
  "$TMP/c0_ext/bignum_r0.o" "$TMP/c0_ext/bignum_r1.o" -o "$TMP/bin/bignum_c"
want_suite arisca  && timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_ARISCA "$DRV" \
  "$TMP/c0_ext/arisca_c0.o" -o "$TMP/bin/arisca_c"
want_suite bitblast && timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BV "$DRV" \
  "$TMP/c0_ext/bitblast_c0.o" "$TMP/kissat_c0/obj_fidelity"/src_*.o -o "$TMP/bin/bv_c"
want_suite cec && timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_CEC "$DRV" \
  "$TMP/c0_ext/cec_c0.o" "$TMP/c0_ext/bitblast_c0.o" "$TMP/kissat_c0/obj_fidelity"/src_*.o \
  -o "$TMP/bin/cec_c"

echo ""
echo "== 2. Emitting & linking LeanQbe x86-64 native binaries (policy=$INL_POLICY, kissat=$KISSAT_INL) =="
python3 -B - "$ONLY_CSV" "$TMP/EmitAllX64.lean" "$TMP/ClosureProbe.lean" <<'PY'
import pathlib, sys

only_csv, emit_path, probe_path = sys.argv[1], sys.argv[2], sys.argv[3]
sel = None if only_csv == "all" else {x.strip() for x in only_csv.split(",") if x.strip()}
def want(s: str) -> bool:
    return sel is None or s in sel

imports = [
    "import LeanQbe.T.Notation",
    "import LeanQbe.T.MainInline",
    "import LeanQbe.T.InlinePlan",
    "import LeanQbe.T.Driver",
    "import LeanQbe.T.Amd64.Isa",
    "import LeanQbe.T.Amd64.PrintATTAlign",
]
opens = ["open LeanQbe.T LeanQbe.T.Amd64"]
helpers: list[str] = []
stmts: list[str] = []

if want("collatz"):
    imports.append("import LeanQbe.T.Examples.Native.Collatz")
    opens.append("open LeanQbe.T.Examples.Native.Collatz")
    helpers.append("""private def collatzSweepFn : Fn :=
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
  }""")
    stmts.append('  emitOne "collatz" (applyC0Inl pol { fns := [collatzCheckFn, collatzSweepFn] }).fns s!"{outDir}/collatz_qbe.s"')

if want("lrat"):
    imports.append("import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module")
    opens.append("open LeanQbe.T.Examples.LratBytes")
    stmts.append('  emitOne "lrat" (if pol == "const40" then (lratBytesModule.optInlinePolicy InlinePolicy.b5).fns else (applyC0Inl pol lratBytesModule).fns) s!"{outDir}/lrat_qbe.s"')

if want("uf"):
    imports.append("import LeanQbe.T.Examples.UnionFindProg")
    opens.append("open LeanQbe.T.Examples.UnionFind")
    helpers.append("""private def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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
  }""")
    stmts.append('  emitOne "uf" (ufFns ++ [ufBenchRunFn]) s!"{outDir}/uf_qbe.s"')

if want("bignum"):
    imports.extend(["import LeanQbe.T.LeanLCNF.LcnfC0Full", "import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass"])
    opens.extend(["open LeanQbe.T.LeanLCNF", "open LeanQbe.T.Examples.FastInterp"])
    stmts.append('  emitOne "bignum" (applyC0Inl pol bignumFiMod).fns s!"{outDir}/bignum_qbe.s"')

if want("arisca"):
    imports.extend(["import LeanQbe.T.Examples.Arisca.Src.Module", "import LeanQbe.T.Examples.FastInterp.AriscaFi"])
    opens.extend(["open LeanQbe.T.Examples.Arisca.Src.Module", "open LeanQbe.T.Examples.FastInterp"])
    stmts.append('  emitOne "arisca" (applyC0Inl pol ariscaFiMod).fns s!"{outDir}/arisca_qbe.s"')

if want("bitblast") or want("cec"):
    imports.extend(["import LeanQbe.T.Examples.Bitblast.Src.Full", "import LeanQbe.T.Examples.FastInterp.BvFi"])
    opens.extend(["open LeanQbe.T.Examples.Bitblast.Src.Full", "open LeanQbe.T.Examples.FastInterp"])
    stmts.append('  emitOne "bitblast" (if pol == "const40" then ((bitblastModule.optInline).fns ++ [bv_solve_fi]) else (applyC0Inl pol { bitblastModule with fns := bitblastModule.fns ++ [bv_solve_fi] }).fns) s!"{outDir}/bitblast_qbe.s"')

if want("cec"):
    imports.extend(["import LeanQbe.T.Examples.Cec.Src.Module", "import LeanQbe.T.Examples.FastInterp.CecFi"])
    opens.extend(["open LeanQbe.T.Examples.Cec.Src.Module", "open LeanQbe.T.Examples.FastInterp"])
    stmts.append('  emitOne "cec" (if pol == "const40" then ((cecCoreModule.optInline).fns ++ [cec_check_fi]) else (applyC0Inl pol { cecCoreModule with fns := cecCoreModule.fns ++ [cec_check_fi] }).fns) s!"{outDir}/cec_qbe.s"')

if want("kissat") or want("bitblast") or want("cec"):
    imports.extend(["import LeanQbe.T.Examples.Kissat.Src.Full", "import LeanQbe.T.Examples.Kissat.Src.InlPolicy"])
    opens.extend(["open LeanQbe.T.Examples.Kissat.Src.Full", "open LeanQbe.T.Examples.Kissat.Src.InlPolicy"])
    stmts.append('  emitOne "kissat" (if kPol == "generic" then kissatModule.optInlineGeneric.fns else (kissatModule.optInlinePolicy kissatInlPolicy).fns) s!"{outDir}/kissat_qbe.s"')

imports_dedup = list(dict.fromkeys(imports))
opens_dedup = list(dict.fromkeys(opens))

emit_src = "\n".join([
    *imports_dedup,
    "",
    "set_option autoImplicit false",
    "",
    *opens_dedup,
    "",
    *helpers,
    """
private def emitOne (tag : String) (fns : List Fn) (outPath : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFns x64Isa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns {tag}: {e}")
  IO.FS.writeFile outPath (Driver.emitAsm (fun c => toATTAligned c ++ "\\n") fns dirs)
  IO.println s!"  emitted {tag} ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"

private def applyC0Inl (pol : String) (M : Module) : Module :=
  if pol == "const40" then M.optInline else M.optInlineGeneric

def main (args : List String) : IO Unit := do
  let [outDir, pol, kPol] := args
    | throw (IO.userError "usage: EmitAllX64 <out_dir> <generic|const40> <pgo|generic>")""",
    *stmts,
    "",
])
pathlib.Path(emit_path).write_text(emit_src, encoding="utf-8")

probe_src = "\n".join([
    "import Lean",
    *[x for x in imports_dedup if x != "import LeanQbe.T.Notation"],
    "open Lean in",
    "#eval show CoreM Unit from do",
    '  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"',
    "",
])
pathlib.Path(probe_path).write_text(probe_src, encoding="utf-8")
PY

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
    -j "${FI_BUILD_JOBS:-4}" -m "${FI_BUILD_MEM:-20G}" -t 600 --wfail "${missing_o[@]}"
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

if [ "$ALIGN_NORM" -gt 0 ]; then
  echo "  normalizing loop-header alignment to .p2align ${ALIGN_NORM} via ab_robust.py"
  for sfile in "$TMP/qbe_asm"/*_qbe.s; do
    [ -f "$sfile" ] || continue
    python3 -B "$AB_PY" --normalize-asm "$ALIGN_NORM" "$sfile" "$sfile"
  done
fi

if want_suite bignum; then
  cat >"$TMP/qbe_asm/lcnf_panic_stub.c" <<'EOF'
#include <stdint.h>
void lcnf_panic(uint64_t rt, uint64_t code) { (void)rt; (void)code; __builtin_trap(); }
EOF
  timeout 30 "$CC" -std=c99 -O3 -c "$TMP/qbe_asm/lcnf_panic_stub.c" \
    -o "$TMP/qbe_asm/lcnf_panic_stub.o"
fi

for sfile in "$TMP/qbe_asm"/*_qbe.s; do
  [ -f "$sfile" ] || continue
  timeout 60 "$CC" -c "$sfile" -o "${sfile%.s}.o" 2>"$TMP/as.log" || {
    cat "$TMP/as.log" >&2; exit 1;
  }
done

QBE_LINK_FLAGS=("${DRV_CFLAGS[@]}")
want_suite collatz && timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_COLLATZ "$DRV" \
  "$TMP/qbe_asm/collatz_qbe.o" -o "$TMP/bin/collatz_qbe"
want_suite uf && timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_UF "$DRV" \
  "$TMP/qbe_asm/uf_qbe.o" -o "$TMP/bin/uf_qbe"
want_suite lrat && timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_LRAT "$DRV" \
  "$TMP/qbe_asm/lrat_qbe.o" -o "$TMP/bin/lrat_qbe"
want_suite bignum && timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_BIGNUM "$DRV" \
  "$TMP/qbe_asm/bignum_qbe.o" "$TMP/qbe_asm/lcnf_panic_stub.o" -o "$TMP/bin/bignum_qbe"
want_suite arisca && timeout 30 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_ARISCA "$DRV" \
  "$TMP/qbe_asm/arisca_qbe.o" -o "$TMP/bin/arisca_qbe"
want_suite bitblast && timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_BV "$DRV" \
  "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" -o "$TMP/bin/bv_qbe"
want_suite cec && timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" -DBENCH_CEC "$DRV" \
  "$TMP/qbe_asm/cec_qbe.o" "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" \
  -o "$TMP/bin/cec_qbe"
want_suite kissat && timeout 60 "$CC" "${QBE_LINK_FLAGS[@]}" "-I$ROOT/test/kissat" \
  "$ROOT/bench/kissat/bench_main.c" "$TMP/qbe_asm/kissat_qbe.o" -o "$TMP/bin/kissat_qbe"

echo ""
echo "== 3. Generating deterministic workloads for selected C0 suites =="
if want_suite lrat || want_suite arisca || want_suite bitblast || want_suite cec; then
  timeout 60 python3 -B "$ROOT/bench/fastinterp/gen_c0_workloads.py" \
    --root "$ROOT" --out-dir "$TMP/wk"
fi
if want_suite kissat; then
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
fi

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
echo "== 4. Running interleaved multi-round measurements (rounds=${ROUNDS}, native_only=${NATIVE_ONLY}) =="
C_LOG="$TMP/c.log"
QBE_LOG="$TMP/qbe.log"
FI_LOG="$TMP/fi.log"
: >"$C_LOG"; : >"$QBE_LOG"; : >"$FI_LOG"

FI_CMD=("$FI_BIN" "${FI_FLAGS[@]}" --reps "$REPS")

# 1. Collatz long-loop sweep (1..200000, fuel=1000)
if want_suite collatz; then
  run_ab_pair collatz_sweep "$TMP/bin/collatz_c" "$TMP/bin/collatz_qbe" --reps 1 --sweep 200000 1000 1
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 120 "${FI_CMD[@]}" collatz --sweep --n 200000 --fuel 1000 --iters 1 >>"$FI_LOG"
  fi
fi

# 2. LRAT 2000-step RUP+del chain (x50)
if want_suite lrat; then
  run_ab_pair lrat_chain "$TMP/bin/lrat_c" "$TMP/bin/lrat_qbe" --reps 1 \
    --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
    --work-bytes 2097152 --iters 50
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 180 "${FI_CMD[@]}" lrat \
      --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
      --work-bytes 2097152 --iters 50 >>"$FI_LOG"
  fi
fi

# 3. UnionFind (call + inline, N=65536, rounds=40)
if want_suite uf; then
  for m in call inline; do
    run_ab_pair "uf_${m}" "$TMP/bin/uf_c" "$TMP/bin/uf_qbe" --reps 1 "$m" 65536 40
    if [ "$NATIVE_ONLY" -eq 0 ]; then
      refresh_pin
      run_bounded 180 "${FI_CMD[@]}" uf --mode "$m" --n 65536 --rounds 40 --iters 1 >>"$FI_LOG"
    fi
  done
fi

# 4. BigNum (4 kernels)
if want_suite bignum; then
  run_ab_pair bignum "$TMP/bin/bignum_c" "$TMP/bin/bignum_qbe" --reps 1
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 180 "${FI_CMD[@]}" bignum >>"$FI_LOG"
  fi
fi

# 5. Arisca (`u_array_16` x20)
if want_suite arisca; then
  run_ab_pair arisca_u16 "$TMP/bin/arisca_c" "$TMP/bin/arisca_qbe" --reps 1 \
    --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
    --work-bytes 4194304 --iters 20
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 180 "${FI_CMD[@]}" arisca \
      --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
      --work-bytes 4194304 --iters 20 >>"$FI_LOG"
  fi
fi

# 6. Bitblast (`bv_mul_dist5` x1)
if want_suite bitblast; then
  run_ab_pair bv_dist5 "$TMP/bin/bv_c" "$TMP/bin/bv_qbe" --reps 1 \
    --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 180 "${FI_CMD[@]}" bv \
      --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1 >>"$FI_LOG"
  fi
fi

# 7. CEC v2 (`cec_mul5_fraig` x5)
if want_suite cec; then
  run_ab_pair cec_mul5 "$TMP/bin/cec_c" "$TMP/bin/cec_qbe" --reps 1 \
    --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
    --work-bytes 4194304 --iters 5
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 180 "${FI_CMD[@]}" cec \
      --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
      --work-bytes 4194304 --iters 5 >>"$FI_LOG"
  fi
fi

# 8. Kissat (18 SAT/UNSAT + canary CNFs)
if want_suite kissat; then
  run_ab_pair kissat "$TMP/bin/kissat_c" "$TMP/bin/kissat_qbe" \
    "$WORK_BYTES" "$FUEL" "${KISSAT_CNFS[@]}"
  if [ "$NATIVE_ONLY" -eq 0 ]; then
    refresh_pin
    run_bounded 300 "${FI_CMD[@]}" kissat --work-mib "$WORK_MIB" --fuel "$FUEL" \
      --check-model "${KISSAT_CNFS[@]}" >>"$FI_LOG"
  fi
fi

echo ""
REPORT_TXT="$(timeout 30 python3 -B - "$C_LOG" "$QBE_LOG" "$FI_LOG" "$NATIVE_ONLY" <<'PY'
import math, os, re, sys

c_path, q_path, fi_path, native_only = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] == "1"

def parse_kv(line: str) -> dict[str, str]:
    return dict(re.findall(r"(\w+)=([^\s]+)", line))

def load_native_log(path: str) -> list[tuple[str, int, float, str]]:
    ordered: list[str] = []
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
            ordered.append(key)
            rows[key] = (rc, ms, chk)
    return [(k, *rows[k]) for k in ordered]

c_list = load_native_log(c_path)
q_list = load_native_log(q_path)
c_rows = {k: (rc, ms, chk) for k, rc, ms, chk in c_list}
q_rows = {k: (rc, ms, chk) for k, rc, ms, chk in q_list}

def gmean(xs: list[float]) -> float:
    return math.exp(sum(math.log(x) for x in xs) / len(xs))

failures: list[str] = []
prog_order = ["Collatz", "LRAT", "UnionFind", "BigNum", "Arisca", "Bitblast", "Cec", "Kissat"]

if native_only:
    def classify_key(k: str) -> tuple[str, str]:
        if k == "collatz_sweep": return ("Collatz", "collatz_sweep(1..200000,1000)")
        if k == "lrat_chain": return ("LRAT", "lrat(chain2000) x50")
        if k.startswith("uf_"): return ("UnionFind", f"uf({k[3:]}, N=65536, R=40)")
        if k.startswith("bignum_"): return ("BigNum", f"bignum:{k[7:]}")
        if k == "arisca_u16": return ("Arisca", "arisca(u_array_16) x20")
        if k == "bv_dist5": return ("Bitblast", "bv(mul_dist5, 519-fn) x1")
        if k == "cec_mul5": return ("Cec", "cec(mul5_fraig, 557-fn) x5")
        if k.startswith("kissat:"): return ("Kissat", k)
        return ("Other", k)

    by_prog_n: dict[str, list[tuple[float, float, float]]] = {}
    print("### Per-Workload Comparison (clang -O3 vs LeanQbe x86-64)")
    print("")
    print("| Program | Workload | Check | clang -O3 (ms) | LeanQbe x64 (ms) | LeanQbe / C |")
    print("|---|---|---|---:|---:|---:|")
    for key, c_rc, c_ms, c_chk in c_list:
        if key not in q_rows:
            failures.append(f"missing LeanQbe row for {key}")
            continue
        q_rc, q_ms, q_chk = q_rows[key]
        prog, label = classify_key(key)
        if c_rc != q_rc:
            failures.append(f"{label}: rc mismatch (C={c_rc}, LeanQbe={q_rc})")
        if c_chk and q_chk and c_chk.lower() != q_chk.lower():
            failures.append(f"{label}: chk mismatch (C={c_chk}, LeanQbe={q_chk})")
        chk_str = f"rc={c_rc}" + (f" ({c_chk})" if c_chk else "")
        r_qc = q_ms / c_ms if c_ms > 0 else float("inf")
        print(f"| {prog} | {label} | {chk_str} | {c_ms:.3f} | {q_ms:.3f} | {r_qc:.3f}x |")
        if c_ms >= 0.05 and q_ms >= 0.05:
            by_prog_n.setdefault(prog, []).append((c_ms, q_ms, r_qc))

    print("")
    print("### Per-Program Summary (clang -O3 vs LeanQbe x86-64)")
    print("")
    print("| C0 Program | Workloads | Total C -O3 (ms) | Total LeanQbe (ms) | LeanQbe / C (geomean) |")
    print("|---|---:|---:|---:|---:|")
    suite_qc_n: list[float] = []
    for p in prog_order:
        items = by_prog_n.get(p, [])
        if not items:
            continue
        tc = sum(x[0] for x in items)
        tq = sum(x[1] for x in items)
        g_qc = gmean([x[2] for x in items])
        suite_qc_n.append(g_qc)
        print(f"| **{p}** | {len(items)} | {tc:.3f} | {tq:.3f} | {g_qc:.3f}x |")
    if suite_qc_n:
        print(f"| **Suite Geomean** | {len(suite_qc_n)} suites | - | - | **{gmean(suite_qc_n):.3f}x** |")
else:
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
if [ -n "$KEEP_DIR" ]; then
  mkdir -p "$KEEP_DIR"
  cp -r "$TMP/qbe_asm" "$TMP/bin" "$TMP/wk" "$KEEP_DIR/"
fi
echo "== Multi-C0-Program Ratio Suite (clang -O3 vs LeanQbe vs FastInterp): ALL PASSED =="
