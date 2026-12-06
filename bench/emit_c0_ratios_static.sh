#!/usr/bin/env bash
# Dual-arch standalone static binary & fixture emitter for all 8 verified C0 suites:
#   1. Collatz   (`collatz_sweep(1..200000, 1000)`)
#   2. LRAT      (`lrat_check_bytes` on 2000-step RUP+del chain x50)
#   3. UnionFind (`uf_bench` N=65536, rounds=40: `call` and `inline`)
#   4. BigNum    (`81`-fn `LcnfC0BigNum`: `bn_mul_16`, `bn_mul_64`, `bn_add_64`, `bn_divmod_64_32`)
#   5. Arisca    (`46`-fn `ariscaFiMod`: `u_array_16` x20)
#   6. Bitblast  (`519`-fn `bvFiMod`: `bv_mul_dist5` x1)
#   7. Cec       (`557`-fn `cecFiMod`: `cec_mul5_fraig` x5)
#   8. Kissat    (`455`-fn `kissatFiMod`: 18 SAT/UNSAT + canary CNFs)
#
# Compiles BOTH `clang -O3 -static` (`*_c`) AND `LeanQbe` (`*_qbe`) standalone static
# executables + copies/generates all 8 suite input fixtures (`.cnf`, `.lrat`, `.aig`, `.art`,
# `.bvp`, `.prob`, `.hints`) + copies `run_c0_ratios_remote.py` + writes `manifest.json` into
# `--out-dir` for bare-metal DevRez runs on both x86-64 and ARM64.
set -euo pipefail

CALLER_PWD="$PWD"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

resolve_caller_path() {
  local p="$1"
  case "$p" in
    /*) printf '%s\n' "$p" ;;
    *) printf '%s/%s\n' "$CALLER_PWD" "$p" ;;
  esac
}

ARCH=""
OUT_DIR=""
CC_ARG=""
LQBE_BIN=""
FI_BIN=""
BUILD_DIR=""
STAGE_LEAN_PATH="${STAGE_LEAN_PATH:-}"
SKIP_BUILD="${SKIP_BUILD:-0}"
C_ONLY=0
DRY_RUN=0
KEEP_INTERMEDIATES=0
JOBS="${FI_BUILD_JOBS:-8}"

usage() {
  cat <<'EOF'
usage: bash bench/emit_c0_ratios_static.sh [options]
  --arch <x86_64|aarch64>    Target architecture (aliases: x64, amd64, arm64; default: host uname -m)
  --out-dir <dir>            Output bundle directory (default: /tmp/leanqbe-c0-ratios-static-<arch>)
  --cc <clang_wrapper>       C compiler / cross-clang wrapper (default: clang / aarch64-clang)
  --lqbe-bin <path>          Path to `leanqbe` (x86_64) or `leanqbe-arm64` (aarch64)
  --fi-bin <path>            Optional path to `fastinterp_bench` (recorded & validated if passed)
  --build-dir <dir>          Prebuilt `.lake/build` dir containing `lib/lean` and `ir`
  --stage-lean-path <path>   Prebuilt `LEAN_PATH` override for `lean`
  --skip-build               Do not invoke `lake build` / `scripts/build_bounded.sh`
  --c-only                   Emit/verify only the 8 `clang -O3 -static` binaries + fixtures
  --keep-intermediates       Save extracted `.c`, `.s`, `.o` into `<out-dir>/intermediates`
  -j, --jobs <N>             Parallel C compile workers (default: 8)
  --dry-run                  Resolve tools/flags and print the emit plan without building
  -h, --help                 Show this help
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --arch|--out-dir|--cc|--lqbe-bin|--fi-bin|--build-dir|--stage-lean-path|-j|--jobs)
      [ "$#" -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; exit 2; }
      case "$1" in
        --arch) ARCH="$2" ;;
        --out-dir) OUT_DIR="$(resolve_caller_path "$2")" ;;
        --cc) CC_ARG="$2" ;;
        --lqbe-bin) LQBE_BIN="$(resolve_caller_path "$2")" ;;
        --fi-bin) FI_BIN="$(resolve_caller_path "$2")" ;;
        --build-dir) BUILD_DIR="$(resolve_caller_path "$2")" ;;
        --stage-lean-path) STAGE_LEAN_PATH="$2" ;;
        -j|--jobs) JOBS="$2" ;;
      esac
      shift 2
      ;;
    --skip-build) SKIP_BUILD=1; shift ;;
    --c-only) C_ONLY=1; shift ;;
    --keep-intermediates) KEEP_INTERMEDIATES=1; shift ;;
    --dry-run) DRY_RUN=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

if [ -z "$ARCH" ]; then
  ARCH="$(uname -m)"
fi
case "${ARCH,,}" in
  x86_64|x64|amd64)
    ARCH="x86_64"
    ARCH_SHORT="x64"
    LQBE_TARGET="leanqbe"
    FILE_ARCH_RE='x86-64|x86_64'
    LEAN_ISA_MOD="LeanQbe.T.Amd64.Isa"
    LEAN_PRINT_MOD="LeanQbe.T.Amd64.PrintATTAlign"
    LEAN_OPEN_NS="LeanQbe.T.Amd64"
    LEAN_TGT_EXPR="x64Isa"
    LEAN_LEGAL_EXPR="x64LegalTarget"
    LEAN_PRINT_EXPR='fun c => toATTAligned c ++ "\n"'
    ;;
  aarch64|arm64)
    ARCH="aarch64"
    ARCH_SHORT="arm64"
    LQBE_TARGET="leanqbe-arm64"
    FILE_ARCH_RE='ARM aarch64|aarch64'
    LEAN_ISA_MOD="LeanQbe.T.Arm64.Isa"
    LEAN_PRINT_MOD="LeanQbe.T.Arm64.PrintAlign"
    LEAN_OPEN_NS="LeanQbe.T.Arm64"
    LEAN_TGT_EXPR="armIsa"
    LEAN_LEGAL_EXPR="armLegalTarget"
    LEAN_PRINT_EXPR='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
    ;;
  *)
    echo "ERROR: unsupported --arch '$ARCH' (expected x86_64|aarch64)" >&2
    exit 2
    ;;
esac

OUT_DIR="${OUT_DIR:-/tmp/leanqbe-c0-ratios-static-$ARCH}"

if [ -n "$CC_ARG" ]; then
  case "$CC_ARG" in
    */*) CC_BIN="$(resolve_caller_path "$CC_ARG")" ;;
    *) CC_BIN="$CC_ARG" ;;
  esac
elif [ -n "${CC:-}" ]; then
  CC_BIN="$CC"
elif [ "$ARCH" = "x86_64" ]; then
  CC_BIN="clang"
else
  if command -v aarch64-clang >/dev/null 2>&1; then
    CC_BIN="aarch64-clang"
  elif [ "$(uname -m)" = "aarch64" ] && command -v clang >/dev/null 2>&1; then
    CC_BIN="clang"
  elif command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
    CC_BIN="aarch64-linux-gnu-gcc"
  else
    CC_BIN="aarch64-clang"
  fi
fi

if ! command -v "$CC_BIN" >/dev/null 2>&1 && [ ! -x "$CC_BIN" ]; then
  echo "ERROR: compiler '$CC_BIN' not found (pass --cc <clang_wrapper>)" >&2
  exit 1
fi
CC_RESOLVED="$(command -v "$CC_BIN" 2>/dev/null || printf '%s' "$CC_BIN")"

LQBE_BIN="${LQBE_BIN:-$ROOT/.lake/build/bin/$LQBE_TARGET}"
if [ -n "$FI_BIN" ] && [ ! -x "$FI_BIN" ] && [ "$DRY_RUN" -eq 0 ]; then
  echo "ERROR: --fi-bin '$FI_BIN' is not executable" >&2
  exit 1
fi

has_required_oleans() {
  local lib_dir="$1"
  [ -f "$lib_dir/LeanQbe/T/MainInline.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Driver.olean" ] &&
    [ -f "$lib_dir/${LEAN_ISA_MOD//.//}.olean" ] &&
    [ -f "$lib_dir/${LEAN_PRINT_MOD//.//}.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Examples/FastInterp/BigNumFiPrepass.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Examples/FastInterp/AriscaFi.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Examples/FastInterp/BvFi.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Examples/FastInterp/CecFi.olean" ] &&
    [ -f "$lib_dir/LeanQbe/T/Examples/Kissat/Src/InlPolicy.olean" ]
}

if [ -z "$BUILD_DIR" ]; then
  if has_required_oleans "$ROOT/.lake/build/lib/lean"; then
    BUILD_DIR="$ROOT/.lake/build"
  else
    for cand_bin in "$LQBE_BIN" "$FI_BIN"; do
      [ -n "$cand_bin" ] || continue
      cand_bd="$(cd "$(dirname "$cand_bin")/.." 2>/dev/null && pwd || true)"
      if [ -n "$cand_bd" ] && has_required_oleans "$cand_bd/lib/lean"; then
        BUILD_DIR="$cand_bd"
        break
      fi
    done
    BUILD_DIR="${BUILD_DIR:-$ROOT/.lake/build}"
  fi
fi

if [ "$DRY_RUN" -eq 1 ]; then
  cat <<EOF
== emit_c0_ratios_static.sh (--dry-run) ==
  root          : $ROOT
  arch          : $ARCH ($ARCH_SHORT)
  out_dir       : $OUT_DIR
  cc            : $CC_RESOLVED
  lqbe_bin      : $LQBE_BIN
  fi_bin        : ${FI_BIN:-<none>}
  build_dir     : $BUILD_DIR
  stage_lean    : ${STAGE_LEAN_PATH:-<auto>}
  skip_build    : $SKIP_BUILD
  c_only        : $C_ONLY
  jobs          : $JOBS
  suites        : Collatz, LRAT, UnionFind, BigNum, Arisca, Bitblast, Cec, Kissat
EOF
  exit 0
fi

cd "$ROOT"

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0-static-emit.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/probe" "$TMP/c0_ext" "$TMP/kissat_split" "$TMP/kissat_obj" "$TMP/qbe_asm" \
  "$TMP/emit_obj" "$TMP/bin"
mkdir -p "$OUT_DIR/bin" "$OUT_DIR/wk" "$OUT_DIR/cnfs" "$OUT_DIR/canaries"

verify_static_bin() {
  local bin="$1"
  local label="$2"
  [ -x "$bin" ] || { echo "ERROR: missing executable $bin ($label)" >&2; exit 1; }
  local f_out ldd_out
  f_out="$(file -L -b "$bin")"
  if ! grep -qE 'ELF 64-bit' <<<"$f_out" || ! grep -q 'statically linked' <<<"$f_out" ||
     ! grep -qE "$FILE_ARCH_RE" <<<"$f_out"; then
    echo "ERROR: $label ($bin) failed file check: $f_out" >&2
    exit 1
  fi
  ldd_out="$(ldd "$bin" 2>&1 || true)"
  if ! grep -qE 'not a dynamic executable|statically linked' <<<"$ldd_out" ||
     grep -q '=>' <<<"$ldd_out"; then
    echo "ERROR: $label ($bin) is not purely static (ldd: $ldd_out)" >&2
    exit 1
  fi
  printf '  [ok] %-12s | %s | ldd: %s\n' "$label" "$f_out" "$(printf '%s' "$ldd_out" | head -n1 | xargs)"
}

echo "== 0. Probing compiler '$CC_RESOLVED' for $ARCH static C99/asm build =="
CC_COMPILE_EXTRA=()
if ! printf 'int probe_fn(void) { return 0; }\n' | \
    "$CC_RESOLVED" -x c -std=c99 -O3 -Wall -Wextra -Werror -c - -o "$TMP/probe/c.o" >/dev/null 2>&1; then
  if printf 'int probe_fn(void) { return 0; }\n' | \
      "$CC_RESOLVED" -x c -std=c99 -O3 -Wall -Wextra -Werror -Wno-unused-command-line-argument \
      -c - -o "$TMP/probe/c.o" >/dev/null 2>&1; then
    CC_COMPILE_EXTRA=(-Wno-unused-command-line-argument)
  else
    printf 'int probe_fn(void) { return 0; }\n' | \
      "$CC_RESOLVED" -x c -std=c99 -O3 -Wall -Wextra -Werror -c - -o "$TMP/probe/c.o"
    exit 1
  fi
fi

CC_ASM_EXTRA=()
printf '.text\n' >"$TMP/probe/t.s"
if ! "$CC_RESOLVED" -Werror -c "$TMP/probe/t.s" -o "$TMP/probe/t.o" >/dev/null 2>&1; then
  if "$CC_RESOLVED" -Werror -Wno-unused-command-line-argument -c "$TMP/probe/t.s" \
      -o "$TMP/probe/t.o" >/dev/null 2>&1; then
    CC_ASM_EXTRA=(-Wno-unused-command-line-argument)
  fi
fi

STATIC_LINK_FLAGS=()
probe_static_link() {
  local cand_str="$1"
  local -a cand
  read -r -a cand <<<"$cand_str"
  if printf 'int main(void) { return 0; }\n' | \
      "$CC_RESOLVED" -x c -std=c99 -O3 -Wall -Wextra -Werror "${CC_COMPILE_EXTRA[@]}" \
      "${cand[@]}" - -o "$TMP/probe/main_probe" >/dev/null 2>&1; then
    local f_out ldd_out
    f_out="$(file -L -b "$TMP/probe/main_probe")"
    ldd_out="$(ldd "$TMP/probe/main_probe" 2>&1 || true)"
    if grep -q 'ELF 64-bit' <<<"$f_out" && grep -q 'statically linked' <<<"$f_out" &&
       grep -qE 'not a dynamic executable|statically linked' <<<"$ldd_out" &&
       ! grep -q '=>' <<<"$ldd_out"; then
      if ! grep -qE "$FILE_ARCH_RE" <<<"$f_out"; then
        echo "ERROR: compiler '$CC_RESOLVED' produced '$f_out' which does not match --arch $ARCH" >&2
        exit 1
      fi
      STATIC_LINK_FLAGS=("${cand[@]}")
      return 0
    fi
  fi
  return 1
}

if ! probe_static_link "-static" &&
   ! probe_static_link "-static -unwindlib=libgcc" &&
   ! probe_static_link "-static -lgcc_eh"; then
  echo "ERROR: '$CC_RESOLVED' could not produce a valid static $ARCH ELF executable" >&2
  printf 'int main(void) { return 0; }\n' | "$CC_RESOLVED" -x c -std=c99 -O3 -static - -o "$TMP/probe/main_probe" || true
  exit 1
fi

QBE_STATIC_LINK_FLAGS=("${STATIC_LINK_FLAGS[@]}")
if [ "$ARCH" = "x86_64" ]; then
  if printf 'int main(void) { return 0; }\n' | \
      "$CC_RESOLVED" -x c -std=c99 -O3 -Wall -Wextra -Werror "${CC_COMPILE_EXTRA[@]}" \
      "${STATIC_LINK_FLAGS[@]}" -no-pie - -o "$TMP/probe/main_nopie" >/dev/null 2>&1; then
    QBE_STATIC_LINK_FLAGS=("${STATIC_LINK_FLAGS[@]}" -no-pie)
  fi
fi

CC_VER="$("$CC_RESOLVED" --version | head -n1)"
echo "  cc=$CC_VER | static_flags=(${STATIC_LINK_FLAGS[*]}) | qbe_flags=(${QBE_STATIC_LINK_FLAGS[*]})"

C0_CFLAGS=(
  -std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror
  -Wno-unused-variable -Wno-unused-parameter "${CC_COMPILE_EXTRA[@]}"
  "-I$ROOT/LeanQbe/T/Frontend/C0"
)
DRV_CFLAGS=(-std=c99 -O3 -Wall -Wextra -Werror "${CC_COMPILE_EXTRA[@]}")
DRV="$ROOT/bench/fastinterp/c0_bench_driver.c"

echo ""
echo "== 1. Building static C baselines (clang -O3 -static) across all 8 C0 suites ($ARCH) =="
timeout 60 python3 -B "$ROOT/bench/kissat/extract_c0_direct.py" \
  --target fidelity --split-dir "$TMP/kissat_split"

mapfile -t KISSAT_SRCS < <(LC_ALL=C printf '%s\n' "$TMP/kissat_split"/src_*.c | sort)
[ "${#KISSAT_SRCS[@]}" -gt 0 ] || { echo "ERROR: no Kissat split sources extracted" >&2; exit 1; }
: >"$TMP/kissat_c.nul"
for src in "${KISSAT_SRCS[@]}"; do
  base="$(basename "$src" .c)"
  printf '%s\0%s\0' "$src" "$TMP/kissat_obj/${base}.o" >>"$TMP/kissat_c.nul"
done
XARGS_CC='n=$(($# - 2)); "${@:1:$n}" -c "${@:$((n+1)):1}" -o "${@:$((n+2)):1}"'
timeout 180 xargs -0 -r -P "$JOBS" -n 2 bash -c "$XARGS_CC" \
  _ "$CC_RESOLVED" "${C0_CFLAGS[@]}" "-I$TMP/kissat_split" <"$TMP/kissat_c.nul"

mapfile -t KISSAT_OBJS < <(LC_ALL=C printf '%s\n' "$TMP/kissat_obj"/src_*.o | sort)
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" -D_GNU_SOURCE "-I$ROOT/test/kissat" \
  -c "$ROOT/bench/kissat/bench_main.c" -o "$TMP/kissat_obj/bench_main.o"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  "${KISSAT_OBJS[@]}" "$TMP/kissat_obj/bench_main.o" -o "$OUT_DIR/bin/kissat_c"

timeout 60 python3 -B "$ROOT/bench/fastinterp/extract_c0_prog.py" \
  --root "$ROOT" --out-dir "$TMP/c0_ext" --target all

for src in arisca_c0.c bignum_r0.c bignum_r1.c bitblast_c0.c cec_c0.c; do
  timeout 60 "$CC_RESOLVED" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/$src" -o "$TMP/c0_ext/${src%.c}.o"
done
timeout 60 "$CC_RESOLVED" "${C0_CFLAGS[@]}" -c "$ROOT/bench/fastinterp/lrat_bytes_c.c" \
  -o "$TMP/c0_ext/lrat_bytes_c.o"

timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_COLLATZ -DCOLLATZ_IN_C "$DRV" -o "$OUT_DIR/bin/collatz_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_UF -DUF_IN_C "$DRV" -o "$OUT_DIR/bin/uf_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_LRAT "$DRV" "$TMP/c0_ext/lrat_bytes_c.o" -o "$OUT_DIR/bin/lrat_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_BIGNUM "$DRV" "$TMP/c0_ext/bignum_r0.o" "$TMP/c0_ext/bignum_r1.o" \
  -o "$OUT_DIR/bin/bignum_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_ARISCA "$DRV" "$TMP/c0_ext/arisca_c0.o" -o "$OUT_DIR/bin/arisca_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_BV "$DRV" "$TMP/c0_ext/bitblast_c0.o" "${KISSAT_OBJS[@]}" -o "$OUT_DIR/bin/bv_c"
timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${STATIC_LINK_FLAGS[@]}" \
  -DBENCH_CEC "$DRV" "$TMP/c0_ext/cec_c0.o" "$TMP/c0_ext/bitblast_c0.o" "${KISSAT_OBJS[@]}" \
  -o "$OUT_DIR/bin/cec_c"

if [ "$C_ONLY" -eq 0 ]; then
  echo ""
  echo "== 2. Emitting & linking LeanQbe $ARCH static binaries across all 8 C0 suites =="
  LEAN_MODULES_NEEDED=(
    "$LQBE_TARGET"
    LeanQbe.T.MainInline
    LeanQbe.T.Driver
    "$LEAN_ISA_MOD"
    "$LEAN_PRINT_MOD"
    LeanQbe.T.Examples.Native.Collatz
    LeanQbe.T.Examples.UnionFindProg
    LeanQbe.T.LeanLCNF.LcnfC0Full
    LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
    LeanQbe.T.Examples.Arisca.Src.Module
    LeanQbe.T.Examples.FastInterp.AriscaFi
    LeanQbe.T.Examples.Bitblast.Src.Full
    LeanQbe.T.Examples.FastInterp.BvFi
    LeanQbe.T.Examples.Cec.Src.Module
    LeanQbe.T.Examples.FastInterp.CecFi
    LeanQbe.T.Examples.Kissat.Src.Full
    LeanQbe.T.Examples.Kissat.Src.InlPolicy
  )

  if [ "$SKIP_BUILD" != "1" ] && [ -z "$STAGE_LEAN_PATH" ] && \
     { [ ! -x "$LQBE_BIN" ] || ! has_required_oleans "$BUILD_DIR/lib/lean"; }; then
    if [ "$BUILD_DIR" != "$ROOT/.lake/build" ]; then
      echo "ERROR: missing prebuilt LeanQbe artifacts in custom --build-dir '$BUILD_DIR'" >&2
      exit 1
    fi
    echo "  building required Lean modules and $LQBE_TARGET (bounded)..."
    bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
    env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
      -j "${FI_BUILD_JOBS:-2}" -m "${FI_BUILD_MEM:-18G}" -t 1200 --wfail \
      "${LEAN_MODULES_NEEDED[@]}"
  fi

  [ -x "$LQBE_BIN" ] || {
    echo "ERROR: LeanQbe binary '$LQBE_BIN' not found/executable (build $LQBE_TARGET or pass --lqbe-bin)" >&2
    exit 1
  }

  LEAN_PREFIX_LIB="$(lean --print-prefix)/lib/lean"
  if [ -n "$STAGE_LEAN_PATH" ]; then
    LEAN_PATH_VAL="$STAGE_LEAN_PATH:$LEAN_PREFIX_LIB"
  else
    if ! has_required_oleans "$BUILD_DIR/lib/lean"; then
      echo "ERROR: missing prebuilt .olean files under '$BUILD_DIR/lib/lean' (unset --skip-build or pass --build-dir / --stage-lean-path)" >&2
      exit 1
    fi
    LEAN_PATH_VAL="$BUILD_DIR/lib/lean:$LEAN_PREFIX_LIB"
  fi

  timeout 60 "$LQBE_BIN" lrat_bytes >"$TMP/qbe_asm/lrat_qbe.s"

  cat >"$TMP/EmitAll.lean" <<LEAN
import LeanQbe.T.Notation
import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import $LEAN_ISA_MOD
import $LEAN_PRINT_MOD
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

open LeanQbe.T $LEAN_OPEN_NS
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
  tqbe \$collatz_sweep(%lim:l, %fuel:l) -> l {
    loop @sw(%k:l = %lim) {
      %done =b ceql %k, 0
      jnz %done, { ret 1 }, {
        %r =l call \$collatz_check(%k, %fuel)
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
  tqbe \$uf_bench_run(%p:l, %cnt:l, %rounds:l, %use_inl:l) -> l {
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
                        %root =l call \$find(%p, %x)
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
                      call \$unionInline(%p, %a, %b)
                      continue @ulp(%remU1, %s2)
                    }, {
                      call \$union(%p, %a, %b)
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
  let dirs ← match Driver.compileFns $LEAN_TGT_EXPR $LEAN_LEGAL_EXPR fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns {tag}: {e}")
  IO.FS.writeFile outPath (Driver.emitAsm ($LEAN_PRINT_EXPR) fns dirs)
  IO.println s!"  emitted {tag} ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"

def main (args : List String) : IO Unit := do
  let [outDir] := args | throw (IO.userError "usage: EmitAll <out_dir>")
  emitOne "collatz" (({ fns := [collatzCheckFn, collatzSweepFn] } : Module).optInline).fns
    s!"{outDir}/collatz_qbe.s"
  emitOne "uf" (ufFns ++ [ufBenchRunFn]) s!"{outDir}/uf_qbe.s"
  emitOne "bignum" (bignumFiMod.optInline).fns s!"{outDir}/bignum_qbe.s"
  emitOne "arisca" (ariscaFiMod.optInline).fns s!"{outDir}/arisca_qbe.s"
  emitOne "bitblast" ((bitblastModule.optInline).fns ++ [bv_solve_fi])
    s!"{outDir}/bitblast_qbe.s"
  emitOne "cec" ((cecCoreModule.optInline).fns ++ [cec_check_fi]) s!"{outDir}/cec_qbe.s"
  emitOne "kissat" (kissatModule.optInlinePolicy kissatInlPolicy).fns s!"{outDir}/kissat_qbe.s"
LEAN

  cat >"$TMP/ClosureProbe.lean" <<LEAN
import Lean
import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import $LEAN_ISA_MOD
import $LEAN_PRINT_MOD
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

  LEAN_PATH="$LEAN_PATH_VAL" timeout 180 lean "$TMP/ClosureProbe.lean" \
    | sed -n 's/^MOD //p' >"$TMP/closure.txt"

  KIR="$BUILD_DIR/ir"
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

  if [ "${#missing_o[@]}" -gt 0 ] && [ "$SKIP_BUILD" != "1" ] && [ "$BUILD_DIR" = "$ROOT/.lake/build" ]; then
    env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
      -j "${FI_BUILD_JOBS:-2}" -m "${FI_BUILD_MEM:-18G}" -t 600 --wfail "${missing_o[@]}"
    missing_o=()
  fi

  if [ "${#missing_o[@]}" -eq 0 ]; then
    emit_objs=()
    while IFS= read -r m; do
      [ -n "$m" ] || continue
      case "$m" in
        LeanQbe*|Kraken*)
          p="$(echo "$m" | tr . /)"
          if [ -f "$KIR/$p.c.o.export" ]; then
            emit_objs+=("$KIR/$p.c.o.export")
          else
            ko="$TMP/emit_obj/$(echo "$m" | tr . _).o"
            env -u CC -u LEAN_CC timeout 120 leanc -c -O2 -DLEAN_EXPORTING "$KIR/$p.c" -o "$ko"
            emit_objs+=("$ko")
          fi
          ;;
      esac
    done <"$TMP/closure.txt"

    LEAN_PATH="$LEAN_PATH_VAL" timeout 120 lean -R "$TMP" -c "$TMP/emit_obj/EmitAll.c" "$TMP/EmitAll.lean"
    env -u CC -u LEAN_CC timeout 120 leanc -c -O2 "$TMP/emit_obj/EmitAll.c" -o "$TMP/emit_obj/EmitAll.o"
    env -u CC -u LEAN_CC timeout 120 leanc -o "$TMP/bin/EmitAll" "${emit_objs[@]}" "$TMP/emit_obj/EmitAll.o"
    timeout 300 "$TMP/bin/EmitAll" "$TMP/qbe_asm"
  else
    echo "  note: ${#missing_o[@]} IR .c/.o files absent in $KIR under SKIP_BUILD=1; using interpreted lean --run"
    LEAN_PATH="$LEAN_PATH_VAL" timeout 900 lean --run "$TMP/EmitAll.lean" "$TMP/qbe_asm"
  fi

  cat >"$TMP/qbe_asm/lcnf_panic_stub.c" <<'EOF'
#include <stdint.h>
void lcnf_panic(uint64_t rt, uint64_t code) { (void)rt; (void)code; __builtin_trap(); }
EOF
  timeout 30 "$CC_RESOLVED" -std=c99 -O3 "${CC_COMPILE_EXTRA[@]}" \
    -c "$TMP/qbe_asm/lcnf_panic_stub.c" -o "$TMP/qbe_asm/lcnf_panic_stub.o"

  for q in collatz lrat uf bignum arisca bitblast cec kissat; do
    timeout 60 "$CC_RESOLVED" "${CC_ASM_EXTRA[@]}" \
      -c "$TMP/qbe_asm/${q}_qbe.s" -o "$TMP/qbe_asm/${q}_qbe.o" 2>"$TMP/as.log" || {
        cat "$TMP/as.log" >&2; exit 1;
      }
  done

  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_COLLATZ "$DRV" "$TMP/qbe_asm/collatz_qbe.o" -o "$OUT_DIR/bin/collatz_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_UF "$DRV" "$TMP/qbe_asm/uf_qbe.o" -o "$OUT_DIR/bin/uf_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_LRAT "$DRV" "$TMP/qbe_asm/lrat_qbe.o" -o "$OUT_DIR/bin/lrat_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_BIGNUM "$DRV" "$TMP/qbe_asm/bignum_qbe.o" "$TMP/qbe_asm/lcnf_panic_stub.o" \
    -o "$OUT_DIR/bin/bignum_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_ARISCA "$DRV" "$TMP/qbe_asm/arisca_qbe.o" -o "$OUT_DIR/bin/arisca_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_BV "$DRV" "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" \
    -o "$OUT_DIR/bin/bv_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -DBENCH_CEC "$DRV" "$TMP/qbe_asm/cec_qbe.o" "$TMP/qbe_asm/bitblast_qbe.o" "$TMP/qbe_asm/kissat_qbe.o" \
    -o "$OUT_DIR/bin/cec_qbe"
  timeout 60 "$CC_RESOLVED" "${DRV_CFLAGS[@]}" "${QBE_STATIC_LINK_FLAGS[@]}" \
    -D_GNU_SOURCE "-I$ROOT/test/kissat" "$ROOT/bench/kissat/bench_main.c" "$TMP/qbe_asm/kissat_qbe.o" \
    -o "$OUT_DIR/bin/kissat_qbe"
fi

echo ""
echo "== 3. Generating deterministic benchmark fixtures across all 8 suites into $OUT_DIR =="
timeout 60 python3 -B "$ROOT/bench/fastinterp/gen_c0_workloads.py" \
  --root "$ROOT" --out-dir "$OUT_DIR/wk"
timeout 30 python3 -B "$ROOT/bench/kissat/gen_canary_cnfs.py" "$OUT_DIR/canaries" >/dev/null
timeout 30 python3 -B - "$ROOT" "$OUT_DIR/cnfs" <<'PY'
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

if [ "$KEEP_INTERMEDIATES" -eq 1 ]; then
  mkdir -p "$OUT_DIR/intermediates/c0_ext" "$OUT_DIR/intermediates/kissat_split" "$OUT_DIR/intermediates/qbe_asm"
  cp -a "$TMP/c0_ext"/*.c "$OUT_DIR/intermediates/c0_ext/" || true
  cp -a "$TMP/kissat_split"/* "$OUT_DIR/intermediates/kissat_split/" || true
  if [ "$C_ONLY" -eq 0 ]; then
    cp -a "$TMP/qbe_asm"/*.s "$TMP/qbe_asm"/*.c "$OUT_DIR/intermediates/qbe_asm/" || true
  fi
fi

echo ""
echo "== 4. Verifying static ELF executables (file + ldd) =="
SUITES=(collatz lrat uf bignum arisca bv cec kissat)
BIN_NAMES=()
for s in "${SUITES[@]}"; do
  verify_static_bin "$OUT_DIR/bin/${s}_c" "${s}_c"
  BIN_NAMES+=("${s}_c")
  if [ "$C_ONLY" -eq 0 ]; then
    verify_static_bin "$OUT_DIR/bin/${s}_qbe" "${s}_qbe"
    BIN_NAMES+=("${s}_qbe")
  fi
done

cp "$ROOT/bench/run_c0_ratios_remote.py" "$OUT_DIR/run_c0_ratios_remote.py"
chmod +x "$OUT_DIR/run_c0_ratios_remote.py"

GIT_REV="$(git -C "$ROOT" rev-parse HEAD 2>/dev/null || echo unknown)"
timeout 30 python3 -B - "$OUT_DIR" "$ARCH" "$GIT_REV" "$CC_RESOLVED" "$CC_VER" \
  "$LQBE_BIN" "${FI_BIN:-}" "$C_ONLY" "${STATIC_LINK_FLAGS[*]}" "${BIN_NAMES[@]}" <<'PY'
import datetime, hashlib, json, pathlib, subprocess, sys

out_dir = pathlib.Path(sys.argv[1])
arch, git_rev, cc_path, cc_ver = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
lqbe_bin, fi_bin, c_only_str, static_flags_str = sys.argv[6], sys.argv[7], sys.argv[8], sys.argv[9]
bin_names = sys.argv[10:]

binaries = {}
for name in bin_names:
    p = out_dir / "bin" / name
    data = p.read_bytes()
    f_out = subprocess.check_output(["file", "-L", "-b", str(p)], text=True).strip()
    ldd_res = subprocess.run(["ldd", str(p)], capture_output=True, text=True)
    ldd_txt = (ldd_res.stdout + ldd_res.stderr).strip()
    binaries[name] = {
        "relpath": f"bin/{name}",
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "file": f_out,
        "ldd": ldd_txt.splitlines()[0] if ldd_txt else "",
    }

kissat_cnfs = [
    "cnfs/php_4_3.cnf",
    "cnfs/php_5_4.cnf",
    "cnfs/php_6_5.cnf",
    "cnfs/php_7_6.cnf",
    "cnfs/r3sat_50_200_sat.cnf",
    "cnfs/r3sat_75_320_sat.cnf",
    "cnfs/r3sat_50_230_unsat.cnf",
    "cnfs/r3sat_100_426_unsat.cnf",
    "canaries/c01_bva_prod6_8x32.cnf",
    "canaries/c02_miter_add16.cnf",
    "canaries/c03_sweep_cone230.cnf",
    "canaries/c04_xor3_sys_n60.cnf",
    "canaries/c04_urquhart_u4.cnf",
    "canaries/c06_deep_chrono_180.cnf",
    "canaries/c08_pebbling_h8.cnf",
    "canaries/c08_schur_3_14.cnf",
    "canaries/c08_mycielski5_4col.cnf",
    "canaries/c09_big_backbone_500.cnf",
]
wk_files = [
    "wk/lrat_chain.cnf",
    "wk/lrat_chain.lrat",
    "wk/u_array_16.aig",
    "wk/u_array_16.art",
    "wk/bv_mul_dist5.bvp",
    "wk/cec_mul5_fraig.prob",
    "wk/cec_mul5_fraig.hints",
]
for rel in wk_files + kissat_cnfs:
    if not (out_dir / rel).is_file():
        raise SystemExit(f"ERROR: missing expected fixture {out_dir / rel}")

manifest = {
    "schema_version": 1,
    "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "arch": arch,
    "git_rev": git_rev,
    "cc": cc_path,
    "cc_version": cc_ver,
    "lqbe_bin": None if c_only_str == "1" else lqbe_bin,
    "fi_bin": fi_bin or None,
    "c_only": c_only_str == "1",
    "static_link_flags": static_flags_str.split(),
    "kissat_work_bytes": 4 * 1024 * 1024,
    "kissat_fuel": 1000000000,
    "wk_files": wk_files,
    "kissat_cnfs": kissat_cnfs,
    "binaries": binaries,
}
(out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
PY

echo ""
echo "== Static C0 ratios bundle ready in $OUT_DIR ($ARCH, binaries=${#BIN_NAMES[@]}) =="
echo "Copy '$OUT_DIR' to your bare-metal $ARCH DevRez node and run:"
echo "  python3 $OUT_DIR/run_c0_ratios_remote.py --bundle-dir $OUT_DIR --reps 5"
