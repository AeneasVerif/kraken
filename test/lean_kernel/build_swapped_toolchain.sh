#!/usr/bin/env bash
# 10-second `ld.lld` swap-in relinker for Lean 4.37.0 kernel verification.
#
# Resolves the Lean sysroot dynamically via `--sysroot`, `$LEAN_SYSROOT`, or
# `lean --print-prefix` (on `$PATH`), and resolves `CC`/`CXX`/`LD`/`AR` from the
# active toolchain or `$PATH` — zero hardcoded personal filesystem paths!
#
# Modes:
#   --mode shadow : `--wrap=<sym>` shadow-differential relink running both
#                   `__real_*` and the verified LeanQbe hook/runner.
#   --mode swap   : full swap-in relink (supports `--replace-obj member.o=new.o`
#                   on a scratch copy of `libleancpp.a` and/or `--wrap=`).
#   --mode smoke  : builds a swapped `leanchecker` in `/tmp` with `--wrap=`
#                   interposition on all 4 kernel C entrypoints and verifies
#                   live interception + `.olean` replay cleanly.
set -euo pipefail

MODE="smoke"
SYSROOT="${LEAN_SYSROOT:-}"
OUT_DIR=""
WRAP_SYMS="lean_add_decl,lean_kernel_check,lean_kernel_whnf,lean_kernel_is_def_eq"
WRAP_LK2B=0
NO_DEFAULT_SHIM=0
ELAN_LINK=""
KEEP_TMP=0
SMOKE_MODULE="Init.Prelude"
HOOK_SRCS=()
HOOK_OBJS=()
EXTRA_INCS=()
REPLACE_OBJS=()

usage() {
  cat <<'EOF'
Usage: build_swapped_toolchain.sh [OPTIONS]

Options:
  --mode <shadow|swap|smoke>  Build mode (default: smoke)
  --sysroot <dir>             Lean toolchain prefix (default: $LEAN_SYSROOT or `lean --print-prefix`)
  --out-dir <dir>             Output toolchain directory (default: fresh dir under ${TMPDIR:-/tmp})
  --wrap-syms <csv>           Comma-separated kernel symbols to wrap with ld.lld --wrap=
  --wrap-lk2b                 Also wrap LK-2b symbols (lean_level_eq, lean_expr_equal, lean_expr_eqv)
  --no-default-shim           Do not compile the built-in wrapper shim (use with --hook-src/--hook-obj)
  --hook-src <file.c>         Compile & link an additional hook C source (repeatable)
  --hook-obj <file.o>         Link an additional precompiled hook object (repeatable)
  --extra-inc <dir>           Add an include directory for compiling hook/shim sources (repeatable)
  --replace-obj <m.o=path.o>  Replace member `m.o` inside scratch copy of `libleancpp.a` (repeatable)
  --smoke-module <Mod>        Module to replay with swapped leanchecker in smoke mode (default: Init.Prelude)
  --elan-link <name>          Register output directory via `elan toolchain link <name>` (opt-in only)
  --keep                      Keep temporary output directory after smoke mode
  -h, --help                  Show this help
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --mode) MODE="$2"; shift 2 ;;
    --sysroot) SYSROOT="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --wrap-syms) WRAP_SYMS="$2"; shift 2 ;;
    --wrap-lk2b) WRAP_LK2B=1; shift ;;
    --no-default-shim) NO_DEFAULT_SHIM=1; shift ;;
    --hook-src) HOOK_SRCS+=("$2"); shift 2 ;;
    --hook-obj) HOOK_OBJS+=("$2"); shift 2 ;;
    --extra-inc) EXTRA_INCS+=("$2"); shift 2 ;;
    --replace-obj) REPLACE_OBJS+=("$2"); shift 2 ;;
    --smoke-module) SMOKE_MODULE="$2"; shift 2 ;;
    --elan-link) ELAN_LINK="$2"; shift 2 ;;
    --keep) KEEP_TMP=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
done

case "$MODE" in
  shadow|swap|smoke) ;;
  *) echo "ERROR: invalid --mode '$MODE' (expected shadow|swap|smoke)" >&2; exit 2 ;;
esac

# 1. Dynamic sysroot resolution (NEVER hardcode personal paths)
resolve_sysroot() {
  if [ -n "$SYSROOT" ]; then
    printf '%s\n' "$SYSROOT"
    return 0
  fi
  if command -v lean >/dev/null 2>&1; then
    lean --print-prefix
    return 0
  fi
  echo "ERROR: cannot resolve Lean sysroot; set LEAN_SYSROOT, pass --sysroot, or put 'lean' on PATH" >&2
  return 1
}

TC="$(resolve_sysroot)"
if [ ! -d "$TC/lib/lean" ] || [ ! -f "$TC/include/lean/lean.h" ]; then
  echo "ERROR: invalid Lean sysroot '$TC' (missing lib/lean or include/lean/lean.h)" >&2
  exit 1
fi

# 2. Dynamic toolchain binary resolution (CC / CXX / ld.lld / llvm-ar)
pick_tool() {
  local env_val="$1"
  local tc_cand="$2"
  shift 2
  if [ -n "$env_val" ]; then
    printf '%s\n' "$env_val"
    return 0
  fi
  if [ -n "$tc_cand" ] && [ -x "$tc_cand" ]; then
    printf '%s\n' "$tc_cand"
    return 0
  fi
  local cand
  for cand in "$@"; do
    if command -v "$cand" >/dev/null 2>&1; then
      command -v "$cand"
      return 0
    fi
  done
  return 1
}

# Prefer a working host C compiler on PATH that cleanly compiles upstream <lean/lean.h>
# (e.g. gcc/cc/clang whose stdatomic.h matches its C11 front-end), paired with ld.lld
# from $TC/bin or PATH via -B<dir> -fuse-ld=lld.
cc_can_compile_lean_h() {
  local c="$1"
  printf '#include <stddef.h>\n#include <stdint.h>\n#include <lean/lean.h>\nint main(void){return (int)sizeof(lean_object);}\n' \
    | "$c" -std=c11 -I"$TC/include" -x c - -c -o /dev/null >/dev/null 2>&1
}

LINK_CC=""
for cand in "${CC:-}" cc gcc clang "$TC/bin/clang"; do
  [ -z "$cand" ] && continue
  if [ -x "$cand" ]; then
    resolved="$cand"
  elif command -v "$cand" >/dev/null 2>&1; then
    resolved="$(command -v "$cand")"
  else
    continue
  fi
  if cc_can_compile_lean_h "$resolved"; then
    LINK_CC="$resolved"
    break
  fi
done
if [ -z "$LINK_CC" ]; then
  echo "ERROR: no working C11 compiler capable of compiling <lean/lean.h> found (set CC or install cc/gcc/clang on PATH)" >&2
  exit 1
fi

LINK_CXX="$(pick_tool "${CXX:-}" "$TC/bin/clang++" c++ g++ clang++)" || LINK_CXX=""

AR_BIN="$(pick_tool "${AR:-}" "$TC/bin/llvm-ar" llvm-ar ar)" || {
  echo "ERROR: no archiver found (set AR or install llvm-ar/ar on PATH)" >&2
  exit 1
}
LLD_BIN="$(pick_tool "${LD:-}" "$TC/bin/ld.lld" ld.lld)" || LLD_BIN=""

LINK_LD_FLAGS=()
if [ -n "$LLD_BIN" ]; then
  LLD_DIR="$(dirname "$LLD_BIN")"
  if printf 'int main(void){return 0;}\n' | "$LINK_CC" -x c - -B"$LLD_DIR" -fuse-ld=lld -o /dev/null >/dev/null 2>&1; then
    LINK_LD_FLAGS=("-B$LLD_DIR" "-fuse-ld=lld")
  fi
fi

# 3. Output directory & cleanup management (always under /tmp by default)
OWN_OUT=0
if [ -z "$OUT_DIR" ]; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-swapped-tc.XXXXXX")"
  OWN_OUT=1
else
  mkdir -p "$OUT_DIR"
fi
WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-relink-work.XXXXXX")"

cleanup() {
  rm -rf "$WORK_DIR"
  if [ "$MODE" = "smoke" ] && [ "$OWN_OUT" -eq 1 ] && [ "$KEEP_TMP" -eq 0 ]; then
    rm -rf "$OUT_DIR"
  fi
}
trap cleanup EXIT

# 4. Assemble symlinked toolchain mirror in $OUT_DIR
mkdir -p "$OUT_DIR/bin" "$OUT_DIR/lib/lean"
for top in include share; do
  if [ -e "$TC/$top" ] && [ ! -e "$OUT_DIR/$top" ]; then
    ln -s "$TC/$top" "$OUT_DIR/$top"
  fi
done
for f in "$TC/lib"/*; do
  base="$(basename "$f")"
  [ "$base" = "lean" ] && continue
  [ ! -e "$OUT_DIR/lib/$base" ] && ln -s "$f" "$OUT_DIR/lib/$base"
done
for f in "$TC/lib/lean"/*; do
  base="$(basename "$f")"
  [ ! -e "$OUT_DIR/lib/lean/$base" ] && ln -s "$f" "$OUT_DIR/lib/lean/$base"
done
for f in "$TC/bin"/*; do
  base="$(basename "$f")"
  [ "$base" = "leanchecker" ] && continue
  [ ! -e "$OUT_DIR/bin/$base" ] && ln -s "$f" "$OUT_DIR/bin/$base"
done

# 5. Prepare scratch copy of libleancpp.a (supports --replace-obj member.o=new.o)
LEANCPP_ARCHIVE="$TC/lib/lean/libleancpp.a"
if [ "${#REPLACE_OBJS[@]}" -gt 0 ]; then
  SCRATCH_CPP_A="$WORK_DIR/libleancpp.a"
  cp "$LEANCPP_ARCHIVE" "$SCRATCH_CPP_A"
  for spec in "${REPLACE_OBJS[@]}"; do
    member="${spec%%=*}"
    repl="${spec#*=}"
    if [ -z "$member" ] || [ ! -f "$repl" ]; then
      echo "ERROR: invalid --replace-obj '$spec' (expected member.o=/path/to/file.o)" >&2
      exit 2
    fi
    "$AR_BIN" d "$SCRATCH_CPP_A" "$member" 2>/dev/null || true
    "$AR_BIN" rcs "$SCRATCH_CPP_A" "$repl"
  done
  LEANCPP_ARCHIVE="$SCRATCH_CPP_A"
fi

# 6. Build --wrap= flag list
if [ "$WRAP_LK2B" -eq 1 ]; then
  WRAP_SYMS="${WRAP_SYMS},lean_level_eq,lean_expr_equal,lean_expr_eqv"
fi

WRAP_FLAGS=()
IFS=',' read -r -a WRAP_ARR <<< "$WRAP_SYMS"
for sym in "${WRAP_ARR[@]}"; do
  [ -n "$sym" ] && WRAP_FLAGS+=("-Wl,--wrap=${sym}")
done

# 7. Generate default shadow/swap/smoke interposition shim (if user did not supply all wrappers)
SHIM_C="$WORK_DIR/lk_kernel_shim.c"
cat > "$SHIM_C" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <lean/lean.h>

/* Exact Lean 4.37.0 kernel C ABI entrypoints (verified against Environment.lean). */
extern lean_object* __real_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
extern lean_object* __real_lean_kernel_check(
    lean_object* env, lean_object* lctx, lean_object* e);
extern lean_object* __real_lean_kernel_whnf(
    lean_object* env, lean_object* lctx, lean_object* e);
extern lean_object* __real_lean_kernel_is_def_eq(
    lean_object* env, lean_object* lctx, lean_object* a, lean_object* b);

/* Optional weak hook callback provided by linked verified C0/C99 hook objects.
 * Strictly read-only on `env` and `e`: writes `(rc, out_len)` into `out_rc` / `out_len`
 * and `out_buf`, NEVER mutating refcounts on upstream `lean_object*`s and NEVER returning
 * a `C0MultiHeap`-allocated `lean_object*` to upstream Lean. */
__attribute__((weak)) uint32_t lk_s1_upstream_whnf_hook(
    b_lean_obj_arg env, b_lean_obj_arg e,
    uint64_t* out_rc, uint8_t* out_buf, uint64_t out_cap, uint64_t* out_len);

static uint64_t g_lk_add_decl_cnt = 0;
static uint64_t g_lk_check_cnt = 0;
static uint64_t g_lk_whnf_cnt = 0;
static uint64_t g_lk_defeq_cnt = 0;
static uint64_t g_lk_hook_hit_cnt = 0;

lean_object* __wrap_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk) {
  g_lk_add_decl_cnt++;
  return __real_lean_add_decl(env, max_hb, max_rec_depth, decl, cancel_tk);
}

lean_object* __wrap_lean_kernel_check(
    lean_object* env, lean_object* lctx, lean_object* e) {
  g_lk_check_cnt++;
  return __real_lean_kernel_check(env, lctx, e);
}

lean_object* __wrap_lean_kernel_whnf(
    lean_object* env, lean_object* lctx, lean_object* e) {
  g_lk_whnf_cnt++;
  if (lk_s1_upstream_whnf_hook != NULL) {
    uint64_t rc = 0;
    uint64_t out_len = 0;
    uint8_t stack_out[64];
    if (lk_s1_upstream_whnf_hook(env, e, &rc, stack_out, sizeof(stack_out), &out_len) != 0u) {
      g_lk_hook_hit_cnt++;
    }
  }
  return __real_lean_kernel_whnf(env, lctx, e);
}

lean_object* __wrap_lean_kernel_is_def_eq(
    lean_object* env, lean_object* lctx, lean_object* a, lean_object* b) {
  g_lk_defeq_cnt++;
  return __real_lean_kernel_is_def_eq(env, lctx, a, b);
}

#ifdef LK_WRAP_LK2B
extern uint8_t __real_lean_level_eq(b_lean_obj_arg a, b_lean_obj_arg b);
extern uint8_t __real_lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b);
extern uint8_t __real_lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);
static uint64_t g_lk_lvl_eq_cnt = 0;
static uint64_t g_lk_expr_eq_cnt = 0;
static uint64_t g_lk_expr_eqv_cnt = 0;

uint8_t __wrap_lean_level_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
  g_lk_lvl_eq_cnt++;
  return __real_lean_level_eq(a, b);
}
uint8_t __wrap_lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b) {
  g_lk_expr_eq_cnt++;
  return __real_lean_expr_equal(a, b);
}
uint8_t __wrap_lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b) {
  g_lk_expr_eqv_cnt++;
  return __real_lean_expr_eqv(a, b);
}
#endif

__attribute__((destructor)) static void lk_swapped_tc_report(void) {
  const char* rep = getenv("LK_SWAP_REPORT");
  if (rep != NULL && rep[0] != '\0' && rep[0] != '0') {
#ifdef LK_WRAP_LK2B
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu hook_hits=%llu lvl_eq=%llu expr_eq=%llu expr_eqv=%llu\n",
      (unsigned long long)g_lk_add_decl_cnt,
      (unsigned long long)g_lk_check_cnt,
      (unsigned long long)g_lk_whnf_cnt,
      (unsigned long long)g_lk_defeq_cnt,
      (unsigned long long)g_lk_hook_hit_cnt,
      (unsigned long long)g_lk_lvl_eq_cnt,
      (unsigned long long)g_lk_expr_eq_cnt,
      (unsigned long long)g_lk_expr_eqv_cnt);
#else
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu hook_hits=%llu\n",
      (unsigned long long)g_lk_add_decl_cnt,
      (unsigned long long)g_lk_check_cnt,
      (unsigned long long)g_lk_whnf_cnt,
      (unsigned long long)g_lk_defeq_cnt,
      (unsigned long long)g_lk_hook_hit_cnt);
#endif
  }
}
EOF

# 8. Compile shim + optional hook sources
INC_FLAGS=("-I$TC/include")
for inc in "${EXTRA_INCS[@]}"; do
  INC_FLAGS+=("-I$inc")
done

OBJS=()
if [ "$NO_DEFAULT_SHIM" -eq 0 ]; then
  SHIM_DEFS=()
  [ "$WRAP_LK2B" -eq 1 ] && SHIM_DEFS+=("-DLK_WRAP_LK2B")
  "$LINK_CC" -std=c11 -O2 -Wall -Wextra -Werror "${SHIM_DEFS[@]}" "${INC_FLAGS[@]}" -c "$SHIM_C" -o "$WORK_DIR/lk_kernel_shim.o"
  OBJS+=("$WORK_DIR/lk_kernel_shim.o")
fi

idx=0
for src in "${HOOK_SRCS[@]}"; do
  if [ ! -f "$src" ]; then
    echo "ERROR: hook source not found: $src" >&2
    exit 1
  fi
  obj="$WORK_DIR/hook_${idx}.o"
  "$LINK_CC" -std=c99 -O2 -Wall -Wextra -Werror "${INC_FLAGS[@]}" -c "$src" -o "$obj"
  OBJS+=("$obj")
  idx=$((idx + 1))
done
for obj in "${HOOK_OBJS[@]}"; do
  if [ ! -f "$obj" ]; then
    echo "ERROR: hook object not found: $obj" >&2
    exit 1
  fi
  OBJS+=("$obj")
done

# 9. Relink swapped `leanchecker` via `ld.lld` (~1.5-3s!)
SWAPPED_LC="$OUT_DIR/bin/leanchecker"
t0_ns="$(date +%s%N)"
"$LINK_CC" -O2 "${LINK_LD_FLAGS[@]}" "${WRAP_FLAGS[@]}" \
  "${OBJS[@]}" \
  "$LEANCPP_ARCHIVE" \
  -L"$TC/lib/lean" -L"$TC/lib" \
  -Wl,--start-group \
    -lLeanChecker -lLake -lLean -lStd -lInit -lleanrt -lcadical \
    -lLeanExport -lLeanIR -lLeanc -linitialize_minimal \
  -Wl,--end-group \
  -Wl,-Bstatic -lc++ -lc++abi -lunwind -lgmp -luv -lssl -lcrypto -Wl,-Bdynamic \
  -lpthread -ldl -lrt -lm \
  -o "$SWAPPED_LC"
t1_ns="$(date +%s%N)"
elapsed_ms="$(( (t1_ns - t0_ns) / 1000000 ))"
echo "[build_swapped_toolchain] mode=${MODE} sysroot=${TC} relink_ms=${elapsed_ms} out=${SWAPPED_LC}"

# 10. Optional elan toolchain registration (explicit opt-in only)
if [ -n "$ELAN_LINK" ]; then
  if ! command -v elan >/dev/null 2>&1; then
    echo "ERROR: --elan-link requested but 'elan' is not on PATH" >&2
    exit 1
  fi
  elan toolchain link "$ELAN_LINK" "$OUT_DIR"
  echo "[build_swapped_toolchain] linked elan toolchain '${ELAN_LINK}' -> ${OUT_DIR}"
fi

# 11. Smoke verification (live replay of $SMOKE_MODULE through swapped leanchecker)
if [ "$MODE" = "smoke" ]; then
  SMOKE_ERR="$WORK_DIR/smoke.err"
  LEAN_PATH="$TC/lib/lean${LEAN_PATH:+:$LEAN_PATH}" \
    LK_SWAP_REPORT=1 \
    "$SWAPPED_LC" "$SMOKE_MODULE" 2>"$SMOKE_ERR"
  if ! grep -q "LK_SWAP_STATS add_decl=" "$SMOKE_ERR"; then
    echo "ERROR: swapped leanchecker did not emit LK_SWAP_STATS" >&2
    cat "$SMOKE_ERR" >&2
    exit 1
  fi
  ADD_DECLS="$(sed -n 's/.*add_decl=\([0-9]*\).*/\1/p' "$SMOKE_ERR" | tail -n 1)"
  if [ -z "$ADD_DECLS" ] || [ "$ADD_DECLS" -eq 0 ]; then
    echo "ERROR: expected add_decl > 0 during smoke replay of ${SMOKE_MODULE}, got '${ADD_DECLS}'" >&2
    cat "$SMOKE_ERR" >&2
    exit 1
  fi
  echo "[build_swapped_toolchain] smoke PASS (${SMOKE_MODULE}: $(cat "$SMOKE_ERR"))"
fi
