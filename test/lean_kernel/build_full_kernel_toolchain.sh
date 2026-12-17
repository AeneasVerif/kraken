#!/usr/bin/env bash
# Stage T3 Full Verified LeanQbe ELF64 Kernel relinker for Lean 4.38.0 `leanchecker`.
#
# Emits and links ALL FIVE LeanQbe-verified ELF64 `.o` objects directly into `leanchecker`
# via `ld.lld --wrap=` (zero `PrintC`, zero host `cc` on verified LeanKernel code!):
#   - `lk_rt_core_env.o`  (Layer 1 Runtime + Core + Env + LocalCtx + Quot + Layer 1b AccelHook)
#   - `lk_tc_engine.o`    (Layer 2 Cyclic Tarjan-SCC TypeChecker engine + Mode-V unfold_definition)
#   - `lk_add_decl_ind.o` (Layer 3a Inductive/Nested + Layer 3b AddDecl + FullKernel ABI)
#   - `lk_wp_hook.o`      (Strictly read-only ProofGate + EnvPinned + CoreVM)
#   - `jit_wp_emit.o`     (Mode-V Zero-SFI native JIT emitter)
#
# Modes:
#   --mode full-shadow : Runs BOTH our verified ELF64 full kernel (`lk_fk_add_decl`) AND
#                        upstream `lean_add_decl`, verifying exact verdict & ConstantInfo parity
#                        (`lk_fk_expr_equal`) and zero leaks (`rt->live_objs == 0`).
#   --mode full-swap   : Replaces upstream `lean_add_decl` + `type_checker` + Mode-V empty-lctx
#                        proof typechecker completely with our verified ELF64 full kernel!

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

MODE="full-swap"
SYSROOT="${LEAN_SYSROOT:-}"
OUT_DIR=""
KEEP_TMP=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --mode) MODE="$2"; shift 2 ;;
    --sysroot) SYSROOT="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --keep) KEEP_TMP=1; shift ;;
    -h|--help)
      echo "Usage: build_full_kernel_toolchain.sh --mode <full-shadow|full-swap> [--sysroot <dir>] [--out-dir <dir>]"
      exit 0
      ;;
    *) echo "ERROR: unknown argument: $1" >&2; exit 2 ;;
  esac
done

case "$MODE" in
  full-shadow|full-swap) ;;
  *) echo "ERROR: invalid --mode '$MODE' (expected full-shadow|full-swap)" >&2; exit 2 ;;
esac

# 1. Dynamic Lean toolchain resolution
if [ -z "$SYSROOT" ]; then
  if command -v lean >/dev/null 2>&1; then
    SYSROOT="$(cd "$REPO_ROOT" && lean --print-prefix)"
  elif command -v elan >/dev/null 2>&1; then
    LEAN_BIN="$(elan which lean || true)"
    if [ -n "$LEAN_BIN" ]; then
      SYSROOT="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)"
    fi
  fi
fi
if [ -z "$SYSROOT" ] || [ ! -d "$SYSROOT/lib/lean" ]; then
  echo "ERROR: could not resolve Lean toolchain sysroot" >&2
  exit 1
fi
TC="$(cd "$SYSROOT" && pwd)"

# 2. Dynamic compiler / linker resolution
pick_tool() {
  local override="$1"; shift
  if [ -n "$override" ]; then
    if [ -x "$override" ]; then printf '%s\n' "$override"; return 0; fi
    if command -v "$override" >/dev/null 2>&1; then command -v "$override"; return 0; fi
    return 1
  fi
  for cand in "$@"; do
    if [ -x "$cand" ]; then printf '%s\n' "$cand"; return 0; fi
    if command -v "$cand" >/dev/null 2>&1; then command -v "$cand"; return 0; fi
  done
  return 1
}

CC_BIN="$(pick_tool "${CC:-}" cc gcc clang)"
CXX_BIN="$(pick_tool "${CXX:-}" c++ g++ clang++)"
LLD_BIN="$(pick_tool "${LD:-}" "$TC/bin/ld.lld" ld.lld)" || LLD_BIN=""

LINK_LD_FLAGS=()
if [ -n "$LLD_BIN" ]; then
  if "$CC_BIN" -fuse-ld="$LLD_BIN" -Wl,--version >/dev/null 2>&1; then
    LINK_LD_FLAGS+=("-fuse-ld=${LLD_BIN}")
  elif "$CC_BIN" -B"$(dirname "$LLD_BIN")" -fuse-ld=lld -Wl,--version >/dev/null 2>&1; then
    LINK_LD_FLAGS+=("-B$(dirname "$LLD_BIN")" "-fuse-ld=lld")
  fi
elif "$CC_BIN" -fuse-ld=lld -Wl,--version >/dev/null 2>&1; then
  LINK_LD_FLAGS+=("-fuse-ld=lld")
fi

# 3. Output directory + sysroot overlay
if [ -z "$OUT_DIR" ]; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/lk_fk_tc.XXXXXX")"
else
  mkdir -p "$OUT_DIR"
  OUT_DIR="$(cd "$OUT_DIR" && pwd)"
fi
WORK_DIR="$OUT_DIR/.work"
[ -L "$OUT_DIR/lake" ] && rm -f "$OUT_DIR/lake"
mkdir -p "$OUT_DIR/bin" "$OUT_DIR/lake" "$WORK_DIR"

for entry in "$TC"/*; do
  base="$(basename "$entry")"
  [ "$base" = "bin" ] && continue
  [ "$base" = "lake" ] && continue
  [ "$base" = ".work" ] && continue
  if [ ! -e "$OUT_DIR/$base" ]; then
    ln -s "$entry" "$OUT_DIR/$base"
  fi
done
for entry in "$TC"/bin/*; do
  base="$(basename "$entry")"
  [ "$base" = "leanchecker" ] && continue
  [ "$base" = "lean" ] && continue
  if [ "$base" = "lake" ]; then
    rm -f "$OUT_DIR/bin/lake"
    cp -L "$entry" "$OUT_DIR/bin/lake"
    chmod +x "$OUT_DIR/bin/lake"
    continue
  fi
  ln -sf "$entry" "$OUT_DIR/bin/$base"
done

# 4. Reuse Stage T2 trusted EnvPinned DAG + lk_wp_hook.o + jit_wp_emit.o from build_swapped_toolchain.sh
HOST_ARCH="$(uname -m)"
case "$HOST_ARCH" in
  x86_64|amd64)
    FK_EMIT_IMPORT="LeanQbeTest.T.Lk3cFullKernelX64Emit"
    FK_EMIT_FN="LeanQbeTest.T.Lk3cFullKernelX64Emit.emitX64FullKernelObjs"
    FK_EMIT_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbeTest/T/Lk3cFullKernelX64Emit.olean"
    ;;
  aarch64|arm64)
    FK_EMIT_IMPORT="LeanQbeTest.T.Lk3cFullKernelArm64Emit"
    FK_EMIT_FN="LeanQbeTest.T.Lk3cFullKernelArm64Emit.emitArm64FullKernelObjs"
    FK_EMIT_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbeTest/T/Lk3cFullKernelArm64Emit.olean"
    ;;
  *)
    echo "ERROR: unsupported host architecture '$HOST_ARCH'" >&2
    exit 1
    ;;
esac

if [ ! -f "$FK_EMIT_OLEAN" ]; then
  echo "ERROR: missing $FK_EMIT_OLEAN; build $FK_EMIT_IMPORT first" >&2
  exit 1
fi

# Generate lk_wp_hook.o, jit_wp_emit.o, lk_trusted_pins.o & headers via existing swap builder
HOOK_STAGE_DIR="$WORK_DIR/hook_stage"
bash "$SCRIPT_DIR/build_swapped_toolchain.sh" \
  --mode swap --sysroot "$TC" --out-dir "$HOOK_STAGE_DIR" >/dev/null
cp "$HOOK_STAGE_DIR/.work/lk_wp_hook.o" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/jit_wp_emit.o" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/lk_trusted_pins.o" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/lk_replay_main.o" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/c0_growable_alloc.h" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/lk_accel_hook.h" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/lk_proof_gate.h" "$WORK_DIR/"
cp "$HOOK_STAGE_DIR/.work/lk_hook_abi.h" "$WORK_DIR/"
rm -rf "$HOOK_STAGE_DIR"

# 5. Emit all 3 verified full-kernel ELF64 `.o` objects directly from kernel-verified cert.code!
(
  cd "$REPO_ROOT"
  {
    printf 'import %s\n' "$FK_EMIT_IMPORT"
    printf '#eval show IO Unit from do\n'
    printf '  let some dir ← IO.getEnv "LK_FK_EMIT_DIR" | throw (IO.userError "missing LK_FK_EMIT_DIR")\n'
    printf '  let _ ← %s dir\n' "$FK_EMIT_FN"
  } | LK_FK_EMIT_DIR="$WORK_DIR" lake env lean --stdin
)

# 6. Compile thin C++17 Stage T3 shim (zero PrintC, zero C compilation of kernel code!)
INC_FLAGS=("-I$TC/include" "-I$WORK_DIR" "-I$REPO_ROOT/LeanQbe/T/Runtime")
SHIM_DEFS=()
[ "$MODE" = "full-shadow" ] && SHIM_DEFS+=("-DLK_MODE_FULL_SHADOW")

"$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
  "${SHIM_DEFS[@]}" "${INC_FLAGS[@]}" -I"$SCRIPT_DIR" \
  -c "$SCRIPT_DIR/lk_full_kernel_shim.cpp" -o "$WORK_DIR/lk_full_kernel_shim.o"

BRIDGE_OBJS=()
if [ "$HOST_ARCH" = "x86_64" ] || [ "$HOST_ARCH" = "amd64" ]; then
  "$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
    -I"$TC/include" -I"$SCRIPT_DIR" \
    -c "$SCRIPT_DIR/lk_phoas_jit_bridge.cpp" -o "$WORK_DIR/lk_phoas_jit_bridge.o"
  BRIDGE_OBJS+=("$WORK_DIR/lk_phoas_jit_bridge.o")
fi

"$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror \
  -I"$TC/include" \
  -c "$SCRIPT_DIR/lk_lean_main.cpp" -o "$WORK_DIR/lk_lean_main.o"

cat > "$WORK_DIR/lk_lean_entry.c" <<'EOF'
extern int lean_main(int, char**);
int main(int argc, char** argv) { return lean_main(argc, argv); }
EOF
"$CC_BIN" -O2 -c "$WORK_DIR/lk_lean_entry.c" -o "$WORK_DIR/lk_lean_entry.o"

# 7. Redefine the 7 C-ABI kernel entrypoints inside a local copy of `libleancpp.a` to `__real_*`
#    and export strong `.dynsym` aliases `lean_* -> __wrap_lean_*`, so BOTH static calls inside
#    `bin/lean`/`leanchecker` AND dynamic calls from `dlopen`'d plugin `.so`s (such as
#    `libleanqbe_phoas_jit.so` or `LeanQbeFrameCalc*.so`) route 100% through our verified ELF64
#    kernel (`fk_up_tc_calls == 0`) instead of hitting unwrapped `.dynsym` symbols!
C_WRAP_SYMS=(
  "lean_add_decl"
  "lean_add_decl_without_checking"
  "lean_elab_add_decl"
  "lean_elab_add_decl_without_checking"
  "lean_kernel_check"
  "lean_kernel_whnf"
  "lean_kernel_is_def_eq"
)
OBJCOPY_BIN="$(pick_tool "${OBJCOPY:-}" "$TC/bin/llvm-objcopy" llvm-objcopy objcopy)"
REDEF_FLAGS=()
for sym in "${C_WRAP_SYMS[@]}"; do
  REDEF_FLAGS+=("--redefine-sym" "${sym}=__real_${sym}")
done
cp "$TC/lib/lean/libleancpp.a" "$WORK_DIR/libleancpp_wrapped.a"
"$OBJCOPY_BIN" "${REDEF_FLAGS[@]}" "$WORK_DIR/libleancpp_wrapped.a"

cat > "$WORK_DIR/lk_dynsym_aliases.c" <<'EOF'
#include <stddef.h>
#include <lean/lean.h>
#define LK_ALIAS(ret, name, params, args) \
  extern ret __wrap_##name params; \
  __attribute__((visibility("default"))) ret name params { return __wrap_##name args; }
LK_ALIAS(lean_object*, lean_add_decl,
  (lean_object* a, size_t b, size_t c, b_lean_obj_arg d, b_lean_obj_arg e), (a, b, c, d, e))
LK_ALIAS(lean_object*, lean_add_decl_without_checking,
  (lean_object* a, b_lean_obj_arg b), (a, b))
LK_ALIAS(lean_object*, lean_elab_add_decl,
  (lean_object* a, size_t b, size_t c, b_lean_obj_arg d, b_lean_obj_arg e), (a, b, c, d, e))
LK_ALIAS(lean_object*, lean_elab_add_decl_without_checking,
  (lean_object* a, b_lean_obj_arg b), (a, b))
LK_ALIAS(lean_object*, lean_kernel_check,
  (lean_object* a, lean_object* b, lean_object* c), (a, b, c))
LK_ALIAS(lean_object*, lean_kernel_whnf,
  (lean_object* a, lean_object* b, lean_object* c), (a, b, c))
LK_ALIAS(lean_object*, lean_kernel_is_def_eq,
  (lean_object* a, lean_object* b, lean_object* c, lean_object* d), (a, b, c, d))
EOF
"$CC_BIN" -O2 -I"$TC/include" -c "$WORK_DIR/lk_dynsym_aliases.c" -o "$WORK_DIR/lk_dynsym_aliases.o"

WRAP_SYMS=(
  "_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb"
  "_ZN4lean12type_checker16whnf_core_cachedERKNS_4exprEbbb"
  "_ZN4lean12type_checker4whnfERKNS_4exprE"
  "_ZN4lean12type_checker9is_def_eqERKNS_4exprES3_"
  "_ZN4lean12type_checker10infer_typeERKNS_4exprE"
  "_ZN4lean12type_checker5checkERKNS_4exprERKNS_8list_refINS_4nameEEE"
  "_ZN4lean12type_checker32check_ignore_undefined_universesERKNS_4exprE"
  "_ZN4lean12type_checkerC1ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE"
  "_ZN4lean12type_checkerC2ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE"
)
WRAP_FLAGS=()
for sym in "${WRAP_SYMS[@]}"; do
  WRAP_FLAGS+=("-Wl,--wrap=${sym}")
done

SWAPPED_LC="$OUT_DIR/bin/leanchecker"
t0_ns="$(date +%s%N)"
"$CC_BIN" -O2 "${LINK_LD_FLAGS[@]}" "${WRAP_FLAGS[@]}" \
  "$WORK_DIR/lk_replay_main.o" \
  "$WORK_DIR/lk_dynsym_aliases.o" \
  "$WORK_DIR/lk_full_kernel_shim.o" \
  "${BRIDGE_OBJS[@]}" \
  "$WORK_DIR/lk_add_decl_ind.o" \
  "$WORK_DIR/lk_tc_engine.o" \
  "$WORK_DIR/lk_rt_core_env.o" \
  "$WORK_DIR/lk_wp_hook.o" \
  "$WORK_DIR/jit_wp_emit.o" \
  "$WORK_DIR/lk_trusted_pins.o" \
  "$WORK_DIR/libleancpp_wrapped.a" \
  -L"$TC/lib/lean" -L"$TC/lib" \
  -Wl,--start-group \
    -lLake -lLean -lStd -lInit -lleanrt -lcadical \
    -lLeanExport -lLeanIR -lLeanc -linitialize_minimal \
  -Wl,--end-group \
  -Wl,-Bstatic -lc++ -lc++abi -lunwind -lgmp -luv -lssl -lcrypto -Wl,-Bdynamic \
  -lpthread -ldl -lrt -lm \
  -o "$SWAPPED_LC"
t1_ns="$(date +%s%N)"
elapsed_ms="$(( (t1_ns - t0_ns) / 1000000 ))"

# 8. Relink `bin/lean` via `ld.lld -rdynamic --wrap=` so ALL elaboration/compilation kernel calls
#    and dynamically loaded plugin `.so`s run directly against our 5 verified ELF64 `.o` objects!
SWAPPED_LEAN="$OUT_DIR/bin/lean"
t2_ns="$(date +%s%N)"
"$CC_BIN" -O2 -rdynamic "${LINK_LD_FLAGS[@]}" "${WRAP_FLAGS[@]}" \
  "$WORK_DIR/lk_lean_entry.o" \
  "$WORK_DIR/lk_lean_main.o" \
  "$WORK_DIR/lk_dynsym_aliases.o" \
  "$WORK_DIR/lk_full_kernel_shim.o" \
  "${BRIDGE_OBJS[@]}" \
  "$WORK_DIR/lk_add_decl_ind.o" \
  "$WORK_DIR/lk_tc_engine.o" \
  "$WORK_DIR/lk_rt_core_env.o" \
  "$WORK_DIR/lk_wp_hook.o" \
  "$WORK_DIR/jit_wp_emit.o" \
  "$WORK_DIR/lk_trusted_pins.o" \
  -Wl,--whole-archive \
    "$WORK_DIR/libleancpp_wrapped.a" \
    "$TC/lib/lean/libLean.a" \
    "$TC/lib/lean/libStd.a" \
    "$TC/lib/lean/libInit.a" \
    "$TC/lib/lean/libleanrt.a" \
    "$TC/lib/lean/libcadical.a" \
  -Wl,--no-whole-archive \
  -L"$TC/lib/lean" -L"$TC/lib" \
  -Wl,-Bstatic -lc++ -lc++abi -lunwind -lgmp -luv -lssl -lcrypto -Wl,-Bdynamic \
  -lpthread -ldl -lrt -lm \
  -o "$SWAPPED_LEAN"
t3_ns="$(date +%s%N)"
lean_ms="$(( (t3_ns - t2_ns) / 1000000 ))"
printf '[build_full_kernel_toolchain] mode=%s sysroot=%s relink_ms=%s lean_ms=%s out=%s lean=%s\n' \
  "$MODE" "$TC" "$elapsed_ms" "$lean_ms" "$SWAPPED_LC" "$SWAPPED_LEAN"
