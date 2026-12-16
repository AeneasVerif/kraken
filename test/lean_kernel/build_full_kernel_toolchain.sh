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
mkdir -p "$OUT_DIR/bin" "$WORK_DIR"

for entry in "$TC"/*; do
  base="$(basename "$entry")"
  [ "$base" = "bin" ] && continue
  [ "$base" = ".work" ] && continue
  if [ ! -e "$OUT_DIR/$base" ]; then
    ln -s "$entry" "$OUT_DIR/$base"
  fi
done
for entry in "$TC"/bin/*; do
  base="$(basename "$entry")"
  [ "$base" = "leanchecker" ] && continue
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
  "${SHIM_DEFS[@]}" "${INC_FLAGS[@]}" \
  -c "$SCRIPT_DIR/lk_full_kernel_shim.cpp" -o "$WORK_DIR/lk_full_kernel_shim.o"

# 7. Relink `leanchecker` via `ld.lld --wrap=` across ALL kernel & type_checker entrypoints!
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
  "lean_add_decl"
  "lean_add_decl_without_checking"
  "lean_elab_add_decl"
  "lean_elab_add_decl_without_checking"
  "lean_kernel_check"
  "lean_kernel_whnf"
  "lean_kernel_is_def_eq"
)
WRAP_FLAGS=()
for sym in "${WRAP_SYMS[@]}"; do
  WRAP_FLAGS+=("-Wl,--wrap=${sym}")
done

SWAPPED_LC="$OUT_DIR/bin/leanchecker"
t0_ns="$(date +%s%N)"
"$CC_BIN" -O2 "${LINK_LD_FLAGS[@]}" "${WRAP_FLAGS[@]}" \
  "$WORK_DIR/lk_replay_main.o" \
  "$WORK_DIR/lk_full_kernel_shim.o" \
  "$WORK_DIR/lk_add_decl_ind.o" \
  "$WORK_DIR/lk_tc_engine.o" \
  "$WORK_DIR/lk_rt_core_env.o" \
  "$WORK_DIR/lk_wp_hook.o" \
  "$WORK_DIR/jit_wp_emit.o" \
  "$WORK_DIR/lk_trusted_pins.o" \
  "$TC/lib/lean/libleancpp.a" \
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
echo "[build_full_kernel_toolchain] mode=${MODE} sysroot=${TC} relink_ms=${elapsed_ms} out=${SWAPPED_LC}"
