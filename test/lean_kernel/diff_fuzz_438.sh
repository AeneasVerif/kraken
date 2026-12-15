#!/usr/bin/env bash
# Wave 4f-D — Grammar-Guided & Mutation-Based Differential Fuzzer against Live Upstream Lean 4.38.0
#
# Links our verified LeanQbe ELF64 full-kernel objects (`lk_rt_core_env.o`, `lk_tc_engine.o`,
# `lk_add_decl_ind.o` — zero PrintC, zero host-cc on verified kernel code!) directly side-by-side
# against live upstream Lean 4.38.0 `libleanshared.so`, and also runs a sharded multi-module
# `Init.*` / `Std.*` shadow & full-swap replay sweep via `build_full_kernel_toolchain.sh`.
#
# Usage:
#   bash test/lean_kernel/diff_fuzz_438.sh [--seed 0x4380F022] [--out-dir <dir>] [--skip-stdlib] [--only-stdlib] [--keep]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

SEED="0x4380F022"
SYSROOT="${LEAN_SYSROOT:-}"
OUT_DIR=""
SKIP_STDLIB=0
ONLY_STDLIB=0
KEEP_TMP=0
JSON_OUT=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --seed) SEED="$2"; shift 2 ;;
    --sysroot) SYSROOT="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --json) JSON_OUT="$2"; shift 2 ;;
    --skip-stdlib) SKIP_STDLIB=1; shift ;;
    --only-stdlib) ONLY_STDLIB=1; shift ;;
    --keep) KEEP_TMP=1; shift ;;
    -h|--help)
      echo "Usage: diff_fuzz_438.sh [--seed <u64>] [--sysroot <dir>] [--out-dir <dir>] [--json <path>] [--skip-stdlib] [--only-stdlib] [--keep]"
      exit 0
      ;;
    *) echo "ERROR: unknown argument: $1" >&2; exit 2 ;;
  esac
done

# 1. Resolve Lean 4.38.0 toolchain sysroot
if [ -z "$SYSROOT" ]; then
  if command -v lean >/dev/null 2>&1; then
    SYSROOT="$(cd "$REPO_ROOT" && lean --print-prefix)"
  elif command -v elan >/dev/null 2>&1; then
    LEAN_BIN="$(cd "$REPO_ROOT" && elan which lean || true)"
    if [ -n "$LEAN_BIN" ]; then
      SYSROOT="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)"
    fi
  fi
fi
if [ -z "$SYSROOT" ] || [ ! -f "$SYSROOT/lib/lean/libleanshared.so" ]; then
  echo "ERROR: could not resolve Lean 4.38.0 sysroot with libleanshared.so (got '$SYSROOT')" >&2
  exit 1
fi
TC="$(cd "$SYSROOT" && pwd)"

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

CXX_BIN="$(pick_tool "${CXX:-}" c++ g++ clang++)"

CREATED_TMP=0
if [ -z "$OUT_DIR" ]; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/lk_diff_fuzz_438.XXXXXX")"
  CREATED_TMP=1
else
  mkdir -p "$OUT_DIR"
  OUT_DIR="$(cd "$OUT_DIR" && pwd)"
fi

cleanup() {
  if [ "$CREATED_TMP" -eq 1 ] && [ "$KEEP_TMP" -eq 0 ]; then
    rm -rf "$OUT_DIR"
  fi
}
trap cleanup EXIT

OBJS_DIR="$OUT_DIR/fk_objs"
mkdir -p "$OBJS_DIR"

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
  echo "ERROR: missing $FK_EMIT_OLEAN; build $FK_EMIT_IMPORT first via scripts/build_bounded.sh" >&2
  exit 1
fi

FUZZ_RC=0
STDLIB_RC=0

# ---- Suites 1-4: Direct ELF64 vs live libleanshared.so C++17 Differential Fuzzer ----
if [ "$ONLY_STDLIB" -eq 0 ]; then
  if [ ! -f "$OBJS_DIR/lk_rt_core_env.o" ] || [ ! -f "$OBJS_DIR/lk_tc_engine.o" ] || \
     [ ! -f "$OBJS_DIR/lk_add_decl_ind.o" ] || [ ! -f "$OBJS_DIR/lk_full_kernel_abi.h" ]; then
    echo "[diff_fuzz_438] Emitting verified ELF64 full-kernel objects into $OBJS_DIR..."
    (
      cd "$REPO_ROOT"
      {
        printf 'import %s\n' "$FK_EMIT_IMPORT"
        printf '#eval show IO Unit from do\n'
        printf '  let some dir ← IO.getEnv "LK_FK_EMIT_DIR" | throw (IO.userError "missing LK_FK_EMIT_DIR")\n'
        printf '  let _ ← %s dir\n' "$FK_EMIT_FN"
      } | LK_FK_EMIT_DIR="$OBJS_DIR" lake env lean --stdin >/dev/null
    )
  fi

  FUZZ_BIN="$OUT_DIR/lk_diff_fuzz_438"
  echo "[diff_fuzz_438] Compiling & linking lk_diff_fuzz_438 against verified ELF64 .o + live libleanshared.so..."
  "$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
    -I"$TC/include" -I"$OBJS_DIR" \
    "$SCRIPT_DIR/diff_fuzz_438_main.cpp" \
    "$SCRIPT_DIR/diff_fuzz_438_levels.cpp" \
    "$SCRIPT_DIR/diff_fuzz_438_tc.cpp" \
    "$SCRIPT_DIR/diff_fuzz_438_ind.cpp" \
    "$SCRIPT_DIR/diff_fuzz_438_mut.cpp" \
    "$OBJS_DIR/lk_add_decl_ind.o" \
    "$OBJS_DIR/lk_tc_engine.o" \
    "$OBJS_DIR/lk_rt_core_env.o" \
    -L"$TC/lib/lean" -Wl,-rpath,"$TC/lib/lean" \
    -lleanshared -lInit_shared -lpthread -ldl -lm \
    -o "$FUZZ_BIN"

  JSON_ARGS=()
  if [ -n "$JSON_OUT" ]; then
    JSON_ARGS=(--json "$JSON_OUT")
  fi
  set +e
  "$FUZZ_BIN" --sysroot "$TC" --seed "$SEED" "${JSON_ARGS[@]}"
  FUZZ_RC=$?
  set -e
fi

# ---- Suite 5: Bonus Sharded Multi-Module Shadow & Full-Swap Replay Check (`Init.*`, `Std.*`) ----
if [ "$SKIP_STDLIB" -eq 0 ]; then
  echo ""
  echo "=== Suite 5: Sharded Multi-Module Stdlib Replay Check (Init.* & Std.*, full-shadow + full-swap) ==="
  SHADOW_TC="$OUT_DIR/tc_full_shadow"
  SWAP_TC="$OUT_DIR/tc_full_swap"
  if [ ! -x "$SHADOW_TC/bin/leanchecker" ]; then
    bash "$SCRIPT_DIR/build_full_kernel_toolchain.sh" --mode full-shadow --sysroot "$TC" --out-dir "$SHADOW_TC"
  fi
  if [ ! -x "$SWAP_TC/bin/leanchecker" ]; then
    bash "$SCRIPT_DIR/build_full_kernel_toolchain.sh" --mode full-swap --sysroot "$TC" --out-dir "$SWAP_TC"
  fi

  STDLIB_MODS=(
    "Init.Data.Int.Basic"
    "Init.Data.Int.Gcd"
    "Init.Data.Int.Lemmas"
    "Init.Data.Array.Basic"
    "Init.Data.Array.Lemmas"
    "Init.Data.ByteArray.Basic"
    "Init.Data.Fin.Basic"
    "Init.Data.Fin.Lemmas"
    "Init.Data.BitVec.Lemmas"
    "Init.Data.String.Basic"
    "Init.Data.String.Decode"
    "Std.Data.DHashMap.Basic"
    "Std.Data.DHashMap.Lemmas"
    "Std.Data.DTreeMap.Basic"
    "Std.Data.ExtHashMap.Basic"
    "Std.Data.HashSet.Basic"
  )

  tot_mods=0
  tot_decls=0
  tot_cinfos=0
  tot_leaks=0
  tot_up_tc=0
  tot_mod_fails=0

  parse_kv() {
    local line="$1" key="$2"
    printf '%s\n' "$line" | sed -n "s/.*${key}=\([0-9][0-9]*\).*/\1/p" | tail -n 1
  }

  for mod in "${STDLIB_MODS[@]}"; do
    tot_mods=$((tot_mods + 1))
    t0_ms="$(date +%s%3N)"
    set +e
    sh_err="$(LEAN_PATH="$TC/lib/lean" LK_SWAP_REPORT=1 LK_STRICT_EX_TAG=1 \
      "$SHADOW_TC/bin/leanchecker" "$mod" 2>&1 >/dev/null)"
    sh_rc=$?
    t1_ms="$(date +%s%3N)"
    sw_err="$(LEAN_PATH="$TC/lib/lean" LK_SWAP_REPORT=1 LK_STRICT_EX_TAG=1 \
      "$SWAP_TC/bin/leanchecker" "$mod" 2>&1 >/dev/null)"
    sw_rc=$?
    t2_ms="$(date +%s%3N)"
    set -e

    sh_stats="$(printf '%s\n' "$sh_err" | grep 'LK_SWAP_STATS' | tail -n 1 || true)"
    sw_stats="$(printf '%s\n' "$sw_err" | grep 'LK_SWAP_STATS' | tail -n 1 || true)"

    sh_decls="$(parse_kv "$sh_stats" fk_add_decl)"; sh_decls="${sh_decls:-0}"
    sh_cinfos="$(parse_kv "$sh_stats" fk_cinfo_checked)"; sh_cinfos="${sh_cinfos:-0}"
    sh_leaks="$(parse_kv "$sh_stats" fk_live_leaks)"; sh_leaks="${sh_leaks:-0}"

    sw_decls="$(parse_kv "$sw_stats" fk_add_decl)"; sw_decls="${sw_decls:-0}"
    sw_leaks="$(parse_kv "$sw_stats" fk_live_leaks)"; sw_leaks="${sw_leaks:-0}"
    sw_up_tc="$(parse_kv "$sw_stats" fk_up_tc_calls)"; sw_up_tc="${sw_up_tc:-0}"

    sh_ms=$((t1_ms - t0_ms))
    sw_ms=$((t2_ms - t1_ms))

    mod_ok=1
    if [ "$sh_rc" -ne 0 ] || [ "$sw_rc" -ne 0 ] || [ "$sh_leaks" -ne 0 ] || \
       [ "$sw_leaks" -ne 0 ] || [ "$sw_up_tc" -ne 0 ] || [ "$sh_decls" -ne "$sw_decls" ]; then
      mod_ok=0
      tot_mod_fails=$((tot_mod_fails + 1))
      STDLIB_RC=1
    fi
    tot_decls=$((tot_decls + sw_decls))
    tot_cinfos=$((tot_cinfos + sh_cinfos))
    tot_leaks=$((tot_leaks + sh_leaks + sw_leaks))
    tot_up_tc=$((tot_up_tc + sw_up_tc))

    status_lbl="PASS"
    [ "$mod_ok" -eq 0 ] && status_lbl="FAIL"
    printf "  %-28s %-4s decls=%4d cinfos=%4d shadow=%4dms swap=%4dms up_tc=%d leaks=%d\n" \
      "$mod" "$status_lbl" "$sw_decls" "$sh_cinfos" "$sh_ms" "$sw_ms" "$sw_up_tc" "$((sh_leaks + sw_leaks))"
    if [ "$mod_ok" -eq 0 ]; then
      printf "    shadow rc=%d stderr: %s\n" "$sh_rc" "$(printf '%s' "$sh_err" | tail -n 5)" >&2
      printf "    swap   rc=%d stderr: %s\n" "$sw_rc" "$(printf '%s' "$sw_err" | tail -n 5)" >&2
    fi
  done
  echo "--------------------------------------------------------------------------"
  echo "STDLIB REPLAY: mods=${tot_mods} fails=${tot_mod_fails} decls=${tot_decls} cinfos=${tot_cinfos} up_tc=${tot_up_tc} leaks=${tot_leaks}"
fi

if [ "$FUZZ_RC" -ne 0 ] || [ "$STDLIB_RC" -ne 0 ]; then
  echo "[diff_fuzz_438] COMPLETED WITH MISMATCHES/FAILURES (fuzz_rc=${FUZZ_RC} stdlib_rc=${STDLIB_RC})" >&2
  exit 1
fi
echo "[diff_fuzz_438] ALL SUITES PASSED (0 mismatches, 0 leaks)"
exit 0
