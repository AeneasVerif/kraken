#!/usr/bin/env bash
# Portable ld.lld swap-in relinker for Lean 4.37.0 kernel verification.
#
# Resolves Lean sysroot (`LEAN_SYSROOT` or `lean --print-prefix`) and toolchain binaries dynamically
# (zero hardcoded personal paths). Produces an isolated shadow/swapped toolchain copy where
# `bin/leanchecker` is statically relinked with `ld.lld --wrap=_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb`
# (plus kernel stats wrappers), linking the verified LeanQbe-emitted ELF64 objects
# (`lk_wp_hook.o` for 71-fn `lkWpHookUnit` + `jit_wp_emit.o` for `jitWp{X64,A64}EmitUnit`)
# and trusted `EnvPinned` DAG snapshot (`-fno-strict-aliasing`).
#
# Modes:
#   --mode shadow : Differential shadow-check: runs BOTH verified hook (Stage T1 CoreVM for
#                   `runSafeLqb0`, Stage T2 Mode-V Zero-SFI JIT for `runSafeLqb0Wp`) and
#                   `__real_whnf_core`, verifying exact structural equality (`lk_ro_expr_eq`) +
#                   `is_def_eq`, aborting on mismatch.
#   --mode swap   : Fast swap-in: short-circuits `__real_whnf_core` whenever `lk_hook_eval_ro`
#                   (Stage T1) or proof-gated Mode-V Zero-SFI JIT (Stage T2) succeeds, constructing
#                   `Res.ok (Prod.mk rc outBuf)`.
#   --mode smoke  : Builds `--mode swap` in a temporary directory and runs live kernel replay on
#                   `--smoke-module` (`Init.Prelude`), a live Stage T1 `runSafeLqb0` trigger check
#                   (`hook_hits > 0`), and a live Stage T2 `runSafeLqb0Wp` Mode-V JIT check
#                   (`wp_jit_hits > 0`).

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

MODE="smoke"
SYSROOT="${LEAN_SYSROOT:-}"
OUT_DIR=""
WRAP_SYMS="_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb,lean_add_decl,lean_kernel_check,lean_kernel_whnf,lean_kernel_is_def_eq"
WRAP_LK2B=0
NO_DEFAULT_SHIM=0
KEEP_TMP=0
SMOKE_MODULE="Init.Prelude"
ELAN_LINK=""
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
  --no-default-shim           Do not compile the built-in C/C++ wrapper & hook (use --hook-src/--hook-obj)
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

while [ "$#" -gt 0 ]; do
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
    *) echo "ERROR: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done

case "$MODE" in
  shadow|swap|smoke) ;;
  full-shadow|full-swap)
    FK_ARGS=(--mode "$MODE")
    [ -n "$SYSROOT" ] && FK_ARGS+=(--sysroot "$SYSROOT")
    [ -n "$OUT_DIR" ] && FK_ARGS+=(--out-dir "$OUT_DIR")
    [ "$KEEP_TMP" -eq 1 ] && FK_ARGS+=(--keep)
    exec bash "$SCRIPT_DIR/build_full_kernel_toolchain.sh" "${FK_ARGS[@]}"
    ;;
  *) echo "ERROR: invalid --mode '$MODE' (expected shadow|swap|smoke|full-shadow|full-swap)" >&2; exit 2 ;;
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
  echo "ERROR: could not resolve Lean toolchain sysroot (set LEAN_SYSROOT or pass --sysroot)" >&2
  exit 1
fi
TC="$(cd "$SYSROOT" && pwd)"

# 2. Dynamic toolchain binary resolution (CC / CXX / ld.lld / llvm-ar)
pick_tool() {
  local override="$1"
  shift
  if [ -n "$override" ]; then
    if [ -x "$override" ]; then
      printf '%s\n' "$override"
      return 0
    fi
    if command -v "$override" >/dev/null 2>&1; then
      command -v "$override"
      return 0
    fi
    return 1
  fi
  for cand in "$@"; do
    if [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
    if command -v "$cand" >/dev/null 2>&1; then
      command -v "$cand"
      return 0
    fi
  done
  return 1
}

CC_BIN="$(pick_tool "${CC:-}" cc gcc clang)" || {
  echo "ERROR: no C compiler found (checked CC, cc, gcc, clang)" >&2
  exit 1
}
CXX_BIN="$(pick_tool "${CXX:-}" c++ g++ clang++)" || {
  echo "ERROR: no C++ compiler found (checked CXX, c++, g++, clang++)" >&2
  exit 1
}
LLD_BIN="$(pick_tool "${LD:-}" "$TC/bin/ld.lld" ld.lld)" || LLD_BIN=""
AR_BIN="$(pick_tool "${AR:-}" "$TC/bin/llvm-ar" llvm-ar ar)" || {
  echo "ERROR: no archive tool found (checked AR, llvm-ar, ar)" >&2
  exit 1
}

LINK_CC="$CC_BIN"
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

# 3. Output directory allocation
OWN_OUT=0
if [ -z "$OUT_DIR" ]; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/lk_swapped_tc.XXXXXX")"
  OWN_OUT=1
else
  mkdir -p "$OUT_DIR"
  OUT_DIR="$(cd "$OUT_DIR" && pwd)"
fi
WORK_DIR="$OUT_DIR/.work"
mkdir -p "$OUT_DIR/bin" "$WORK_DIR"

cleanup() {
  if [ "$MODE" = "smoke" ] && [ "$OWN_OUT" -eq 1 ] && [ "$KEEP_TMP" -eq 0 ]; then
    rm -rf "$OUT_DIR"
  fi
}
trap cleanup EXIT

# 4. Toolchain tree overlay: symlink read-only sysroot entries into $OUT_DIR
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

# 5. Prepare scratch copy of libleancpp.a (supports --replace-obj member.o=new.o)
LEANCPP_ARCHIVE="$TC/lib/lean/libleancpp.a"
if [ "${#REPLACE_OBJS[@]}" -gt 0 ]; then
  LEANCPP_ARCHIVE="$WORK_DIR/libleancpp_swapped.a"
  cp "$TC/lib/lean/libleancpp.a" "$LEANCPP_ARCHIVE"
  REPL_DIR="$WORK_DIR/repl_objs"
  mkdir -p "$REPL_DIR"
  for spec in "${REPLACE_OBJS[@]}"; do
    member="${spec%%=*}"
    obj_path="${spec#*=}"
    if [ -z "$member" ] || [ -z "$obj_path" ] || [ "$member" = "$spec" ] || [ ! -f "$obj_path" ]; then
      echo "ERROR: invalid --replace-obj '$spec' (expected member.o=/path/to/file.o)" >&2
      exit 2
    fi
    if ! "$AR_BIN" t "$LEANCPP_ARCHIVE" | grep -Fxq "$member"; then
      echo "ERROR: --replace-obj member '$member' not found in libleancpp.a" >&2
      exit 2
    fi
    "$AR_BIN" d "$LEANCPP_ARCHIVE" "$member"
    cp "$obj_path" "$REPL_DIR/$member"
    "$AR_BIN" r "$LEANCPP_ARCHIVE" "$REPL_DIR/$member"
  done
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

# 7. Compile verified lkHookDispatchMod C hook, trusted EnvPinned DAG, and C++ whnf_core wrapper
INC_FLAGS=("-I$TC/include" "-I$WORK_DIR" "-I$REPO_ROOT/LeanQbe/T/Runtime")
for inc in "${EXTRA_INCS[@]}"; do
  INC_FLAGS+=("-I$inc")
done

OBJS=()

if [ "$NO_DEFAULT_SHIM" -eq 0 ]; then
  HOST_ARCH="$(uname -m)"
  case "$HOST_ARCH" in
    x86_64|amd64)
      ELF_MACH=".x86_64"
      HOOK_REAL_IMPORT="LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Real"
      HOOK_REAL_OPEN="LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64"
      HOOK_IMG_EXPR="lkWpHookX64Img"
      HOOK_POOL_EXPR="none"
      HOOK_REAL_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/Hook/DispatchWpX64Real.olean"
      JIT_WP_REAL_IMPORT="LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64Real"
      JIT_WP_REAL_OPEN="LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64"
      JIT_WP_IMG_EXPR="jitWpX64EmitX64Img"
      JIT_WP_POOL_EXPR="none"
      JIT_WP_REAL_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/JitWpX64/EmitC0X64Real.olean"
      ;;
    aarch64|arm64)
      ELF_MACH=".aarch64"
      HOOK_REAL_IMPORT="LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64Real"
      HOOK_REAL_OPEN="LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64"
      HOOK_IMG_EXPR="lkWpHookA64Img.image"
      HOOK_POOL_EXPR="(if lkWpHookA64Img.pool.isEmpty then none else some lkWpHookA64Img.poolStart)"
      HOOK_REAL_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/Hook/DispatchWpA64Real.olean"
      JIT_WP_REAL_IMPORT="LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0A64Real"
      JIT_WP_REAL_OPEN="LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64"
      JIT_WP_IMG_EXPR="jitWpA64EmitA64Img.image"
      JIT_WP_POOL_EXPR="(if jitWpA64EmitA64Img.pool.isEmpty then none else some jitWpA64EmitA64Img.poolStart)"
      JIT_WP_REAL_OLEAN="$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/JitWpA64/EmitC0A64Real.olean"
      ;;
    *)
      echo "ERROR: unsupported host architecture '$HOST_ARCH' (expected x86_64 or aarch64)" >&2
      exit 1
      ;;
  esac

  if [ ! -f "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/Hook/ElfEmit.olean" ]; then
    echo "ERROR: missing ElfEmit.olean; build LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit first" >&2
    exit 1
  fi
  if [ ! -f "$HOOK_REAL_OLEAN" ]; then
    echo "ERROR: missing $HOOK_REAL_OLEAN; build $HOOK_REAL_IMPORT first" >&2
    exit 1
  fi
  if [ ! -f "$JIT_WP_REAL_OLEAN" ]; then
    echo "ERROR: missing $JIT_WP_REAL_OLEAN; build $JIT_WP_REAL_IMPORT first" >&2
    exit 1
  fi

  EMIT_ENV_DIR="$WORK_DIR"
  (
    cd "$REPO_ROOT"
    {
      printf 'import Lean\n'
      printf 'import LeanQbe.T.Frontend.C0.Elab\n'
      printf 'import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit\n'
      printf 'import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\n'
      printf 'import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n'
      printf 'import %s\n' "$HOOK_REAL_IMPORT"
      printf 'import %s\n' "$JIT_WP_REAL_IMPORT"
      printf 'open Lean LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native\n'
      printf 'open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ElfEmit %s %s\n' "$HOOK_REAL_OPEN" "$JIT_WP_REAL_OPEN"
      printf 'private abbrev lkElfMach : ElfMach := %s\n' "$ELF_MACH"
      printf 'private abbrev lkSelectedHookImg : CodeImage := %s\n' "$HOOK_IMG_EXPR"
      printf 'private abbrev lkSelectedHookPool : Option Nat := %s\n' "$HOOK_POOL_EXPR"
      printf 'private abbrev lkSelectedJitWpImg : CodeImage := %s\n' "$JIT_WP_IMG_EXPR"
      printf 'private abbrev lkSelectedJitWpPool : Option Nat := %s\n' "$JIT_WP_POOL_EXPR"
      cat <<'EOF'

private structure ExactExpr where
  e : Lean.Expr
  deriving Inhabited

private instance : BEq ExactExpr where
  beq a b := Lean.Expr.equal a.e b.e

private instance : Hashable ExactExpr where
  hash a := hash a.e

private def escCStr (s : String) : String := Id.run do
  let mut out := "\""
  for b in s.toUTF8 do
    let c := b.toNat
    if c == 0x22 then out := out ++ "\\\""
    else if c == 0x5c then out := out ++ "\\\\"
    else if c >= 0x20 && c < 0x7f then out := out.push (Char.ofNat c)
    else
      let d1 := c / 64
      let d2 := (c / 8) % 8
      let d3 := c % 8
      out := out ++ s!"\\{d1}{d2}{d3}"
  out ++ "\""

#eval show CoreM Unit from do
  let outDir ← IO.getEnv "LK_EMIT_DIR"
  let some dir := outDir | throwError "missing LK_EMIT_DIR"
  let env ← getEnv
  let hdrs := Frontend.C0.getC0Headers env
  IO.FS.writeFile s!"{dir}/c0_growable_alloc.h" (hdrs.getD "c0_growable_alloc.h" "")
  IO.FS.writeFile s!"{dir}/lk_accel_hook.h" (hdrs.getD "lk_accel_hook.h" "")
  IO.FS.writeFile s!"{dir}/lk_proof_gate.h" (hdrs.getD "lk_proof_gate.h" "")
  IO.FS.writeFile s!"{dir}/lk_hook_abi.h" lkHookAbiH
  writeCodeImageElf64 s!"{dir}/lk_wp_hook.o" lkElfMach lkSelectedHookImg lkSelectedHookPool
  writeCodeImageElf64 s!"{dir}/jit_wp_emit.o" lkElfMach lkSelectedJitWpImg lkSelectedJitWpPool

  let pushNm (vis : NameHashSet) (acc : List Name) (n : Name) : List Name :=
    if vis.contains n then acc else n :: acc
  let runClosure (seeds : List Name) (vis0 : NameHashSet) (list0 : Array (Name × ConstantInfo)) :
      CoreM (NameHashSet × Array (Name × ConstantInfo)) := do
    let mut visited := vis0
    let mut q : List Name := []
    for s in seeds do
      q := pushNm visited q s
    let mut constList := list0
    while !q.isEmpty do
      let nm :: rest := q | break
      q := rest
      if visited.contains nm then continue
      visited := visited.insert nm
      let some ci := env.find? nm | throwError "missing {nm}"
      match ci with
      | .quotInfo _ =>
        if nm != ``Quot && nm != ``Quot.mk && nm != ``Quot.lift && nm != ``Quot.ind then
          throwError "refusing unexpected quotInfo {nm}"
      | _ =>
        constList := constList.push (nm, ci)
      for m in ci.getUsedConstantsAsSet do
        q := pushNm visited q m
      match ci with
      | .defnInfo d =>
        for m in d.all do q := pushNm visited q m
      | .thmInfo t =>
        for m in t.all do q := pushNm visited q m
      | .inductInfo ind =>
        for m in ind.all do q := pushNm visited q m
        for m in ind.ctors do q := pushNm visited q m
      | .ctorInfo c =>
        q := pushNm visited q c.induct
      | .recInfo r =>
        for m in r.all do q := pushNm visited q m
        for rule in r.rules do
          q := pushNm visited q rule.ctor
          for m in rule.rhs.getUsedConstants do
            q := pushNm visited q m
      | _ => pure ()
    return (visited, constList)

  let (visBase, listBase) ← runClosure [
    ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0,
    ``Nat, ``Nat.zero, ``Nat.succ,
    ``Prod, ``Prod.mk,
    ``LeanQbe.T.Examples.LeanKernel.Accel.Res,
    ``LeanQbe.T.Examples.LeanKernel.Accel.Res.ok,
    ``propext, ``Quot.sound, ``Classical.choice
  ] {} #[]
  let baseNumPins := listBase.size
  let (_visWp, constList) ← runClosure [
    ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0Wp,
    ``LeanQbe.T.Examples.LeanKernel.Accel.CallSafeWithin
  ] visBase listBase

  let mut nameMap : Std.HashMap Name Nat := {}
  let mut nameNodes : Array String := #[]
  let rec emitName (n : Name) (m : Std.HashMap Name Nat) (arr : Array String) :
      CoreM (Nat × Std.HashMap Name Nat × Array String) := do
    if let some idx := m[n]? then return (idx, m, arr)
    match n with
    | .anonymous =>
      let idx := arr.size
      return (idx, m.insert n idx, arr.push "lean_box(0)")
    | .str p s =>
      let (pi, m, arr) ← emitName p m arr
      let idx := arr.size
      let bs := s.toUTF8
      let line := s!"lean_name_mk_string(LK_N({pi}), lean_mk_string_from_bytes({escCStr s}, {bs.size}u))"
      return (idx, m.insert n idx, arr.push line)
    | .num p k =>
      let (pi, m, arr) ← emitName p m arr
      let idx := arr.size
      let line := s!"lean_name_mk_numeral(LK_N({pi}), lk_mk_nat_str({escCStr (toString k)}))"
      return (idx, m.insert n idx, arr.push line)

  let mut lvlMap : Std.HashMap Level Nat := {}
  let mut lvlNodes : Array String := #[]
  let rec emitLvl (u : Level) (m : Std.HashMap Level Nat) (arr : Array String)
      (nm : Std.HashMap Name Nat) (narr : Array String) :
      CoreM (Nat × Std.HashMap Level Nat × Array String × Std.HashMap Name Nat × Array String) := do
    if let some idx := m[u]? then return (idx, m, arr, nm, narr)
    match u with
    | .zero =>
      let idx := arr.size
      return (idx, m.insert u idx, arr.push "lean_box(0)", nm, narr)
    | .succ l =>
      let (li, m, arr, nm, narr) ← emitLvl l m arr nm narr
      let idx := arr.size
      return (idx, m.insert u idx, arr.push s!"lean_level_mk_succ(LK_L({li}))", nm, narr)
    | .max a b =>
      let (ai, m, arr, nm, narr) ← emitLvl a m arr nm narr
      let (bi, m, arr, nm, narr) ← emitLvl b m arr nm narr
      let idx := arr.size
      return (idx, m.insert u idx, arr.push s!"lean_level_mk_max(LK_L({ai}), LK_L({bi}))", nm, narr)
    | .imax a b =>
      let (ai, m, arr, nm, narr) ← emitLvl a m arr nm narr
      let (bi, m, arr, nm, narr) ← emitLvl b m arr nm narr
      let idx := arr.size
      return (idx, m.insert u idx, arr.push s!"lean_level_mk_imax(LK_L({ai}), LK_L({bi}))", nm, narr)
    | .param n =>
      let (ni, nm, narr) ← emitName n nm narr
      let idx := arr.size
      return (idx, m.insert u idx, arr.push s!"lean_level_mk_param(LK_N({ni}))", nm, narr)
    | .mvar _ => throwError "unexpected level mvar"

  let mut exprMap : Std.HashMap ExactExpr Nat := {}
  let mut exprNodes : Array String := #[]
  let biCode : BinderInfo → Nat
    | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
  let rec emitExpr (e : Lean.Expr) (em : Std.HashMap ExactExpr Nat) (earr : Array String)
      (lm : Std.HashMap Level Nat) (larr : Array String)
      (nm : Std.HashMap Name Nat) (narr : Array String) :
      CoreM (Nat × Std.HashMap ExactExpr Nat × Array String × Std.HashMap Level Nat × Array String × Std.HashMap Name Nat × Array String) := do
    let key : ExactExpr := ⟨e⟩
    if let some idx := em[key]? then return (idx, em, earr, lm, larr, nm, narr)
    match e with
    | .bvar k =>
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_bvar(lk_mk_nat_str({escCStr (toString k)}))", lm, larr, nm, narr)
    | .sort u =>
      let (ui, lm, larr, nm, narr) ← emitLvl u lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_sort(LK_L({ui}))", lm, larr, nm, narr)
    | .const n us =>
      let (ni, nm, narr) ← emitName n nm narr
      let mut uis : List Nat := []
      let mut lm' := lm; let mut larr' := larr; let mut nm' := nm; let mut narr' := narr
      for u in us do
        let (ui, lm2, larr2, nm2, narr2) ← emitLvl u lm' larr' nm' narr'
        lm' := lm2; larr' := larr2; nm' := nm2; narr' := narr2
        uis := uis ++ [ui]
      let mut usExpr := "lean_box(0)"
      for ui in uis.reverse do
        usExpr := s!"lk_cons(LK_L({ui}), {usExpr})"
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_const(LK_N({ni}), {usExpr})", lm', larr', nm', narr')
    | .app f a =>
      let (fi, em, earr, lm, larr, nm, narr) ← emitExpr f em earr lm larr nm narr
      let (ai, em, earr, lm, larr, nm, narr) ← emitExpr a em earr lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_app(LK_E({fi}), LK_E({ai}))", lm, larr, nm, narr)
    | .lam bn ty body bi =>
      let (bni, nm, narr) ← emitName bn nm narr
      let (ti, em, earr, lm, larr, nm, narr) ← emitExpr ty em earr lm larr nm narr
      let (bi_, em, earr, lm, larr, nm, narr) ← emitExpr body em earr lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_lambda(LK_N({bni}), LK_E({ti}), LK_E({bi_}), {biCode bi}u)", lm, larr, nm, narr)
    | .forallE bn ty body bi =>
      let (bni, nm, narr) ← emitName bn nm narr
      let (ti, em, earr, lm, larr, nm, narr) ← emitExpr ty em earr lm larr nm narr
      let (bi_, em, earr, lm, larr, nm, narr) ← emitExpr body em earr lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_forall(LK_N({bni}), LK_E({ti}), LK_E({bi_}), {biCode bi}u)", lm, larr, nm, narr)
    | .letE bn ty val body nd =>
      let (bni, nm, narr) ← emitName bn nm narr
      let (ti, em, earr, lm, larr, nm, narr) ← emitExpr ty em earr lm larr nm narr
      let (vi, em, earr, lm, larr, nm, narr) ← emitExpr val em earr lm larr nm narr
      let (bi_, em, earr, lm, larr, nm, narr) ← emitExpr body em earr lm larr nm narr
      let idx := earr.size
      let ndv := if nd then 1 else 0
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_let(LK_N({bni}), LK_E({ti}), LK_E({vi}), LK_E({bi_}), {ndv}u)", lm, larr, nm, narr)
    | .lit (.natVal k) =>
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_lit(lk_mk_nat_lit(lk_mk_nat_str({escCStr (toString k)})))", lm, larr, nm, narr)
    | .lit (.strVal s) =>
      let idx := earr.size
      let bs := s.toUTF8
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_lit(lk_mk_str_lit(lean_mk_string_from_bytes({escCStr s}, {bs.size}u)))", lm, larr, nm, narr)
    | .mdata _ inner =>
      let (ii, em, earr, lm, larr, nm, narr) ← emitExpr inner em earr lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_mdata(lean_box(0), LK_E({ii}))", lm, larr, nm, narr)
    | .proj tnm pIdx st =>
      let (tni, nm, narr) ← emitName tnm nm narr
      let (si, em, earr, lm, larr, nm, narr) ← emitExpr st em earr lm larr nm narr
      let idx := earr.size
      return (idx, em.insert key idx, earr.push s!"lean_expr_mk_proj(LK_N({tni}), lk_mk_nat_str({escCStr (toString pIdx)}), LK_E({si}))", lm, larr, nm, narr)
    | _ => throwError "unexpected expr variant"

  let emitNameList (ns : List Name) (nm0 : Std.HashMap Name Nat) (narr0 : Array String) :
      CoreM (String × Std.HashMap Name Nat × Array String) := do
    let mut idxs : List Nat := []
    let mut nm := nm0; let mut narr := narr0
    for n in ns do
      let (idx, nm', narr') ← emitName n nm narr
      nm := nm'; narr := narr'; idxs := idxs ++ [idx]
    let mut out := "lean_box(0)"
    for idx in idxs.reverse do
      out := s!"lk_cons(LK_N({idx}), {out})"
    return (out, nm, narr)

  let mut pinLines : Array String := #[]
  for (nm, ci) in constList do
    let (ni, nm1, narr1) ← emitName nm nameMap nameNodes
    nameMap := nm1; nameNodes := narr1
    let (lpsC, nm2, narr2) ← emitNameList ci.levelParams nameMap nameNodes
    nameMap := nm2; nameNodes := narr2
    let (ti, em1, earr1, lm1, larr1, nm3, narr3) ← emitExpr ci.type exprMap exprNodes lvlMap lvlNodes nameMap nameNodes
    exprMap := em1; exprNodes := earr1; lvlMap := lm1; lvlNodes := larr1; nameMap := nm3; nameNodes := narr3
    let cvExpr := s!"lk_mk_cval(LK_N({ni}), {lpsC}, LK_E({ti}))"
    match ci with
    | .axiomInfo a =>
      if a.isUnsafe then throwError "refusing to pin unsafe axiom {nm}"
      if nm != ``propext && nm != ``Classical.choice && nm != ``Quot.sound then
        throwError "refusing to pin non-std3 axiom {nm}"
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_axiom({cvExpr}, 0u), LK_PIN_KIND_THM_OR_STUB);"
    | .thmInfo t =>
      let (allC, nm4, narr4) ← emitNameList t.all nameMap nameNodes
      nameMap := nm4; nameNodes := narr4
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_thm({cvExpr}, {allC}), LK_PIN_KIND_THM_OR_STUB);"
    | .defnInfo d =>
      if d.safety != .safe then throwError "refusing to pin non-safe defn {nm}"
      let (vi, em2, earr2, lm2, larr2, nm4, narr4) ← emitExpr d.value exprMap exprNodes lvlMap lvlNodes nameMap nameNodes
      exprMap := em2; exprNodes := earr2; lvlMap := lm2; lvlNodes := larr2; nameMap := nm4; nameNodes := narr4
      let (allC, nm5, narr5) ← emitNameList d.all nameMap nameNodes
      nameMap := nm5; nameNodes := narr5
      let hintsC := match d.hints with
        | .opaque => "lean_box(0)"
        | .abbrev => "lean_box(1)"
        | .regular h => s!"lk_mk_hints_reg({h}u)"
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_defn({cvExpr}, LK_E({vi}), {hintsC}, {allC}, 1u), LK_PIN_KIND_DEFN);"
    | .inductInfo ind =>
      if ind.isUnsafe then throwError "refusing to pin unsafe induct {nm}"
      let (allC, nm4, narr4) ← emitNameList ind.all nameMap nameNodes
      let (ctC, nm5, narr5) ← emitNameList ind.ctors nm4 narr4
      nameMap := nm5; nameNodes := narr5
      let ir := if ind.isRec then 1 else 0
      let irf := if ind.isReflexive then 1 else 0
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_induct({cvExpr}, {ind.numParams}u, {ind.numIndices}u, {allC}, {ctC}, {ind.numNested}u, {ir}u, 0u, {irf}u), LK_PIN_KIND_INDUCT);"
    | .ctorInfo c =>
      if c.isUnsafe then throwError "refusing to pin unsafe ctor {nm}"
      let (ii, nm4, narr4) ← emitName c.induct nameMap nameNodes
      nameMap := nm4; nameNodes := narr4
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_ctor({cvExpr}, LK_N({ii}), {c.cidx}u, {c.numParams}u, {c.numFields}u, 0u), LK_PIN_KIND_CTOR);"
    | .recInfo r =>
      if r.isUnsafe then throwError "refusing to pin unsafe rec {nm}"
      let (allC, nm4, narr4) ← emitNameList r.all nameMap nameNodes
      nameMap := nm4; nameNodes := narr4
      let mut ruleExprs : List String := []
      for rule in r.rules do
        let (ci_, nm5, narr5) ← emitName rule.ctor nameMap nameNodes
        nameMap := nm5; nameNodes := narr5
        let (ri, em2, earr2, lm2, larr2, nm6, narr6) ← emitExpr rule.rhs exprMap exprNodes lvlMap lvlNodes nameMap nameNodes
        exprMap := em2; exprNodes := earr2; lvlMap := lm2; lvlNodes := larr2; nameMap := nm6; nameNodes := narr6
        ruleExprs := ruleExprs ++ [s!"lk_mk_rec_rule(LK_N({ci_}), {rule.nfields}u, LK_E({ri}))"]
      let mut rulesC := "lean_box(0)"
      for rs in ruleExprs.reverse do
        rulesC := s!"lk_cons({rs}, {rulesC})"
      let rk := if r.k then 1 else 0
      pinLines := pinLines.push s!"  pins[p++] = lk_pin(N[{ni}], lk_mk_rec({cvExpr}, {allC}, {r.numParams}u, {r.numIndices}u, {r.numMotives}u, {r.numMinors}u, {rulesC}, {rk}u, 0u), LK_PIN_KIND_REC);"
    | _ => throwError "unexpected ConstantInfo variant for {nm}"

  let (rslIdx, nameMap2, nameNodes2) ← emitName ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 nameMap nameNodes
  let (rslWpIdx, nameMap3, nameNodes3) ← emitName ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0Wp nameMap2 nameNodes2
  let (cswIdx, nameMap4, nameNodes4) ← emitName ``LeanQbe.T.Examples.LeanKernel.Accel.CallSafeWithin nameMap3 nameNodes3
  nameMap := nameMap4; nameNodes := nameNodes4

  let mut lines : Array String := #[
    "#include <stdint.h>",
    "#include <stdlib.h>",
    "#include <string.h>",
    "#include <lean/lean.h>",
    "typedef uint8_t u8;",
    "typedef uint16_t u16;",
    "typedef uint32_t u32;",
    "typedef uint64_t u64;",
    "typedef int32_t i32;",
    "typedef int64_t i64;",
    "#include \"c0_growable_alloc.h\"",
    "#include \"lk_proof_gate.h\"",
    "",
    "extern lean_object* lean_name_mk_string(lean_object*, lean_object*);",
    "extern lean_object* lean_name_mk_numeral(lean_object*, lean_object*);",
    "extern lean_object* lean_level_mk_succ(lean_object*);",
    "extern lean_object* lean_level_mk_max(lean_object*, lean_object*);",
    "extern lean_object* lean_level_mk_imax(lean_object*, lean_object*);",
    "extern lean_object* lean_level_mk_param(lean_object*);",
    "extern lean_object* lean_expr_mk_bvar(lean_object*);",
    "extern lean_object* lean_expr_mk_sort(lean_object*);",
    "extern lean_object* lean_expr_mk_const(lean_object*, lean_object*);",
    "extern lean_object* lean_expr_mk_app(lean_object*, lean_object*);",
    "extern lean_object* lean_expr_mk_lambda(lean_object*, lean_object*, lean_object*, uint8_t);",
    "extern lean_object* lean_expr_mk_forall(lean_object*, lean_object*, lean_object*, uint8_t);",
    "extern lean_object* lean_expr_mk_let(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);",
    "extern lean_object* lean_expr_mk_lit(lean_object*);",
    "extern lean_object* lean_expr_mk_mdata(lean_object*, lean_object*);",
    "extern lean_object* lean_expr_mk_proj(lean_object*, lean_object*, lean_object*);",
    "",
    "static inline lean_object* lk_inc_ret(lean_object* o) { lean_inc(o); return o; }",
    "#define LK_N(i) lk_inc_ret(N[(i)])",
    "#define LK_L(i) lk_inc_ret(L[(i)])",
    "#define LK_E(i) lk_inc_ret(E[(i)])",
    "static inline lean_object* lk_cons(lean_object* h, lean_object* t) {",
    "  lean_object* o = lean_alloc_ctor(1, 2, 0);",
    "  lean_ctor_set(o, 0, h); lean_ctor_set(o, 1, t); return o;",
    "}",
    "static inline lean_object* lk_mk_nat_str(const char* s) { return lean_cstr_to_nat(s); }",
    "static inline lean_object* lk_mk_nat_lit(lean_object* n) {",
    "  lean_object* o = lean_alloc_ctor(0, 1, 0); lean_ctor_set(o, 0, n); return o;",
    "}",
    "static inline lean_object* lk_mk_str_lit(lean_object* s) {",
    "  lean_object* o = lean_alloc_ctor(1, 1, 0); lean_ctor_set(o, 0, s); return o;",
    "}",
    "static inline lean_object* lk_mk_cval(lean_object* nm, lean_object* lps, lean_object* ty) {",
    "  lean_object* o = lean_alloc_ctor(0, 3, 0);",
    "  lean_ctor_set(o, 0, nm); lean_ctor_set(o, 1, lps); lean_ctor_set(o, 2, ty); return o;",
    "}",
    "static inline lean_object* lk_mk_hints_reg(uint32_t d) {",
    "  lean_object* o = lean_alloc_ctor(2, 0, 4);",
    "  lean_ctor_set_uint32(o, 0, d); return o;",
    "}",
    "static inline lean_object* lk_mk_rec_rule(lean_object* ct, uint64_t nf, lean_object* rhs) {",
    "  lean_object* o = lean_alloc_ctor(0, 3, 0);",
    "  lean_ctor_set(o, 0, ct); lean_ctor_set(o, 1, lean_uint64_to_nat(nf)); lean_ctor_set(o, 2, rhs); return o;",
    "}",
    "static inline lean_object* lk_mk_axiom(lean_object* cv, uint8_t iu) {",
    "  lean_object* v = lean_alloc_ctor(0, 1, 1);",
    "  lean_ctor_set(v, 0, cv); lean_ctor_set_uint8(v, sizeof(void*), iu);",
    "  lean_object* o = lean_alloc_ctor(0, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline lean_object* lk_mk_thm(lean_object* cv, lean_object* all) {",
    "  lean_object* v = lean_alloc_ctor(0, 3, 0);",
    "  lean_ctor_set(v, 0, cv);",
    "  lean_ctor_set(v, 1, lean_expr_mk_sort(lean_box(0)));",
    "  lean_ctor_set(v, 2, all);",
    "  lean_object* o = lean_alloc_ctor(2, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline lean_object* lk_mk_defn(lean_object* cv, lean_object* val, lean_object* hints, lean_object* all, uint8_t saf) {",
    "  lean_object* v = lean_alloc_ctor(0, 4, 1);",
    "  lean_ctor_set(v, 0, cv); lean_ctor_set(v, 1, val); lean_ctor_set(v, 2, hints); lean_ctor_set(v, 3, all);",
    "  lean_ctor_set_uint8(v, 4 * sizeof(void*), saf);",
    "  lean_object* o = lean_alloc_ctor(1, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline lean_object* lk_mk_induct(lean_object* cv, uint64_t np, uint64_t ni, lean_object* all, lean_object* cts, uint64_t nn, uint8_t ir, uint8_t iu, uint8_t irf) {",
    "  lean_object* v = lean_alloc_ctor(0, 6, 3);",
    "  lean_ctor_set(v, 0, cv); lean_ctor_set(v, 1, lean_uint64_to_nat(np)); lean_ctor_set(v, 2, lean_uint64_to_nat(ni));",
    "  lean_ctor_set(v, 3, all); lean_ctor_set(v, 4, cts); lean_ctor_set(v, 5, lean_uint64_to_nat(nn));",
    "  lean_ctor_set_uint8(v, 6 * sizeof(void*) + 0, ir);",
    "  lean_ctor_set_uint8(v, 6 * sizeof(void*) + 1, iu);",
    "  lean_ctor_set_uint8(v, 6 * sizeof(void*) + 2, irf);",
    "  lean_object* o = lean_alloc_ctor(5, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline lean_object* lk_mk_ctor(lean_object* cv, lean_object* ind, uint64_t cidx, uint64_t np, uint64_t nf, uint8_t iu) {",
    "  lean_object* v = lean_alloc_ctor(0, 5, 1);",
    "  lean_ctor_set(v, 0, cv); lean_ctor_set(v, 1, ind); lean_ctor_set(v, 2, lean_uint64_to_nat(cidx));",
    "  lean_ctor_set(v, 3, lean_uint64_to_nat(np)); lean_ctor_set(v, 4, lean_uint64_to_nat(nf));",
    "  lean_ctor_set_uint8(v, 5 * sizeof(void*), iu);",
    "  lean_object* o = lean_alloc_ctor(6, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline lean_object* lk_mk_rec(lean_object* cv, lean_object* all, uint64_t np, uint64_t ni, uint64_t nmo, uint64_t nmi, lean_object* rules, uint8_t k, uint8_t iu) {",
    "  lean_object* v = lean_alloc_ctor(0, 7, 2);",
    "  lean_ctor_set(v, 0, cv); lean_ctor_set(v, 1, all); lean_ctor_set(v, 2, lean_uint64_to_nat(np));",
    "  lean_ctor_set(v, 3, lean_uint64_to_nat(ni)); lean_ctor_set(v, 4, lean_uint64_to_nat(nmo));",
    "  lean_ctor_set(v, 5, lean_uint64_to_nat(nmi)); lean_ctor_set(v, 6, rules);",
    "  lean_ctor_set_uint8(v, 7 * sizeof(void*) + 0, k);",
    "  lean_ctor_set_uint8(v, 7 * sizeof(void*) + 1, iu);",
    "  lean_object* o = lean_alloc_ctor(7, 1, 0); lean_ctor_set(o, 0, v); return o;",
    "}",
    "static inline LkPinEntry lk_pin(lean_object* nm, lean_object* ci, uint32_t kind) {",
    "  lean_mark_persistent(nm); lean_mark_persistent(ci);",
    "  LkPinEntry e; memset(&e, 0, sizeof(e));",
    "  e.name_obj = (u64)(uintptr_t)nm; e.expected_cinfo = (u64)(uintptr_t)ci; e.pin_kind = kind; return e;",
    "}",
    "",
    "void lk_build_trusted_wp_cfg(LkHookConfig* out_cfg, LkWpHookConfig* out_wp_cfg, u64* out_csw_name) {",
    s!"  lean_object** N = (lean_object**)calloc({nameNodes.size}u, sizeof(lean_object*));",
    s!"  lean_object** L = (lean_object**)calloc({lvlNodes.size}u, sizeof(lean_object*));",
    s!"  lean_object** E = (lean_object**)calloc({exprNodes.size}u, sizeof(lean_object*));",
    s!"  LkPinEntry* pins = (LkPinEntry*)calloc({pinLines.size}u, sizeof(LkPinEntry));",
    "  if (!N || !L || !E || !pins) abort();",
    "  size_t p = 0;"
  ]
  for i in [0:nameNodes.size] do
    lines := lines.push s!"  N[{i}] = {nameNodes[i]!};"
  for i in [0:lvlNodes.size] do
    lines := lines.push s!"  L[{i}] = {lvlNodes[i]!};"
  for i in [0:exprNodes.size] do
    lines := lines.push s!"  E[{i}] = {exprNodes[i]!};"
  for pl in pinLines do
    lines := lines.push pl
  lines := lines ++ #[
    s!"  lean_object* rsl = N[{rslIdx}]; lean_mark_persistent(rsl);",
    s!"  lean_object* rsl_wp = N[{rslWpIdx}]; lean_mark_persistent(rsl_wp);",
    s!"  lean_object* csw = N[{cswIdx}]; lean_mark_persistent(csw);",
    "  if (out_cfg) {",
    "    out_cfg->run_safe_lqb0_name = (u64)(uintptr_t)rsl;",
    "    out_cfg->pins = pins;",
    s!"    out_cfg->num_pins = (u64){baseNumPins}u;",
    "  }",
    "  if (out_wp_cfg) {",
    "    out_wp_cfg->rsl_wp_name = (u64)(uintptr_t)rsl_wp;",
    "    out_wp_cfg->eval_wp_name = 0ULL;",
    "    out_wp_cfg->pins = pins;",
    "    out_wp_cfg->num_pins = (u64)p;",
    "  }",
    "  if (out_csw_name) {",
    "    *out_csw_name = (u64)(uintptr_t)csw;",
    "  }",
    "  for (size_t i = 0; i < (size_t)" ++ toString nameNodes.size ++ "u; i++) { lean_mark_persistent(N[i]); }",
    "  for (size_t i = 0; i < (size_t)" ++ toString lvlNodes.size ++ "u; i++) { lean_mark_persistent(L[i]); }",
    "  for (size_t i = 0; i < (size_t)" ++ toString exprNodes.size ++ "u; i++) { lean_mark_persistent(E[i]); }",
    "  free(N); free(L); free(E);",
    "}",
    "",
    "void lk_build_trusted_cfg(LkHookConfig* out_cfg) {",
    "  lk_build_trusted_wp_cfg(out_cfg, NULL, NULL);",
    "}"
  ]
  IO.FS.writeFile s!"{dir}/lk_trusted_pins.c" (String.intercalate "\n" lines.toList ++ "\n")
EOF
    } | LK_EMIT_DIR="$EMIT_ENV_DIR" lake env lean --stdin
  )

  # Compile trusted EnvPinned DAG; link directly with LeanQbe-emitted lk_wp_hook.o + jit_wp_emit.o
  "$CC_BIN" -std=c11 -O0 -Wall -Wextra -fno-strict-aliasing \
    "${INC_FLAGS[@]}" -c "$WORK_DIR/lk_trusted_pins.c" -o "$WORK_DIR/lk_trusted_pins.o"
  OBJS+=("$WORK_DIR/lk_wp_hook.o" "$WORK_DIR/jit_wp_emit.o" "$WORK_DIR/lk_trusted_pins.o")

  # C++17 wrapper around lean::type_checker::whnf_core + kernel instrumentation
  SHIM_CPP="$WORK_DIR/lk_kernel_shim.cpp"
  cat > "$SHIM_CPP" <<'EOF'
#if defined(__x86_64__)
#define LK_JIT_WP_EMIT jitwpx64_emit
#elif defined(__aarch64__)
#define LK_JIT_WP_EMIT jitwpa64_emit
#else
#error "lk_kernel_shim.cpp requires x86-64 SysV or AArch64 AAPCS64 ABI"
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <type_traits>
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#include <lean/lean.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
#define _Static_assert static_assert

#include "c0_growable_alloc.h"
#include "lk_proof_gate.h"
#include "lk_hook_abi.h"

/* Non-trivial 8-byte RAII return wrapper matching lean::expr (lean::object_ref) ABI on both
 * x86-64 SysV (hidden sret in %rdi) and AArch64 AAPCS64 (hidden sret in x8). */
struct LkExprRet {
  lean_object* m_obj;

  explicit LkExprRet(lean_object* o = nullptr) noexcept : m_obj(o) {}
  LkExprRet(const LkExprRet& o) noexcept : m_obj(o.m_obj) {
    if (m_obj) lean_inc(m_obj);
  }
  LkExprRet(LkExprRet&& o) noexcept : m_obj(o.m_obj) {
    o.m_obj = nullptr;
  }
  LkExprRet& operator=(const LkExprRet& o) noexcept {
    if (this != &o) {
      if (o.m_obj) lean_inc(o.m_obj);
      if (m_obj) lean_dec(m_obj);
      m_obj = o.m_obj;
    }
    return *this;
  }
  LkExprRet& operator=(LkExprRet&& o) noexcept {
    if (this != &o) {
      if (m_obj) lean_dec(m_obj);
      m_obj = o.m_obj;
      o.m_obj = nullptr;
    }
    return *this;
  }
  ~LkExprRet() noexcept {
    if (m_obj) lean_dec(m_obj);
  }
  lean_object* release() noexcept {
    lean_object* r = m_obj;
    m_obj = nullptr;
    return r;
  }
};

static_assert(sizeof(LkExprRet) == sizeof(lean_object*),
              "LkExprRet must match lean::expr size");
static_assert(!std::is_trivially_copyable<LkExprRet>::value,
              "LkExprRet must be non-trivial to match lean::expr sret ABI");

/* Lean C++ kernel ABI via asm aliases (C++ linkage -> exact SysV/AAPCS64 sret lowering). */
extern LkExprRet lk_real_whnf_core(
    void* tc, lean_object* const* e_ptr,
    uint8_t cheap_rec, uint8_t cheap_proj)
    __asm__("__real__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb");
extern LkExprRet lk_tc_whnf(
    void* tc, lean_object* const* e_ptr)
    __asm__("_ZN4lean12type_checker4whnfERKNS_4exprE");
extern LkExprRet lk_tc_check(
    void* tc, lean_object* const* e_ptr, lean_object* const* lps_ptr)
    __asm__("_ZN4lean12type_checker5checkERKNS_4exprERKNS_8list_refINS_4nameEEE");
extern void lk_tc_ctor(
    void* tc, lean_object* const* env_ptr, lean_object* const* lctx_ptr,
    void* diag, uint32_t safety)
    __asm__("_ZN4lean12type_checkerC1ERKNS_11environmentERKNS_9local_ctxEPNS_11diagnosticsENS_17definition_safetyE");
extern void lk_tc_dtor(void* tc)
    __asm__("_ZN4lean12type_checkerD1Ev");
extern void lk_local_ctx_ctor(lean_object** lctx_ptr)
    __asm__("_ZN4lean9local_ctxC1Ev");
__attribute__((visibility("default")))
LkExprRet lk_wrap_whnf_core(
    void* tc, lean_object* const* e_ptr,
    uint8_t cheap_rec, uint8_t cheap_proj)
    __asm__("__wrap__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb");

struct LkRawMpz {
  int _mp_alloc;
  int _mp_size;
  uint64_t* _mp_d;
};
static_assert(sizeof(LkRawMpz) == sizeof(LkHookMpz) - sizeof(LkHookObj),
              "LkRawMpz must match GMP __mpz_struct LP64 layout");

extern "C" {

extern lean_object* lean_name_mk_string(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_const(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_app(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_lit(lean_object*);
extern lean_object* lean_environment_find(lean_object* env, lean_object* name);
extern lean_object* l_Lean_Expr_dbgToString___boxed(lean_object* e);
extern uint8_t _ZN4lean12type_checker9is_def_eqERKNS_4exprES3_(
    void* tc, lean_object* const* a, lean_object* const* b);
extern void lk_build_trusted_wp_cfg(
    LkHookConfig* out_cfg, LkWpHookConfig* out_wp_cfg, u64* out_csw_name);

extern void __gmpz_init(LkRawMpz* z);
extern void __gmpz_clear(LkRawMpz* z);
extern void __gmpz_import(LkRawMpz* rop, size_t count, int order, size_t size,
                          int endian, size_t nails, const void* op);
extern lean_object* lean_alloc_mpz(LkRawMpz* z);

extern lean_object* __real_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk);
extern lean_object* __real_lean_kernel_check(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg cinfo);
extern lean_object* __real_lean_kernel_whnf(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg e);
extern lean_object* __real_lean_kernel_is_def_eq(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg a, b_lean_obj_arg b);

#ifdef LK_WRAP_LK2B
extern uint8_t __real_lean_level_eq(b_lean_obj_arg a, b_lean_obj_arg b);
extern uint8_t __real_lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b);
extern uint8_t __real_lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);
#endif

} /* extern "C" */

struct LkMpzGuard {
  LkRawMpz z;
  LkMpzGuard() noexcept { __gmpz_init(&z); }
  ~LkMpzGuard() noexcept { __gmpz_clear(&z); }
  LkMpzGuard(const LkMpzGuard&) = delete;
  LkMpzGuard& operator=(const LkMpzGuard&) = delete;
};

static uint64_t g_lk_add_decl_cnt = 0;
static uint64_t g_lk_check_cnt = 0;
static uint64_t g_lk_whnf_cnt = 0;
static uint64_t g_lk_defeq_cnt = 0;
static uint64_t g_lk_whnf_core_cnt = 0;
static uint64_t g_lk_hook_hit_cnt = 0;
static uint64_t g_lk_hook_reject_cnt = 0;
static uint64_t g_lk_shadow_match_cnt = 0;
static uint64_t g_lk_err_env_unpinned_cnt = 0;
static uint64_t g_lk_buf_grow_cnt = 0;
static uint64_t g_lk_wp_jit_hit_cnt = 0;
static uint64_t g_lk_wp_jit_reject_cnt = 0;
static uint64_t g_lk_wp_shadow_match_cnt = 0;
static uint64_t g_lk_wp_jit_cache_hit_cnt = 0;
static uint64_t g_lk_corevm_exec_ns = 0;
static uint64_t g_lk_wp_jit_exec_ns = 0;
#ifdef LK_WRAP_LK2B
static uint64_t g_lk_lvl_eq_cnt = 0;
static uint64_t g_lk_expr_eq_cnt = 0;
static uint64_t g_lk_expr_eqv_cnt = 0;
#endif

static pthread_once_t g_cfg_once = PTHREAD_ONCE_INIT;
static LkHookConfig g_cfg;
static LkWpHookConfig g_wp_cfg;
static u64 g_nm_CallSafeWithin = 0ULL;
static lean_object* g_nm_Nat_zero = nullptr;
[[maybe_unused]] static lean_object* g_nm_Prod_mk = nullptr;
[[maybe_unused]] static lean_object* g_nm_Res_ok = nullptr;
static lean_object* g_expr_lit_zero = nullptr;
static lean_object* g_expr_res_ok_prod_nat_nat = nullptr;
static lean_object* g_expr_prod_mk_nat_nat = nullptr;
static lean_object* g_expr_call_safe_within = nullptr;

static inline uint64_t lk_mono_ns(void) noexcept {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0ULL;
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void lk_init_once(void) {
  lk_build_trusted_wp_cfg(&g_cfg, &g_wp_cfg, &g_nm_CallSafeWithin);

  lean_object* csw_nm = (lean_object*)(uintptr_t)g_nm_CallSafeWithin;
  lean_inc(csw_nm);
  g_expr_call_safe_within = lean_expr_mk_const(csw_nm, lean_box(0));
  lean_mark_persistent(g_expr_call_safe_within);

  lean_object* nm_Nat = lean_name_mk_string(lean_box(0), lean_mk_string("Nat"));
  lean_inc(nm_Nat);
  g_nm_Nat_zero = lean_name_mk_string(nm_Nat, lean_mk_string("zero"));
  lean_mark_persistent(g_nm_Nat_zero);

  lean_object* lit0 = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(lit0, 0, lean_box(0));
  g_expr_lit_zero = lean_expr_mk_lit(lit0);
  lean_mark_persistent(g_expr_lit_zero);

  lean_object* nm_Prod = lean_name_mk_string(lean_box(0), lean_mk_string("Prod"));
  lean_inc(nm_Prod);
  lean_object* nm_Prod_mk = lean_name_mk_string(nm_Prod, lean_mk_string("mk"));
  lean_inc(nm_Prod_mk);
  g_nm_Prod_mk = nm_Prod_mk;
  lean_mark_persistent(g_nm_Prod_mk);

  lean_object* lv0_list1 = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(lv0_list1, 0, lean_box(0));
  lean_ctor_set(lv0_list1, 1, lean_box(0));
  lean_object* lv0_list2 = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(lv0_list2, 0, lean_box(0));
  lean_ctor_set(lv0_list2, 1, lv0_list1);
  lean_mark_persistent(lv0_list2);

  lean_object* e_nat = lean_expr_mk_const(nm_Nat, lean_box(0));
  lean_mark_persistent(e_nat);

  lean_object* e_prod = lean_expr_mk_const(nm_Prod, lv0_list2);
  lean_object* prod_nat = lean_expr_mk_app(e_prod, e_nat);
  lean_object* e_prod_nat_nat = lean_expr_mk_app(prod_nat, e_nat);

  lean_object* nm_Res = lean_name_mk_string(lean_box(0), lean_mk_string("LeanQbe"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("T"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Examples"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("LeanKernel"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Accel"));
  nm_Res = lean_name_mk_string(nm_Res, lean_mk_string("Res"));
  lean_object* nm_Res_ok = lean_name_mk_string(nm_Res, lean_mk_string("ok"));
  lean_inc(nm_Res_ok);
  g_nm_Res_ok = nm_Res_ok;
  lean_mark_persistent(g_nm_Res_ok);

  lean_object* e_res_ok = lean_expr_mk_const(nm_Res_ok, lean_box(0));
  g_expr_res_ok_prod_nat_nat = lean_expr_mk_app(e_res_ok, e_prod_nat_nat);
  lean_mark_persistent(g_expr_res_ok_prod_nat_nat);

  lean_object* e_pmk = lean_expr_mk_const(nm_Prod_mk, lv0_list2);
  lean_object* pmk1 = lean_expr_mk_app(e_pmk, e_nat);
  g_expr_prod_mk_nat_nat = lean_expr_mk_app(pmk1, e_nat);
  lean_mark_persistent(g_expr_prod_mk_nat_nat);
}

template <typename T>
struct LkHeapBuf {
  T* ptr = nullptr;
  size_t len = 0u;
  size_t cap = 0u;

  LkHeapBuf() noexcept = default;
  ~LkHeapBuf() noexcept { free(ptr); }
  LkHeapBuf(const LkHeapBuf&) = delete;
  LkHeapBuf& operator=(const LkHeapBuf&) = delete;

  bool resize(size_t n) noexcept {
    if (n > cap) {
      size_t new_cap = (n > 0u) ? n : 1u;
      T* next = (T*)realloc(ptr, new_cap * sizeof(T));
      if (!next) return false;
      ptr = next;
      cap = new_cap;
    }
    len = n;
    return true;
  }
  T* data() noexcept { return ptr; }
  size_t size() const noexcept { return len; }
};

struct LkTlsBuffers {
  LkHeapBuf<u64> wl_pairs;
  LkHeapBuf<u8> prog_buf;
  LkHeapBuf<u8> in_buf;
  LkHeapBuf<u8> work_buf;
  LkHeapBuf<u8> nat_tmp;
  LkHeapBuf<u64> pg_expr_stk;
  LkHeapBuf<u64> pg_vis_buf;
  LkHeapBuf<u8> jit_code_buf;
  LkHeapBuf<u64> jit_work_buf;
  LkHeapBuf<u8> jit_arena_buf;
  LkHeapBuf<u8> jit_frame_buf;

  LkTlsBuffers() noexcept {
    if (wl_pairs.resize(4096u * 2u)) {
      memset(wl_pairs.data(), 0, wl_pairs.size() * sizeof(u64));
    }
  }
};

struct LkFreshTypeChecker {
  LkExprRet env_ref;
  LkExprRet empty_lctx;
  alignas(16) uint8_t tc_buf[128];
  bool alive = false;

  explicit LkFreshTypeChecker(lean_object* env) {
    lean_inc(env);
    env_ref = LkExprRet(env);
    lean_object* lctx_obj = nullptr;
    lk_local_ctx_ctor(&lctx_obj);
    empty_lctx = LkExprRet(lctx_obj);
    memset(tc_buf, 0, sizeof(tc_buf));
    lk_tc_ctor(tc_buf, &env_ref.m_obj, &empty_lctx.m_obj, nullptr, 1u /* safe */);
    alive = true;
  }
  ~LkFreshTypeChecker() noexcept {
    if (alive) {
      lk_tc_dtor(tc_buf);
    }
  }
  void* ptr() noexcept { return tc_buf; }
  LkFreshTypeChecker(const LkFreshTypeChecker&) = delete;
  LkFreshTypeChecker& operator=(const LkFreshTypeChecker&) = delete;
};

struct LkMmapGuard {
  void* ptr = nullptr;
  size_t len = 0u;
  ~LkMmapGuard() noexcept {
    if (ptr && len > 0u) {
      munmap(ptr, len);
    }
  }
  LkMmapGuard() noexcept = default;
  LkMmapGuard(const LkMmapGuard&) = delete;
  LkMmapGuard& operator=(const LkMmapGuard&) = delete;
};

struct LkMutexLock {
  pthread_mutex_t* mu;
  explicit LkMutexLock(pthread_mutex_t* m) noexcept : mu(m) { pthread_mutex_lock(mu); }
  ~LkMutexLock() noexcept { pthread_mutex_unlock(mu); }
  LkMutexLock(const LkMutexLock&) = delete;
  LkMutexLock& operator=(const LkMutexLock&) = delete;
};

static thread_local int g_lk_in_hook = 0;

struct LkInHookGuard {
  LkInHookGuard() noexcept { g_lk_in_hook = 1; }
  ~LkInHookGuard() noexcept { g_lk_in_hook = 0; }
  LkInHookGuard(const LkInHookGuard&) = delete;
  LkInHookGuard& operator=(const LkInHookGuard&) = delete;
};

/* Per-ConstMap verified EnvPinned cache (retains a ref to cmap to prevent ABA reuse). */
struct LkEnvCacheEntry {
  lean_object* cmap;
  u64 local_root;
  u64 iconsts;
  u64 cache_opt;
  u64 tree;
  u64 verified_pins;
};
static constexpr size_t LK_ENV_CACHE_CAP = 8u;
static pthread_mutex_t g_env_cache_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkEnvCacheEntry g_env_cache[LK_ENV_CACHE_CAP];
static size_t g_env_cache_len = 0u;
static size_t g_env_cache_next = 0u;

/* Append-only W^X compiled Mode-V JIT code cache keyed by exact LQB0 program bytes. */
struct LkJitCacheEntry {
  uint8_t* prog_bytes;
  size_t prog_len;
  uint64_t prog_hash;
  void* code_map;
  size_t map_len;
  uint64_t code_len;
  uint64_t eff_out_len;
  uint64_t eff_max_depth;
};
static constexpr size_t LK_JIT_CACHE_CAP = 64u;
static pthread_mutex_t g_jit_cache_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkJitCacheEntry g_jit_cache[LK_JIT_CACHE_CAP];
static size_t g_jit_cache_len = 0u;

static inline bool lk_is_debug(void) {
  const char* dbg = getenv("LK_SWAP_DEBUG");
  return dbg && dbg[0] && dbg[0] != '0';
}

static inline lean_object* lk_extract_tc_env(void* tc) {
  if (!tc) return nullptr;
  void* st = *(void* const*)((const char*)tc + 8);
  if (!st) return nullptr;
  lean_object* env = *(lean_object* const*)st;
  if (!env || lean_is_scalar(env) || lean_obj_tag(env) != 0u || lean_ctor_num_objs(env) < 4u) {
    return nullptr;
  }
  lean_object* cmap = lean_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  if (!cmap || lean_is_scalar(cmap) || lean_obj_tag(cmap) != 0u || lean_ctor_num_objs(cmap) < 2u) {
    return nullptr;
  }
  return env;
}

/* Synchronized forcing of lazy ImportedTree thunks along a single Name's path. */
static void lk_force_imported_tree_for_name(lean_object* iconsts, u64 name_obj) {
  if (!iconsts || lean_is_scalar(iconsts) || lean_ctor_num_objs(iconsts) < 2u) return;
  lean_object* root_tree = lean_ctor_get(iconsts, 1u);
  if (!root_tree || lean_is_scalar(root_tree)) return;
  u64 path[LK_H_MAX_NAME_DEPTH];
  u64 cur = name_obj;
  u64 depth = 0ULL;
  while (cur != LK_H_NAME_ANON && !lean_is_scalar((lean_object*)(uintptr_t)cur) &&
         depth < (u64)LK_H_MAX_NAME_DEPTH) {
    path[depth++] = cur;
    cur = (u64)(uintptr_t)lean_ctor_get((lean_object*)(uintptr_t)cur, 0u);
  }
  if (cur != LK_H_NAME_ANON) return;
  lean_object* tr = root_tree;
  u64 idx = depth;
  while (tr && !lean_is_scalar(tr)) {
    u32 tag = lean_obj_tag(tr);
    if (tag == LK_H_ITREE_MOD || idx == 0ULL) break;
    if (tag != LK_H_ITREE_MERGED && tag != LK_H_ITREE_LAZY) break;
    lean_object* cs = lean_ctor_get(tr, 2u);
    if (tag == LK_H_ITREE_LAZY) {
      if (!cs || lean_is_scalar(cs) || lean_obj_tag(cs) != LK_H_TAG_THUNK) break;
      /* Synchronized acquire/force via Lean's own thunk runtime. */
      cs = lean_thunk_get(cs);
    }
    if (!cs || lean_is_scalar(cs)) break;
    u64 next_t = lk_ro_trie_find_child((u64)(uintptr_t)cs, path[idx - 1ULL], 1u);
    if (next_t == 0ULL) break;
    tr = (lean_object*)(uintptr_t)next_t;
    idx--;
  }
}

static void lk_force_imported_tree_for_pins(
    lean_object* iconsts, const LkPinEntry* pins, u64 num_pins) {
  for (u64 pi = 0; pi < num_pins; pi++) {
    lk_force_imported_tree_for_name(iconsts, pins[pi].name_obj);
  }
  __atomic_thread_fence(__ATOMIC_ACQUIRE);
}

/* Drain expr_stk[0..sp) enqueuing Expr.const.declName and Expr.proj.typeName into vis. */
static bool lk_force_drain_expr_stk(
    u64* stk, u64 expr_cap, u64 sp, u64* vis, u64 vis_cap, u64* vis_len, u64* steps) {
  while (sp > 0ULL) {
    if (*steps >= 5000000ULL) return false;
    (*steps)++;
    u64 e = stk[--sp];
    if (lk_ro_is_ptr(e) == 0u) return false;
    u32 tag = lk_ro_obj_tag(e);
    if (tag == LK_H_EXPR_BVAR || tag == LK_H_EXPR_SORT || tag == LK_H_EXPR_LIT) continue;
    if (tag == LK_H_EXPR_FVAR || tag == LK_H_EXPR_MVAR) return false;
    if (tag == LK_H_EXPR_CONST) {
      if (lk_ro_vis_enqueue((u64)(uintptr_t)vis, vis_cap, (u64)(uintptr_t)vis_len,
                            lk_ro_ctor_get(e, 0u)) == 0u) return false;
      continue;
    }
    if (tag == LK_H_EXPR_APP) {
      if (expr_cap - sp < 2ULL) return false;
      stk[sp++] = lk_ro_ctor_get(e, 0u);
      stk[sp++] = lk_ro_ctor_get(e, 1u);
      continue;
    }
    if (tag == LK_H_EXPR_LAM || tag == LK_H_EXPR_FORALLE) {
      if (expr_cap - sp < 2ULL) return false;
      stk[sp++] = lk_ro_ctor_get(e, 1u);
      stk[sp++] = lk_ro_ctor_get(e, 2u);
      continue;
    }
    if (tag == LK_H_EXPR_LETE) {
      if (expr_cap - sp < 3ULL) return false;
      stk[sp++] = lk_ro_ctor_get(e, 1u);
      stk[sp++] = lk_ro_ctor_get(e, 2u);
      stk[sp++] = lk_ro_ctor_get(e, 3u);
      continue;
    }
    if (tag == LK_H_EXPR_MDATA) {
      if (sp >= expr_cap) return false;
      stk[sp++] = lk_ro_ctor_get(e, 1u);
      continue;
    }
    if (tag == LK_H_EXPR_PROJ) {
      if (lk_ro_vis_enqueue((u64)(uintptr_t)vis, vis_cap, (u64)(uintptr_t)vis_len,
                            lk_ro_ctor_get(e, 0u)) == 0u) return false;
      if (sp >= expr_cap) return false;
      stk[sp++] = lk_ro_ctor_get(e, 2u);
      continue;
    }
    return false;
  }
  return true;
}

/* Pre-force every lazy ImportedTree thunk transitively referenced by proof_o (mirroring
 * lk_ro_check_expr_std3's full BFS: Expr.const, Expr.proj.typeName, InductiveVal.{all,ctors},
 * ConstructorVal.induct, RecursorVal.{all,rules[].ctor}, and cinfo exprs). */
static void lk_force_imported_tree_for_expr(
    lean_object* env, lean_object* proof_o, LkTlsBuffers& tls) {
  if (!env || !proof_o || lean_is_scalar(proof_o)) return;
  lean_object* cmap = lean_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  if (!cmap || lean_is_scalar(cmap)) return;
  lean_object* iconsts = lean_ctor_get(cmap, LK_H_CMAP_IMPORTED_IDX);
  if (!iconsts || lean_is_scalar(iconsts) || lean_ctor_num_objs(iconsts) < 2u) return;

  u64* stk = tls.pg_expr_stk.data();
  u64 expr_cap = (u64)tls.pg_expr_stk.size();
  u64* vis = tls.pg_vis_buf.data();
  u64 vis_cap = (u64)tls.pg_vis_buf.size();
  u64* path_buf = tls.wl_pairs.data();
  if (!stk || expr_cap == 0ULL || !vis || vis_cap == 0ULL || !path_buf || tls.wl_pairs.size() < 64u) {
    return;
  }

  u64 vis_len = 0ULL;
  u64 steps = 0ULL;
  stk[0] = (u64)(uintptr_t)proof_o;
  if (!lk_force_drain_expr_stk(stk, expr_cap, 1ULL, vis, vis_cap, &vis_len, &steps)) return;
  u64 vis_head = 0ULL;
  while (vis_head < vis_len && steps < 5000000ULL) {
    steps++;
    u64 nm = vis[vis_head++];
    u64 ci = lk_ro_env_find((u64)(uintptr_t)env, nm, (u64)(uintptr_t)path_buf, 64ULL);
    if (ci == 0ULL) {
      lk_force_imported_tree_for_name(iconsts, nm);
      __atomic_thread_fence(__ATOMIC_ACQUIRE);
      ci = lk_ro_env_find((u64)(uintptr_t)env, nm, (u64)(uintptr_t)path_buf, 64ULL);
    }
    if (ci == 0ULL || lk_ro_cinfo_is_safe_decl(ci) == 0u) return;
    if (lk_ro_enqueue_cinfo_names(ci, (u64)(uintptr_t)vis, vis_cap, (u64)(uintptr_t)&vis_len) == 0u) {
      return;
    }
    u64 sp = 0ULL;
    if (lk_ro_push_cinfo_exprs(ci, (u64)(uintptr_t)stk, expr_cap, (u64)(uintptr_t)&sp) == 0u) {
      return;
    }
    if (!lk_force_drain_expr_stk(stk, expr_cap, sp, vis, vis_cap, &vis_len, &steps)) return;
  }
  __atomic_thread_fence(__ATOMIC_ACQUIRE);
}

static bool lk_verify_pins_cached(
    lean_object* env, const LkPinEntry* pins, u64 num_pins, LkHookWorklist* wl) {
  lean_object* cmap = lean_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  lean_object* local_root = lean_ctor_get(cmap, LK_H_CMAP_LOCAL_IDX);
  lean_object* iconsts = lean_ctor_get(cmap, LK_H_CMAP_IMPORTED_IDX);
  if (!iconsts || lean_is_scalar(iconsts) || lean_ctor_num_objs(iconsts) < 2u) {
    return false;
  }
  u64 k_local = (u64)(uintptr_t)local_root;
  u64 k_iconsts = (u64)(uintptr_t)iconsts;
  u64 k_cache = (u64)(uintptr_t)lean_ctor_get(iconsts, 0u);
  u64 k_tree = (u64)(uintptr_t)lean_ctor_get(iconsts, 1u);

  {
    LkMutexLock lk(&g_env_cache_mtx);
    for (size_t i = 0; i < g_env_cache_len; i++) {
      if (g_env_cache[i].cmap == cmap &&
          g_env_cache[i].local_root == k_local &&
          g_env_cache[i].iconsts == k_iconsts &&
          g_env_cache[i].cache_opt == k_cache &&
          g_env_cache[i].tree == k_tree &&
          g_env_cache[i].verified_pins >= num_pins) {
        return true;
      }
    }
  }

  /* 1. Force any lazy ImportedTree thunks along pinned paths with release-acquire fence. */
  lk_force_imported_tree_for_pins(iconsts, pins, num_pins);

  /* 2. Verify EVERY pin via lean_environment_find (checks map2 AND ImportedConsts.cache? so
   *    a tampered LookupCache cannot split-view bypass EnvPinned). */
  for (u64 pi = 0; pi < num_pins; pi++) {
    lean_object* nm_obj = (lean_object*)(uintptr_t)pins[pi].name_obj;
    lean_inc(env);
    lean_inc(nm_obj);
    LkExprRet opt(lean_environment_find(env, nm_obj));
    if (!opt.m_obj || lean_is_scalar(opt.m_obj) || lean_obj_tag(opt.m_obj) != LK_H_OPT_SOME) {
      return false;
    }
    lean_object* got_ci = lean_ctor_get(opt.m_obj, 0u);
    if (lk_ro_check_pin_entry(
            (u64)(uintptr_t)got_ci, pins[pi].expected_cinfo,
            pins[pi].pin_kind, (u64)(uintptr_t)wl) == 0u) {
      return false;
    }
  }

  /* 3. Verify read-only C0 EnvPinned across map2 + map1.tree. */
  if (lk_ro_verify_env_pinned(
          (u64)(uintptr_t)env, (u64)(uintptr_t)pins,
          num_pins, (u64)(uintptr_t)wl) == 0u) {
    return false;
  }

  LkMutexLock lk(&g_env_cache_mtx);
  for (size_t i = 0; i < g_env_cache_len; i++) {
    if (g_env_cache[i].cmap == cmap &&
        g_env_cache[i].local_root == k_local &&
        g_env_cache[i].iconsts == k_iconsts &&
        g_env_cache[i].cache_opt == k_cache &&
        g_env_cache[i].tree == k_tree) {
      if (num_pins > g_env_cache[i].verified_pins) {
        g_env_cache[i].verified_pins = num_pins;
      }
      return true;
    }
  }
  lean_inc(cmap);
  size_t slot = (g_env_cache_len < LK_ENV_CACHE_CAP) ? g_env_cache_len++ : g_env_cache_next;
  if (slot < g_env_cache_len && g_env_cache[slot].cmap != nullptr) {
    lean_dec(g_env_cache[slot].cmap);
  }
  g_env_cache[slot] = { cmap, k_local, k_iconsts, k_cache, k_tree, num_pins };
  g_env_cache_next = (slot + 1u) % LK_ENV_CACHE_CAP;
  return true;
}

static bool lk_verify_env_pinned_cached(lean_object* env, LkHookWorklist* wl) {
  return lk_verify_pins_cached(env, g_cfg.pins, g_cfg.num_pins, wl);
}

/* Linear O(N) encodeBytesNat -> canonical Lean Nat via scalar (len <= 7) or GMP import (len >= 8). */
static lean_object* lk_bytes_to_nat(const uint8_t* buf, uint64_t len,
                                    LkHeapBuf<u8>& scratch) {
  if (len <= 7ULL) {
    uint64_t val = 1ULL << (len * 8ULL);
    for (uint64_t j = 0; j < len; j++) {
      val |= ((uint64_t)buf[j]) << (j * 8ULL);
    }
    return lean_box((size_t)val);
  }
  if (!scratch.resize((size_t)len + 1u)) {
    return nullptr;
  }
  if (len > 0ULL) {
    memcpy(scratch.data(), buf, (size_t)len);
  }
  scratch.data()[(size_t)len] = 1u;
  LkMpzGuard mg;
  __gmpz_import(&mg.z, (size_t)len + 1u, -1, 1u, 0, 0u, scratch.data());
  return lean_alloc_mpz(&mg.z);
}

static LkExprRet lk_mk_res_ok_from_nat_exprs(LkExprRet rc_expr, LkExprRet out_expr) {
  lean_inc(g_expr_prod_mk_nat_nat);
  lean_object* pair1 = lean_expr_mk_app(g_expr_prod_mk_nat_nat, rc_expr.release());
  lean_object* pair2 = lean_expr_mk_app(pair1, out_expr.release());
  lean_inc(g_expr_res_ok_prod_nat_nat);
  return LkExprRet(lean_expr_mk_app(g_expr_res_ok_prod_nat_nat, pair2));
}

static LkExprRet lk_mk_res_ok_expr(uint64_t rc, const uint8_t* out_buf, uint64_t out_len,
                                   LkHeapBuf<u8>& nat_tmp) {
  lean_object* out_nat = lk_bytes_to_nat(out_buf, out_len, nat_tmp);
  if (!out_nat) {
    return LkExprRet(nullptr);
  }
  lean_object* rc_nat = lean_uint64_to_nat(rc);
  lean_object* rc_lit = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(rc_lit, 0, rc_nat);
  LkExprRet rc_expr(lean_expr_mk_lit(rc_lit));

  lean_object* out_lit = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(out_lit, 0, out_nat);
  LkExprRet out_expr(lean_expr_mk_lit(out_lit));

  return lk_mk_res_ok_from_nat_exprs(
      static_cast<LkExprRet&&>(rc_expr), static_cast<LkExprRet&&>(out_expr));
}

static lean_object* lk_strip_mdata(lean_object* e) {
  while (e && !lean_is_scalar(e) && lean_obj_tag(e) == LK_H_EXPR_MDATA) {
    e = lean_ctor_get(e, 1u);
  }
  return e;
}

static LkExprRet lk_normalize_nat_arg(void* tc, lean_object* raw_arg) {
  lean_object* fast = lk_strip_mdata(raw_arg);
  if (fast && !lean_is_scalar(fast)) {
    u32 tg = lean_obj_tag(fast);
    if (tg == LK_H_EXPR_LIT) {
      lean_object* lit = lean_ctor_get(fast, 0u);
      if (lit && !lean_is_scalar(lit) && lean_obj_tag(lit) == LK_H_LIT_NAT) {
        lean_inc(fast);
        return LkExprRet(fast);
      }
    } else if (tg == LK_H_EXPR_CONST) {
      lean_object* nm = lean_ctor_get(fast, 0u);
      lean_object* us = lean_ctor_get(fast, 1u);
      if ((u64)(uintptr_t)us == LK_H_LIST_NIL &&
          lk_ro_name_eq((u64)(uintptr_t)nm, (u64)(uintptr_t)g_nm_Nat_zero) != 0u) {
        lean_inc(g_expr_lit_zero);
        return LkExprRet(g_expr_lit_zero);
      }
    }
  }
  LkExprRet wh = lk_tc_whnf(tc, &raw_arg);
  if (!wh.m_obj || lean_is_scalar(wh.m_obj)) {
    return LkExprRet(nullptr);
  }
  u32 wtag = lean_obj_tag(wh.m_obj);
  if (wtag == LK_H_EXPR_CONST) {
    lean_object* nm = lean_ctor_get(wh.m_obj, 0u);
    lean_object* us = lean_ctor_get(wh.m_obj, 1u);
    if ((u64)(uintptr_t)us == LK_H_LIST_NIL &&
        lk_ro_name_eq((u64)(uintptr_t)nm, (u64)(uintptr_t)g_nm_Nat_zero) != 0u) {
      lean_inc(g_expr_lit_zero);
      return LkExprRet(g_expr_lit_zero);
    }
  } else if (wtag == LK_H_EXPR_LIT) {
    lean_object* lit = lean_ctor_get(wh.m_obj, 0u);
    if (lit && !lean_is_scalar(lit) && lean_obj_tag(lit) == LK_H_LIT_NAT) {
      return wh;
    }
  }
  return LkExprRet(nullptr);
}

#ifdef LK_MODE_SHADOW
static LkExprRet lk_normalize_res_ok_struct(void* tc, lean_object* wreal_obj) {
  lean_object* e = lk_strip_mdata(wreal_obj);
  if (!e || lean_is_scalar(e) || lean_obj_tag(e) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* f1 = lk_strip_mdata(lean_ctor_get(e, 0u));
  lean_object* pair_raw = lean_ctor_get(e, 1u);
  if (!f1 || lean_is_scalar(f1) || lean_obj_tag(f1) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* h_ok = lk_strip_mdata(lean_ctor_get(f1, 0u));
  if (!h_ok || lean_is_scalar(h_ok) || lean_obj_tag(h_ok) != LK_H_EXPR_CONST) {
    return LkExprRet(nullptr);
  }
  if ((u64)(uintptr_t)lean_ctor_get(h_ok, 1u) != LK_H_LIST_NIL ||
      lk_ro_name_eq((u64)(uintptr_t)lean_ctor_get(h_ok, 0u), (u64)(uintptr_t)g_nm_Res_ok) == 0u) {
    return LkExprRet(nullptr);
  }
  LkExprRet pair_wh = lk_tc_whnf(tc, &pair_raw);
  lean_object* p4 = lk_strip_mdata(pair_wh.m_obj);
  if (!p4 || lean_is_scalar(p4) || lean_obj_tag(p4) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* p3 = lk_strip_mdata(lean_ctor_get(p4, 0u));
  if (!p3 || lean_is_scalar(p3) || lean_obj_tag(p3) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* p2 = lk_strip_mdata(lean_ctor_get(p3, 0u));
  if (!p2 || lean_is_scalar(p2) || lean_obj_tag(p2) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* p1 = lk_strip_mdata(lean_ctor_get(p2, 0u));
  if (!p1 || lean_is_scalar(p1) || lean_obj_tag(p1) != LK_H_EXPR_APP) return LkExprRet(nullptr);
  lean_object* h_pmk = lk_strip_mdata(lean_ctor_get(p1, 0u));
  if (!h_pmk || lean_is_scalar(h_pmk) || lean_obj_tag(h_pmk) != LK_H_EXPR_CONST) {
    return LkExprRet(nullptr);
  }
  if (lk_ro_name_eq((u64)(uintptr_t)lean_ctor_get(h_pmk, 0u), (u64)(uintptr_t)g_nm_Prod_mk) == 0u) {
    return LkExprRet(nullptr);
  }
  LkExprRet rc_norm = lk_normalize_nat_arg(tc, lean_ctor_get(p3, 1u));
  if (!rc_norm.m_obj) return LkExprRet(nullptr);
  LkExprRet out_norm = lk_normalize_nat_arg(tc, lean_ctor_get(p4, 1u));
  if (!out_norm.m_obj) return LkExprRet(nullptr);
  return lk_mk_res_ok_from_nat_exprs(
      static_cast<LkExprRet&&>(rc_norm), static_cast<LkExprRet&&>(out_norm));
}
#endif

static void lk_debug_env_unpinned(lean_object* env, LkHookWorklist* wl) {
  if (!lk_is_debug()) return;
  u64 path[LK_H_MAX_NAME_DEPTH];
  for (u64 pi = 0; pi < g_cfg.num_pins; pi++) {
    u64 got = lk_ro_env_find((u64)(uintptr_t)env, g_cfg.pins[pi].name_obj,
                             (u64)(uintptr_t)path, LK_H_MAX_NAME_DEPTH);
    if (got == 0ULL) {
      fprintf(stderr, "LK_SWAP_DEBUG pin[%llu] env_find=0\n", (unsigned long long)pi);
      return;
    }
    if (lk_ro_check_pin_entry(got, g_cfg.pins[pi].expected_cinfo,
                              g_cfg.pins[pi].pin_kind, (u64)(uintptr_t)wl) == 0u) {
      lean_object* g_ci = (lean_object*)(uintptr_t)got;
      lean_object* e_ci = (lean_object*)(uintptr_t)g_cfg.pins[pi].expected_cinfo;
      fprintf(stderr, "LK_SWAP_DEBUG pin[%llu] check_pin=0 got_tag=%u exp_tag=%u kind=%u\n",
              (unsigned long long)pi,
              (!g_ci || lean_is_scalar(g_ci)) ? 999u : (unsigned)lean_obj_tag(g_ci),
              (!e_ci || lean_is_scalar(e_ci)) ? 999u : (unsigned)lean_obj_tag(e_ci),
              (unsigned)g_cfg.pins[pi].pin_kind);
      return;
    }
  }
}

/* Out-of-line slow path so recursive __wrap_whnf_core keeps a tiny stack frame (< 128 B). */
[[gnu::noinline]] static LkExprRet lk_whnf_core_hook_slow(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj,
    lean_object* fn, lean_object* a0, lean_object* a1, lean_object* a2, lean_object* a3,
    bool* handled) {
  (void)cheap_rec;
  (void)cheap_proj;
  *handled = false;
  LkInHookGuard in_hook;

  /* 1. O(1) groundness check BEFORE EnvPinned or tc.whnf (prevents work on open terms). */
  if (lk_ro_expr_is_ground((u64)(uintptr_t)(*e_ptr)) == 0u) {
    return LkExprRet(nullptr);
  }

  lean_object* env = lk_extract_tc_env(tc);
  if (!env) {
    return LkExprRet(nullptr);
  }

  static thread_local LkTlsBuffers tls;
  if (!tls.wl_pairs.data() || tls.wl_pairs.size() < 2u) {
    return LkExprRet(nullptr);
  }
  LkHookWorklist wl;
  wl.pairs = tls.wl_pairs.data();
  wl.cap_pairs = tls.wl_pairs.size() / 2u;
  wl.max_steps = 1000000ULL;

  /* 2. Check cached EnvPinned + LookupCache parity BEFORE eager tc.whnf(raw_args[i]). */
  if (!lk_verify_env_pinned_cached(env, &wl)) {
    __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
    lk_debug_env_unpinned(env, &wl);
    return LkExprRet(nullptr);
  }

  /* 3. Normalize 4 Nat arguments with full RAII exception safety. */
  lean_object* raw_args[4] = { a0, a1, a2, a3 };
  LkExprRet norm_args[4];
  for (int i = 0; i < 4; i++) {
    norm_args[i] = lk_normalize_nat_arg(tc, raw_args[i]);
    if (!norm_args[i].m_obj) {
      return LkExprRet(nullptr);
    }
  }

  lean_inc(fn);
  lean_object* app1 = lean_expr_mk_app(fn, norm_args[0].release());
  lean_object* app2 = lean_expr_mk_app(app1, norm_args[1].release());
  lean_object* app3 = lean_expr_mk_app(app2, norm_args[2].release());
  LkExprRet norm_app(lean_expr_mk_app(app3, norm_args[3].release()));

  /* 4. O(1) trigger recognition & payload sizing (no redundant EnvPinned scan). */
  LkLqb0Scratch sc;
  memset(&sc, 0, sizeof(sc));
  u32 trig_err = lk_ro_recognize_trigger(
      (u64)(uintptr_t)norm_app.m_obj, g_cfg.run_safe_lqb0_name, (u64)(uintptr_t)&sc.trig);
  if (trig_err != LK_HOOK_ERR_OK) {
    __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  u64 prog_len = 0ULL, in_len = 0ULL;
  if (lk_ro_sized_bytes_len(sc.trig.prog_nat, (u64)(uintptr_t)&prog_len) == 0u ||
      lk_ro_sized_bytes_len(sc.trig.inbuf_nat, (u64)(uintptr_t)&in_len) == 0u ||
      prog_len > LK_LQB0_MAX_BUF_LEN || in_len > LK_LQB0_MAX_BUF_LEN ||
      sc.trig.scr_len > LK_LQB0_MAX_ARENA_LEN) {
    __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  const u64 max_work_cap = LK_LQB0_MAX_ARENA_LEN + 1048576ULL;
  u64 prog_cap = (prog_len > 0ULL) ? prog_len : 1ULL;
  u64 in_cap = (in_len > 0ULL) ? in_len : 1ULL;
  u64 work_cap = in_len + sc.trig.scr_len + 65536ULL;
  if (work_cap < 4096ULL) work_cap = 4096ULL;
  if (work_cap > max_work_cap) work_cap = max_work_cap;

  if (!tls.prog_buf.resize((size_t)prog_cap) || !tls.in_buf.resize((size_t)in_cap)) {
    return LkExprRet(nullptr);
  }
  if (tls.work_buf.size() < (size_t)work_cap) {
    if (!tls.work_buf.resize((size_t)work_cap)) {
      return LkExprRet(nullptr);
    }
  } else {
    work_cap = (u64)tls.work_buf.size();
    if (work_cap > max_work_cap) work_cap = max_work_cap;
  }

  /* 5. Verified C0 lk_hook_eval_ro with working work_buf growth on LK_HOOK_ERR_BUF_OVERFLOW. */
  LkHookOut out;
  memset(&out, 0, sizeof(out));
  u32 eval_ok = 0u;
  for (;;) {
    sc.prog_buf = tls.prog_buf.data();
    sc.prog_cap = prog_cap;
    sc.prog_len = 0ULL;
    sc.in_buf = tls.in_buf.data();
    sc.in_cap = in_cap;
    sc.in_len = 0ULL;
    sc.work_buf = tls.work_buf.data();
    sc.work_cap = work_cap;
    sc.cfg_scr_len = 0ULL;
    sc.cfg_fuel = 0ULL;
    sc.cfg_work_len = 0ULL;
    sc.out_off = 0ULL;
    memset(&out, 0, sizeof(out));

    uint64_t t_vm0 = lk_mono_ns();
    eval_ok = lk_hook_eval_ro(
        (u64)(uintptr_t)env, (u64)(uintptr_t)norm_app.m_obj,
        (u64)(uintptr_t)&g_cfg, (u64)(uintptr_t)&wl,
        (u64)(uintptr_t)&sc, (u64)(uintptr_t)&out);
    uint64_t t_vm1 = lk_mono_ns();
    if (t_vm1 >= t_vm0) {
      __atomic_fetch_add(&g_lk_corevm_exec_ns, t_vm1 - t_vm0, __ATOMIC_RELAXED);
    }
    if (eval_ok == 0u && out.err_code == LK_HOOK_ERR_BUF_OVERFLOW && work_cap < max_work_cap) {
      u64 next_cap = (work_cap <= max_work_cap / 2ULL) ? (work_cap * 2ULL) : max_work_cap;
      if (!tls.work_buf.resize((size_t)next_cap)) break;
      work_cap = next_cap;
      __atomic_fetch_add(&g_lk_buf_grow_cnt, 1ULL, __ATOMIC_RELAXED);
      continue;
    }
    break;
  }

  if (eval_ok == 1u && out.ok == 1u && out.err_code == LK_HOOK_ERR_OK) {
    if (sc.out_off > work_cap || out.out_len > work_cap - sc.out_off) {
      __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
      return LkExprRet(nullptr);
    }
    LkExprRet res_expr = lk_mk_res_ok_expr(
        out.rc, tls.work_buf.data() + sc.out_off, out.out_len, tls.nat_tmp);
    if (!res_expr.m_obj) {
      __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
      return LkExprRet(nullptr);
    }
#ifdef LK_MODE_SHADOW
    LkExprRet real_res = lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    LkExprRet wreal = lk_tc_whnf(tc, &real_res.m_obj);
    uint8_t def_ok = _ZN4lean12type_checker9is_def_eqERKNS_4exprES3_(
        tc, &wreal.m_obj, &res_expr.m_obj);
    LkExprRet norm_real = lk_normalize_res_ok_struct(tc, wreal.m_obj);
    u32 struct_ok = (norm_real.m_obj != nullptr)
        ? lk_ro_expr_eq((u64)(uintptr_t)norm_real.m_obj,
                        (u64)(uintptr_t)res_expr.m_obj, (u64)(uintptr_t)&wl)
        : 0u;
    if (lk_is_debug()) {
      fprintf(stderr, "LK_SHADOW_CMP cheap=(%u,%u) is_def_eq=%u struct_eq=%u\n",
              (unsigned)cheap_rec, (unsigned)cheap_proj, (unsigned)def_ok, (unsigned)struct_ok);
    }
    if (!def_ok || struct_ok == 0u) {
      fprintf(stderr, "LK_SHADOW_MISMATCH runSafeLqb0 rc=%llu out_len=%llu def_ok=%u struct_ok=%u\n",
              (unsigned long long)out.rc, (unsigned long long)out.out_len,
              (unsigned)def_ok, (unsigned)struct_ok);
      abort();
    }
    __atomic_fetch_add(&g_lk_shadow_match_cnt, 1ULL, __ATOMIC_RELAXED);
    *handled = true;
    return real_res;
#else
    if (lk_is_debug()) {
      lean_inc(res_expr.m_obj);
      LkExprRet rs(l_Lean_Expr_dbgToString___boxed(res_expr.m_obj));
      fprintf(stderr, "LK_SWAP_DEBUG hook_res=%s\n", lean_string_cstr(rs.m_obj));
    }
    __atomic_fetch_add(&g_lk_hook_hit_cnt, 1ULL, __ATOMIC_RELAXED);
    *handled = true;
    return res_expr;
#endif
  }

  __atomic_fetch_add(&g_lk_hook_reject_cnt, 1ULL, __ATOMIC_RELAXED);
  if (out.err_code == LK_HOOK_ERR_ENV_UNPINNED) {
    __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
  }
  if (lk_is_debug()) {
    fprintf(stderr, "LK_SWAP_DEBUG eval_ro ok=%u out.ok=%u out.err_code=%u\n",
            (unsigned)eval_ok, (unsigned)out.ok, (unsigned)out.err_code);
  }
  return LkExprRet(nullptr);
}

static uint64_t lk_fnv1a64(const uint8_t* data, size_t len) noexcept {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < len; i++) {
    h ^= (uint64_t)data[i];
    h *= 1099511628211ULL;
  }
  return h;
}

/* Minimal W^X Mode-V JIT compiler & program-bytes cache (NEVER RWX simultaneously!). */
static bool lk_jit_wp_get_or_compile(
    const uint8_t* prog_bytes, size_t prog_len, LkTlsBuffers& tls,
    void** out_code_map, uint64_t* out_eff_out_len, uint64_t* out_eff_max_depth,
    LkMmapGuard& transient_guard) {
  uint64_t h = lk_fnv1a64(prog_bytes, prog_len);
  {
    LkMutexLock lk(&g_jit_cache_mtx);
    for (size_t i = 0; i < g_jit_cache_len; i++) {
      if (g_jit_cache[i].prog_hash == h &&
          g_jit_cache[i].prog_len == prog_len &&
          (prog_len == 0u || memcmp(g_jit_cache[i].prog_bytes, prog_bytes, prog_len) == 0)) {
        *out_code_map = g_jit_cache[i].code_map;
        *out_eff_out_len = g_jit_cache[i].eff_out_len;
        *out_eff_max_depth = g_jit_cache[i].eff_max_depth;
        __atomic_fetch_add(&g_lk_wp_jit_cache_hit_cnt, 1ULL, __ATOMIC_RELAXED);
        return true;
      }
    }
  }

  /* Emit native code via verified C0 jitwpx64_emit / jitwpa64_emit (1-retry growth on 2/3). */
  u64 work_words = ((u64)prog_len >> 3ULL) + 16ULL;
  if (work_words < 256ULL) work_words = 256ULL;
  u64 code_cap = (u64)prog_len * 16ULL;
  if (code_cap < 4096ULL) code_cap = 4096ULL;
  if (code_cap >= (1ULL << 30)) code_cap = (1ULL << 30) - 1ULL;
  if (!tls.jit_work_buf.resize((size_t)work_words) || !tls.jit_code_buf.resize((size_t)code_cap)) {
    return false;
  }

  u64 st = 4ULL;
  for (int attempt = 0; attempt < 3; attempt++) {
    st = LK_JIT_WP_EMIT(
        (u64)(uintptr_t)prog_bytes, (u64)prog_len,
        (u64)(uintptr_t)tls.jit_code_buf.data(), code_cap,
        (u64)(uintptr_t)tls.jit_work_buf.data(), work_words * 8ULL);
    if (st == 2ULL) {
      u64 needed = tls.jit_work_buf.data()[0];
      if (needed == 0ULL || needed >= (1ULL << 30) || !tls.jit_code_buf.resize((size_t)needed)) {
        return false;
      }
      code_cap = needed;
      continue;
    }
    if (st == 3ULL) {
      u64 next_w = work_words * 2ULL;
      u64 min_w = ((u64)prog_len >> 3ULL) + 16ULL;
      if (next_w < min_w) next_w = min_w;
      if (next_w > (1ULL << 26) || !tls.jit_work_buf.resize((size_t)next_w)) {
        return false;
      }
      work_words = next_w;
      continue;
    }
    break;
  }
  if (st != 0ULL) {
    return false;
  }

  u64 total_bytes = tls.jit_work_buf.data()[0];
  u64 eff_out_len = tls.jit_work_buf.data()[1];
  u64 eff_max_depth = tls.jit_work_buf.data()[2];
  u64 valid_hdr = tls.jit_work_buf.data()[3];
  if (valid_hdr != 1ULL || total_bytes == 0ULL || total_bytes > code_cap ||
      total_bytes >= (1ULL << 30) || eff_out_len > LK_LQB0_MAX_BUF_LEN ||
      eff_max_depth > LK_LQB0_MAX_DEPTH) {
    return false;
  }

  /* Strict W^X: mmap(RW) -> memcpy -> mprotect(RX) (never PROT_WRITE|PROT_EXEC). */
  long ps = sysconf(_SC_PAGESIZE);
  size_t page_sz = (ps > 0) ? (size_t)ps : 4096u;
  size_t map_len = ((size_t)total_bytes + page_sz - 1u) & ~(page_sz - 1u);
  void* mem = mmap(nullptr, map_len, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mem == MAP_FAILED) {
    return false;
  }
  memcpy(mem, tls.jit_code_buf.data(), (size_t)total_bytes);
  if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
    munmap(mem, map_len);
    return false;
  }
#if defined(__aarch64__)
  __builtin___clear_cache((char*)mem, (char*)mem + total_bytes);
#endif

  LkMutexLock lk(&g_jit_cache_mtx);
  for (size_t i = 0; i < g_jit_cache_len; i++) {
    if (g_jit_cache[i].prog_hash == h &&
        g_jit_cache[i].prog_len == prog_len &&
        (prog_len == 0u || memcmp(g_jit_cache[i].prog_bytes, prog_bytes, prog_len) == 0)) {
      munmap(mem, map_len);
      *out_code_map = g_jit_cache[i].code_map;
      *out_eff_out_len = g_jit_cache[i].eff_out_len;
      *out_eff_max_depth = g_jit_cache[i].eff_max_depth;
      return true;
    }
  }
  if (g_jit_cache_len < LK_JIT_CACHE_CAP) {
    uint8_t* copy = (uint8_t*)malloc(prog_len > 0u ? prog_len : 1u);
    if (copy) {
      if (prog_len > 0u) memcpy(copy, prog_bytes, prog_len);
      g_jit_cache[g_jit_cache_len++] = {
          copy, prog_len, h, mem, map_len, total_bytes, eff_out_len, eff_max_depth
      };
      *out_code_map = mem;
      *out_eff_out_len = eff_out_len;
      *out_eff_max_depth = eff_max_depth;
      return true;
    }
  }
  transient_guard.ptr = mem;
  transient_guard.len = map_len;
  *out_code_map = mem;
  *out_eff_out_len = eff_out_len;
  *out_eff_max_depth = eff_max_depth;
  return true;
}

/* Stage T2 Mode-V Zero-SFI Native JIT slow path for 5-arg `runSafeLqb0Wp prog inBuf scrLen fuel h`.
 * Enforces:
 *   1. O(1) groundness on e and h + LkInHookGuard re-entrancy guard.
 *   2. Verified EnvPinned (incl. runSafeLqb0Wp, CallSafeWithin, std3 axioms) + LookupCache parity.
 *   3. Verified strictly read-only lk_hook_prepare_wp_ro (trigger + lk_ro_check_expr_std3 + EnvPinned).
 *   4. Empty-lctx fresh kernel type_checker verification that h : CallSafeWithin prog inBuf scrLen fuel.
 *   5. Verified jitwpx64_emit / jitwpa64_emit -> W^X mmap/mprotect -> 5-arg native call.
 * Fail-closed fallback to vanilla whnf_core on any failure. */
[[gnu::noinline]] static LkExprRet lk_whnf_core_wp_slow(
    void* tc, lean_object* const* e_ptr, uint8_t cheap_rec, uint8_t cheap_proj,
    lean_object* fn, lean_object* a0, lean_object* a1, lean_object* a2, lean_object* a3,
    lean_object* a4, bool* handled) {
  (void)cheap_rec;
  (void)cheap_proj;
  *handled = false;
  LkInHookGuard in_hook;

  /* 1. Fast O(1) ground check on both whole application and proof term h. */
  if (lk_ro_expr_is_ground((u64)(uintptr_t)(*e_ptr)) == 0u ||
      lk_ro_expr_is_ground((u64)(uintptr_t)a4) == 0u) {
    return LkExprRet(nullptr);
  }

  lean_object* env = lk_extract_tc_env(tc);
  if (!env) {
    return LkExprRet(nullptr);
  }

  static thread_local LkTlsBuffers tls;
  if (!tls.wl_pairs.data() || tls.wl_pairs.size() < 128u) {
    return LkExprRet(nullptr);
  }
  LkHookWorklist wl;
  wl.pairs = tls.wl_pairs.data();
  wl.cap_pairs = tls.wl_pairs.size() / 2u;
  wl.max_steps = 1000000ULL;

  /* 2. Cached EnvPinned + LookupCache parity for full WP pin set (incl. std3 axioms). */
  if (!lk_verify_pins_cached(env, g_wp_cfg.pins, g_wp_cfg.num_pins, &wl)) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  /* 3. Construct fresh empty-lctx kernel type_checker (immune to caller's lctx = [x : False]!). */
  LkFreshTypeChecker fresh_tc(env);
  lean_object* raw_args[4] = { a0, a1, a2, a3 };
  LkExprRet norm_args[4];
  try {
    for (int i = 0; i < 4; i++) {
      norm_args[i] = lk_normalize_nat_arg(fresh_tc.ptr(), raw_args[i]);
      if (!norm_args[i].m_obj) {
        __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
        return LkExprRet(nullptr);
      }
    }
  } catch (...) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  /* Rebuild normalized 5-arg application `runSafeLqb0Wp prog_lit inbuf_lit scr_lit fuel_lit h`. */
  lean_inc(fn);
  lean_inc(norm_args[0].m_obj);
  lean_object* app1 = lean_expr_mk_app(fn, norm_args[0].m_obj);
  lean_inc(norm_args[1].m_obj);
  lean_object* app2 = lean_expr_mk_app(app1, norm_args[1].m_obj);
  lean_inc(norm_args[2].m_obj);
  lean_object* app3 = lean_expr_mk_app(app2, norm_args[2].m_obj);
  lean_inc(norm_args[3].m_obj);
  lean_object* app4 = lean_expr_mk_app(app3, norm_args[3].m_obj);
  lean_inc(a4);
  LkExprRet norm_app(lean_expr_mk_app(app4, a4));

  /* 4. Lazily allocate proof-gate DFS scratch, force lazy ImportedTree thunks, run verified
   *    strictly read-only lk_hook_prepare_wp_ro (trigger + lk_ro_check_expr_std3 + EnvPinned). */
  if (tls.pg_expr_stk.size() < 131072u && !tls.pg_expr_stk.resize(131072u)) {
    return LkExprRet(nullptr);
  }
  if (tls.pg_vis_buf.size() < 16384u && !tls.pg_vis_buf.resize(16384u)) {
    return LkExprRet(nullptr);
  }
  lk_force_imported_tree_for_expr(env, a4, tls);

  LkProofGateScratch pg;
  memset(&pg, 0, sizeof(pg));
  pg.expr_stk = tls.pg_expr_stk.data();
  pg.expr_cap = (u64)tls.pg_expr_stk.size();
  pg.vis_buf = tls.pg_vis_buf.data();
  pg.vis_cap = (u64)tls.pg_vis_buf.size();
  pg.max_steps = 10000000ULL;
  pg.wl = wl;

  LkWpTrigger trig;
  memset(&trig, 0, sizeof(trig));
  u32 prep_rc = lk_hook_prepare_wp_ro(
      (u64)(uintptr_t)env, (u64)(uintptr_t)norm_app.m_obj,
      (u64)(uintptr_t)&g_wp_cfg, (u64)(uintptr_t)&pg, (u64)(uintptr_t)&trig);
  if (prep_rc != LK_HOOK_ERR_OK || trig.kind != LK_TRIG_RUN_SAFE_LQB0_WP) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    if (prep_rc == LK_HOOK_ERR_ENV_UNPINNED) {
      __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
    }
    if (lk_is_debug()) {
      fprintf(stderr, "LK_SWAP_DEBUG prepare_wp_ro failed rc=%u kind=%u\n",
              (unsigned)prep_rc, (unsigned)trig.kind);
    }
    return LkExprRet(nullptr);
  }

  /* 5. Empty-lctx kernel typecheck of h against `CallSafeWithin prog inBuf scrLen fuel`. */
  lean_inc(g_expr_call_safe_within);
  lean_object* c1 = lean_expr_mk_app(g_expr_call_safe_within, norm_args[0].release());
  lean_object* c2 = lean_expr_mk_app(c1, norm_args[1].release());
  lean_object* c3 = lean_expr_mk_app(c2, norm_args[2].release());
  LkExprRet expected_ty(lean_expr_mk_app(c3, norm_args[3].release()));

  bool proof_typed = false;
  try {
    lean_object* empty_lps = lean_box(0);
    LkExprRet h_ty = lk_tc_check(fresh_tc.ptr(), &a4, &empty_lps);
    if (h_ty.m_obj) {
      uint8_t eq_ok = _ZN4lean12type_checker9is_def_eqERKNS_4exprES3_(
          fresh_tc.ptr(), &h_ty.m_obj, &expected_ty.m_obj);
      proof_typed = (eq_ok != 0u);
    }
  } catch (...) {
    proof_typed = false;
  }
  if (!proof_typed) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    if (lk_is_debug()) {
      fprintf(stderr, "LK_SWAP_DEBUG wp empty-lctx typecheck failed\n");
    }
    return LkExprRet(nullptr);
  }

  /* 6. Decode SizedBytes prog and inBuf strictly read-only. */
  u64 prog_len = 0ULL, in_len = 0ULL;
  if (lk_ro_sized_bytes_len(trig.prog_nat, (u64)(uintptr_t)&prog_len) == 0u ||
      lk_ro_sized_bytes_len(trig.inbuf_nat, (u64)(uintptr_t)&in_len) == 0u ||
      prog_len > LK_LQB0_MAX_BUF_LEN || in_len > LK_LQB0_MAX_BUF_LEN ||
      trig.scr_len > LK_LQB0_MAX_ARENA_LEN) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }
  u64 prog_cap = (prog_len > 0ULL) ? prog_len : 1ULL;
  u64 in_cap = (in_len > 0ULL) ? in_len : 1ULL;
  if (!tls.prog_buf.resize((size_t)prog_cap) || !tls.in_buf.resize((size_t)in_cap)) {
    return LkExprRet(nullptr);
  }
  u64 got_prog_len = 0ULL, got_in_len = 0ULL;
  if (lk_ro_sized_bytes_copy(trig.prog_nat, (u64)(uintptr_t)tls.prog_buf.data(),
                             prog_cap, (u64)(uintptr_t)&got_prog_len) == 0u ||
      lk_ro_sized_bytes_copy(trig.inbuf_nat, (u64)(uintptr_t)tls.in_buf.data(),
                             in_cap, (u64)(uintptr_t)&got_in_len) == 0u ||
      got_prog_len != prog_len || got_in_len != in_len) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  /* 7. Compile (or lookup cached) W^X Mode-V native machine code & execute 5-arg ABI. */
  void* code_map = nullptr;
  uint64_t eff_out_len = 0ULL;
  uint64_t eff_max_depth = 0ULL;
  LkMmapGuard transient_guard;
  if (!lk_jit_wp_get_or_compile(
          tls.prog_buf.data(), (size_t)prog_len, tls,
          &code_map, &eff_out_len, &eff_max_depth, transient_guard)) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

  if (eff_out_len > LK_LQB0_MAX_ARENA_LEN - in_len ||
      trig.scr_len > LK_LQB0_MAX_ARENA_LEN - in_len - eff_out_len) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }
  u64 arena_len = in_len + eff_out_len + trig.scr_len;
  u64 frame_len = (eff_max_depth + 1ULL) * 2048ULL;
  if (!tls.jit_arena_buf.resize((size_t)(arena_len > 0ULL ? arena_len : 1ULL)) ||
      !tls.jit_frame_buf.resize((size_t)frame_len)) {
    return LkExprRet(nullptr);
  }

  using LkWpJitFn = uint64_t (*)(
      const uint8_t*, uint64_t, uint8_t*, uint64_t, uint8_t*);
  LkWpJitFn jit_fn = nullptr;
  static_assert(sizeof(jit_fn) == sizeof(void*), "function pointer size");
  memcpy(&jit_fn, &code_map, sizeof(jit_fn));

  uint64_t t_j0 = lk_mono_ns();
  uint64_t rc = jit_fn(
      tls.in_buf.data(), in_len,
      tls.jit_arena_buf.data(), arena_len,
      tls.jit_frame_buf.data());
  uint64_t t_j1 = lk_mono_ns();
  if (t_j1 >= t_j0) {
    __atomic_fetch_add(&g_lk_wp_jit_exec_ns, t_j1 - t_j0, __ATOMIC_RELAXED);
  }

  LkExprRet res_expr = lk_mk_res_ok_expr(
      rc, tls.jit_arena_buf.data() + in_len, eff_out_len, tls.nat_tmp);
  if (!res_expr.m_obj) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return LkExprRet(nullptr);
  }

#ifdef LK_MODE_SHADOW
  LkExprRet real_res = lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  LkExprRet wreal = lk_tc_whnf(tc, &real_res.m_obj);
  uint8_t def_ok = _ZN4lean12type_checker9is_def_eqERKNS_4exprES3_(
      tc, &wreal.m_obj, &res_expr.m_obj);
  LkExprRet norm_real = lk_normalize_res_ok_struct(tc, wreal.m_obj);
  u32 struct_ok = (norm_real.m_obj != nullptr)
      ? lk_ro_expr_eq((u64)(uintptr_t)norm_real.m_obj,
                      (u64)(uintptr_t)res_expr.m_obj, (u64)(uintptr_t)&wl)
      : 0u;
  if (!def_ok || struct_ok == 0u) {
    fprintf(stderr, "LK_SHADOW_MISMATCH runSafeLqb0Wp rc=%llu out_len=%llu def_ok=%u struct_ok=%u\n",
            (unsigned long long)rc, (unsigned long long)eff_out_len,
            (unsigned)def_ok, (unsigned)struct_ok);
    abort();
  }
  __atomic_fetch_add(&g_lk_shadow_match_cnt, 1ULL, __ATOMIC_RELAXED);
  __atomic_fetch_add(&g_lk_wp_shadow_match_cnt, 1ULL, __ATOMIC_RELAXED);
  *handled = true;
  return real_res;
#else
  __atomic_fetch_add(&g_lk_wp_jit_hit_cnt, 1ULL, __ATOMIC_RELAXED);
  *handled = true;
  return res_expr;
#endif
}

LkExprRet lk_wrap_whnf_core(
    void* tc, lean_object* const* e_ptr,
    uint8_t cheap_rec, uint8_t cheap_proj) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  if (g_lk_in_hook || !tc || !e_ptr || !*e_ptr) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }

  /* Fast O(1) structural pre-filter (stripping MData on spine) for:
   *   - 4-arg runSafeLqb0 [] (Stage T1 CoreVM)
   *   - 5-arg runSafeLqb0Wp [] (Stage T2 Mode-V Zero-SFI Native JIT) */
  lean_object* e4 = lk_strip_mdata(*e_ptr);
  if (!e4 || lean_is_scalar(e4) || lean_obj_tag(e4) != LK_H_EXPR_APP) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  lean_object* e3 = lk_strip_mdata(lean_ctor_get(e4, 0u));
  if (!e3 || lean_is_scalar(e3) || lean_obj_tag(e3) != LK_H_EXPR_APP) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  lean_object* e2 = lk_strip_mdata(lean_ctor_get(e3, 0u));
  if (!e2 || lean_is_scalar(e2) || lean_obj_tag(e2) != LK_H_EXPR_APP) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  lean_object* e1 = lk_strip_mdata(lean_ctor_get(e2, 0u));
  if (!e1 || lean_is_scalar(e1) || lean_obj_tag(e1) != LK_H_EXPR_APP) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  lean_object* head4 = lk_strip_mdata(lean_ctor_get(e1, 0u));
  if (!head4 || lean_is_scalar(head4)) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  u32 h4_tag = lean_obj_tag(head4);
  if (h4_tag == LK_H_EXPR_CONST) {
    if ((u64)(uintptr_t)lean_ctor_get(head4, 1u) != LK_H_LIST_NIL) {
      return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    }
    pthread_once(&g_cfg_once, lk_init_once);
    if (lk_ro_name_eq((u64)(uintptr_t)lean_ctor_get(head4, 0u), g_cfg.run_safe_lqb0_name) == 0u) {
      return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    }
    bool handled = false;
    LkExprRet res = lk_whnf_core_hook_slow(
        tc, e_ptr, cheap_rec, cheap_proj, head4,
        lean_ctor_get(e1, 1u), lean_ctor_get(e2, 1u),
        lean_ctor_get(e3, 1u), lean_ctor_get(e4, 1u),
        &handled);
    if (handled) {
      return res;
    }
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  if (h4_tag == LK_H_EXPR_APP) {
    lean_object* fn5 = lk_strip_mdata(lean_ctor_get(head4, 0u));
    if (!fn5 || lean_is_scalar(fn5) || lean_obj_tag(fn5) != LK_H_EXPR_CONST) {
      return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    }
    if ((u64)(uintptr_t)lean_ctor_get(fn5, 1u) != LK_H_LIST_NIL) {
      return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    }
    pthread_once(&g_cfg_once, lk_init_once);
    if (lk_ro_name_eq((u64)(uintptr_t)lean_ctor_get(fn5, 0u), g_wp_cfg.rsl_wp_name) == 0u) {
      return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
    }
    bool handled = false;
    LkExprRet res = lk_whnf_core_wp_slow(
        tc, e_ptr, cheap_rec, cheap_proj, fn5,
        lean_ctor_get(head4, 1u), lean_ctor_get(e1, 1u),
        lean_ctor_get(e2, 1u), lean_ctor_get(e3, 1u),
        lean_ctor_get(e4, 1u),
        &handled);
    if (handled) {
      return res;
    }
  }
  return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
}

extern "C" {

lean_object* __wrap_lean_add_decl(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg decl, b_lean_obj_arg cancel_tk) {
  __atomic_fetch_add(&g_lk_add_decl_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_add_decl(env, max_hb, max_rec_depth, decl, cancel_tk);
}

lean_object* __wrap_lean_kernel_check(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg cinfo) {
  __atomic_fetch_add(&g_lk_check_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_kernel_check(env, max_hb, max_rec_depth, cinfo);
}

lean_object* __wrap_lean_kernel_whnf(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg e) {
  __atomic_fetch_add(&g_lk_whnf_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_kernel_whnf(env, max_hb, max_rec_depth, e);
}

lean_object* __wrap_lean_kernel_is_def_eq(
    lean_object* env, size_t max_hb, size_t max_rec_depth,
    b_lean_obj_arg a, b_lean_obj_arg b) {
  __atomic_fetch_add(&g_lk_defeq_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_kernel_is_def_eq(env, max_hb, max_rec_depth, a, b);
}

#ifdef LK_WRAP_LK2B
uint8_t __wrap_lean_level_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
  __atomic_fetch_add(&g_lk_lvl_eq_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_level_eq(a, b);
}

uint8_t __wrap_lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b) {
  __atomic_fetch_add(&g_lk_expr_eq_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_expr_equal(a, b);
}

uint8_t __wrap_lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b) {
  __atomic_fetch_add(&g_lk_expr_eqv_cnt, 1ULL, __ATOMIC_RELAXED);
  return __real_lean_expr_eqv(a, b);
}
#endif

__attribute__((destructor)) static void lk_swapped_tc_report(void) {
  const char* rep = getenv("LK_SWAP_REPORT");
  if (rep != NULL && rep[0] != '\0' && rep[0] != '0') {
#define LK_LD(x) ((unsigned long long)__atomic_load_n(&(x), __ATOMIC_RELAXED))
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu whnf_core=%llu "
      "hook_hits=%llu hook_rejects=%llu shadow_matches=%llu err_env_unpinned=%llu buf_grows=%llu "
      "wp_jit_hits=%llu wp_jit_rejects=%llu wp_shadow_matches=%llu wp_jit_cache_hits=%llu "
      "corevm_us=%llu wp_jit_us=%llu"
#ifdef LK_WRAP_LK2B
      " lvl_eq=%llu expr_eq=%llu expr_eqv=%llu"
#endif
      "\n",
      LK_LD(g_lk_add_decl_cnt), LK_LD(g_lk_check_cnt), LK_LD(g_lk_whnf_cnt),
      LK_LD(g_lk_defeq_cnt), LK_LD(g_lk_whnf_core_cnt), LK_LD(g_lk_hook_hit_cnt),
      LK_LD(g_lk_hook_reject_cnt), LK_LD(g_lk_shadow_match_cnt),
      LK_LD(g_lk_err_env_unpinned_cnt), LK_LD(g_lk_buf_grow_cnt),
      LK_LD(g_lk_wp_jit_hit_cnt), LK_LD(g_lk_wp_jit_reject_cnt),
      LK_LD(g_lk_wp_shadow_match_cnt), LK_LD(g_lk_wp_jit_cache_hit_cnt),
      LK_LD(g_lk_corevm_exec_ns) / 1000ULL, LK_LD(g_lk_wp_jit_exec_ns) / 1000ULL
#ifdef LK_WRAP_LK2B
      , LK_LD(g_lk_lvl_eq_cnt), LK_LD(g_lk_expr_eq_cnt), LK_LD(g_lk_expr_eqv_cnt)
#endif
      );
#undef LK_LD
  }
}

} /* extern "C" */
EOF

  SHIM_DEFS=()
  [ "$WRAP_LK2B" -eq 1 ] && SHIM_DEFS+=("-DLK_WRAP_LK2B")
  [ "$MODE" = "shadow" ] && SHIM_DEFS+=("-DLK_MODE_SHADOW")
  "$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
    "${SHIM_DEFS[@]}" "${INC_FLAGS[@]}" -c "$SHIM_CPP" -o "$WORK_DIR/lk_kernel_shim.o"
  # Guard W5-P0-5: assert recursive __wrap_whnf_core allocates < 1024 B stack frame
  # (x86-64 `sub $imm,%rsp`, AArch64 `sub sp, sp, #imm` and pre-indexed `stp`/`str [sp, #-imm]!`)
  if command -v objdump >/dev/null 2>&1; then
    WRAP_SUB=0
    while IFS= read -r tok; do
      [ -n "$tok" ] && WRAP_SUB=$((WRAP_SUB + tok))
    done < <(objdump -d "$WORK_DIR/lk_kernel_shim.o" \
      | awk '/<__wrap__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb>:/,/^$/' \
      | sed -n \
          -e 's/.*sub[[:space:]]\+\$0x\([0-9a-fA-F]\+\),%rsp.*/0x\1/p' \
          -e 's/.*sub[[:space:]]\+sp,[[:space:]]*sp,[[:space:]]*#0x\([0-9a-fA-F]\+\).*/0x\1/p' \
          -e 's/.*sub[[:space:]]\+sp,[[:space:]]*sp,[[:space:]]*#\([0-9]\+\).*/\1/p' \
          -e 's/.*st[pr][[:space:]].*\[sp,[[:space:]]*#-0x\([0-9a-fA-F]\+\)\]!.*/0x\1/p' \
          -e 's/.*st[pr][[:space:]].*\[sp,[[:space:]]*#-\([0-9]\+\)\]!.*/\1/p')
    if [ "$WRAP_SUB" -ge 1024 ]; then
      echo "ERROR: __wrap_whnf_core stack frame too large ($WRAP_SUB bytes >= 1024)" >&2
      exit 1
    fi
  fi
  OBJS+=("$WORK_DIR/lk_kernel_shim.o")
fi

# 8. Compile user-supplied hook C sources and collect precompiled objects
for idx in "${!HOOK_SRCS[@]}"; do
  src="${HOOK_SRCS[$idx]}"
  if [ ! -f "$src" ]; then
    echo "ERROR: missing --hook-src file '$src'" >&2
    exit 2
  fi
  obj="$WORK_DIR/user_hook_${idx}.o"
  "$CC_BIN" -std=c11 -O2 -Wall -Wextra -fno-strict-aliasing "${INC_FLAGS[@]}" -c "$src" -o "$obj"
  OBJS+=("$obj")
done
for obj in "${HOOK_OBJS[@]}"; do
  if [ ! -f "$obj" ]; then
    echo "ERROR: missing --hook-obj file '$obj'" >&2
    exit 2
  fi
  OBJS+=("$obj")
done

# 9. Relink swapped `leanchecker` via `ld.lld`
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

# 11. Smoke verification (Init.Prelude replay + live runSafeLqb0 trigger hit check)
if [ "$MODE" = "smoke" ]; then
  SMOKE_ERR="$WORK_DIR/smoke.err"
  LEAN_PATH="$TC/lib/lean${LEAN_PATH:+:$LEAN_PATH}" \
    LK_SWAP_REPORT=1 \
    "$SWAPPED_LC" "$SMOKE_MODULE" 2>"$SMOKE_ERR" || {
      echo "ERROR: swapped leanchecker failed on ${SMOKE_MODULE}" >&2
      cat "$SMOKE_ERR" >&2
      exit 1
    }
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

  TRIG_LEAN="$WORK_DIR/LkSmokeTrig.lean"
  TRIG_OLEAN="$WORK_DIR/LkSmokeTrig.olean"
  TRIG_ERR="$WORK_DIR/smoke_trig.err"
  cat > "$TRIG_LEAN" <<'EOF'
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
open LeanQbe.T.Examples.LeanKernel.Accel

private def smokeMod0 : FlatMod0 :=
  { outLen := 4, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 8, code := [
        { op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x41 },
        { op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 },
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 },
        { op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }
      ]
    }] }

private def smokeProg : Nat := encodeMod0 smokeMod0
private def smokeIn : Nat := encodeBytesNat [1, 2, 3, 4]
private def smokeOut : Nat := encodeBytesNat [0x41, 0, 0, 0]

theorem lk_smoke_trig_ok :
    runSafeLqb0 smokeProg smokeIn 16 (2 ^ 6) = .ok (99, smokeOut) :=
  rfl
EOF
  (
    cd "$WORK_DIR"
    LEAN_PATH="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
      "$TC/bin/lean" --root="$WORK_DIR" -o "$TRIG_OLEAN" "$TRIG_LEAN"
  )
  LEAN_PATH="$WORK_DIR:$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
    LK_SWAP_REPORT=1 \
    "$SWAPPED_LC" LkSmokeTrig 2>"$TRIG_ERR" || {
      echo "ERROR: swapped leanchecker failed on LkSmokeTrig" >&2
      cat "$TRIG_ERR" >&2
      exit 1
    }
  HITS="$(sed -n 's/.*hook_hits=\([0-9]*\).*/\1/p' "$TRIG_ERR" | tail -n 1)"
  if [ -z "$HITS" ] || [ "$HITS" -eq 0 ]; then
    echo "ERROR: expected hook_hits > 0 during runSafeLqb0 trigger smoke check, got '${HITS}'" >&2
    cat "$TRIG_ERR" >&2
    exit 1
  fi

  WP_LEAN="$WORK_DIR/LkSmokeWpTrig.lean"
  WP_OLEAN="$WORK_DIR/LkSmokeWpTrig.olean"
  WP_ERR="$WORK_DIR/smoke_wp_trig.err"
  cat > "$WP_LEAN" <<'EOF'
import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
open LeanQbe.T.Examples.LeanKernel.Accel

private def smokeWpMod0 : FlatMod0 :=
  { outLen := 4, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 8, code := [
        { op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x41 },
        { op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 },
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 },
        { op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }
      ]
    }] }

private def smokeWpProg : Nat := encodeMod0 smokeWpMod0
private def smokeWpIn : Nat := encodeBytesNat [1, 2, 3, 4]
private def smokeWpOut : Nat := encodeBytesNat [0x41, 0, 0, 0]

private theorem lk_smoke_wp_safe : CallSafeWithin smokeWpProg smokeWpIn 16 (2 ^ 6) := rfl

theorem lk_smoke_wp_trig_ok :
    runSafeLqb0Wp smokeWpProg smokeWpIn 16 (2 ^ 6) lk_smoke_wp_safe = .ok (99, smokeWpOut) :=
  rfl
EOF
  (
    cd "$WORK_DIR"
    LEAN_PATH="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
      "$TC/bin/lean" --root="$WORK_DIR" -o "$WP_OLEAN" "$WP_LEAN"
  )
  LEAN_PATH="$WORK_DIR:$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
    LK_SWAP_REPORT=1 \
    "$SWAPPED_LC" LkSmokeWpTrig 2>"$WP_ERR" || {
      echo "ERROR: swapped leanchecker failed on LkSmokeWpTrig" >&2
      cat "$WP_ERR" >&2
      exit 1
    }
  WP_HITS="$(sed -n 's/.*wp_jit_hits=\([0-9]*\).*/\1/p' "$WP_ERR" | tail -n 1)"
  if [ -z "$WP_HITS" ] || [ "$WP_HITS" -eq 0 ]; then
    echo "ERROR: expected wp_jit_hits > 0 during runSafeLqb0Wp trigger smoke check, got '${WP_HITS}'" >&2
    cat "$WP_ERR" >&2
    exit 1
  fi
  echo "[build_swapped_toolchain] smoke PASS (${SMOKE_MODULE}: $(cat "$SMOKE_ERR"); LkSmokeTrig: $(cat "$TRIG_ERR"); LkSmokeWpTrig: $(cat "$WP_ERR"))"
fi
