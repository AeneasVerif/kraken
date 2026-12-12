#!/usr/bin/env bash
# Portable ld.lld swap-in relinker for Lean 4.37.0 kernel verification.
#
# Resolves Lean sysroot (`LEAN_SYSROOT` or `lean --print-prefix`) and toolchain binaries dynamically
# (zero hardcoded personal paths). Produces an isolated shadow/swapped toolchain copy where
# `bin/leanchecker` is statically relinked with `ld.lld --wrap=_ZN4lean12type_checker9whnf_coreERKNS_4exprEbb`
# (plus kernel stats wrappers), compiling the verified C0->C99 `lkHookDispatchMod` hook and trusted
# `EnvPinned` DAG snapshot with `-fno-strict-aliasing`.
#
# Modes:
#   --mode shadow : Differential shadow-check: runs BOTH `lk_hook_eval_ro` and `__real_whnf_core`
#                   and verifies exact structural equality (`lk_ro_expr_eq`), aborting on mismatch.
#   --mode swap   : Fast swap-in: short-circuits `__real_whnf_core` whenever `lk_hook_eval_ro`
#                   succeeds (`out.ok == 1`), constructing `Res.ok (Prod.mk rc outBuf)`.
#   --mode smoke  : Builds `--mode swap` in a temporary directory and runs live kernel replay on
#                   both `--smoke-module` (`Init.Prelude`) and a live `runSafeLqb0` trigger check,
#                   verifying `add_decl > 0` and `hook_hits > 0`.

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
  *) echo "ERROR: invalid --mode '$MODE' (expected shadow|swap|smoke)" >&2; exit 2 ;;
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
  if [ ! -f "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/LeanKernel/Accel/Hook/Dispatch.olean" ]; then
    echo "ERROR: missing Dispatch.olean; build LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert first" >&2
    exit 1
  fi

  EMIT_ENV_DIR="$WORK_DIR"
  (
    cd "$REPO_ROOT"
    LK_EMIT_DIR="$EMIT_ENV_DIR" lake env lean --stdin <<'EOF'
import Lean
import LeanQbe.T.PrintC
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec

open Lean LeanQbe.T LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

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
  match PrintC.ppTModule lkHookDispatchMod with
  | .ok s => IO.FS.writeFile s!"{dir}/lk_hook.c" s
  | .error e => throwError "PrintC lkHookDispatchMod failed: {e}"
  match PrintC.ppTHeader lkHookDispatchMod with
  | .ok s => IO.FS.writeFile s!"{dir}/lk_hook.h" s
  | .error e => throwError "PrintC ppTHeader lkHookDispatchMod failed: {e}"

  let mut visited : NameHashSet := {}
  let mut q : List Name := [
    ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0,
    ``Nat, ``Nat.zero, ``Nat.succ,
    ``Prod, ``Prod.mk,
    ``LeanQbe.T.Examples.LeanKernel.Accel.Res,
    ``LeanQbe.T.Examples.LeanKernel.Accel.Res.ok
  ]
  let mut constList : Array (Name × ConstantInfo) := #[]
  let pushNm (vis : NameHashSet) (acc : List Name) (n : Name) : List Name :=
    if vis.contains n then acc else n :: acc
  while !q.isEmpty do
    let nm :: rest := q | break
    q := rest
    if visited.contains nm then continue
    visited := visited.insert nm
    let some ci := env.find? nm | throwError "missing {nm}"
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
  nameMap := nameMap2; nameNodes := nameNodes2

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
    "#include \"lk_accel_hook.h\"",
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
    "void lk_build_trusted_cfg(LkHookConfig* out_cfg) {",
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
    "  out_cfg->run_safe_lqb0_name = (u64)(uintptr_t)rsl;",
    "  out_cfg->pins = pins;",
    "  out_cfg->num_pins = (u64)p;",
    "  for (size_t i = 0; i < (size_t)" ++ toString nameNodes.size ++ "u; i++) { lean_mark_persistent(N[i]); }",
    "  for (size_t i = 0; i < (size_t)" ++ toString lvlNodes.size ++ "u; i++) { lean_mark_persistent(L[i]); }",
    "  for (size_t i = 0; i < (size_t)" ++ toString exprNodes.size ++ "u; i++) { lean_mark_persistent(E[i]); }",
    "  free(N); free(L); free(E);",
    "}"
  ]
  IO.FS.writeFile s!"{dir}/lk_trusted_pins.c" (String.intercalate "\n" lines.toList ++ "\n")
EOF
  )

  # Compile verified C0->C99 lk_hook.c and trusted EnvPinned DAG with -fno-strict-aliasing
  "$CC_BIN" -std=c99 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
    "${INC_FLAGS[@]}" -c "$WORK_DIR/lk_hook.c" -o "$WORK_DIR/lk_hook.o"
  "$CC_BIN" -std=c11 -O0 -Wall -Wextra -fno-strict-aliasing \
    "${INC_FLAGS[@]}" -c "$WORK_DIR/lk_trusted_pins.c" -o "$WORK_DIR/lk_trusted_pins.o"
  OBJS+=("$WORK_DIR/lk_hook.o" "$WORK_DIR/lk_trusted_pins.o")

  # C++17 wrapper around lean::type_checker::whnf_core + kernel instrumentation
  SHIM_CPP="$WORK_DIR/lk_kernel_shim.cpp"
  cat > "$SHIM_CPP" <<'EOF'
#if !defined(__x86_64__) && !defined(__aarch64__)
#error "lk_kernel_shim.cpp requires x86-64 SysV or AArch64 AAPCS64 ABI"
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <type_traits>
#include <pthread.h>
#include <lean/lean.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
#define _Static_assert static_assert

#include "c0_growable_alloc.h"
#include "lk_accel_hook.h"
#include "lk_hook.h"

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
extern void lk_build_trusted_cfg(LkHookConfig* out_cfg);

extern void __gmpz_init(LkRawMpz* z);
extern void __gmpz_clear(LkRawMpz* z);
extern void __gmpz_import(LkRawMpz* rop, size_t count, int order, size_t size,
                          int endian, size_t nails, const void* op);
extern lean_object* lean_alloc_mpz(LkRawMpz* z);

uint64_t lk_ro_atomic_load_u64(uint64_t addr) {
  return __atomic_load_n((const volatile uint64_t*)(uintptr_t)addr, __ATOMIC_ACQUIRE);
}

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
#ifdef LK_WRAP_LK2B
static uint64_t g_lk_lvl_eq_cnt = 0;
static uint64_t g_lk_expr_eq_cnt = 0;
static uint64_t g_lk_expr_eqv_cnt = 0;
#endif

static pthread_once_t g_cfg_once = PTHREAD_ONCE_INIT;
static LkHookConfig g_cfg;
static lean_object* g_nm_Nat_zero = nullptr;
[[maybe_unused]] static lean_object* g_nm_Prod_mk = nullptr;
[[maybe_unused]] static lean_object* g_nm_Res_ok = nullptr;
static lean_object* g_expr_lit_zero = nullptr;
static lean_object* g_expr_res_ok_prod_nat_nat = nullptr;
static lean_object* g_expr_prod_mk_nat_nat = nullptr;

static void lk_init_once(void) {
  lk_build_trusted_cfg(&g_cfg);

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

  LkTlsBuffers() noexcept {
    if (wl_pairs.resize(4096u * 2u)) {
      memset(wl_pairs.data(), 0, wl_pairs.size() * sizeof(u64));
    }
  }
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
};
static constexpr size_t LK_ENV_CACHE_CAP = 8u;
static pthread_mutex_t g_env_cache_mtx = PTHREAD_MUTEX_INITIALIZER;
static LkEnvCacheEntry g_env_cache[LK_ENV_CACHE_CAP];
static size_t g_env_cache_len = 0u;
static size_t g_env_cache_next = 0u;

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

/* Synchronized forcing of lazy ImportedTree thunks along every pinned name's path (bypassing
 * ImportedConsts.cache? so lazy thunks are always forced with release-acquire ordering). */
static void lk_force_imported_tree_for_pins(lean_object* iconsts) {
  if (!iconsts || lean_is_scalar(iconsts) || lean_ctor_num_objs(iconsts) < 2u) return;
  lean_object* root_tree = lean_ctor_get(iconsts, 1u);
  if (!root_tree || lean_is_scalar(root_tree)) return;
  u64 path[LK_H_MAX_NAME_DEPTH];
  for (u64 pi = 0; pi < g_cfg.num_pins; pi++) {
    u64 cur = g_cfg.pins[pi].name_obj;
    u64 depth = 0ULL;
    while (cur != LK_H_NAME_ANON && !lean_is_scalar((lean_object*)(uintptr_t)cur) &&
           depth < (u64)LK_H_MAX_NAME_DEPTH) {
      path[depth++] = cur;
      cur = (u64)(uintptr_t)lean_ctor_get((lean_object*)(uintptr_t)cur, 0u);
    }
    if (cur != LK_H_NAME_ANON) continue;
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
  __atomic_thread_fence(__ATOMIC_ACQUIRE);
}

static bool lk_verify_env_pinned_cached(lean_object* env, LkHookWorklist* wl) {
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
          g_env_cache[i].tree == k_tree) {
        return true;
      }
    }
  }

  /* 1. Force any lazy ImportedTree thunks along pinned paths with release-acquire fence. */
  lk_force_imported_tree_for_pins(iconsts);

  /* 2. Verify EVERY pin via lean_environment_find (checks map2 AND ImportedConsts.cache? so
   *    a tampered LookupCache cannot split-view bypass EnvPinned). */
  for (u64 pi = 0; pi < g_cfg.num_pins; pi++) {
    lean_object* nm_obj = (lean_object*)(uintptr_t)g_cfg.pins[pi].name_obj;
    lean_inc(env);
    lean_inc(nm_obj);
    LkExprRet opt(lean_environment_find(env, nm_obj));
    if (!opt.m_obj || lean_is_scalar(opt.m_obj) || lean_obj_tag(opt.m_obj) != LK_H_OPT_SOME) {
      return false;
    }
    lean_object* got_ci = lean_ctor_get(opt.m_obj, 0u);
    if (lk_ro_check_pin_entry(
            (u64)(uintptr_t)got_ci, g_cfg.pins[pi].expected_cinfo,
            g_cfg.pins[pi].pin_kind, (u64)(uintptr_t)wl) == 0u) {
      return false;
    }
  }

  /* 3. Verify read-only C0 EnvPinned across map2 + map1.tree. */
  if (lk_ro_verify_env_pinned(
          (u64)(uintptr_t)env, (u64)(uintptr_t)g_cfg.pins,
          g_cfg.num_pins, (u64)(uintptr_t)wl) == 0u) {
    return false;
  }

  LkMutexLock lk(&g_env_cache_mtx);
  for (size_t i = 0; i < g_env_cache_len; i++) {
    if (g_env_cache[i].cmap == cmap &&
        g_env_cache[i].local_root == k_local &&
        g_env_cache[i].iconsts == k_iconsts &&
        g_env_cache[i].cache_opt == k_cache &&
        g_env_cache[i].tree == k_tree) {
      return true;
    }
  }
  lean_inc(cmap);
  size_t slot = (g_env_cache_len < LK_ENV_CACHE_CAP) ? g_env_cache_len++ : g_env_cache_next;
  if (slot < g_env_cache_len && g_env_cache[slot].cmap != nullptr) {
    lean_dec(g_env_cache[slot].cmap);
  }
  g_env_cache[slot] = { cmap, k_local, k_iconsts, k_cache, k_tree };
  g_env_cache_next = (slot + 1u) % LK_ENV_CACHE_CAP;
  return true;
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

    eval_ok = lk_hook_eval_ro(
        (u64)(uintptr_t)env, (u64)(uintptr_t)norm_app.m_obj,
        (u64)(uintptr_t)&g_cfg, (u64)(uintptr_t)&wl,
        (u64)(uintptr_t)&sc, (u64)(uintptr_t)&out);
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

LkExprRet lk_wrap_whnf_core(
    void* tc, lean_object* const* e_ptr,
    uint8_t cheap_rec, uint8_t cheap_proj) {
  __atomic_fetch_add(&g_lk_whnf_core_cnt, 1ULL, __ATOMIC_RELAXED);
  if (g_lk_in_hook || !tc || !e_ptr || !*e_ptr) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }

  /* Fast O(1) structural pre-filter (stripping MData on spine) for 4-arg runSafeLqb0 []. */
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
  lean_object* fn = lk_strip_mdata(lean_ctor_get(e1, 0u));
  if (!fn || lean_is_scalar(fn) || lean_obj_tag(fn) != LK_H_EXPR_CONST) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }
  if ((u64)(uintptr_t)lean_ctor_get(fn, 1u) != LK_H_LIST_NIL) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }

  pthread_once(&g_cfg_once, lk_init_once);
  if (lk_ro_name_eq((u64)(uintptr_t)lean_ctor_get(fn, 0u), g_cfg.run_safe_lqb0_name) == 0u) {
    return lk_real_whnf_core(tc, e_ptr, cheap_rec, cheap_proj);
  }

  bool handled = false;
  LkExprRet res = lk_whnf_core_hook_slow(
      tc, e_ptr, cheap_rec, cheap_proj, fn,
      lean_ctor_get(e1, 1u), lean_ctor_get(e2, 1u),
      lean_ctor_get(e3, 1u), lean_ctor_get(e4, 1u),
      &handled);
  if (handled) {
    return res;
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
#ifdef LK_WRAP_LK2B
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu whnf_core=%llu "
      "hook_hits=%llu hook_rejects=%llu shadow_matches=%llu err_env_unpinned=%llu buf_grows=%llu "
      "lvl_eq=%llu expr_eq=%llu expr_eqv=%llu\n",
      (unsigned long long)g_lk_add_decl_cnt,
      (unsigned long long)g_lk_check_cnt,
      (unsigned long long)g_lk_whnf_cnt,
      (unsigned long long)g_lk_defeq_cnt,
      (unsigned long long)g_lk_whnf_core_cnt,
      (unsigned long long)g_lk_hook_hit_cnt,
      (unsigned long long)g_lk_hook_reject_cnt,
      (unsigned long long)g_lk_shadow_match_cnt,
      (unsigned long long)g_lk_err_env_unpinned_cnt,
      (unsigned long long)g_lk_buf_grow_cnt,
      (unsigned long long)g_lk_lvl_eq_cnt,
      (unsigned long long)g_lk_expr_eq_cnt,
      (unsigned long long)g_lk_expr_eqv_cnt);
#else
    fprintf(stderr,
      "LK_SWAP_STATS add_decl=%llu check=%llu whnf=%llu defeq=%llu whnf_core=%llu "
      "hook_hits=%llu hook_rejects=%llu shadow_matches=%llu err_env_unpinned=%llu buf_grows=%llu\n",
      (unsigned long long)g_lk_add_decl_cnt,
      (unsigned long long)g_lk_check_cnt,
      (unsigned long long)g_lk_whnf_cnt,
      (unsigned long long)g_lk_defeq_cnt,
      (unsigned long long)g_lk_whnf_core_cnt,
      (unsigned long long)g_lk_hook_hit_cnt,
      (unsigned long long)g_lk_hook_reject_cnt,
      (unsigned long long)g_lk_shadow_match_cnt,
      (unsigned long long)g_lk_err_env_unpinned_cnt,
      (unsigned long long)g_lk_buf_grow_cnt);
#endif
  }
}

} /* extern "C" */
EOF

  SHIM_DEFS=()
  [ "$WRAP_LK2B" -eq 1 ] && SHIM_DEFS+=("-DLK_WRAP_LK2B")
  [ "$MODE" = "shadow" ] && SHIM_DEFS+=("-DLK_MODE_SHADOW")
  "$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
    "${SHIM_DEFS[@]}" "${INC_FLAGS[@]}" -c "$SHIM_CPP" -o "$WORK_DIR/lk_kernel_shim.o"
  # Guard W5-P0-5: assert recursive __wrap_whnf_core allocates a small stack frame (< 1024 B)
  if command -v objdump >/dev/null 2>&1; then
    WRAP_SUB="$(objdump -d "$WORK_DIR/lk_kernel_shim.o" \
      | awk '/<__wrap__ZN4lean12type_checker9whnf_coreERKNS_4exprEbb>:/,/^$/' \
      | sed -n 's/.*sub[[:space:]]\+\$0x\([0-9a-fA-F]\+\),%rsp.*/0x\1/p; s/.*sub[[:space:]]\+sp,[[:space:]]*sp,[[:space:]]*#0x\([0-9a-fA-F]\+\).*/0x\1/p' \
      | head -n 1)"
    if [ -n "$WRAP_SUB" ] && [ "$((WRAP_SUB))" -ge 1024 ]; then
      echo "ERROR: __wrap_whnf_core stack frame too large ($((WRAP_SUB)) bytes >= 1024)" >&2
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
  echo "[build_swapped_toolchain] smoke PASS (${SMOKE_MODULE}: $(cat "$SMOKE_ERR"); LkSmokeTrig: $(cat "$TRIG_ERR"))"
fi
