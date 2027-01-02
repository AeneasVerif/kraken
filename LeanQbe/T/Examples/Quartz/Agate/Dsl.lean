/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Interval
public import LeanQbe.T.Examples.Quartz.Agate.Syntax
public import LeanQbe.T.Examples.Quartz.Agate.Lower
public import LeanQbe.T.Examples.Quartz.Agate.Soundness
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf

/-!
# Agate Surface DSL & Verified Compilation Commands (`Agate.Dsl`)

Provides ergonomic Lean 4 surface syntax `(agate| ...)` and the verified compilation helpers:
- **Zero `#w` clutter:** bare integer literals (`0`, `1`, `255`, `0xFF`) and `true`/`false`
  auto-infer width in `BitVec` contexts (`==`, `!=`, `<`, `+`, `-`, `match`, struct fields) and
  remain exact mathematical literals in `Nat`/`Int` contexts.
- **Seamless `Nat`/`Int` math:** `.toNat`, `.toInt`, `.toBv w`, `fitU(w, e)`, `fitS(w, e)`,
  `clampU(w, e)`, `clampS(w, e)`, `min(a, b)`, `max(a, b)`, `natAbs(e)`, exact `+`/`-`/`*`,
  power-of-two `/` & `%`, `Nat`-indexed array read/update `arr[i]`/`arr[i := v]`, and `Nat`-amount
  shifts `x <<< sh`, `x >>> sh`, `x .>>> sh`.
- **Full Quartz boundary interop:** `quartz_struct!` field access/literals/updates, `quartz_enum!`
  variants, `match` with OR-patterns, tuple destructuring `let (a, b) := e`, ANF auto-lifting,
  spliced helpers `$f(a, b)` / `$(e)`, and `extern` submodule calls.
- **`agate_compile` / `agate_compile_body`:** runs certified `compileAgate` at elaboration time
  with crisp `AgateErr.toMessage` diagnostics and emits `FlatQFns`, standard Quartz `QFns`,
  and zero-TCB `#assert_std3`-ready `*_sound` & `*_wf` theorems!
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. De Bruijn Variable Shifting Helpers (for Lexically-Scoped Splicing & ANF Lifting) -/

/-- Shift free variable indices `≥ cutoff` in `AExpr` by `delta`. -/
def AExpr.shift (delta cutoff : Nat) : {t : AType} → AExpr t → AExpr t
  | _, .const c          => .const c
  | _, .natLit n         => .natLit n
  | _, .intLit z         => .intLit z
  | _, .var t idx        => .var t (if idx ≥ cutoff then idx + delta else idx)
  | _, .toNat e          => .toNat (e.shift delta cutoff)
  | _, .toInt e          => .toInt (e.shift delta cutoff)
  | _, .natToInt e       => .natToInt (e.shift delta cutoff)
  | _, .ofNat w e        => .ofNat w (e.shift delta cutoff)
  | _, .ofInt w e        => .ofInt w (e.shift delta cutoff)
  | _, .fitU w e         => .fitU w (e.shift delta cutoff)
  | _, .fitS w e         => .fitS w (e.shift delta cutoff)
  | _, .clampU w e       => .clampU w (e.shift delta cutoff)
  | _, .clampS w e       => .clampS w (e.shift delta cutoff)
  | _, .natAdd a b       => .natAdd (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natSub a b       => .natSub (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natMul a b       => .natMul (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natMin a b       => .natMin (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natMax a b       => .natMax (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natDivPow2 k e   => .natDivPow2 k (e.shift delta cutoff)
  | _, .natModPow2 k e   => .natModPow2 k (e.shift delta cutoff)
  | _, .natShlConst k e  => .natShlConst k (e.shift delta cutoff)
  | _, .intAdd a b       => .intAdd (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intSub a b       => .intSub (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intMul a b       => .intMul (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intMin a b       => .intMin (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intMax a b       => .intMax (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intNeg e         => .intNeg (e.shift delta cutoff)
  | _, .intNatAbs e      => .intNatAbs (e.shift delta cutoff)
  | _, .intEdivPow2 k e  => .intEdivPow2 k (e.shift delta cutoff)
  | _, .intEmodPow2 k e  => .intEmodPow2 k (e.shift delta cutoff)
  | _, .intShlConst k e  => .intShlConst k (e.shift delta cutoff)
  | _, .natEq a b        => .natEq (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natLt a b        => .natLt (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .natLe a b        => .natLe (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intEq a b        => .intEq (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intLt a b        => .intLt (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .intLe a b        => .intLe (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .get p r i        => .get p (r.shift delta cutoff) (i.shift delta cutoff)
  | _, .getNat arr i     => .getNat (arr.shift delta cutoff) (i.shift delta cutoff)
  | _, .shNat k x s      => .shNat k (x.shift delta cutoff) (s.shift delta cutoff)
  | _, .qUnop op e       => .qUnop op (e.shift delta cutoff)
  | _, .qBinop op a b    => .qBinop op (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .ite c a b        =>
    .ite (c.shift delta cutoff) (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .call fidx e      => .call fidx (e.shift delta cutoff)

/-- Shift free variable indices `≥ cutoff` in `AEExpr` by `delta`. -/
def AEExpr.shift (delta cutoff : Nat) : {t : AType} → AEExpr t → AEExpr t
  | _, .ret e          => .ret (e.shift delta cutoff)
  | _, .letE h a b     => .letE h (a.shift delta cutoff) (b.shift delta (cutoff + 1))
  | _, .bind h a b     => .bind h (a.shift delta cutoff) (b.shift delta (cutoff + 1))
  | _, .ite c a b      => .ite (c.shift delta cutoff) (a.shift delta cutoff) (b.shift delta cutoff)
  | _, .case s l r     => .case (s.shift delta cutoff) (l.shift delta (cutoff +
    1)) (r.shift delta (cutoff + 1))
  | _, .upd p i s v    =>
    .upd p (i.shift delta cutoff) (s.shift delta cutoff) (v.shift delta cutoff)
  | _, .updNat i a v   =>
    .updNat (i.shift delta cutoff) (a.shift delta cutoff) (v.shift delta cutoff)

/-- Extract compiled `FlatQFns` (verified statically via `compileAgate_sound _ _ rfl`). -/
def compileQFns {a b : QType} (h : AFns a b) : FlatQFns a b :=
  match compileAgate defaultMaxWidth h with
  | .ok f => f
  | .error _ => .retFn "agate_err" "x" (.ret (.const b.default))

/-- Computable lookup in `FlatVarEnv` (definitionally/propositionally equal to
`DbWf.lookupFlatVar`). -/
def lookupFlatVarExec {var : QType → Type} {fn : QType → QType → Type} :
    FlatVarEnv var → Nat → (t : QType) → QExpr var fn t
  | [], _, t => .const t.default
  | hd :: _, 0, t => if h : hd.1 = t then .var (h ▸ hd.2) else .const t.default
  | _ :: tl, n + 1, t => lookupFlatVarExec tl n t

/-- Computable lookup in `FlatFnEnv` (equal to `DbWf.lookupFlatCall`). -/
def lookupFlatCallExec {var : QType → Type} {fn : QType → QType → Type} :
    FlatFnEnv fn → Nat → {a t : QType} → QExpr var fn a → QExpr var fn t
  | [], _, _, t, _ => .const t.default
  | hd :: _, 0, a, t, arg =>
    if ha : hd.1.1 = a then
      if ht : hd.1.2 = t then .call (ha ▸ ht ▸ hd.2) arg else .const t.default
    else .const t.default
  | _ :: tl, n + 1, _, _, arg => lookupFlatCallExec tl n arg

/-- Computable `FlatQExpr → QExpr` (equal to `DbWf.FlatQExpr.toPhoas`). -/
def flatQExprToPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) : {t : QType} → FlatQExpr t → QExpr var fn t
  | _, .const c       => .const c
  | _, .var t idx     => lookupFlatVarExec envV idx t
  | _, .get p r i     => .get p (flatQExprToPhoas envV envF r) (flatQExprToPhoas envV envF i)
  | _, .unop op e     => .unop op (flatQExprToPhoas envV envF e)
  | _, .binop op a b  => .binop op (flatQExprToPhoas envV envF a) (flatQExprToPhoas envV envF b)
  | _, .ite c a b     =>
    .ite (flatQExprToPhoas envV envF c) (flatQExprToPhoas envV envF a) (flatQExprToPhoas envV envF
    b)
  | _, .call fidx e   => lookupFlatCallExec envF fidx (flatQExprToPhoas envV envF e)

/-- Computable `FlatQEExpr → QEExpr` (equal to `DbWf.FlatQEExpr.toPhoas`). -/
def flatQEExprToPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) : {t : QType} → FlatQEExpr t → QEExpr var fn t
  | _, .ret e => .ret (flatQExprToPhoas envV envF e)
  | _, .letE h (tx := tx) a b =>
    .letE h (flatQExprToPhoas envV envF a) fun x => flatQEExprToPhoas (⟨tx, x⟩ :: envV) envF b
  | _, .bind h (tx := tx) a b =>
    .bind h (flatQEExprToPhoas envV envF a) fun x => flatQEExprToPhoas (⟨tx, x⟩ :: envV) envF b
  | _, .ite c a b =>
    .ite (flatQExprToPhoas envV envF c) (flatQEExprToPhoas envV envF a) (flatQEExprToPhoas envV envF
      b)
  | _, .case (l := l) (r := r) s onL onR =>
    .case (flatQExprToPhoas envV envF s)
      (fun x => flatQEExprToPhoas (⟨l, x⟩ :: envV) envF onL)
      (fun x => flatQEExprToPhoas (⟨r, x⟩ :: envV) envF onR)
  | _, .upd p i s v =>
    .upd p (flatQExprToPhoas envV envF i) (flatQExprToPhoas envV envF s) (flatQExprToPhoas envV envF
      v)

/-- Computable `FlatQFns → QFns` (equal to `DbWf.FlatQFns.toPhoas`). -/
def flatQFnsToPhoas {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) : {a b : QType} → FlatQFns a b → QFns var fn a b
  | _, _, .letFn (fa := fa) (fb := fb) fnH argH body cont =>
    .letFn fnH argH (fun x => flatQEExprToPhoas [⟨fa, x⟩] envF body)
      fun f => flatQFnsToPhoas (⟨(fa, fb), f⟩ :: envF) cont
  | _, _, .retFn (a := a) fnH argH body =>
    .retFn fnH argH fun x => flatQEExprToPhoas [⟨a, x⟩] envF body

/-- Computable lowered Quartz `QFns` obtained from compiling `h : AFns a b`. -/
def toQuartzQFns {a b : QType} (h : AFns a b) {var fn} : QFns var fn a b :=
  flatQFnsToPhoas (var := var) (fn := fn) [] (compileQFns h)

/-- Extract compiled `FlatQEExpr` body for modular top-level designs calling external `QFns`. -/
def compileBody {a b : QType} (body : AEExpr (.base b)) : FlatQEExpr b :=
  match compileAgateBody defaultMaxWidth (a := a) body with
  | .ok f => f
  | .error _ => .ret (.const b.default)

end

public section

private theorem lookupFlatVarExec_eq {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (idx : Nat) (t : QType) :
    lookupFlatVarExec (fn := fn) envV idx t = lookupFlatVar envV idx t := by
  induction envV generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    cases idx with
    | zero => rfl
    | succ n => exact ih n

private theorem lookupFlatCallExec_eq {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) (fidx : Nat) {a t : QType} (arg : QExpr var fn a) :
    lookupFlatCallExec envF fidx (t := t) arg = lookupFlatCall envF fidx arg := by
  induction envF generalizing fidx with
  | nil => rfl
  | cons hd tl ih =>
    cases fidx with
    | zero => rfl
    | succ n => exact ih n

theorem flatQExprToPhoas_eq {var : QType → Type} {fn : QType → QType → Type}
    (envV : FlatVarEnv var) (envF : FlatFnEnv fn) {t : QType} (d : FlatQExpr t) :
    flatQExprToPhoas envV envF d = d.toPhoas envV envF := by
  induction d with
  | const c => rfl
  | var t idx => exact lookupFlatVarExec_eq envV idx t
  | get p r i ihr ihi => change QExpr.get p _ _ = QExpr.get p _ _; rw [ihr, ihi]; rfl
  | unop op e ih => change QExpr.unop op _ = QExpr.unop op _; rw [ih]; rfl
  | binop op a b iha ihb => change QExpr.binop op _ _ = QExpr.binop op _ _; rw [iha, ihb]; rfl
  | ite c a b ihc iha ihb => change QExpr.ite _ _ _ = QExpr.ite _ _ _; rw [ihc, iha, ihb]; rfl
  | call fidx e ih =>
    change lookupFlatCallExec envF fidx _ = lookupFlatCall envF fidx _
    rw [ih, lookupFlatCallExec_eq]; rfl

theorem flatQEExprToPhoas_eq {var : QType → Type} {fn : QType → QType → Type}
    (envF : FlatFnEnv fn) {t : QType} (d : FlatQEExpr t) :
    ∀ (envV : FlatVarEnv var), flatQEExprToPhoas envV envF d = d.toPhoas envV envF := by
  induction d with
  | ret e => intro envV; change QEExpr.ret _ = QEExpr.ret _; rw [flatQExprToPhoas_eq]
  | letE h a b ihb =>
    intro envV; change QEExpr.letE h _ _ = QEExpr.letE h _ _
    rw [flatQExprToPhoas_eq]; congr 1; funext x; exact ihb _
  | bind h a b iha ihb =>
    intro envV; change QEExpr.bind h _ _ = QEExpr.bind h _ _
    rw [iha envV]; congr 1; funext x; exact ihb _
  | ite c a b iha ihb =>
    intro envV; change QEExpr.ite _ _ _ = QEExpr.ite _ _ _
    rw [flatQExprToPhoas_eq, iha envV, ihb envV]; rfl
  | case s onL onR ihL ihR =>
    intro envV; change QEExpr.case _ _ _ = QEExpr.case _ _ _
    rw [flatQExprToPhoas_eq]; congr 1 <;> (funext x; first | exact ihL _ | exact ihR _)
  | upd p i s v =>
    intro envV; change QEExpr.upd p _ _ _ = QEExpr.upd p _ _ _
    rw [flatQExprToPhoas_eq, flatQExprToPhoas_eq, flatQExprToPhoas_eq]

theorem flatQFnsToPhoas_eq {var : QType → Type} {fn : QType → QType → Type}
    {a b : QType} (d : FlatQFns a b) :
    ∀ (envF : FlatFnEnv fn), flatQFnsToPhoas (var := var) envF d = d.toPhoas envF := by
  induction d with
  | letFn fnH argH body cont ih =>
    intro envF; change QFns.letFn fnH argH _ _ = QFns.letFn fnH argH _ _
    congr 1
    · funext x; exact flatQEExprToPhoas_eq envF body _
    · funext f; exact ih _
  | retFn fnH argH body =>
    intro envF; change QFns.retFn fnH argH _ = QFns.retFn fnH argH _
    congr 1; funext x; exact flatQEExprToPhoas_eq envF body _

/-- Semantic soundness directly for computable `toQuartzQFns h`. -/
theorem toQuartzQFns_sound {a b : QType} (h : AFns a b)
    (hok : compileAgate defaultMaxWidth h = .ok (compileQFns h)) (x : a.interp) :
    (toQuartzQFns h (var := QType.interp) (fn := QType.interpFn)).interp x = h.interp [] x := by
  unfold toQuartzQFns
  rw [flatQFnsToPhoas_eq]
  exact compileAgate_sound h (compileQFns h) hok x

/-- Automatic PHOAS well-formedness directly for computable `toQuartzQFns h`. -/
theorem toQuartzQFns_wf {a b : QType} (h : AFns a b)
    (hok : compileAgate defaultMaxWidth h = .ok (compileQFns h)) :
    QFns.Wf (fun var fn => toQuartzQFns h (var := var) (fn := fn)) := by
  intro var1 var2 fn1 fn2
  dsimp only [toQuartzQFns]
  rw [flatQFnsToPhoas_eq, flatQFnsToPhoas_eq]
  exact compileAgate_wf h (compileQFns h) hok var1 var2 fn1 fn2

end

/-! ## 2. Surface Syntax Categories (`aterm`, `apat`, `aletPat`, `afieldAssign`, `amatchArm`) -/

public section

declare_syntax_cat aterm (behavior := both)
declare_syntax_cat apat (behavior := both)
declare_syntax_cat abvWidth
declare_syntax_cat aletPat
declare_syntax_cat acallArg
declare_syntax_cat afieldAssign
declare_syntax_cat amatchArm

syntax:max (name := agateTerm) "(agate|" ppHardSpace aterm ")" : term

syntax (name := aBvWidthNum) num : abvWidth
syntax (name := aBvWidthIdent) ident : abvWidth
syntax (name := aBvWidthParen) "(" term ")" : abvWidth

syntax (name := aLetPatWild) "_" : aletPat
syntax (name := aLetPatIdent) (priority := low) ident : aletPat
syntax (name := aLetPatParen) "(" aletPat ")" : aletPat
syntax (name := aLetPatTuple) ppGroup("(" aletPat ", " sepBy1(aletPat, ", ") ")") : aletPat

syntax (name := aCallArgTerm) aterm : acallArg

syntax (name := aPatWild) "_" : apat
syntax (name := aPatTrue) (priority := high) &"true" : apat
syntax (name := aPatFalse) (priority := high) &"false" : apat
syntax (name := aPatBv) num noWs "#" noWs abvWidth : apat
syntax (name := aPatNum) num : apat
syntax (name := aPatEnum) (priority := low) ident : apat

syntax (name := aFieldAssignStx) ident ppHardSpace ":=" ppHardSpace aterm : afieldAssign
syntax (name := aMatchArmStx) "| " sepBy1(apat, " | ") " => " aterm:10 : amatchArm

-- Atomic & compound primaries
syntax:max (name := aUnit) "(" ")" : aterm
syntax:max (name := aParen) ppGroup("(" aterm ")") : aterm
syntax:max (name := aTuple) ppGroup("(" aterm ", " sepBy1(aterm, ", ") ")") : aterm
syntax:max (name := aTrue) (priority := high) &"true" : aterm
syntax:max (name := aFalse) (priority := high) &"false" : aterm
syntax:max (name := aBvLit) num noWs "#" noWs abvWidth : aterm
syntax:max (name := aNumLit) num : aterm
syntax:max (name := aConst) (priority := high) &"const" noWs "(" term ")" : aterm
syntax:max (name := aDefaultTy) (priority := high) &"default" noWs "(" term ")" : aterm
syntax:max (name := aDefault) (priority := high) &"default" : aterm
syntax:max (name := aZext) (priority := high) &"zext" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aZext1) (priority := high) &"zext" noWs "(" aterm ")" : aterm
syntax:max (name := aSext) (priority := high) &"sext" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aSext1) (priority := high) &"sext" noWs "(" aterm ")" : aterm
syntax:max (name := aFitU) (priority := high) &"fitU" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aFitU1) (priority := high) &"fitU" noWs "(" aterm ")" : aterm
syntax:max (name := aFitS) (priority := high) &"fitS" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aFitS1) (priority := high) &"fitS" noWs "(" aterm ")" : aterm
syntax:max (name := aWrap) (priority := high) &"wrap" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aWrap1) (priority := high) &"wrap" noWs "(" aterm ")" : aterm
syntax:max (name := aClampU) (priority := high) &"clampU" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aClampU1) (priority := high) &"clampU" noWs "(" aterm ")" : aterm
syntax:max (name := aClampS) (priority := high) &"clampS" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aClampS1) (priority := high) &"clampS" noWs "(" aterm ")" : aterm
syntax:max (name := aMinFn) (priority := high) &"min" noWs "(" aterm ", " aterm ")" : aterm
syntax:max (name := aMaxFn) (priority := high) &"max" noWs "(" aterm ", " aterm ")" : aterm
syntax:max (name := aNatAbsFn) (priority := high) &"natAbs" noWs "(" aterm ")" : aterm
syntax:max (name := aCtIf) (priority :=
  high) &"ct_if" noWs "(" term ", " aterm ", " aterm ")" : aterm
syntax:max (name := aCtWhen) (priority := high) &"ct_when" noWs "(" term ", " aterm ")" : aterm
syntax:max (name := aSpliceTerm) ppGroup("$" noWs "(" term ")") : aterm
syntax:max (name := aSpliceIdent) "$" noWs ident : aterm
syntax:max (name := aStructUpd)
  ppGroup("{" ppHardSpace aterm ppHardSpace "with" ppHardSpace
    sepBy1(afieldAssign, ", ") ppHardSpace "}") : aterm
syntax:max (name := aStructLit)
  ppGroup("{" ppHardSpace sepBy(afieldAssign, ", ") (" : " term)? ppHardSpace "}") : aterm
syntax:max (name := aIdent) (priority := low) ident : aterm

-- Postfix (90)
syntax:90 (name := aCallExpr) aterm:90 noWs "(" sepBy1(acallArg, ", ") ")" : aterm
syntax:90 (name := aToBv) aterm:90 ".toBv" noWs "(" term ")" : aterm
syntax:90 (name := aProjNum) aterm:90 "." noWs num : aterm
syntax:90 (name := aProjField) aterm:90 "." noWs ident : aterm
syntax:90 (name := aSliceRange) aterm:90 "[" term ":" term "]" : aterm
syntax:90 (name := aArrayUpd) aterm:90 "[" aterm " := " aterm "]" : aterm
syntax:90 (name := aIndex) aterm:90 "[" aterm "]" : aterm

-- Prefix unary (85)
syntax:85 (name := aNeg) "-" aterm:85 : aterm
syntax:85 (name := aBitNot) "~~~" aterm:85 : aterm
syntax:85 (name := aBoolNot) "!" aterm:85 : aterm

-- Binary operators
syntax:75 (name := aShl) aterm:75 ppHardSpace "<<<" ppHardSpace aterm:76 : aterm
syntax:75 (name := aShr) aterm:75 ppHardSpace ">>>" ppHardSpace aterm:76 : aterm
syntax:75 (name := aSrs) aterm:75 ppHardSpace ".>>>" ppHardSpace aterm:76 : aterm

syntax:70 (name := aMul) aterm:70 ppHardSpace "*" ppHardSpace aterm:71 : aterm
syntax:70 (name := aDiv) aterm:70 ppHardSpace "/" ppHardSpace term:71 : aterm
syntax:70 (name := aMod) aterm:70 ppHardSpace "%" ppHardSpace term:71 : aterm

syntax:65 (name := aAdd) aterm:65 ppHardSpace "+" ppHardSpace aterm:66 : aterm
syntax:65 (name := aSub) aterm:65 ppHardSpace "-" ppHardSpace aterm:66 : aterm
syntax:65 (name := aAppend) aterm:66 ppHardSpace "++" ppHardSpace aterm:65 : aterm

syntax:60 (name := aBitAnd) aterm:60 ppHardSpace "&&&" ppHardSpace aterm:61 : aterm
syntax:58 (name := aBitXor) aterm:58 ppHardSpace "^^^" ppHardSpace aterm:59 : aterm
syntax:55 (name := aBitOr) aterm:55 ppHardSpace "|||" ppHardSpace aterm:56 : aterm

syntax:50 (name := aEq) aterm:51 ppHardSpace "==" ppHardSpace aterm:51 : aterm
syntax:50 (name := aNe) aterm:51 ppHardSpace "!=" ppHardSpace aterm:51 : aterm
syntax:50 (name := aLt) aterm:51 ppHardSpace "<" ppHardSpace aterm:51 : aterm
syntax:50 (name := aLe) aterm:51 ppHardSpace "<=" ppHardSpace aterm:51 : aterm
syntax:50 (name := aGt) aterm:51 ppHardSpace ">" ppHardSpace aterm:51 : aterm
syntax:50 (name := aGe) aterm:51 ppHardSpace ">=" ppHardSpace aterm:51 : aterm
syntax:50 (name := aSlt) aterm:51 ppHardSpace ".<" ppHardSpace aterm:51 : aterm
syntax:50 (name := aSle) aterm:51 ppHardSpace ".<=" ppHardSpace aterm:51 : aterm
syntax:50 (name := aSgt) aterm:51 ppHardSpace ".>" ppHardSpace aterm:51 : aterm
syntax:50 (name := aSge) aterm:51 ppHardSpace ".>=" ppHardSpace aterm:51 : aterm

syntax:35 (name := aBoolAnd) aterm:36 ppHardSpace "&&" ppHardSpace aterm:35 : aterm
syntax:30 (name := aBoolOr) aterm:31 ppHardSpace "||" ppHardSpace aterm:30 : aterm

-- Control flow & binders (10)
syntax:10 (name := aIte)
  ppGroup("if" ppHardSpace aterm ppHardSpace "then" ppHardSpace aterm ppSpace
    "else" ppHardSpace aterm:10) : aterm

syntax:10 (name := aMatch)
  ppGroup("match" ppHardSpace aterm ppHardSpace "with" ppLine amatchArm+) : aterm

syntax:10 (name := aLet)
  ppAllowUngrouped "let" ppHardSpace ident (" : " term)? ppHardSpace ":=" ppHardSpace aterm ";"?
    ppLine aterm:10 : aterm

syntax:10 (name := aLetPat)
  ppAllowUngrouped "let" ppHardSpace "(" aletPat ", " sepBy1(aletPat, ", ") ")"
    (" : " term)? ppHardSpace ":=" ppHardSpace aterm ";"?
    ppLine aterm:10 : aterm

syntax:10 (name := aExternFn)
  ppAllowUngrouped &"extern" ppHardSpace ident ppHardSpace ":" ppHardSpace term ppHardSpace "→"
    ppHardSpace term ";"?
    ppLine aterm:10 : aterm

syntax:10 (name := aUseExtern)
  ppAllowUngrouped &"use" ppHardSpace ident ppHardSpace ":=" ppHardSpace term:arg ";"?
    ppLine aterm:10 : aterm

syntax:10 (name := aArgBind)
  ppAllowUngrouped &"arg" ppHardSpace ident ppHardSpace ":" ppHardSpace term ";"?
    ppLine aterm:10 : aterm

syntax:10 (name := aRetFn)
  ppAllowUngrouped &"fn" ppHardSpace ident "(" ident (" : " term)? ")" (" : " term)?
    ppHardSpace ":=" ppLine aterm:10 : aterm

/-- Compile an Agate `AFns a b` expression at elaboration time into verified Quartz `QFns`,
generating `<name>_flat`, `<name>`, `<name>_sound`, and `<name>_wf`! -/
syntax (name := agateCompileCmd)
  "agate_compile " ident " := " term : command

/-- Compile a `Bool`-parameterized Agate `AFns` (`fastMem : Bool`) for both `false` and `true`,
generating `<name>_flat`, `<name>`, `<name>_sound`, and `<name>_wf`! -/
syntax (name := agateCompileFastCmd)
  "agate_compile_fast " ident " := " term : command

/-- Lower an Agate `AFns` via `toQuartzQFns` and automatically emit `<name>`, `<name>_sound`,
`<name>_wf`, and `#assert_std3` kernel verification (zero TCB). -/
syntax (name := agateLowerCmd)
  "agate_lower " ident " := " term : command

/-- Lower a `Bool`-parameterized Agate `AFns` (`fastMem : Bool`) via `toQuartzQFns` and
automatically emit `<name>`, `<name>_sound`, `<name>_wf`, and `#assert_std3` checks. -/
syntax (name := agateLowerFastCmd)
  "agate_lower_fast " ident " := " term : command

end

end LeanQbe.T.Examples.Quartz.Agate
