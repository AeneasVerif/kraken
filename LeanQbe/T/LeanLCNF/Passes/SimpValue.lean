module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead
public import LeanQbe.T.LeanLCNF.Passes.GrindAttr

/-!
# Verified Value Simplification & Constant Folding for Impure `LeanLCNF` (`SimpValue`)

Dominator-scoped simplification pass combining:
1. **Copy propagation**: identity `box`, `Float.{to,of}{Bits,Model}`, `*.propagateMark`, algebraic
   identities (`+ 0`, `* 1`, `- 0`, `| 0`, `^ 0`, `&&& x`, `||| x`, `"" ++ s`), and known-ctor
   `oproj` forwarding.
2. **Known-constructor folding**: `oproj`, `uproj`, `sproj` over known constructors/constants,
   plus `oset`/`uset`/`sset`/`setTag` state tracking.
3. **Constant & algebraic primitive folding**: total evaluation of `primP` on known constants
   (including `Float.ofScientific`, `System.Platform.getNumBits`, `Nat`/`UIntN`/`Int`/`String`/
   `ByteArray`/`Array`), reflexive comparisons (`Int64.decEq x x`, `Nat.decEq x x`, etc.,
   excluding `Float` due to `NaN`), and absorbing identities (`* 0`, `x - x`, `x ^^^ x`, `^ 0`).
4. **Known-tag & single-arm `cases` folding**: path-sensitive constructor tag tracking inside
   `cases` arms, direct arm selection on known tags, and single-arm `cases` elimination.

Proved unconditionally sound against `LeanQbe.T.LeanLCNF.Sem.PWp` (`simpValue_sound`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Abstract Environment (`SEnv`) & Invariants -/

/-- Dominator-scoped value-simplification environment (tracked against transformed `ρ₂`). -/
private structure SEnv where
  sub : List (Nat × Nat) := []
  consts : List (Nat × PVal) := []
  tags : List (Nat × Nat) := []
  ctors : List (Nat × List LcArg × Option (List UInt8)) := []

/-- Every recorded constant `(x, pv)` holds in `ρ₂`. -/
private def ConstOk (consts : List (Nat × PVal)) (ρ₂ : PValEnv) : Prop :=
  ∀ x pv, (x, pv) ∈ consts → ρ₂ x = some pv

/-- Every recorded tag `(x, t)` holds in `ρ₂`. -/
private def TagOk (tags : List (Nat × Nat)) (ρ₂ : PValEnv) : Prop :=
  ∀ x t, (x, t) ∈ tags → (ρ₂ x).bind PVal.tag? = some t

/-- Every recorded symbolic constructor `(x, args, oscal)` holds in `ρ₂`. -/
private def CtorOk (ctors : List (Nat × List LcArg × Option (List UInt8)))
    (ρ₂ : PValEnv) : Prop :=
  ∀ x args oscal, (x, args, oscal) ∈ ctors →
    ∃ cidx objs scal,
      ρ₂ x = some (.ctor cidx objs scal) ∧
      ρ₂.evalArgs args = some objs ∧
      (∀ bs, oscal = some bs → scal = bs)

/-- Combined `SEnv` soundness invariant relative to `(ρ₁, ρ₂)` and `c`. -/
private def SEnvOk (env : SEnv) (ρ₁ ρ₂ : PValEnv) (c : LcCode) : Prop :=
  SubstOk env.sub ρ₁ ρ₂ c ∧ NoShadow env.sub c ∧ NoMutKey env.sub c ∧
  ConstOk env.consts ρ₂ ∧ TagOk env.tags ρ₂ ∧ CtorOk env.ctors ρ₂

private def lookupConst (cs : List (Nat × PVal)) (x : Nat) : Option PVal :=
  (cs.find? fun p => p.1 == x).map Prod.snd

private def lookupTag (ts : List (Nat × Nat)) (cs : List (Nat × PVal)) (x : Nat) : Option Nat :=
  match ts.find? (fun p => p.1 == x) with
  | some (_, t) => some t
  | none => (lookupConst cs x).bind PVal.tag?

private def lookupCtor (ks : List (Nat × List LcArg × Option (List UInt8))) (x : Nat) :
    Option (List LcArg × Option (List UInt8)) :=
  (ks.find? fun p => p.1 == x).map Prod.snd

private def evalArgConst (cs : List (Nat × PVal)) : LcArg → Option PVal
  | .erased => some .erased
  | .var y => lookupConst cs y

private def evalArgsConst (cs : List (Nat × PVal)) : List LcArg → Option (List PVal)
  | [] => some []
  | a :: as =>
    match evalArgConst cs a, evalArgsConst cs as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

private theorem lookupConst_sound {cs : List (Nat × PVal)} {ρ₂ : PValEnv} {x : Nat} {pv : PVal}
    (hc : ConstOk cs ρ₂) (h : lookupConst cs x = some pv) : ρ₂ x = some pv := by
  dsimp only [lookupConst] at h
  cases hf : cs.find? (fun p => p.1 == x) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨k, v⟩
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hk : k = x := beq_iff_eq.mp (find_eq_some_pred (p := fun p : Nat × PVal => p.1 == x) hf)
    subst h hk
    exact hc _ _ (find_eq_some_mem hf)

private theorem lookupTag_sound {ts : List (Nat × Nat)} {cs : List (Nat × PVal)} {ρ₂ : PValEnv}
    {x t : Nat} (ht : TagOk ts ρ₂) (hc : ConstOk cs ρ₂)
    (h : lookupTag ts cs x = some t) : (ρ₂ x).bind PVal.tag? = some t := by
  dsimp only [lookupTag] at h
  cases hf : ts.find? (fun p => p.1 == x) with
  | some p =>
    rcases p with ⟨k, tg⟩
    simp only [hf, Option.some.injEq] at h
    have hk : k = x := beq_iff_eq.mp (find_eq_some_pred (p := fun p : Nat × Nat => p.1 == x) hf)
    subst h hk
    exact ht _ _ (find_eq_some_mem hf)
  | none =>
    simp only [hf] at h
    cases hl : lookupConst cs x with
    | none => simp [hl] at h
    | some pv =>
      simp only [hl, Option.bind_some] at h
      rwa [lookupConst_sound hc hl, Option.bind_some]

private theorem lookupCtor_sound {ks : List (Nat × List LcArg × Option (List UInt8))} {ρ₂ : PValEnv}
    {x : Nat} {args : List LcArg} {oscal : Option (List UInt8)}
    (hk : CtorOk ks ρ₂) (h : lookupCtor ks x = some (args, oscal)) :
    ∃ cidx objs scal,
      ρ₂ x = some (.ctor cidx objs scal) ∧
      ρ₂.evalArgs args = some objs ∧
      (∀ bs, oscal = some bs → scal = bs) := by
  dsimp only [lookupCtor] at h
  cases hf : ks.find? (fun p => p.1 == x) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨k, a, s⟩
    simp only [hf, Option.map_some, Option.some.injEq] at h; cases h
    have heq : k = x := beq_iff_eq.mp
      (find_eq_some_pred (p := fun p : Nat × List LcArg × Option (List UInt8) => p.1 == x) hf)
    subst heq
    exact hk _ args oscal (find_eq_some_mem hf)

private theorem evalArgConst_sound {cs : List (Nat × PVal)} {ρ₂ : PValEnv} {a : LcArg} {pv : PVal}
    (hc : ConstOk cs ρ₂) (h : evalArgConst cs a = some pv) : ρ₂.evalArg a = some pv := by
  cases a with
  | erased => dsimp only [evalArgConst] at h; cases h; rfl
  | var y => exact lookupConst_sound hc h

private theorem evalArgsConst_sound {cs : List (Nat × PVal)} {ρ₂ : PValEnv} (hc : ConstOk cs ρ₂) :
    ∀ {as : List LcArg} {vs : List PVal},
      evalArgsConst cs as = some vs → ρ₂.evalArgs as = some vs
  | [], _, h => by cases h; rfl
  | a :: as, _, h => by
    dsimp only [evalArgsConst] at h
    cases ha : evalArgConst cs a <;> cases has : evalArgsConst cs as <;> simp [ha, has] at h
    subst h; simp [PValEnv.evalArgs, evalArgConst_sound hc ha, evalArgsConst_sound hc has]

private theorem ConstOk.set {cs : List (Nat × PVal)} {ρ₂ : PValEnv} (x : Nat) (r : PVal)
    (h : ConstOk cs ρ₂) : ConstOk (killConsts x cs) (ρ₂.set x r) := by
  intro y pv hm
  simp [PValEnv.set, mem_killConsts_ne hm, h y pv (mem_killConsts_left hm)]

private theorem ConstOk.cons {cs : List (Nat × PVal)} {ρ₂ : PValEnv} (x : Nat) (r : PVal)
    (h : ConstOk cs (ρ₂.set x r)) : ConstOk ((x, r) :: cs) (ρ₂.set x r) := by
  intro y pv hm; rcases List.mem_cons.mp hm with heq | htl
  · cases heq; simp [PValEnv.set]
  · exact h y pv htl

private theorem ConstOk.bindAll {cs : List (Nat × PVal)} {ρ₂ : PValEnv}
    (ps : List LcParam) (as : List PVal) (h : ConstOk cs ρ₂) :
    ConstOk (killConstsParams ps cs) (ρ₂.bindAll ps as) := by
  intro y pv hm
  rw [PValEnv.bindAll_of_not_mem (mem_killConstsParams_not_mem hm)]
  exact h y pv (mem_killConstsParams_left hm)

private theorem TagOk.set {ts : List (Nat × Nat)} {ρ₂ : PValEnv} (x : Nat) (r : PVal)
    (h : TagOk ts ρ₂) : TagOk (killTags x ts) (ρ₂.set x r) := by
  intro y t hm
  simp [PValEnv.set, mem_killTags_ne hm, h y t (mem_killTags_left hm)]

private theorem TagOk.cons {ts : List (Nat × Nat)} {ρ₂ : PValEnv} (x tg : Nat) (r : PVal)
    (htg : r.tag? = some tg) (h : TagOk ts (ρ₂.set x r)) :
    TagOk ((x, tg) :: ts) (ρ₂.set x r) := by
  intro y t hm; rcases List.mem_cons.mp hm with heq | htl
  · cases heq; simp [PValEnv.set, htg]
  · exact h y t htl

private theorem TagOk.bindAll {ts : List (Nat × Nat)} {ρ₂ : PValEnv}
    (ps : List LcParam) (as : List PVal) (h : TagOk ts ρ₂) :
    TagOk (killTagsParams ps ts) (ρ₂.bindAll ps as) := by
  intro y t hm
  rw [PValEnv.bindAll_of_not_mem (mem_killTagsParams_not_mem hm)]
  exact h y t (mem_killTagsParams_left hm)

private theorem CtorOk.set {ks : List (Nat × List LcArg × Option (List UInt8))} {ρ₂ : PValEnv}
    (x : Nat) (r : PVal) (h : CtorOk ks ρ₂) : CtorOk (killCtors x ks) (ρ₂.set x r) := by
  intro y args oscal hm
  obtain ⟨cidx, objs, scal, hρ, hev, hsc⟩ := h y args oscal (mem_killCtors_left hm)
  refine ⟨cidx, objs, scal, by simp [PValEnv.set, mem_killCtors_ne hm, hρ], ?_, hsc⟩
  rw [← hev]; refine PValEnv.evalArgs_agree fun z hz => ?_
  have hnu := mem_killCtors_not_uses hm
  have hzx : z ≠ x := fun heq => by rw [heq, hnu] at hz; cases hz
  simp [PValEnv.set, hzx]

private theorem CtorOk.bindAll {ks : List (Nat × List LcArg × Option (List UInt8))} {ρ₂ : PValEnv}
    (ps : List LcParam) (as : List PVal) (h : CtorOk ks ρ₂) :
    CtorOk (killCtorsParams ps ks) (ρ₂.bindAll ps as) := by
  intro y args oscal hm
  obtain ⟨cidx, objs, scal, hρ, hev, hsc⟩ := h y args oscal (mem_killCtorsParams_left hm)
  refine ⟨cidx, objs, scal, ?_, ?_, hsc⟩
  · rwa [PValEnv.bindAll_of_not_mem (mem_killCtorsParams_not_mem hm)]
  · rw [← hev]; refine PValEnv.evalArgs_agree fun z hz => ?_
    exact PValEnv.bindAll_of_not_mem
      (argsUseVar_false_of_not_argsUseAnyParam (mem_killCtorsParams_not_uses hm) hz)

/-! ## 2. Literal Reification & Primitive Simplification -/

/-- Reify a constant `PVal` as a literal/scalar-ctor `LcVal` at binder type `ty`, if possible. -/
private def pvalToLcVal? (ty : LcTy) : PVal → Option LcVal
  | .nat n => some (.lit (.nat n))
  | .str s => some (.lit (.str s))
  | .bits w bv => if ty.width == w then some (.lit (.scalar bv.toNat)) else none
  | .erased => some .erased
  | .ctor cidx [] [] =>
    if !ty.isScalar then
      some (.ctor { name := "", cidx := cidx, size := 0, usize := 0, ssize := 0 } [])
    else none
  | _ => none

private theorem pvalToLcVal?_sound {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {pv : PVal} {v : LcVal} {K : PPost} {X : PXPost}
    (h : pvalToLcVal? ty pv = some v) (hk : K pv) :
    PVal.wp ar Δ ρ ty v K X := by
  cases pv with
  | nat n => cases h; exact hk
  | str s => cases h; exact hk
  | erased => cases h; exact hk
  | bits w bv =>
    dsimp only [pvalToLcVal?] at h
    by_cases hw : (ty.width == w) = true
    · rw [ite_eq_left hw] at h
      simp only [Option.some.injEq] at h; subst h
      have hweq : ty.width = w := beq_iff_eq.mp hw
      dsimp only [PVal.wp]
      subst hweq
      simpa [BitVec.ofNat_toNat] using hk
    · rw [ite_eq_right hw] at h; cases h
  | ctor cidx objs scal =>
    cases objs with
    | cons _ _ => rw [show pvalToLcVal? ty (.ctor cidx _ scal) = none from rfl] at h; cases h
    | nil =>
      cases scal with
      | cons _ _ => rw [show pvalToLcVal? ty (.ctor cidx [] _) = none from rfl] at h; cases h
      | nil =>
        dsimp only [pvalToLcVal?] at h
        by_cases hs : (!ty.isScalar) = true
        · rw [ite_eq_left hs] at h
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.not_eq_true'] at hs
          dsimp only [PVal.wp, PValEnv.evalArgs, PVal.mkCtor, LcCtor.isScalar]
          rw [hs]
          exact hk
        · rw [ite_eq_right hs] at h; cases h
  | int _ | arr _ | barr _ | clo _ _ _ => cases h

/-- Action returned by value simplification on a substituted `LcVal`. -/
private inductive SimpAction where
  | keep
  | copyVar (y : Nat)
  | foldLit (v : LcVal) (pv : PVal)

/-- Check if an `LcArg` is known to equal `.nat n`. -/
private def isConstNat (cs : List (Nat × PVal)) (a : LcArg) (n : Nat) : Bool :=
  match evalArgConst cs a with
  | some (.nat m) => m == n
  | _ => false

/-- Check if an `LcArg` is known to equal `.int z`. -/
private def isConstInt (cs : List (Nat × PVal)) (a : LcArg) (z : Int) : Bool :=
  match evalArgConst cs a with
  | some (.int z') => z' == z
  | _ => false

/-- Check if an `LcArg` is known to equal `.str s`. -/
private def isConstStr (cs : List (Nat × PVal)) (a : LcArg) (s : String) : Bool :=
  match evalArgConst cs a with
  | some (.str s') => s' == s
  | _ => false

/-- Check if an `LcArg` is known to equal `.bits w (BitVec.ofNat w n)`. -/
private def isConstBits (cs : List (Nat × PVal)) (a : LcArg) (w n : Nat) : Bool :=
  match evalArgConst cs a with
  | some (.bits w' bv) => w' == w && bv.toNat == n % 2 ^ w
  | _ => false

private theorem isConstNat_sound {cs : List (Nat × PVal)} {ρ : PValEnv} {a : LcArg} {n : Nat}
    (hc : ConstOk cs ρ) (h : isConstNat cs a n = true) : ρ.evalArg a = some (.nat n) := by
  dsimp only [isConstNat] at h
  cases hev : evalArgConst cs a with
  | none => simp [hev] at h
  | some pv =>
    cases pv with
    | nat m =>
      simp only [hev, beq_iff_eq] at h
      subst h
      exact evalArgConst_sound hc hev
    | _ => simp [hev] at h

private theorem isConstInt_sound {cs : List (Nat × PVal)} {ρ : PValEnv} {a : LcArg} {z : Int}
    (hc : ConstOk cs ρ) (h : isConstInt cs a z = true) : ρ.evalArg a = some (.int z) := by
  dsimp only [isConstInt] at h
  cases hev : evalArgConst cs a with
  | none => simp [hev] at h
  | some pv =>
    cases pv with
    | int z' =>
      simp only [hev, beq_iff_eq] at h
      subst h
      exact evalArgConst_sound hc hev
    | _ => simp [hev] at h

private theorem isConstStr_sound {cs : List (Nat × PVal)} {ρ : PValEnv} {a : LcArg} {s : String}
    (hc : ConstOk cs ρ) (h : isConstStr cs a s = true) : ρ.evalArg a = some (.str s) := by
  dsimp only [isConstStr] at h
  cases hev : evalArgConst cs a with
  | none => simp [hev] at h
  | some pv =>
    cases pv with
    | str s' =>
      simp only [hev, beq_iff_eq] at h
      subst h
      exact evalArgConst_sound hc hev
    | _ => simp [hev] at h

private theorem isConstBits_sound {cs : List (Nat × PVal)} {ρ : PValEnv} {a : LcArg} {w n : Nat}
    (hc : ConstOk cs ρ) (h : isConstBits cs a w n = true) :
    ρ.evalArg a = some (.bits w (BitVec.ofNat w n)) := by
  dsimp only [isConstBits] at h
  cases hev : evalArgConst cs a with
  | none => simp [hev] at h
  | some pv =>
    cases pv with
    | bits w' bv =>
      simp only [hev, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hnat⟩
      have hbv : bv = BitVec.ofNat w' n := by
        apply BitVec.eq_of_toNat_eq
        simp [hnat]
      subst hbv
      exact evalArgConst_sound hc hev
    | _ => simp [hev] at h

/-- Algebraic, identity, and reflexive simplifications for `Nat.*` primitives. -/
private def simpNatPrim (ty : LcTy) (op : String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  match args with
  | [.var y, .var z] =>
    if op == "add" then
      if isConstNat cs (.var z) 0 then .copyVar y
      else if isConstNat cs (.var y) 0 then .copyVar z
      else .keep
    else if op == "sub" then
      if y == z || isConstNat cs (.var y) 0 then .foldLit (.lit (.nat 0)) (.nat 0)
      else if isConstNat cs (.var z) 0 then .copyVar y
      else .keep
    else if op == "mul" then
      if isConstNat cs (.var z) 1 then .copyVar y
      else if isConstNat cs (.var y) 1 then .copyVar z
      else if isConstNat cs (.var z) 0 || isConstNat cs (.var y) 0 then
        .foldLit (.lit (.nat 0)) (.nat 0)
      else .keep
    else if op == "div" then
      if isConstNat cs (.var z) 1 then .copyVar y else .keep
    else if op == "mod" then
      if isConstNat cs (.var z) 1 then .foldLit (.lit (.nat 0)) (.nat 0) else .keep
    else if op == "shiftLeft" || op == "shiftRight" then
      if isConstNat cs (.var z) 0 then .copyVar y else .keep
    else if op == "land" then
      if y == z then .copyVar y
      else if isConstNat cs (.var z) 0 || isConstNat cs (.var y) 0 then
        .foldLit (.lit (.nat 0)) (.nat 0)
      else .keep
    else if op == "lor" then
      if y == z || isConstNat cs (.var z) 0 then .copyVar y
      else if isConstNat cs (.var y) 0 then .copyVar z
      else .keep
    else if op == "xor" then
      if y == z then .foldLit (.lit (.nat 0)) (.nat 0)
      else if isConstNat cs (.var z) 0 then .copyVar y
      else if isConstNat cs (.var y) 0 then .copyVar z
      else .keep
    else if op == "pow" then
      if isConstNat cs (.var z) 0 then .foldLit (.lit (.nat 1)) (.nat 1)
      else if isConstNat cs (.var z) 1 then .copyVar y
      else .keep
    else if op == "gcd" then
      if isConstNat cs (.var z) 0 then .copyVar y
      else if isConstNat cs (.var y) 0 then .copyVar z
      else .keep
    else if op == "decEq" || op == "beq" || op == "decLe" || op == "ble" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true) else .keep
    else if op == "decLt" || op == "blt" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 0)) (PVal.bool false) else .keep
    else .keep
  | _ => .keep

/-- Algebraic, identity, and reflexive simplifications for `UIntN.*` / `USize.*` primitives. -/
private def simpUintPrim (ty : LcTy) (w : Nat) (op : String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  match args with
  | [.var y, .var z] =>
    if op == "add" then
      if isConstBits cs (.var z) w 0 then .copyVar y
      else if isConstBits cs (.var y) w 0 then .copyVar z
      else .keep
    else if op == "sub" then
      if y == z && ty.width == w then .foldLit (.lit (.scalar 0)) (.bits w 0#w)
      else if isConstBits cs (.var z) w 0 then .copyVar y
      else .keep
    else if op == "mul" then
      if isConstBits cs (.var z) w 1 then .copyVar y
      else if isConstBits cs (.var y) w 1 then .copyVar z
      else if (isConstBits cs (.var z) w 0 || isConstBits cs (.var y) w 0) && ty.width == w then
        .foldLit (.lit (.scalar 0)) (.bits w 0#w)
      else .keep
    else if op == "land" then
      if y == z then .copyVar y
      else if (isConstBits cs (.var z) w 0 || isConstBits cs (.var y) w 0) && ty.width == w then
        .foldLit (.lit (.scalar 0)) (.bits w 0#w)
      else .keep
    else if op == "lor" then
      if y == z || isConstBits cs (.var z) w 0 then .copyVar y
      else if isConstBits cs (.var y) w 0 then .copyVar z
      else .keep
    else if op == "xor" then
      if y == z && ty.width == w then .foldLit (.lit (.scalar 0)) (.bits w 0#w)
      else if isConstBits cs (.var z) w 0 then .copyVar y
      else if isConstBits cs (.var y) w 0 then .copyVar z
      else .keep
    else if op == "decEq" || op == "beq" || op == "decLe" || op == "ble" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true) else .keep
    else if op == "decLt" || op == "blt" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 0)) (PVal.bool false) else .keep
    else .keep
  | _ => .keep

/-- Algebraic, identity, and reflexive simplifications for `Int.*` primitives. -/
private def simpIntPrim (ty : LcTy) (op : String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  match args with
  | [.var y, .var z] =>
    if op == "add" then
      if isConstInt cs (.var z) 0 then .copyVar y
      else if isConstInt cs (.var y) 0 then .copyVar z
      else .keep
    else if op == "sub" then
      if isConstInt cs (.var z) 0 then .copyVar y else .keep
    else if op == "mul" then
      if isConstInt cs (.var z) 1 then .copyVar y
      else if isConstInt cs (.var y) 1 then .copyVar z
      else .keep
    else if op == "decEq" || op == "decLe" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true) else .keep
    else if op == "decLt" then
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 0)) (PVal.bool false) else .keep
    else .keep
  | _ => .keep

/-- Algebraic, identity, and reflexive simplifications for `Int64.*` primitives. -/
private def simpInt64Prim (ty : LcTy) (op : String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  if op == "decEq" || op == "decLe" then
    match args with
    | [.var y, .var z] =>
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true) else .keep
    | _ => .keep
  else if op == "decLt" then
    match args with
    | [.var y, .var z] =>
      if y == z && ty.width == 8 then .foldLit (.lit (.scalar 0)) (PVal.bool false) else .keep
    | _ => .keep
  else if op == "add" || op == "sub" || op == "mul" ||
      op == "land" || op == "lor" || op == "xor" then
    simpUintPrim ty 64 op args cs
  else .keep

/-- Algebraic, identity, and reflexive simplifications for `String.*` primitives. -/
private def simpStringPrim (ty : LcTy) (rest : List String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  match rest with
  | [op] =>
    if op == "propagateMark" then
      match args with | [_, .var y] => .copyVar y | _ => .keep
    else if op == "append" then
      match args with
      | [.var y, .var z] =>
        if isConstStr cs (.var z) "" then .copyVar y
        else if isConstStr cs (.var y) "" then .copyVar z
        else .keep
      | _ => .keep
    else if op == "decEq" then
      match args with
      | [.var y, .var z] =>
        if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true) else .keep
      | _ => .keep
    else .keep
  | _ => .keep

/-- Algebraic, identity, and reflexive simplifications for all built-in `primP` primitives. -/
private def simpPrimAlg (ty : LcTy) (f : String) (args : List LcArg)
    (cs : List (Nat × PVal)) : SimpAction :=
  match splitDot f with
  | p1 :: rest1 =>
    if p1 == "String" then simpStringPrim ty rest1 args cs
    else match rest1 with
      | [op] =>
        if p1 == "Nat" then simpNatPrim ty op args cs
        else if p1 == "Int" then simpIntPrim ty op args cs
        else if p1 == "Int64" then simpInt64Prim ty op args cs
        else if p1 == "Float" then
          if op == "toBits" || op == "ofBits" || op == "toModel" || op == "ofModel" then
            match args with | [.var y] => .copyVar y | _ => .keep
          else .keep
        else if p1 == "Array" then
          if op == "propagateMark" then
            match args with | [_, _, _, .var y] => .copyVar y | _ => .keep
          else .keep
        else if p1 == "ByteArray" then
          if op == "propagateMark" then
            match args with | [_, .var y] => .copyVar y | _ => .keep
          else if op == "beq" || op == "decEq" then
            match args with
            | [.var y, .var z] =>
              if y == z && ty.width == 8 then .foldLit (.lit (.scalar 1)) (PVal.bool true)
              else .keep
            | _ => .keep
          else .keep
        else match uintWidth? p1 with
          | some w => simpUintPrim ty w op args cs
          | none => .keep
      | _ => .keep
  | [] => .keep

/-- Top-level single-expression value simplifier on an already-substituted `LcVal`. -/
private def simpVal (ty : LcTy) (v : LcVal) (cs : List (Nat × PVal))
    (ks : List (Nat × List LcArg × Option (List UInt8))) : SimpAction :=
  match v with
  | .oproj i y =>
    match (lookupConst cs y).bind (·.getObj? i) with
    | some r =>
      match pvalToLcVal? ty r with
      | some vl => .foldLit vl r
      | none => .keep
    | none =>
      match lookupCtor ks y with
      | some (args, _) =>
        match args[i]? with
        | some (.var z) => .copyVar z
        | some .erased => .foldLit .erased .erased
        | none => .keep
      | none => .keep
  | .uproj i y =>
    match (lookupConst cs y).bind (·.getUsize? i) with
    | some r =>
      match pvalToLcVal? ty r with
      | some vl => .foldLit vl r
      | none => .keep
    | none =>
      match lookupCtor ks y with
      | some (args, some scal) =>
        if args.length ≤ i && 8 * (i - args.length) + 8 ≤ scal.length && ty.width == 64 then
          let bv := PVal.readBitsLE 64 scal (8 * (i - args.length))
          .foldLit (.lit (.scalar bv.toNat)) (.bits 64 bv)
        else .keep
      | _ => .keep
  | .sproj n off y =>
    match (lookupConst cs y).bind (·.getScalar? n off ty) with
    | some r =>
      match pvalToLcVal? ty r with
      | some vl => .foldLit vl r
      | none => .keep
    | none =>
      match lookupCtor ks y with
      | some (args, some scal) =>
        if args.length ≤ n && 8 * (n - args.length) + off + ty.toTTy.bytes ≤ scal.length then
          let bv := PVal.readBitsLE ty.width scal (8 * (n - args.length) + off)
          .foldLit (.lit (.scalar bv.toNat)) (.bits ty.width bv)
        else .keep
      | _ => .keep
  | .box t y =>
    if !t.isScalar then .copyVar y
    else
      match (lookupConst cs y).bind (PVal.box t) with
      | some r =>
        match pvalToLcVal? ty r with
        | some vl => .foldLit vl r
        | none => .keep
      | none => .keep
  | .unbox y =>
    match (lookupConst cs y).bind (PVal.unbox ty) with
    | some r =>
      match pvalToLcVal? ty r with
      | some vl => .foldLit vl r
      | none => .keep
    | none => .keep
  | .fap f args =>
    if pIsPrimName f && f != "outOfBounds._redArg" then
      match (evalArgsConst cs args).bind (primP f) with
      | some r =>
        match pvalToLcVal? ty r with
        | some vl => .foldLit vl r
        | none => simpPrimAlg ty f args cs
      | none => simpPrimAlg ty f args cs
    else .keep
  | _ => .keep

/-! ## 3. Soundness of `simpNatPrim`, `simpUintPrim`, `simpPrimAlg`, and `simpVal` -/

/-- Soundness predicate for a `SimpAction` relative to result `r` in environment `ρ`. -/
private def SimpActionOk (ρ : PValEnv) (ty : LcTy) (r : PVal) : SimpAction → Prop
  | .keep => True
  | .copyVar y => ρ y = some r
  | .foldLit v pv => pv = r ∧ ∀ ar Δ K X, K r → PVal.wp ar Δ ρ ty v K X

private theorem foldLit_nat_ok {ρ : PValEnv} {ty : LcTy} {n : Nat} :
    SimpActionOk ρ ty (.nat n) (.foldLit (.lit (.nat n)) (.nat n)) :=
  ⟨rfl, fun _ _ _ _ hk => hk⟩

private theorem foldLit_bool_ok {ρ : PValEnv} {ty : LcTy} (hw : ty.width = 8) (b : Bool) :
    SimpActionOk ρ ty (PVal.bool b)
      (.foldLit (.lit (.scalar (if b then 1 else 0))) (PVal.bool b)) := by
  refine ⟨rfl, fun _ _ _ _ hk => ?_⟩
  cases ty <;> simp [LcTy.width] at hw
  cases b <;> exact hk

private theorem foldLit_bits0_ok {ρ : PValEnv} {ty : LcTy} {w : Nat} (hw : ty.width = w) :
    SimpActionOk ρ ty (.bits w 0#w) (.foldLit (.lit (.scalar 0)) (.bits w 0#w)) := by
  refine ⟨rfl, fun _ _ _ _ hk => ?_⟩
  dsimp only [PVal.wp]; subst hw; exact hk

private theorem evalArgs_one {ρ : PValEnv} {y : Nat} {vs : List PVal}
    (h : ρ.evalArgs [.var y] = some vs) :
    ∃ vy, ρ y = some vy ∧ vs = [vy] := by
  dsimp only [PValEnv.evalArgs, PValEnv.evalArg] at h
  cases hy : ρ y with
  | none => simp [hy] at h
  | some vy => simp only [hy, Option.some.injEq] at h; exact ⟨vy, rfl, h.symm⟩

private theorem evalArgs_two {ρ : PValEnv} {a b : LcArg} {vs : List PVal}
    (h : ρ.evalArgs [a, b] = some vs) :
    ∃ va vb, ρ.evalArg a = some va ∧ ρ.evalArg b = some vb ∧ vs = [va, vb] := by
  dsimp only [PValEnv.evalArgs] at h
  cases ha : ρ.evalArg a with
  | none => simp [ha] at h
  | some va =>
    cases hb : ρ.evalArg b with
    | none => simp [ha, hb] at h
    | some vb => simp only [ha, hb, Option.some.injEq] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩

private theorem evalArgs_four {ρ : PValEnv} {a1 a2 a3 : LcArg} {y : Nat} {vs : List PVal}
    (h : ρ.evalArgs [a1, a2, a3, .var y] = some vs) :
    ∃ v1 v2 v3 vy, ρ y = some vy ∧ vs = [v1, v2, v3, vy] := by
  dsimp only [PValEnv.evalArgs] at h
  cases h1 : ρ.evalArg a1 <;> rw [h1] at h
  · cases h
  cases h2 : ρ.evalArg a2 <;> rw [h2] at h
  · cases h
  cases h3 : ρ.evalArg a3 <;> rw [h3] at h
  · cases h
  dsimp only [PValEnv.evalArg] at h
  cases h4 : ρ y <;> simp [h4] at h
  exact ⟨_, _, _, _, rfl, h.symm⟩

private theorem isConstNat_eq {cs : List (Nat × PVal)} {ρ : PValEnv} {y n : Nat} {v : PVal}
    (hc : ConstOk cs ρ) (h : isConstNat cs (.var y) n = true) (hρ : ρ y = some v) :
    v = .nat n := by
  have h0 := isConstNat_sound hc h; dsimp only [PValEnv.evalArg] at h0; simp [hρ] at h0; exact h0

private theorem isConstInt_eq {cs : List (Nat × PVal)} {ρ : PValEnv} {y : Nat} {n : Int}
    {v : PVal} (hc : ConstOk cs ρ) (h : isConstInt cs (.var y) n = true) (hρ : ρ y = some v) :
    v = .int n := by
  have h0 := isConstInt_sound hc h; dsimp only [PValEnv.evalArg] at h0; simp [hρ] at h0; exact h0

private theorem isConstStr_eq {cs : List (Nat × PVal)} {ρ : PValEnv} {y : Nat} {t : String}
    {v : PVal} (hc : ConstOk cs ρ) (h : isConstStr cs (.var y) t = true) (hρ : ρ y = some v) :
    v = .str t := by
  have h0 := isConstStr_sound hc h; dsimp only [PValEnv.evalArg] at h0; simp [hρ] at h0; exact h0

private theorem isConstBits_eq {cs : List (Nat × PVal)} {ρ : PValEnv} {y w n : Nat} {v : PVal}
    (hc : ConstOk cs ρ) (h : isConstBits cs (.var y) w n = true) (hρ : ρ y = some v) :
    v = .bits w (BitVec.ofNat w n) := by
  have h0 := isConstBits_sound hc h; dsimp only [PValEnv.evalArg] at h0; simp [hρ] at h0; exact h0

private theorem simpNatPrim_sound {ρ : PValEnv} {ty : LcTy} {op : String} {args : List LcArg}
    {cs : List (Nat × PVal)} (hc : ConstOk cs ρ) {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primNatP op vs = some r) :
    SimpActionOk ρ ty r (simpNatPrim ty op args cs) := by
  match args with
  | [.var y, .var z] =>
    obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
    dsimp only [PValEnv.evalArg] at ha hb
    have same : y = z → vb = va := fun h => by
      subst h; rw [ha, Option.some.injEq] at hb; exact hb.symm
    dsimp only [simpNatPrim]
    by_cases h_add : op = "add"
    · subst h_add; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hz : isConstNat cs (.var z) 0 = true
      · rw [ite_eq_left hz]; rw [isConstNat_eq hc hz hb] at hr
        rwa [primNatP_right_id (by simp) hr]
      · rw [ite_eq_right hz]
        by_cases hy : isConstNat cs (.var y) 0 = true
        · rw [ite_eq_left hy]; rw [isConstNat_eq hc hy ha] at hr
          rwa [primNatP_left_id (by simp) hr]
        · rw [ite_eq_right hy]; trivial
    · rw [ite_eq_right (by simp [h_add])]
      by_cases h_sub : op = "sub"
      · subst h_sub; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hc1 : (y == z || isConstNat cs (.var y) 0) = true
        · rw [ite_eq_left hc1]
          rcases Bool.or_eq_true _ _ |>.mp hc1 with hyz | hy0
          · rw [same (beq_iff_eq.mp hyz)] at hr
            rw [(primNatP_diag hr).2.1 (Or.inl rfl)]; exact foldLit_nat_ok
          · rw [primNatP_absorb (Or.inl ⟨isConstNat_eq hc hy0 ha, Or.inl rfl⟩) hr]
            exact foldLit_nat_ok
        · rw [ite_eq_right hc1]
          by_cases hz : isConstNat cs (.var z) 0 = true
          · rw [ite_eq_left hz]; rw [isConstNat_eq hc hz hb] at hr
            rwa [primNatP_right_id (by simp) hr]
          · rw [ite_eq_right hz]; trivial
      · rw [ite_eq_right (by simp [h_sub])]
        by_cases h_mul : op = "mul"
        · subst h_mul; simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hz1 : isConstNat cs (.var z) 1 = true
          · rw [ite_eq_left hz1]; rw [isConstNat_eq hc hz1 hb] at hr
            rwa [primNatP_right_id (by simp) hr]
          · rw [ite_eq_right hz1]
            by_cases hy1 : isConstNat cs (.var y) 1 = true
            · rw [ite_eq_left hy1]; rw [isConstNat_eq hc hy1 ha] at hr
              rwa [primNatP_left_id (by simp) hr]
            · rw [ite_eq_right hy1]
              by_cases h0 : (isConstNat cs (.var z) 0 || isConstNat cs (.var y) 0) = true
              · rw [ite_eq_left h0]
                rcases Bool.or_eq_true _ _ |>.mp h0 with hz0 | hy0
                · rw [primNatP_absorb (Or.inr (Or.inl ⟨isConstNat_eq hc hz0 hb, Or.inl rfl⟩)) hr]
                  exact foldLit_nat_ok
                · rw [primNatP_absorb (Or.inl ⟨isConstNat_eq hc hy0 ha, Or.inr (Or.inl rfl)⟩) hr]
                  exact foldLit_nat_ok
              · rw [ite_eq_right h0]; trivial
        · rw [ite_eq_right (by simp [h_mul])]
          by_cases h_div : op = "div"
          · subst h_div; simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hz1 : isConstNat cs (.var z) 1 = true
            · rw [ite_eq_left hz1]; rw [isConstNat_eq hc hz1 hb] at hr
              rwa [primNatP_right_id (by simp) hr]
            · rw [ite_eq_right hz1]; trivial
          · rw [ite_eq_right (by simp [h_div])]
            by_cases h_mod : op = "mod"
            · subst h_mod; simp only [beq_self_eq_true, ↓reduceIte]
              by_cases hz1 : isConstNat cs (.var z) 1 = true
              · rw [ite_eq_left hz1]
                rw [primNatP_absorb (Or.inr (Or.inr ⟨isConstNat_eq hc hz1 hb, rfl⟩)) hr]
                exact foldLit_nat_ok
              · rw [ite_eq_right hz1]; trivial
            · rw [ite_eq_right (by simp [h_mod])]
              by_cases h_sh : (op == "shiftLeft" || op == "shiftRight") = true
              · rw [ite_eq_left h_sh]
                by_cases hz0 : isConstNat cs (.var z) 0 = true
                · rw [ite_eq_left hz0]; rw [isConstNat_eq hc hz0 hb] at hr
                  simp only [Bool.or_eq_true, beq_iff_eq] at h_sh
                  rwa [primNatP_right_id (Or.inl ⟨rfl, by rcases h_sh with rfl | rfl <;> simp⟩) hr]
                · rw [ite_eq_right hz0]; trivial
              · rw [ite_eq_right h_sh]
                by_cases h_and : op = "land"
                · subst h_and; simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases hyz : (y == z) = true
                  · rw [ite_eq_left hyz]; rw [same (beq_iff_eq.mp hyz)] at hr
                    rwa [(primNatP_diag hr).1 (Or.inl rfl)]
                  · rw [ite_eq_right hyz]
                    by_cases h0 : (isConstNat cs (.var z) 0 || isConstNat cs (.var y) 0) = true
                    · rw [ite_eq_left h0]
                      rcases Bool.or_eq_true _ _ |>.mp h0 with hz0 | hy0
                      · rw [primNatP_absorb
                          (Or.inr (Or.inl ⟨isConstNat_eq hc hz0 hb, Or.inr rfl⟩)) hr]
                        exact foldLit_nat_ok
                      · rw [primNatP_absorb
                          (Or.inl ⟨isConstNat_eq hc hy0 ha, Or.inr (Or.inr rfl)⟩) hr]
                        exact foldLit_nat_ok
                    · rw [ite_eq_right h0]; trivial
                · rw [ite_eq_right (by simp [h_and])]
                  by_cases h_or : op = "lor"
                  · subst h_or; simp only [beq_self_eq_true, ↓reduceIte]
                    by_cases hc1 : (y == z || isConstNat cs (.var z) 0) = true
                    · rw [ite_eq_left hc1]
                      rcases Bool.or_eq_true _ _ |>.mp hc1 with hyz | hz0
                      · rw [same (beq_iff_eq.mp hyz)] at hr
                        rwa [(primNatP_diag hr).1 (Or.inr rfl)]
                      · rw [isConstNat_eq hc hz0 hb] at hr
                        rwa [primNatP_right_id (by simp) hr]
                    · rw [ite_eq_right hc1]
                      by_cases hy0 : isConstNat cs (.var y) 0 = true
                      · rw [ite_eq_left hy0]; rw [isConstNat_eq hc hy0 ha] at hr
                        rwa [primNatP_left_id (by simp) hr]
                      · rw [ite_eq_right hy0]; trivial
                  · rw [ite_eq_right (by simp [h_or])]
                    by_cases h_xor : op = "xor"
                    · subst h_xor; simp only [beq_self_eq_true, ↓reduceIte]
                      by_cases hyz : (y == z) = true
                      · rw [ite_eq_left hyz]; rw [same (beq_iff_eq.mp hyz)] at hr
                        rw [(primNatP_diag hr).2.1 (Or.inr rfl)]; exact foldLit_nat_ok
                      · rw [ite_eq_right hyz]
                        by_cases hz0 : isConstNat cs (.var z) 0 = true
                        · rw [ite_eq_left hz0]; rw [isConstNat_eq hc hz0 hb] at hr
                          rwa [primNatP_right_id (by simp) hr]
                        · rw [ite_eq_right hz0]
                          by_cases hy0 : isConstNat cs (.var y) 0 = true
                          · rw [ite_eq_left hy0]; rw [isConstNat_eq hc hy0 ha] at hr
                            rwa [primNatP_left_id (by simp) hr]
                          · rw [ite_eq_right hy0]; trivial
                    · rw [ite_eq_right (by simp [h_xor])]
                      by_cases h_pow : op = "pow"
                      · subst h_pow; simp only [beq_self_eq_true, ↓reduceIte]
                        by_cases hz0 : isConstNat cs (.var z) 0 = true
                        · rw [ite_eq_left hz0]; rw [isConstNat_eq hc hz0 hb] at hr
                          rw [primNatP_pow_zero hr]; exact foldLit_nat_ok
                        · rw [ite_eq_right hz0]
                          by_cases hz1 : isConstNat cs (.var z) 1 = true
                          · rw [ite_eq_left hz1]; rw [isConstNat_eq hc hz1 hb] at hr
                            rwa [primNatP_right_id (by simp) hr]
                          · rw [ite_eq_right hz1]; trivial
                      · rw [ite_eq_right (by simp [h_pow])]
                        by_cases h_gcd : op = "gcd"
                        · subst h_gcd; simp only [beq_self_eq_true, ↓reduceIte]
                          by_cases hz0 : isConstNat cs (.var z) 0 = true
                          · rw [ite_eq_left hz0]; rw [isConstNat_eq hc hz0 hb] at hr
                            rwa [primNatP_right_id (by simp) hr]
                          · rw [ite_eq_right hz0]
                            by_cases hy0 : isConstNat cs (.var y) 0 = true
                            · rw [ite_eq_left hy0]; rw [isConstNat_eq hc hy0 ha] at hr
                              rwa [primNatP_left_id (by simp) hr]
                            · rw [ite_eq_right hy0]; trivial
                        · rw [ite_eq_right (by simp [h_gcd])]
                          by_cases h_eq : (op == "decEq" || op == "beq" ||
                              op == "decLe" || op == "ble") = true
                          · rw [ite_eq_left h_eq]
                            by_cases hcnd : (y == z && ty.width == 8) = true
                            · rw [ite_eq_left hcnd]
                              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd h_eq
                              rw [same hcnd.1] at hr
                              rw [(primNatP_diag hr).2.2.1
                                (by rcases h_eq with ((rfl | rfl) | rfl) | rfl <;> simp)]
                              exact foldLit_bool_ok hcnd.2 true
                            · rw [ite_eq_right hcnd]; trivial
                          · rw [ite_eq_right h_eq]
                            by_cases h_lt : (op == "decLt" || op == "blt") = true
                            · rw [ite_eq_left h_lt]
                              by_cases hcnd : (y == z && ty.width == 8) = true
                              · rw [ite_eq_left hcnd]
                                simp only [Bool.and_eq_true, Bool.or_eq_true,
                                  beq_iff_eq] at hcnd h_lt
                                rw [same hcnd.1] at hr
                                rw [(primNatP_diag hr).2.2.2 h_lt]
                                exact foldLit_bool_ok hcnd.2 false
                              · rw [ite_eq_right hcnd]; trivial
                            · rw [ite_eq_right h_lt]; trivial
  | [] | [.erased] | [.var _] | .erased :: _ :: _ | [.var _, .erased] => trivial
  | a1 :: a2 :: _ :: _ => cases a1 <;> cases a2 <;> trivial

private theorem simpUintPrim_sound {ρ : PValEnv} {ty : LcTy} {w : Nat} {op : String}
    {args : List LcArg} {cs : List (Nat × PVal)} (hc : ConstOk cs ρ)
    {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primUintP w op vs = some r) :
    SimpActionOk ρ ty r (simpUintPrim ty w op args cs) := by
  match args with
  | [.var y, .var z] =>
    obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
    dsimp only [PValEnv.evalArg] at ha hb
    have same : y = z → vb = va := fun h => by
      subst h; rw [ha, Option.some.injEq] at hb; exact hb.symm
    dsimp only [simpUintPrim]
    by_cases h_add : op = "add"
    · subst h_add; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hz : isConstBits cs (.var z) w 0 = true
      · rw [ite_eq_left hz]; rw [isConstBits_eq hc hz hb] at hr
        rwa [primUintP_right_id (by simp) hr]
      · rw [ite_eq_right hz]
        by_cases hy : isConstBits cs (.var y) w 0 = true
        · rw [ite_eq_left hy]; rw [isConstBits_eq hc hy ha] at hr
          rwa [primUintP_left_id (by simp) hr]
        · rw [ite_eq_right hy]; trivial
    · rw [ite_eq_right (by simp [h_add])]
      by_cases h_sub : op = "sub"
      · subst h_sub; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hcnd : (y == z && ty.width == w) = true
        · rw [ite_eq_left hcnd]; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
          rw [same hcnd.1] at hr
          rw [(primUintP_diag hr).2.1 (Or.inl rfl)]; exact foldLit_bits0_ok hcnd.2
        · rw [ite_eq_right hcnd]
          by_cases hz : isConstBits cs (.var z) w 0 = true
          · rw [ite_eq_left hz]; rw [isConstBits_eq hc hz hb] at hr
            rwa [primUintP_right_id (by simp) hr]
          · rw [ite_eq_right hz]; trivial
      · rw [ite_eq_right (by simp [h_sub])]
        by_cases h_mul : op = "mul"
        · subst h_mul; simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hz1 : isConstBits cs (.var z) w 1 = true
          · rw [ite_eq_left hz1]; rw [isConstBits_eq hc hz1 hb] at hr
            rwa [primUintP_right_id (by simp) hr]
          · rw [ite_eq_right hz1]
            by_cases hy1 : isConstBits cs (.var y) w 1 = true
            · rw [ite_eq_left hy1]; rw [isConstBits_eq hc hy1 ha] at hr
              rwa [primUintP_left_id (by simp) hr]
            · rw [ite_eq_right hy1]
              by_cases hcnd : ((isConstBits cs (.var z) w 0 ||
                  isConstBits cs (.var y) w 0) && ty.width == w) = true
              · rw [ite_eq_left hcnd]
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd
                rcases hcnd with ⟨hz0 | hy0, hw⟩
                · rw [primUintP_absorb_zero ⟨Or.inr (isConstBits_eq hc hz0 hb), Or.inl rfl⟩ hr]
                  exact foldLit_bits0_ok hw
                · rw [primUintP_absorb_zero ⟨Or.inl (isConstBits_eq hc hy0 ha), Or.inl rfl⟩ hr]
                  exact foldLit_bits0_ok hw
              · rw [ite_eq_right hcnd]; trivial
        · rw [ite_eq_right (by simp [h_mul])]
          by_cases h_and : op = "land"
          · subst h_and; simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hyz : (y == z) = true
            · rw [ite_eq_left hyz]; rw [same (beq_iff_eq.mp hyz)] at hr
              rwa [(primUintP_diag hr).1 (Or.inl rfl)]
            · rw [ite_eq_right hyz]
              by_cases hcnd : ((isConstBits cs (.var z) w 0 ||
                  isConstBits cs (.var y) w 0) && ty.width == w) = true
              · rw [ite_eq_left hcnd]
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd
                rcases hcnd with ⟨hz0 | hy0, hw⟩
                · rw [primUintP_absorb_zero ⟨Or.inr (isConstBits_eq hc hz0 hb), Or.inr rfl⟩ hr]
                  exact foldLit_bits0_ok hw
                · rw [primUintP_absorb_zero ⟨Or.inl (isConstBits_eq hc hy0 ha), Or.inr rfl⟩ hr]
                  exact foldLit_bits0_ok hw
              · rw [ite_eq_right hcnd]; trivial
          · rw [ite_eq_right (by simp [h_and])]
            by_cases h_or : op = "lor"
            · subst h_or; simp only [beq_self_eq_true, ↓reduceIte]
              by_cases hc1 : (y == z || isConstBits cs (.var z) w 0) = true
              · rw [ite_eq_left hc1]
                rcases Bool.or_eq_true _ _ |>.mp hc1 with hyz | hz0
                · rw [same (beq_iff_eq.mp hyz)] at hr; rwa [(primUintP_diag hr).1 (Or.inr rfl)]
                · rw [isConstBits_eq hc hz0 hb] at hr; rwa [primUintP_right_id (by simp) hr]
              · rw [ite_eq_right hc1]
                by_cases hy0 : isConstBits cs (.var y) w 0 = true
                · rw [ite_eq_left hy0]; rw [isConstBits_eq hc hy0 ha] at hr
                  rwa [primUintP_left_id (by simp) hr]
                · rw [ite_eq_right hy0]; trivial
            · rw [ite_eq_right (by simp [h_or])]
              by_cases h_xor : op = "xor"
              · subst h_xor; simp only [beq_self_eq_true, ↓reduceIte]
                by_cases hcnd : (y == z && ty.width == w) = true
                · rw [ite_eq_left hcnd]; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
                  rw [same hcnd.1] at hr
                  rw [(primUintP_diag hr).2.1 (Or.inr rfl)]; exact foldLit_bits0_ok hcnd.2
                · rw [ite_eq_right hcnd]
                  by_cases hz0 : isConstBits cs (.var z) w 0 = true
                  · rw [ite_eq_left hz0]; rw [isConstBits_eq hc hz0 hb] at hr
                    rwa [primUintP_right_id (by simp) hr]
                  · rw [ite_eq_right hz0]
                    by_cases hy0 : isConstBits cs (.var y) w 0 = true
                    · rw [ite_eq_left hy0]; rw [isConstBits_eq hc hy0 ha] at hr
                      rwa [primUintP_left_id (by simp) hr]
                    · rw [ite_eq_right hy0]; trivial
              · rw [ite_eq_right (by simp [h_xor])]
                by_cases h_eq : (op == "decEq" || op == "beq" ||
                    op == "decLe" || op == "ble") = true
                · rw [ite_eq_left h_eq]
                  by_cases hcnd : (y == z && ty.width == 8) = true
                  · rw [ite_eq_left hcnd]
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd h_eq
                    rw [same hcnd.1] at hr
                    rw [(primUintP_diag hr).2.2.1
                      (by rcases h_eq with ((rfl | rfl) | rfl) | rfl <;> simp)]
                    exact foldLit_bool_ok hcnd.2 true
                  · rw [ite_eq_right hcnd]; trivial
                · rw [ite_eq_right h_eq]
                  by_cases h_lt : (op == "decLt" || op == "blt") = true
                  · rw [ite_eq_left h_lt]
                    by_cases hcnd : (y == z && ty.width == 8) = true
                    · rw [ite_eq_left hcnd]
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd h_lt
                      rw [same hcnd.1] at hr
                      rw [(primUintP_diag hr).2.2.2 h_lt]
                      exact foldLit_bool_ok hcnd.2 false
                    · rw [ite_eq_right hcnd]; trivial
                  · rw [ite_eq_right h_lt]; trivial
  | [] | [.erased] | [.var _] | .erased :: _ :: _ | [.var _, .erased] => trivial
  | a1 :: a2 :: _ :: _ => cases a1 <;> cases a2 <;> trivial

private theorem simpIntPrim_sound {ρ : PValEnv} {ty : LcTy} {op : String} {args : List LcArg}
    {cs : List (Nat × PVal)} (hc : ConstOk cs ρ) {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primIntP op vs = some r) :
    SimpActionOk ρ ty r (simpIntPrim ty op args cs) := by
  match args with
  | [.var y, .var z] =>
    obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
    dsimp only [PValEnv.evalArg] at ha hb
    have same : y = z → vb = va := fun h => by
      subst h; rw [ha, Option.some.injEq] at hb; exact hb.symm
    dsimp only [simpIntPrim]
    by_cases h_add : op = "add"
    · subst h_add; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hz : isConstInt cs (.var z) 0 = true
      · rw [ite_eq_left hz]; rw [isConstInt_eq hc hz hb] at hr
        rwa [primIntP_right_id (by simp) hr]
      · rw [ite_eq_right hz]
        by_cases hy : isConstInt cs (.var y) 0 = true
        · rw [ite_eq_left hy]; rw [isConstInt_eq hc hy ha] at hr
          rwa [primIntP_left_id (by simp) hr]
        · rw [ite_eq_right hy]; trivial
    · rw [ite_eq_right (by simp [h_add])]
      by_cases h_sub : op = "sub"
      · subst h_sub; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hz : isConstInt cs (.var z) 0 = true
        · rw [ite_eq_left hz]; rw [isConstInt_eq hc hz hb] at hr
          rwa [primIntP_right_id (by simp) hr]
        · rw [ite_eq_right hz]; trivial
      · rw [ite_eq_right (by simp [h_sub])]
        by_cases h_mul : op = "mul"
        · subst h_mul; simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hz : isConstInt cs (.var z) 1 = true
          · rw [ite_eq_left hz]; rw [isConstInt_eq hc hz hb] at hr
            rwa [primIntP_right_id (by simp) hr]
          · rw [ite_eq_right hz]
            by_cases hy : isConstInt cs (.var y) 1 = true
            · rw [ite_eq_left hy]; rw [isConstInt_eq hc hy ha] at hr
              rwa [primIntP_left_id (by simp) hr]
            · rw [ite_eq_right hy]; trivial
        · rw [ite_eq_right (by simp [h_mul])]
          by_cases h_eq : (op == "decEq" || op == "decLe") = true
          · rw [ite_eq_left h_eq]
            by_cases hcnd : (y == z && ty.width == 8) = true
            · rw [ite_eq_left hcnd]
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd h_eq
              rw [same hcnd.1] at hr; rw [(primIntP_diag hr).2.1 h_eq]
              exact foldLit_bool_ok hcnd.2 true
            · rw [ite_eq_right hcnd]; trivial
          · rw [ite_eq_right h_eq]
            by_cases h_lt : op = "decLt"
            · subst h_lt; simp only [beq_self_eq_true, ↓reduceIte]
              by_cases hcnd : (y == z && ty.width == 8) = true
              · rw [ite_eq_left hcnd]; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
                rw [same hcnd.1] at hr; rw [(primIntP_diag hr).2.2 rfl]
                exact foldLit_bool_ok hcnd.2 false
              · rw [ite_eq_right hcnd]; trivial
            · rw [ite_eq_right (by simp [h_lt])]; trivial
  | [] | [.erased] | [.var _] | .erased :: _ :: _ | [.var _, .erased] => trivial
  | a1 :: a2 :: _ :: _ => cases a1 <;> cases a2 <;> trivial

private theorem simpInt64Prim_sound {ρ : PValEnv} {ty : LcTy} {op : String} {args : List LcArg}
    {cs : List (Nat × PVal)} (hc : ConstOk cs ρ) {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primInt64P op vs = some r) :
    SimpActionOk ρ ty r (simpInt64Prim ty op args cs) := by
  dsimp only [simpInt64Prim]
  by_cases h_eq : (op == "decEq" || op == "decLe") = true
  · rw [ite_eq_left h_eq]
    rcases args with _ | ⟨_ | y, _ | ⟨_ | z, _ | _⟩⟩ <;> try trivial
    dsimp only
    by_cases hcnd : (y == z && ty.width == 8) = true
    · rw [ite_eq_left hcnd]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd h_eq
      obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
      rcases hcnd with ⟨rfl, hw⟩; rw [ha, Option.some.injEq] at hb; subst hb
      rw [(primInt64P_diag hr).1 h_eq]; exact foldLit_bool_ok hw true
    · rw [ite_eq_right hcnd]; trivial
  · rw [ite_eq_right h_eq]
    by_cases h_lt : op = "decLt"
    · subst h_lt; simp only [beq_self_eq_true, ↓reduceIte]
      rcases args with _ | ⟨_ | y, _ | ⟨_ | z, _ | _⟩⟩ <;> try trivial
      dsimp only
      by_cases hcnd : (y == z && ty.width == 8) = true
      · rw [ite_eq_left hcnd]; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
        obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
        rcases hcnd with ⟨rfl, hw⟩; rw [ha, Option.some.injEq] at hb; subst hb
        rw [(primInt64P_diag hr).2 rfl]; exact foldLit_bool_ok hw false
      · rw [ite_eq_right hcnd]; trivial
    · rw [ite_eq_right (by simp [h_lt])]
      by_cases h_arith : (op == "add" || op == "sub" || op == "mul" ||
          op == "land" || op == "lor" || op == "xor") = true
      · rw [ite_eq_left h_arith]
        simp only [Bool.or_eq_true, beq_iff_eq] at h_arith
        rcases h_arith with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
          exact simpUintPrim_sound hc hev hr
      · rw [ite_eq_right h_arith]; trivial

private theorem simpStringPrim_sound {ρ : PValEnv} {ty : LcTy} {rest : List String}
    {args : List LcArg} {cs : List (Nat × PVal)} (hc : ConstOk cs ρ)
    {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primStringP rest vs = some r) :
    SimpActionOk ρ ty r (simpStringPrim ty rest args cs) := by
  match rest with
  | [p] =>
    dsimp only [simpStringPrim]
    by_cases hp : p = "propagateMark"
    · subst hp; simp only [beq_self_eq_true, ↓reduceIte]
      rcases args with _ | ⟨_, _ | ⟨_ | y, _ | _⟩⟩ <;> try trivial
      obtain ⟨_, _, _, hb, rfl⟩ := evalArgs_two hev; cases hr; exact hb
    · rw [ite_eq_right (by simp [hp])]
      by_cases ha : p = "append"
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
        rcases args with _ | ⟨_ | x, _ | ⟨_ | y, _ | _⟩⟩ <;> try trivial
        dsimp only
        obtain ⟨va, vb, ha', hb', rfl⟩ := evalArgs_two hev
        dsimp only [PValEnv.evalArg] at ha' hb'
        by_cases hz : isConstStr cs (.var y) "" = true
        · rw [ite_eq_left hz]
          rwa [(primStringP_append_id (Or.inl rfl) hr).1 (isConstStr_eq hc hz hb')]
        · rw [ite_eq_right hz]
          by_cases hy : isConstStr cs (.var x) "" = true
          · rw [ite_eq_left hy]
            rwa [(primStringP_append_id (Or.inl rfl) hr).2 (isConstStr_eq hc hy ha')]
          · rw [ite_eq_right hy]; trivial
      · rw [ite_eq_right (by simp [ha])]
        by_cases heq : p = "decEq"
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
          rcases args with _ | ⟨_ | x, _ | ⟨_ | y, _ | _⟩⟩ <;> try trivial
          dsimp only
          by_cases hcnd : (x == y && ty.width == 8) = true
          · rw [ite_eq_left hcnd]; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
            obtain ⟨va, vb, ha', hb', rfl⟩ := evalArgs_two hev
            rcases hcnd with ⟨rfl, hw⟩; rw [ha', Option.some.injEq] at hb'; subst hb'
            rw [primStringP_diag hr]; exact foldLit_bool_ok hw true
          · rw [ite_eq_right hcnd]; trivial
        · rw [ite_eq_right (by simp [heq])]; trivial
  | [] | _ :: _ :: _ => trivial

private theorem dite_opt_some {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P)
    (h : dite c t e = some v) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem uintWidth?_cases {ty : String} {w : Nat} (hw : uintWidth? ty = some w) :
    (ty = "UInt8" ∧ w = 8) ∨ (ty = "UInt16" ∧ w = 16) ∨
    (ty = "UInt32" ∧ w = 32) ∨ (ty = "UInt64" ∧ w = 64) ∨
    (ty = "USize" ∧ w = 64) := by
  unfold uintWidth? uintWidth?.match_1 at hw
  exact dite_opt_some (fun h hw => by subst h; cases hw; exact Or.inl ⟨rfl, rfl⟩) (fun _ =>
    dite_opt_some (fun h hw => by subst h; cases hw; exact Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun _ =>
    dite_opt_some (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (fun _ hw => by cases hw))))) hw

private theorem simpPrimAlg_sound {ρ : PValEnv} {ty : LcTy} {f : String} {args : List LcArg}
    {cs : List (Nat × PVal)} (hc : ConstOk cs ρ) {vs : List PVal} {r : PVal}
    (hev : ρ.evalArgs args = some vs) (hr : primP f vs = some r) :
    SimpActionOk ρ ty r (simpPrimAlg ty f args cs) := by
  dsimp only [simpPrimAlg]
  cases hsp : splitDot f with
  | nil =>
    have hn : primP f vs = none := by unfold primP; rw [hsp]
    rw [hn] at hr; exact nomatch hr
  | cons p1 rest1 =>
    dsimp only
    by_cases hstr : p1 = "String"
    · subst hstr; simp only [beq_self_eq_true, ↓reduceIte]
      have hr' : primStringP rest1 vs = some r := by rw [← hr]; unfold primP; rw [hsp]; rfl
      exact simpStringPrim_sound hc hev hr'
    · rw [ite_eq_right (by simp [hstr])]
      match rest1 with
      | [op] =>
        dsimp only
        by_cases hnat : p1 = "Nat"
        · subst hnat; simp only [beq_self_eq_true, ↓reduceIte]
          have hr' : primNatP op vs = some r := by rw [← hr]; unfold primP; rw [hsp]; rfl
          exact simpNatPrim_sound hc hev hr'
        · rw [ite_eq_right (by simp [hnat])]
          by_cases hint : p1 = "Int"
          · subst hint; simp only [beq_self_eq_true, ↓reduceIte]
            have hr' : primIntP op vs = some r := by rw [← hr]; unfold primP; rw [hsp]; rfl
            exact simpIntPrim_sound hc hev hr'
          · rw [ite_eq_right (by simp [hint])]
            by_cases hi64 : p1 = "Int64"
            · subst hi64; simp only [beq_self_eq_true, ↓reduceIte]
              have hr' : primInt64P op vs = some r := by rw [← hr]; unfold primP; rw [hsp]; rfl
              exact simpInt64Prim_sound hc hev hr'
            · rw [ite_eq_right (by simp [hi64])]
              by_cases hfl : p1 = "Float"
              · subst hfl; simp only [beq_self_eq_true, ↓reduceIte]
                by_cases hop : (op == "toBits" || op == "ofBits" ||
                    op == "toModel" || op == "ofModel") = true
                · rw [ite_eq_left hop]
                  rcases args with _ | ⟨_ | y, _ | _⟩ <;> try trivial
                  obtain ⟨vy, hy, rfl⟩ := evalArgs_one hev
                  simp only [Bool.or_eq_true, beq_iff_eq] at hop
                  have hr' : primFloatP op [vy] = some r := by
                    rw [← hr]; unfold primP; rw [hsp]; rfl
                  rwa [primFloatP_unary_id
                    (by rcases hop with ((rfl | rfl) | rfl) | rfl <;> simp) hr']
                · rw [ite_eq_right hop]; trivial
              · rw [ite_eq_right (by simp [hfl])]
                by_cases harr : p1 = "Array"
                · subst harr; simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases hop : op = "propagateMark"
                  · subst hop; simp only [beq_self_eq_true, ↓reduceIte]
                    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_ | y, _ | _⟩⟩⟩⟩ <;> try trivial
                    obtain ⟨v1, v2, v3, vy, hy, rfl⟩ := evalArgs_four hev
                    have hpm : some vy = some r := by
                      rw [← hr]; unfold primP; rw [hsp]; rfl
                    injection hpm with hpm'; subst hpm'; exact hy
                  · rw [ite_eq_right (by simp [hop])]; trivial
                · rw [ite_eq_right (by simp [harr])]
                  by_cases hba : p1 = "ByteArray"
                  · subst hba; simp only [beq_self_eq_true, ↓reduceIte]
                    by_cases hop : op = "propagateMark"
                    · subst hop; simp only [beq_self_eq_true, ↓reduceIte]
                      rcases args with _ | ⟨_, _ | ⟨_ | y, _ | _⟩⟩ <;> try trivial
                      obtain ⟨v1, vy, _, hb, rfl⟩ := evalArgs_two hev
                      have hpm : some vy = some r := by
                        rw [← hr]; unfold primP; rw [hsp]; rfl
                      injection hpm with hpm'; subst hpm'; exact hb
                    · rw [ite_eq_right (by simp [hop])]
                      by_cases heq : (op == "beq" || op == "decEq") = true
                      · rw [ite_eq_left heq]
                        rcases args with _ | ⟨_ | y, _ | ⟨_ | z, _ | _⟩⟩ <;> try trivial
                        dsimp only
                        by_cases hcnd : (y == z && ty.width == 8) = true
                        · rw [ite_eq_left hcnd]
                          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd heq
                          obtain ⟨va, vb, ha, hb, rfl⟩ := evalArgs_two hev
                          rcases hcnd with ⟨rfl, hw⟩; rw [ha, Option.some.injEq] at hb; subst hb
                          have hr' : primByteArrayP op [va, va] = some r := by
                            rw [← hr]; unfold primP; rw [hsp]; rfl
                          rw [primByteArrayP_diag heq hr']; exact foldLit_bool_ok hw true
                        · rw [ite_eq_right hcnd]; trivial
                      · rw [ite_eq_right heq]; trivial
                  · rw [ite_eq_right (by simp [hba])]
                    cases hu : uintWidth? p1 with
                    | none => trivial
                    | some w =>
                      have hr' : primUintP w op vs = some r := by
                        rw [← hr]; unfold primP; rw [hsp]
                        rcases uintWidth?_cases hu with
                          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                          rfl
                      exact simpUintPrim_sound hc hev hr'
      | [] | _ :: _ :: _ => trivial

private theorem foldConst_ok {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {cs : List (Nat × PVal)} {y : Nat} {f : PVal → Option PVal} {r : PVal}
    {K : PPost} {X : PXPost}
    (hc : ConstOk cs ρ) (hco : (lookupConst cs y).bind f = some r)
    (hwp : match (ρ y).bind f with | some r' => K r' | none => False) :
    match (match pvalToLcVal? ty r with | some vl => SimpAction.foldLit vl r | none => .keep) with
    | .keep => True
    | .copyVar y => ∃ r', ρ y = some r' ∧ K r'
    | .foldLit vl pv => K pv ∧ PVal.wp ar Δ ρ ty vl K X := by
  cases hlc : lookupConst cs y with
  | none => simp [hlc] at hco
  | some pv =>
    simp only [hlc, Option.bind_some] at hco
    rw [lookupConst_sound hc hlc, Option.bind_some, hco] at hwp
    cases hv : pvalToLcVal? ty r with
    | none => trivial
    | some vl => exact ⟨hwp, pvalToLcVal?_sound hv hwp⟩

private theorem simpVal_sound {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy} {v : LcVal}
    {cs : List (Nat × PVal)} {ks : List (Nat × List LcArg × Option (List UInt8))}
    {K : PPost} {X : PXPost}
    (hc : ConstOk cs ρ) (hk : CtorOk ks ρ)
    (hwp : PVal.wp ar Δ ρ ty v K X) :
    match simpVal ty v cs ks with
    | .keep => True
    | .copyVar y => ∃ r, ρ y = some r ∧ K r
    | .foldLit vl pv => K pv ∧ PVal.wp ar Δ ρ ty vl K X := by
  cases v with
  | oproj i y =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    cases hco : (lookupConst cs y).bind (·.getObj? i) with
    | some r => exact foldConst_ok hc hco hwp
    | none =>
      cases hck : lookupCtor ks y with
      | none => trivial
      | some pair =>
        rcases pair with ⟨args, oscal⟩
        obtain ⟨cidx, objs, scal, hρy, hev, _⟩ := lookupCtor_sound hk hck
        rw [hρy, Option.bind_some] at hwp; dsimp only [PVal.getObj?] at hwp
        cases hgi : args[i]? with
        | none => dsimp only; rw [hgi]; trivial
        | some a =>
          dsimp only; rw [hgi]; rw [evalArgs_getElem? hev hgi] at hwp
          cases a with
          | var z =>
            dsimp only [PValEnv.evalArg] at hwp
            cases hz : ρ z <;> simp [hz] at hwp; exact ⟨_, hz, hwp⟩
          | erased => exact ⟨hwp, hwp⟩
  | uproj i y =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    cases hco : (lookupConst cs y).bind (·.getUsize? i) with
    | some r => exact foldConst_ok hc hco hwp
    | none =>
      cases hck : lookupCtor ks y with
      | none => trivial
      | some pair =>
        rcases pair with ⟨args, _ | scal⟩
        · trivial
        · dsimp only
          by_cases hcnd :
              (args.length ≤ i && 8 * (i - args.length) + 8 ≤ scal.length && ty.width == 64) = true
          · rw [ite_eq_left hcnd]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcnd
            obtain ⟨_, objs, scal', hρy, hev, hsc⟩ := lookupCtor_sound hk hck
            cases hsc scal rfl
            rw [hρy, Option.bind_some] at hwp; dsimp only [PVal.getUsize?] at hwp
            rw [evalArgs_length hev] at hwp; simp only [hcnd.1.1, hcnd.1.2, ↓reduceIte] at hwp
            refine ⟨hwp, ?_⟩
            dsimp only [PVal.wp]; rw [hcnd.2]; simpa [BitVec.ofNat_toNat] using hwp
          · rw [ite_eq_right hcnd]; trivial
  | sproj n off y =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    cases hco : (lookupConst cs y).bind (·.getScalar? n off ty) with
    | some r => exact foldConst_ok hc hco hwp
    | none =>
      cases hck : lookupCtor ks y with
      | none => trivial
      | some pair =>
        rcases pair with ⟨args, _ | scal⟩
        · trivial
        · dsimp only
          by_cases hcnd :
              (args.length ≤ n && 8 * (n - args.length) + off + ty.toTTy.bytes ≤ scal.length) = true
          · rw [ite_eq_left hcnd]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
            obtain ⟨_, objs, scal', hρy, hev, hsc⟩ := lookupCtor_sound hk hck
            cases hsc scal rfl
            rw [hρy, Option.bind_some] at hwp; dsimp only [PVal.getScalar?] at hwp
            rw [evalArgs_length hev] at hwp; simp only [hcnd.1, hcnd.2, ↓reduceIte] at hwp
            exact ⟨hwp, by dsimp only [PVal.wp]; simpa [BitVec.ofNat_toNat] using hwp⟩
          · rw [ite_eq_right hcnd]; trivial
  | box t y =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    by_cases hns : (!t.isScalar) = true
    · rw [ite_eq_left hns]
      cases hy : ρ y with
      | none => simp [hy] at hwp
      | some vy =>
        simp only [hy, Option.bind_some] at hwp
        cases t <;> simp [LcTy.isScalar] at hns <;> simp only [PVal.box] at hwp <;>
          exact ⟨vy, hy, hwp⟩
    · rw [ite_eq_right hns]
      cases hco : (lookupConst cs y).bind (PVal.box t) with
      | none => trivial
      | some r => exact foldConst_ok hc hco hwp
  | unbox y =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    cases hco : (lookupConst cs y).bind (PVal.unbox ty) with
    | none => trivial
    | some r => exact foldConst_ok hc hco hwp
  | fap f args =>
    dsimp only [simpVal, PVal.wp] at hwp ⊢
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · rw [ite_eq_left hp]
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      cases has : ρ.evalArgs args with
      | none => simp [has] at hwp
      | some vs =>
        have hoob : (f == "outOfBounds._redArg") = false := beq_false_of_ne hp.2
        simp only [has, hoob, Bool.false_eq_true, ↓reduceIte, hp.1] at hwp
        cases hpr : primP f vs with
        | none => simp [hpr] at hwp
        | some r =>
          simp only [hpr] at hwp
          have halg : match simpPrimAlg ty f args cs with
              | .keep => True
              | .copyVar y => ∃ r', ρ y = some r' ∧ K r'
              | .foldLit vl pv => K pv ∧ PVal.wp ar Δ ρ ty vl K X := by
            have hok := simpPrimAlg_sound (ty := ty) hc has hpr
            cases ha : simpPrimAlg ty f args cs with
            | keep => trivial
            | copyVar y => rw [ha] at hok; exact ⟨r, hok, hwp⟩
            | foldLit vl pv =>
              rw [ha] at hok; rcases hok with ⟨rfl, hvl⟩; exact ⟨hwp, hvl ar Δ K X hwp⟩
          cases hco : (evalArgsConst cs args).bind (primP f) with
          | none => exact halg
          | some r' =>
            cases hec : evalArgsConst cs args with
            | none => simp [hec] at hco
            | some vs' =>
              simp only [hec, Option.bind_some] at hco
              have hvs : vs' = vs := by
                have h1 := evalArgsConst_sound hc hec
                rw [has, Option.some.injEq] at h1; exact h1.symm
              subst hvs
              rw [hpr, Option.some.injEq] at hco
              cases hv : pvalToLcVal? ty r with
              | none => rw [← hco]; dsimp only; rw [hv]; exact halg
              | some vl => rw [← hco]; dsimp only; rw [hv]; exact ⟨hwp, pvalToLcVal?_sound hv hwp⟩
    · rw [ite_eq_right hp]; trivial
  | lit _ | erased | ap _ _ | ctor _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ =>
    trivial

/-! ## 4. Environment Update on Kept `let_` Bindings & Mutations -/

/-- Record known constant/tag/ctor facts for a kept `let_ x ty v` binding. -/
private def recordLet (env : SEnv) (x : Nat) (ty : LcTy) (v : LcVal) : SEnv :=
  let sub' := env.sub.filter fun p => p.1 != x
  let cs0 := killConsts x env.consts
  let ts0 := killTags x env.tags
  let ks0 := killCtors x env.ctors
  match v with
  | .lit (.nat n) =>
    { sub := sub', consts := (x, .nat n) :: cs0, tags := (x, n) :: ts0, ctors := ks0 }
  | .lit (.str s) => { sub := sub', consts := (x, .str s) :: cs0, tags := ts0, ctors := ks0 }
  | .lit (.scalar n) =>
    let bv := BitVec.ofNat ty.width n
    { sub := sub', consts := (x, .bits ty.width bv) :: cs0,
      tags := (x, bv.toNat) :: ts0, ctors := ks0 }
  | .erased => { sub := sub', consts := (x, .erased) :: cs0, tags := (x, 0) :: ts0, ctors := ks0 }
  | .ctor ci as | .reuse _ ci _ as =>
    if ci.isScalar then
      let pv := if ty.isScalar then .bits ty.width (BitVec.ofNat ty.width ci.cidx)
                else .ctor ci.cidx [] []
      let tg := if ty.isScalar then (BitVec.ofNat ty.width ci.cidx).toNat else ci.cidx
      { sub := sub', consts := (x, pv) :: cs0, tags := (x, tg) :: ts0, ctors := ks0 }
    else
      let ks1 := if !argsUseVar x as then
          (x, as, some (List.replicate (8 * ci.usize + ci.ssize) 0)) :: ks0
        else ks0
      let cs1 := match (evalArgsConst env.consts as).bind (PVal.mkCtor ty ci) with
        | some pv => (x, pv) :: cs0
        | none => cs0
      { sub := sub', consts := cs1, tags := (x, ci.cidx) :: ts0, ctors := ks1 }
  | .fap f as =>
    if pIsPrimName f && f != "outOfBounds._redArg" then
      match (evalArgsConst env.consts as).bind (primP f) with
      | some pv =>
        let ts1 := match pv.tag? with | some tg => (x, tg) :: ts0 | none => ts0
        { sub := sub', consts := (x, pv) :: cs0, tags := ts1, ctors := ks0 }
      | none => { sub := sub', consts := cs0, tags := ts0, ctors := ks0 }
    else { sub := sub', consts := cs0, tags := ts0, ctors := ks0 }
  | _ => { sub := sub', consts := cs0, tags := ts0, ctors := ks0 }

private theorem recordLet_sub_eq (env : SEnv) (x : Nat) (ty : LcTy) (v : LcVal) :
    (recordLet env x ty v).sub = env.sub.filter fun p => p.1 != x := by
  cases v with
  | lit l => cases l <;> rfl
  | ctor ci _ | reuse _ ci _ _ =>
    dsimp only [recordLet]; cases ci.isScalar <;> rfl
  | fap f as =>
    dsimp only [recordLet]
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · rw [ite_eq_left hp]; cases (evalArgsConst env.consts as).bind (primP f) <;> rfl
    · rw [ite_eq_right hp]
  | _ => rfl

private theorem recordLet_ctor_ok {ρ₂ : PValEnv} {env : SEnv} {x : Nat} {ty : LcTy}
    {ci : LcCtor} {as : List LcArg} {vs : List PVal} {r : PVal}
    (hc : ConstOk env.consts ρ₂) (ht : TagOk env.tags ρ₂) (hk : CtorOk env.ctors ρ₂)
    (has : ρ₂.evalArgs as = some vs) (hmk : PVal.mkCtor ty ci vs = some r) :
    ConstOk (recordLet env x ty (.ctor ci as)).consts (ρ₂.set x r) ∧
    TagOk (recordLet env x ty (.ctor ci as)).tags (ρ₂.set x r) ∧
    CtorOk (recordLet env x ty (.ctor ci as)).ctors (ρ₂.set x r) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [recordLet]
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc]
      simp only [PVal.mkCtor, hsc, ↓reduceIte, Option.some.injEq] at hmk; subst hmk
      exact (hc.set x _).cons x _
    · rw [ite_eq_right hsc]
      cases hco : (evalArgsConst env.consts as).bind (PVal.mkCtor ty ci) with
      | none => exact hc.set x r
      | some pv =>
        cases hec : evalArgsConst env.consts as with
        | none => simp [hec] at hco
        | some vs' =>
          simp only [hec, Option.bind_some] at hco
          have h1 := evalArgsConst_sound hc hec; rw [has, Option.some.injEq] at h1; subst h1
          rw [hmk, Option.some.injEq] at hco; subst hco
          exact (hc.set x r).cons x r
  · dsimp only [recordLet]
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc]
      simp only [PVal.mkCtor, hsc, ↓reduceIte, Option.some.injEq] at hmk; subst hmk
      exact (ht.set x _).cons x _ _ (by cases ty.isScalar <;> rfl)
    · rw [ite_eq_right hsc]
      dsimp only [PVal.mkCtor] at hmk; rw [ite_eq_right hsc] at hmk
      by_cases hlen : (vs.length == ci.size) = true
      · rw [ite_eq_left hlen, Option.some.injEq] at hmk; subst hmk
        exact (ht.set x _).cons x _ _ rfl
      · rw [ite_eq_right hlen] at hmk; cases hmk
  · dsimp only [recordLet]
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc]; exact hk.set x r
    · rw [ite_eq_right hsc]; dsimp only
      by_cases hnu : (!argsUseVar x as) = true
      · rw [ite_eq_left hnu]; simp only [Bool.not_eq_true'] at hnu
        dsimp only [PVal.mkCtor] at hmk; rw [ite_eq_right hsc] at hmk
        by_cases hlen : (vs.length == ci.size) = true
        · rw [ite_eq_left hlen, Option.some.injEq] at hmk; subst hmk
          intro y args' oscal hm; rcases List.mem_cons.mp hm with heq | htl
          · cases heq
            refine ⟨ci.cidx, vs, List.replicate (8 * ci.usize + ci.ssize) 0,
              by simp [PValEnv.set], ?_, fun _ h0 => by cases h0; rfl⟩
            rw [← has]; refine PValEnv.evalArgs_agree fun z hz => ?_
            have hzx : z ≠ x := fun h0 => by rw [h0, hnu] at hz; cases hz
            simp [PValEnv.set, hzx]
          · exact hk.set x _ y args' oscal htl
        · rw [ite_eq_right hlen] at hmk; cases hmk
      · rw [ite_eq_right hnu]; exact hk.set x r

private theorem recordLet_wp {ar : PArity} {Δ : PEnv} {ρ₂ : PValEnv} {env : SEnv}
    {x : Nat} {ty : LcTy} {v : LcVal} {K₁ K₂ : PPost} {X : PXPost}
    (hc : ConstOk env.consts ρ₂) (ht : TagOk env.tags ρ₂) (hk : CtorOk env.ctors ρ₂)
    (hwp : PVal.wp ar Δ ρ₂ ty v K₁ X)
    (hK : ∀ r,
      ConstOk (recordLet env x ty v).consts (ρ₂.set x r) →
      TagOk (recordLet env x ty v).tags (ρ₂.set x r) →
      CtorOk (recordLet env x ty v).ctors (ρ₂.set x r) →
      K₁ r → K₂ r) :
    PVal.wp ar Δ ρ₂ ty v K₂ X := by
  have base : ∀ r, ConstOk (killConsts x env.consts) (ρ₂.set x r) ∧
      TagOk (killTags x env.tags) (ρ₂.set x r) ∧
      CtorOk (killCtors x env.ctors) (ρ₂.set x r) := fun r =>
    ⟨hc.set x r, ht.set x r, hk.set x r⟩
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      exact hK (.nat n) ((hc.set x _).cons x _) ((ht.set x _).cons x _ _ rfl) (hk.set x _) hwp
    | str s =>
      exact hK (.str s) ((hc.set x _).cons x _) (ht.set x _) (hk.set x _) hwp
    | scalar n =>
      exact hK (.bits ty.width (BitVec.ofNat ty.width n))
        ((hc.set x _).cons x _) ((ht.set x _).cons x _ _ rfl) (hk.set x _) hwp
  | erased =>
    exact hK .erased ((hc.set x _).cons x _) ((ht.set x _).cons x _ _ rfl) (hk.set x _) hwp
  | ctor ci as =>
    dsimp only [PVal.wp] at hwp ⊢
    cases has : ρ₂.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp ⊢
      cases hmk : PVal.mkCtor ty ci vs with
      | none => simp [hmk] at hwp
      | some r =>
        simp only [hmk] at hwp ⊢
        obtain ⟨hc', ht', hk'⟩ := recordLet_ctor_ok (env := env) (x := x) hc ht hk has hmk
        exact hK r hc' ht' hk' hwp
  | reuse tok ci upd as =>
    dsimp only [PVal.wp] at hwp ⊢
    cases htok : ρ₂ tok with
    | none => simp [htok] at hwp
    | some _ =>
      cases has : ρ₂.evalArgs as with
      | none => simp [htok, has] at hwp
      | some vs =>
        simp only [htok, has] at hwp ⊢
        cases hmk : PVal.mkCtor ty ci vs with
        | none => simp [hmk] at hwp
        | some r =>
          simp only [hmk] at hwp ⊢
          obtain ⟨hc', ht', hk'⟩ := recordLet_ctor_ok (env := env) (x := x) hc ht hk has hmk
          exact hK r hc' ht' hk' hwp
  | fap f as =>
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · dsimp only [recordLet] at hK; rw [ite_eq_left hp] at hK
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      cases hco : (evalArgsConst env.consts as).bind (primP f) with
      | none =>
        simp only [hco] at hK
        exact PVal.wp_conseq (PEnv.le_refl Δ)
          (fun r hr => hK r (base r).1 (base r).2.1 (base r).2.2 hr) (fun _ hx => hx) hwp
      | some pv =>
        simp only [hco] at hK
        cases hec : evalArgsConst env.consts as with
        | none => simp [hec] at hco
        | some vs' =>
          simp only [hec, Option.bind_some] at hco
          have has := evalArgsConst_sound hc hec
          have hoob : (f == "outOfBounds._redArg") = false := beq_false_of_ne hp.2
          dsimp only [PVal.wp] at hwp ⊢
          simp only [has, hoob, Bool.false_eq_true, ↓reduceIte, hp.1, hco] at hwp ⊢
          refine hK pv ((hc.set x pv).cons x pv) ?_ (hk.set x pv) hwp
          cases htg : pv.tag? with
          | none => exact ht.set x pv
          | some tg => exact (ht.set x pv).cons x tg pv htg
    · dsimp only [recordLet] at hK; rw [ite_eq_right hp] at hK
      exact PVal.wp_conseq (PEnv.le_refl Δ)
        (fun r hr => hK r (base r).1 (base r).2.1 (base r).2.2 hr) (fun _ hx => hx) hwp
  | ap _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | pap _ _ | reset _ _ | box _ _ | unbox _ | isShared _ =>
    exact PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hr => hK r (base r).1 (base r).2.1 (base r).2.2 hr) (fun _ hx => hx) hwp

/-- Update `SEnv` after mutating `x` with `oset`/`uset`/`sset`/`setTag` (conservatively killing
`x` in `consts`/`ctors`, while updating/preserving `tags`). -/
private def envAfterMut (env : SEnv) (x : Nat) (newTag : Option Nat := none) : SEnv :=
  let ts0 := killTags x env.tags
  let ts1 := match newTag with | some tg => (x, tg) :: ts0 | none => ts0
  { env with consts := killConsts x env.consts, tags := ts1, ctors := killCtors x env.ctors }

/-! ## 5. `simpCode` / `simpValue` Pass & Unconditional Soundness -/

/-- Collapse a single-arm `cases` directly to its sole arm. -/
private def collapseSingleAlt (x : Nat) : List (LcPat × LcCode) → LcCode
  | [(_, b)] => b
  | alts => .cases x alts

mutual
/-- Dominator-scoped value simplification & constant folding on `LcCode`. -/
private def simpCode (env : SEnv) : LcCode → LcCode
  | .let_ x ty v k =>
    let v' := substVal env.sub v
    match simpVal ty v' env.consts env.ctors with
    | .copyVar y =>
      if !codeMutatesVar x k && !codeBindsOrMutates y k then
        let envDrop : SEnv :=
          { env with sub := (x, y) :: env.sub.filter fun p => p.1 != x }
        simpCode envDrop k
      else
        .let_ x ty v' (simpCode (recordLet env x ty v') k)
    | .foldLit vl _ =>
      .let_ x ty vl (simpCode (recordLet env x ty vl) k)
    | .keep =>
      .let_ x ty v' (simpCode (recordLet env x ty v') k)
  | .jp j ps b k =>
    let envB : SEnv :=
      { sub := env.sub.filter fun p => !paramsHasId p.1 ps
        consts := killConstsParams ps env.consts
        tags := killTagsParams ps env.tags
        ctors := killCtorsParams ps env.ctors }
    .jp j ps (simpCode envB b) (simpCode env k)
  | .jmp j as => .jmp j (as.map (substArg env.sub))
  | .cases x alts =>
    let x' := substVar env.sub x
    match lookupTag env.tags env.consts x' with
    | some tag =>
      match simpSelectCtor env tag alts (simpSelectDflt env alts) with
      | some res => res
      | none => collapseSingleAlt x' (simpAlts env x' alts)
    | none => collapseSingleAlt x' (simpAlts env x' alts)
  | .ret a => .ret (substArg env.sub a)
  | .unreach => .unreach
  | .oset x i y k =>
    .oset x i (substArg env.sub y) (simpCode (envAfterMut env x) k)
  | .uset x i y k =>
    .uset x i (substVar env.sub y) (simpCode (envAfterMut env x) k)
  | .sset x n off y ty k =>
    .sset x n off (substVar env.sub y) ty (simpCode (envAfterMut env x) k)
  | .setTag x cidx k =>
    .setTag x cidx (simpCode (envAfterMut env x (some cidx)) k)
  | .inc x n chk k => .inc (substVar env.sub x) n chk (simpCode env k)
  | .dec x n chk k => .dec (substVar env.sub x) n chk (simpCode env k)
  | .del x k => .del (substVar env.sub x) (simpCode env k)

/-- Simplify all arms of `cases x'`, refining `x'`'s known tag inside each `.ctor` arm. -/
private def simpAlts (env : SEnv) (x' : Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (.ctor ci nm, b) :: rest =>
    (.ctor ci nm, simpCode { env with tags := (x', ci) :: env.tags } b) :: simpAlts env x' rest
  | (.dflt, b) :: rest =>
    (.dflt, simpCode env b) :: simpAlts env x' rest

/-- Pass 1 of known-tag `cases` folding: simplify first `.ctor tag _` arm, else `kDflt`. -/
private def simpSelectCtor (env : SEnv) (tag : Nat) :
    List (LcPat × LcCode) → Option LcCode → Option LcCode
  | [], kDflt => kDflt
  | (.ctor ci _, b) :: rest, kDflt =>
    if ci == tag then some (simpCode env b)
    else simpSelectCtor env tag rest kDflt
  | (.dflt, _) :: rest, kDflt => simpSelectCtor env tag rest kDflt

/-- Pass 2 of known-tag `cases` folding: simplify first `.dflt` arm, else `none`. -/
private def simpSelectDflt (env : SEnv) : List (LcPat × LcCode) → Option LcCode
  | [] => none
  | (.dflt, b) :: _ => some (simpCode env b)
  | (.ctor _ _, _) :: rest => simpSelectDflt env rest
end

/-- Top-level value-simplification & constant-folding pass on `LcCode`. -/
public def simpValue (c : LcCode) : LcCode :=
  simpCode {} c

private theorem PWp_cases_singleton {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {x : Nat} {p : LcPat} {b : LcCode}
    (h : PWp ar Δ J ρ Q X (.cases x [(p, b)])) : PWp ar Δ J ρ Q X b := by
  dsimp only [PWp] at h
  cases ht : (ρ x).bind PVal.tag? with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; dsimp only at h
    cases p with
    | dflt => exact h
    | ctor ci _ =>
      dsimp only [PWpCtorAlts, PWpDfltAlts] at h
      by_cases heq : ci = tag
      · rwa [ite_eq_left heq] at h
      · rw [ite_eq_right heq] at h; exact False.elim h

private theorem PWp_cases_collapse {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {x : Nat} {alts : List (LcPat × LcCode)}
    (h : PWp ar Δ J ρ Q X (.cases x alts)) :
    PWp ar Δ J ρ Q X (collapseSingleAlt x alts) := by
  cases alts with
  | nil => exact h
  | cons a rest =>
    cases rest with
    | nil => exact PWp_cases_singleton h
    | cons _ _ => exact h

private theorem noShadow_letK {sub : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (hns : NoShadow sub (.let_ x ty v k)) :
    NoShadow (sub.filter fun p => p.1 != x) k := by
  intro p hp
  have h0 := hns p (List.mem_filter.mp hp).1
  simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2

private theorem noMutKey_letK {sub : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (hnm : NoMutKey sub (.let_ x ty v k)) :
    NoMutKey (sub.filter fun p => p.1 != x) k :=
  fun p hp => hnm p (List.mem_filter.mp hp).1

private theorem senvOk_mut {env : SEnv} {ρ₁ ρ₂ : PValEnv} (x : Nat) {c k : LcCode} (xv' : PVal)
    (hok : SubstOk env.sub ρ₁ ρ₂ c) (hns : NoShadow env.sub c) (hnm : NoMutKey env.sub c)
    (hc : ConstOk env.consts ρ₂) (ht : TagOk env.tags ρ₂) (hk : CtorOk env.ctors ρ₂)
    (hbx : codeBindsOrMutates x c = true) (hmx : codeMutatesVar x c = true)
    (hsub : ∀ z, codeUsesVar z k = true → codeUsesVar z c = true)
    (hbK : ∀ z, codeBindsOrMutates z c = false → codeBindsOrMutates z k = false)
    (hmK : ∀ z, codeMutatesVar z c = false → codeMutatesVar z k = false) :
    SEnvOk (envAfterMut env x) (ρ₁.set x xv') (ρ₂.set x xv') k :=
  ⟨SubstOk.mutStep xv' hok hns hnm hbx hmx hsub,
   fun p hp => hbK p.2 (hns p hp), fun p hp => hmK p.1 (hnm p hp),
   hc.set x xv', ht.set x xv', hk.set x xv'⟩

private theorem senvOk_alt_head {env : SEnv} {ρ₁ ρ₂ : PValEnv} {p : LcPat} {b : LcCode}
    {rest : List (LcPat × LcCode)}
    (hok : ∀ y, altsUseVar y ((p, b) :: rest) = true → ρ₁ y = ρ₂ (substVar env.sub y))
    (hns : ∀ q ∈ env.sub, altsBindOrMutate q.2 ((p, b) :: rest) = false)
    (hnm : ∀ q ∈ env.sub, altsMutateVar q.1 ((p, b) :: rest) = false)
    (hc : ConstOk env.consts ρ₂) (ht : TagOk env.tags ρ₂) (hk : CtorOk env.ctors ρ₂) :
    SEnvOk env ρ₁ ρ₂ b :=
  ⟨fun y hy => hok y (by simp [altsUseVar, hy]),
   fun q hq => (Bool.or_eq_false_iff.mp (hns q hq)).1,
   fun q hq => (Bool.or_eq_false_iff.mp (hnm q hq)).1,
   hc, ht, hk⟩

mutual
private theorem simpCode_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) (env : SEnv) {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      SEnvOk env ρ₁ ρ₂ c →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X (simpCode env c)
  | .let_ x ty v k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode]
    have hwp2 : PVal.wp ar Δ ρ₂ ty (substVal env.sub v)
        (fun r => PWp ar Δ J (ρ₁.set x r) Q X k) X :=
      PVal.wp_subst (fun y hy => hok y (by simp [codeUsesVar, hy])) hwp
    have hnsK := noShadow_letK hns
    have hnmK := noMutKey_letK hnm
    have hact := simpVal_sound hc hk hwp2
    have hkeep : PWp ar Δ J ρ₂ Q X
        (.let_ x ty (substVal env.sub v)
          (simpCode (recordLet env x ty (substVal env.sub v)) k)) := by
      dsimp only [PWp]
      refine recordLet_wp (x := x) hc ht hk hwp2 fun r hc' ht' hk' hkr => ?_
      have hsubEq := recordLet_sub_eq env x ty (substVal env.sub v)
      exact simpCode_sound_go k _
        ⟨hsubEq ▸ SubstOk.keepLet r hok hns, hsubEq ▸ hnsK, hsubEq ▸ hnmK, hc', ht', hk'⟩ hkr
    cases hsa : simpVal ty (substVal env.sub v) env.consts env.ctors with
    | keep => exact hkeep
    | copyVar y =>
      rw [hsa] at hact
      dsimp only
      by_cases hsafe : (!codeMutatesVar x k && !codeBindsOrMutates y k) = true
      · rw [ite_eq_left hsafe]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsafe
        obtain ⟨r, hρy, hkr⟩ := hact
        have hns' : NoShadow ((x, y) :: env.sub.filter fun p => p.1 != x) k := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | htl
          · exact hsafe.2
          · exact hnsK p htl
        have hnm' : NoMutKey ((x, y) :: env.sub.filter fun p => p.1 != x) k := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | htl
          · exact hsafe.1
          · exact hnmK p htl
        exact simpCode_sound_go k _ ⟨SubstOk.dropLet hok hρy, hns', hnm', hc, ht, hk⟩ hkr
      · rw [ite_eq_right hsafe]; exact hkeep
    | foldLit vl pv =>
      rw [hsa] at hact
      dsimp only [PWp]
      refine recordLet_wp (x := x) hc ht hk hact.2 fun r hc' ht' hk' hkr => ?_
      have hsubEq := recordLet_sub_eq env x ty vl
      exact simpCode_sound_go k _
        ⟨hsubEq ▸ SubstOk.keepLet r hok hns, hsubEq ▸ hnsK, hsubEq ▸ hnmK, hc', ht', hk'⟩ hkr
  | .jp j ps b k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    intro Jj hcl
    have hnsK : NoShadow env.sub k := fun p hp => by
      have h0 := hns p hp
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
    have hnmK : NoMutKey env.sub k := fun p hp => by
      have h0 := hnm p hp
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2
    have hokK : SubstOk env.sub ρ₁ ρ₂ k := fun y hy => hok y (by simp [codeUsesVar, hy])
    refine simpCode_sound_go k env ⟨hokK, hnsK, hnmK, hc, ht, hk⟩ (hwp Jj fun as hlen hb => ?_)
    have hnsB : NoShadow (env.sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hns p (List.mem_filter.mp hp).1
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.1.2
    have hnmB : NoMutKey (env.sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hnm p (List.mem_filter.mp hp).1
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.1
    exact hcl as hlen (simpCode_sound_go b _
      ⟨SubstOk.jpBody hlen hok hns, hnsB, hnmB,
       hc.bindAll ps as, ht.bindAll ps as, hk.bindAll ps as⟩ hb)
  | .jmp j as, env, J, ρ₁, ρ₂, ⟨hok, _, _, _, _, _⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .cases x alts, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode]
    have hxEq : ρ₁ x = ρ₂ (substVar env.sub x) := hok x (by simp [codeUsesVar])
    have hwpCases : PWp ar Δ J ρ₂ Q X (.cases (substVar env.sub x)
        (simpAlts env (substVar env.sub x) alts)) := by
      dsimp only [PWp] at hwp ⊢
      rw [← hxEq]
      cases htag : (ρ₁ x).bind PVal.tag? with
      | none => rw [htag] at hwp; exact False.elim hwp
      | some tag =>
        rw [htag] at hwp; dsimp only at hwp ⊢
        have htag2 : (ρ₂ (substVar env.sub x)).bind PVal.tag? = some tag := by
          rw [← hxEq]; exact htag
        exact simpAlts_ctor_sound alts env (substVar env.sub x) htag2
          (fun y hy => hok y (by simp [codeUsesVar, hy]))
          (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
          (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
          hc ht hk
          (simpAlts_dflt_sound alts env (substVar env.sub x)
            (fun y hy => hok y (by simp [codeUsesVar, hy]))
            (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
            (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
            hc ht hk)
          hwp
    have hfallback := PWp_cases_collapse hwpCases
    cases hlt : lookupTag env.tags env.consts (substVar env.sub x) with
    | none => exact hfallback
    | some tag =>
      dsimp only
      cases hsel : simpSelectCtor env tag alts (simpSelectDflt env alts) with
      | none => exact hfallback
      | some res =>
        have htag2 := lookupTag_sound ht hc hlt
        have htag1 : (ρ₁ x).bind PVal.tag? = some tag := by rw [hxEq]; exact htag2
        dsimp only [PWp] at hwp
        rw [htag1] at hwp
        exact simpSelectCtor_sound alts env tag
          (fun y hy => hok y (by simp [codeUsesVar, hy]))
          (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
          (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
          hc ht hk
          (fun res' hs' hd => simpSelectDflt_sound alts env
            (fun y hy => hok y (by simp [codeUsesVar, hy]))
            (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
            (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
            hc ht hk hs' hd)
          hsel hwp
  | .ret a, env, J, ρ₁, ρ₂, ⟨hok, _, _, _, _, _⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    rw [← evalArg_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .unreach, _, _, _, _, _, hwp => hwp
  | .oset x i y k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    have hx_self := substVar_eq_self_of_noMutKey (x := x) hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← evalArg_subst (fun z hz => hok z (by simp [codeUsesVar, hz]))]
    cases hx : ρ₁ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy' : ρ₁.evalArg y with
      | none => rw [hx, hy'] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy'] at hwp; dsimp only at hwp ⊢
        cases hs : xv.setObj i yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp; dsimp only at hwp ⊢
          exact simpCode_sound_go k _ (senvOk_mut x xv' hok hns hnm hc ht hk
            (by simp [codeBindsOrMutates]) (by simp [codeMutatesVar])
            (fun z hz => by simp [codeUsesVar, hz])
            (fun z hz => by simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hz; exact hz.2)
            (fun z hz => by simp only [codeMutatesVar, Bool.or_eq_false_iff] at hz; exact hz.2)) hwp
  | .uset x i y k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    have hx_self := substVar_eq_self_of_noMutKey (x := x) hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← hok y (by simp [codeUsesVar])]
    cases hx : ρ₁ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy' : ρ₁ y with
      | none => rw [hx, hy'] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy'] at hwp; dsimp only at hwp ⊢
        cases hs : xv.setUsize i yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp; dsimp only at hwp ⊢
          exact simpCode_sound_go k _ (senvOk_mut x xv' hok hns hnm hc ht hk
            (by simp [codeBindsOrMutates]) (by simp [codeMutatesVar])
            (fun z hz => by simp [codeUsesVar, hz])
            (fun z hz => by simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hz; exact hz.2)
            (fun z hz => by simp only [codeMutatesVar, Bool.or_eq_false_iff] at hz; exact hz.2)) hwp
  | .sset x n off y ty k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    have hx_self := substVar_eq_self_of_noMutKey (x := x) hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← hok y (by simp [codeUsesVar])]
    cases hx : ρ₁ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy' : ρ₁ y with
      | none => rw [hx, hy'] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy'] at hwp; dsimp only at hwp ⊢
        cases hs : xv.setScalar n off ty yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp; dsimp only at hwp ⊢
          exact simpCode_sound_go k _ (senvOk_mut x xv' hok hns hnm hc ht hk
            (by simp [codeBindsOrMutates]) (by simp [codeMutatesVar])
            (fun z hz => by simp [codeUsesVar, hz])
            (fun z hz => by simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at hz; exact hz.2)
            (fun z hz => by simp only [codeMutatesVar, Bool.or_eq_false_iff] at hz; exact hz.2)) hwp
  | .setTag x cidx k, env, J, ρ₁, ρ₂, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp => by
    dsimp only [simpCode, PWp] at hwp ⊢
    have hx_self : substVar env.sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq]
    cases hs : (ρ₁ x).bind (·.setTag cidx) with
    | none => rw [hs] at hwp; exact False.elim hwp
    | some xv' =>
      rw [hs] at hwp; dsimp only at hwp ⊢
      have htagNew : TagOk ((x, cidx) :: killTags x env.tags) (ρ₂.set x xv') := by
        intro y t hm
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq
          cases hx0 : ρ₁ x with
          | none => rw [hx0] at hs; cases hs
          | some xv =>
            rw [hx0] at hs; dsimp only [Option.bind] at hs
            have hset : (ρ₂.set x xv') x = some xv' := by simp [PValEnv.set]
            rw [hset]
            cases xv <;> cases hs <;> rfl
        · exact ht.set x xv' y t htl
      exact simpCode_sound_go k (envAfterMut env x (some cidx))
        ⟨SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]),
         fun p hp => by
           have h0 := hns p hp
           simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2,
         fun p hp => by
           have h0 := hnm p hp
           simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2,
         hc.set x xv', htagNew, hk.set x xv'⟩ hwp
  | .inc _ _ _ k, env, _, _, _, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp =>
    simpCode_sound_go k env
      ⟨fun z hz => hok z (by simp [codeUsesVar, hz]), hns, hnm, hc, ht, hk⟩ hwp
  | .dec _ _ _ k, env, _, _, _, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp =>
    simpCode_sound_go k env
      ⟨fun z hz => hok z (by simp [codeUsesVar, hz]), hns, hnm, hc, ht, hk⟩ hwp
  | .del _ k, env, _, _, _, ⟨hok, hns, hnm, hc, ht, hk⟩, hwp =>
    simpCode_sound_go k env
      ⟨fun z hz => hok z (by simp [codeUsesVar, hz]), hns, hnm, hc, ht, hk⟩ hwp

private theorem simpAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) (env : SEnv) (x' : Nat)
      {kD₁ kD₂ : Prop},
      (ρ₂ x').bind PVal.tag? = some tag →
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar env.sub y)) →
      (∀ p ∈ env.sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ env.sub, altsMutateVar p.1 alts = false) →
      ConstOk env.consts ρ₂ → TagOk env.tags ρ₂ → CtorOk env.ctors ρ₂ →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ₂ Q X tag (simpAlts env x' alts) kD₂
  | [], _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci nm, b) :: rest, env, x', _, _, htag2, hok, hns, hnm, hc, ht, hk, hkD, hwp => by
    dsimp only [simpAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      have ht' : TagOk ((x', ci) :: env.tags) ρ₂ := by
        intro y t hm; rcases List.mem_cons.mp hm with heq | htl
        · cases heq; rwa [hci]
        · exact ht y t htl
      exact simpCode_sound_go b { env with tags := (x', ci) :: env.tags }
        (senvOk_alt_head (env := { env with tags := (x', ci) :: env.tags }) hok hns hnm hc ht' hk)
        hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact simpAlts_ctor_sound rest env x' htag2
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
        (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hkD hwp
  | (.dflt, _) :: rest, env, x', _, _, htag2, hok, hns, hnm, hc, ht, hk, hkD, hwp =>
    simpAlts_ctor_sound rest env x' htag2
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
      (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hkD hwp

private theorem simpAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (env : SEnv) (x' : Nat),
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar env.sub y)) →
      (∀ p ∈ env.sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ env.sub, altsMutateVar p.1 alts = false) →
      ConstOk env.consts ρ₂ → TagOk env.tags ρ₂ → CtorOk env.ctors ρ₂ →
      PWpDfltAlts ar Δ J ρ₁ Q X alts →
      PWpDfltAlts ar Δ J ρ₂ Q X (simpAlts env x' alts)
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, env, _, hok, hns, hnm, hc, ht, hk, hwp =>
    simpCode_sound_go b env (senvOk_alt_head hok hns hnm hc ht hk) hwp
  | (.ctor _ _, _) :: rest, env, x', hok, hns, hnm, hc, ht, hk, hwp =>
    simpAlts_dflt_sound rest env x'
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
      (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hwp

private theorem simpSelectCtor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (env : SEnv) (tag : Nat)
      {kD : Prop} {oDflt : Option LcCode} {res : LcCode},
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar env.sub y)) →
      (∀ p ∈ env.sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ env.sub, altsMutateVar p.1 alts = false) →
      ConstOk env.consts ρ₂ → TagOk env.tags ρ₂ → CtorOk env.ctors ρ₂ →
      (∀ res', oDflt = some res' → kD → PWp ar Δ J ρ₂ Q X res') →
      simpSelectCtor env tag alts oDflt = some res →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD →
      PWp ar Δ J ρ₂ Q X res
  | [], _, _, _, _, _, _, _, _, _, _, _, hkD, hsel, hwp => hkD _ hsel hwp
  | (.ctor ci _, b) :: rest, env, tag, _, _, res, hok, hns, hnm, hc, ht, hk, hkD, hsel, hwp => by
    dsimp only [simpSelectCtor, PWpCtorAlts] at hsel hwp
    by_cases hci : ci = tag
    · rw [ite_eq_left (beq_iff_eq.mpr hci), Option.some.injEq] at hsel
      rw [ite_eq_left hci] at hwp; subst hsel
      exact simpCode_sound_go b env (senvOk_alt_head hok hns hnm hc ht hk) hwp
    · rw [ite_eq_right (by simp [hci])] at hsel; rw [ite_eq_right hci] at hwp
      exact simpSelectCtor_sound rest env tag
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
        (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hkD hsel hwp
  | (.dflt, _) :: rest, env, tag, _, _, _, hok, hns, hnm, hc, ht, hk, hkD, hsel, hwp =>
    simpSelectCtor_sound rest env tag
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
      (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hkD hsel hwp

private theorem simpSelectDflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (env : SEnv) {res : LcCode},
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar env.sub y)) →
      (∀ p ∈ env.sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ env.sub, altsMutateVar p.1 alts = false) →
      ConstOk env.consts ρ₂ → TagOk env.tags ρ₂ → CtorOk env.ctors ρ₂ →
      simpSelectDflt env alts = some res →
      PWpDfltAlts ar Δ J ρ₁ Q X alts →
      PWp ar Δ J ρ₂ Q X res
  | [], _, _, _, _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, env, _, hok, hns, hnm, hc, ht, hk, hsel, hwp => by
    dsimp only [simpSelectDflt] at hsel; cases hsel
    exact simpCode_sound_go b env (senvOk_alt_head hok hns hnm hc ht hk) hwp
  | (.ctor _ _, _) :: rest, env, _, hok, hns, hnm, hc, ht, hk, hsel, hwp =>
    simpSelectDflt_sound rest env
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => (Bool.or_eq_false_iff.mp (hns p hp)).2)
      (fun p hp => (Bool.or_eq_false_iff.mp (hnm p hp)).2) hc ht hk hsel hwp
end

/-- Unconditional Tier-P soundness of `simpValue` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
public theorem simpValue_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (c : LcCode)
    (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (simpValue c) := by
  refine simpCode_sound_go c {} ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ h
  · intro _ _; rfl
  · intro _ hp; cases hp
  · intro _ hp; cases hp
  · intro _ _ hp; cases hp
  · intro _ _ hp; cases hp
  · intro _ _ _ hp; cases hp


end LeanQbe.T.LeanLCNF.Passes
