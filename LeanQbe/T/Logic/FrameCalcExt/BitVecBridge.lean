/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.C0Grind
meta import Lean
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# BitVec Comparison Bridges, `fbranch`, & Generic `Pair64At` Framing (`FrameCalcExt.BitVecBridge`)

Generic, zero-TCB (`<= std3`, `0` domain imports) automation for BitVec/signed comparisons,
`signExtend 64 (c : BitVec 32)` literals, 2-word structs (`Pair64At`/`Pair64Slot`), and
`array64` slicing/frame bundling:
* Complete 8-polarity `BitVec.{ult,ule,slt,sle}` ↔ `Nat`/`Int` equivalences (`@[scoped grind =]`).
* Kernel-sound `bvSextLitSimproc` reducing closed `BitVec.signExtend 64` / `BitVec.toInt` literals.
* Tactics: `bv_norm`, `fbranch`, `bundle_frame`.
* Parametric `Pair64Slot` / `Pair64At` load/store/ret lemmas & `array64_split_at`/`rejoin_at`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Complete 8-Polarity `BitVec` Comparison & `signExtend` Bridges (`<= std3`) -/

public section

theorem bv_ult_true_iff {w : Nat} (a b : BitVec w) :
    (BitVec.ult a b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

theorem bv_ult_false_iff {w : Nat} (a b : BitVec w) :
    (BitVec.ult a b = false) ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

theorem bv_ule_true_iff {w : Nat} (a b : BitVec w) :
    (BitVec.ule a b = true) ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

theorem bv_ule_false_iff {w : Nat} (a b : BitVec w) :
    (BitVec.ule a b = false) ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

theorem bv_slt_true_iff {w : Nat} (a b : BitVec w) :
    (BitVec.slt a b = true) ↔ a.toInt < b.toInt := by
  simp [BitVec.slt]

theorem bv_slt_false_iff {w : Nat} (a b : BitVec w) :
    (BitVec.slt a b = false) ↔ b.toInt ≤ a.toInt := by
  simp [BitVec.slt]

theorem bv_sle_true_iff {w : Nat} (a b : BitVec w) :
    (BitVec.sle a b = true) ↔ a.toInt ≤ b.toInt := by
  simp [BitVec.sle]

theorem bv_sle_false_iff {w : Nat} (a b : BitVec w) :
    (BitVec.sle a b = false) ↔ b.toInt < a.toInt := by
  simp [BitVec.sle]

theorem bv64_sext32_zero_eq : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
theorem bv64_sext32_one_eq : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
theorem bv64_sext32_two_eq : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := rfl

theorem bv64_sext32_zero_toInt : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := rfl
theorem bv64_sext32_one_toInt : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := rfl
theorem bv64_sext32_two_toInt : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := rfl
theorem bv64_sext32_64_toInt : (BitVec.signExtend 64 (64 : BitVec 32)).toInt = 64 := rfl
theorem bv64_ofNat_zero_toInt : (BitVec.ofNat 64 0).toInt = 0 := rfl
theorem bv64_ofNat_one_toInt : (BitVec.ofNat 64 1).toInt = 1 := rfl
theorem bv64_ofNat_two_toInt : (BitVec.ofNat 64 2).toInt = 2 := rfl
theorem bv64_zero_toInt : (0#64 : BitVec 64).toInt = 0 := rfl
theorem bne_eq_false_iff_eq_bv {w : Nat} (a b : BitVec w) : ((a != b) = false) ↔ a = b := by
  simp

theorem bv64_sext32_ofNat_toInt {c : Nat} (hc : c < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 c)).toInt = (c : Int) := by
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 by decide]
  have h1 : (BitVec.ofNat 32 c).toInt = (c : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]
    split <;> omega
  rw [h1, Int.bmod_eq_of_le (by omega) (by omega)]

theorem bv64_ne_zero_toNat_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

theorem bv64_eq_zero_toNat {x : BitVec 64} (h : x = 0#64) : x.toNat = 0 := by
  rw [h]; rfl

theorem bv64_ptr_add_mul8 (p i : BitVec 64) :
    p + i * 8#64 = p + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

theorem bv64_ptr_add1_mul8 (p i : BitVec 64) (hi : i.toNat + 1 < 2 ^ 64) :
    p + (i + 1#64) * 8#64 = p + BitVec.ofNat 64 (8 * (i.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mod_eq_of_lt hi, Nat.mul_comm]

theorem bv64_ptr_add_one_mul8 (p : BitVec 64) : p + 1#64 * 8#64 = p + 8#64 := rfl

attribute [scoped grind =]
  bv_ult_true_iff bv_ult_false_iff bv_ule_true_iff bv_ule_false_iff
  bv_slt_true_iff bv_slt_false_iff bv_sle_true_iff bv_sle_false_iff
  bv64_sext32_zero_eq bv64_sext32_one_eq bv64_sext32_two_eq
  bv64_sext32_zero_toInt bv64_sext32_one_toInt bv64_sext32_two_toInt bv64_sext32_64_toInt

end

/-! ## 2. Parametric 2-Word 64-Bit Struct (`Pair64Slot` / `Pair64At`) & `array64` Slicing -/

@[expose] public section

/-- Writable 16-byte 2-word 64-bit struct slot `{ w0@0, w1@8 }` (subsumes `BigRat.Slot` and
`MagSlot`). -/
def Pair64Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m

/-- 16-byte 2-word 64-bit struct at `p` satisfying invariant `Inv w0 w1 v`
(subsumes `BigRat.At` and `MagAt`). -/
def Pair64At {α : Type _} (Inv : BitVec 64 → BitVec 64 → α → Prop)
    (p : BitVec 64) (v : α) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 : BitVec 64, Inv w0 w1 v ∧ (cell64 p w0 ⋆ cell64 (p + 8#64) w1) m

end

public section

theorem Pair64Slot.store_cells {p w0 w1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pair64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w0) i64 (p + 8#64) ∧
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R)
      (storeMem (storeMem m i64 p w0) i64 (p + 8#64) w1) := by
  obtain ⟨m1, m2, hu, hd, ⟨a0, a1, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p a0 ⋆ cell64 (p + 8#64) a1) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have h1 : (cell64 p a0 ⋆ (cell64 (p + 8#64) a1 ⋆ R)) m := by framecalc using h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 w0 h1
  have h2 : (cell64 (p + 8#64) a1 ⋆ (cell64 p w0 ⋆ R)) (storeMem m i64 p w0) := by
    framecalc using hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell64 w1 h2
  exact ⟨hok0, hok1, by framecalc using hm2'⟩

theorem Pair64Slot.store_pair {α : Type _} {Inv : BitVec 64 → BitVec 64 → α → Prop}
    {p w0 w1 : BitVec 64} {v : α} (hInv : Inv w0 w1 v)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Pair64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w0) i64 (p + 8#64) ∧
    (Pair64At Inv p v ⋆ R) (storeMem (storeMem m i64 p w0) i64 (p + 8#64) w1) := by
  obtain ⟨hok0, hok1, hm2⟩ := Pair64Slot.store_cells (w0 := w0) (w1 := w1) hm
  have hm2' : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R)
      (storeMem (storeMem m i64 p w0) i64 (p + 8#64) w1) := by framecalc using hm2
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm2'
  exact ⟨hok0, hok1, sep_iff.mpr ⟨ma, mb, hua, hda, ⟨w0, w1, hInv, hma⟩, hmb⟩⟩

theorem Pair64At.load_pair {α : Type _} {Inv : BitVec 64 → BitVec 64 → α → Prop}
    {p : BitVec 64} {v : α} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pair64At Inv p v ⋆ R) m) :
    ∃ w0 w1 : BitVec 64,
      Inv w0 w1 v ∧
      loadVal m i64 p = some w0 ∧
      loadVal m i64 (p + 8#64) = some w1 ∧
      (Pair64Slot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, hInv, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have h1 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ R)) m := by framecalc using h0
  have hld0 : loadVal m i64 p = some w0 := loadVal_cell64 h1
  have h2 : (cell64 (p + 8#64) w1 ⋆ (cell64 p w0 ⋆ R)) m := by framecalc using h1
  have hld1 : loadVal m i64 (p + 8#64) = some w1 := loadVal_cell64 h2
  exact ⟨w0, w1, hInv, hld0, hld1, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩⟩

theorem Pair64At.mono {α : Type _} {Inv₁ Inv₂ : BitVec 64 → BitVec 64 → α → Prop}
    {p : BitVec 64} {v : α} {m : Mem 64}
    (hImpl : ∀ w0 w1, Inv₁ w0 w1 v → Inv₂ w0 w1 v)
    (hm : Pair64At Inv₁ p v m) : Pair64At Inv₂ p v m := by
  obtain ⟨w0, w1, h1, hcells⟩ := hm
  exact ⟨w0, w1, hImpl w0 w1 h1, hcells⟩

/-- Discharge a 2-word store-and-return tail `p[0] = w0; p[1] = w1; return;` (var `w0`). -/
theorem wp_store_pair64_ret {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p w0 w1 : BitVec 64}
    (hok0 : storeOk m i64 p)
    (hok1 : storeOk (storeMem m i64 p w0) i64 (p + 8#64))
    (hQ : Q () (storeMem (storeMem m i64 p w0) i64 (p + 8#64) w1)) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var w0) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8, ()) }
          fun p1 => Expr.store (t := i64) (Arg.var w1) (Arg.var p1.fst) (Expr.ret ()))) m := by
  rw [wp_store]; refine ⟨hok0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_store]; refine ⟨hok1, ?_⟩
  rw [wp_ret]; exact hQ

/-- Discharge a 2-word store-and-return tail `p[0] = imm; p[1] = w1; return;` (imm `w0`). -/
theorem wp_store_pair64_imm_ret {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p w0 w1 : BitVec 64}
    (hok0 : storeOk m i64 p)
    (hok1 : storeOk (storeMem m i64 p w0) i64 (p + 8#64))
    (hQ : Q () (storeMem (storeMem m i64 p w0) i64 (p + 8#64) w1)) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm w0) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8, ()) }
          fun p1 => Expr.store (t := i64) (Arg.var w1) (Arg.var p1.fst) (Expr.ret ()))) m := by
  rw [wp_store]; refine ⟨hok0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_store]; refine ⟨hok1, ?_⟩
  rw [wp_ret]; exact hQ

/-- Split `array64 p xs` at index `k ≤ xs.length` into `take k` and `drop k`. -/
theorem array64_split_at (p : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 p xs = (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  have h1 := array64_append p (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1
  exact h1

/-- Rejoin `array64 p xs1 ⋆ array64 (p + 8*k) xs2` into `array64 p (xs1 ++ xs2)` given
`xs1.length = k`. -/
theorem array64_rejoin_at {p : BitVec 64} {xs1 xs2 : List (BitVec 64)} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs1.length = k)
    (hm : (array64 p xs1 ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) xs2 ⋆ R) m) :
    (array64 p (xs1 ++ xs2) ⋆ R) m := by
  have h1 : ((array64 p xs1 ⋆ array64 (p + BitVec.ofNat 64 (8 * xs1.length)) xs2) ⋆ R) m := by
    rw [hlen]; framecalc using hm
  rwa [← array64_append p xs1 xs2] at h1

syntax (name := tacBvNorm) "bv_norm" (ppSpace "at" ppSpace ident)? : tactic
syntax (name := tacFbranch) "fbranch" (ppSpace ident ppSpace ident)? : tactic
syntax (name := tacBundleFrame)
  "bundle_frame" ppSpace ident " := " term " on " term " using " ident : tactic

end

/-! ## 3. Kernel-Sound `bvSextLitSimproc`, `bv_norm`, `fbranch`, & `bundle_frame` -/

meta section

open Lean Meta Elab Tactic

private def isClosedBvExpr (e : Lean.Expr) : Bool :=
  !e.hasFVar && !e.hasExprMVar && !e.hasLooseBVars

/-- Kernel-sound simproc reducing closed `BitVec.toInt` expressions (including
`(BitVec.signExtend 64 (c : BitVec 32)).toInt` and `((0 : BitVec 64) - c).toInt`) via `Eq.refl`. -/
private def bvToIntLitProc : Simp.Simproc := fun e => do
  if !isClosedBvExpr e || !e.isAppOfArity ``BitVec.toInt 2 then return .continue
  let some w ← Meta.getNatValue? (e.getArg! 0) | return .continue
  unless w ≤ 64 do return .continue
  let bvE ← whnf (e.getArg! 1)
  let some ⟨_, wBv⟩ ← Meta.getBitVecValue? bvE | return .continue
  let z : Int := wBv.toInt
  let mkIntNat (n : Nat) : Lean.Expr :=
    let nE := mkRawNatLit n
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Int) nE (mkApp (mkConst ``instOfNat) nE)
  let zE : Lean.Expr :=
    if z ≥ 0 then mkIntNat z.toNat
    else
      mkApp3 (mkConst ``Neg.neg [.zero]) (mkConst ``Int) (mkConst ``Int.instNegInt)
        (mkIntNat (-z).toNat)
  let pf ← mkExpectedTypeHint (← mkEqRefl zE) (← mkEq e zE)
  return .done { expr := zE, proof? := some pf }

private def bvNormThms : List Name := [
  ``beq_iff_eq, ``beq_eq_false_iff_ne, ``bne_iff_ne, ``LeanQbe.T.FC.Ext.bne_eq_false_iff_eq_bv,
  ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Bool.not_eq_true, ``Bool.not_eq_false,
  ``LeanQbe.T.FC.Ext.bv_ult_true_iff, ``LeanQbe.T.FC.Ext.bv_ult_false_iff,
  ``LeanQbe.T.FC.Ext.bv_ule_true_iff, ``LeanQbe.T.FC.Ext.bv_ule_false_iff,
  ``LeanQbe.T.FC.Ext.bv_slt_true_iff, ``LeanQbe.T.FC.Ext.bv_slt_false_iff,
  ``LeanQbe.T.FC.Ext.bv_sle_true_iff, ``LeanQbe.T.FC.Ext.bv_sle_false_iff,
  ``LeanQbe.T.FC.Ext.bv64_sext32_zero_toInt, ``LeanQbe.T.FC.Ext.bv64_sext32_one_toInt,
  ``LeanQbe.T.FC.Ext.bv64_sext32_two_toInt, ``LeanQbe.T.FC.Ext.bv64_sext32_64_toInt,
  ``LeanQbe.T.FC.Ext.bv64_ofNat_zero_toInt, ``LeanQbe.T.FC.Ext.bv64_ofNat_one_toInt,
  ``LeanQbe.T.FC.Ext.bv64_ofNat_two_toInt, ``LeanQbe.T.FC.Ext.bv64_zero_toInt
]

private def runBvNormOn (g : MVarId) (fvars : Array FVarId) (simpTarget : Bool) :
    MetaM (Option MVarId) := g.withContext do
  let mut thms : SimpTheorems := {}
  for nm in bvNormThms do
    thms ← thms.addConst nm
  let ctx ← Simp.mkContext (config := { decide := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (res?, _) ← simpGoal g ctx #[] (simplifyTarget := simpTarget)
    (fvarIdsToSimp := fvars)
  let some (newFVs, g1) := res? | return none
  -- Pass 2: reduce any remaining closed `BitVec.toInt` literals without env-lookup simprocs
  let litCtx ← Simp.mkContext (config := { decide := false })
    (congrTheorems := ← getSimpCongrTheorems)
  let litMethods : Simp.Methods := { pre := bvToIntLitProc }
  let mut cur := g1
  for fv in newFVs do
    let ty ← cur.withContext do instantiateMVars (← fv.getType)
    let (r, _) ← cur.withContext (Simp.main ty litCtx (methods := litMethods))
    if let some pf := r.proof? then
      let res ← cur.replaceLocalDecl fv r.expr pf
      cur := res.mvarId
  if simpTarget then
    let ty ← cur.withContext do instantiateMVars (← cur.getType)
    let (r, _) ← cur.withContext (Simp.main ty litCtx (methods := litMethods))
    if let some pf := r.proof? then
      cur ← cur.replaceTargetEq r.expr pf
  return some cur

@[tactic tacBvNorm] public def evalTacBvNorm : Tactic := fun stx => do
  let g ← getMainGoal
  let res? ← if !stx[1].isNone then
      let hNm := stx[1][1].getId
      let fv ← g.withContext do
        match (← getLCtx).findFromUserName? hNm with
        | some d => pure d.fvarId
        | none => throwError "bv_norm: unknown hypothesis `{hNm}`"
      runBvNormOn g #[fv] false
    else
      let fvs ← g.withContext do
        let mut arr : Array FVarId := #[]
        for d in (← getLCtx) do
          if !d.isImplementationDetail && (← isProp d.type) then
            arr := arr.push d.fvarId
        pure arr
      runBvNormOn g fvs true
  match res? with
  | none => replaceMainGoal []
  | some g' => replaceMainGoal [g']

/-- Step up to 32 head `Expr.let_` nodes in `O(1)` via `FC.Head.stepLetHead` and split
`Expr.jnz` via `FC.Head.head_wp_jnz` (falling back to `runWpUnfold` + `And.intro`). -/
public def stepLetsToJnzSplit (g0 : MVarId) (errTag : String) : TacticM (MVarId × MVarId) := do
  let mut g := g0
  let mut ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
  for _ in [:32] do
    unless ty.isAppOfArity ``LeanQbe.T.wp 6 do break
    let wpArgs := ty.getAppArgs
    let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
    if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      let s ← saveState
      match ← g.withContext (FC.Head.stepLetHead g wpArgs (e.getArg! 4) (e.getArg! 5)) with
      | some [gNext] =>
        g := gNext
        ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
      | _ => s.restore; break
    else break
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let wpArgs := ty.getAppArgs
    let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
    if e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let c := e.getArg! 3
      let vc := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.Ty.bool) c
      return ← g.withContext <| FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
        #[wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!, c, vc,
          e.getArg! 4, e.getArg! 5, FC.Head.mkRefl0 (Lean.mkConst ``Bool) vc]
    setGoals [g]
    try FC.HeadCore.runWpUnfold catch _ => pure ()
    g ← getMainGoal
  match ← g.apply (mkConst ``And.intro) with
  | [a, b] => return (a, b)
  | _ => throwError "{errTag}: expected `Expr.jnz` or `(_ → _) ∧ (_ → _)`"

/-- Step ONLY head `Expr.let_` nodes in `O(1)` via `FC.Head.stepLetHead` until `Expr.jnz`,
split via `FC.Head.head_wp_jnz` (NEVER recursively unfolding sub-branches!), intro branch
hypotheses, and normalize `BitVec` comparisons into `Nat`/`Int` inequalities via `bv_norm`.
Also accepts an already-unfolded `(_ → _) ∧ (_ → _)` goal directly. -/
@[tactic tacFbranch] public def evalTacFbranch : Tactic := fun stx => do
  let (n1, n2) := if stx[1].isNone then (`hT, `hF) else (stx[1][0].getId, stx[1][1].getId)
  let (gT, gF) ← stepLetsToJnzSplit (← getMainGoal) "fbranch"
  let normArm (gArm : MVarId) (nm : Name) : MetaM (List MVarId) := do
    let (fv, g1) ← gArm.intro nm
    try match ← runBvNormOn g1 #[fv] false with | none => pure [] | some g' => pure [g']
    catch _ => pure [g1]
  setGoals ((← normArm gT n1) ++ (← normArm gF n2))

/-- Bundle inert spatial frame atoms into an opaque `let name : Mem 64 → Prop := pred` and
normalize `hm` once via `framecalc`, preventing 5+-atom frame explosion in loops. -/
@[tactic tacBundleFrame] public def evalTacBundleFrame : Tactic := fun stx => do
  let (rName, predStx, headStx, hmId) := (stx[1].getId, stx[3], stx[5], stx[7])
  let g0 ← getMainGoal
  let mem64 := mkApp (mkConst ``Mem) (mkNatLit 64)
  let memPredTy := Lean.Expr.forallE `_ mem64 (mkSort .zero) .default
  let predE ← g0.withContext do
    let e ← Term.elabTerm predStx (some memPredTy)
    Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let (rFv, g1) ← (← g0.define rName memPredTy predE).intro1P
  let (newTy, pf) ← g1.withContext do
    let headE ← Term.elabTerm headStx (some memPredTy)
    Term.synthesizeSyntheticMVarsNoPostponing; let headE ← instantiateMVars headE
    let mMv ← mkFreshExprMVar (some mem64)
    let mPf ← mkFreshExprSyntheticOpaqueMVar
      (mkApp (← mkAppM ``Std.ExtHashMap.sep #[headE, predE]) mMv)
    unless (← FC.frameMeta [mPf.mvarId!] (← FC.elabConfig (some ⟨hmId⟩) none)).isEmpty do
      throwError "bundle_frame: `framecalc` failed to close frame goal"
    let sepTy := mkApp (← mkAppM ``Std.ExtHashMap.sep #[headE, mkFVar rFv]) mMv
    return (← instantiateMVars sepTy, ← instantiateMVars mPf)
  replaceMainGoal [(← (← g1.assert hmId.getId newTy pf).intro1P).2]

end

end LeanQbe.T.FC.Ext
