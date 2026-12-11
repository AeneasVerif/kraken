/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.ControlComb
meta import Lean.Elab.Tactic
meta import Lean.Elab.Tactic.Omega

/-!
# Closed-Form BitVec Index Pack & `pruned_omega` / `bv_arith` (`Proofs.Lib.BvIndex`)

1. Closed-form `BitVec 64` and `BitVec 32` index arithmetic lemmas proved once via
   `Nat.mod_eq_of_lt` (~15-30 DAG nodes per application vs. 50,000+ for `grind (instances := 0)`).
2. `pruned_omega`: strips heap (`Mem 64 → Prop`), `wp`, `FullHdr`, `ArrVals`, `List` payload, and
   quantified hypotheses before calling `Lean.Elab.Tactic.Omega.omega` on scalar inequalities.
3. `bv_arith`: closes `BitVec` index identities & comparisons via the closed-form lemma pack and
   `pruned_omega` (zero `grind`).
4. Zero-`grind` C0 array-index & branch WP combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-! ## 1. Closed-Form `BitVec 64` & `BitVec 32` Index Lemmas -/

public theorem bv_OfNat_eq (w n : Nat) : (OfNat.ofNat n : BitVec w) = BitVec.ofNat w n := rfl
public theorem bv64_zero_toNat : (0#64).toNat = 0 := rfl
public theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
public theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_toNat (b := 1#64) h
public theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
public theorem bv64_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := bv64_sub_toNat (b := 1#64) h
public theorem bv64_shl1_nat_toNat {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
public theorem bv64_shl1_toNat {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< 1#64).toNat = 2 * a.toNat := bv64_shl1_nat_toNat h
public theorem bv64_shl1_nat_add1_toNat {a : BitVec 64} (h : 2 * a.toNat + 1 < 2 ^ 64) :
    (a <<< (1 : Nat) + 1#64).toNat = 2 * a.toNat + 1 := by
  rw [BitVec.toNat_add, bv64_shl1_nat_toNat (Nat.lt_of_succ_lt h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt h]
public theorem bv64_shl1_add1_toNat {a : BitVec 64} (h : 2 * a.toNat + 1 < 2 ^ 64) :
    (a <<< 1#64 + 1#64).toNat = 2 * a.toNat + 1 := bv64_shl1_nat_add1_toNat h
public theorem bv64_lshr1_toNat (a : BitVec 64) : (a >>> 1#64).toNat = a.toNat / 2 := by
  change (a >>> (1 : Nat)).toNat = a.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
public theorem bv64_mul4_eq (a : BitVec 64) : BitVec.ofNat 64 (4 * a.toNat) = a * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
public theorem bv64_mul4_toNat {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt h]
public theorem bv64_mul4_div4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat / 4 = a.toNat := by
  rw [bv64_mul4_toNat h, Nat.mul_div_right _ (by decide : 0 < 4)]
public theorem bv64_mul4_mod4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat % 4 = 0 := by
  rw [bv64_mul4_toNat h, Nat.mul_mod_right]
public theorem bv64_mul8_eq (a : BitVec 64) : BitVec.ofNat 64 (8 * a.toNat) = a * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
public theorem bv64_mul8_toNat {a : BitVec 64} (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat = 8 * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt h]
public theorem bv64_mul8_div8 {a : BitVec 64} (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat / 8 = a.toNat := by
  rw [bv64_mul8_toNat h, Nat.mul_div_right _ (by decide : 0 < 8)]
public theorem bv64_udiv3_toNat (a : BitVec 64) : (a / 3#64).toNat = a.toNat / 3 := by
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64)]
public theorem bv64_udiv3_lt {a : BitVec 64} (h : 0 < a.toNat) : (a / 3#64).toNat < a.toNat := by
  rw [bv64_udiv3_toNat]; exact Nat.div_lt_self h (by decide : 1 < 3)
public theorem bv64_knuth_step_toNat {g : BitVec 64} (h : g.toNat * 3 + 1 < 2 ^ 64) :
    (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_of_succ_lt h), Nat.mod_eq_of_lt h]

public theorem bv32_add_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
public theorem bv32_add1_toNat {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := bv32_add_toNat (b := 1#32) h
public theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
public theorem bv32_sub1_toNat {a : BitVec 32} (h : 0 < a.toNat) :
    (a - 1#32).toNat = a.toNat - 1 := bv32_sub_toNat (b := 1#32) h
public theorem bv32_lshr1_toNat (a : BitVec 32) : (a >>> 1#32).toNat = a.toNat / 2 := by
  change (a >>> (1 : Nat)).toNat = a.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
public theorem bv32_lshr1_lt {a : BitVec 32} (h : 0 < a.toNat) : (a >>> 1#32).toNat < a.toNat := by
  rw [bv32_lshr1_toNat]; exact Nat.div_lt_self h (by decide : 1 < 2)
public theorem bv32_shl1_nat_toNat {a : BitVec 32} (h : 2 * a.toNat < 2 ^ 32) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
public theorem bv32_shl1_toNat {a : BitVec 32} (h : 2 * a.toNat < 2 ^ 32) :
    (a <<< 1#32).toNat = 2 * a.toNat := bv32_shl1_nat_toNat h
public theorem bv32_off_toNat (k : Nat) {a : BitVec 32} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
public theorem bv32_zext64_toNat (a : BitVec 32) : (BitVec.setWidth 64 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

public theorem bv_ult_toNat {w : Nat} {a b : BitVec w} (h : a.ult b = true) : a.toNat < b.toNat :=
  BitVec.ult_iff_toNat_lt.mp h
public theorem bv_ule_toNat {w : Nat} {a b : BitVec w} (h : a.ule b = true) : a.toNat ≤ b.toNat :=
  BitVec.ule_iff_toNat_le.mp h
public theorem bv_not_ult_toNat {w : Nat} {a b : BitVec w} (h : a.ult b = false) :
    b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hlt => Bool.noConfusion (h.symm.trans (BitVec.ult_iff_toNat_lt.mpr hlt))
public theorem bv_not_ule_toNat {w : Nat} {a b : BitVec w} (h : a.ule b = false) :
    b.toNat < a.toNat :=
  Nat.lt_of_not_le fun hle => Bool.noConfusion (h.symm.trans (BitVec.ule_iff_toNat_le.mpr hle))
public theorem bv_lt_toNat {w : Nat} {a b : BitVec w} (h : a < b) : a.toNat < b.toNat :=
  BitVec.lt_def.mp h
public theorem bv_le_toNat {w : Nat} {a b : BitVec w} (h : a ≤ b) : a.toNat ≤ b.toNat :=
  BitVec.le_def.mp h
public theorem bv_not_lt_toNat {w : Nat} {a b : BitVec w} (h : ¬ a < b) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt fun hlt => h (BitVec.lt_def.mpr hlt)
public theorem bv_not_le_toNat {w : Nat} {a b : BitVec w} (h : ¬ a ≤ b) : b.toNat < a.toNat :=
  Nat.lt_of_not_le fun hle => h (BitVec.le_def.mpr hle)
public theorem bv_ne_zero_pos {w : Nat} {a : BitVec w} (h : a ≠ 0#w) : 0 < a.toNat :=
  Nat.pos_of_ne_zero fun h0 =>
    h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.zero_mod]; exact h0))

/-! ## 2. Context-Pruning `pruned_omega` & `bv_arith` Tactics -/

meta section

open Lean Elab Meta Tactic
private abbrev MExpr := Lean.Expr

private partial def isScalarProp (e : MExpr) : Bool :=
  let e := e.consumeMData
  let isScalarTy (ty : MExpr) : Bool :=
    let fn := ty.consumeMData.getAppFn
    fn.isConstOf ``Nat || fn.isConstOf ``Int || fn.isConstOf ``BitVec || fn.isConstOf ``Bool ||
    fn.isConstOf ``UInt32 || fn.isConstOf ``UInt64 || fn.isConstOf ``USize || fn.isConstOf ``Fin
  if e.isAppOfArity ``Not 1 then isScalarProp (e.getArg! 0)
  else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
    isScalarProp (e.getArg! 0) && isScalarProp (e.getArg! 1)
  else if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then isScalarTy (e.getArg! 0)
  else if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
          e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then isScalarTy (e.getArg! 0)
  else e.isAppOfArity ``Nat.lt 2 || e.isAppOfArity ``Nat.le 2

private partial def collectKeys (e : MExpr) (acc : List MExpr) : List MExpr :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``List.length 2 || e.isFVar then
    if acc.contains e then acc else e :: acc
  else if e.isApp then collectKeys e.appArg! (collectKeys e.appFn! acc)
  else if e.isLet then collectKeys e.letBody! (collectKeys e.letValue! acc)
  else acc

private partial def collectBvExprs (e : MExpr) (acc : List MExpr) : List MExpr :=
  let e := e.consumeMData
  let acc :=
    if e.isAppOfArity ``BitVec.toNat 2 && !e.hasLooseBVars && !acc.contains e then e :: acc else acc
  if e.isApp then collectBvExprs e.appArg! (collectBvExprs e.appFn! acc)
  else if e.isLet then collectBvExprs e.letBody! (collectBvExprs e.letValue! acc)
  else acc

private def bvBoundsOf (withIsLt : Bool) (tys : List MExpr) : List MExpr :=
  let natVal? (e : MExpr) : Option Nat :=
    match e.consumeMData with
    | .lit (.natVal k) => some k
    | e => if e.isAppOfArity ``OfNat.ofNat 3 then
        match (e.getArg! 1).consumeMData with | .lit (.natVal k) => some k | _ => none
      else none
  (tys.foldl (fun acc t => collectBvExprs t acc) []).foldl (init := []) fun acc t =>
    let w := t.getArg! 0; let v := (t.getArg! 1).consumeMData
    let acc := if withIsLt then mkApp2 (mkConst ``BitVec.isLt) w v :: acc else acc
    if v.isAppOfArity ``OfNat.ofNat 3 || v.isAppOfArity ``BitVec.ofNat 2 then
      match natVal? (v.getArg! 1), natVal? w with
      | some k, some wv =>
        if wv ≤ 64 then
          let rhs := mkNatLit (k % (2 ^ wv))
          let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Nat) t rhs
          mkApp2 (mkConst ``id [Level.zero]) eqTy
            (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) rhs) :: acc
        else acc
      | _, _ => acc
    else acc

private def projectBvHyp? (ty proof : MExpr) : Option (MExpr × MExpr) :=
  let mkProj (isLt flip : Bool) (thm : Name) (w a b : MExpr) : MExpr × MExpr :=
    let (x, y) := if flip then (b, a) else (a, b)
    (mkApp2 (mkConst (if isLt then ``Nat.lt else ``Nat.le))
      (mkApp2 (mkConst ``BitVec.toNat) w x) (mkApp2 (mkConst ``BitVec.toNat) w y),
     mkApp4 (mkConst thm) w a b proof)
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Eq 3 then
    let lhs := (ty.getArg! 1).consumeMData; let rhs := (ty.getArg! 2).consumeMData
    let isUlt := lhs.isAppOfArity ``BitVec.ult 3
    if !(isUlt || lhs.isAppOfArity ``BitVec.ule 3) then none
    else
      let (w, a, b) := (lhs.getArg! 0, lhs.getArg! 1, lhs.getArg! 2)
      if rhs.isConstOf ``Bool.true then
        some (mkProj isUlt false (if isUlt then ``bv_ult_toNat else ``bv_ule_toNat) w a b)
      else if rhs.isConstOf ``Bool.false then
        some (mkProj (!isUlt) true (if isUlt then ``bv_not_ult_toNat else ``bv_not_ule_toNat) w a b)
      else none
  else if ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 then
    let isLt := ty.isAppOfArity ``LT.lt 4; let alpha := (ty.getArg! 0).consumeMData
    if alpha.isAppOfArity ``BitVec 1 then
      some (mkProj isLt false (if isLt then ``bv_lt_toNat else ``bv_le_toNat)
        (alpha.getArg! 0) (ty.getArg! 2) (ty.getArg! 3))
    else none
  else if ty.isAppOfArity ``Not 1 then
    let inn := (ty.getArg! 0).consumeMData
    if inn.isAppOfArity ``LT.lt 4 || inn.isAppOfArity ``LE.le 4 then
      let isLt := inn.isAppOfArity ``LT.lt 4; let alpha := (inn.getArg! 0).consumeMData
      if alpha.isAppOfArity ``BitVec 1 then
        some (mkProj (!isLt) true (if isLt then ``bv_not_lt_toNat else ``bv_not_le_toNat)
          (alpha.getArg! 0) (inn.getArg! 2) (inn.getArg! 3))
      else none
    else none
  else none

private def candidateBvLemmas (tgt : MExpr) : List Name :=
  let tgt := tgt.consumeMData
  if tgt.isAppOfArity ``Eq 3 then
    let lhs := (tgt.getArg! 1).consumeMData
    if lhs.isAppOfArity ``BitVec.toNat 2 then
      let fn := (lhs.getArg! 1).consumeMData.getAppFn
      if fn.isConstOf ``HAdd.hAdd then
        [``bv64_add1_toNat, ``bv32_add1_toNat, ``bv64_shl1_add1_toNat, ``bv64_shl1_nat_add1_toNat,
         ``bv64_knuth_step_toNat, ``bv64_add_toNat, ``bv32_add_toNat]
      else if fn.isConstOf ``HSub.hSub then
        [``bv64_sub1_toNat, ``bv32_sub1_toNat, ``bv64_sub_toNat, ``bv32_sub_toNat]
      else if fn.isConstOf ``HShiftLeft.hShiftLeft then
        [``bv64_shl1_toNat, ``bv64_shl1_nat_toNat, ``bv32_shl1_toNat, ``bv32_shl1_nat_toNat]
      else if fn.isConstOf ``HShiftRight.hShiftRight then
        [``bv64_lshr1_toNat, ``bv32_lshr1_toNat]
      else if fn.isConstOf ``HMul.hMul then [``bv64_mul4_toNat, ``bv64_mul8_toNat]
      else if fn.isConstOf ``HDiv.hDiv then [``bv64_udiv3_toNat]
      else if fn.isConstOf ``BitVec.setWidth then [``bv32_zext64_toNat]
      else []
    else if lhs.isAppOfArity ``HDiv.hDiv 6 then [``bv64_mul4_div4, ``bv64_mul8_div8]
    else if lhs.isAppOfArity ``HMod.hMod 6 then [``bv64_mul4_mod4]
    else if lhs.isAppOfArity ``BitVec.ofNat 2 then [``bv64_mul4_eq, ``bv64_mul8_eq]
    else []
  else if tgt.isAppOfArity ``LT.lt 4 || tgt.isAppOfArity ``Nat.lt 2 then
    [``bv64_udiv3_lt, ``bv32_lshr1_lt, ``bv_ne_zero_pos]
  else []

private partial def tryDirectProj (mvarId : MVarId) (tgt : MExpr) :
    List (Option LocalDecl) → MetaM Bool
  | [] => return false
  | none :: rest => tryDirectProj mvarId tgt rest
  | some d :: rest => do
    if !d.isImplementationDetail && !d.isAuxDecl then
      if let some (pTy, pPf) := projectBvHyp? (← instantiateMVars d.type) d.toExpr then
        if ← withReducible (isDefEq pTy tgt) then
          if (← withReducible (mvarId.apply pPf)).isEmpty then return true
    tryDirectProj mvarId tgt rest

private partial def collectScalarHyps :
    List (Option LocalDecl) → List (MExpr × MExpr × List MExpr) →
      MetaM (List (MExpr × MExpr × List MExpr))
  | [], acc => return acc
  | none :: rest, acc => collectScalarHyps rest acc
  | some d :: rest, acc => do
    if d.isImplementationDetail || d.isAuxDecl then return ← collectScalarHyps rest acc
    let ty ← instantiateMVars d.type
    if !(← isProp ty) || !isScalarProp ty then return ← collectScalarHyps rest acc
    let acc := (ty, d.toExpr, collectKeys ty []) :: acc
    let acc := match projectBvHyp? ty d.toExpr with
      | some (pTy, pPf) => (pTy, pPf, collectKeys pTy []) :: acc
      | none => acc
    collectScalarHyps rest acc

private def expandKeys (hyps : List (MExpr × MExpr × List MExpr)) (ks : List MExpr) : List MExpr :=
  hyps.foldl (fun acc (_, _, hks) =>
    if hks.any (acc.contains ·) then
      hks.foldl (fun a k => if a.contains k then a else k :: a) acc
    else acc) ks

private partial def tryTiers (g : MVarId) (origTgt : MExpr)
    (hyps : List (MExpr × MExpr × List MExpr)) : List (List MExpr × Bool) → MetaM Bool
  | [] => return false
  | (ks, withLt) :: rest => do
    let (fs, ts) := hyps.foldl (init := ([], [])) fun (fs, ts) (ty, pf, hks) =>
      if hks.any (ks.contains ·) then (pf :: fs, ty :: ts) else (fs, ts)
    let st ← saveState
    try Elab.Tactic.Omega.omega (bvBoundsOf withLt (origTgt :: ts) ++ fs) g; return true
    catch _ => restoreState st; tryTiers g origTgt hyps rest

mutual

private partial def closeSubgoals : List MVarId → MetaM Bool
  | [] => return true
  | sg :: rest => do try runBvSolver false sg; closeSubgoals rest catch _ => return false

private partial def tryClosedList (mvarId : MVarId) : List Name → MetaM Bool
  | [] => return false
  | nm :: rest => do
    let s ← saveState
    try
      let gs ← withReducible <| mvarId.apply (← mkConstWithFreshMVarLevels nm)
      if ← closeSubgoals gs then return true
    catch _ => pure ()
    restoreState s; tryClosedList mvarId rest

private partial def runBvSolver (useClosed : Bool) (mvarId : MVarId) : MetaM Unit := do
  let origTgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let s ← saveState
  try withReducible mvarId.refl; return catch _ => restoreState s
  try withReducible mvarId.assumption; return catch _ => restoreState s
  if ← mvarId.withContext (tryDirectProj mvarId origTgt (← getLCtx).decls.toList) then return
  if useClosed then
    if ← tryClosedList mvarId (candidateBvLemmas origTgt) then return
  let goalKeys := collectKeys origTgt []
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let hyps ← collectScalarHyps (← getLCtx).decls.toList []
    if !goalKeys.isEmpty then
      let k1 := expandKeys hyps goalKeys
      let k2 := expandKeys hyps k1
      if ← tryTiers g origTgt hyps
          [(goalKeys, false), (k1, false), (goalKeys, true), (k1, true), (k2, true)] then return
    let allFacts := hyps.map (·.2.1); let allTys := origTgt :: hyps.map (·.1)
    Elab.Tactic.Omega.omega (bvBoundsOf true allTys ++ allFacts) g

end

end

public meta section

open Lean Elab Tactic

/-- Context-pruning `omega`: strips heap, `wp`, `FullHdr.At`, `ArrVals`, `List`, and quantified
hypotheses, keeping only scalar arithmetic inequalities before calling `Lean.Omega`. -/
syntax (name := tacPrunedOmega) "pruned_omega" : tactic

@[tactic tacPrunedOmega] def evalPrunedOmega : Tactic := fun _ => do
  let tail := (← getGoals).tail; runBvSolver false (← getMainGoal); setGoals tail

/-- Closed-form `BitVec` index arithmetic solver: applies `BvIndex` lemmas with `pruned_omega`
side-bound discharging and closes with `pruned_omega` (zero `grind`). -/
syntax (name := tacBvArith) "bv_arith" : tactic

@[tactic tacBvArith] def evalBvArith : Tactic := fun _ => do
  let tail := (← getGoals).tail; runBvSolver true (← getMainGoal); setGoals tail

end

/-- Run `pruned_omega` inside a `sym =>` session. -/
macro "pruned_omega" : grind => `(grind| tactic => pruned_omega)

/-- Run `bv_arith` inside a `sym =>` session. -/
macro "bv_arith" : grind => `(grind| tactic => bv_arith)

/-! ## 3. Closed-Form C0 Array-Index & Branch WP Combinators (Zero-Grind) -/

open LeanQbe.T

section BvComb
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

public theorem bv_jnz_any {c : Arg Val .bool} {e₁ e₂ : Expr Val Cont []}
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) : wp Γ Q X (.jnz c e₁ e₂) m :=
  wp_jnz_bool _ rfl (fun _ => h1) (fun _ => h2)

public theorem bv_cmp32_jnz {o : CmpOp} {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont []}
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := .cmp o i32 .bool rfl, args := (a, b, ()) }
      fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only; exact bv_jnz_any h1 h2

public theorem bv_jnz_ult {w : Nat} {a b : BitVec w} {e₁ e₂ : Expr Val Cont []}
    (ht : a.toNat < b.toNat → wp Γ Q X e₁ m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ { sig := [.bits w, .bits w], code := .cmp .ult (.bits w) .bool rfl,
                      args := (.var a, .var b, ()) } fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (a.toNat < b.toNat)
    (by change a.ult b = decide _; rw [BitVec.ult]) ht (fun hn => hf (Nat.le_of_not_lt hn))

public theorem bv_jnz_uge {w : Nat} {a b : BitVec w} {e₁ e₂ : Expr Val Cont []}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X e₁ m) (hf : a.toNat < b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ { sig := [.bits w, .bits w], code := .cmp .uge (.bits w) .bool rfl,
                      args := (.var a, .var b, ()) } fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (b.toNat ≤ a.toNat)
    (by change b.ule a = decide _; rw [BitVec.ule]) ht (fun hn => hf (Nat.lt_of_not_le hn))

public theorem bv_jnz_ugt {w : Nat} {a b : BitVec w} {e₁ e₂ : Expr Val Cont []}
    (ht : b.toNat < a.toNat → wp Γ Q X e₁ m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ { sig := [.bits w, .bits w], code := .cmp .ugt (.bits w) .bool rfl,
                      args := (.var a, .var b, ()) } fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (b.toNat < a.toNat)
    (by change b.ult a = decide _; rw [BitVec.ult]) ht (fun hn => hf (Nat.le_of_not_lt hn))

public theorem bv_jnz_ugt0 {w : Nat} {a : BitVec w} {e₁ e₂ : Expr Val Cont []}
    (ht : 0 < a.toNat → wp Γ Q X e₁ m) (hf : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ { sig := [.bits w, .bits w], code := .cmp .ugt (.bits w) .bool rfl,
                      args := (.var a, .imm 0, ()) } fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_cmp_eq]; dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact wp_jnz_decide (0 < a.toNat) (by simp [BitVec.ult]) ht (fun _ => hf)

public theorem bv_sub_u64 {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .sub i64, args := (.var a, .var b, ()) } k) m := by
  rw [wp_let_sub_eq]; exact hk

public theorem bv_add_u64 {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .var b, ()) } k) m := by
  rw [wp_let_add_eq]; exact hk

public theorem bv_load_u32 {base idx : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (hi : idx.toNat < xs.length) (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var idx, .imm 4, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
      .load i32 (.var p.1) k) m := by
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  exact wp_load_array (i := idx.toNat) (by decide)
    (congrArg (base + ·) (bv64_mul4_eq idx).symm) hi hm hk

public theorem bv_store_u32 {base idx : BitVec 64} {v : BitVec 32} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (hi : idx.toNat < xs.length)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var idx, .imm 4, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m := by
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  exact wp_store_array (i := idx.toNat) (by decide)
    (congrArg (base + ·) (bv64_mul4_eq idx).symm) hi hm hk

public theorem bv_load_ar_off {base : BitVec 64} {cr : BitVec 32} {off : Nat}
    {ar : List (BitVec 32)} {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont []}
    (hm : (array (t := i32) base ar ⋆ R) m) (hoff : off < 2 ^ 32)
    (hi : cr.toNat + off < ar.length) (hk : wp Γ Q X (k (ar[cr.toNat + off]'hi)) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .zext 32 64, args := (.var cr, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64,
              args := (.var p.1, .imm (BitVec.ofNat 64 off), ()) } fun p =>
      .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
      .load i32 (.var p.1) k) m := by
  rw [wp_let_zext_eq]
  rw [wp_let_add_eq, wp_let_mul_eq, wp_let_add_eq]; dsimp only
  have hsum : (cr.setWidth 64 + BitVec.ofNat 64 off).toNat = cr.toNat + off := by
    rw [BitVec.toNat_add, bv32_zext64_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by have := cr.isLt; omega)]
  have hmul : (cr.setWidth 64 + BitVec.ofNat 64 off) * 4 =
      BitVec.ofNat 64 (4 * (cr.toNat + off)) := by rw [bv_OfNat_eq, ← bv64_mul4_eq, hsum]
  exact wp_load_array (i := cr.toNat + off) (by decide) (congrArg (base + ·) hmul) hi hm hk

public theorem bv_load_ar3_j {base : BitVec 64} {cr j : BitVec 32} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont []}
    (hm : (array (t := i32) base ar ⋆ R) m) (hi : cr.toNat + 3 + j.toNat < ar.length)
    (hk : wp Γ Q X (k (ar[cr.toNat + 3 + j.toNat]'hi)) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .zext 32 64, args := (.var cr, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var p.1, .imm 3, ()) } fun p1 =>
      .let_ { sig := [i32], code := .zext 32 64, args := (.var j, ()) } fun p2 =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var p1.1, .var p2.1, ()) } fun p3 =>
      .let_ { sig := [i64, i64], code := .mul i64, args := (.var p3.1, .imm 4, ()) } fun p4 =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p4.1, ()) } fun p5 =>
      .load i32 (.var p5.1) k) m := by
  rw [wp_let_zext_eq]
  rw [wp_let_add_eq, wp_let_zext_eq]
  rw [wp_let_add_eq, wp_let_mul_eq, wp_let_add_eq]; dsimp only
  have hsum : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
    have h3 : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 := by
      have hc := cr.isLt
      rw [bv64_add_toNat (by rw [bv32_zext64_toNat]; change cr.toNat + 3 < 2 ^ 64; omega),
        bv32_zext64_toNat]; rfl
    have hc := cr.isLt; have hj := j.isLt
    rw [bv64_add_toNat (by rw [h3, bv32_zext64_toNat]; omega), h3, bv32_zext64_toNat]
  have hmul : (cr.setWidth 64 + 3 + j.setWidth 64) * 4 =
      BitVec.ofNat 64 (4 * (cr.toNat + 3 + j.toNat)) := by
    rw [bv_OfNat_eq, bv_OfNat_eq, ← bv64_mul4_eq, hsum]
  exact wp_load_array (i := cr.toNat + 3 + j.toNat) (by decide) (congrArg (base + ·) hmul) hi hm hk

public theorem bv_load_viv {base : BitVec 64} {cr : BitVec 32} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Tup Val [.bool] → Expr Val Cont []}
    (hm : (array (t := i32) base ar ⋆ R) m) (hi : cr.toNat < ar.length)
    (hk : ∀ b : Bool, wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .zext 32 64, args := (.var cr, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
      .load i32 (.var p.1) fun ld =>
      .let_ { sig := [i32, i32], code := .and i32, args := (.var ld, .imm 1048576, ()) } fun p =>
      .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool rfl,
              args := (.var p.1, .imm 0, ()) } k) m := by
  rw [wp_let_zext_eq]
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  have hmul : cr.setWidth 64 * 4 = BitVec.ofNat 64 (4 * cr.toNat) := by
    rw [bv_OfNat_eq, ← bv64_mul4_eq, bv32_zext64_toNat]
  refine wp_load_array (i := cr.toNat) (by decide) (congrArg (base + ·) hmul) hi hm ?_
  rw [wp_let_and_eq, wp_let_cmp_eq]; dsimp only; exact hk _

public theorem bv_tarjan_join {cntPtr nlits : BitVec 64} {cnt : List (BitVec 32)}
    {R : Mem 64 → Prop} (x : BitVec 32) (hm : (array (t := i32) cntPtr cnt ⋆ R) m)
    (hcnt : nlits.toNat ≤ cnt.length) (k : Tup Val [i32] → Expr Val Cont [])
    (hk : ∀ v : BitVec 32, wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun J =>
      .let_ { sig := [i32], code := .zext 32 64, args := (.var x, ()) } fun p =>
      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
              args := (.var p.1, .var nlits, ()) } fun p =>
      .jnz (.var p.1)
        (.let_ { sig := [i32], code := .zext 32 64, args := (.var x, ()) } fun p =>
         .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
         .let_ { sig := [i64, i64], code := .add i64,
                 args := (.var cntPtr, .var p.1, ()) } fun p =>
         .load i32 (.var p.1) fun ld => .jump J.1 (.var ld, ()))
        (.jump J.1 (.imm 0, ()))) m := by
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun v => (v, ())) (fun _ => True)
    (fun _ v _ => by rw [Blocks.get_here]; exact hk v) (fun J hJ => ?_)
  rw [wp_let_zext_eq]
  refine bv_jnz_ult (fun hlt => ?_) (fun _ => by rw [wp_jump]; exact hJ 0#32 trivial)
  rw [wp_let_zext_eq]
  exact bv_load_u32 hm (Nat.lt_of_lt_of_le hlt hcnt) (by rw [wp_jump]; exact hJ _ trivial)

end BvComb

end LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
