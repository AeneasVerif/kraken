/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import Lean.Meta.Sym.Simp
public meta import Lean.Meta.Sym.Grind
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Elab.Tactic.Location

/-!
# `wnf` Simpset Attributes & Shared `Sym.Simp` Location Runner (`FrameCalc.WnfAttr`)

Declares the declarative `Sym.Simp` attribute sets for `wnf` (word normal form):

* `@[wnf]` (`wnfExt`): unconditional word-to-`Nat`/`Int` homomorphism, comparison, negation normal
  form, and algebraic identity rules.
* `@[wnf_wrap]` (`wnfWrapExt`): conditional wrap-elimination, signed-extension, and exact-scaling
  cancellation rules whose side conditions are discharged by `wnf`'s bounded interval + `grind`
  discharger.

Also provides a generic `Sym.Simp` location driver (`FC.SymSimp.simpAtLocationSym`) shared by
`wnf` and future `Sym.Simp`-based normalizers (such as `upd_nf`) in both `by` and `sym =>` modes.
-/

set_option autoImplicit false

public meta section

namespace FC.Wnf

open Lean Meta

/-- Declarative `Sym.Simp` theorem set for unconditional `wnf` rules (`@[wnf]`). -/
initialize wnfExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf
    "Declarative Sym.Simp theorem set for unconditional word normal form (`wnf`) rewrites"

/-- Declarative `Sym.Simp` theorem set for conditional `wnf` wrap rules (`@[wnf_wrap]`). -/
initialize wnfWrapExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_wrap
    "Declarative Sym.Simp theorem set for conditional `wnf` wrap/range elimination rules"

/-- Declarative `Sym.Simp` theorem set for extended `wnf_norm`/`wnf_omega` rewrites
(`@[wnf_ext]`). -/
initialize wnfNormExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_ext
    "Declarative Sym.Simp theorem set for extended word normal form (`wnf_norm`) rewrites"

/-- Declarative `Sym.Simp` theorem set for unconditional bit-to-arithmetic `wnf` rewrites
(`@[wnf_bit]`), enabled in explicit `wnf` / `wnf_omega` calls while skipped during implicit
`framecalc` array-index focusing. -/
initialize wnfBitExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_bit
    "Declarative Sym.Simp theorem set for unconditional bit-to-arithmetic `wnf` rewrites"

/-- Declarative `Sym.Simp` theorem set for conditional disjoint-OR `wnf` rewrites
(`@[wnf_or_wrap]`), enabled in explicit `wnf` / `wnf_omega` calls while skipped during implicit
`framecalc` array-index focusing. -/
initialize wnfOrWrapExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `wnf_or_wrap
    "Declarative Sym.Simp theorem set for conditional disjoint-OR `wnf` rewrites"

end FC.Wnf

namespace FC.SymSimp

open Lean Meta Elab Tactic

/-- Simplify one local hypothesis `fvarId` on `mvarId` using `simpExpr`, returning the updated
goal, `FVarSubst` (when `replaceLocalDecl` reallocated subsequent `FVarId`s), and diagnostics. -/
def simpHypOn {δ : Type} (mvarId : MVarId) (fvarId : FVarId)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × FVarSubst × Array δ) := mvarId.withContext do
  let some decl := (← getLCtx).find? fvarId
    | return (mvarId, {}, #[])
  let ty ← instantiateMVars decl.type
  let (ty', pf?, diags) ← simpExpr mvarId ty
  match pf? with
  | none => return (mvarId, {}, diags)
  | some hEq =>
    let res ← mvarId.replaceLocalDecl fvarId ty' hEq
    return (res.mvarId, res.subst, diags)

/-- Simplify the target of `mvarId` using `simpExpr`, accumulating diagnostics. -/
def simpTargetOn {δ : Type} (mvarId : MVarId)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × Array δ) := mvarId.withContext do
  let decl ← mvarId.getDecl
  let ty ← instantiateMVars decl.type
  let (ty', pf?, diags) ← simpExpr mvarId ty
  match pf? with
  | none => return (mvarId, diags)
  | some hEq =>
    let mvarNew ← mkFreshExprSyntheticOpaqueMVar ty' decl.userName
    let u ← getLevel ty
    mvarId.assign (mkApp4 (mkConst ``Eq.mpr [u]) ty ty' hEq mvarNew)
    return (mvarNew.mvarId!, diags)

/-- Generic `Sym.Simp` location driver (`⊢`, `at h ...`, `at *`) usable by `wnf`, `upd_nf`, and
other normalizers in both `TacticM` and `GrindTacticM` (`sym =>`).

Passes the current `MVarId` to `simpExpr` on every step so context-dependent dischargers can
refresh local bounds/E-graphs after earlier hypotheses are rewritten, and threads
`AssertAfterResult.subst` through remaining wildcard `FVarId`s so `replaceLocalDecl` never leaves
stale `FVarId`s. -/
def simpAtLocationSym {δ : Type} (tacName : String) (mvarId : MVarId) (loc : Location)
    (simpExpr : MVarId → Expr → Sym.SymM (Expr × Option Expr × Array δ)) :
    Sym.SymM (MVarId × Array δ) := do
  let mut cur := mvarId
  let mut allDiags : Array δ := #[]
  match loc with
  | .targets hyps simplifyTarget =>
    for hStx in hyps do
      let fvarId ← cur.withContext do
        let some decl := (← getLCtx).findFromUserName? hStx.getId
          | throwError "{tacName}: unknown hypothesis `{hStx}`"
        pure decl.fvarId
      let (cur', _, ds) ← simpHypOn cur fvarId simpExpr
      cur := cur'
      allDiags := allDiags ++ ds
    if simplifyTarget then
      let (cur', ds) ← simpTargetOn cur simpExpr
      cur := cur'
      allDiags := allDiags ++ ds
  | .wildcard =>
    let mut fvarIds ← cur.withContext do
      let mut ids := #[]
      for d in (← getLCtx) do
        if !d.isImplementationDetail && !d.isAuxDecl && !d.hasValue && (← isProp d.type) then
          let ty ← instantiateMVars d.type
          if ← FC.isSpatialHyp ty then continue
          ids := ids.push d.fvarId
      return ids
    for i in [:fvarIds.size] do
      let fid := fvarIds[i]!
      let (cur', subst, ds) ← simpHypOn cur fid simpExpr
      if cur' != cur then
        for j in [i + 1 : fvarIds.size] do
          if let .fvar newId := subst.get fvarIds[j]! then
            fvarIds := fvarIds.set! j newId
      cur := cur'
      allDiags := allDiags ++ ds
    let (cur', ds) ← simpTargetOn cur simpExpr
    cur := cur'
    allDiags := allDiags ++ ds
  return (cur, allDiags)

end FC.SymSimp

end

public section

namespace LeanQbe.T.FC.Wnf

theorem bv_ne_toNat {w : Nat} (a b : BitVec w) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext BitVec.toNat_ne

theorem uint8_eq_toNat (a b : UInt8) : (a = b) = (a.toNat = b.toNat) :=
  propext UInt8.toNat_inj.symm

theorem uint8_ne_toNat (a b : UInt8) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext (not_congr UInt8.toNat_inj.symm)

theorem uint16_eq_toNat (a b : UInt16) : (a = b) = (a.toNat = b.toNat) :=
  propext UInt16.toNat_inj.symm

theorem uint16_ne_toNat (a b : UInt16) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext (not_congr UInt16.toNat_inj.symm)

theorem uint32_eq_toNat (a b : UInt32) : (a = b) = (a.toNat = b.toNat) :=
  propext UInt32.toNat_inj.symm

theorem uint32_ne_toNat (a b : UInt32) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext (not_congr UInt32.toNat_inj.symm)

theorem uint64_eq_toNat (a b : UInt64) : (a = b) = (a.toNat = b.toNat) :=
  propext UInt64.toNat_inj.symm

theorem uint64_ne_toNat (a b : UInt64) : (a ≠ b) = (a.toNat ≠ b.toNat) :=
  propext (not_congr UInt64.toNat_inj.symm)

theorem nat_or_le_pow2_const {a b ha hb k c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hA : Nat.ble (ha + 1) (2 ^ k) = true) (hB : Nat.ble (hb + 1) (2 ^ k) = true)
    (hc : Nat.ble (2 ^ k - 1) c = true) : a ||| b ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt (Nat.or_lt_two_pow
    (Nat.lt_of_le_of_lt h1 (Nat.le_of_ble_eq_true hA))
    (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true hB)))) (Nat.le_of_ble_eq_true hc)

theorem nat_xor_le_pow2_const {a b ha hb k c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hA : Nat.ble (ha + 1) (2 ^ k) = true) (hB : Nat.ble (hb + 1) (2 ^ k) = true)
    (hc : Nat.ble (2 ^ k - 1) c = true) : a ^^^ b ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow
    (Nat.lt_of_le_of_lt h1 (Nat.le_of_ble_eq_true hA))
    (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true hB)))) (Nat.le_of_ble_eq_true hc)

theorem nat_or_eq_add_of_mod_lt {k a b : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  have ha_eq : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    have := Nat.div_add_mod a (2 ^ k)
    rw [ha, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have hdiv : (a + b) >>> k = a / 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow]
    have h1 : a + b = b + 2 ^ k * (a / 2 ^ k) := by
      have := Nat.div_add_mod a (2 ^ k); omega
    rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hmod : (a + b) % 2 ^ k = b := by
    rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hik : i < k
  · have ha_bit : a.testBit i = false := by
      conv => lhs; rw [ha_eq]
      rw [Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hik]
    have hsum_bit : (a + b).testBit i = b.testBit i := by
      have hm := congrArg (fun x => x.testBit i) hmod
      simpa [Nat.testBit_mod_two_pow, hik] using hm
    simp [ha_bit, hsum_bit]
  · have hge : k ≤ i := Nat.le_of_not_lt hik
    have hb_bit : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    have ha_bit : a.testBit i = (a / 2 ^ k).testBit (i - k) := by
      conv => lhs; rw [ha_eq]
      rw [Nat.testBit_shiftLeft]; simp [hge]
    have hsum_bit : (a + b).testBit i = (a / 2 ^ k).testBit (i - k) := by
      rw [← hdiv, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]
    simp [hb_bit, ha_bit, hsum_bit]

theorem nat_or_eq_add_of_lt_mod {k a b : Nat} (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) :
    a ||| b = a + b := by
  rw [Nat.or_comm, nat_or_eq_add_of_mod_lt hb ha, Nat.add_comm]

theorem nat_mod_two_pow_const {c k : Nat} (h : Nat.ble (c % 2 ^ k) 0 = true) :
    c % 2 ^ k = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true h)

theorem nat_mod_two_pow_mul_left {c t k : Nat} (hc : c % 2 ^ k = 0) :
    (c * t) % 2 ^ k = 0 := by
  rw [Nat.mul_mod, hc, Nat.zero_mul, Nat.zero_mod]

theorem nat_mod_two_pow_mul_right {t c k : Nat} (hc : c % 2 ^ k = 0) :
    (t * c) % 2 ^ k = 0 := by
  rw [Nat.mul_mod, hc, Nat.mul_zero, Nat.zero_mod]

theorem nat_mod_two_pow_pow_mul {n t k : Nat} (hn : Nat.ble k n = true) :
    (2 ^ n * t) % 2 ^ k = 0 := by
  have hle : k ≤ n := Nat.le_of_ble_eq_true hn
  have hdvd : 2 ^ k ∣ 2 ^ n := ⟨2 ^ (n - k), by rw [← Nat.pow_add, Nat.add_sub_of_le hle]⟩
  exact nat_mod_two_pow_mul_left (Nat.mod_eq_zero_of_dvd hdvd)

theorem nat_mod_two_pow_add {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b % 2 ^ k = 0) :
    (a + b) % 2 ^ k = 0 := by
  rw [Nat.add_mod, ha, hb, Nat.zero_mod]

theorem nat_mod_two_pow_sub_mod {a d k : Nat} (hd : d % 2 ^ k = 0) :
    (a - a % d) % 2 ^ k = 0 := by
  have h1 : a - a % d = d * (a / d) := Nat.eq_sub_of_add_eq (Nat.div_add_mod a d) |>.symm
  rw [h1]
  exact nat_mod_two_pow_mul_left hd

theorem nat_and_high_mask {a m w k : Nat} (ha : a < 2 ^ w) (hm : m = 2 ^ w - 2 ^ k) :
    a &&& m = a - a % 2 ^ k := by
  subst hm
  by_cases hkw : w ≤ k
  · have hpow : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hkw
    have hsub : 2 ^ w - 2 ^ k = 0 := Nat.sub_eq_zero_of_le hpow
    have hmod : a % 2 ^ k = a := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)
    simp [hsub, hmod]
  · have hlt : k < w := Nat.lt_of_not_le hkw
    have hw_eq : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    have hm_eq : 2 ^ w - 2 ^ k = (2 ^ (w - k) - 1) <<< k := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one, ← hw_eq]
    have hrhs_eq : a - a % 2 ^ k = (a >>> k) <<< k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have hdm := Nat.div_add_mod a (2 ^ k)
      omega
    rw [hm_eq, hrhs_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hik : k ≤ i
    · simp only [hik, decide_true, Bool.true_and]
      rw [Nat.testBit_shiftRight, show k + (i - k) = i by omega, Nat.testBit_two_pow_sub_one]
      by_cases hiw : i - k < w - k
      · simp [hiw]
      · simp only [hiw, decide_false, Bool.and_false]
        have hwi : w ≤ i := by omega
        exact (Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hwi))).symm
    · simp [hik]

theorem bv_neg_two_pow_eq_not_sub_one (w k : Nat) :
    -(BitVec.ofNat w (2 ^ k)) = ~~~(BitVec.ofNat w (2 ^ k - 1)) := by
  have hk : BitVec.ofNat w (2 ^ k) = BitVec.ofNat w (2 ^ k - 1) + 1#w := by
    change BitVec.ofNat w (2 ^ k) = BitVec.ofNat w (2 ^ k - 1) + BitVec.ofNat w 1
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.two_pow_pos k)]
  have hnot : ∀ y : BitVec w, -(y + 1#w) = ~~~y := fun y => by
    have h1 : -~~~y = y + 1#w := by rw [BitVec.neg_eq_not_add, BitVec.not_not]
    rw [← h1, BitVec.neg_neg]
  rw [hk, hnot]

theorem nat_xor_one_cases (a : Nat) :
    (a % 2 = 0 ∧ a ^^^ 1 = a + 1) ∨ (a % 2 = 1 ∧ a ^^^ 1 = a - 1) := by
  have heven : ∀ q, (2 * q) ^^^ 1 = 2 * q + 1 := fun q => by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero, Nat.mul_mod_right]
    | succ i =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega,
        show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.xor_false]
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · left
    have hq : a = 2 * (a / 2) := by omega
    refine ⟨h0, ?_⟩
    conv => lhs; rw [hq]
    rw [heven]; omega
  · right
    have hq : a = 2 * (a / 2) + 1 := by omega
    refine ⟨h1, ?_⟩
    conv => lhs; rw [hq]
    rw [← heven (a / 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega

theorem nat_uint16_toNat_le (x : UInt16) : x.toNat ≤ 65535 :=
  Nat.le_sub_one_of_lt x.toBitVec.isLt

theorem nat_uint32_toNat_le (x : UInt32) : x.toNat ≤ 4294967295 :=
  Nat.le_sub_one_of_lt x.toBitVec.isLt

theorem nat_uint64_toNat_le (x : UInt64) : x.toNat ≤ 18446744073709551615 :=
  Nat.le_sub_one_of_lt x.toBitVec.isLt

theorem nat_uint8_lt_toNat {x y : UInt8} (h : x < y) : x.toNat < y.toNat :=
  UInt8.lt_iff_toNat_lt.mp h

theorem nat_uint8_le_toNat {x y : UInt8} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  UInt8.le_iff_toNat_le.mp h

theorem nat_uint16_lt_toNat {x y : UInt16} (h : x < y) : x.toNat < y.toNat :=
  UInt16.lt_iff_toNat_lt.mp h

theorem nat_uint16_le_toNat {x y : UInt16} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  UInt16.le_iff_toNat_le.mp h

theorem nat_uint32_lt_toNat {x y : UInt32} (h : x < y) : x.toNat < y.toNat :=
  UInt32.lt_iff_toNat_lt.mp h

theorem nat_uint32_le_toNat {x y : UInt32} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  UInt32.le_iff_toNat_le.mp h

theorem nat_uint64_lt_toNat {x y : UInt64} (h : x < y) : x.toNat < y.toNat :=
  UInt64.lt_iff_toNat_lt.mp h

theorem nat_uint64_le_toNat {x y : UInt64} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  UInt64.le_iff_toNat_le.mp h

theorem nat_uint8_ne_zero_ge_one {x : UInt8} (h : x ≠ 0) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (UInt8.toNat_inj.mp h0)

theorem nat_uint16_ne_zero_ge_one {x : UInt16} (h : x ≠ 0) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (UInt16.toNat_inj.mp h0)

theorem nat_uint32_ne_zero_ge_one {x : UInt32} (h : x ≠ 0) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (UInt32.toNat_inj.mp h0)

theorem nat_uint64_ne_zero_ge_one {x : UInt64} (h : x ≠ 0) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (UInt64.toNat_inj.mp h0)

end LeanQbe.T.FC.Wnf

end
