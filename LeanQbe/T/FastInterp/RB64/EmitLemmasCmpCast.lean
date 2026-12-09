/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Comparison, Select, Cast, and Prefetch Emission Soundness (`EmitLemmasCmpCast`)

Proves `emitCmpRI_sound`, `emitCmpRR_sound`, `emitCmp_sound`, and `emitOp_cast_sound`
covering `cmp` (all 10 predicates, `.bool` and `.bits n`), `select`, `zext`, `sext`, `trunc`,
`ofBool`, `bitcast`, and `prefetch`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Comparison Word Identities -/

private theorem u64_ite01_xor1 (b : Bool) :
    (if b then (1 : UInt64) else 0) ^^^ 1 = if !b then 1 else 0 := by
  cases b <;> decide

private theorem u64_lt_one_iff (x : UInt64) : (x < 1) ↔ x = 0 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_one, Nat.lt_one_iff]
  exact ⟨fun h => UInt64.toNat.inj (h.trans UInt64.toNat_zero.symm), fun h => by subst h; rfl⟩

private theorem u64_xor_lt_one_iff (x y : UInt64) : (x ^^^ y < 1) ↔ x = y := by
  rw [u64_lt_one_iff]
  constructor
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    have hb : x.toBitVec ^^^ y.toBitVec = 0#64 := by
      rw [← UInt64.toBitVec_xor, h]; rfl
    exact BitVec.xor_eq_zero_iff.mp hb
  · intro h; subst h; simp

private theorem u64_lt_add_one_iff {x y : UInt64} (hne : y ≠ RB64.mask64) :
    (x < y + 1) ↔ x ≤ y := by
  have hylt : y.toNat < 2 ^ 64 - 1 := by
    have hlt := y.toNat_lt_size
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [hsz] at hlt
    have hne' : y.toNat ≠ 2 ^ 64 - 1 := fun h => hne (UInt64.toNat.inj (h.trans (by decide)))
    omega
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one,
    Nat.mod_eq_of_lt (by omega : y.toNat + 1 < 2 ^ 64)]
  omega

private theorem sext64_toInt_range {w : Nat} (hw0 : 0 < w) (hw : w ≤ 64)
    {x : UInt64} (hx : x.toNat < 2 ^ w) :
    -(2 : Int) ^ (w - 1) ≤ (sext64 (UInt8.ofNat (64 - w)) x).toInt ∧
      (sext64 (UInt8.ofNat (64 - w)) x).toInt ≤ (2 : Int) ^ (w - 1) - 1 := by
  let bv : BitVec w := BitVec.ofNat w x.toNat
  have hbv : enc (.bits w) bv = x := by
    apply UInt64.toNat.inj
    rw [enc_bits_toNat hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have heq : (sext64 (UInt8.ofNat (64 - w)) x).toInt = bv.toInt := by
    rw [← hbv, sext64_eq_toInt64_sextWord hw0 hw bv, sextWord_64_toInt hw0 hw bv]
  rw [heq]
  have h1 : -(2 : Int) ^ (w - 1) ≤ bv.toInt := by
    have := BitVec.le_toInt bv
    simpa [show (2 : Int) ^ w / 2 = (2 : Int) ^ (w - 1) by
      conv =>
        lhs
        rw [show w = (w - 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
      exact Int.mul_ediv_cancel_left _ (by decide)] using this
  have h2 : bv.toInt < (2 : Int) ^ (w - 1) := BitVec.toInt_lt
  exact ⟨h1, by omega⟩

private theorem maxS_toInt {w : Nat} (hw0 : 0 < w) (hw : w ≤ 64) :
    ((((1 : UInt64) <<< (w - 1).toUInt64) - 1).toInt64).toInt = (2 : Int) ^ (w - 1) - 1 := by
  have hsh : ((1 : UInt64) <<< (w - 1).toUInt64).toNat = 2 ^ (w - 1) := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_one, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w - 1 < 64),
      Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : w - 1 < 64))]
  have hp : 1 ≤ 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have hle63 : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : (((1 : UInt64) <<< (w - 1).toUInt64) - 1).toNat = 2 ^ (w - 1) - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh, UInt64.toNat_one]; omega),
      hsh, UInt64.toNat_one]
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec, hsub]
  have hlt : 2 * (2 ^ (w - 1) - 1) < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte, Int.ofNat_sub hp, Int.natCast_pow]
  rfl

private theorem int64_add_one_toInt {x : UInt64} (hlt : x.toInt64.toInt < 2 ^ 63 - 1) :
    (x + 1).toInt64.toInt = x.toInt64.toInt + 1 := by
  rw [← Int64.toInt_toBitVec x.toInt64, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec] at hlt
  rw [← Int64.toInt_toBitVec (x + 1).toInt64, ← Int64.toInt_toBitVec x.toInt64,
    UInt64.toBitVec_toInt64, UInt64.toBitVec_toInt64,
    BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]
  have hx := x.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at hx
  by_cases hsign : 2 * x.toNat < 2 ^ 64
  · simp only [hsign, ↓reduceIte] at hlt ⊢
    have hx1 : (x + 1).toNat = x.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [hx1]
    have hsign1 : 2 * (x.toNat + 1) < 2 ^ 64 := by omega
    simp only [hsign1, ↓reduceIte]
    omega
  · simp only [hsign, ↓reduceIte] at hlt ⊢
    by_cases hmax : x.toNat = 2 ^ 64 - 1
    · have hx1 : (x + 1).toNat = 0 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, hmax]
      rw [hx1, hmax]; decide
    · have hx1 : (x + 1).toNat = x.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [hx1]
      have hsign1 : ¬ (2 * (x.toNat + 1) < 2 ^ 64) := by omega
      simp only [hsign1, ↓reduceIte]
      omega

private theorem int64_lt_add_one_iff {a b : UInt64} (hlt : b.toInt64.toInt < 2 ^ 63 - 1) :
    (a.toInt64 < (b + 1).toInt64) ↔ a.toInt64 ≤ b.toInt64 := by
  rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, int64_add_one_toInt hlt]
  omega

private theorem int64_ge_min (x : Int64) :
    ((0x8000000000000000 : UInt64).toInt64) ≤ x := by
  rw [Int64.le_iff_toInt_le,
    show ((0x8000000000000000 : UInt64).toInt64).toInt = -(2 : Int) ^ 63 by decide,
    ← Int64.toInt_toBitVec]
  have h := BitVec.le_toInt x.toBitVec
  simpa using h

private theorem evalCmp_ult_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .ult) sh x y = if x < y then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_ule_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .ule) sh x y = if x ≤ y then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_ugt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .ugt) sh x y = if y < x then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_uge_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .uge) sh x y = if y ≤ x then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_slt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .slt) sh x y = if sext64 sh x < sext64 sh y then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_sle_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sle) sh x y = if sext64 sh x ≤ sext64 sh y then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_sgt_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sgt) sh x y = if sext64 sh y < sext64 sh x then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

private theorem evalCmp_sge_eq (sh : UInt8) (x y : UInt64) :
    evalCmp (cmpCode .sge) sh x y = if sext64 sh y ≤ sext64 sh x then 1 else 0 := by
  simp [evalCmp, cmpCode, evalCmpBool]

/-! ## `emitCmpRI` & `emitCmpRR` Soundness -/

private theorem emitCmpRI_unsigned_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (huns : isSignedCmp o = false) (w : Nat) (sa : Slot) (x y : UInt64)
    (hsa : AVM.frameGet s.frame sa = x) (hsalt : sa.toNat < vs.length)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmpRI vs.length o w sa y))
    (hreq : vs.length + 2 ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRI vs.length o w sa y).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRI vs.length o w sa y).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRI] at hcode ⊢
  simp only [huns, Bool.not_false, ↓reduceIte] at hcode ⊢
  cases o with
  | eq =>
    have hev : evalCmp (cmpCode .eq) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
        if x == y then 1 else 0 := rfl
    rw [hev]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_sltiu (codeSliceAt_singleton_get hcode)
      have heq : (if x < 1 then (1 : UInt64) else 0) = if x == 0 then 1 else 0 := by
        by_cases hx : x = 0 <;> simp [hx]
      rw [hsa, heq] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x == 0 then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    · have hyf : (y == 0) = false := beq_false_of_ne hy0
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_xori hg0
      rw [hsa] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (x ^^^ y)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_sltiu (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = x ^^^ y :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if x ^^^ y < 1 then (1 : UInt64) else 0) = if x == y then 1 else 0 := by
        by_cases hxy : x = y <;> simp [hxy]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if x == y then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
  | ne =>
    have hev : evalCmp (cmpCode .ne) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
        if x != y then 1 else 0 := rfl
    rw [hev]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_sltiu hg0
      rw [hsa] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x < 1 then 1 else 0)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_xori (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = if x < 1 then 1 else 0 :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if x < 1 then (1 : UInt64) else 0) ^^^ 1 = if x != 0 then 1 else 0 := by
        by_cases hx : x = 0 <;> simp [hx]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if x != 0 then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
    · have hyf : (y == 0) = false := beq_false_of_ne hy0
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_movi hg0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) y
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_sne (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = y := frameGet_frameSet_self _ (by omega)
      have hsa1 : AVM.frameGet f1 sa = x := by rw [frameGet_frameSet_ne _ (by omega), hsa]
      rw [show s1.frame = f1 from rfl, hsa1, hd1] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if x != y then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
  | ult =>
    rw [evalCmp_ult_eq]
    have hs := step_of_codeAt_sltiu (codeSliceAt_singleton_get hcode)
    rw [hsa] at hs
    let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x < y then 1 else 0)
    exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
      fun k hk => frameSet_getElem?_ne _ (by omega),
      by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
          (s := UInt16.ofNat vs.length) _ (by omega)⟩
  | uge =>
    rw [evalCmp_uge_eq]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hge : (0 : UInt64) ≤ x := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_zero]; omega
      simp only [hge, ↓reduceIte]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    · have hyf : (y == 0) = false := beq_false_of_ne hy0
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_sltiu hg0
      rw [hsa] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x < y then 1 else 0)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_xori (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = if x < y then 1 else 0 :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if x < y then (1 : UInt64) else 0) ^^^ 1 = if y ≤ x then 1 else 0 := by
        by_cases hlt : x < y
        · have hnge : ¬ (y ≤ x) := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hnge]
        · have hge : y ≤ x := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hge]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if y ≤ x then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
  | ule =>
    rw [evalCmp_ule_eq]
    by_cases hym : y = RB64.mask64
    · subst hym
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hle : x ≤ RB64.mask64 := by
        rw [UInt64.le_iff_toNat_le, show RB64.mask64.toNat = 2 ^ 64 - 1 by decide]
        have hx := x.toNat_lt_size; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      simp only [hle, ↓reduceIte]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    · have hyf : (y == RB64.mask64) = false := beq_false_of_ne hym
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_sltiu (codeSliceAt_singleton_get hcode)
      rw [hsa] at hs
      simp only [u64_lt_add_one_iff hym] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x ≤ y then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
  | ugt =>
    rw [evalCmp_ugt_eq]
    by_cases hym : y = RB64.mask64
    · subst hym
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      have hnlt : ¬ (RB64.mask64 < x) := by
        rw [UInt64.lt_iff_toNat_lt, show RB64.mask64.toNat = 2 ^ 64 - 1 by decide]
        have hx := x.toNat_lt_size; have hsz : UInt64.size = 2 ^ 64 := rfl; omega
      simp only [hnlt, ↓reduceIte]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    · have hyf : (y == RB64.mask64) = false := beq_false_of_ne hym
      simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_sltiu hg0
      rw [hsa] at hs0
      simp only [u64_lt_add_one_iff hym] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x ≤ y then 1 else 0)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_xori (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = if x ≤ y then 1 else 0 :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if x ≤ y then (1 : UInt64) else 0) ^^^ 1 = if y < x then 1 else 0 := by
        by_cases hle : x ≤ y
        · have hnlt : ¬ (y < x) := by
            rw [UInt64.le_iff_toNat_le] at hle; rw [UInt64.lt_iff_toNat_lt]; omega
          simp [hle, hnlt]
        · have hlt : y < x := by
            rw [UInt64.le_iff_toNat_le] at hle; rw [UInt64.lt_iff_toNat_lt]; omega
          simp [hle, hlt]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if y < x then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
  | slt | sle | sgt | sge => simp [isSignedCmp] at huns

private theorem emitCmpRI_signed_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (hsig : isSignedCmp o = true) (w : Nat) (hw : w ≤ 64)
    (sa : Slot) (x y : UInt64)
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w)
    (hsa : AVM.frameGet s.frame sa = x)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmpRI vs.length o w sa y))
    (hreq : vs.length + 2 ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRI vs.length o w sa y).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRI vs.length o w sa y).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRI] at hcode ⊢
  simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    have hx0 : x = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hx; omega)
    have hy0 : y = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hy; omega)
    subst hx0; subst hy0
    cases o with
    | slt =>
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      rw [show evalCmp (cmpCode .slt) 0 0 0 = 0 by decide]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) 0 (by omega)⟩
    | sgt =>
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      rw [show evalCmp (cmpCode .sgt) 0 0 0 = 0 by decide]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) 0 (by omega)⟩
    | sle =>
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      rw [show evalCmp (cmpCode .sle) 0 0 0 = 1 by decide]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) 1 (by omega)⟩
    | sge =>
      have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
      rw [show evalCmp (cmpCode .sge) 0 0 0 = 1 by decide]
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) 1 (by omega)⟩
    | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig
  · have hpos : 0 < w := Nat.pos_of_ne_zero hw0
    have hne0 : (w == 0) = false := beq_false_of_ne hw0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    let sh := UInt8.ofNat (64 - w)
    let simm := (sext64 sh y).toUInt64
    let maxS : UInt64 := ((1 : UInt64) <<< (w - 1).toUInt64) - 1
    let sx := sext64 sh x
    let sy := sext64 sh y
    have hsx_rng := sext64_toInt_range hpos hw hx
    have hsy_rng := sext64_toInt_range hpos hw hy
    have hmax_int := maxS_toInt hpos hw
    have hsimm_int : simm.toInt64 = sy := rfl
    have hpow_le : (2 : Int) ^ (w - 1) ≤ (2 : Int) ^ 63 := by
      have hnat : (2 : Nat) ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    have hrunSext : ∀ (tail : List RB64.Instr),
        RB64.CodeSliceAt R.code s.pc ((QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1 ++
          tail) →
        ∃ f1,
          RB64.ReachIn R (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length s
            { s with
              pc := s.pc + (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length
              frame := f1 } ∧
          f1.length = info.numSlots.toNat ∧
          (∀ k, k < vs.length → f1[k]? = s.frame[k]?) ∧
          AVM.frameGet f1 (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).2 = sx.toUInt64 ∧
          RB64.CodeSliceAt R.code
            (s.pc + (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length) tail := by
      intro tail hc
      rcases reachIn_emitSextFixed (UInt16.ofNat vs.length) sa w hpos hw (by omega)
          (codeSliceAt_append_left hc) with ⟨f1, hr1, hflen1, hpres1, hget1, _⟩
      rw [hsa] at hget1
      exact ⟨f1, hr1, by omega, fun k hk => hpres1 k (by omega), hget1,
        codeSliceAt_append_right hc⟩
    cases o with
    | slt =>
      rcases hrunSext _ hcode with ⟨f1, hr1, hflen1, hpres1, hget1, htail⟩
      let s1 : AVM.State :=
        { s with pc := s.pc + (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length
                 frame := f1 }
      have hs1 := step_of_codeAt_slti (s := s1) (codeSliceAt_singleton_get htail)
      rw [show s1.frame = f1 from rfl, hget1] at hs1
      have hres : (if sx.toUInt64.toInt64 < simm.toInt64 then (1 : UInt64) else 0) =
          evalCmp (cmpCode .slt) sh x y := (evalCmp_slt_eq sh x y).symm
      rw [hres] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (evalCmp (cmpCode .slt) sh x y)
      rw [List.length_append, List.length_singleton]
      exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1),
        by rw [frameSet_length, hflen1],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    | sge =>
      by_cases hmin : (((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == 0x8000000000000000)
        && w == 64) = true
      · simp only [hmin, ↓reduceIte] at hcode ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at hmin
        have hsy_min : sy = (0x8000000000000000 : UInt64).toInt64 := by
          rw [← hsimm_int]; exact congrArg UInt64.toInt64 hmin.1
        have hge : sy ≤ sx := by rw [hsy_min]; exact int64_ge_min sx
        have hev : evalCmp (cmpCode .sge) sh x y = 1 := by
          rw [evalCmp_sge_eq]; dsimp only [sx, sy] at hge; simp [hge]
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [← hev] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (evalCmp (cmpCode .sge) sh x y)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) _ (by omega)⟩
      · have hminf : (((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == 0x8000000000000000)
        && w == 64) = false :=
          Bool.eq_false_iff.mpr hmin
        simp only [hminf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        rcases hrunSext _ hcode with ⟨f1, hr1, hflen1, hpres1, hget1, htail⟩
        rcases codeSliceAt_cons.mp htail with ⟨hg1, hrest⟩
        let pLen := (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length
        let s1 : AVM.State := { s with pc := s.pc + pLen, frame := f1 }
        have hs1 := step_of_codeAt_slti (s := s1) hg1
        rw [show s1.frame = f1 from rfl, hget1] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if sx < sy then 1 else 0)
        let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
        have hs2 := step_of_codeAt_xori (s := s2)
          (by simpa only [s2, s1, Nat.add_assoc] using codeSliceAt_singleton_get hrest)
        have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = if sx < sy then 1 else 0 :=
          frameGet_frameSet_self _ (by omega)
        have heq : (if sx < sy then (1 : UInt64) else 0) ^^^ 1 =
            evalCmp (cmpCode .sge) sh x y := by
          rw [evalCmp_sge_eq]
          change (if sext64 sh x < sext64 sh y then (1 : UInt64) else 0) ^^^ 1 = _
          by_cases hlt : sext64 sh x < sext64 sh y
          · have hnge : ¬ (sext64 sh y ≤ sext64 sh x) := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hnge]
          · have hge : sext64 sh y ≤ sext64 sh x := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hge]
        rw [show s2.frame = f2 from rfl, hd2, heq] at hs2
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (evalCmp (cmpCode .sge) sh x y)
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using
            reachIn_trans hr1 (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)),
          by rw [frameSet_length, frameSet_length, hflen1],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)),
          by simpa only [hdu] using frameSet_getElem?_self (f := f2)
              (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hflen1]; omega)⟩
    | sle =>
      by_cases hmx : (sext64 (UInt8.ofNat (64 - w)) y).toUInt64 = ((1 : UInt64) <<< (w -
        1).toUInt64) - 1
      · have hmxt : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == ((1 : UInt64) <<< (w -
        1).toUInt64) - 1) = true :=
          beq_iff_eq.mpr hmx
        simp only [hmxt, ↓reduceIte] at hcode ⊢
        have hle : sx ≤ sy := by
          rw [Int64.le_iff_toInt_le, ← hsimm_int]; dsimp only [simm]; rw [hmx, hmax_int];
            exact hsx_rng.2
        have hev : evalCmp (cmpCode .sle) sh x y = 1 := by
          rw [evalCmp_sle_eq]; dsimp only [sx, sy] at hle; simp [hle]
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [← hev] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (evalCmp (cmpCode .sle) sh x y)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) _ (by omega)⟩
      · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == ((1 : UInt64) <<< (w -
        1).toUInt64) - 1) = false :=
          beq_false_of_ne hmx
        simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hsy_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
          have hne_int : simm.toInt64.toInt ≠ maxS.toInt64.toInt := fun h =>
            hmx (UInt64.eq_of_toBitVec_eq (by
              have := Int64.toInt.inj h
              rw [← UInt64.toBitVec_toInt64, ← UInt64.toBitVec_toInt64]
              exact congrArg Int64.toBitVec this))
          rw [hmax_int] at hne_int
          change sy.toInt < 2 ^ 63 - 1
          change sy.toInt ≠ (2 : Int) ^ (w - 1) - 1 at hne_int
          have hsy2 : sy.toInt ≤ (2 : Int) ^ (w - 1) - 1 := hsy_rng.2
          omega
        rcases hrunSext _ hcode with ⟨f1, hr1, hflen1, hpres1, hget1, htail⟩
        let s1 : AVM.State :=
          { s with pc := s.pc + (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length
                   frame := f1 }
        have hs1 := step_of_codeAt_slti (s := s1) (codeSliceAt_singleton_get htail)
        dsimp only [simm, sh] at hsy_lt
        rw [show s1.frame = f1 from rfl, hget1] at hs1
        simp only [int64_lt_add_one_iff hsy_lt] at hs1
        have hres : (if sx.toUInt64.toInt64 ≤ simm.toInt64 then (1 : UInt64) else 0) =
            evalCmp (cmpCode .sle) sh x y := (evalCmp_sle_eq sh x y).symm
        rw [hres] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (evalCmp (cmpCode .sle) sh x y)
        rw [List.length_append, List.length_singleton]
        exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1),
          by rw [frameSet_length, hflen1],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk),
          by simpa only [hdu] using frameSet_getElem?_self (f := f1)
              (s := UInt16.ofNat vs.length) _ (by omega)⟩
    | sgt =>
      by_cases hmx : (sext64 (UInt8.ofNat (64 - w)) y).toUInt64 = ((1 : UInt64) <<< (w -
        1).toUInt64) - 1
      · have hmxt : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == ((1 : UInt64) <<< (w -
        1).toUInt64) - 1) = true :=
          beq_iff_eq.mpr hmx
        simp only [hmxt, ↓reduceIte] at hcode ⊢
        have hnlt : ¬ (sy < sx) := by
          rw [Int64.lt_iff_toInt_lt, ← hsimm_int]; dsimp only [simm]; rw [hmx, hmax_int]
          have hsx2 : sx.toInt ≤ (2 : Int) ^ (w - 1) - 1 := hsx_rng.2
          omega
        have hev : evalCmp (cmpCode .sgt) sh x y = 0 := by
          rw [evalCmp_sgt_eq]; dsimp only [sx, sy] at hnlt; simp [hnlt]
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [← hev] at hs
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (evalCmp (cmpCode .sgt) sh x y)
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) _ (by omega)⟩
      · have hmxf : ((sext64 (UInt8.ofNat (64 - w)) y).toUInt64 == ((1 : UInt64) <<< (w -
        1).toUInt64) - 1) = false :=
          beq_false_of_ne hmx
        simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hsy_lt : simm.toInt64.toInt < 2 ^ 63 - 1 := by
          have hne_int : simm.toInt64.toInt ≠ maxS.toInt64.toInt := fun h =>
            hmx (UInt64.eq_of_toBitVec_eq (by
              have := Int64.toInt.inj h
              rw [← UInt64.toBitVec_toInt64, ← UInt64.toBitVec_toInt64]
              exact congrArg Int64.toBitVec this))
          rw [hmax_int] at hne_int
          change sy.toInt < 2 ^ 63 - 1
          change sy.toInt ≠ (2 : Int) ^ (w - 1) - 1 at hne_int
          have hsy2 : sy.toInt ≤ (2 : Int) ^ (w - 1) - 1 := hsy_rng.2
          omega
        rcases hrunSext _ hcode with ⟨f1, hr1, hflen1, hpres1, hget1, htail⟩
        rcases codeSliceAt_cons.mp htail with ⟨hg1, hrest⟩
        let pLen := (QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w).1.length
        let s1 : AVM.State := { s with pc := s.pc + pLen, frame := f1 }
        have hs1 := step_of_codeAt_slti (s := s1) hg1
        dsimp only [simm, sh] at hsy_lt
        rw [show s1.frame = f1 from rfl, hget1] at hs1
        simp only [int64_lt_add_one_iff hsy_lt] at hs1
        let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if sx ≤ sy then 1 else 0)
        let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
        have hs2 := step_of_codeAt_xori (s := s2)
          (by simpa only [s2, s1, Nat.add_assoc] using codeSliceAt_singleton_get hrest)
        have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = if sx ≤ sy then 1 else 0 :=
          frameGet_frameSet_self _ (by omega)
        have heq : (if sx ≤ sy then (1 : UInt64) else 0) ^^^ 1 =
            evalCmp (cmpCode .sgt) sh x y := by
          rw [evalCmp_sgt_eq]
          change (if sext64 sh x ≤ sext64 sh y then (1 : UInt64) else 0) ^^^ 1 = _
          by_cases hle : sext64 sh x ≤ sext64 sh y
          · have hnlt : ¬ (sext64 sh y < sext64 sh x) := by
              rw [Int64.le_iff_toInt_le] at hle; rw [Int64.lt_iff_toInt_lt]; omega
            simp [hle, hnlt]
          · have hlt : sext64 sh y < sext64 sh x := by
              rw [Int64.le_iff_toInt_le] at hle; rw [Int64.lt_iff_toInt_lt]; omega
            simp [hle, hlt]
        rw [show s2.frame = f2 from rfl, hd2, heq] at hs2
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (evalCmp (cmpCode .sgt) sh x y)
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using
            reachIn_trans hr1 (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)),
          by rw [frameSet_length, frameSet_length, hflen1],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans (hpres1 k hk)),
          by simpa only [hdu] using frameSet_getElem?_self (f := f2)
              (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hflen1]; omega)⟩
    | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig

private theorem emitCmpRR_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (w : Nat) (hw : w ≤ 64) (sa sb : Slot) (x y : UInt64)
    (hx : x.toNat < 2 ^ w) (hy : y.toNat < 2 ^ w)
    (hsa : AVM.frameGet s.frame sa = x) (hsb : AVM.frameGet s.frame sb = y)
    (hsalt : sa.toNat < vs.length) (hsblt : sb.toNat < vs.length)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitCmpRR vs.length info.privBase.toNat o w sa sb))
    (hreq : vs.length + 2 ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmpRR vs.length info.privBase.toNat o w sa sb).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmpRR vs.length info.privBase.toNat o w sa sb).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) ∧
      frame'[vs.length]? = some (evalCmp (cmpCode o) sh x y) := by
  have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  dsimp only [QbeToRB64.emitCmpRR] at hcode ⊢
  cases hsig : isSignedCmp o
  · rw [hsig] at hcode
    simp only [Bool.not_false, ↓reduceIte] at hcode ⊢
    cases o with
    | eq =>
      have hev : evalCmp (cmpCode .eq) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
          if x == y then 1 else 0 := rfl
      rw [hev]
      have hs := step_of_codeAt_seq (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x == y then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) (if x == y then 1 else 0) (by omega)⟩
    | ne =>
      have hev : evalCmp (cmpCode .ne) (if w == 0 then 0 else UInt8.ofNat (64 - w)) x y =
          if x != y then 1 else 0 := rfl
      rw [hev]
      have hs := step_of_codeAt_sne (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x != y then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) (if x != y then 1 else 0) (by omega)⟩
    | ult =>
      rw [evalCmp_ult_eq]
      have hs := step_of_codeAt_sltu (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x < y then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    | ugt =>
      rw [evalCmp_ugt_eq]
      have hs := step_of_codeAt_sltu (codeSliceAt_singleton_get hcode)
      rw [hsa, hsb] at hs
      let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if y < x then 1 else 0)
      exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
        fun k hk => frameSet_getElem?_ne _ (by omega),
        by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
            (s := UInt16.ofNat vs.length) _ (by omega)⟩
    | uge =>
      rw [evalCmp_uge_eq]
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_sltu hg0
      rw [hsa, hsb] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if x < y then 1 else 0)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_xori (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = if x < y then 1 else 0 :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if x < y then (1 : UInt64) else 0) ^^^ 1 = if y ≤ x then 1 else 0 := by
        by_cases hlt : x < y
        · have hnge : ¬ (y ≤ x) := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hnge]
        · have hge : y ≤ x := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hge]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if y ≤ x then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
    | ule =>
      rw [evalCmp_ule_eq]
      rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
      have hs0 := step_of_codeAt_sltu hg0
      rw [hsa, hsb] at hs0
      let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (if y < x then 1 else 0)
      let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
      have hs1 := step_of_codeAt_xori (s := s1) (codeSliceAt_singleton_get hrest)
      have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = if y < x then 1 else 0 :=
        frameGet_frameSet_self _ (by omega)
      have heq : (if y < x then (1 : UInt64) else 0) ^^^ 1 = if x ≤ y then 1 else 0 := by
        by_cases hlt : y < x
        · have hnle : ¬ (x ≤ y) := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hnle]
        · have hle : x ≤ y := by
            rw [UInt64.lt_iff_toNat_lt] at hlt; rw [UInt64.le_iff_toNat_le]; omega
          simp [hlt, hle]
      rw [show s1.frame = f1 from rfl, hd1, heq] at hs1
      let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (if x ≤ y then 1 else 0)
      exact ⟨f2, by simpa only [s1, List.length_cons, List.length_nil, Nat.add_assoc] using
          reachIn_trans (reachIn_step hs0) (reachIn_step hs1),
        by rw [frameSet_length, frameSet_length, hlen],
        fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (frameSet_getElem?_ne _ (by omega)),
        by simpa only [hdu] using frameSet_getElem?_self (f := f1)
            (s := UInt16.ofNat vs.length) _ (by rw [frameSet_length, hlen]; omega)⟩
    | slt | sle | sgt | sge => simp [isSignedCmp] at hsig
  · rw [hsig] at hcode
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    by_cases hw0 : w = 0
    · subst hw0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hx0 : x = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hx; omega)
      have hy0 : y = 0 := UInt64.toNat.inj (by rw [UInt64.toNat_zero]; simp at hy; omega)
      subst hx0; subst hy0
      cases o with
      | slt =>
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [show evalCmp (cmpCode .slt) 0 0 0 = 0 by decide]
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) 0 (by omega)⟩
      | sgt =>
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [show evalCmp (cmpCode .sgt) 0 0 0 = 0 by decide]
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) 0 (by omega)⟩
      | sle =>
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [show evalCmp (cmpCode .sle) 0 0 0 = 1 by decide]
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) 1 (by omega)⟩
      | sge =>
        have hs := step_of_codeAt_movi (codeSliceAt_singleton_get hcode)
        rw [show evalCmp (cmpCode .sge) 0 0 0 = 1 by decide]
        let f' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 1
        exact ⟨f', reachIn_step hs, by rw [frameSet_length, hlen],
          fun k hk => frameSet_getElem?_ne _ (by omega),
          by simpa only [hdu] using frameSet_getElem?_self (f := s.frame)
              (s := UInt16.ofNat vs.length) 1 (by omega)⟩
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig
    · have hpos : 0 < w := Nat.pos_of_ne_zero hw0
      have hne0 : (w == 0) = false := beq_false_of_ne hw0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      let t1 : Slot :=
        if w == 8 || w == 16 || w == 32 then UInt16.ofNat info.privBase.toNat
        else UInt16.ofNat (vs.length + 1)
      have ht1_gt : vs.length < t1.toNat ∧ t1.toNat < info.numSlots.toNat := by
        dsimp only [t1]
        split
        · rw [u16_toNat_ofNat_lt (by omega)]; omega
        · rw [u16_toNat_ofNat_lt (by omega)]; omega
      let p1 := QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) sa w
      let p2 := QbeToRB64.emitSextFixed t1 sb w
      have hc12 := codeSliceAt_append_left hcode
      have hcBody := codeSliceAt_append_right hcode
      rw [List.length_append] at hcBody
      have hc1 := codeSliceAt_append_left hc12
      have hc2 := codeSliceAt_append_right hc12
      rcases reachIn_emitSextFixed (UInt16.ofNat vs.length) sa w hpos hw (by omega) hc1 with
        ⟨f1, hr1, hflen1, hpres1, hga1, hta1⟩
      rw [hsa] at hga1
      let s1 : AVM.State := { s with pc := s.pc + p1.1.length, frame := f1 }
      rcases reachIn_emitSextFixed (s := s1) t1 sb w hpos hw
          (by rw [show s1.frame = f1 from rfl, hflen1, hlen]; exact ht1_gt.2) hc2 with
        ⟨f2, hr2, hflen2, hpres2, hgb2, _⟩
      have hsb1 : AVM.frameGet f1 sb = y := by
        simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres1 sb.toNat (by omega)]
        simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hsb
      rw [show s1.frame = f1 from rfl, hsb1] at hgb2
      have hta_ne_t1 : p1.2.toNat ≠ t1.toNat := by
        by_cases h64 : w = 64
        · subst h64; dsimp only [p1, QbeToRB64.emitSextFixed]; simp; omega
        · rw [(hta1 h64).1]; omega
      have hga2 : AVM.frameGet f2 p1.2 = (sext64 (UInt8.ofNat (64 - w)) x).toUInt64 := by
        simp only [AVM.frameGet, List.getD_eq_getElem?_getD, hpres2 p1.2.toNat hta_ne_t1]
        simpa only [AVM.frameGet, List.getD_eq_getElem?_getD] using hga1
      have hr12 : RB64.ReachIn R (p1.1.length + p2.1.length) s
          { s with pc := s.pc + (p1.1.length + p2.1.length), frame := f2 } := by
        simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 hr2
      have hpres12 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
        (hpres2 k (by omega)).trans (hpres1 k (by omega))
      let s2 : AVM.State := { s with pc := s.pc + (p1.1.length + p2.1.length), frame := f2 }
      have hrt : ∀ z : Int64, z.toUInt64.toInt64 = z := fun _ => rfl
      cases o with
      | slt =>
        rw [evalCmp_slt_eq]
        have hs := step_of_codeAt_slt (s := s2) (codeSliceAt_singleton_get hcBody)
        rw [show s2.frame = f2 from rfl, hga2, hgb2, hrt, hrt] at hs
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length)
          (if sext64 (UInt8.ofNat (64 - w)) x < sext64 (UInt8.ofNat (64 - w)) y then 1 else 0)
        simp only [List.length_append, List.length_singleton]
        exact ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk),
          by simpa only [hdu] using frameSet_getElem?_self (f := f2)
              (s := UInt16.ofNat vs.length) _ (by rw [hflen2, hflen1, hlen]; omega)⟩
      | sgt =>
        rw [evalCmp_sgt_eq]
        have hs := step_of_codeAt_slt (s := s2) (codeSliceAt_singleton_get hcBody)
        rw [show s2.frame = f2 from rfl, hga2, hgb2, hrt, hrt] at hs
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length)
          (if sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x then 1 else 0)
        simp only [List.length_append, List.length_singleton]
        exact ⟨f3, by simpa only [s2, Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs),
          by rw [frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk),
          by simpa only [hdu] using frameSet_getElem?_self (f := f2)
              (s := UInt16.ofNat vs.length) _ (by rw [hflen2, hflen1, hlen]; omega)⟩
      | sge =>
        rcases codeSliceAt_cons.mp hcBody with ⟨hg1, hrest⟩
        have hs1 := step_of_codeAt_slt (s := s2) hg1
        rw [show s2.frame = f2 from rfl, hga2, hgb2, hrt, hrt] at hs1
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length)
          (if sext64 (UInt8.ofNat (64 - w)) x < sext64 (UInt8.ofNat (64 - w)) y then 1 else 0)
        let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
        have hs2 := step_of_codeAt_xori (s := s3)
          (by simpa only [s3, s2, Nat.add_assoc] using codeSliceAt_singleton_get hrest)
        have hd3 : AVM.frameGet f3 (UInt16.ofNat vs.length) =
            if sext64 (UInt8.ofNat (64 - w)) x < sext64 (UInt8.ofNat (64 - w)) y then 1 else 0 :=
          frameGet_frameSet_self _ (by rw [hflen2, hflen1, hlen]; omega)
        have heq : (if sext64 (UInt8.ofNat (64 - w)) x < sext64 (UInt8.ofNat (64 - w)) y
              then (1 : UInt64) else 0) ^^^ 1 =
            evalCmp (cmpCode .sge) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_sge_eq]
          by_cases hlt : sext64 (UInt8.ofNat (64 - w)) x < sext64 (UInt8.ofNat (64 - w)) y
          · have hnge : ¬ (sext64 (UInt8.ofNat (64 - w)) y ≤ sext64 (UInt8.ofNat (64 - w)) x) := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hnge]
          · have hge : sext64 (UInt8.ofNat (64 - w)) y ≤ sext64 (UInt8.ofNat (64 - w)) x := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hge]
        rw [show s3.frame = f3 from rfl, hd3, heq] at hs2
        let f4 := AVM.frameSet f3 (UInt16.ofNat vs.length)
          (evalCmp (cmpCode .sge) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨f4, by simpa only [s3, s2, Nat.add_assoc] using
            reachIn_trans hr12 (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)),
          by rw [frameSet_length, frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk)),
          by simpa only [hdu] using frameSet_getElem?_self (f := f3)
              (s := UInt16.ofNat vs.length) _
              (by rw [frameSet_length, hflen2, hflen1, hlen]; omega)⟩
      | sle =>
        rcases codeSliceAt_cons.mp hcBody with ⟨hg1, hrest⟩
        have hs1 := step_of_codeAt_slt (s := s2) hg1
        rw [show s2.frame = f2 from rfl, hga2, hgb2, hrt, hrt] at hs1
        let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length)
          (if sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x then 1 else 0)
        let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
        have hs2 := step_of_codeAt_xori (s := s3)
          (by simpa only [s3, s2, Nat.add_assoc] using codeSliceAt_singleton_get hrest)
        have hd3 : AVM.frameGet f3 (UInt16.ofNat vs.length) =
            if sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x then 1 else 0 :=
          frameGet_frameSet_self _ (by rw [hflen2, hflen1, hlen]; omega)
        have heq : (if sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x
              then (1 : UInt64) else 0) ^^^ 1 =
            evalCmp (cmpCode .sle) (UInt8.ofNat (64 - w)) x y := by
          rw [evalCmp_sle_eq]
          by_cases hlt : sext64 (UInt8.ofNat (64 - w)) y < sext64 (UInt8.ofNat (64 - w)) x
          · have hnle : ¬ (sext64 (UInt8.ofNat (64 - w)) x ≤ sext64 (UInt8.ofNat (64 - w)) y) := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hnle]
          · have hle : sext64 (UInt8.ofNat (64 - w)) x ≤ sext64 (UInt8.ofNat (64 - w)) y := by
              rw [Int64.lt_iff_toInt_lt] at hlt; rw [Int64.le_iff_toInt_le]; omega
            simp [hlt, hle]
        rw [show s3.frame = f3 from rfl, hd3, heq] at hs2
        let f4 := AVM.frameSet f3 (UInt16.ofNat vs.length)
          (evalCmp (cmpCode .sle) (UInt8.ofNat (64 - w)) x y)
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact ⟨f4, by simpa only [s3, s2, Nat.add_assoc] using
            reachIn_trans hr12 (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)),
          by rw [frameSet_length, frameSet_length, hflen2, hflen1, hlen],
          fun k hk => (frameSet_getElem?_ne _ (by omega)).trans
            ((frameSet_getElem?_ne _ (by omega)).trans (hpres12 k hk)),
          by simpa only [hdu] using frameSet_getElem?_self (f := f3)
              (s := UInt16.ofNat vs.length) _
              (by rw [frameSet_length, hflen2, hflen1, hlen]; omega)⟩
      | eq | ne | ult | ule | ugt | uge => simp [isSignedCmp] at hsig

/-! ## `emitCmp_sound` and `emitOp_cast_sound` -/

private theorem emitCmp_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) (w : Nat) (hw : w ≤ 64) {t dst : Ty}
    (a b : Arg K t) (va vb : Val t) (vr : Val dst)
    (hx : (encVal va).toNat < 2 ^ w) (hy : (encVal vb).toNat < 2 ^ w)
    (hf1 : evalCmp (cmpCode o) (if w == 0 then 0 else UInt8.ofNat (64 - w))
        (encVal va) (encVal vb) = encVal vr)
    (hf2 : evalCmp (cmpCode o.swap) (if w == 0 then 0 else UInt8.ofNat (64 - w))
        (encVal vb) (encVal va) = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitCmp vs.length info.privBase.toNat o w a b))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 2 ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitCmp vs.length info.privBase.toNat o w a b).length s
        { s with
          pc := s.pc + (QbeToRB64.emitCmp vs.length info.privBase.toNat o w a b).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.privBase.toNat ∧
      EnvRel (pushTup (as := [dst]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only [QbeToRB64.emitCmp] at hcode ⊢
  cases a with
  | var i =>
    have hla := envRel_lookupV hrel (by omega) ha
    have hilt := (envRel_evalArg hrel (by omega) ha).2
    cases b with
    | imm c =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      cases hsig : isSignedCmp o
      · rcases emitCmpRI_unsigned_sound hpriv h65 s vs o hsig w (slotOf vs.length i)
            (encVal va) (encVal c) hla hilt hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf1] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
      · rcases emitCmpRI_signed_sound hpriv h65 s vs o hsig w hw (slotOf vs.length i)
            (encVal va) (encVal c) hx hy hla hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf1] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      have hjlt := (envRel_evalArg hrel (by omega) hb).2
      rcases emitCmpRR_sound hpriv h65 s vs o w hw (slotOf vs.length i) (slotOf vs.length j)
          (encVal va) (encVal vb) hx hy hla hlb hilt hjlt hcode hreq hlen with
        ⟨f, hr, hflen, hpres, hv⟩
      rw [hf1] at hv
      exact ⟨f, hr, hflen, by omega, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
        hpres⟩
  | imm c1 =>
    dsimp only [evalArg] at ha; injection ha with ha; subst ha
    cases b with
    | var j =>
      have hlb := envRel_lookupV hrel (by omega) hb
      have hjlt := (envRel_evalArg hrel (by omega) hb).2
      cases hsig : isSignedCmp o.swap
      · rcases emitCmpRI_unsigned_sound hpriv h65 s vs o.swap hsig w (slotOf vs.length j)
            (encVal vb) (encVal c1) hlb hjlt hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf2] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
      · rcases emitCmpRI_signed_sound hpriv h65 s vs o.swap hsig w hw (slotOf vs.length j)
            (encVal vb) (encVal c1) hy hx hlb hcode hreq hlen with ⟨f, hr, hflen, hpres, hv⟩
        rw [hf2] at hv
        exact ⟨f, hr, hflen, by omega,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
    | imm c2 =>
      dsimp only [evalArg] at hb; injection hb with hb; subst hb
      exact reachIn_emitMovi h65 s vs vr _ hf1 hcode hrel (by omega) hpriv hlen

theorem emitOp_cast_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .cmp _ _ _ _ | .select _ | .zext _ _ | .sext _ _
      | .trunc _ _ | .ofBool _ | .bitcast _ _ _ | .prefetch _ => True
      | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opRB64Supported_eq c ▸ hsup) xs r hceval
  cases c with
  | cmp o t dst hdst =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_cmp] at hreq
    cases t with
    | bool =>
      have hf1 : evalCmp (cmpCode o) (if (1 : Nat) == 0 then 0 else UInt8.ofNat (64 - 1))
          (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
        simpa using (evalCmp_eq_cmpWord_bool o va vb).trans hsim.1
      have hf2 : evalCmp (cmpCode o.swap) (if (1 : Nat) == 0 then 0 else UInt8.ofNat (64 - 1))
          (encVal vb) (encVal va) = encVal vr := by
        have hsw := cmpWord_swap_eq o hsup va vb
        dsimp only [Ty.wordWidth] at hsw
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
        simpa using (evalCmp_eq_cmpWord_bool o.swap vb va).trans (hsw.trans hsim.1)
      have hx : (encVal (t := .bool) va).toNat < 2 ^ 1 := by cases va <;> decide
      have hy : (encVal (t := .bool) vb).toNat < 2 ^ 1 := by cases vb <;> decide
      exact emitCmp_sound hpriv h65 s vs o 1 (by decide) a b va vb vr hx hy hf1 hf2
        hcode hrel hreq hlen ha hb
    | bits n =>
      have hsw := cmpWord_swap_eq o hsup va vb
      dsimp only [Ty.wordWidth] at hsw
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hf1 : evalCmp (cmpCode o) (if n == 0 then 0 else UInt8.ofNat (64 - n))
          (encVal va) (encVal vb) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bits o hsup va vb]
        exact hsim.1
      have hf2 : evalCmp (cmpCode o.swap) (if n == 0 then 0 else UInt8.ofNat (64 - n))
          (encVal vb) (encVal va) = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, evalCmp_eq_cmpWord_bits o.swap hsup vb va,
          hsw]
        exact hsim.1
      have hx : (encVal (t := .bits n) va).toNat < 2 ^ n := by
        rw [encVal_bits_toNat hsup]; exact va.isLt
      have hy : (encVal (t := .bits n) vb).toNat < 2 ^ n := by
        rw [encVal_bits_toNat hsup]; exact vb.isLt
      exact emitCmp_sound hpriv h65 s vs o n hsup a b va vb vr hx hy hf1 hf2
        hcode hrel hreq hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | select t =>
    clear hc
    rcases args with ⟨cond, a, b, ⟨⟩⟩; rcases xs with ⟨vc, va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_three hxs with ⟨hc0, ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_select] at hreq
    have hf : (if encVal vc != 0 then encVal va else encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    cases t with
    | bool | bits _ =>
      exact reachIn_emitTern h65 s vs cond a b vc va vb vr .select
        (fun st _ _ _ _ hg hg0 hg1 hg2 => by
          have hs := step_of_codeAt_select hg; rw [hg0, hg1, hg2, hf] at hs; exact hs)
        hcode hrel hreq hpriv hlen hc0 ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | zext m n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2] at hsim
    split at hsim <;> try cases hsim
    rename_i hmn
    have hmn' : m ≤ n := of_decide_eq_true hmn
    simp only [Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_zext] at hreq
    let code : List RB64.Instr := if m ≤ n then QbeToRB64.emitMoveArg vs.length a else [.trap]
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    simp only [hmn', ↓reduceIte] at hcode ⊢
    have hval : encVal vr = encVal va := by rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
  | sext m n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2] at hsim
    split at hsim <;> try cases hsim
    rename_i hmn
    have hmn' : m ≤ n := of_decide_eq_true hmn
    simp only [Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_sext] at hreq
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if !(m ≤ n) then [.trap]
      else if m == 0 then [.movi d 0]
      else if m == n then QbeToRB64.emitMoveArg vs.length a
      else
        let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
        let (ext, _) := QbeToRB64.emitSextFixed d sa m
        pre ++ ext ++ QbeToRB64.emitMaskTo d n
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    simp only [hmn'] at hcode ⊢
    by_cases hm0 : m = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hvr : 0 = encVal vr := by
        have h0 : sextWord 0 n (enc (.bits 0) va) = enc (.bits n) vr := hsim.1
        rw [encVal_eq_enc, ← h0]; rfl
      exact reachIn_emitMovi h65 s vs vr 0 hvr hcode hrel hreq hpriv hlen
    · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hne0 : (m == 0) = false := beq_false_of_ne hm0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hmeq : m = n
      · subst hmeq
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        have hval : encVal vr = encVal va := by
          rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1, sextWord_eq_enc hsup.1 hsup.2 (Nat.le_refl m)]
          simp
        exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
      · have hnem : (m == n) = false := beq_false_of_ne hmeq
        simp only [hnem, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        have hm64 : m ≠ 64 := by omega
        have hca := argImmCost_le_one a
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
        let m1 := QbeToRB64.materializeArg vs.length vs.length a
        let ext := QbeToRB64.emitSextFixed (UInt16.ofNat vs.length) m1.2.1 m
        have hc12 := codeSliceAt_append_left hcode
        have hc3 := codeSliceAt_append_right hcode
        rw [List.length_append] at hc3
        rcases reachIn_materializeArg (codeSliceAt_append_left hc12) hrel ha (Nat.le_refl _)
            (by omega) h65 hlen with ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
        let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
        rcases reachIn_emitSextFixed (s := s1) (UInt16.ofNat vs.length) m1.2.1 m hpos hsup.1
            (by rw [show s1.frame = f1 from rfl, hflen1]; omega)
            (codeSliceAt_append_right hc12) with ⟨f2, hr2, hflen2, hpres2, _, htmp2⟩
        rw [show s1.frame = f1 from rfl, hga] at htmp2
        have hr12 : RB64.ReachIn R (m1.1 ++ ext.1).length s
            { s with pc := s.pc + (m1.1 ++ ext.1).length, frame := f2 } := by
          rw [List.length_append]; simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 hr2
        have hpres12 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
          (hpres2 k (by omega)).trans (hpres1 k hk)
        have hv2 : f2[vs.length]? = some (sext64 (UInt8.ofNat (64 - m)) (encVal va)).toUInt64 := by
          have h := (htmp2 hm64).2
          rwa [hdu] at h
        rcases reachIn_emitMaskTo h65 s vs hsup.2 hr12 (hflen2.trans hflen1) hpres12 hv2 hreq hpriv
            (by rw [List.length_append]; exact hc3) with ⟨f3, hr3, hflen3, hpres3, hv3⟩
        have hres : (sext64 (UInt8.ofNat (64 - m)) (encVal va)).toUInt64 &&& widthMask n =
            encVal vr := by
          have h0 := evalSext_eq_sextWord hpos hsup.1 hsup.2 va
          rw [hsim.1, ← encVal_eq_enc vr, ← encVal_eq_enc va] at h0
          exact h0
        rw [hres] at hv3
        exact ⟨f3, hr3, hflen3, hreq,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres3 vr hv3, hpres3⟩
  | trunc m n =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsup
    simp only [hsup.1, hsup.2] at hsim
    split at hsim <;> try cases hsim
    rename_i hnm
    have hnm' : n ≤ m := of_decide_eq_true hnm
    simp only [Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_trunc] at hreq
    have hf : encVal va &&& widthMask n = encVal vr := by
      rw [widthMask_eq_mask64 hsup.2, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if !(n ≤ m) then [.trap]
      else if n == 0 then [.movi d 0]
      else if n == m || n == 64 then QbeToRB64.emitMoveArg vs.length a
      else if n == 32 then QbeToRB64.emitUnary vs.length a .zextw
      else if n == 16 then QbeToRB64.emitUnary vs.length a .zexth
      else QbeToRB64.emitUnary vs.length a (fun dst sa => .andi dst sa (widthMask n))
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    simp only [hnm'] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases htriv : (n == m || n == 64) = true
      · simp only [htriv, ↓reduceIte] at hcode ⊢
        have hval : encVal vr = encVal va := by
          rw [← hf, widthMask_eq_mask64 hsup.2]
          apply and_mask64_eq_of_lt hsup.2
          rw [encVal_bits_toNat hsup.1]
          simp only [Bool.or_eq_true, beq_iff_eq] at htriv
          rcases htriv with rfl | rfl
          · exact va.isLt
          · exact Nat.lt_of_lt_of_le va.isLt (Nat.pow_le_pow_right (by decide) hsup.1)
        exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
      · have htrivf : (n == m || n == 64) = false := Bool.eq_false_iff.mpr htriv
        simp only [htrivf, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases h32 : n = 32
        · subst h32
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_32] at hf
          exact reachIn_emitUnary h65 s vs a va vr .zextw zext32
            (fun _ _ _ hg => step_of_codeAt_zextw hg) hf hcode hrel hreq hpriv hlen ha
        · have h32f : (n == 32) = false := beq_false_of_ne h32
          simp only [h32f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          by_cases h16 : n = 16
          · subst h16
            simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
            rw [widthMask_16] at hf
            exact reachIn_emitUnary h65 s vs a va vr .zexth zext16
              (fun _ _ _ hg => step_of_codeAt_zexth hg) hf hcode hrel hreq hpriv hlen ha
          · have h16f : (n == 16) = false := beq_false_of_ne h16
            simp only [h16f, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            exact reachIn_emitUnary h65 s vs a va vr (fun dst sa => .andi dst sa (widthMask n))
              (· &&& widthMask n) (fun _ _ _ hg => step_of_codeAt_andi hg) hf hcode hrel hreq
              hpriv hlen ha
  | ofBool n =>
    clear hc
    rcases args with ⟨c0, ⟨⟩⟩; rcases xs with ⟨vc, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_ofBool] at hreq
    let code : List RB64.Instr :=
      if n == 0 then [.movi (UInt16.ofNat vs.length) 0] else QbeToRB64.emitMoveArg vs.length c0
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
    · have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hval : encVal vr = encVal vc := by
        rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
        apply and_mask64_eq_of_lt hsup
        have h1 : (enc .bool vc).toNat < 2 ^ 1 := by cases vc <;> decide
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      exact reachIn_emitMoveArg h65 s vs c0 vc vr hval hcode hrel hreq hpriv hlen ha
  | bitcast t u hsz =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup;
      simp only [tyFiSupported_eq, Bool.and_eq_true] at hsup
    simp only [hsup.1, hsup.2, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_bitcast] at hreq
    have hval : encVal vr = encVal va := by rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
  | prefetch hint =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases r with ⟨⟩
    rw [opReqSlots_prefetch] at hreq
    change ∃ frame', RB64.ReachIn R 0 s { s with pc := s.pc + 0, frame := frame' } ∧ _
    exact ⟨s.frame, by simpa using reachIn_zero R s, hlen, by simp only [List.length_nil]; omega,
      hrel, fun _ _ => rfl⟩
  | _ => cases hc

end LeanQbe.T.FastInterp.RB64
