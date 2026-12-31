/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.UtilOps

/-!
# Single-Pass Instruction-Sequence Certificate & `jr` Kit (`P256.XyzzEcdsa1Bio.SeqCert`)

Provides O(N) single-pass instruction-sequence certification (`checkXyzzSeq`) so an entire
subroutine (straight-line blocks, calls, branches, and returns) is certified in **one**
`decide +kernel` call, plus general `jr` (`jalr x0, reg, 0`) stepping (`xyzzRun_jr`) and
`MemPresOutside` frame combinators for `xyzz_dbl` / `xyzz_madd` / SafeGCD / `fe_mac_mod_n`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Single-Pass `checkXyzzSeq` & Zero-Cost Projection to `checkXyzzStep` / `checkXyzzBlock` -/

/-- Lockstep O(N) checker for ANY instruction list (including `jal`/`jalr`/branches) against
`xyzzCycleHws.drop (pc / 2)`. -/
noncomputable def checkXyzzSeqHws : Nat → List (BitVec 16) → List (Nat × XyzzFastOp) → Bool
  | _, _, [] => true
  | pc, h0 :: h1 :: rest, (sz, fop) :: steps =>
    checkXyzzDecoded pc sz h0 (h1 ++ h0) fop &&
    if sz == 2 then checkXyzzSeqHws (pc + 2) (h1 :: rest) steps
    else if sz == 4 then checkXyzzSeqHws (pc + 4) rest steps
    else false
  | _, _, _ :: _ => false

/-- O(N) single-pass certificate for a contiguous sequence of instructions starting at `pc`. -/
noncomputable def checkXyzzSeq (pc : Nat) (steps : List (Nat × XyzzFastOp)) : Bool :=
  decide (pc % 2 = 0) && checkXyzzSeqHws pc (xyzzCycleHws.drop (pc / 2)) steps

/-- Byte PC immediately following a sequence of `(sz, fop)` steps starting at `pc`. -/
noncomputable def xyzzSeqEndPc : Nat → List (Nat × XyzzFastOp) → Nat
  | pc, [] => pc
  | pc, (sz, _) :: rest => xyzzSeqEndPc (pc + sz) rest

private theorem list_getD_eq_getElem' {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem checkXyzzSeq_cons {pc sz : Nat} {fop : XyzzFastOp} {rest : List (Nat × XyzzFastOp)}
    (h : checkXyzzSeq pc ((sz, fop) :: rest) = true) :
    checkXyzzStep pc sz fop = true ∧ checkXyzzSeq (pc + sz) rest = true := by
  unfold checkXyzzSeq at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨hev, hchk⟩
  cases hd : xyzzCycleHws.drop (pc / 2) with
  | nil => rw [hd] at hchk; cases hchk
  | cons h0 tl =>
    cases tl with
    | nil => rw [hd] at hchk; cases hchk
    | cons h1 restHws =>
      rw [hd] at hchk
      simp only [checkXyzzSeqHws, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hdec, htail⟩
      have hlenDrop : (xyzzCycleHws.drop (pc / 2)).length = restHws.length + 2 := by
        rw [hd]; rfl
      have hlt2 : pc / 2 + 1 < xyzzCycleHws.length := by
        rw [List.length_drop] at hlenDrop; omega
      have hbd : pc < 2668 ∧ pc + sz ≤ 2668 := by
        unfold checkXyzzDecoded at hdec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
        exact ⟨hdec.1.1.1.2.1, hdec.1.1.1.2.2.1⟩
      have hh0 : fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc) = h0 := by
        unfold fetchHalfAtImg
        change xyzzCycleHws.getD ((BitVec.ofNat 32 pc).toNat / 2) 0#16 = h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          list_getD_eq_getElem' _ _ (by omega)]
        have h0e : (xyzzCycleHws.drop (pc / 2))[0]'(by rw [hd]; simp) = h0 := by simp [hd]
        simpa [List.getElem_drop] using h0e
      have hh1 : fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc + 2#32) = h1 := by
        unfold fetchHalfAtImg
        change xyzzCycleHws.getD ((BitVec.ofNat 32 pc + 2#32).toNat / 2) 0#16 = h1
        rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (pc + 2) / 2 = pc / 2 + 1 by omega, list_getD_eq_getElem' _ _ hlt2]
        have h1e : (xyzzCycleHws.drop (pc / 2))[1]'(by rw [hd]; simp) = h1 := by simp [hd]
        simpa [List.getElem_drop] using h1e
      have hstep : checkXyzzStep pc sz fop = true := by
        unfold checkXyzzStep fetchWord32AtImg; rw [hh0, hh1]; exact hdec
      have hd1 : xyzzCycleHws.drop ((pc + 2) / 2) = h1 :: restHws := by
        rw [show (pc + 2) / 2 = pc / 2 + 1 by omega, ← List.drop_drop, hd]; rfl
      have hd2 : xyzzCycleHws.drop ((pc + 4) / 2) = restHws := by
        rw [show (pc + 4) / 2 = pc / 2 + 2 by omega, ← List.drop_drop, hd]; rfl
      split at htail
      · rename_i hs2
        have hsz : sz = 2 := beq_iff_eq.mp hs2
        subst hsz; exact ⟨hstep, by omega, hd1 ▸ htail⟩
      · split at htail
        · rename_i hs4
          have hsz : sz = 4 := beq_iff_eq.mp hs4
          subst hsz; exact ⟨hstep, by omega, hd2 ▸ htail⟩
        · cases htail

theorem checkXyzzSeq_append {pc : Nat} {s1 s2 : List (Nat × XyzzFastOp)}
    (h : checkXyzzSeq pc (s1 ++ s2) = true) :
    checkXyzzSeq pc s1 = true ∧ checkXyzzSeq (xyzzSeqEndPc pc s1) s2 = true := by
  induction s1 generalizing pc with
  | nil =>
    have hev : pc % 2 = 0 := by
      unfold checkXyzzSeq at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    exact ⟨by simp [checkXyzzSeq, checkXyzzSeqHws, hev], h⟩
  | cons p rest ih =>
    rcases p with ⟨sz, fop⟩
    simp only [List.cons_append] at h
    have ⟨hstep, hrest⟩ := checkXyzzSeq_cons h
    have ⟨h1, h2⟩ := ih hrest
    refine ⟨?_, h2⟩
    unfold checkXyzzSeq at h h1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h h1 ⊢
    rcases h with ⟨hev, hchk⟩
    cases hd : xyzzCycleHws.drop (pc / 2) with
    | nil => rw [hd] at hchk; cases hchk
    | cons h0 tl =>
      cases tl with
      | nil => rw [hd] at hchk; cases hchk
      | cons h1' restHws =>
        rw [hd] at hchk
        simp only [checkXyzzSeqHws, Bool.and_eq_true] at hchk ⊢
        refine ⟨hev, hchk.1, ?_⟩
        have hd1 : xyzzCycleHws.drop ((pc + 2) / 2) = h1' :: restHws := by
          rw [show (pc + 2) / 2 = pc / 2 + 1 by omega, ← List.drop_drop, hd]; rfl
        have hd2 : xyzzCycleHws.drop ((pc + 4) / 2) = restHws := by
          rw [show (pc + 4) / 2 = pc / 2 + 2 by omega, ← List.drop_drop, hd]; rfl
        split at hchk
        · rename_i hs2
          have hsz : sz = 2 := beq_iff_eq.mp hs2
          subst hsz; have h2' := h1.2; rw [hd1] at h2'; exact h2'
        · split at hchk
          · rename_i hs4
            have hsz : sz = 4 := beq_iff_eq.mp hs4
            subst hsz; have h2' := h1.2; rw [hd2] at h2'; exact h2'
          · cases hchk.2

private theorem checkXyzzBlockHws_of_seqHws :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (hws : List (BitVec 16)),
      checkXyzzSeqHws pc hws steps = true →
      steps.all (fun p => isStraightXyzzOp p.2) = true →
      checkXyzzBlockHws pc hws steps = true
  | [], _, _, _, _ => by simp [checkXyzzBlockHws]
  | (sz, fop) :: rest, pc, h0 :: h1 :: restHws, hseq, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [checkXyzzSeqHws, Bool.and_eq_true] at hseq
    simp only [checkXyzzBlockHws, Bool.and_eq_true]
    refine ⟨⟨hall.1, hseq.1⟩, ?_⟩
    split
    · rename_i hs2; simp only [hs2, ↓reduceIte] at hseq
      exact checkXyzzBlockHws_of_seqHws rest (pc + 2) (h1 :: restHws) hseq.2 hall.2
    · rename_i hns2
      split
      · rename_i hs4; simp only [hns2, hs4, ↓reduceIte] at hseq
        exact checkXyzzBlockHws_of_seqHws rest (pc + 4) restHws hseq.2 hall.2
      · rename_i hns4; simp only [hns2, hns4] at hseq; cases hseq.2
  | _ :: _, _, [], hseq, _ => by cases hseq
  | _ :: _, _, [_], hseq, _ => by cases hseq

theorem checkXyzzBlock_of_seq {pc : Nat} {steps : List (Nat × XyzzFastOp)}
    (h : checkXyzzSeq pc steps = true)
    (hall : steps.all (fun p => isStraightXyzzOp p.2) = true) :
    checkXyzzBlock pc steps = true := by
  unfold checkXyzzSeq at h; unfold checkXyzzBlock
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, checkXyzzBlockHws_of_seqHws steps pc _ h.2 hall⟩

/-! ## 2. General Indirect Jump (`jr reg` = `jalr x0, reg, 0`) & Frame Combinators -/

/-- General register jump (`jr r` = `jalr x0, r, 0`) single-step theorem (for `ra`, `t2`, `x26`). -/
theorem xyzzRun_jr_eq {pc sz : Nat} {r : SReg} {tgt : BitVec 32} {clk : BitVec 30}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hr : fs.getR r = tgt)
    (hret : ValidRetPc tgt)
    (hchk : checkXyzzStep pc sz (.jalr .x0 r 0#32) = true) :
    XyzzRun [BitVec.ofNat 32 pc]
      [{ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped }]
      fs [clk] { fs with pc := tgt } := by
  have hmask : (fs.getR r + 0#32) &&& ~~~1#32 = tgt := by
    rw [hr, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    have hlt := tgt.isLt
    have h0 := hret.1
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h0
    have hff : (~~~1#32 : BitVec 32).toNat = 2 ^ 32 - 2 := by decide +kernel
    rw [BitVec.toNat_and, hff]
    have hmod : tgt.toNat % 2 = 0 := by omega
    have hand : tgt.toNat &&& (2 ^ 32 - 2) = tgt.toNat := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      cases k with
      | zero => simp [Nat.testBit_zero, hmod]
      | succ m =>
        by_cases hlt32 : m + 1 < 32
        · have h1 : Nat.testBit (2 ^ 32 - 2) (m + 1) = true := by
            have : (2 ^ 32 - 2 : Nat) = 2 * (2 ^ 31 - 1) := by decide
            rw [this, Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
            have hm : m < 31 := by omega
            have hones : ∀ j < 31, Nat.testBit (2 ^ 31 - 1) j = true := by
              intro j hj
              rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
            exact hones m hm
          simp [h1]
        · have ht0 : tgt.toNat.testBit (m + 1) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide)
              (by omega)))
          simp [ht0]
    exact hand
  have hstep := xyzzRun_step_core pc sz (.jalr .x0 r 0#32) clk fs hpc hchk
    (by dsimp only [fastOpReady]; rw [hmask]; exact hret.2.1)
    (by dsimp only [jalrTargetNoQ]; rw [hmask]; exact hret.2.2)
  have hfsEq : execXyzzOp clk (.jalr .x0 r 0#32) sz fs = { fs with pc := tgt } := by
    simp only [execXyzzOp, XyzzFastState.setR, hmask]
  rw [hfsEq] at hstep
  exact hstep

/-- Memory-frame predicate: `m₁` agrees with `m₀` outside `[lo, hi)`. -/
def MemPresOutside (lo hi : Nat) (m₁ m₀ : BitVec 10 → BitVec 32) : Prop :=
  ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → m₁ a = m₀ a

theorem MemPresOutside.refl (lo hi : Nat) (m : BitVec 10 → BitVec 32) :
    MemPresOutside lo hi m m := fun _ _ => rfl

theorem MemPresOutside.trans {lo hi : Nat} {m₂ m₁ m₀ : BitVec 10 → BitVec 32}
    (h1 : MemPresOutside lo hi m₂ m₁) (h2 : MemPresOutside lo hi m₁ m₀) :
    MemPresOutside lo hi m₂ m₀ := fun a ha => (h1 a ha).trans (h2 a ha)

theorem MemPresOutside.mono {lo lo' hi hi' : Nat} {m₁ m₀ : BitVec 10 → BitVec 32}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (h : MemPresOutside lo' hi' m₁ m₀) :
    MemPresOutside lo hi m₁ m₀ := fun a ha => h a (by omega)

theorem memPresOutside_memWriteWords {m : BitVec 10 → BitVec 32} {wIdx : Nat}
    {vs : List (BitVec 32)} (hfit : wIdx + vs.length ≤ 1024) :
    MemPresOutside wIdx (wIdx + vs.length) (memWriteWords m wIdx vs) m :=
  fun _ ha => memWriteWords_out hfit ha

/-- Slice a `checkXyzzSeq` drop without ever unfolding `checkXyzzSeq` or `checkXyzzStep`. -/
theorem checkXyzzSeq_split_drop {pc k n pc' : Nat} {s : List (Nat × XyzzFastOp)}
    (h : checkXyzzSeq pc (s.drop k) = true)
    (hend : xyzzSeqEndPc pc ((s.drop k).take n) = pc') :
    checkXyzzSeq pc ((s.drop k).take n) = true ∧ checkXyzzSeq pc' (s.drop (k + n)) = true := by
  have h1 : (s.drop k).take n ++ s.drop (k + n) = s.drop k := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [← h1] at h
  have ⟨ha, hb⟩ := checkXyzzSeq_append h
  exact ⟨ha, hend ▸ hb⟩

/-- Peel one instruction off a `checkXyzzSeq` drop without unfolding `checkXyzzSeq`. -/
theorem checkXyzzSeq_step_drop {pc k sz pc' : Nat} {op : XyzzFastOp}
    {s : List (Nat × XyzzFastOp)}
    (h : checkXyzzSeq pc (s.drop k) = true)
    (heq : s.drop k = (sz, op) :: s.drop (k + 1)) (hpc' : pc + sz = pc') :
    checkXyzzStep pc sz op = true ∧ checkXyzzSeq pc' (s.drop (k + 1)) = true := by
  rw [heq] at h
  have ⟨ha, hb⟩ := checkXyzzSeq_cons h
  exact ⟨ha, hpc' ▸ hb⟩

/-- Cast PC, obs, and clock lists of a `XyzzRun` proof without metavariable inference. -/
theorem xyzzRun_cast {p1 p2 : List (BitVec 32)} {o1 o2 : List XyzzObsStepClass}
    {c1 c2 : List (BitVec 30)} {fs1 fs2 : XyzzFastState}
    (h : XyzzRun p1 o1 fs1 c1 fs2) (hp : p1 = p2) (ho : o1 = o2) (hc : c1 = c2) :
    XyzzRun p2 o2 fs1 c2 fs2 := by
  subst hp ho hc; exact h

/-- Clearing bit 0 of an even 32-bit word is the identity. -/
theorem bv32_and_not1_of_lsb0 {x : BitVec 32} (h0 : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero => rw [h0]; rfl
  | succ j => simp [hi, BitVec.getLsbD, Nat.testBit_succ]

/-- Certify `ValidRetPc` for a whole list of return PCs in ONE `decide +kernel`. -/
noncomputable def checkValidRetPcs (pcs : List Nat) : Bool :=
  pcs.all fun pc => decide (pc % 2 = 0 ∧ pc < 2668) && noQuantaAtPc pc

theorem validRetPc_of_check {pcs : List Nat} {pc : Nat}
    (hall : checkValidRetPcs pcs = true) (hmem : pc ∈ pcs) :
    ValidRetPc (BitVec.ofNat 32 pc) := by
  have h := List.all_eq_true.mp hall pc hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt : (BitVec.ofNat 32 pc).toNat = pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega, by rw [hlt]; exact h.2⟩
  simp only [BitVec.getLsbD, hlt, Nat.testBit_zero, decide_eq_false_iff_not]; omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
