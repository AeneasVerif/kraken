/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.StepKit

/-!
# Core Memory & Comparison Primitives (`Verify1Bio.BasicOps`)

Symbolic verification over `Eventually verifyStep` of the 6 core copy/zero/comparison
leaf routines in `p256_verify_1core.S`:
- `copy_w` (`0x504`), `zero_w` (`0x512`)
- `is_zero8` (`0x51e`), `is_one8` (`0x532`), `eq8` (`0x54a`), `lt8` (`0x564`)

Also exports shared frame/register/immediate helpers (`FramePreserved`, `LeafRegsPres`,
`vreg_norm`, `bv32_*`) reused across `ArithOps`, `FieldOps`, `FeMul`, `ModN`, and `Driver`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Generic Frame Predicate, Immediate Helpers, & `vreg_norm` -/

/-- Generic memory predicate preserved by any 4-byte store inside `[base, base + 4 * n)`. -/
def FramePreserved (base : BitVec 32) (n : Nat) (F : Mem 32 → Prop) : Prop :=
  ∀ dm a v, F dm → base.toNat ≤ a.toNat → a.toNat + 4 ≤ base.toNat + 4 * n →
    F (Mem.storeInt dm a 4 v)

theorem framePreserved_true (base : BitVec 32) (n : Nat) :
    FramePreserved base n (fun _ => True) := fun _ _ _ _ _ _ => trivial

theorem framePreserved_and {base : BitVec 32} {n : Nat} {F₁ F₂ : Mem 32 → Prop}
    (h1 : FramePreserved base n F₁) (h2 : FramePreserved base n F₂) :
    FramePreserved base n (fun dm => F₁ dm ∧ F₂ dm) :=
  fun dm a v ⟨hf1, hf2⟩ hlo hhi => ⟨h1 dm a v hf1 hlo hhi, h2 dm a v hf2 hlo hhi⟩

theorem framePreserved_rodata {base : BitVec 32} {n : Nat}
    (hlo : 0x0d24 ≤ base.toNat) (hhi : base.toNat + 4 * n ≤ 0x1000) :
    FramePreserved base n HasVerifyRodata :=
  fun _ _ _ hro ha1 ha2 => storeInt_preserves_rodata hro (by omega) (by omega)

theorem framePreserved_hasWords {base a2 : BitVec 32} {n : Nat} {ws : List (BitVec 32)}
    (hfit1 : base.toNat + 4 * n ≤ 2 ^ 32) (hfit2 : a2.toNat + 4 * ws.length ≤ 2 ^ 32)
    (hdisj : base.toNat + 4 * n ≤ a2.toNat ∨ a2.toNat + 4 * ws.length ≤ base.toNat) :
    FramePreserved base n (fun dm => MemHasWords dm a2 ws) :=
  fun _ _ _ hhas ha1 ha2 =>
    storeInt_preserves_hasWords hhas (by omega) hfit2
      (by rcases hdisj with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))

theorem framePreserved_hasHalfs {base a2 : BitVec 32} {n : Nat} {hs : List (BitVec 16)}
    (hfit1 : base.toNat + 4 * n ≤ 2 ^ 32) (hfit2 : a2.toNat + 2 * hs.length ≤ 2 ^ 32)
    (hdisj : base.toNat + 4 * n ≤ a2.toNat ∨ a2.toNat + 2 * hs.length ≤ base.toNat) :
    FramePreserved base n (fun dm => MemHasHalfs dm a2 hs) :=
  fun _ _ _ hhas ha1 ha2 =>
    storeInt_preserves_hasHalfs hhas (by omega) hfit2
      (by rcases hdisj with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))

/-- Standard register preservation across leaf `BasicOps`/`ArithOps` calls. -/
def LeafRegsPres (d d' : MachineData 32) : Prop :=
  d'.regs.get .x2 = d.regs.get .x2 ∧ d'.regs.get .x7 = d.regs.get .x7 ∧
  d'.regs.get .x26 = d.regs.get .x26 ∧ d'.regs.get .x27 = d.regs.get .x27 ∧
  d'.regs.get .x1 = d.regs.get .x1

theorem bv32_pos0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
theorem bv32_pos1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
theorem bv32_pos4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
theorem bv32_pos7 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
theorem bv32_pos8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
theorem bv32_pos28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
theorem bv32_neg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
theorem bv32_neg4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide

theorem bv32_add_zero_i64 (a : BitVec 32) :
    a + (0 : Int64).toBitVec.setWidth 32 = a := by
  rw [bv32_pos0, BitVec.add_zero]

theorem bv32_add_4_idx (base : BitVec 32) (k : Nat) :
    base + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [bv32_pos4, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 4 * k + 4 = 4 * (k + 1) by omega]

theorem bv32_sub_1_nat (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [bv32_neg1, BitVec.ofNat_add, BitVec.add_assoc,
    show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 by decide, BitVec.add_zero]

theorem bv32_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#32).toNat = 0 by decide] at h
  omega

theorem aligned_base_idx {base : BitVec 32} {k : Nat}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 4 * k < 2 ^ 32) :
    isAligned .W32 (base + BitVec.ofNat 32 (4 * k)) = true := by
  refine isAligned_w32_of_mod ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32),
    Nat.mod_eq_of_lt hfit]
  omega

theorem evalWords32_nil : evalWords32 [] = 0 := rfl

private theorem sltiu_1_eq (x : BitVec 32) :
    (if x.ult ((1 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) =
      (if x = 0#32 then 1#32 else 0#32) := by
  rw [bv32_pos1, BitVec.ult_eq_decide]
  by_cases hx : x = 0#32
  · subst hx; decide
  · have hnz : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
    simp [hx, hnz]

private theorem bv32_or_eq_zero_iff (a b : BitVec 32) :
    (a ||| b = 0#32) ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢
      exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢
      exact hi.2
  · rintro ⟨rfl, rfl⟩; decide

private theorem bv32_xor_eq_zero_iff (a b : BitVec 32) :
    (a ^^^ b = 0#32) ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; simp

theorem evalWords32_eq_zero_iff : ∀ (xs : List (BitVec 32)),
    evalWords32 xs = 0 ↔ ∀ i (hi : i < xs.length), xs[i] = 0#32
  | [] => by simp [evalWords32_nil]
  | x :: xs => by
    rw [evalWords32_cons]
    constructor
    · intro h i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact BitVec.eq_of_toNat_eq (by rw [show (0#32).toNat = 0 by decide]; omega)
      | succ j => exact (evalWords32_eq_zero_iff xs).mp (by omega) j (by simpa using hi)
    · intro hall
      have h0 : x = 0#32 := hall 0 (by simp)
      have hrest : evalWords32 xs = 0 :=
        (evalWords32_eq_zero_iff xs).mpr (fun j hj => hall (j + 1) (by simpa using hj))
      rw [h0, hrest]; rfl

/-- Fast, bomb-free normalization of `applyAluRun` / `execAluOp` without unfolding `RegFile.get`. -/
macro "vreg_norm" : tactic =>
  `(tactic|
    simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
      Nat.reduceLT, ↓reduceIte,
      RegFile.get_x0, RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add, and_self])

theorem leafRegsPres_trans {d₀ d₁ d₂ : MachineData 32}
    (h1 : LeafRegsPres d₀ d₁) (h2 : LeafRegsPres d₁ d₂) : LeafRegsPres d₀ d₂ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Discharge `LeafRegsPres` after pure ALU/load/store steps. -/
macro "vleaf" : tactic =>
  `(tactic| (unfold LeafRegsPres; vreg_norm))

/-! ## 2. `copy_w` (`0x504`) & `zero_w` (`0x512`) -/

private theorem copy_w_loop {dst src : BitVec 32} {n retPc : Nat}
    {srcWs : List (BitVec 32)} {R F : Mem 32 → Prop}
    (hsrcLen : srcWs.length = n) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdstAl : dst.toNat % 4 = 0) (hsrcAl : src.toNat % 4 = 0)
    (hdstFit : dst.toNat + 4 * n ≤ 2 ^ 32) (hsrcFit : src.toNat + 4 * n ≤ 2 ^ 32)
    (hnp : NonPartialOverlap dst src n) (hF : FramePreserved dst n F)
    {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (cur : List (BitVec 32)),
      k + rem = n → 0 < rem → cur.length = n → cur.take k = srcWs.take k →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = dst + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = src + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = BitVec.ofNat 32 rem →
      (d.dmem =⋆ WordsAt dst cur ⋆ R) → F d.dmem →
      (∀ j (hj : j < n), k ≤ j →
        MemHasU32 d.dmem (src + BitVec.ofNat 32 (4 * j)) (srcWs[j]'(by omega))) →
      (∀ d' : MachineData 32, LeafRegsPres d d' →
        (d'.dmem =⋆ WordsAt dst srcWs ⋆ R) → F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x504⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, cur, hsum, _, hcurLen, hpref, hra, ha0, ha1, ha2, hmem, hFd, hsrc, hpost => by
    have hk : k < n := by omega
    refine verifyStep_lw (pc := 0x504) (sz := 2) (rd := .x13) (rs1 := .x11) (off := 0)
      (v := srcWs[k]'(by omega)) (by decide)
      (by rw [ha1, bv32_add_zero_i64]; exact hsrc k hk (Nat.le_refl k))
      (by rw [ha1, bv32_add_zero_i64]; exact aligned_base_idx hsrcAl (by omega)) ?_
    refine verifyStep_sw_wordsAt (pc := 0x506) (sz := 2) (rs2 := .x13) (rs1 := .x10) (off := 0)
      (base := dst) (ws := cur) (R := R) (i := k) (by decide) hmem
      (by rw [hcurLen]; omega) (by rw [hcurLen]; exact hk)
      (by vreg_norm; rw [ha0, bv32_add_zero_i64]) (aligned_base_idx hdstAl (by omega)) ?_
    intro dm' hdmEq hmem'
    rw [RegFile.get_set_same _ (by decide)] at hmem'
    have hFd' : F dm' := by
      rw [hdmEq]
      have hka : (dst + BitVec.ofNat 32 (4 * k)).toNat = dst.toNat + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact hF d.dmem _ _ hFd (by rw [hka]; omega) (by rw [hka]; omega)
    have hpref' : (cur.set k (srcWs[k]'(by omega))).take (k + 1) = srcWs.take (k + 1) := by
      rw [List.take_add_one, List.take_add_one,
        List.getElem?_eq_getElem (by rw [List.length_set, hcurLen]; exact hk),
        List.getElem?_eq_getElem (by omega : k < srcWs.length),
        List.getElem_set_self, List.take_set_of_le (Nat.le_refl k), hpref]
    refine verifyStep_aluRun (pc := 0x508) (n := 3) (pcEnd := 0x50e)
      (ops := [(0x508, .ADDI .x10 .x10 (.int64 4)), (0x50a, .ADDI .x11 .x11 (.int64 4)),
        (0x50c, .ADDI .x12 .x12 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x50e) (sz := 2) (tgt := 0x504) (rs1 := .x12) (rs2 := .x0)
      (off := -10) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha2, bv32_sub_1_nat]
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_jalr0 (pc := 0x510) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      have hcurEq : cur.set k (srcWs[k]'(by omega)) = srcWs := by
        have hk1 : k + 1 = n := by omega
        rw [← List.take_of_length_le (show (cur.set k _).length ≤ k + 1 by
          rw [List.length_set, hcurLen]; omega), hpref', List.take_of_length_le (by omega)]
      rw [hcurEq] at hmem'
      exact .done _ (hpost _ (by vleaf) hmem' hFd')
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      have hsrc' : ∀ j (hj : j < n), k + 1 ≤ j →
          MemHasU32 dm' (src + BitVec.ofNat 32 (4 * j)) (srcWs[j]'(by omega)) := fun j hj hkj => by
        rw [hdmEq]
        exact storeInt_preserves_nonPartial_gt (hsrc j hj (by omega)) hdstFit hsrcFit hnp
          (by omega) hj
      refine copy_w_loop hsrcLen hretEven hretLt hdstAl hsrcAl hdstFit hsrcFit hnp hF
        (r' + 1) (k + 1) _ (cur.set k (srcWs[k]'(by omega))) (by omega) (by omega)
        (by rw [List.length_set, hcurLen]) hpref'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm; rw [ha1, bv32_add_4_idx]) (by vreg_norm)
        hmem' hFd' hsrc' ?_
      intro d' hlp hmem2 hFd2
      exact hpost d' (leafRegsPres_trans (by vleaf) hlp) hmem2 hFd2

/-- **`copy_w` (`0x504`) Spec:** copies `n` words (`1 ≤ n`) from `src` to `dst` (alias-safe). -/
theorem copy_w_spec {d : MachineData 32} {dst src : BitVec 32} {n retPc : Nat}
    {dstOld srcWs : List (BitVec 32)} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hn : 0 < n) (hdstLen : dstOld.length = n) (hsrcLen : srcWs.length = n)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdstAl : dst.toNat % 4 = 0) (hsrcAl : src.toNat % 4 = 0)
    (hdstFit : dst.toNat + 4 * n ≤ 2 ^ 32) (hsrcFit : src.toNat + 4 * n ≤ 2 ^ 32)
    (hnp : NonPartialOverlap dst src n) (hF : FramePreserved dst n F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 n)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hsrc : MemHasWords d.dmem src srcWs)
    (hFd : F d.dmem)
    (hpost : ∀ d' : MachineData 32, LeafRegsPres d d' →
      (d'.dmem =⋆ WordsAt dst srcWs ⋆ R) → F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x504⟩ :=
  copy_w_loop hsrcLen hretEven hretLt hdstAl hsrcAl hdstFit hsrcFit hnp hF
    n 0 d dstOld (Nat.zero_add n) hn hdstLen rfl hra
    (by simpa using ha0) (by simpa using ha1) ha2 hmem hFd
    (fun j hj _ => memHasWords_idx hsrc (by rw [hsrcLen]; omega) (by omega)) hpost

private theorem zero_w_loop {dst : BitVec 32} {n retPc : Nat} {R F : Mem 32 → Prop}
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdstAl : dst.toNat % 4 = 0) (hdstFit : dst.toNat + 4 * n ≤ 2 ^ 32)
    (hF : FramePreserved dst n F) {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (cur : List (BitVec 32)),
      k + rem = n → 0 < rem → cur.length = n → cur.take k = List.replicate k 0#32 →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = dst + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = BitVec.ofNat 32 rem →
      (d.dmem =⋆ WordsAt dst cur ⋆ R) → F d.dmem →
      (∀ d' : MachineData 32, LeafRegsPres d d' →
        (d'.dmem =⋆ WordsAt dst (List.replicate n 0#32) ⋆ R) → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x512⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, cur, hsum, _, hcurLen, hpref, hra, ha0, ha1, hmem, hFd, hpost => by
    have hk : k < n := by omega
    refine verifyStep_sw_wordsAt (pc := 0x512) (sz := 4) (rs2 := .x0) (rs1 := .x10) (off := 0)
      (base := dst) (ws := cur) (R := R) (i := k) (by decide) hmem
      (by rw [hcurLen]; omega) (by rw [hcurLen]; exact hk)
      (by rw [ha0, bv32_add_zero_i64]) (aligned_base_idx hdstAl (by omega)) ?_
    intro dm' hdmEq hmem'
    rw [RegFile.get_x0] at hmem'
    have hFd' : F dm' := by
      rw [hdmEq]
      have hka : (dst + BitVec.ofNat 32 (4 * k)).toNat = dst.toNat + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact hF d.dmem _ _ hFd (by rw [hka]; omega) (by rw [hka]; omega)
    have hpref' : (cur.set k 0#32).take (k + 1) = List.replicate (k + 1) 0#32 := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_set, hcurLen]; exact hk),
        List.getElem_set_self, List.take_set_of_le (Nat.le_refl k), hpref, List.replicate_succ']
      rfl
    refine verifyStep_aluRun (pc := 0x516) (n := 2) (pcEnd := 0x51a)
      (ops := [(0x516, .ADDI .x10 .x10 (.int64 4)), (0x518, .ADDI .x11 .x11 (.int64 (-1)))])
      (by decide) ?_
    refine verifyStep_bne (pc := 0x51a) (sz := 2) (tgt := 0x512) (rs1 := .x11) (rs2 := .x0)
      (off := -8) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha1, bv32_sub_1_nat]
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_jalr0 (pc := 0x51c) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      have hcurEq : cur.set k 0#32 = List.replicate n 0#32 := by
        have hk1 : k + 1 = n := by omega
        rw [← List.take_of_length_le (show (cur.set k 0#32).length ≤ k + 1 by
          rw [List.length_set, hcurLen]; omega), hpref', hk1]
      rw [hcurEq] at hmem'
      exact .done _ (hpost _ (by vleaf) hmem' hFd')
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine zero_w_loop hretEven hretLt hdstAl hdstFit hF (r' + 1) (k + 1) _ (cur.set k 0#32)
        (by omega) (by omega) (by rw [List.length_set, hcurLen]) hpref'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm) hmem' hFd' ?_
      intro d' hlp hmem2 hFd2
      exact hpost d' (leafRegsPres_trans (by vleaf) hlp) hmem2 hFd2

/-- **`zero_w` (`0x512`) Spec:** zeroes `n` words (`1 ≤ n`) at `dst`. -/
theorem zero_w_spec {d : MachineData 32} {dst : BitVec 32} {n retPc : Nat}
    {dstOld : List (BitVec 32)} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hn : 0 < n) (hdstLen : dstOld.length = n)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hdstAl : dst.toNat % 4 = 0) (hdstFit : dst.toNat + 4 * n ≤ 2 ^ 32)
    (hF : FramePreserved dst n F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = BitVec.ofNat 32 n)
    (hmem : d.dmem =⋆ WordsAt dst dstOld ⋆ R) (hFd : F d.dmem)
    (hpost : ∀ d' : MachineData 32, LeafRegsPres d d' →
      (d'.dmem =⋆ WordsAt dst (List.replicate n 0#32) ⋆ R) → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x512⟩ :=
  zero_w_loop hretEven hretLt hdstAl hdstFit hF n 0 d dstOld (Nat.zero_add n) hn hdstLen rfl
    hra (by simpa using ha0) ha1 hmem hFd hpost

/-! ## 3. Read-Only Predicates: `is_zero8`, `is_one8`, `eq8`, `lt8` -/

private theorem is_zero8_loop {base : BitVec 32} {xs : List (BitVec 32)} {retPc : Nat}
    (hlen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 2 ^ 32)
    {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (acc : BitVec 32),
      (_hsum : k + rem = 8) → 0 < rem →
      (acc = 0#32 ↔ ∀ j (hj : j < k), xs[j]'(by omega) = 0#32) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = base + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = BitVec.ofNat 32 rem →
      d.regs.get .x13 = acc → MemHasWords d.dmem base xs →
      (∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
        d'.regs.get .x10 = (if evalWords32 xs = 0 then 1#32 else 0#32) →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x522⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, acc, hsum, _, hacc, hra, ha0, ha2, ha3, hxs, hpost => by
    have hk : k < 8 := by omega
    refine verifyStep_lw (pc := 0x522) (sz := 2) (rd := .x14) (rs1 := .x10) (off := 0)
      (v := xs[k]'(by omega)) (by decide)
      (by rw [ha0, bv32_add_zero_i64]; exact memHasWords_idx hxs (by rw [hlen]; decide) (by omega))
      (by rw [ha0, bv32_add_zero_i64]; exact aligned_base_idx hal (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x524) (n := 3) (pcEnd := 0x52a)
      (ops := [(0x524, .OR .x13 .x13 .x14), (0x526, .ADDI .x10 .x10 (.int64 4)),
        (0x528, .ADDI .x12 .x12 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x52a) (sz := 2) (tgt := 0x522) (rs1 := .x12) (rs2 := .x0)
      (off := -8) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha2, bv32_sub_1_nat]
    have hacc' : (acc ||| xs[k]'(by omega) = 0#32) ↔
        ∀ j (hj : j < k + 1), xs[j]'(by omega) = 0#32 := by
      rw [bv32_or_eq_zero_iff, hacc]
      constructor
      · intro ⟨hprev, hcur⟩ j hj
        by_cases hjk : j < k
        · exact hprev j hjk
        · have : j = k := by omega
          subst this; exact hcur
      · intro hall; exact ⟨fun j hj => hall j (by omega), hall k (by omega)⟩
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x52c) (sz := 4) (op := .SLTIU .x10 .x13 (.int64 1))
        (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x530) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      refine .done _ (hpost _ rfl (by vleaf) ?_)
      vreg_norm
      rw [ha3, sltiu_1_eq]
      have hiff : (acc ||| xs[k]'(by omega) = 0#32) ↔ evalWords32 xs = 0 := by
        rw [hacc', evalWords32_eq_zero_iff]
        constructor <;> (intro h j hj; exact h j (by omega))
      by_cases hz : evalWords32 xs = 0
      · simp [hz, hiff.mpr hz]
      · simp [hz, show ¬ (acc ||| xs[k]'(by omega) = 0#32) from fun h => hz (hiff.mp h)]
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine is_zero8_loop hlen hretEven hretLt hal hfit (r' + 1) (k + 1) _
        (acc ||| xs[k]'(by omega)) (by omega) (by omega) hacc'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm) (by vreg_norm; rw [ha3]) hxs ?_
      intro d' hdm hlp ha0'
      exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

/-- **`is_zero8` (`0x51e`) Spec:** returns `1#32` iff `evalWords32 xs = 0` (read-only). -/
theorem is_zero8_spec {d : MachineData 32} {base : BitVec 32} {xs : List (BitVec 32)}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hlen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (ha0 : d.regs.get .x10 = base)
    (hxs : MemHasWords d.dmem base xs)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
      d'.regs.get .x10 = (if evalWords32 xs = 0 then 1#32 else 0#32) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x51e⟩ := by
  refine verifyStep_aluRun (pc := 0x51e) (n := 2) (pcEnd := 0x522)
    (ops := [(0x51e, .ADDI .x13 .x0 (.int64 0)), (0x520, .ADDI .x12 .x0 (.int64 8))])
    (by decide) ?_
  refine is_zero8_loop hlen hretEven hretLt hal hfit 8 0 _ 0#32 rfl (by decide) (by simp)
    (by vreg_norm; exact hra) (by vreg_norm; simpa using ha0)
    (by vreg_norm; exact bv32_pos8) (by vreg_norm; exact bv32_pos0) hxs ?_
  intro d' hdm hlp ha0'
  exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

private theorem is_one8_loop {base : BitVec 32} {xs : List (BitVec 32)} {retPc : Nat}
    (hlen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 2 ^ 32)
    {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (acc : BitVec 32),
      (_hsum : k + rem = 8) → 0 < rem → 1 ≤ k →
      (acc = 0#32 ↔ xs[0]'(by omega) = 1#32 ∧
        ∀ j (hj : j < k), 1 ≤ j → xs[j]'(by omega) = 0#32) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = base + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = BitVec.ofNat 32 rem →
      d.regs.get .x13 = acc → MemHasWords d.dmem base xs →
      (∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
        d'.regs.get .x10 = (if evalWords32 xs = 1 then 1#32 else 0#32) →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x53a⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, acc, hsum, _, hk1, hacc, hra, ha0, ha2, ha3, hxs, hpost => by
    have hk : k < 8 := by omega
    refine verifyStep_lw (pc := 0x53a) (sz := 2) (rd := .x14) (rs1 := .x10) (off := 0)
      (v := xs[k]'(by omega)) (by decide)
      (by rw [ha0, bv32_add_zero_i64]; exact memHasWords_idx hxs (by rw [hlen]; decide) (by omega))
      (by rw [ha0, bv32_add_zero_i64]; exact aligned_base_idx hal (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x53c) (n := 3) (pcEnd := 0x542)
      (ops := [(0x53c, .OR .x13 .x13 .x14), (0x53e, .ADDI .x10 .x10 (.int64 4)),
        (0x540, .ADDI .x12 .x12 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x542) (sz := 2) (tgt := 0x53a) (rs1 := .x12) (rs2 := .x0)
      (off := -8) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha2, bv32_sub_1_nat]
    have hacc' : (acc ||| xs[k]'(by omega) = 0#32) ↔
        xs[0]'(by omega) = 1#32 ∧ ∀ j (hj : j < k + 1), 1 ≤ j → xs[j]'(by omega) = 0#32 := by
      rw [bv32_or_eq_zero_iff, hacc]
      constructor
      · rintro ⟨⟨h0, hprev⟩, hcur⟩
        refine ⟨h0, fun j hj hj1 => ?_⟩
        by_cases hjk : j < k
        · exact hprev j hjk hj1
        · have : j = k := by omega
          subst this; exact hcur
      · rintro ⟨h0, hall⟩; exact ⟨⟨h0, fun j hj hj1 => hall j (by omega) hj1⟩,
          hall k (by omega) hk1⟩
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x544) (sz := 4) (op := .SLTIU .x10 .x13 (.int64 1))
        (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x548) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      refine .done _ (hpost _ rfl (by vleaf) ?_)
      vreg_norm
      rw [ha3, sltiu_1_eq]
      have hiff : (acc ||| xs[k]'(by omega) = 0#32) ↔ evalWords32 xs = 1 := by
        rw [hacc']
        cases xs with
        | nil => simp at hlen
        | cons x0 tl =>
          rw [evalWords32_cons]
          have htl := evalWords32_eq_zero_iff tl
          have hx0 := x0.isLt
          constructor
          · rintro ⟨h0, hall⟩
            have htz : evalWords32 tl = 0 := htl.mpr fun j hj =>
              hall (j + 1) (by simp at hlen; omega) (by omega)
            simp only [List.getElem_cons_zero] at h0
            rw [h0, htz]; decide
          · intro heq
            have hx01 : x0 = 1#32 := BitVec.eq_of_toNat_eq (by
              rw [show (1#32).toNat = 1 by decide]; omega)
            have htz : evalWords32 tl = 0 := by omega
            refine ⟨hx01, fun j hj hj1 => ?_⟩
            cases j with
            | zero => omega
            | succ m => exact htl.mp htz m (by simp at hlen; omega)
      by_cases hone : evalWords32 xs = 1
      · simp [hone, hiff.mpr hone]
      · simp [hone, show ¬ (acc ||| xs[k]'(by omega) = 0#32) from fun h => hone (hiff.mp h)]
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine is_one8_loop hlen hretEven hretLt hal hfit (r' + 1) (k + 1) _
        (acc ||| xs[k]'(by omega)) (by omega) (by omega) (by omega) hacc'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm) (by vreg_norm; rw [ha3]) hxs ?_
      intro d' hdm hlp ha0'
      exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

/-- **`is_one8` (`0x532`) Spec:** returns `1#32` iff `evalWords32 xs = 1` (read-only). -/
theorem is_one8_spec {d : MachineData 32} {base : BitVec 32} {xs : List (BitVec 32)}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hlen : xs.length = 8) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (ha0 : d.regs.get .x10 = base)
    (hxs : MemHasWords d.dmem base xs)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
      d'.regs.get .x10 = (if evalWords32 xs = 1 then 1#32 else 0#32) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x532⟩ := by
  refine verifyStep_lw (pc := 0x532) (sz := 2) (rd := .x13) (rs1 := .x10) (off := 0)
    (v := xs[0]'(by omega)) (by decide)
    (by rw [ha0, bv32_add_zero_i64]; simpa using memHasWords_idx hxs (by rw [hlen]; decide) (i := 0)
          (by omega))
    (by rw [ha0, bv32_add_zero_i64]; exact isAligned_w32_of_mod hal) ?_
  refine verifyStep_aluRun (pc := 0x534) (n := 3) (pcEnd := 0x53a)
    (ops := [(0x534, .ADDI .x13 .x13 (.int64 (-1))), (0x536, .ADDI .x10 .x10 (.int64 4)),
      (0x538, .ADDI .x12 .x0 (.int64 7))]) (by decide) ?_
  have hsub1 : (xs[0]'(by omega) + (-1 : Int64).toBitVec.setWidth 32 = 0#32) ↔
      xs[0]'(by omega) = 1#32 := by
    rw [bv32_neg1]
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      have hx := (xs[0]'(by omega)).isLt
      rw [BitVec.toNat_add, show (0xffffffff#32).toNat = 2 ^ 32 - 1 by decide,
        show (0#32).toNat = 0 by decide] at hn
      exact BitVec.eq_of_toNat_eq (by rw [show (1#32).toNat = 1 by decide]; omega)
    · intro h; rw [h]; decide
  refine is_one8_loop hlen hretEven hretLt hal hfit 7 1 _ _ rfl (by decide) (by decide)
    (by rw [hsub1]; exact ⟨fun h => ⟨h, fun j hj hj1 => by omega⟩, fun ⟨h, _⟩ => h⟩)
    (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_pos4])
    (by vreg_norm; exact bv32_pos7) (by vreg_norm) hxs ?_
  intro d' hdm hlp ha0'
  exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

private theorem eq8_loop {a b : BitVec 32} {xs ys : List (BitVec 32)} {retPc : Nat}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (acc : BitVec 32),
      (_hsum : k + rem = 8) → 0 < rem →
      (acc = 0#32 ↔ ∀ j (hj : j < k), xs[j]'(by omega) = ys[j]'(by omega)) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = a + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = b + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = BitVec.ofNat 32 rem →
      d.regs.get .x13 = acc →
      MemHasWords d.dmem a xs → MemHasWords d.dmem b ys →
      (∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
        d'.regs.get .x10 = (if evalWords32 xs = evalWords32 ys then 1#32 else 0#32) →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x54e⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, acc, hsum, _, hacc, hra, ha0, ha1, ha2, ha3, hxs, hys, hpost => by
    have hk : k < 8 := by omega
    refine verifyStep_lw (pc := 0x54e) (sz := 2) (rd := .x14) (rs1 := .x10) (off := 0)
      (v := xs[k]'(by omega)) (by decide)
      (by rw [ha0, bv32_add_zero_i64]; exact memHasWords_idx hxs (by rw [hxLen]; decide) (by omega))
      (by rw [ha0, bv32_add_zero_i64]; exact aligned_base_idx haAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x550) (sz := 2) (rd := .x15) (rs1 := .x11) (off := 0)
      (v := ys[k]'(by omega)) (by decide)
      (by vreg_norm; rw [ha1, bv32_add_zero_i64]
          exact memHasWords_idx hys (by rw [hyLen]; decide) (by omega))
      (by vreg_norm; rw [ha1, bv32_add_zero_i64]; exact aligned_base_idx hbAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x552) (n := 5) (pcEnd := 0x55c)
      (ops := [(0x552, .XOR .x14 .x14 .x15), (0x554, .OR .x13 .x13 .x14),
        (0x556, .ADDI .x10 .x10 (.int64 4)), (0x558, .ADDI .x11 .x11 (.int64 4)),
        (0x55a, .ADDI .x12 .x12 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x55c) (sz := 2) (tgt := 0x54e) (rs1 := .x12) (rs2 := .x0)
      (off := -14) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha2, bv32_sub_1_nat]
    let acc' := acc ||| (xs[k]'(by omega) ^^^ ys[k]'(by omega))
    have hacc' : (acc' = 0#32) ↔ ∀ j (hj : j < k + 1), xs[j]'(by omega) = ys[j]'(by omega) := by
      dsimp only [acc']
      rw [bv32_or_eq_zero_iff, bv32_xor_eq_zero_iff, hacc]
      constructor
      · intro ⟨hprev, hcur⟩ j hj
        by_cases hjk : j < k
        · exact hprev j hjk
        · have : j = k := by omega
          subst this; exact hcur
      · intro hall; exact ⟨fun j hj => hall j (by omega), hall k (by omega)⟩
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x55e) (sz := 4) (op := .SLTIU .x10 .x13 (.int64 1))
        (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x562) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      refine .done _ (hpost _ rfl (by vleaf) ?_)
      vreg_norm
      rw [ha3, sltiu_1_eq, show acc ||| (xs[k]'(by omega) ^^^ ys[k]'(by omega)) = acc' from rfl]
      have hiff : (acc' = 0#32) ↔ evalWords32 xs = evalWords32 ys := by
        rw [hacc']
        constructor
        · intro hall
          have hlist : xs = ys := List.ext_getElem (by omega) fun i h1 h2 => hall i (by omega)
          rw [hlist]
        · intro hev j hj
          have hlist : xs = ys := evalWords32_inj (by omega) hev
          subst hlist; rfl
      by_cases heq : evalWords32 xs = evalWords32 ys
      · rw [ite_eq_left heq, ite_eq_left (hiff.mpr heq)]
      · rw [ite_eq_right heq, ite_eq_right (fun h => heq (hiff.mp h))]
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine eq8_loop hxLen hyLen hretEven hretLt haAl hbAl haFit hbFit
        (r' + 1) (k + 1) _ acc' (by omega) (by omega) hacc'
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm; rw [ha1, bv32_add_4_idx]) (by vreg_norm)
        (by vreg_norm; rw [ha3]) hxs hys ?_
      intro d' hdm hlp ha0'
      exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

/-- **`eq8` (`0x54a`) Spec:** returns `1#32` iff `evalWords32 xs = evalWords32 ys` (read-only). -/
theorem eq8_spec {d : MachineData 32} {a b : BitVec 32} {xs ys : List (BitVec 32)}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = a) (ha1 : d.regs.get .x11 = b)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
      d'.regs.get .x10 = (if evalWords32 xs = evalWords32 ys then 1#32 else 0#32) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x54a⟩ := by
  refine verifyStep_aluRun (pc := 0x54a) (n := 2) (pcEnd := 0x54e)
    (ops := [(0x54a, .ADDI .x13 .x0 (.int64 0)), (0x54c, .ADDI .x12 .x0 (.int64 8))])
    (by decide) ?_
  refine eq8_loop hxLen hyLen hretEven hretLt haAl hbAl haFit hbFit 8 0 _ 0#32 rfl (by decide)
    (by simp) (by vreg_norm; exact hra) (by vreg_norm; simpa using ha0)
    (by vreg_norm; simpa using ha1) (by vreg_norm; exact bv32_pos8)
    (by vreg_norm; exact bv32_pos0) hxs hys ?_
  intro d' hdm hlp ha0'
  exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

private theorem lt8_loop {a b : BitVec 32} {xs ys : List (BitVec 32)} {retPc : Nat}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    {post : MachineState 32 → Prop} :
    ∀ (rem k : Nat) (d : MachineData 32) (bor : BitVec 32),
      k + rem = 8 → 0 < rem →
      bor = (if evalWords32 (xs.take k) < evalWords32 (ys.take k) then 1#32 else 0#32) →
      d.regs.get .x1 = BitVec.ofNat 32 retPc →
      d.regs.get .x10 = a + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x11 = b + BitVec.ofNat 32 (4 * k) →
      d.regs.get .x12 = BitVec.ofNat 32 rem →
      d.regs.get .x5 = bor →
      MemHasWords d.dmem a xs → MemHasWords d.dmem b ys →
      (∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
        d'.regs.get .x10 = (if evalWords32 xs < evalWords32 ys then 1#32 else 0#32) →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x568⟩
  | 0, _, _, _, _, hpos, _, _, _, _, _, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, k, d, bor, hsum, _, hbor, hra, ha0, ha1, ha2, ht0, hxs, hys, hpost => by
    have hk : k < 8 := by omega
    let xk := xs[k]'(by omega)
    let yk := ys[k]'(by omega)
    refine verifyStep_lw (pc := 0x568) (sz := 2) (rd := .x13) (rs1 := .x10) (off := 0)
      (v := xk) (by decide)
      (by rw [ha0, bv32_add_zero_i64]; exact memHasWords_idx hxs (by rw [hxLen]; decide) (by omega))
      (by rw [ha0, bv32_add_zero_i64]; exact aligned_base_idx haAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x56a) (sz := 2) (rd := .x14) (rs1 := .x11) (off := 0)
      (v := yk) (by decide)
      (by vreg_norm; rw [ha1, bv32_add_zero_i64]
          exact memHasWords_idx hys (by rw [hyLen]; decide) (by omega))
      (by vreg_norm; rw [ha1, bv32_add_zero_i64]; exact aligned_base_idx hbAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x56c) (n := 7) (pcEnd := 0x580)
      (ops := [(0x56c, .SLTU .x15 .x13 .x5), (0x570, .SUB .x13 .x13 .x5),
        (0x574, .SLTU .x5 .x13 .x14), (0x578, .ADD .x5 .x5 .x15),
        (0x57a, .ADDI .x10 .x10 (.int64 4)), (0x57c, .ADDI .x11 .x11 (.int64 4)),
        (0x57e, .ADDI .x12 .x12 (.int64 (-1)))]) (by decide) ?_
    refine verifyStep_bne (pc := 0x580) (sz := 2) (tgt := 0x568) (rs1 := .x12) (rs2 := .x0)
      (off := -24) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ha2, bv32_sub_1_nat]
    have hborLe : bor.toNat ≤ 1 := by rw [hbor]; split <;> decide
    have ⟨hboutLe, hboutEq⟩ := u32_sub_borrow_full_spec xk yk bor hborLe
    let bor' : BitVec 32 :=
      (if (xk - bor).ult yk then 1#32 else 0#32) + (if xk.ult bor then 1#32 else 0#32)
    have hbor'Eq : bor' =
        (if evalWords32 (xs.take (k + 1)) < evalWords32 (ys.take (k + 1)) then 1#32 else 0#32) := by
      have hcomm : bor' = (if xk.ult bor then 1#32 else 0#32) +
          (if (xk - bor).ult yk then 1#32 else 0#32) := BitVec.add_comm ..
      rw [hcomm, evalWords32_take_succ (by omega : k < xs.length),
        evalWords32_take_succ (by omega : k < ys.length)]
      have htx : evalWords32 (xs.take k) < 2 ^ (32 * k) := by
        simpa [List.length_take_of_le (by omega : k ≤ xs.length)] using
          evalWords32_lt_pow (xs.take k)
      have hty : evalWords32 (ys.take k) < 2 ^ (32 * k) := by
        simpa [List.length_take_of_le (by omega : k ≤ ys.length)] using
          evalWords32_lt_pow (ys.take k)
      have hpow : 0 < 2 ^ (32 * k) := Nat.two_pow_pos _
      have hdlt : (xk - bor - yk).toNat < 2 ^ 32 := (xk - bor - yk).isLt
      have hbn : bor.toNat =
          if evalWords32 (xs.take k) < evalWords32 (ys.take k) then 1 else 0 := by
        rw [hbor]; split <;> decide
      by_cases hlt1 : evalWords32 (xs.take k) + xk.toNat * 2 ^ (32 * k) <
          evalWords32 (ys.take k) + yk.toNat * 2 ^ (32 * k)
      · rw [ite_eq_left hlt1]
        have h1 : xk.toNat < yk.toNat + bor.toNat := by
          by_cases hxy : xk.toNat < yk.toNat
          · omega
          · by_cases heq : xk.toNat = yk.toNat
            · rw [heq] at hlt1
              have hltPrev : evalWords32 (xs.take k) < evalWords32 (ys.take k) := by omega
              rw [hbn, ite_eq_left hltPrev]; omega
            · have hmul : (yk.toNat + 1) * 2 ^ (32 * k) ≤ xk.toNat * 2 ^ (32 * k) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        have hbout1 : ((if xk.ult bor then 1#32 else 0#32) +
            (if (xk - bor).ult yk then 1#32 else 0#32)).toNat = 1 := by omega
        exact BitVec.eq_of_toNat_eq (by rw [hbout1]; rfl)
      · rw [ite_eq_right hlt1]
        have h2 : yk.toNat + bor.toNat ≤ xk.toNat := by
          by_cases hxy : yk.toNat < xk.toNat
          · omega
          · by_cases heq : xk.toNat = yk.toNat
            · rw [heq] at hlt1
              have hgePrev : ¬ evalWords32 (xs.take k) < evalWords32 (ys.take k) := by omega
              rw [hbn, ite_eq_right hgePrev]; omega
            · have hmul : (xk.toNat + 1) * 2 ^ (32 * k) ≤ yk.toNat * 2 ^ (32 * k) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        have hbout0 : ((if xk.ult bor then 1#32 else 0#32) +
            (if (xk - bor).ult yk then 1#32 else 0#32)).toNat = 0 := by omega
        exact BitVec.eq_of_toNat_eq (by rw [hbout0]; rfl)
    cases rem with
    | zero =>
      simp only [not_true_eq_false, ↓reduceIte]
      refine verifyStep_alu (pc := 0x582) (sz := 2) (op := .ADD .x10 .x0 .x5) (by decide) rfl ?_
      refine verifyStep_jalr0 (pc := 0x584) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
        (by decide) (by vreg_norm; exact hra) hretEven hretLt ?_
      refine .done _ (hpost _ rfl (by vleaf) ?_)
      vreg_norm
      rw [ht0]
      have hk1 : k + 1 = 8 := by omega
      rw [show List.take (k + 1) xs = xs from List.take_of_length_le (by omega),
        show List.take (k + 1) ys = ys from List.take_of_length_le (by omega)] at hbor'Eq
      exact hbor'Eq
    | succ r' =>
      have hne : BitVec.ofNat 32 (r' + 1) ≠ 0#32 := bv32_ofNat_ne_zero (by omega) (by omega)
      simp only [hne, not_false_eq_true, ↓reduceIte]
      refine lt8_loop hxLen hyLen hretEven hretLt haAl hbAl haFit hbFit
        (r' + 1) (k + 1) _ bor' (by omega) (by omega) hbor'Eq
        (by vreg_norm; exact hra) (by vreg_norm; rw [ha0, bv32_add_4_idx])
        (by vreg_norm; rw [ha1, bv32_add_4_idx]) (by vreg_norm)
        (by vreg_norm; rw [ht0]) hxs hys ?_
      intro d' hdm hlp ha0'
      exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

/-- **`lt8` (`0x564`) Spec:** returns `1#32` iff `evalWords32 xs < evalWords32 ys` (read-only). -/
theorem lt8_spec {d : MachineData 32} {a b : BitVec 32} {xs ys : List (BitVec 32)}
    {retPc : Nat} {post : MachineState 32 → Prop}
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (hbAl : b.toNat % 4 = 0)
    (haFit : a.toNat + 32 ≤ 2 ^ 32) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc)
    (ha0 : d.regs.get .x10 = a) (ha1 : d.regs.get .x11 = b)
    (hxs : MemHasWords d.dmem a xs) (hys : MemHasWords d.dmem b ys)
    (hpost : ∀ d' : MachineData 32, d'.dmem = d.dmem → LeafRegsPres d d' →
      d'.regs.get .x10 = (if evalWords32 xs < evalWords32 ys then 1#32 else 0#32) →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x564⟩ := by
  refine verifyStep_aluRun (pc := 0x564) (n := 2) (pcEnd := 0x568)
    (ops := [(0x564, .ADDI .x5 .x0 (.int64 0)), (0x566, .ADDI .x12 .x0 (.int64 8))])
    (by decide) ?_
  refine lt8_loop hxLen hyLen hretEven hretLt haAl hbAl haFit hbFit 8 0 _ 0#32 rfl (by decide)
    (by simp [evalWords32_nil]) (by vreg_norm; exact hra) (by vreg_norm; simpa using ha0)
    (by vreg_norm; simpa using ha1) (by vreg_norm; exact bv32_pos8)
    (by vreg_norm; exact bv32_pos0) hxs hys ?_
  intro d' hdm hlp ha0'
  exact hpost d' hdm (leafRegsPres_trans (by vleaf) hlp) ha0'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
