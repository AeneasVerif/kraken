/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedField
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Shared `fe_add`, `fe_sub`, `fe_cneg_p`, & `lut8_cneg` CT Proofs (`Ecdsa4Bio.SharedFieldOps`)

Completes the shared field-arithmetic subroutine suite verified **ONCE** for all 4 cores
(`p256_4core_c{0,1,2,3}`) over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`),
`Kraken.SeparationMem`, `Kraken.tailrec_loop`, and `P256FieldMath`:
1. `lazy_fold_sub_reg_ct` (`0x0008`),
2. `fe_add_ct` (`0x0074`, alias-safe, `P256FieldMath.feLazyAdd_spec`),
3. `fe_sub_ct` (`0x00c0`, alias-safe, `P256FieldMath.feLazySub_spec`),
4. `fe_cneg_p_ct` & `lut8_cneg_ct` (`sharedCnegLutImg`, `P256FieldMath.feCnegP_spec`, `O1_LUT8`
   `fetchPcsOfLeak`-uniform timing-CT).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Branch Rule (`byteStepCT_bne_step`) & `lazy_fold_sub_reg_ct` (`0x0008`) -/

/-- Exact 1-step `BNE rs1, rs2, imm` rule for `byteStepCT` (both taken and fallthrough). -/
theorem byteStepCT_bne_step {img : ByteArray} {base : BitVec 32} {off sz tgtOff : Nat}
    {rs1 rs2 : Reg} {imm : Int64}
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr : LeakTrace 32}
    {Q : MachineStateCT 32 → Prop}
    (hfd : fetchDecode Config.rv32imc img base (pcAt base off) =
      some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (htgt : base + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 tgtOff)
    (heven : (base + BitVec.ofNat 32 tgtOff).toNat % 2 = 0)
    (hTaken : rf.get rs1 ≠ rf.get rs2 →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base tgtOff⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch true]⟩)
    (hFall : rf.get rs1 = rf.get rs2 →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
        ⟨⟨⟨rf, dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz, .branch false]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ := by
  have hbranch : (pcAt base off + imm).toBitVec.setWidth 32 = base + BitVec.ofNat 32 tgtOff := by
    rw [← htgt]
    unfold pcAt
    generalize base + BitVec.ofNat 32 off = a
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
    have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, Nat.mod_eq_of_lt ha]
  refine byteStepCT_fetch_step hfd ?_
  kstep_clean_norm
  simp only [↓reduceIte, pcAt_setWidth32]
  by_cases hne : rf.get rs1 = rf.get rs2
  · have hbf : (rf.get rs1 != rf.get rs2) = false := by simp [hne]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, pcAt_add]
    exact hFall hne
  · have hbt : (rf.get rs1 != rf.get rs2) = true := bne_iff_ne.mpr hne
    simp only [hbt, ↓reduceIte]
    rw [hbranch]
    simp only [heven, ↓reduceIte, Kraken.Effects.All]
    exact hTaken hne

/-- Public `CtProfile.bao1x` leakage trace of `.Llazy_fold_sub_reg` (`0x0008..0x0058`). -/
def lazyFoldSubLeak (a0 ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0008#32 4, .fetch 0x000c#32 2, .fetch 0x000e#32 2, .store a0 .W32
  , .fetch 0x0010#32 4, .fetch 0x0014#32 2, .fetch 0x0016#32 2, .store (a0 + 4#32) .W32
  , .fetch 0x0018#32 4, .fetch 0x001c#32 4, .fetch 0x0020#32 4
  , .fetch 0x0024#32 4, .store (a0 + 8#32) .W32, .fetch 0x0028#32 4, .fetch 0x002c#32 4
  , .fetch 0x0030#32 2, .store (a0 + 12#32) .W32, .fetch 0x0032#32 4, .fetch 0x0036#32 4
  , .fetch 0x003a#32 2, .store (a0 + 16#32) .W32, .fetch 0x003c#32 4, .fetch 0x0040#32 4
  , .fetch 0x0044#32 2, .store (a0 + 20#32) .W32, .fetch 0x0046#32 2
  , .fetch 0x0048#32 4, .fetch 0x004c#32 4, .fetch 0x0050#32 2, .store (a0 + 24#32) .W32
  , .fetch 0x0052#32 2, .fetch 0x0054#32 2, .fetch 0x0056#32 2, .store (a0 + 28#32) .W32
  , .fetch 0x0058#32 2, .jalr ra ]

private theorem wordsAt8_eq_sep' (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    WordsAt a [w0, w1, w2, w3, w4, w5, w6, w7] =
      Eq ((UInt32.ofBitVec w0).At a) ⋆
      (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
      (Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      (Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆
      (Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      (Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆
      (Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      (Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ Eq (([] : List UInt8).At (a + 32#32))))))))) := by
  simp only [WordsAt, BitVec.add_assoc]; rfl

private theorem sharedField_fit' :
    (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
  rw [sharedFieldWords_length]; decide

/-- **Shared `.Llazy_fold_sub_reg` (`0x0008`) CT Theorem:**
folds `(U - k * Delta) mod 2^256` into `WordsAt a0`, preserves `a0`, `ra`, `sp`, `t0`, `t1`, `t2`,
and returns via `ret`. -/
theorem lazy_fold_sub_reg_ct {a0 ra k : BitVec 32} {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (holdLen : old.length = 8)
    (ha0 : rf0.get .a0 = a0) (hra : rf0.get .ra = ra) (hk : rf0.get .a5 = k)
    (hs0 : rf0.get .s0 = u0) (hs1 : rf0.get .s1 = u1) (hgp : rf0.get .gp = u2)
    (htp : rf0.get .tp = u3) (h26 : rf0.get .x26 = u4) (h27 : rf0.get .x27 = u5)
    (ha1 : rf0.get .a1 = u6) (ha2 : rf0.get .a2 = u7)
    (hal : isAligned .W32 a0 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 k) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a2 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ lazyFoldSubLeak a0 ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0⟩, tr0⟩ := by
  match old, holdLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_eq_sep'] at hmem
    have hchk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0) lazyFoldSubBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 0) sharedField_fit' (by
        decide) (by
        decide +kernel)
    have hretFd : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 80) =
        some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 40) sharedField_fit' (by decide) (by decide +kernel)
    have al4 : ∀ n : Nat, n % 4 = 0 → isAligned .W32 (a0 + BitVec.ofNat 32 n) = true :=
      fun n hn => isAligned_w32_add hal n hn
    let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32; let o0 := u0 - k
    let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32; let o1 := u1 - b0
    let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32; let o2 := u2 - b1
    let c2 := k - b2
    let o3 := u3 + c2; let c3 : BitVec 32 := if o3.ult c2 then 1#32 else 0#32
    let o4 := u4 + c3; let c4 : BitVec 32 := if o4.ult c3 then 1#32 else 0#32
    let o5 := u5 + c4; let c5 : BitVec 32 := if o5.ult c4 then 1#32 else 0#32
    let c5k := c5 + k
    let o6 := u6 + c5k; let c6 : BitVec 32 := if o6.ult c5k then 1#32 else 0#32
    let d7 := c6 - k; let o7 := u7 + d7
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hchk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 80 ∧
        (st.ms.data.dmem =⋆ WordsAt a0 [o0, o1, o2, o3, o4, o5, o6, o7] ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a2 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ (lazyFoldSubLeak a0 ra).take 34) ?_) ?_
    · unfold lazyFoldSubBody
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
      have h12i : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
      have h16i : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
      have h20i : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
      have h24i : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
      have h28i : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
      refine sl_sltu (v := b0) (by rw [hs0, hk]) fun r1 hr1 => ?_
      have hr1o : ∀ r, r ≠ .a4 → r1.get r = rf0.get r := fun r h => by
        rw [hr1, RegFile.get_set_of_ne _ h.symm]
      refine sl_sub (v := o0) (by rw [hr1o .s0 (by decide), hs0, hr1o .a5 (by decide),
        hk]) fun r2 hr2 => ?_
      have hr2o : ∀ r, r ≠ .s0 → r ≠ .a4 → r2.get r = rf0.get r := fun r h0 h4 => by
        rw [hr2, RegFile.get_set_of_ne _ h0.symm, hr1o r h4]
      refine sl_sw (a := a0) (val := o0) (old := w0)
        (by rw [hr2o .a0 (by decide) (by decide), ha0, h0i, BitVec.add_zero])
        (by rw [hr2, RegFile.get_set_same _ (by decide)])
        (by ecancel) hal fun dm1 hdm1 => ?_; clear hmem
      refine sl_sltu (v := b1) (by
        rw [hr2o .s1 (by decide) (by decide), hs1, hr2, RegFile.get_set_of_ne _ (by decide),
          hr1, RegFile.get_set_same _ (by decide)]) fun r3 hr3 => ?_
      refine sl_sub (v := o1) (by
        rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2o .s1 (by decide) (by decide), hs1,
          RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
          hr1, RegFile.get_set_same _ (by decide)]) fun r4 hr4 => ?_
      have hr4o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .a3 → r ≠ .a4 → r4.get r = rf0.get r :=
        fun r h0 h1 h3 h4 => by
          rw [hr4, RegFile.get_set_of_ne _ h1.symm, hr3, RegFile.get_set_of_ne _ h3.symm,
            hr2o r h0 h4]
      refine sl_sw (a := a0 + 4#32) (val := o1) (old := w1)
        (by rw [hr4o .a0 (by decide) (by decide) (by decide) (by decide), ha0, h4i])
        (by rw [hr4, RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 4 (by decide)) fun dm2 hdm2 => ?_; clear hdm1
      refine sl_sltu (v := b2) (by
        rw [hr4o .gp (by decide) (by decide) (by decide) (by decide), hgp,
          hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide)])
        fun r5 hr5 => ?_
      refine sl_sub (v := o2) (by
        rw [hr5, RegFile.get_set_of_ne _ (by decide),
          hr4o .gp (by decide) (by decide) (by decide) (by decide), hgp,
          RegFile.get_set_of_ne _ (by decide), hr4, RegFile.get_set_of_ne _ (by decide),
          hr3, RegFile.get_set_same _ (by decide)]) fun r6 hr6 => ?_
      refine sl_sub (v := c2) (by
        rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
          hr4o .a5 (by decide) (by decide) (by decide) (by decide), hk,
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
        fun r7 hr7 => ?_
      have hr7o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r7.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr7, RegFile.get_set_of_ne _ h4.symm, hr6, RegFile.get_set_of_ne _ hg.symm,
            hr5, RegFile.get_set_of_ne _ h4.symm, hr4o r h0 h1 h3 h4]
      refine sl_sw (a := a0 + 8#32) (val := o2) (old := w2)
        (by rw [hr7o .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, h8i])
        (by rw [hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 8 (by decide)) fun dm3 hdm3 => ?_; clear hdm2
      refine sl_add (v := o3) (by
        rw [hr7o .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp,
          hr7, RegFile.get_set_same _ (by decide)]) fun r8 hr8 => ?_
      refine sl_sltu (v := c3) (by
        rw [hr8, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr7, RegFile.get_set_same _ (by decide)]) fun r9 hr9 => ?_
      have hr9o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r9.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr9, RegFile.get_set_of_ne _ h4.symm, hr8, RegFile.get_set_of_ne _ h3.symm,
            hr7o r h0 h1 hg h3 h4]
      refine sl_sw (a := a0 + 12#32) (val := o3) (old := w3)
        (by rw [hr9o .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, h12i])
        (by rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 12 (by decide)) fun dm4 hdm4 => ?_; clear hdm3
      refine sl_add (v := o4) (by
        rw [hr9o .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26,
          hr9, RegFile.get_set_same _ (by decide)]) fun r10 hr10 => ?_
      refine sl_sltu (v := c4) (by
        rw [hr10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr9, RegFile.get_set_same _ (by decide)]) fun r11 hr11 => ?_
      have hr11o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r11.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr11, RegFile.get_set_of_ne _ h4.symm, hr10, RegFile.get_set_of_ne _ h3.symm,
            hr9o r h0 h1 hg h3 h4]
      refine sl_sw (a := a0 + 16#32) (val := o4) (old := w4)
        (by rw [hr11o .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, h16i])
        (by rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10,
          RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 16 (by decide)) fun dm5 hdm5 => ?_; clear hdm4
      refine sl_add (v := o5) (by
        rw [hr11o .x27 (by decide) (by decide) (by decide) (by decide) (by decide), h27,
          hr11, RegFile.get_set_same _ (by decide)]) fun r12 hr12 => ?_
      refine sl_sltu (v := c5) (by
        rw [hr12, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr11, RegFile.get_set_same _ (by decide)]) fun r13 hr13 => ?_
      have hr13o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r13.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr13, RegFile.get_set_of_ne _ h4.symm, hr12, RegFile.get_set_of_ne _ h3.symm,
            hr11o r h0 h1 hg h3 h4]
      refine sl_sw (a := a0 + 20#32) (val := o5) (old := w5)
        (by rw [hr13o .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, h20i])
        (by rw [hr13, RegFile.get_set_of_ne _ (by decide), hr12,
          RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 20 (by decide)) fun dm6 hdm6 => ?_; clear hdm5
      refine sl_add (v := c5k) (by
        rw [hr13o .a5 (by decide) (by decide) (by decide) (by decide) (by decide), hk,
          hr13, RegFile.get_set_same _ (by decide)]) fun r14 hr14 => ?_
      have hr14o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r14.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr14, RegFile.get_set_of_ne _ h4.symm, hr13o r h0 h1 hg h3 h4]
      refine sl_add (v := o6) (by
        rw [hr14o .a1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1,
          hr14, RegFile.get_set_same _ (by decide)]) fun r15 hr15 => ?_
      refine sl_sltu (v := c6) (by
        rw [hr15, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr14, RegFile.get_set_same _ (by decide)]) fun r16 hr16 => ?_
      have hr16o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r16.get r = rf0.get r :=
        fun r h0 h1 hg h3 h4 => by
          rw [hr16, RegFile.get_set_of_ne _ h4.symm, hr15, RegFile.get_set_of_ne _ h3.symm,
            hr14o r h0 h1 hg h3 h4]
      refine sl_sw (a := a0 + 24#32) (val := o6) (old := w6)
        (by rw [hr16o .a0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0, h24i])
        (by rw [hr16, RegFile.get_set_of_ne _ (by decide), hr15,
          RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 24 (by decide)) fun dm7 hdm7 => ?_; clear hdm6
      refine sl_sub (v := d7) (by
        rw [hr16o .a5 (by decide) (by decide) (by decide) (by decide) (by decide), hk,
          hr16, RegFile.get_set_same _ (by decide)]) fun r17 hr17 => ?_
      refine sl_add (v := o7) (by
        rw [hr17, RegFile.get_set_of_ne _ (by decide),
          hr16o .a2 (by decide) (by decide) (by decide) (by decide) (by decide), ha2,
          RegFile.get_set_same _ (by decide)]) fun r18 hr18 => ?_
      have hr18o : ∀ r, r ≠ .s0 → r ≠ .s1 → r ≠ .gp → r ≠ .a3 → r ≠ .a4 → r ≠ .a2 →
          r18.get r = rf0.get r := fun r h0 h1 hg h3 h4 h2 => by
        rw [hr18, RegFile.get_set_of_ne _ h2.symm, hr17, RegFile.get_set_of_ne _ h4.symm,
          hr16o r h0 h1 hg h3 h4]
      refine sl_sw (a := a0 + 28#32) (val := o7) (old := w7)
        (by rw [hr18o .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ha0, h28i])
        (by rw [hr18, RegFile.get_set_same _ (by decide)])
        (by ecancel) (al4 28 (by decide)) fun dm8 hdm8 => ?_; clear hdm7
      refine execStraightLineCT_nil ⟨rfl, ?_,
        (hr18o .a0 (by
          decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)).trans ha0,
        hr18o, ?_⟩
      · rw [wordsAt8_eq_sep']; ecancel
      · simp only [lazyFoldSubLeak, List.take, List.append_assoc, List.cons_append,
          List.nil_append, BitVec.add_zero]
        rfl
    · rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨rfl, hdm, ha0', hoth, htr1⟩
      exact byteStepCT_jr_done hretFd
        ((hoth .ra (by
          decide) (by decide) (by decide) (by decide) (by decide) (by
          decide)).trans hra)
        hraEven
        ⟨rfl, hdm, ha0', hoth, by
          dsimp only at htr1 ⊢
          rw [htr1]; simp only [lazyFoldSubLeak, List.take, List.append_assoc, List.cons_append,
            List.nil_append]; rfl⟩

/-! ## 2. Shared `fe_add` (`0x0074`, Alias-Safe, `P256FieldMath.feLazyAdd_spec`) -/

/-- Exact 1-limb add-with-carry matching `.Lla_lp` (`a5 = y + cin; s0 = sltu(a5, cin);`
`a3 = x + a5; t0 = sltu(a3, a5) + s0`). -/
def adc1 (x y cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t := y + cin
  let c1 : BitVec 32 := if t.ult cin then 1#32 else 0#32
  let s := x + t
  let c2 : BitVec 32 := if s.ult t then 1#32 else 0#32
  (s, c2 + c1)

theorem adc1_spec (x y cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    (adc1 x y cin).1.toNat + 2 ^ 32 * (adc1 x y cin).2.toNat = x.toNat + y.toNat + cin.toNat ∧
    (adc1 x y cin).2.toNat ≤ 1 := by
  have ⟨h1, hc1⟩ := u32_add_carry_spec cin y; rw [BitVec.add_comm] at h1 hc1
  have ⟨h2, hc2⟩ := u32_add_carry_spec (y + cin) x; rw [BitVec.add_comm] at h2 hc2
  dsimp only [adc1]
  let c1 : BitVec 32 := if (y + cin).ult cin then 1#32 else 0#32
  let c2 : BitVec 32 := if (x + (y + cin)).ult (y + cin) then 1#32 else 0#32
  have hle : c2.toNat + c1.toNat ≤ 1 := by
    have hx := x.isLt; have hy := y.isLt; have ht := (y + cin).isLt; have hs := (x + (y + cin)).isLt
    dsimp only [c1, c2]; omega
  have hadd : (c2 + c1).toNat = c2.toNat + c1.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [hadd]; dsimp only [c1, c2] at hle ⊢; omega

/-- 20-instruction body of `.Lla_lp` (`0x0078..0x00a8`) before `bnez a4, 0x78`. -/
def feAddLoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩), (4, ⟨.SLTU .s0 .a5 .t0⟩)
  , (2, ⟨.ADD .a3 .a3 .a5⟩), (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.LW .a5 ⟨.a2, .int64 4⟩⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩), (4, ⟨.SLTU .s0 .a5 .t0⟩)
  , (2, ⟨.ADD .a3 .a3 .a5⟩), (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (2, ⟨.ADDI .a1 .a1 (.int64 8)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 8)⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 8)⟩), (2, ⟨.ADDI .a4 .a4 (.int64 (-1))⟩) ]

/-- 2-instruction prologue (`0x0074..0x0078`) and 3-instruction fold-k block (`0x00b0..0x00bc`). -/
noncomputable def feAddPrologue : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a4 .x0 (.int64 4)⟩) ]

def feAddCalcK : List (Nat × Instr) :=
  [ (4, ⟨.ADD .a3 .a2 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩), (4, ⟨.ADD .a5 .t0 .a4⟩) ]

theorem feAdd_streams_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 54) feAddPrologue = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 56) feAddLoopBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 80) [(2,
      ⟨.BNE .a4 .x0 (.int64 (-48))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 81) [(2,
      ⟨.ADDI .a0 .a0 (.int64 (-32))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 82) [(4,
      ⟨.JAL .t2 (.int64 (-82))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 84) feAddCalcK = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 90) [(2,
      ⟨.JAL .x0 (.int64 168)⟩)] = true := by
  decide +kernel

/-- Exact 8-limb ripple addition + lazy fold matching `fe_add`. -/
def feAddWords (xs ys : List (BitVec 32)) : List (BitVec 32) :=
  let (u0, c0) := adc1 (xs.getD 0 0#32) (ys.getD 0 0#32) 0#32
  let (u1, c1) := adc1 (xs.getD 1 0#32) (ys.getD 1 0#32) c0
  let (u2, c2) := adc1 (xs.getD 2 0#32) (ys.getD 2 0#32) c1
  let (u3, c3) := adc1 (xs.getD 3 0#32) (ys.getD 3 0#32) c2
  let (u4, c4) := adc1 (xs.getD 4 0#32) (ys.getD 4 0#32) c3
  let (u5, c5) := adc1 (xs.getD 5 0#32) (ys.getD 5 0#32) c4
  let (u6, c6) := adc1 (xs.getD 6 0#32) (ys.getD 6 0#32) c5
  let (u7, c7) := adc1 (xs.getD 7 0#32) (ys.getD 7 0#32) c6
  let h : BitVec 32 := if (u7 + c7).ult c7 then 1#32 else 0#32
  lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 (c7 + h)

/-- Exact mathematical theorem: `evalWords32 (feAddWords xs ys) = feLazyAdd (evalWords32 xs)
(evalWords32 ys)`. -/
theorem evalWords32_feAddWords {xs ys : List (BitVec 32)} (hx : xs.length = 8) (hy : ys.length =
  8) :
    evalWords32 (feAddWords xs ys) = feLazyAdd (evalWords32 xs) (evalWords32 ys) ∧
    evalWords32 (feAddWords xs ys) < 2 ^ 256 ∧
    evalWords32 (feAddWords xs ys) % p256 = (evalWords32 xs + evalWords32 ys) % p256 := by
  match xs, hx, ys, hy with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _, [y0, y1, y2, y3, y4, y5, y6, y7], _ =>
    rcases p0 : adc1 x0 y0 0#32 with ⟨u0, c0⟩
    have ⟨h0, hc0⟩ := adc1_spec x0 y0 0#32 (by decide); rw [p0] at h0 hc0
    rcases p1 : adc1 x1 y1 c0 with ⟨u1, c1⟩
    have ⟨h1, hc1⟩ := adc1_spec x1 y1 c0 hc0; rw [p1] at h1 hc1
    rcases p2 : adc1 x2 y2 c1 with ⟨u2, c2⟩
    have ⟨h2, hc2⟩ := adc1_spec x2 y2 c1 hc1; rw [p2] at h2 hc2
    rcases p3 : adc1 x3 y3 c2 with ⟨u3, c3⟩
    have ⟨h3, hc3⟩ := adc1_spec x3 y3 c2 hc2; rw [p3] at h3 hc3
    rcases p4 : adc1 x4 y4 c3 with ⟨u4, c4⟩
    have ⟨h4, hc4⟩ := adc1_spec x4 y4 c3 hc3; rw [p4] at h4 hc4
    rcases p5 : adc1 x5 y5 c4 with ⟨u5, c5⟩
    have ⟨h5, hc5⟩ := adc1_spec x5 y5 c4 hc4; rw [p5] at h5 hc5
    rcases p6 : adc1 x6 y6 c5 with ⟨u6, c6⟩
    have ⟨h6, hc6⟩ := adc1_spec x6 y6 c5 hc5; rw [p6] at h6 hc6
    rcases p7 : adc1 x7 y7 c6 with ⟨u7, c7⟩
    have ⟨h7, hc7⟩ := adc1_spec x7 y7 c6 hc6; rw [p7] at h7 hc7
    let h : BitVec 32 := if (u7 + c7).ult c7 then 1#32 else 0#32
    have ⟨hh, hhc⟩ : (u7 + c7).toNat + 2 ^ 32 * h.toNat = u7.toNat + c7.toNat ∧ h.toNat ≤ 1 := by
      have ha := u32_add_carry_spec c7 u7; rw [BitVec.add_comm] at ha
      exact ⟨by dsimp only [h]; omega, ha.2⟩
    have hkNat : (c7 + h).toNat = c7.toNat + h.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hc7 hhc)
        (by decide))
    have hsum : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * c7.toNat =
        evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] + evalWords32 [y0, y1, y2, y3, y4, y5, y6,
          y7] := by
      have h0' : u0.toNat + 2 ^ 32 * c0.toNat = x0.toNat + y0.toNat := by simpa using h0
      have e0 : (u0.toNat : Int) + (2 ^ 32 : Int) * c0.toNat = x0.toNat + y0.toNat := by
        exact_mod_cast h0'
      have e1 : (u1.toNat : Int) + (2 ^ 32 : Int) * c1.toNat = x1.toNat + y1.toNat + c0.toNat := by
        exact_mod_cast h1
      have e2 : (u2.toNat : Int) + (2 ^ 32 : Int) * c2.toNat = x2.toNat + y2.toNat + c1.toNat := by
        exact_mod_cast h2
      have e3 : (u3.toNat : Int) + (2 ^ 32 : Int) * c3.toNat = x3.toNat + y3.toNat + c2.toNat := by
        exact_mod_cast h3
      have e4 : (u4.toNat : Int) + (2 ^ 32 : Int) * c4.toNat = x4.toNat + y4.toNat + c3.toNat := by
        exact_mod_cast h4
      have e5 : (u5.toNat : Int) + (2 ^ 32 : Int) * c5.toNat = x5.toNat + y5.toNat + c4.toNat := by
        exact_mod_cast h5
      have e6 : (u6.toNat : Int) + (2 ^ 32 : Int) * c6.toNat = x6.toNat + y6.toNat + c5.toNat := by
        exact_mod_cast h6
      have e7 : (u7.toNat : Int) + (2 ^ 32 : Int) * c7.toNat = x7.toNat + y7.toNat + c6.toNat := by
        exact_mod_cast h7
      have hI : ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * c7.toNat : Nat) : Int) =
          ((evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] + evalWords32 [y0, y1, y2, y3, y4, y5, y6,
            y7] : Nat) : Int) := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
          Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
        rw [show (2 ^ 256 : Int) = (2 ^ 32 : Int) ^ 8 by rw [← Int.pow_mul]]
        generalize (2 ^ 32 : Int) = B at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
        grobner
      exact_mod_cast hI
    have hUlt : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hUeq : (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] +
        evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) % 2 ^ 256 =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
      rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hUlt]
    have hCeq : (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] +
        evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) / 2 ^ 256 = c7.toNat := by
      rw [← hsum, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hUlt, Nat.zero_add]
    have hU7eq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 = u7.toNat := by
      have hlo : evalWords32 [u0, u1, u2, u3, u4, u5, u6] < 2 ^ 224 :=
        evalWords32_lt_pow [u0, u1, u2, u3, u4, u5, u6]
      have hsp := evalWords32_append [u0, u1, u2, u3, u4, u5, u6] [u7]
      rw [show [u0, u1, u2, u3, u4, u5, u6] ++ [u7] = [u0, u1, u2, u3, u4, u5, u6, u7] from rfl,
          show [u0, u1, u2, u3, u4, u5, u6].length = 7 from rfl,
          show 32 * 7 = 224 from rfl,
          show evalWords32 [u7] = u7.toNat from by simp [evalWords32_cons, evalWords32_nil]] at hsp
      rw [hsp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlo,
        Nat.zero_add]
    have hHeq : (if 2 ^ 32 ≤ u7.toNat + c7.toNat then 1 else 0) = h.toNat := by
      have hu7 := (u7 + c7).isLt; dsimp only [h] at hh hhc ⊢
      split <;> omega
    have hKeq : feLazyAddK (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7])
        (evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) = (c7 + h).toNat := by
      dsimp only [feLazyAddK]; rw [hUeq, hCeq, hU7eq, hHeq, hkNat]
    have hkle4 : (c7 + h).toNat ≤ 4 := by
      rw [hkNat]; exact Nat.le_trans (Nat.add_le_add hc7 hhc) (by decide)
    have hEq : evalWords32 (feAddWords [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5,
      y6, y7]) =
        feLazyAdd (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7])
          (evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) := by
      have hFold : feAddWords [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] =
          lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 (c7 + h) := by
        simp only [feAddWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, p0, p1, p2, p3, p4, p5, p6, p7, h]
      rw [hFold, evalWords32_lazyFoldAddWords _ _ _ _ _ _ _ _ _ hkle4, ← hKeq]
      dsimp only [feLazyAdd]; rw [hUeq]
    have hSpec := feLazyAdd_spec (evalWords32_8_lt (ws := [x0, x1, x2, x3, x4, x5, x6, x7]) rfl)
      (evalWords32_8_lt (ws := [y0, y1, y2, y3, y4, y5, y6, y7]) rfl)
    exact ⟨hEq, by rw [hEq]; exact hSpec.2.1, by rw [hEq]; exact hSpec.2.2.2⟩

/-- One 2-limb `.Lla_lp` iteration leakage (`0x78..0xa8`) for iteration index `k ∈ {0,1,2,3}`. -/
def feAddIterLeak (a0 a1 a2 : BitVec 32) (k : Nat) (cont : Bool) : LeakTrace 32 :=
  let o := BitVec.ofNat 32 (8 * k)
  let o4 := BitVec.ofNat 32 (8 * k + 4)
  [ .fetch 0x0078#32 2, .load (a1 + o) .W32, .fetch 0x007a#32 2, .load (a2 + o) .W32
  , .fetch 0x007c#32 2, .fetch 0x007e#32 4, .fetch 0x0082#32 2, .fetch 0x0084#32 4
  , .fetch 0x0088#32 2, .store (a0 + o) .W32, .fetch 0x008a#32 2
  , .fetch 0x008c#32 2, .load (a1 + o4) .W32, .fetch 0x008e#32 2, .load (a2 + o4) .W32
  , .fetch 0x0090#32 2, .fetch 0x0092#32 4, .fetch 0x0096#32 2, .fetch 0x0098#32 4
  , .fetch 0x009c#32 2, .store (a0 + o4) .W32, .fetch 0x009e#32 2
  , .fetch 0x00a0#32 2, .fetch 0x00a2#32 2, .fetch 0x00a4#32 2, .fetch 0x00a6#32 2
  , .fetch 0x00a8#32 2, .branch cont ]

/-- Exact public `CtProfile.bao1x` leakage trace of `fe_add(a0, a1, a2)` returning to `ra`. -/
def feAddLeak (a0 a1 a2 ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0074#32 2, .fetch 0x0076#32 2 ] ++
  feAddIterLeak a0 a1 a2 0 true ++ feAddIterLeak a0 a1 a2 1 true ++
  feAddIterLeak a0 a1 a2 2 true ++ feAddIterLeak a0 a1 a2 3 false ++
  [ .fetch 0x00aa#32 2, .fetch 0x00ac#32 4, .jump ] ++
  lazyLoad8Leak a0 0x00b0#32 ++
  [ .fetch 0x00b0#32 4, .fetch 0x00b4#32 4, .fetch 0x00b8#32 4, .fetch 0x00bc#32 2, .jump ] ++
  lazyFoldAddLeak a0 ra

/-- Alias-safe read-only operand relation for `fe_add`: either `ptr = a0` (same buffer as output,
whose unread suffix is still intact) or `ptr` lives strictly inside frame `R` (untouched by writes
to `a0`). -/
def AliasSafeSrc (a0 ptr : BitVec 32) (old src : List (BitVec 32)) (R : Mem 32 → Prop) : Prop :=
  (ptr = a0 ∧ src = old) ∨ (∃ Rx : Mem 32 → Prop, ∀ m, R m → (WordsAt ptr src ⋆ Rx) m)

private theorem list_drop_eq_cons_getD {α : Type} (l : List α) (d : α) (n : Nat) (hn : n <
  l.length) :
    l.drop n = l.getD n d :: l.drop (n + 1) := by
  induction l generalizing n with
  | nil => cases hn
  | cons a rest ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m (by simp at hn; omega)

private theorem aliasSafeSrc_cell {a0 ptr : BitVec 32} {old src : List (BitVec 32)}
    {R : Mem 32 → Prop} {dm : Mem 32} {pfx : List (BitVec 32)} {i : Nat}
    (hlenO : old.length = 8) (hlenS : src.length = 8) (hpfx : pfx.length ≤ i) (hi : i < 8)
    (hsrc : AliasSafeSrc a0 ptr old src R)
    (hdm : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ R) :
    ∃ R' : Mem 32 → Prop,
      dm =⋆ Eq ((UInt32.ofBitVec (src.getD i 0#32)).At (ptr + BitVec.ofNat 32 (4 * i))) ⋆ R' := by
  rcases hsrc with ⟨rfl, rfl⟩ | ⟨Rx, hRx⟩
  · have hlen : (pfx ++ src.drop pfx.length).length = 8 := by simp [hlenS]; omega
    have hW := words8In_of_wordsAt hlen hdm
    have hget : (pfx ++ src.drop pfx.length).getD i 0#32 = src.getD i 0#32 := by
      simp only [List.getD, List.getElem?_append_right hpfx, List.getElem?_drop]
      rw [show pfx.length + (i - pfx.length) = i by omega]
    rw [← hget]; exact hW.2 i hi
  · have hstep : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ (WordsAt ptr src ⋆ Rx) :=
      Std.ExtHashMap.sep_mono (fun _ h => h) hRx hdm
    have hW := words8In_of_wordsAt hlenS (R := WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ Rx)
      (by ecancel)
    exact hW.2 i hi

private theorem wordsAt_update_next {dm : Mem 32} {a0 w : BitVec 32}
    {pfx old : List (BitVec 32)} {R : Mem 32 → Prop}
    (hlenO : old.length = 8) (hlt : pfx.length < 8)
    (hdm : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ R) :
    ∃ R' : Mem 32 → Prop,
      (dm =⋆ Eq ((UInt32.ofBitVec (old.getD pfx.length 0#32)).At
        (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆ R') ∧
      ∀ dm' : Mem 32,
        (dm' =⋆ Eq ((UInt32.ofBitVec w).At (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆ R') →
        dm' =⋆ WordsAt a0 ((pfx ++ [w]) ++ old.drop (pfx.length + 1)) ⋆ R := by
  have hdrop : old.drop pfx.length = old.getD pfx.length 0#32 :: old.drop (pfx.length + 1) :=
    list_drop_eq_cons_getD old 0#32 pfx.length (by omega)
  have hlenD : (old.drop (pfx.length + 1)).length = 8 - (pfx.length + 1) := by simp [hlenO]
  have hfit1 : 4 * (pfx.length + (1 + (old.drop (pfx.length + 1)).length)) ≤ 2 ^ 32 := by omega
  have hL : WordsAt a0 (pfx ++ old.drop pfx.length) =
      WordsAt a0 pfx ⋆
        (Eq ((UInt32.ofBitVec (old.getD pfx.length 0#32)).At
          (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆
        WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32) (old.drop (pfx.length + 1))) := by
    rw [hdrop, wordsAt_append a0 pfx _ (by simp; omega), WordsAt]
  have hR : WordsAt a0 ((pfx ++ [w]) ++ old.drop (pfx.length + 1)) =
      WordsAt a0 pfx ⋆
        (Eq ((UInt32.ofBitVec w).At (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆
        WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32) (old.drop (pfx.length + 1))) := by
    rw [List.append_assoc, wordsAt_append a0 pfx _ (by simp; omega), List.singleton_append, WordsAt]
  rw [hL] at hdm
  refine ⟨WordsAt a0 pfx ⋆ WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32)
      (old.drop (pfx.length + 1)) ⋆ R, by ecancel, fun dm' hdm' => ?_⟩
  rw [hR]; ecancel

private theorem fe_add_epilogue_ct {a0 ra c7 u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    {R : Mem 32 → Prop} {rf0 rfE : RegFile 32} {dmE : Mem 32} {csrsE : CsrFile 32}
    {trE : LeakTrace 32}
    (hra : rf0.get .ra = ra) (hal0 : isAligned .W32 a0 = true) (hraEven : ra.getLsbD 0 = false)
    (hEa0 : rfE.get .a0 = a0 + 32#32) (hEt0 : rfE.get .t0 = c7)
    (hEoth : ∀ rr, rr = .ra ∨ rr = .sp ∨ rr = .t1 → rfE.get rr = rf0.get rr)
    (hdmE : dmE =⋆ WordsAt a0 [u0, u1, u2, u3, u4, u5, u6, u7] ⋆ R) :
    let hBit : BitVec 32 := if (u7 + c7).ult c7 then 1#32 else 0#32
    let kFold : BitVec 32 := c7 + hBit
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆
          WordsAt a0 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 kFold) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t1 → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = trE ++ [.fetch 0x00aa#32 2, .fetch 0x00ac#32 4, .jump] ++
          lazyLoad8Leak a0 0x00b0#32 ++ [.fetch 0x00b0#32 4, .fetch 0x00b4#32 4,
          .fetch 0x00b8#32 4, .fetch 0x00bc#32 2, .jump] ++ lazyFoldAddLeak a0 ra)
      ⟨⟨⟨rfE, dmE, csrsE⟩, pcAt 0x0008#32 162⟩, trE⟩ := by
  have hsub32Chk := checkStraightLineBlock_of_halfStream (h0 := 81) sharedField_fit' (by decide)
    feAdd_streams_ok.2.2.2.1
  have hjalL8Fd := fetchDecode_of_halfStream_single (h0 := 82) sharedField_fit' (by decide)
    feAdd_streams_ok.2.2.2.2.1
  have hkChk := checkStraightLineBlock_of_halfStream (h0 := 84) sharedField_fit' (by decide)
    feAdd_streams_ok.2.2.2.2.2.1
  have hjalFoldFd := fetchDecode_of_halfStream_single (h0 := 90) sharedField_fit' (by decide)
    feAdd_streams_ok.2.2.2.2.2.2
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hsub32Chk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 164 ∧ st.ms.data.dmem = dmE ∧ st.ms.data.csrs = csrsE ∧
      st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .t0 = c7 ∧
      (∀ rr, rr = .ra ∨ rr = .sp ∨ rr = .t1 → st.ms.data.regs.get rr = rf0.get rr) ∧
      st.leak = trE ++ [.fetch 0x00aa#32 2]) ?_) ?_
  · refine sl_addi (v := a0) (by
      rw [hEa0, show (-32 : Int64).toBitVec.setWidth 32 = -32#32 from rfl]
      rw [BitVec.add_assoc, show (32#32 : BitVec 32) + (-32#32) = 0#32 from rfl, BitVec.add_zero])
      fun r1 hr1 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl, rfl, by rw [hr1, RegFile.get_set_same _ (by decide)],
      by rw [hr1, RegFile.get_set_of_ne _ (by decide), hEt0], fun rr hrr => by
        rcases hrr with rfl | rfl | rfl <;>
          (rw [hr1, RegFile.get_set_of_ne _ (by decide)]; exact hEoth _ (by simp)), rfl⟩
  · rintro ⟨⟨⟨rfJ, dmJ, csrsJ⟩, pcJ⟩, trJ⟩ ⟨rfl, rfl, rfl, hJa0, hJt0, hJoth, hJtr⟩
    refine byteStepCT_jal_step hjalL8Fd (tgtOff := 82) (by decide) (by decide) ?_
    refine eventually_trans _ _ _ _
      (lazy_load8_ct (a0 := a0) (t2Val := 0x00b0#32)
        (by rw [RegFile.get_set_of_ne _ (by decide), hJa0])
        (by rw [RegFile.get_set_same _ (by decide)]; decide)
        hal0 (by decide) hdmE) ?_
    rintro ⟨⟨⟨rfK, dmK, csrsK⟩, pcK⟩, trK⟩
      ⟨hKpc, rfl, hKs0, hKs1, hKgp, hKtp, hK26, hK27, hKa1, hKa2, hKoth, hKtr⟩
    have hKpc' : pcK = pcAt 0x0008#32 168 := hKpc
    subst hKpc'
    have hKa0 : rfK.get .a0 = a0 := by
      rw [hKoth .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), hJa0]
    have hKt0 : rfK.get .t0 = c7 := by
      rw [hKoth .t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), hJt0]
    have hKoth' : ∀ rr, rr = .ra ∨ rr = .sp ∨ rr = .t1 → rfK.get rr = rf0.get rr := by
      intro rr hrr; rcases hrr with rfl | rfl | rfl <;> (
        rw [hKoth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide)]
        exact hJoth _ (by simp))
    let hBit : BitVec 32 := if (u7 + c7).ult c7 then 1#32 else 0#32
    let kFold : BitVec 32 := c7 + hBit
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hkChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 180 ∧ st.ms.data.dmem = dmK ∧
        st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a5 = kFold ∧
        st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
        st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
        st.ms.data.regs.get .x26 = u4 ∧ st.ms.data.regs.get .x27 = u5 ∧
        st.ms.data.regs.get .a1 = u6 ∧ st.ms.data.regs.get .a2 = u7 ∧
        (∀ rr, rr = .ra ∨ rr = .sp ∨ rr = .t1 → st.ms.data.regs.get rr = rf0.get rr) ∧
        st.leak = trK ++ [.fetch 0x00b0#32 4, .fetch 0x00b4#32 4, .fetch 0x00b8#32 4]) ?_) ?_
    · unfold feAddCalcK
      refine sl_add (v := u7 + c7) (by rw [hKa2, hKt0]) fun r1 hr1 => ?_
      refine sl_sltu (v := hBit) (by
        rw [hr1, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hKt0])
        fun r2 hr2 => ?_
      refine sl_add (v := kFold) (by
        rw [hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr1, RegFile.get_set_of_ne _ (by decide), hKt0]) fun r3 hr3 => ?_
      have hr3o : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r3.get r = rfK.get r := fun r h3 h4 h5 => by
        rw [hr3, RegFile.get_set_of_ne _ h5.symm, hr2, RegFile.get_set_of_ne _ h4.symm,
          hr1, RegFile.get_set_of_ne _ h3.symm]
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (hr3o .a0 (by decide) (by decide) (by decide)).trans hKa0,
        by rw [hr3, RegFile.get_set_same _ (by decide)],
        (hr3o .s0 (by decide) (by decide) (by decide)).trans hKs0,
        (hr3o .s1 (by decide) (by decide) (by decide)).trans hKs1,
        (hr3o .gp (by decide) (by decide) (by decide)).trans hKgp,
        (hr3o .tp (by decide) (by decide) (by decide)).trans hKtp,
        (hr3o .x26 (by decide) (by decide) (by decide)).trans hK26,
        (hr3o .x27 (by decide) (by decide) (by decide)).trans hK27,
        (hr3o .a1 (by decide) (by decide) (by decide)).trans hKa1,
        (hr3o .a2 (by decide) (by decide) (by decide)).trans hKa2,
        fun rr hrr => by rcases hrr with rfl | rfl | rfl <;>
          exact (hr3o _ (by decide) (by decide) (by decide)).trans (hKoth' _ (by simp)),
        by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rfF, dmF, csrsF⟩, pcF⟩, trF⟩
        ⟨rfl, rfl, hFa0, hFk, hFs0, hFs1, hFgp, hFtp, hF26, hF27, hFa1, hFa2, hFoth, hFtr⟩
      refine byteStepCT_jal_step hjalFoldFd (tgtOff := 348) (by decide) (by decide) ?_
      refine eventually_trans _ _ _ _
        (lazy_fold_add_reg_ct (a0 := a0) (ra := ra) (k := kFold)
          (old := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
          (by rw [RegFile.get_set_of_ne _ (by decide), hFa0])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFoth .ra (Or.inl rfl), hra])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFk])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFs0])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFs1])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFgp])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFtp])
          (by rw [RegFile.get_set_of_ne _ (by decide), hF26])
          (by rw [RegFile.get_set_of_ne _ (by decide), hF27])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFa1])
          (by rw [RegFile.get_set_of_ne _ (by decide), hFa2])
          hal0 hraEven hdmE) ?_
      rintro stOut ⟨hpcOut, hdmOut, ha0Out, hothOut, htrOut⟩
      refine .done _ ⟨hpcOut, hdmOut, ha0Out, fun rr hrr => ?_, ?_⟩
      · rcases hrr with rfl | rfl | rfl <;> (
          rw [hothOut _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), RegFile.get_set_of_ne _ (by decide)]
          exact hFoth _ (by simp))
      · dsimp only at hFtr hKtr hJtr
        rw [htrOut, hFtr, hKtr, hJtr]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- **Shared `fe_add` (`0x0074`) CT Theorem (Verified ONCE for ALL 4 Cores!):**
For ANY valid 8-limb inputs `xs, ys` (arbitrary aliasing via `AliasSafeSrc`), aligned `a0, a1, a2`,
and aligned `ra`, `fe_add` runs in constant time (`feAddLeak a0 a1 a2 ra`), writes `feAddWords xs
ys`
(equal to `feLazyAdd (evalWords32 xs) (evalWords32 ys) < 2^256` and `≡ X + Y (mod p256)`) into
`WordsAt a0`, preserves `a0`, `ra`, `sp`, `t1`, `t2`, and returns via `ret`. -/
theorem fe_add_ct {a0 a1 a2 ra : BitVec 32} {old xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (holdLen : old.length = 8) (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (ha0 : rf0.get .a0 = a0) (ha1 : rf0.get .a1 = a1) (ha2 : rf0.get .a2 = a2)
    (hra : rf0.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hal2 : isAligned .W32 a2 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 old ⋆ R)
    (hx : AliasSafeSrc a0 a1 old xs R) (hy : AliasSafeSrc a0 a2 old ys R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 (feAddWords xs ys) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t1 → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ feAddLeak a0 a1 a2 ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 108⟩, tr0⟩ := by
  have hproChk := checkStraightLineBlock_of_halfStream (h0 := 54) sharedField_fit' (by decide)
    feAdd_streams_ok.1
  have hlpChk := checkStraightLineBlock_of_halfStream (h0 := 56) sharedField_fit' (by decide)
    feAdd_streams_ok.2.1
  have hbneFd := fetchDecode_of_halfStream_single (h0 := 80) sharedField_fit' (by decide)
    feAdd_streams_ok.2.2.1
  -- Compute exact ripple-sum limbs u0..u7 and carries c0..c7 as free vars (O(1) kernel terms!)
  rcases hp0 : adc1 (xs.getD 0 0#32) (ys.getD 0 0#32) 0#32 with ⟨u0, c0⟩
  rcases hp1 : adc1 (xs.getD 1 0#32) (ys.getD 1 0#32) c0 with ⟨u1, c1⟩
  rcases hp2 : adc1 (xs.getD 2 0#32) (ys.getD 2 0#32) c1 with ⟨u2, c2⟩
  rcases hp3 : adc1 (xs.getD 3 0#32) (ys.getD 3 0#32) c2 with ⟨u3, c3⟩
  rcases hp4 : adc1 (xs.getD 4 0#32) (ys.getD 4 0#32) c3 with ⟨u4, c4⟩
  rcases hp5 : adc1 (xs.getD 5 0#32) (ys.getD 5 0#32) c4 with ⟨u5, c5⟩
  rcases hp6 : adc1 (xs.getD 6 0#32) (ys.getD 6 0#32) c5 with ⟨u6, c6⟩
  rcases hp7 : adc1 (xs.getD 7 0#32) (ys.getD 7 0#32) c6 with ⟨u7, c7⟩
  let us : List (BitVec 32) := [u0, u1, u2, u3, u4, u5, u6, u7]
  let cs : List (BitVec 32) := [0#32, c1, c3, c5, c7]
  -- Step 1: 2-instruction prologue `li t0, 0; li a4, 4` (0x74 -> 0x78)
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hproChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 112 ∧ st.ms.data.dmem = dm0 ∧ st.ms.data.csrs = csrs0 ∧
      st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a1 = a1 ∧ st.ms.data.regs.get .a2 = a2 ∧
      st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .a4 = 4#32 ∧
      (∀ r, r = .ra ∨ r = .sp ∨ r = .t1 → st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ [.fetch 0x0074#32 2, .fetch 0x0076#32 2]) ?_) ?_
  · unfold feAddPrologue
    refine sl_addi (v := 0#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r1 hr1 => ?_
    refine sl_addi (v := 4#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r2 hr2 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), ha0]
    · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), ha1]
    · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), ha2]
    · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
    · rw [hr2, RegFile.get_set_same _ (by decide)]
    · intro r hr; rcases hr with rfl | rfl | rfl <;>
        rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide)]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  · -- Step 2: 4-iteration `.Lla_lp` loop via `Kraken.tailrec_loop`!
    rintro ⟨⟨⟨rfL, dmL, csrsL⟩, pcL⟩, trL⟩
      ⟨hLpc, hLdm, hLcs, hLa0, hLa1, hLa2, hLt0, hLa4, hLoth, hLtr⟩
    dsimp only at hLpc hLdm hLcs hLa0 hLa1 hLa2 hLt0 hLa4 hLoth hLtr
    subst hLpc; rw [hLdm, hLcs]
    let loopLeakFrom : Nat → LeakTrace 32
      | 0 => []
      | 1 => feAddIterLeak a0 a1 a2 3 false
      | 2 => feAddIterLeak a0 a1 a2 2 true ++ feAddIterLeak a0 a1 a2 3 false
      | 3 => feAddIterLeak a0 a1 a2 1 true ++ feAddIterLeak a0 a1 a2 2 true ++
             feAddIterLeak a0 a1 a2 3 false
      | _ => feAddIterLeak a0 a1 a2 0 true ++ feAddIterLeak a0 a1 a2 1 true ++
             feAddIterLeak a0 a1 a2 2 true ++ feAddIterLeak a0 a1 a2 3 false
    let loopInv : Nat → MachineStateCT 32 → Prop := fun rem st =>
      rem ≥ 1 ∧ rem ≤ 4 ∧
      let k := 4 - rem
      st.ms.pc = pcAt 0x0008#32 112 ∧ st.ms.data.csrs = csrs0 ∧
      (st.ms.data.dmem =⋆ WordsAt a0 (us.take (2 * k) ++ old.drop (2 * k)) ⋆ R) ∧
      st.ms.data.regs.get .a0 = a0 + BitVec.ofNat 32 (8 * k) ∧
      st.ms.data.regs.get .a1 = a1 + BitVec.ofNat 32 (8 * k) ∧
      st.ms.data.regs.get .a2 = a2 + BitVec.ofNat 32 (8 * k) ∧
      st.ms.data.regs.get .t0 = cs.getD k 0#32 ∧
      st.ms.data.regs.get .a4 = BitVec.ofNat 32 rem ∧
      (∀ r, r = .ra ∨ r = .sp ∨ r = .t1 → st.ms.data.regs.get r = rf0.get r)
    -- First prove the 1-iteration loop body lemma cleanly
    let onExit : Nat × LeakTrace 32 → MachineStateCT 32 → Prop := fun g s =>
      s.ms.pc = pcAt 0x0008#32 162 ∧ s.ms.data.csrs = csrs0 ∧
      (s.ms.data.dmem =⋆ WordsAt a0 us ⋆ R) ∧
      s.ms.data.regs.get .a0 = a0 + 32#32 ∧
      s.ms.data.regs.get .t0 = c7 ∧
      (∀ rr, rr = .ra ∨ rr = .sp ∨ rr = .t1 → s.ms.data.regs.get rr = rf0.get rr) ∧
      s.leak = g.2 ++ loopLeakFrom g.1
    have hLoopStep : ∀ (g : Nat × LeakTrace 32) (st : MachineStateCT 32),
        (loopInv g.1 st ∧ st.leak = g.2) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
          (LoopPost (fun x s => loopInv x.1 s ∧ s.leak = x.2) onExit
            (InvImage (· < ·) Prod.fst) g) st := by
      rintro ⟨rem, trG⟩ ⟨⟨⟨rf, dm, csrs⟩, pc⟩, tr⟩
        ⟨⟨hge1, hle4, hpc, hcs, hdm, hpa0, hpa1, hpa2, hpt0, hpa4, poth⟩, htrG⟩
      dsimp only at hpc hcs hdm hpa0 hpa1 hpa2 hpt0 hpa4 poth htrG
      subst hpc; subst hcs; subst htrG
      let k := 4 - rem
      have hk4 : k < 4 := by omega
      have htakeLen : (us.take (2 * k)).length = 2 * k := by simp [us]; omega
      have hPairEq :
          let (sA, cA) := adc1 (xs.getD (2 * k) 0#32) (ys.getD (2 * k) 0#32) (cs.getD k 0#32)
          let (sB, cB) := adc1 (xs.getD (2 * k + 1) 0#32) (ys.getD (2 * k + 1) 0#32) cA
          us.take (2 * k) ++ [sA] = us.take (2 * k + 1) ∧
          (us.take (2 * k) ++ [sA]) ++ [sB] = us.take (2 * (k + 1)) ∧
          cB = cs.getD (k + 1) 0#32 := by
        have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h4 with h | h | h | h
        · rw [h]; dsimp only [us,
            cs]; change (match adc1 (xs.getD 0 0#32) (ys.getD 0 0#32) 0#32 with
            | (sA, cA) => match adc1 (xs.getD 1 0#32) (ys.getD 1 0#32) cA with
              | (sB, cB) => [] ++ [sA] = [u0] ∧ ([] ++ [sA]) ++ [sB] = [u0, u1] ∧ cB = c1)
          rw [hp0]; dsimp only; rw [hp1]; exact ⟨rfl, rfl, rfl⟩
        · rw [h]; dsimp only [us, cs]; change (match adc1 (xs.getD 2 0#32) (ys.getD 2 0#32) c1 with
            | (sA, cA) => match adc1 (xs.getD 3 0#32) (ys.getD 3 0#32) cA with
              | (sB, cB) => [u0, u1] ++ [sA] = [u0, u1, u2] ∧
                  ([u0, u1] ++ [sA]) ++ [sB] = [u0, u1, u2, u3] ∧ cB = c3)
          rw [hp2]; dsimp only; rw [hp3]; exact ⟨rfl, rfl, rfl⟩
        · rw [h]; dsimp only [us, cs]; change (match adc1 (xs.getD 4 0#32) (ys.getD 4 0#32) c3 with
            | (sA, cA) => match adc1 (xs.getD 5 0#32) (ys.getD 5 0#32) cA with
              | (sB, cB) => [u0, u1, u2, u3] ++ [sA] = [u0, u1, u2, u3, u4] ∧
                  ([u0, u1, u2, u3] ++ [sA]) ++ [sB] = [u0, u1, u2, u3, u4, u5] ∧ cB = c5)
          rw [hp4]; dsimp only; rw [hp5]; exact ⟨rfl, rfl, rfl⟩
        · rw [h]; dsimp only [us, cs]; change (match adc1 (xs.getD 6 0#32) (ys.getD 6 0#32) c5 with
            | (sA, cA) => match adc1 (xs.getD 7 0#32) (ys.getD 7 0#32) cA with
              | (sB, cB) => [u0, u1, u2, u3, u4, u5] ++ [sA] = [u0, u1, u2, u3, u4, u5, u6] ∧
                  ([u0, u1, u2, u3, u4, u5] ++ [sA]) ++ [sB] = [u0, u1, u2, u3, u4, u5, u6,
                    u7] ∧ cB = c7)
          rw [hp6]; dsimp only; rw [hp7]; exact ⟨rfl, rfl, rfl⟩
      have hremSub : BitVec.ofNat 32 rem + (-1#32) = BitVec.ofNat 32 (rem - 1) := by
        have h4 : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
        rcases h4 with h | h | h | h <;> (rw [h]; rfl)
      have halA1 := isAligned_w32_add hal1 (8 * k) (by omega)
      have halA2 := isAligned_w32_add hal2 (8 * k) (by omega)
      have halA0 := isAligned_w32_add hal0 (8 * k) (by omega)
      have halB1 := isAligned_w32_add hal1 (8 * k + 4) (by omega)
      have halB2 := isAligned_w32_add hal2 (8 * k + 4) (by omega)
      have halB0 := isAligned_w32_add hal0 (8 * k + 4) (by omega)
      have h42k : 4 * (2 * k) = 8 * k := by omega
      have h42k1 : 4 * (2 * k + 1) = 8 * k + 4 := by omega
      have h2k11 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have h8k8 : 8 * k + 8 = 8 * (k + 1) := by omega
      let xA := xs.getD (2 * k) 0#32; let yA := ys.getD (2 * k) 0#32
      let xB := xs.getD (2 * k + 1) 0#32; let yB := ys.getD (2 * k + 1) 0#32
      let cin := cs.getD k 0#32
      let tA := yA + cin; let c1A : BitVec 32 := if tA.ult cin then 1#32 else 0#32
      let sA := xA + tA; let c2A : BitVec 32 := if sA.ult tA then 1#32 else 0#32
      let cA := c2A + c1A
      let tB := yB + cA; let c1B : BitVec 32 := if tB.ult cA then 1#32 else 0#32
      let sB := xB + tB; let c2B : BitVec 32 := if sB.ult tB then 1#32 else 0#32
      let cB := c2B + c1B
      have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
      have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
      have hm1i : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := rfl
      have hA1 : a1 + BitVec.ofNat 32 (8 * k) + 0#32 = a1 + BitVec.ofNat 32 (4 * (2 * k)) := by
        rw [BitVec.add_zero, show 8 * k = 4 * (2 * k) by omega]
      have hA2 : a2 + BitVec.ofNat 32 (8 * k) + 0#32 = a2 + BitVec.ofNat 32 (4 * (2 * k)) := by
        rw [BitVec.add_zero, show 8 * k = 4 * (2 * k) by omega]
      have hA0 : a0 + BitVec.ofNat 32 (8 * k) + 0#32 = a0 + BitVec.ofNat 32 (4 * (2 * k)) := by
        rw [BitVec.add_zero, show 8 * k = 4 * (2 * k) by omega]
      have hB1 : a1 + BitVec.ofNat 32 (8 * k) + 4#32 = a1 + BitVec.ofNat 32 (4 * (2 * k + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * k + 4 = 4 * (2 * k + 1) by omega]
      have hB2 : a2 + BitVec.ofNat 32 (8 * k) + 4#32 = a2 + BitVec.ofNat 32 (4 * (2 * k + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * k + 4 = 4 * (2 * k + 1) by omega]
      have hB0 : a0 + BitVec.ofNat 32 (8 * k) + 4#32 = a0 + BitVec.ofNat 32 (4 * (2 * k + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * k + 4 = 4 * (2 * k + 1) by omega]
      obtain ⟨RxA, hRxA⟩ := aliasSafeSrc_cell (i := 2 * k) holdLen hxLen
        (by rw [htakeLen]; exact Nat.le_refl _) (by omega) hx (by simpa only [htakeLen] using hdm)
      obtain ⟨RyA, hRyA⟩ := aliasSafeSrc_cell (i := 2 * k) holdLen hyLen
        (by rw [htakeLen]; exact Nat.le_refl _) (by omega) hy (by simpa only [htakeLen] using hdm)
      obtain ⟨RwA, hRwA, hUpdA⟩ := wordsAt_update_next (pfx := us.take (2 * k)) (w := sA) holdLen
        (by rw [htakeLen]; omega) (by simpa only [htakeLen] using hdm)
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hlpChk
        (Q := fun st1 =>
          st1.ms.pc = pcAt 0x0008#32 160 ∧ st1.ms.data.csrs = csrs ∧
          (st1.ms.data.dmem =⋆ WordsAt a0 (us.take (2 * (k + 1)) ++ old.drop (2 * (k + 1))) ⋆ R) ∧
          st1.ms.data.regs.get .a0 = a0 + BitVec.ofNat 32 (8 * (k + 1)) ∧
          st1.ms.data.regs.get .a1 = a1 + BitVec.ofNat 32 (8 * (k + 1)) ∧
          st1.ms.data.regs.get .a2 = a2 + BitVec.ofNat 32 (8 * (k + 1)) ∧
          st1.ms.data.regs.get .t0 = cs.getD (k + 1) 0#32 ∧
          st1.ms.data.regs.get .a4 = BitVec.ofNat 32 (rem - 1) ∧
          (∀ r, r = .ra ∨ r = .sp ∨ r = .t1 → st1.ms.data.regs.get r = rf0.get r) ∧
          st1.leak = tr ++ (feAddIterLeak a0 a1 a2 k true).take 26) ?_) ?_
      · unfold feAddLoopBody
        refine sl_lw (a := a1 + BitVec.ofNat 32 (8 * k)) (v := xA) (R := RxA)
          (by rw [hpa1, h0i, BitVec.add_zero])
          (by simpa only [h42k] using hRxA) halA1 fun r1 hr1 => ?_
        have hr1o : ∀ r, r ≠ .a3 → r1.get r = rf.get r := fun r h => by
          rw [hr1, RegFile.get_set_of_ne _ h.symm]
        refine sl_lw (a := a2 + BitVec.ofNat 32 (8 * k)) (v := yA) (R := RyA)
          (by rw [hr1o .a2 (by decide), hpa2, h0i, BitVec.add_zero])
          (by simpa only [h42k] using hRyA) halA2 fun r2 hr2 => ?_
        have hr2o : ∀ r, r ≠ .a3 → r ≠ .a5 → r2.get r = rf.get r := fun r h3 h5 => by
          rw [hr2, RegFile.get_set_of_ne _ h5.symm, hr1o r h3]
        refine sl_add (v := tA) (by rw [hr2o .t0 (by decide) (by decide), hpt0, hr2,
          RegFile.get_set_same _ (by decide)]) fun r3 hr3 => ?_
        refine sl_sltu (v := c1A) (by
          rw [hr3, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr2o .t0 (by decide) (by decide), hpt0]) fun r4 hr4 => ?_
        refine sl_add (v := sA) (by
          rw [hr4, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr2, RegFile.get_set_of_ne _ (by decide), hr1,
              RegFile.get_set_same _ (by decide)]) fun r5 hr5 => ?_
        refine sl_sltu (v := c2A) (by
          rw [hr5, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr4, RegFile.get_set_of_ne _ (by decide), hr3,
              RegFile.get_set_same _ (by decide)]) fun r6 hr6 => ?_
        have hr6o : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r6.get r = rf.get r :=
          fun r h3 h5 hs0 ht0 => by
            rw [hr6, RegFile.get_set_of_ne _ ht0.symm, hr5, RegFile.get_set_of_ne _ h3.symm,
              hr4, RegFile.get_set_of_ne _ hs0.symm, hr3, RegFile.get_set_of_ne _ h5.symm,
                hr2o r h3 h5]
        refine sl_sw (a := a0 + BitVec.ofNat 32 (8 * k)) (val := sA) (old := old.getD (2 * k) 0#32)
          (R := RwA) (by rw [hr6o .a0 (by decide) (by decide) (by decide) (by decide), hpa0, h0i,
            BitVec.add_zero])
          (by rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5,
            RegFile.get_set_same _ (by decide)])
          (by simpa only [htakeLen, h42k] using hRwA) halA0 fun dm1 hdm1 => ?_
        have hdm1W : dm1 =⋆ WordsAt a0 ((us.take (2 * k) ++ [sA]) ++ old.drop (2 * k + 1)) ⋆ R := by
          simpa only [htakeLen] using hUpdA dm1 (by simpa only [htakeLen, h42k] using hdm1)
        clear hdm hRxA hRyA hRwA hUpdA hdm1
        refine sl_add (v := cA) (by
          rw [hr6, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr5, RegFile.get_set_of_ne _ (by decide), hr4,
              RegFile.get_set_same _ (by decide)]) fun r7 hr7 => ?_
        have hr7o : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r7.get r = rf.get r :=
          fun r h3 h5 hs0 ht0 => by rw [hr7, RegFile.get_set_of_ne _ ht0.symm, hr6o r h3 h5 hs0 ht0]
        have hr7t0 : r7.get .t0 = cA := by rw [hr7, RegFile.get_set_same _ (by decide)]
        clear hr1 hr1o hr2 hr2o hr3 hr4 hr5 hr6 hr6o hr7
        have hlen1 : (us.take (2 * k) ++ [sA]).length = 2 * k + 1 := by simp [htakeLen]
        obtain ⟨RxB, hRxB⟩ := aliasSafeSrc_cell (i := 2 * k + 1) holdLen hxLen
          (by rw [hlen1]; exact Nat.le_refl _) (by omega) hx (by simpa only [hlen1] using hdm1W)
        obtain ⟨RyB, hRyB⟩ := aliasSafeSrc_cell (i := 2 * k + 1) holdLen hyLen
          (by rw [hlen1]; exact Nat.le_refl _) (by omega) hy (by simpa only [hlen1] using hdm1W)
        obtain ⟨RwB, hRwB, hUpdB⟩ := wordsAt_update_next (pfx := us.take (2 * k) ++ [sA])
          (w := sB) holdLen (by rw [hlen1]; omega) (by simpa only [hlen1] using hdm1W)
        refine sl_lw (a := a1 + BitVec.ofNat 32 (8 * k + 4)) (v := xB) (R := RxB)
          (by rw [hr7o .a1 (by decide) (by decide) (by decide) (by decide), hpa1, h4i,
            BitVec.add_assoc, ← BitVec.ofNat_add])
          (by simpa only [h42k1] using hRxB) halB1 fun r8 hr8 => ?_
        have hr8o : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r8.get r = rf.get r :=
          fun r h3 h5 hs0 ht0 => by rw [hr8, RegFile.get_set_of_ne _ h3.symm, hr7o r h3 h5 hs0 ht0]
        refine sl_lw (a := a2 + BitVec.ofNat 32 (8 * k + 4)) (v := yB) (R := RyB)
          (by rw [hr8o .a2 (by decide) (by decide) (by decide) (by decide), hpa2, h4i,
            BitVec.add_assoc, ← BitVec.ofNat_add])
          (by simpa only [h42k1] using hRyB) halB2 fun r9 hr9 => ?_
        have hr9t0 : r9.get .t0 = cA := by
          rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
            hr7t0]
        refine sl_add (v := tB) (by rw [hr9t0, hr9,
          RegFile.get_set_same _ (by decide)]) fun r10 hr10 => ?_
        refine sl_sltu (v := c1B) (by
          rw [hr10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hr9t0])
          fun r11 hr11 => ?_
        refine sl_add (v := sB) (by
          rw [hr11, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr10, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            hr9, RegFile.get_set_of_ne _ (by decide), hr8,
              RegFile.get_set_same _ (by decide)]) fun r12 hr12 => ?_
        refine sl_sltu (v := c2B) (by
          rw [hr12, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr11, RegFile.get_set_of_ne _ (by decide), hr10,
              RegFile.get_set_same _ (by decide)]) fun r13 hr13 => ?_
        have hr13o : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r13.get r = rf.get r :=
          fun r h3 h5 hs0 ht0 => by
            rw [hr13, RegFile.get_set_of_ne _ ht0.symm, hr12, RegFile.get_set_of_ne _ h3.symm,
              hr11, RegFile.get_set_of_ne _ hs0.symm, hr10, RegFile.get_set_of_ne _ h5.symm,
              hr9, RegFile.get_set_of_ne _ h5.symm, hr8o r h3 h5 hs0 ht0]
        refine sl_sw (a := a0 + BitVec.ofNat 32 (8 * k + 4)) (val := sB) (old :=
          old.getD (2 * k + 1) 0#32)
          (R := RwB) (by rw [hr13o .a0 (by decide) (by decide) (by decide) (by decide), hpa0, h4i,
            BitVec.add_assoc, ← BitVec.ofNat_add])
          (by rw [hr13, RegFile.get_set_of_ne _ (by decide), hr12,
            RegFile.get_set_same _ (by decide)])
          (by simpa only [hlen1, h42k1] using hRwB) halB0 fun dm2 hdm2 => ?_
        have hdm2W : dm2 =⋆ WordsAt a0 (us.take (2 * (k + 1)) ++ old.drop (2 * (k + 1))) ⋆ R := by
          have h1 := hUpdB dm2 (by simpa only [hlen1, h42k1] using hdm2)
          rw [hlen1, h2k11, hPairEq.2.1] at h1; exact h1
        clear hdm1W hRxB hRyB hRwB hUpdB hdm2
        refine sl_add (v := cB) (by
          rw [hr13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hr12, RegFile.get_set_of_ne _ (by decide), hr11,
              RegFile.get_set_same _ (by decide)]) fun r14 hr14 => ?_
        have hr14o : ∀ r, r ≠ .a3 → r ≠ .a5 → r ≠ .s0 → r ≠ .t0 → r14.get r = rf.get r :=
          fun r h3 h5 hs0 ht0 => by rw [hr14, RegFile.get_set_of_ne _ ht0.symm,
            hr13o r h3 h5 hs0 ht0]
        have hr14t0 : r14.get .t0 = cB := by rw [hr14, RegFile.get_set_same _ (by decide)]
        clear hr7o hr7t0 hr8 hr8o hr9 hr9t0 hr10 hr11 hr12 hr13 hr13o hr14
        refine sl_addi (v := a1 + BitVec.ofNat 32 (8 * (k + 1))) (by
          rw [hr14o .a1 (by decide) (by decide) (by decide) (by decide), hpa1, h8i,
            BitVec.add_assoc,
            ← BitVec.ofNat_add, h8k8]) fun r15 hr15 => ?_
        refine sl_addi (v := a2 + BitVec.ofNat 32 (8 * (k + 1))) (by
          rw [hr15, RegFile.get_set_of_ne _ (by decide),
            hr14o .a2 (by decide) (by decide) (by decide) (by decide),
            hpa2, h8i, BitVec.add_assoc, ← BitVec.ofNat_add, h8k8]) fun r16 hr16 => ?_
        refine sl_addi (v := a0 + BitVec.ofNat 32 (8 * (k + 1))) (by
          rw [hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_of_ne _ (by decide),
            hr14o .a0 (by decide) (by decide) (by decide) (by decide), hpa0, h8i, BitVec.add_assoc,
            ← BitVec.ofNat_add, h8k8]) fun r17 hr17 => ?_
        refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by
          rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
            hr15, RegFile.get_set_of_ne _ (by decide),
            hr14o .a4 (by decide) (by decide) (by decide) (by decide), hpa4, hm1i,
              hremSub]) fun r18 hr18 => ?_
        refine execStraightLineCT_nil ⟨rfl, rfl, hdm2W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_same _ (by decide)]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_of_ne _ (by decide),
            hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_same _ (by decide)]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_of_ne _ (by decide),
            hr16, RegFile.get_set_same _ (by decide)]
        · rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17, RegFile.get_set_of_ne _ (by decide),
            hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_of_ne _ (by decide),
              hr14t0]
          exact hPairEq.2.2
        · rw [hr18, RegFile.get_set_same _ (by decide)]
        · intro r hr; rcases hr with rfl | rfl | rfl <;> (
            rw [hr18, RegFile.get_set_of_ne _ (by decide), hr17,
              RegFile.get_set_of_ne _ (by decide),
              hr16, RegFile.get_set_of_ne _ (by decide), hr15, RegFile.get_set_of_ne _ (by decide),
              hr14o _ (by decide) (by decide) (by decide) (by decide)]; exact poth _ (by simp))
        · simp only [feAddIterLeak, List.take, List.append_assoc, List.cons_append,
            List.nil_append]; rfl
      · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
          ⟨rfl, rfl, hdm1, ha0_1, ha1_1, ha2_1, ht0_1, ha4_1, hoth1, htr1⟩
        dsimp only at hdm1 ha0_1 ha1_1 ha2_1 ht0_1 ha4_1 hoth1 htr1
        refine byteStepCT_bne_step hbneFd (tgtOff := 112) (by decide) (by decide)
          (fun hne => .done _ (.loop (rem - 1, tr1 ++ [.fetch (0x0008#32 + 160#32) 2, .branch true])
            ⟨?_, rfl⟩ (by change rem - 1 < rem; omega) ?_))
          (fun heq => .done _ (.break ?_))
        · have hrem2 : rem ≥ 2 := by
            by_cases h1 : rem = 1
            · rw [h1, Nat.sub_self] at ha4_1; rw [ha4_1,
                RegFile.get_x0] at hne; exact absurd rfl hne
            · omega
          have hk1 : 4 - (rem - 1) = k + 1 := by omega
          exact ⟨by omega, by omega, rfl, rfl, hk1 ▸ hdm1, hk1 ▸ ha0_1, hk1 ▸ ha1_1, hk1 ▸ ha2_1,
            hk1 ▸ ht0_1, ha4_1, hoth1⟩
        · rintro s ⟨hpc', hcs', hdm', ha0', ht0', hoth', htr'⟩
          refine ⟨hpc', hcs', hdm', ha0', ht0', hoth', ?_⟩
          dsimp only at htr' ⊢
          rw [htr', htr1]
          have hrem2 : rem ≥ 2 := by
            by_cases h1 : rem = 1
            · rw [h1, Nat.sub_self] at ha4_1; rw [ha4_1,
                RegFile.get_x0] at hne; exact absurd rfl hne
            · omega
          have hlk : (feAddIterLeak a0 a1 a2 k true).take 26 ++
              [.fetch (0x0008#32 + 160#32) 2, .branch true] ++ loopLeakFrom (rem - 1) =
              loopLeakFrom rem := by
            have h3 : rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
            rcases h3 with rfl | rfl | rfl <;>
              (simp only [loopLeakFrom, feAddIterLeak, List.take,
                List.cons_append, List.nil_append, k]; rfl)
          simpa only [List.append_assoc] using congrArg (tr ++ ·) hlk
        · have hrem1 : rem = 1 := by
            rw [ha4_1, RegFile.get_x0] at heq
            have hnat := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at hnat
            rw [Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 32)] at hnat; omega
          subst hrem1
          have hk3 : k + 1 = 4 := rfl
          rw [hk3] at hdm1 ha0_1 ht0_1
          refine ⟨rfl, rfl, ?_, ha0_1, ht0_1, hoth1, ?_⟩
          · have h8 : us.take (2 * 4) ++ old.drop (2 * 4) = us := by
              rw [List.drop_eq_nil_of_le (by omega), List.append_nil]; rfl
            rwa [h8] at hdm1
          · dsimp only; rw [htr1]
            have hlk : (feAddIterLeak a0 a1 a2 3 true).take 26 ++
                [.fetch (0x0008#32 + 160#32) 2, .branch false] = loopLeakFrom 1 := by
              simp only [loopLeakFrom, feAddIterLeak, List.take,
                List.cons_append, List.nil_append]; rfl
            simpa only [List.append_assoc] using congrArg (tr ++ ·) hlk
    have hLoopAll := tailrec_loop
      (initial := (⟨⟨⟨rfL, dm0, csrs0⟩, pcAt 0x0008#32 112⟩, trL⟩ : MachineStateCT 32))
      (Ghost := Nat × LeakTrace 32)
      (fun g s => loopInv g.1 s ∧ s.leak = g.2)
      onExit
      (InvImage (· < ·) Prod.fst) (InvImage.wf Prod.fst Nat.lt_wfRel.wf) (4, trL)
      ⟨⟨by omega, by omega, rfl, rfl, by simpa using hmem, by simpa using hLa0,
        by simpa using hLa1, by simpa using hLa2, hLt0, hLa4, hLoth⟩, rfl⟩
      hLoopStep (fun _ h => h)
    -- Step 3: `addi a0, a0, -32` -> `jal t2, .Llazy_load8` -> `feAddCalcK` -> `j
    -- .Llazy_fold_add_reg`!
    refine eventually_trans _ _ _ _ hLoopAll ?_
    rintro ⟨⟨⟨rfE, dmE, csrsE⟩, pcE⟩, trE⟩ ⟨rfl, rfl, hdmE, hEa0, hEt0, hEoth, hEtr⟩
    refine eventually_trans _ _ _ _
      (fe_add_epilogue_ct hra hal0 hraEven hEa0 hEt0 hEoth hdmE) ?_
    rintro stOut ⟨hpcOut, hdmOut, ha0Out, hothOut, htrOut⟩
    have hOutEq : lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7
        (c7 + if (u7 + c7).ult c7 then 1#32 else 0#32) = feAddWords xs ys := by
      simp only [feAddWords, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    rw [hOutEq] at hdmOut
    refine .done _ ⟨hpcOut, hdmOut, ha0Out, hothOut, ?_⟩
    dsimp only at hEtr hLtr
    rw [htrOut, hEtr, hLtr]
    simp only [feAddLeak, loopLeakFrom, List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
