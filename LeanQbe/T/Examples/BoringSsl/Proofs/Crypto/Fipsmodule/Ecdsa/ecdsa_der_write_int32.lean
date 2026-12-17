/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_der_write_int32`

Proves `ecdsa_der_write_int32_wp` against `ecdsaDerWriteInt32Spec ro`, refining
`Ref.ecdsaDerEncodeInt32` (`3..35` bytes written into prefix of `region out 35`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem stripLeadingZeros_cons_ne {b b2 : UInt8} {tl : List UInt8} (hb : b ≠ 0) :
    stripLeadingZeros (b :: b2 :: tl) = b :: b2 :: tl := by
  unfold stripLeadingZeros
  split
  · rename_i h; cases h
  · rename_i h; cases h
  · rename_i h; injection h with h0; exact absurd h0 hb
  · rfl

private theorem stripLeadingZeros_drop_eq :
    ∀ (bs : List UInt8) (k : Nat) (hk : k < bs.length),
      (∀ (j : Nat) (_hj : j < k), bs[j]'(by omega) = 0) →
      (k = bs.length - 1 ∨ bs[k] ≠ 0) →
      stripLeadingZeros bs = bs.drop k
  | [], _, hk, _, _ => by simp at hk
  | [b], 0, _, _, _ => by simp [stripLeadingZeros]
  | [b], k + 1, hk, _, _ => by simp at hk
  | b :: b2 :: tl, 0, _, _, hstop => by
    rcases hstop with hlast | hne
    · simp at hlast
    · simp only [List.getElem_cons_zero] at hne
      simp [stripLeadingZeros_cons_ne hne]
  | b :: b2 :: tl, k + 1, hk, hall, hstop => by
    have hb0 : b = 0 := hall 0 (Nat.zero_lt_succ k)
    subst hb0
    have hrec := stripLeadingZeros_drop_eq (b2 :: tl) k
      (by simp at hk; omega)
      (fun j hj => hall (j + 1) (by omega))
      (by
        rcases hstop with hlast | hne
        · left; simp at hlast ⊢; omega
        · right; simpa using hne)
    simpa [stripLeadingZeros, List.drop_succ_cons] using hrec

private theorem byte_hi_bit_iff (b : UInt8) :
    ((BitVec.setWidth 32 b.toBitVec &&& (128 : BitVec 32)) != (0 : BitVec 32)) =
      ((b &&& 0x80) != 0) := by
  by_cases h : (b &&& 0x80) != 0
  · rw [h]; apply bne_iff_ne.mpr; intro hz
    have h' := bne_iff_ne.mp h; apply h'
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hz
    simpa [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt] using this
  · simp only [Bool.not_eq_true] at h; rw [h]
    apply bne_eq_false_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h0 : (b &&& 0x80) = 0 := by
      by_cases hbz : (b &&& 0x80) = 0
      · exact hbz
      · exact absurd (bne_iff_ne.mpr hbz) (by rw [h]; decide)
    have h0n : (b.toBitVec &&& 128#8).toNat = 0 := by
      have hbv : (b &&& 0x80).toBitVec = b.toBitVec &&& 128#8 := rfl
      rw [← hbv, h0]; rfl
    simpa [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt] using h0n

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_der_write_int32`. -/
public theorem ecdsa_der_write_int32_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, ecdsaDerWriteInt32Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_der_write_int32_body a m Q X := by
  rintro ⟨outPtr, bePtr, ⟨⟩⟩ m Q X ⟨beBs, R, hlen, hm0, hfr, hQ⟩
  unfold Func.wpRoInd ecdsa_der_write_int32_body
  have hbeLe : beBs.length ≤ 2 ^ 64 := by rw [hlen]; decide
  have hbeLt : beBs.length < 2 ^ 64 := by rw [hlen]; decide
  have hbAll0 : BytesReadable ro m bePtr beBs := ecdsaFrameReadable_to_bytesReadable hm0 hfr
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
  -- Shared post-loop proof for any `i ≤ 31` where `beBs.drop i = stripLeadingZeros beBs`
  have hPost : ∀ (i : Nat) (hi : i ≤ 31) (hall : ∀ (j : Nat) (_hj : j < i), beBs[j]'(by omega) = 0)
      (hstop : i = 31 ∨ beBs[i]'(by omega) ≠ 0),
      let bFirst := beBs[i]'(by omega)
      let mag := 32 - i
      let pad : Nat := if (bFirst &&& 0x80) != 0 then 1 else 0
      ∀ (m_post : Mem 64),
        (Eq (([0x02, UInt8.ofNat (mag + pad)] ++ (if pad = 1 then [0x00] else [])).At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 (2 + pad)) mag ⋆
          region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)) ⋆ R) m_post →
        EcdsaFrameReadable ro m_post R bePtr beBs →
        ∃ P E,
          Γ "bssl_memcpy_u8" [i64, i64, i64] []
            (outPtr + BitVec.ofNat 64 (2 + pad), bePtr + BitVec.ofNat 64 i,
              BitVec.ofNat 64 mag, ()) m_post P E ∧
          (∀ r m4, P r m4 → Q (BitVec.ofNat 64 (2 + pad + mag), ()) m4) ∧
          (∀ g cs xs m4, E g cs xs m4 → X g cs xs m4) := by
    intro i hi hall hstop bFirst mag pad m_post hm_post hfr_post
    have hmag : stripLeadingZeros beBs = beBs.drop i :=
      stripLeadingZeros_drop_eq beBs i (by omega) hall
        (hstop.elim (fun h => Or.inl (by omega)) Or.inr)
    have hmagCons : beBs.drop i = bFirst :: beBs.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hmagLen : (beBs.drop i).length = mag := by simp [mag, hlen]
    have henc : ecdsaDerEncodeInt32 beBs =
        ([0x02, UInt8.ofNat (mag + pad)] ++ (if pad = 1 then [0x00] else [])) ++ beBs.drop i := by
      unfold ecdsaDerEncodeInt32; rw [hmag, hmagCons]
      by_cases hhi : (bFirst &&& 0x80) != 0
      · have hpad1 : pad = 1 := by simp [pad, hhi]
        simp only [hhi, ↓reduceIte, hpad1, List.length_cons, ← hmagCons, hmagLen,
          List.cons_append, List.nil_append]
      · simp only [Bool.not_eq_true] at hhi
        have hpad0 : pad = 0 := by simp [pad, hhi]
        simp only [hhi, Bool.false_eq_true, ↓reduceIte, hpad0, show ¬(0 = 1) by decide,
          Nat.add_zero, List.append_nil, ← hmagCons, hmagLen, List.cons_append, List.nil_append]
    have hencL : (ecdsaDerEncodeInt32 beBs).length = 2 + pad + mag := by
      rw [henc]; by_cases hhi : (bFirst &&& 0x80) != 0
      · have hpad1 : pad = 1 := by simp [pad, hhi]
        simp [hpad1, hmagLen]; omega
      · simp only [Bool.not_eq_true] at hhi
        have hpad0 : pad = 0 := by simp [pad, hhi]
        simp [hpad0, hmagLen]; omega
    have hfrSlice : (∀ mr, (Eq (([0x02, UInt8.ofNat (mag + pad)] ++
        (if pad = 1 then [0x00] else [])).At outPtr) ⋆
        region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)) ⋆ R) mr →
        ∃ R', (Eq ((beBs.drop i).At (bePtr + BitVec.ofNat 64 i)) ⋆ R') mr) ∨
        (m_post.inter ro.mem = ∅ ∧ ∃ R_ro,
          (Eq ((beBs.drop i).At (bePtr + BitVec.ofNat 64 i)) ⋆ R_ro) ro.mem) := by
      rcases hfr_post with hram | ⟨hdisj, R_ro, hro⟩
      · left; intro mr hmr
        obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmr :
          (R ⋆ (Eq (([0x02, UInt8.ofNat (mag + pad)] ++ (if pad =
            1 then [0x00] else [])).At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)))) mr)
        obtain ⟨R0, hR0⟩ := hram mR hmRP
        obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R0, hR0⟩ (off := i) (len :=
          mag) (by omega) hbeLe
        rw [List.take_of_length_le (by rw [List.length_drop, hlen]; omega)] at hR1
        exact ⟨R1 ⋆ _, by have h := sep_subst_eq_l hmREq hR1; fperm h⟩
      · right; refine ⟨hdisj, ?_⟩
        obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R_ro, hro⟩ (off := i) (len :=
          mag) (by omega) hbeLe
        rw [List.take_of_length_le (by rw [List.length_drop, hlen]; omega)] at hR1
        exact ⟨R1, hR1⟩
    refine ⟨fun _ m4 => (Eq ((beBs.drop i).At (outPtr + BitVec.ofNat 64 (2 + pad))) ⋆
        (Eq (([0x02, UInt8.ofNat (mag + pad)] ++ (if pad = 1 then [0x00] else [])).At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)) ⋆ R)) m4,
      X,
      hCpy _ _ _ _ (Or.inr (Or.inr ⟨beBs.drop i, _,
        by rw [hmagLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64)]; fperm hm_post,
        hfrSlice, fun _ h => h⟩)),
      fun ⟨⟩ m4 hm4 => ?_, fun _ _ _ _ hx => hx⟩
    rw [← hencL]
    have hpfxL : ([0x02, UInt8.ofNat (mag + pad)] ++ (if pad = 1 then [0x00] else [])).length =
        2 + pad := by
      by_cases hhi : (bFirst &&& 0x80) != 0 <;> simp [pad, hhi]
    have hfin : (Eq ((ecdsaDerEncodeInt32 beBs).At outPtr) ⋆
        region (outPtr + BitVec.ofNat 64 (ecdsaDerEncodeInt32 beBs).length)
          (35 - (ecdsaDerEncodeInt32 beBs).length) ⋆ R) m4 := by
      dsimp only at hm4
      have hpadLe : pad ≤ 1 := by dsimp only [pad]; split <;> omega
      rw [hencL, henc, Mem.At_append_sep _ _ outPtr (by rw [hpfxL, hmagLen]; omega), hpfxL]
      fperm hm4
    exact hQ m4 hfin
  -- Helper to execute the two/three header stores after the loop exits at index `i`
  have hPrep : ∀ (i : Nat) (hi : i ≤ 31) (bFirst : UInt8),
      let mag := 32 - i
      let pad : Nat := if (bFirst &&& 0x80) != 0 then 1 else 0
      let lenBv : BitVec 8 := BitVec.setWidth 8 (BitVec.ofNat 64 mag + BitVec.ofNat 64 pad)
      ∃ (hst0 : storeOk m i8 outPtr),
      ∃ (hst1 : storeOk (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64)),
        (pad = 0 →
          (Eq ([0x02, UInt8.ofNat (mag + pad)].At outPtr) ⋆
            region (outPtr + 2#64) mag ⋆
            region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)) ⋆ R)
            (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) ∧
          EcdsaFrameReadable ro (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv)
            R bePtr beBs) ∧
        (pad = 1 →
          ∃ (hst2 : storeOk (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) i8
              (outPtr + 2#64)),
            (Eq ([0x02, UInt8.ofNat (mag + pad), 0x00].At outPtr) ⋆
              region (outPtr + 3#64) mag ⋆
              region (outPtr + BitVec.ofNat 64 (2 + pad + mag)) (35 - (2 + pad + mag)) ⋆ R)
              (storeMem (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) i8
                (outPtr + 2#64) 0#8) ∧
            EcdsaFrameReadable ro
              (storeMem (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) i8
                (outPtr + 2#64) 0#8) R bePtr beBs) := by
    intro i hi bFirst mag pad lenBv
    obtain ⟨bs0, hbs0L, hmB0⟩ := sep_region_to_bytes hm0
    obtain ⟨hst0, hm1⟩ := Base.store_byte_off outPtr bs0 35 0 2#8 R m hbs0L (by decide)
      (by decide) hmB0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0 hm1
    obtain ⟨hst1, hm2⟩ := Base.store_byte_off outPtr _ 35 1 lenBv R _ (by simp [hbs0L])
      (by decide) (by decide) hm1
    have hlenU8 : UInt8.ofNat lenBv.toNat = UInt8.ofNat (mag + pad) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have hpadLe : pad ≤ 1 := by dsimp only [pad]; split <;> omega
      simp [lenBv, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pad < 2 ^ 64)]
    have hfr2 := ecdsaFrameReadable_storeMem (v := lenBv) hst1
      (ecdsaFrameReadable_storeMem (v := 2#8) hst0 hfr)
    refine ⟨hst0, hst1, ?_, ?_⟩
    · intro hp0
      refine ⟨?_, hfr2⟩
      let cur2 := (bs0.set 0 (UInt8.ofNat (2#8).toNat)).set 1 (UInt8.ofNat lenBv.toNat)
      have hcur2L : cur2.length = 35 := by simp [cur2, hbs0L]
      have htake2 : cur2.take 2 = [0x02, UInt8.ofNat (mag + pad)] := by
        rcases bs0 with _ | ⟨x0, _ | ⟨x1, tl⟩⟩ <;> try (simp at hbs0L; done)
        simp [cur2, hlenU8]
      have hsp1 := List.take_append_drop 2 cur2
      rw [htake2] at hsp1
      have hAt1 : (Eq ([0x02, UInt8.ofNat (mag + pad)].At outPtr) ⋆
          region (outPtr + 2#64) 33 ⋆ R)
          (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) := by
        have h : (Eq (cur2.At outPtr) ⋆ R) _ := hm2
        rw [← hsp1, Mem.At_append_sep _ _ outPtr (by simp [hcur2L])] at h
        have hdL : (cur2.drop 2).length = 33 := by simp [hcur2L]
        have hr := eq_At_to_region_sep hdL (by fperm h : (Eq ((cur2.drop 2).At (outPtr + 2#64)) ⋆
          _) _)
        fperm hr
      have hsp2 := region_split_sep (p := outPtr + 2#64) (a := mag) (b := 33 - mag) (by omega)
        (by rw [show mag + (33 - mag) = 33 by omega]; fperm hAt1)
      have haddr : outPtr + 2#64 + BitVec.ofNat 64 mag =
          outPtr + BitVec.ofNat 64 (2 + pad + mag) := by
        rw [hp0, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [haddr, show 33 - mag = 35 - (2 + pad + mag) by omega] at hsp2; fperm hsp2
    · intro hp1
      obtain ⟨hst2, hm3⟩ := Base.store_byte_off outPtr _ 35 2 0#8 R _ (by simp [hbs0L])
        (by decide) (by decide) hm2
      refine ⟨hst2, ?_, ecdsaFrameReadable_storeMem hst2 hfr2⟩
      let cur3 := ((bs0.set 0 (UInt8.ofNat (2#8).toNat)).set 1
        (UInt8.ofNat lenBv.toNat)).set 2 (UInt8.ofNat (0#8).toNat)
      have hcur3L : cur3.length = 35 := by simp [cur3, hbs0L]
      have htake3 : cur3.take 3 = [0x02, UInt8.ofNat (mag + pad), 0x00] := by
        rcases bs0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, tl⟩⟩⟩ <;> try (simp at hbs0L; done)
        simp [cur3, hlenU8]
      have hsp1 := List.take_append_drop 3 cur3
      rw [htake3] at hsp1
      have hAt1 : (Eq ([0x02, UInt8.ofNat (mag + pad), 0x00].At outPtr) ⋆
          region (outPtr + 3#64) 32 ⋆ R)
          (storeMem (storeMem (storeMem m i8 outPtr 2#8) i8 (outPtr + 1#64) lenBv) i8
            (outPtr + 2#64) 0#8) := by
        have h : (Eq (cur3.At outPtr) ⋆ R) _ := hm3
        rw [← hsp1, Mem.At_append_sep _ _ outPtr (by simp [hcur3L])] at h
        have hdL : (cur3.drop 3).length = 32 := by simp [hcur3L]
        have hr := eq_At_to_region_sep hdL (by fperm h : (Eq ((cur3.drop 3).At (outPtr + 3#64)) ⋆
          _) _)
        fperm hr
      have hsp2 := region_split_sep (p := outPtr + 3#64) (a := mag) (b := 32 - mag) (by omega)
        (by rw [show mag + (32 - mag) = 32 by omega]; fperm hAt1)
      have haddr : outPtr + 3#64 + BitVec.ofNat 64 mag =
          outPtr + BitVec.ofNat 64 (2 + pad + mag) := by
        rw [hp1, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [haddr, show 32 - mag = 35 - (2 + pad + mag) by omega] at hsp2; fperm hsp2
  -- Main loop finding `first`
  refine wpRoInd_loop_pure (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => 31 - i)
    (Inv := fun i => ∃ (_ : i ≤ 31), ∀ (j : Nat) (_hj : j < i), beBs[j]'(by omega) = 0)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hJ 0 ⟨Nat.zero_le 31, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
    (hbody := fun J i ⟨hi, hall⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      -- Finish block shared by both exit branches (handles ternary `pad` join block)
      have hDoExit : (i = 31 ∨ beBs[i]'(by omega) ≠ 0) →
          ∃ v, loadVal (roLoadMem ro.mem m) i8 (bePtr + BitVec.ofNat 64 i) = some v ∧
            ∀ (Kp : Cont [i64]),
              (∀ padBv : BitVec 64,
                let magBv : BitVec 64 := (32 : BitVec 64) - BitVec.ofNat 64 i
                (storeOk m i8 (outPtr + BitVec.signExtend 64 (0 : BitVec 32)) ∧
                 storeOk (storeMem m i8 (outPtr + BitVec.signExtend 64 (0 : BitVec 32)) 2#8) i8
                   (outPtr + BitVec.signExtend 64 (1 : BitVec 32)) ∧
                 let m2 := storeMem (storeMem m i8 (outPtr +
                   BitVec.signExtend 64 (0 : BitVec 32)) 2#8)
                   i8 (outPtr + BitVec.signExtend 64 (1 : BitVec 32))
                   (BitVec.setWidth 8 (magBv + padBv))
                 ∀ (K : Cont []),
                   (∀ m_k,
                     (∃ P E,
                       Γ "bssl_memcpy_u8" [i64, i64, i64] []
                         (outPtr + (2 : BitVec 64) + padBv, bePtr + BitVec.ofNat 64 i, magBv, ())
                         m_k P E ∧
                       (∀ r m4, P r m4 → Q ((2 : BitVec 64) + padBv + magBv, ()) m4) ∧
                       (∀ g cs xs m4, E g cs xs m4 → X g cs xs m4)) → K () m_k) →
                   ((padBv != (0 : BitVec 64)) = true →
                     storeOk m2 i8 (outPtr + BitVec.signExtend 64 (2 : BitVec 32)) ∧
                     K () (storeMem m2 i8 (outPtr + BitVec.signExtend 64 (2 : BitVec 32)) 0#8)) ∧
                   ((padBv != (0 : BitVec 64)) = false → K () m2)) →
                Kp (padBv, ()) m) →
              ((BitVec.setWidth 32 v &&& (128 : BitVec 32) != (0 : BitVec 32)) = true →
                Kp (1#64, ()) m) ∧
              ((BitVec.setWidth 32 v &&& (128 : BitVec 32) != (0 : BitVec 32)) = false →
                Kp (0#64, ()) m) := by
        intro hstop
        refine ⟨(beBs[i]'(by omega)).toBitVec,
          load_byte_of_bytesReadable hbAll0 (i := i) (by omega) hbeLt, fun Kp hKp => ?_⟩
        rw [byte_hi_bit_iff]
        have hsub32 : (32 : BitVec 64) - BitVec.ofNat 64 i = BitVec.ofNat 64 (32 - i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 32 - i < 2 ^ 64)]; omega
        obtain ⟨hst0, hst1, hP0, hP1⟩ := hPrep i hi (beBs[i]'(by omega))
        by_cases hhi : (beBs[i]'(by omega) &&& 0x80) != 0
        · simp only [hhi, ↓reduceIte] at hst0 hst1 hP1 ⊢
          refine ⟨fun _ => hKp 1#64 ?_, fun hf => absurd hf (by decide)⟩
          dsimp only; rw [hse0, hse1, hse2, BitVec.add_zero, hsub32]
          refine ⟨hst0, hst1, fun K hK => ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩⟩
          obtain ⟨hst2, hm3, hfr3⟩ := hP1 trivial
          refine ⟨hst2, hK _ ?_⟩
          have hp := hPost i hi hall hstop _ (by simpa [hhi] using hm3) hfr3
          have hadd2 : outPtr + (2 : BitVec 64) + 1#64 = outPtr + BitVec.ofNat 64 (2 + 1) := by
            bv_omega
          have hret2 : (2 : BitVec 64) + 1#64 + BitVec.ofNat 64 (32 - i) =
              BitVec.ofNat 64 (2 + 1 + (32 - i)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 32 - i < 2 ^ 64)]
          rw [hadd2, hret2]; simpa [hhi] using hp
        · simp only [Bool.not_eq_true] at hhi
          simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hst0 hst1 hP0 ⊢
          refine ⟨fun ht => absurd ht (by decide), fun _ => hKp 0#64 ?_⟩
          dsimp only; rw [hse0, hse1, hse2, BitVec.add_zero, hsub32]
          refine ⟨hst0, hst1, fun K hK => ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
          obtain ⟨hm2, hfr2⟩ := hP0 trivial
          refine hK _ ?_
          have hp := hPost i hi hall hstop _ (by simpa [hhi] using hm2) hfr2
          have hadd2 : outPtr + (2 : BitVec 64) + 0#64 = outPtr + BitVec.ofNat 64 (2 + 0) := by
            bv_omega
          have hret2 : (2 : BitVec 64) + 0#64 + BitVec.ofNat 64 (32 - i) =
              BitVec.ofNat 64 (2 + 0 + (32 - i)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 32 - i < 2 ^ 64)]
          rw [hadd2, hret2]; simpa [hhi] using hp
      intro ⟨K_exit, ⟨⟩⟩ hK_exit
      have hRunExit : (i = 31 ∨ beBs[i]'(by omega) ≠ 0) → K_exit () m := fun hstop => by
        apply hK_exit.1
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        obtain ⟨v, hld, hpad⟩ := hDoExit hstop
        intro ⟨Kp, ⟨⟩⟩ hKp
        refine ⟨v, hld, hpad Kp fun padBv ⟨hs0, hs1, hbranch⟩ => hKp.1 (padBv, ()) m ?_⟩
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          liftCmp, CmpOp.evalBits, i8, i32, i64]
        refine ⟨hs0, hs1, fun ⟨K, ⟨⟩⟩ hK => hbranch K fun m_k hcall => hK.1 () m_k ?_⟩
        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
          i64]
        exact hcall
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      by_cases hilt : i < 31
      · have hUlt : (BitVec.ofNat 64 i).ult (31 : BitVec 64) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (31 : BitVec 64).toNat = 31 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        refine ⟨(beBs[i]'(by omega)).toBitVec,
          load_byte_of_bytesReadable hbAll0 (i := i) (by omega) hbeLt, ?_⟩
        by_cases hbi : beBs[i]'(by omega) = 0
        · have heqT : (BitVec.setWidth 32 (beBs[i]'(by omega)).toBitVec == (0 : BitVec 32)) =
              true := by rw [hbi]; decide
          refine ⟨fun _ => ?_, fun hf => absurd (heqT.symm.trans hf) (by decide)⟩
          have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
          rw [hadd1]
          exact ih (i + 1) (by omega) ⟨by omega, fun j hj => by
            by_cases hji : j < i
            · exact hall j hji
            · have hjiEq : j = i := by omega
              subst hjiEq; exact hbi⟩
        · have heqF : (BitVec.setWidth 32 (beBs[i]'(by omega)).toBitVec == (0 : BitVec 32)) =
              false := by
            apply beq_eq_false_iff_ne.mpr; intro heq; apply hbi
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            have := congrArg BitVec.toNat heq
            simpa [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (beBs[i]'(by omega)).toBitVec.isLt] using this
          exact ⟨fun ht => absurd (heqF.symm.trans ht) (by decide), fun _ => hRunExit (Or.inr hbi)⟩
      · have hieq : i = 31 := by omega
        have hUltF : (BitVec.ofNat 64 i).ult (31 : BitVec 64) = false := by rw [hieq]; decide
        exact ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => hRunExit (Or.inl hieq)⟩)

#assert_std3 ecdsa_der_write_int32_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
