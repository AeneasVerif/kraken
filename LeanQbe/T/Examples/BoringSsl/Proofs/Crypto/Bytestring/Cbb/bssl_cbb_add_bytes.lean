/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_cbb_add_bytes`

Proves `bssl_cbb_add_bytes_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbAddBytesSpec`
(supporting root and child `CBB`s, arbitrary-depth pre-flush, `FrameOrRoReadable` RAM/`.rodata`
sources, `len = 0` fast path, and null/overflow error latching).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open scoped LeanQbe.T.FC

/-- `bssl_cbb_add_bytes(cbb, data, len)` flushes active children, checks null/overflow (latching
`error = 1`), and appends `data[0..len)` (RAM or `.rodata`) into `base->buf`. -/
public theorem bssl_cbb_add_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslCbbAddBytesSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_add_bytes_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbAddBytesSpec, bsslCbbFlushThen, bsslCbbFlushSpec, ite_eq_left hcNull] at hspec
    simp only [↓reduceIte] at hspec; subst hcNull; sym => fsteps
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_then hFlush hspec fun m1 _ _ hcont => ?_
      rcases hcont with ⟨kind, base, hbaseNz, hbody⟩
      by_cases herr : (0 < len.toNat ∧ (dataPtr = 0#64 ∨ base.buf = 0#64)) ∨
          ¬ (base.len.toNat + len.toNat ≤ base.cap.toNat)
      · rw [ite_eq_left herr] at hbody; rcases hbody with ⟨R, hm1, hQ⟩
        by_cases hnullArg : 0 < len.toNat ∧ (dataPtr = 0#64 ∨ base.buf = 0#64)
        · have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hnullArg.1
          rcases hnullArg.2 with rfl | hbZ
          · sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · by_cases hdZ : dataPtr = 0#64 <;> (try subst hdZ) <;>
              exact (by sym => fcall hGetBase; fsteps; tactic =>
                dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc)
        · have hnok : ¬ (base.len.toNat + len.toNat ≤ base.cap.toNat) :=
            herr.resolve_left hnullArg
          have hcase : base.cap < base.len ∨
              (¬ (base.cap < base.len) ∧ base.cap - base.len < len) := by
            by_cases h1 : base.cap < base.len
            · exact Or.inl h1
            · refine Or.inr ⟨h1, ?_⟩; rw [BitVec.lt_def] at h1 ⊢
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
          by_cases hlenZ : len = 0#64
          · subst hlenZ
            have h1 : base.cap < base.len := by
              rw [BitVec.lt_def]
              simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at hnok; omega
            sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · have hpos : 0 < len.toNat :=
              Nat.pos_of_ne_zero fun h0 => hlenZ (BitVec.eq_of_toNat_eq (by simpa using h0))
            have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hpos
            have hdNz : dataPtr ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inl h⟩
            have hbNz : base.buf ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inr h⟩
            rcases hcase with h1 | ⟨h1, h2⟩ <;>
              exact (by sym => fcall hGetBase; fsteps; tactic =>
                dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc)
      · rw [ite_eq_right herr] at hbody
        have hok : base.len.toNat + len.toNat ≤ base.cap.toNat :=
          Classical.not_not.mp fun h => herr (Or.inr h)
        have hnot1 : ¬ (base.cap < base.len) := by rw [BitVec.lt_def]; omega
        have hsub : (base.cap - base.len).toNat = base.cap.toNat - base.len.toNat :=
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
        have hnot2 : ¬ (base.cap - base.len < len) := by rw [BitVec.lt_def, hsub]; omega
        by_cases hlenZ : len = 0#64
        · rw [ite_eq_left hlenZ] at hbody; rcases hbody with ⟨⟨R, hm1⟩, hQ⟩
          subst hlenZ; sym => fcall hGetBase; fsteps
        · rw [ite_eq_right hlenZ] at hbody
          rcases hbody with ⟨bufBs, dataBs, R, hbufL, hdataL, hm1, hread, hQ⟩
          have hpos : 0 < len.toNat :=
            Nat.pos_of_ne_zero fun h0 => hlenZ (BitVec.eq_of_toNat_eq (by simpa using h0))
          have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hpos
          have hdNz : dataPtr ≠ 0#64 := fun h => herr (Or.inl ⟨hpos, Or.inl h⟩)
          have hbNz : base.buf ≠ 0#64 := fun h => herr (Or.inl ⟨hpos, Or.inr h⟩)
          have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
          rw [buf_split_3 base.buf bufBs base.len len (by omega) hfitBuf] at hm1
          have hmidL : ((bufBs.drop base.len.toNat).take len.toNat).length = len.toNat :=
            List.length_take_of_le (by rw [List.length_drop]; omega)
          have hregMid : ∀ m0, Eq (((bufBs.drop base.len.toNat).take len.toNat).At
              (base.buf + base.len)) m0 → region (base.buf + base.len) len.toNat m0 :=
            fun _ h0 => h0 ▸ ⟨_, hmidL, rfl⟩
          let Rmem : Mem 64 → Prop :=
            CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆
            Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
            Eq ((bufBs.drop (base.len.toNat + len.toNat)).At (base.buf + base.len + len)) ⋆ R
          have hm1R : (region (base.buf + base.len) len.toNat ⋆
              (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆
              Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
              Eq ((bufBs.drop (base.len.toNat + len.toNat)).At
                (base.buf + base.len + len)) ⋆ R)) m1 :=
            sep_mono hregMid (by fperm hm1)
          have hsrcRead : (∀ mr, Rmem mr → ∃ R', (Eq (dataBs.At dataPtr) ⋆ R') mr) ∨
              (m1.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (dataBs.At dataPtr) ⋆ R_ro) ro.mem) := by
            rcases hread with hRam | hRo
            · refine Or.inl fun mr hmr => ?_
              have hsp : (R ⋆ (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆
                  Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
                  Eq ((bufBs.drop (base.len.toNat + len.toNat)).At
                    (base.buf + base.len + len)))) mr := by dsimp only [Rmem] at hmr; fperm hmr
              obtain ⟨mR, mO, hu, hd, hR, hO⟩ := sep_iff.mp hsp
              obtain ⟨R', hdR⟩ := hRam mR hR
              refine ⟨R' ⋆ Eq mO, ?_⟩
              have h1 : ((Eq (dataBs.At dataPtr) ⋆ R') ⋆ Eq mO) mr :=
                sep_iff.mpr ⟨mR, mO, hu, hd, hdR, rfl⟩
              fperm h1
            · exact Or.inr hRo
          clear hm1
          sym =>
            fcall hGetBase; fsteps; tactic =>
              have hm1R' : (region (base.buf + base.len) len.toNat ⋆ Rmem) m1 := by
                dsimp only [Rmem]; fperm hm1R
              refine FC.Head.head_wpRoInd_call rfl
                (hMemcpy _ m1 _ X (Or.inr (Or.inr ⟨dataBs, Rmem, hdataL, hm1R', hsrcRead, ?_⟩)))
              intro m2 hm2
              have hm2' : (CbbHeadMem cbbPtr 0#64 kind ⋆ Eq (base.At (kind.basePtr cbbPtr)) ⋆
                  Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
                  Eq (dataBs.At (base.buf + base.len)) ⋆
                  Eq ((bufBs.drop (base.len.toNat + len.toNat)).At
                    (base.buf + base.len + len)) ⋆ R) m2 := by dsimp only [Rmem] at hm2; fperm hm2
              sym =>
                fsteps; tactic =>
                  rw [← buf_merge_3 base.buf bufBs dataBs base.len len hdataL (by omega) hfitBuf]
                  framecalc

#assert_std3 bssl_cbb_add_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
