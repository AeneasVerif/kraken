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
# FrameCalc V2.9 Functional Proof for `cbb_add_length_prefixed`

Proves `cbb_add_length_prefixed_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbAddLenPrefixedSpec`
(supporting both root and child `CBB`s via `CbbKind`, arbitrary-depth pre-flush, null/overflow
guards, and child-slot initialization).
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-- `cbb_add_length_prefixed(cbb, out_contents, len_len)` flushes active children, reserves
`len_len` zero bytes, and initializes `out_contents` as a linked child `CBB` (root or child). -/
public theorem cbb_add_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslCbbAddLenPrefixedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ cbb_add_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, lenLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd cbb_add_length_prefixed_body
  by_cases hbad : cbbPtr = 0#64 ∨ outPtr = 0#64
  · rw [bsslCbbAddLenPrefixedSpec, ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases hc : cbbPtr = 0#64 <;> (try subst hc) <;> exact (by sym => fsteps)
  rw [bsslCbbAddLenPrefixedSpec, ite_eq_right hbad] at hspec
  have hcNz : cbbPtr ≠ 0#64 := fun h => hbad (Or.inl h)
  have hoNz : outPtr ≠ 0#64 := fun h => hbad (Or.inr h)
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_then hFlush hspec fun m1 _ _ hcont => ?_
      rcases hcont with ⟨kind, base, hbaseNz, hbody⟩
      have hnNat : (lenLen.setWidth 64).toNat = lenLen.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lenLen.isLt (by decide))]
      by_cases hbufZ : base.buf = 0#64
      · rw [ite_eq_left hbufZ] at hbody; rcases hbody with ⟨⟨R, hm1⟩, hQ⟩
        sym => fcall hGetBase; fsteps
      · rw [ite_eq_right hbufZ] at hbody
        by_cases hok : base.len.toNat + lenLen.toNat ≤ base.cap.toNat
        · rw [ite_eq_left hok] at hbody
          rcases hbody with ⟨bufBs, R, hbufL, hm1, hQ⟩
          have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
          obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok (len := base.len) (cap := base.cap)
            (d := lenLen.setWidth 64) (by rw [hnNat]; exact hok)
          rw [buf_split_3 base.buf bufBs base.len (lenLen.setWidth 64)
            (by rw [hnNat]; omega) hfitBuf] at hm1
          have hmidL : ((bufBs.drop base.len.toNat).take (lenLen.setWidth 64).toNat).length =
              (lenLen.setWidth 64).toNat :=
            List.length_take_of_le (by rw [List.length_drop, hnNat]; omega)
          have hregMid : ∀ m0, Eq (((bufBs.drop base.len.toNat).take
              (lenLen.setWidth 64).toNat).At (base.buf + base.len)) m0 →
              region (base.buf + base.len) (lenLen.setWidth 64).toNat m0 :=
            fun _ h0 => h0 ▸ ⟨_, hmidL, rfl⟩
          have hm1R := sep_mono hregMid (by fperm hm1 : (Eq _ ⋆ (CbbHeadMem cbbPtr 0#64 kind ⋆
            Eq (base.At (kind.basePtr cbbPtr)) ⋆
            Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
            Eq ((bufBs.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
              (base.buf + base.len + lenLen.setWidth 64)) ⋆ region outPtr 48 ⋆ R)) m1)
          clear hm1
          sym =>
            fcall hGetBase; fsteps; fcall! hZero; fsteps; fcall! hZero
            ftactic =>
              rename_i mOut
              have hmCh : (cell64 outPtr 0#64 ⋆ cell (t := i8) (outPtr + 8#64) 0#8 ⋆
                  region (outPtr + 9#64) 7 ⋆
                  Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8,
                         _bf_17 := 0#8, _pad0 := 0#48 } : cbb_child_st).At (outPtr + 16#64)) ⋆
                  region (outPtr + 40#64) 8 ⋆
                  (cell64 cbbPtr 0#64 ⋆ CbbHeadTail cbbPtr kind ⋆
                    Eq (({ base with len := base.len + lenLen.setWidth 64 } :
                      cbb_buffer_st).At (kind.basePtr cbbPtr)) ⋆
                    Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
                    Eq ((List.replicate (lenLen.setWidth 64).toNat (0 : UInt8)).At
                      (base.buf + base.len)) ⋆
                    Eq ((bufBs.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
                      (base.buf + base.len + lenLen.setWidth 64)) ⋆ R)) mOut := by
                have h48 : (Eq ((List.replicate 48 (0 : UInt8)).At outPtr) ⋆
                    (CbbHeadMem cbbPtr 0#64 kind ⋆
                      Eq (({ base with len := base.len + lenLen.setWidth 64 } :
                        cbb_buffer_st).At (kind.basePtr cbbPtr)) ⋆
                      Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
                      Eq ((List.replicate (lenLen.setWidth 64).toNat (0 : UInt8)).At
                        (base.buf + base.len)) ⋆
                      Eq ((bufBs.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
                        (base.buf + base.len + lenLen.setWidth 64)) ⋆ R)) mOut := by
                  dsimp only [bytes] at hm
                  rw [show (48 : BitVec 64).toNat = 48 from rfl] at hm
                  fperm hm
                have h0 := zero48_to_child_init outPtr h48
                rw [CbbHeadMem_eq cbbPtr 0#64 kind] at h0; fperm h0
              clear hm
            fsteps; tactic =>
              rw [← hnNat, ← buf_merge_3 base.buf bufBs
                (List.replicate (lenLen.setWidth 64).toNat 0) base.len (lenLen.setWidth 64)
                List.length_replicate (by rw [hnNat]; omega) hfitBuf]
              rw [CbbHeadMem_eq cbbPtr outPtr kind]
              unfold bsslCbbChildSlot bsslCbbChildSlotRaw
              rw [show (0#1 : BitVec 1).setWidth 8 = 0#8 from rfl]
              let sCh : cbb_child_st :=
                cbb_child_st.mk (kind.basePtr cbbPtr) base.len lenLen 0#8 0#48
              let bNew : cbb_buffer_st := { base with len := base.len + lenLen.setWidth 64 }
              let R0 := cell64 cbbPtr outPtr ⋆ CbbHeadTail cbbPtr kind
              let R1 := cell64 outPtr 0#64 ⋆ cell (t := i8) (outPtr + 8#64) 1#8 ⋆
                region (outPtr + 9#64) 7
              let Rbuf := Eq ((bufBs.take base.len.toNat).At base.buf) ⋆
                Eq ((List.replicate (lenLen.setWidth 64).toNat 0).At (base.buf + base.len)) ⋆
                Eq ((bufBs.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
                  (base.buf + base.len + lenLen.setWidth 64))
              have hre : ∀ m0, (Eq (sCh.At (outPtr + 16#64)) ⋆
                  (R0 ⋆ R1 ⋆ region (outPtr + 40#64) 8 ⋆
                    Eq (bNew.At (kind.basePtr cbbPtr)) ⋆ Rbuf ⋆ R)) m0 →
                  (R0 ⋆ (R1 ⋆ Eq (sCh.At (outPtr + 16#64)) ⋆ region (outPtr + 40#64) 8) ⋆
                    Eq (bNew.At (kind.basePtr cbbPtr)) ⋆ Rbuf ⋆ R) m0 :=
                fun _ h => by fperm h
              refine hre _ ?_
              refine sep_eq_target (by dsimp only [R0, R1, Rbuf, bNew]; framecalc) ?_
              fold_pk; exact cbbChild_clear_asn1 (kind.basePtr cbbPtr) base.len lenLen
        · rw [ite_eq_right hok] at hbody; rcases hbody with ⟨R, hm1, hQ⟩
          by_cases h1 : base.len + lenLen.setWidth 64 < base.len
          · sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · have h2 : base.cap < base.len + lenLen.setWidth 64 :=
              cbb_add_bv_err (by rw [hnNat]; exact hok) h1
            sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

#assert_std3 cbb_add_length_prefixed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
