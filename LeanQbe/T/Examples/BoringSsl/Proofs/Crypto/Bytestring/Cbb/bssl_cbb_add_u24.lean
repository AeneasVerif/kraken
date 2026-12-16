/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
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
# FrameCalc V2.9 Functional Proof for `bssl_cbb_add_u24`

Proves `bssl_cbb_add_u24_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbAddU24Spec` (root or child
`CBB`, rejecting `v ≥ 2^24` via `cbb_on_error`, zero spatial `region 0#64 1`, pure `nullReserved`
gated on success).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-- `bssl_cbb_add_u24(cbb, v)` rejects `v > 0xffffff` via `cbb_on_error`, and otherwise appends
`Ref.encodeU24BE v.toNat` with zero spatial `region 0#64 1`. -/
public theorem bssl_cbb_add_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" (bsslCbbAddBytesSpec ro)) :
    ∀ a m Q X, bsslCbbAddU24Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u24_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u24_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbAddU24Spec, bsslCbbAddFixedBytes, bsslCbbFlushThen, bsslCbbFlushSpec,
      ite_eq_left hcNull] at hpre
    simp only [↓reduceIte] at hpre; subst hcNull; sym => fsteps
  unfold bsslCbbAddU24Spec bsslCbbAddFixedBytes at hpre
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_then hFlush hpre fun m1 hcNz hwit hcont => ?_
      rcases hwit with ⟨kindF, baseF, RF, _, herrF, hmF⟩
      rcases hcont with ⟨kind, base, hbaseNz, hbody⟩
      have hlen3 : (encodeU24BE v.toNat).length = 3 := rfl
      simp only [hlen3] at hbody
      by_cases hv : v.toNat < 2 ^ 24
      · have hnotGt : ¬ (0xffffff#32 < v) := by
          rw [BitVec.lt_def, show (0xffffff#32 : BitVec 32).toNat = 16777215 from rfl]; omega
        have hpre1 : bsslCbbAddFixedBytes ro True (encodeU24BE v.toNat) cbbPtr m1 Q := by
          dsimp only [bsslCbbAddFixedBytes, bsslCbbFlushThen, bsslCbbFlushSpec]
          rw [ite_eq_right hcNz]
          by_cases hfit : base.buf ≠ 0#64 ∧ base.len.toNat + 3 ≤ base.cap.toNat
          · rw [ite_eq_left ⟨hv, hfit⟩] at hbody
            rcases hbody with ⟨hnull, bufBs, R, hbufL, hm1B, hQ1⟩
            have herr0 : base.error = 0#1 := by
              have heq := cbb_base_error_eq_of_mem (R1 := Eq (bufBs.At base.buf) ⋆ R)
                (by fperm hm1B) hmF
              rw [heq, herrF]
            refine ⟨kind, [], Eq (bufBs.At base.buf) ⋆ R, ?_⟩
            rw [ite_eq_right hbaseNz]; refine ⟨base, ?_⟩
            rw [ite_eq_right (by simp [herr0])]
            refine ⟨by fperm hm1B, ?_⟩
            simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
            refine ⟨kind, base, hbaseNz, ?_⟩
            rw [ite_eq_left ⟨trivial, hfit⟩]
            exact ⟨hnull, bufBs, R, hbufL, hm1B, hQ1⟩
          · rw [ite_eq_right (fun h : v.toNat < 2 ^ 24 ∧ _ => hfit h.2)] at hbody
            rcases hbody with ⟨R, hm1B, hQ0⟩
            have herr0 : base.error = 0#1 := by
              have heq := cbb_base_error_eq_of_mem hm1B hmF; rw [heq, herrF]
            refine ⟨kind, [], R, ?_⟩
            rw [ite_eq_right hbaseNz]; refine ⟨base, ?_⟩
            rw [ite_eq_right (by simp [herr0])]
            refine ⟨hm1B, ?_⟩
            simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte, hlen3]
            refine ⟨kind, base, hbaseNz, ?_⟩
            rw [ite_eq_right (fun h : True ∧ _ => hfit h.2)]
            exact ⟨R, hm1B, hQ0⟩
        sym =>
          fstep; fstep; ftactic =>
            refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
              fun p bs _ hbsL hroDisj m_all hmAll done hdone => ?_
            sym => fsteps; ftactic =>
              refine cbb_add_fixed_bytes_stack (dataBs := encodeU24BE v.toNat) (m := m1) hAdd
                (by simp [encodeU24BE]) (by simp [encodeU24BE])
                (cbb_bytesAt_inter_ro_eq_empty hroDisj (by simp [encodeU24BE]; omega))
                ?_ (fun res m_out h => hdone res m_out (by
                  rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
                hpre1
              refine sep_eq_target_r (by framecalc) ?_; fold_pk
              let b0 : List UInt8 :=
                List.take 2 (Int.toBytes 2 (0#16).toInt ++ List.drop 2 bs) ++
                  Int.toBytes 1 (0#8).toInt ++
                  List.drop (2 + 1) (Int.toBytes 2 (0#16).toInt ++ List.drop 2 bs)
              have hb0L : b0.length = 3 := by
                dsimp only [b0]; simp only [List.length_append, List.length_take,
                  List.length_drop, Int.toBytes_length]; omega
              have h2 := write_2_eq b0 0
                (((v >>> 16) &&& 255#32).setWidth 8) (((v >>> 8) &&& 255#32).setWidth 8)
                (by omega)
              have h3 := write_next ((v &&& 255#32).setWidth 8) h2 rfl (by omega)
              simp only [List.take_zero, List.nil_append, Nat.zero_add,
                List.drop_eq_nil_of_le (by omega : b0.length ≤ 3), List.append_nil] at h3
              rw [show _ = [UInt8.ofNat (((v >>> 16) &&& 255#32).setWidth 8).toNat,
                  UInt8.ofNat (((v >>> 8) &&& 255#32).setWidth 8).toNat,
                  UInt8.ofNat ((v &&& 255#32).setWidth 8).toNat] from h3,
                bv_byte_shr_and v 16 (by decide), bv_byte_shr_and v 8 (by decide),
                bv_low_byte v (by decide)]; rfl
      · have hGt : 0xffffff#32 < v := by
          rw [BitVec.lt_def, show (0xffffff#32 : BitVec 32).toNat = 16777215 from rfl]; omega
        rw [ite_eq_right (fun h => hv h.1)] at hbody
        rcases hbody with ⟨R, hm1B, hQ0⟩
        sym =>
          fsteps; tactic =>
            refine FC.Head.head_wpRoInd_call rfl (hOnErr _ m1 _ X ?_)
            dsimp only [bsslCbbOnErrorSpec, vals, Arg.val]
            refine ⟨kind, 0#64, R, ?_⟩
            rw [ite_eq_right hbaseNz]; refine ⟨base, hm1B, fun m2 hm2 => ?_⟩
            sym => fsteps; tactic => exact hm2

#assert_std3 bssl_cbb_add_u24_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
