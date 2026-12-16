/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.Basic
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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_get_u24_len_prefixed`

Proves `bssl_cbs_get_u24_len_prefixed_wp` against
`Spec.Crypto.Bytestring.Cbs.bsslCbsGetU24LenPrefixedSpec` (null guards, short-prefix reject,
atomic rollback on payload truncation preserving exact `m`, and full `CbsSpec.getU24LenPrefixed`
refinement) plus `bssl_cbs_get_u24_len_prefixed_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_cbs_get_u24_len_prefixed(cbs, out)` refines `CbsSpec.getU24LenPrefixed` with atomic
rollback of `cbs` on truncation. -/
public theorem bssl_cbs_get_u24_len_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetU24 : Γ.Has "bssl_cbs_get_u24" (bsslCbsGetU24Spec ro))
    (hGetBytes : Γ.Has "bssl_cbs_get_bytes" bsslCbsGetBytesSpec) :
    ∀ a m Q X, bsslCbsGetU24LenPrefixedSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_u24_len_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbs_get_u24_len_prefixed_body
  by_cases hbad : cbsPtr = 0#64 ∨ outPtr = 0#64
  · rw [bsslCbsGetU24LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases hc : cbsPtr = 0#64 <;> (try subst hc) <;> exact (by sym => fsteps)
  rw [bsslCbsGetU24LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_right hbad] at hspec
  have hcNz : cbsPtr ≠ 0#64 := fun h => hbad (Or.inl h)
  have hoNz : outPtr ≠ 0#64 := fun h => hbad (Or.inr h)
  rcases hspec with ⟨cbs, hbody⟩
  by_cases hlt3 : cbs.len.toNat < 3
  · rw [ite_eq_left hlt3] at hbody; rcases hbody with ⟨⟨R, hm⟩, hQ⟩
    sym =>
      fsteps; tactic =>
        rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
        refine FC.Head.head_wpRoInd_call rfl (hGetU24 _ m_st _ _ ⟨cbs, ?_⟩)
        rw [ite_eq_left hlt3]
        have hm1 := sep_mono (fun _ h => h ▸ hm) hmSt
        refine ⟨⟨bytes p (Int.toBytes 4 (0#32).toInt) ⋆ R, by fperm hm1⟩, ?_⟩
        sym => fsteps; tactic =>
          refine ⟨m, ?_, by sym => fsteps⟩
          exact sep_mono_r (fun _ h => show region p 4 _ from
            ⟨Int.toBytes 4 (0#32).toInt, rfl, h.symm⟩) hmSt
  · rw [ite_eq_right hlt3] at hbody; rcases hbody with ⟨bs, hlen, hread, hmatch⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    let v : UInt32 := UInt32.ofNat (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat)
    have hrestL : rest.length = cbs.len.toNat - 3 := by simp at hlen; omega
    have hlen3 : (cbs.len - 3#64).toNat = cbs.len.toNat - 3 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 3 ≤ cbs.len.toNat; omega)]
      rfl
    have hvZext : (v.toBitVec.setWidth 64).toNat = v.toNat := by
      rw [bv_zext_toNat (by decide), UInt32.toNat_toBitVec]
    cases hfit : decide (v.toNat ≤ rest.length) with
    | false =>
      have hshort : rest.length < v.toNat := by
        simp only [decide_eq_false_iff_not] at hfit; omega
      have hparse : CbsSpec.getU24LenPrefixed (CbsSpec.init (b0 :: b1 :: b2 :: rest)) = none := by
        change (CbsSpec.mk rest).getBytes v.toNat = none
        simp [CbsSpec.getBytes, show ¬ (v.toNat ≤ rest.length) by omega]
      rw [hparse] at hmatch; rcases hmatch with ⟨⟨R, hm⟩, hQ⟩
      obtain ⟨m1, m2, hmu, hmd, rfl, _hRm2⟩ := sep_iff.mp hm; clear hm
      have hmEq : (Eq (cbs.At cbsPtr) ⋆ Eq m2) m :=
        sep_iff.mpr ⟨cbs.At cbsPtr, m2, hmu, hmd, rfl, rfl⟩
      sym =>
        fsteps; tactic =>
          rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
          have hdisj0 : ((Int.toBytes 4 (0#32).toInt).At p).inter ro.mem = ∅ :=
            bytesAt_inter_ro_eq_empty hroDisj (by rw [Int.toBytes_length]; omega)
          have hreadSt : BytesReadable ro m_st cbs.data (b0 :: b1 :: b2 :: rest) :=
            bytesReadable_of_sep_roDisj hread hdisj0 hmSt
          refine FC.Head.head_wpRoInd_call rfl (hGetU24 _ m_st _ _ ?_)
          dsimp only [bsslCbsGetU24Spec, vals, Arg.val]
          refine ⟨cbs, ?_⟩
          rw [ite_eq_right hlt3]
          refine ⟨b0 :: b1 :: b2 :: rest, Eq m2, hlen, hreadSt, ?_, ?_⟩
          · have h1 := sep_mono (fun _ h => h ▸ hmEq) hmSt
            have h2 : ((Eq (cbs.At cbsPtr) ⋆ Eq m2) ⋆ region p 4) m_st :=
              sep_mono_r (fun _ h => ⟨Int.toBytes 4 (0#32).toInt, rfl, h.symm⟩) h1
            fperm h2
          · simp only [CbsSpec.init, CbsSpec.getU24]
            intro m1' hm1'
            sym =>
              fsteps; tactic =>
                refine FC.Head.head_wpRoInd_call rfl (hGetBytes _ m1' _ _ ?_)
                dsimp only [bsslCbsGetBytesSpec, vals, Arg.val]
                refine ⟨{ data := cbs.data + 3#64, len := cbs.len - 3#64 }, ?_⟩
                rw [ite_eq_left (by rw [hlen3, hvZext]; omega)]
                refine ⟨⟨cell (t := i32) p v.toBitVec ⋆ Eq m2, by fperm hm1'⟩, ?_⟩
                sym =>
                  fsteps; tactic =>
                    rename_i m2' hm2'
                    refine ⟨m, ?_, by sym => fsteps⟩
                    have hmBack : ((Eq (cbs.At cbsPtr) ⋆ Eq m2) ⋆
                        cell (t := i32) p v.toBitVec) m2' := by fperm hm2'
                    have hEqM : ∀ mx, (Eq (cbs.At cbsPtr) ⋆ Eq m2) mx → Eq m mx := by
                      intro mx hmx
                      obtain ⟨a1, a2, rfl, _, rfl, rfl⟩ := sep_iff.mp hmx
                      exact hmu.symm
                    exact sep_mono hEqM (sep_mono_r
                      (fun _ h => cell_bits_to_region (b := 4) (by decide) h) hmBack)
    | true =>
      have hok : v.toNat ≤ rest.length := of_decide_eq_true hfit
      have hparse : CbsSpec.getU24LenPrefixed (CbsSpec.init (b0 :: b1 :: b2 :: rest)) =
          some (⟨rest.take v.toNat⟩, ⟨rest.drop v.toNat⟩) := by
        change (CbsSpec.mk rest).getBytes v.toNat = some (⟨rest.take v.toNat⟩, ⟨rest.drop v.toNat⟩)
        simp [CbsSpec.getBytes, hok]
      rw [hparse] at hmatch; rcases hmatch with ⟨R, hm, hQ⟩
      have hsubL : (CbsSpec.mk (rest.take v.toNat)).len = v.toNat := by
        simp [CbsSpec.len, List.length_take_of_le hok]
      have hrest2L : (CbsSpec.mk (rest.drop v.toNat)).len = cbs.len.toNat - 3 - v.toNat := by
        simp [CbsSpec.len, List.length_drop, hrestL]
      have hsubBv : BitVec.ofNat 64 (CbsSpec.mk (rest.take v.toNat)).len =
          v.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq; rw [hsubL, hvZext, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans v.toBitVec.isLt (by decide))
      have hremBv : BitVec.ofNat 64 (CbsSpec.mk (rest.drop v.toNat)).len =
          cbs.len - 3#64 - v.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [hrest2L, BitVec.toNat_ofNat,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlen3, hvZext]; omega),
          hlen3, hvZext, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
      let cbs' : CBS :=
        { data := cbs.data + 3#64 + v.toBitVec.setWidth 64
          len := cbs.len - 3#64 - v.toBitVec.setWidth 64 }
      let out' : CBS := { data := cbs.data + 3#64, len := v.toBitVec.setWidth 64 }
      sym =>
        fsteps; tactic =>
          rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
          have hdisj0 : ((Int.toBytes 4 (0#32).toInt).At p).inter ro.mem = ∅ :=
            bytesAt_inter_ro_eq_empty hroDisj (by rw [Int.toBytes_length]; omega)
          have hreadSt : BytesReadable ro m_st cbs.data (b0 :: b1 :: b2 :: rest) :=
            bytesReadable_of_sep_roDisj hread hdisj0 hmSt
          refine FC.Head.head_wpRoInd_call rfl (hGetU24 _ m_st _ _ ?_)
          dsimp only [bsslCbsGetU24Spec, vals, Arg.val]
          refine ⟨cbs, ?_⟩
          rw [ite_eq_right hlt3]
          refine ⟨b0 :: b1 :: b2 :: rest, region outPtr 16 ⋆ R, hlen, hreadSt, ?_, ?_⟩
          · have h1 := sep_mono (fun _ h => h ▸ hm) hmSt
            have h2 : ((Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) ⋆ region p 4) m_st :=
              sep_mono_r (fun _ h => ⟨Int.toBytes 4 (0#32).toInt, rfl, h.symm⟩) h1
            fperm h2
          · simp only [CbsSpec.init, CbsSpec.getU24]
            intro m1' hm1'
            sym =>
              fsteps; tactic =>
                refine FC.Head.head_wpRoInd_call rfl (hGetBytes _ m1' _ _ ?_)
                dsimp only [bsslCbsGetBytesSpec, vals, Arg.val]
                refine ⟨{ data := cbs.data + 3#64, len := cbs.len - 3#64 }, ?_⟩
                rw [ite_eq_right (by rw [hlen3, hvZext]; omega)]
                refine ⟨cell (t := i32) p v.toBitVec ⋆ R, by fperm hm1', ?_⟩
                intro m2' hm2'
                sym =>
                  fsteps; tactic =>
                    have hsp : ((Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) ⋆
                        region p 4) m2' :=
                      sep_mono_r (fun _ h => cell_bits_to_region (b := 4) (by decide) h)
                        (by fperm hm2' : ((Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) ⋆
                          cell (t := i32) p v.toBitVec) m2')
                    obtain ⟨mf, mp, hu, hd, hmf, hmp⟩ := sep_iff.mp hsp
                    refine ⟨mf, sep_iff.mpr ⟨mf, mp, hu, hd, rfl, hmp⟩, ?_⟩
                    sym => fsteps; tactic =>
                      rw [hsubBv, hremBv]; exact hmf

/-- Non-vacuous witness: `bssl_cbs_get_u24_len_prefixed` parses length-2 slice `[0xaa, 0xbb]` from
`[0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff]`. -/
public theorem bssl_cbs_get_u24_len_prefixed_nonvacuous (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hGetU24 : Γ.Has "bssl_cbs_get_u24" (bsslCbsGetU24Spec ro))
    (hGetBytes : Γ.Has "bssl_cbs_get_bytes" bsslCbsGetBytesSpec) (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 6#64 } : CBS).At 0x10000#64) ⋆
      region 0x30000#64 16 ⋆
      Eq (([0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_u24_len_prefixed_body (0x10000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20005#64, len := 1#64 } : CBS).At 0x10000#64) ⋆
          Eq (({ data := 0x20003#64, len := 2#64 } : CBS).At 0x30000#64) ⋆
          Eq (([0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_u24_len_prefixed_wp ro Γ Ψ hGetU24 hGetBytes _ _ _ _ ?_
  rw [bsslCbsGetU24LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_right (by decide)]
  refine ⟨{ data := 0x20000#64, len := 6#64 }, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff], rfl,
    Or.inl ⟨Eq (({ data := 0x20000#64, len := 6#64 } : CBS).At 0x10000#64) ⋆ region 0x30000#64 16,
      by fperm hm⟩, ?_⟩
  have hp : CbsSpec.getU24LenPrefixed (CbsSpec.init [0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff]) =
      some (⟨[0xaa, 0xbb]⟩, ⟨[0xff]⟩) := by decide
  rw [hp]
  exact ⟨Eq (([0x00, 0x00, 0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64), hm,
    fun _ h => ⟨rfl, h⟩⟩

#assert_std3 bssl_cbs_get_u24_len_prefixed_wp
#assert_std3 bssl_cbs_get_u24_len_prefixed_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
