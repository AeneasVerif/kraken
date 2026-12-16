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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_get_u8_len_prefixed`

Proves `bssl_cbs_get_u8_len_prefixed_wp` against
`Spec.Crypto.Bytestring.Cbs.bsslCbsGetU8LenPrefixedSpec` (null guards, short-prefix reject,
atomic rollback on payload truncation preserving exact `m`, and full `CbsSpec.getU8LenPrefixed`
refinement) plus `bssl_cbs_get_u8_len_prefixed_nonvacuous`.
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

/-- `bssl_cbs_get_u8_len_prefixed(cbs, out)` refines `CbsSpec.getU8LenPrefixed` with atomic
rollback of `cbs` on truncation. -/
public theorem bssl_cbs_get_u8_len_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetU8 : Γ.Has "bssl_cbs_get_u8" (bsslCbsGetU8Spec ro))
    (hGetBytes : Γ.Has "bssl_cbs_get_bytes" bsslCbsGetBytesSpec) :
    ∀ a m Q X, bsslCbsGetU8LenPrefixedSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_u8_len_prefixed_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbs_get_u8_len_prefixed_body
  by_cases hbad : cbsPtr = 0#64 ∨ outPtr = 0#64
  · rw [bsslCbsGetU8LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases hc : cbsPtr = 0#64 <;> (try subst hc) <;> exact (by sym => fsteps)
  rw [bsslCbsGetU8LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_right hbad] at hspec
  have hcNz : cbsPtr ≠ 0#64 := fun h => hbad (Or.inl h)
  have hoNz : outPtr ≠ 0#64 := fun h => hbad (Or.inr h)
  rcases hspec with ⟨cbs, hbody⟩
  by_cases hlt1 : cbs.len.toNat < 1
  · rw [ite_eq_left hlt1] at hbody; rcases hbody with ⟨⟨R, hm⟩, hQ⟩
    sym =>
      fsteps; tactic =>
        rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
        refine FC.Head.head_wpRoInd_call rfl (hGetU8 _ m_st _ _ ⟨cbs, ?_⟩)
        rw [ite_eq_left hlt1]
        have hm1 := sep_mono (fun _ h => h ▸ hm) hmSt
        refine ⟨⟨bytes p (Int.toBytes 1 (0#8).toInt) ⋆ R, by fperm hm1⟩, ?_⟩
        sym => fsteps; tactic =>
          refine ⟨m, ?_, by sym => fsteps⟩
          exact sep_mono_r (fun _ h => show region p 1 _ from
            ⟨Int.toBytes 1 (0#8).toInt, rfl, h.symm⟩) hmSt
  · rw [ite_eq_right hlt1] at hbody; rcases hbody with ⟨bs, hlen, hread, hmatch⟩
    rcases bs with _ | ⟨b0, rest⟩
    · simp at hlen; omega
    have hrestL : rest.length = cbs.len.toNat - 1 := by simp at hlen; omega
    have hlen1 : (cbs.len - 1#64).toNat = cbs.len.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cbs.len.toNat; omega)]
      rfl
    have hb0Zext : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
      rw [bv_zext_toNat (by decide), UInt8.toNat_toBitVec]
    cases hfit : decide (b0.toNat ≤ rest.length) with
    | false =>
      have hshort : rest.length < b0.toNat := by
        simp only [decide_eq_false_iff_not] at hfit; omega
      have hparse : CbsSpec.getU8LenPrefixed (CbsSpec.init (b0 :: rest)) = none := by
        simp [CbsSpec.getU8LenPrefixed, CbsSpec.getU8, CbsSpec.getBytes, CbsSpec.init,
          show ¬ (b0.toNat ≤ rest.length) by omega]
      rw [hparse] at hmatch; rcases hmatch with ⟨⟨R, hm⟩, hQ⟩
      obtain ⟨m1, m2, hmu, hmd, rfl, _hRm2⟩ := sep_iff.mp hm; clear hm
      have hmEq : (Eq (cbs.At cbsPtr) ⋆ Eq m2) m :=
        sep_iff.mpr ⟨cbs.At cbsPtr, m2, hmu, hmd, rfl, rfl⟩
      sym =>
        fsteps; tactic =>
          rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
          have hdisj0 : ((Int.toBytes 1 (0#8).toInt).At p).inter ro.mem = ∅ :=
            bytesAt_inter_ro_eq_empty hroDisj (by rw [Int.toBytes_length]; omega)
          have hreadSt : BytesReadable ro m_st cbs.data (b0 :: rest) :=
            bytesReadable_of_sep_roDisj hread hdisj0 hmSt
          refine FC.Head.head_wpRoInd_call rfl (hGetU8 _ m_st _ _ ?_)
          dsimp only [bsslCbsGetU8Spec, vals, Arg.val]
          refine ⟨cbs, ?_⟩
          rw [ite_eq_right hlt1]
          refine ⟨b0 :: rest, Eq m2, hlen, hreadSt, ?_, ?_⟩
          · have h1 := sep_mono (fun _ h => h ▸ hmEq) hmSt
            have h2 : ((Eq (cbs.At cbsPtr) ⋆ Eq m2) ⋆ region p 1) m_st :=
              sep_mono_r (fun _ h => ⟨Int.toBytes 1 (0#8).toInt, rfl, h.symm⟩) h1
            fperm h2
          · simp only [CbsSpec.init, CbsSpec.getU8]
            intro m1' hm1'
            sym =>
              fsteps; tactic =>
                refine FC.Head.head_wpRoInd_call rfl (hGetBytes _ m1' _ _ ?_)
                dsimp only [bsslCbsGetBytesSpec, vals, Arg.val]
                refine ⟨{ data := cbs.data + 1#64, len := cbs.len - 1#64 }, ?_⟩
                rw [ite_eq_left (by rw [hlen1, hb0Zext]; omega)]
                refine ⟨⟨cell (t := i8) p b0.toBitVec ⋆ Eq m2, by fperm hm1'⟩, ?_⟩
                sym =>
                  fsteps; tactic =>
                    rename_i m2' hm2'
                    refine ⟨m, ?_, by sym => fsteps⟩
                    have hmBack : ((Eq (cbs.At cbsPtr) ⋆ Eq m2) ⋆
                        cell (t := i8) p b0.toBitVec) m2' := by fperm hm2'
                    have hEqM : ∀ mx, (Eq (cbs.At cbsPtr) ⋆ Eq m2) mx → Eq m mx := by
                      intro mx hmx
                      obtain ⟨a1, a2, rfl, _, rfl, rfl⟩ := sep_iff.mp hmx
                      exact hmu.symm
                    exact sep_mono hEqM (sep_mono_r
                      (fun _ h => cell_bits_to_region (b := 1) (by decide) h) hmBack)
    | true =>
      have hok : b0.toNat ≤ rest.length := of_decide_eq_true hfit
      have hparse : CbsSpec.getU8LenPrefixed (CbsSpec.init (b0 :: rest)) =
          some (⟨rest.take b0.toNat⟩, ⟨rest.drop b0.toNat⟩) := by
        simp [CbsSpec.getU8LenPrefixed, CbsSpec.getU8, CbsSpec.getBytes, CbsSpec.init, hok]
      rw [hparse] at hmatch; rcases hmatch with ⟨R, hm, hQ⟩
      have hsubL : (CbsSpec.mk (rest.take b0.toNat)).len = b0.toNat := by
        simp [CbsSpec.len, List.length_take_of_le hok]
      have hrest2L : (CbsSpec.mk (rest.drop b0.toNat)).len = cbs.len.toNat - 1 - b0.toNat := by
        simp [CbsSpec.len, List.length_drop, hrestL]
      have hsubBv : BitVec.ofNat 64 (CbsSpec.mk (rest.take b0.toNat)).len =
          b0.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq; rw [hsubL, hb0Zext, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans b0.toNat_lt (by decide))
      have hremBv : BitVec.ofNat 64 (CbsSpec.mk (rest.drop b0.toNat)).len =
          cbs.len - 1#64 - b0.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [hrest2L, BitVec.toNat_ofNat,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlen1, hb0Zext]; omega),
          hlen1, hb0Zext, Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega)]
      let cbs' : CBS :=
        { data := cbs.data + 1#64 + b0.toBitVec.setWidth 64
          len := cbs.len - 1#64 - b0.toBitVec.setWidth 64 }
      let out' : CBS := { data := cbs.data + 1#64, len := b0.toBitVec.setWidth 64 }
      sym =>
        fsteps; tactic =>
          rename_i p sbs _ hsbsL hroDisj m_all _ done hdone m_st hmSt
          have hdisj0 : ((Int.toBytes 1 (0#8).toInt).At p).inter ro.mem = ∅ :=
            bytesAt_inter_ro_eq_empty hroDisj (by rw [Int.toBytes_length]; omega)
          have hreadSt : BytesReadable ro m_st cbs.data (b0 :: rest) :=
            bytesReadable_of_sep_roDisj hread hdisj0 hmSt
          refine FC.Head.head_wpRoInd_call rfl (hGetU8 _ m_st _ _ ?_)
          dsimp only [bsslCbsGetU8Spec, vals, Arg.val]
          refine ⟨cbs, ?_⟩
          rw [ite_eq_right hlt1]
          refine ⟨b0 :: rest, region outPtr 16 ⋆ R, hlen, hreadSt, ?_, ?_⟩
          · have h1 := sep_mono (fun _ h => h ▸ hm) hmSt
            have h2 : ((Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) ⋆ region p 1) m_st :=
              sep_mono_r (fun _ h => ⟨Int.toBytes 1 (0#8).toInt, rfl, h.symm⟩) h1
            fperm h2
          · simp only [CbsSpec.init, CbsSpec.getU8]
            intro m1' hm1'
            sym =>
              fsteps; tactic =>
                refine FC.Head.head_wpRoInd_call rfl (hGetBytes _ m1' _ _ ?_)
                dsimp only [bsslCbsGetBytesSpec, vals, Arg.val]
                refine ⟨{ data := cbs.data + 1#64, len := cbs.len - 1#64 }, ?_⟩
                rw [ite_eq_right (by rw [hlen1, hb0Zext]; omega)]
                refine ⟨cell (t := i8) p b0.toBitVec ⋆ R, by fperm hm1', ?_⟩
                intro m2' hm2'
                sym =>
                  fsteps; tactic =>
                    have hsp : ((Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) ⋆
                        region p 1) m2' :=
                      sep_mono_r (fun _ h => cell_bits_to_region (b := 1) (by decide) h)
                        (by fperm hm2' : ((Eq (cbs'.At cbsPtr) ⋆ Eq (out'.At outPtr) ⋆ R) ⋆
                          cell (t := i8) p b0.toBitVec) m2')
                    obtain ⟨mf, mp, hu, hd, hmf, hmp⟩ := sep_iff.mp hsp
                    refine ⟨mf, sep_iff.mpr ⟨mf, mp, hu, hd, rfl, hmp⟩, ?_⟩
                    sym => fsteps; tactic =>
                      rw [hsubBv, hremBv]; exact hmf

/-- Non-vacuous witness: `bssl_cbs_get_u8_len_prefixed` parses length-2 slice `[0xaa, 0xbb]` from
`[0x02, 0xaa, 0xbb, 0xff]`. -/
public theorem bssl_cbs_get_u8_len_prefixed_nonvacuous (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hGetU8 : Γ.Has "bssl_cbs_get_u8" (bsslCbsGetU8Spec ro))
    (hGetBytes : Γ.Has "bssl_cbs_get_bytes" bsslCbsGetBytesSpec) (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64) ⋆
      region 0x30000#64 16 ⋆ Eq (([0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_u8_len_prefixed_body (0x10000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20003#64, len := 1#64 } : CBS).At 0x10000#64) ⋆
          Eq (({ data := 0x20001#64, len := 2#64 } : CBS).At 0x30000#64) ⋆
          Eq (([0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_u8_len_prefixed_wp ro Γ Ψ hGetU8 hGetBytes _ _ _ _ ?_
  rw [bsslCbsGetU8LenPrefixedSpec, bsslCbsGetLenPrefixedSpec, ite_eq_right (by decide)]
  refine ⟨{ data := 0x20000#64, len := 4#64 }, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x02, 0xaa, 0xbb, 0xff], rfl,
    Or.inl ⟨Eq (({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64) ⋆ region 0x30000#64 16,
      by fperm hm⟩, ?_⟩
  have hp : CbsSpec.getU8LenPrefixed (CbsSpec.init [0x02, 0xaa, 0xbb, 0xff]) =
      some (⟨[0xaa, 0xbb]⟩, ⟨[0xff]⟩) := by decide
  rw [hp]
  exact ⟨Eq (([0x02, 0xaa, 0xbb, 0xff] : List UInt8).At 0x20000#64), hm, fun _ h => ⟨rfl, h⟩⟩

#assert_std3 bssl_cbs_get_u8_len_prefixed_wp
#assert_std3 bssl_cbs_get_u8_len_prefixed_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
