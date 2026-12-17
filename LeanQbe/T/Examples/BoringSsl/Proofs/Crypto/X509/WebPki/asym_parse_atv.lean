/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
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
# FrameCalc V2.9 WP Proof for `asym_parse_atv`

Proves `asym_parse_atv_wp` against `asymParseAtvSpec ro` (parses one DER `AttributeTypeAndValue`
`SEQUENCE { OBJECT IDENTIFIER, ANY }` from `rdn` matching `Spec.Crypto.X509.WebPki.parseOneAtv`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem bv8_and1f_eq_iff (b : UInt8) :
    (BitVec.setWidth 32 b.toBitVec &&& 31#32 == 31#32) = ((b &&& 0x1f) == 0x1f) := by
  have hall : ∀ x : BitVec 8, (BitVec.setWidth 32 x &&& 31#32 == 31#32) = ((x &&& 31#8) == 31#8) :=
    by decide
  exact hall b.toBitVec

private theorem fbr_slice_same_R {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs sub : List UInt8} {off len : Nat}
    (hFb : WebPkiFrameBytesReadable ro m R p bs)
    (hInter : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅)
    (hle : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hsub : sub = (bs.drop off).take len) :
    WebPkiFrameBytesReadable ro m' R (p + BitVec.ofNat 64 off) sub := by
  have h1 := frameBytesReadable_slice (frameBytesReadable_ro_inter hFb hInter) hle hfit
  have h2 : (bs.drop off).take len = sub := hsub.symm
  rw [h2] at h1; exact h1

/-- Canonical FrameCalc V2.9 WP proof for `asym_parse_atv`. -/
public theorem asym_parse_atv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro)) :
    ∀ a m Q X, asymParseAtvSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_parse_atv_body a m Q X := by
  rintro ⟨rdnPtr, outOidPtr, outTagPtr, outValPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_parse_atv_body
  dsimp only [asymParseAtvSpec] at hspec
  obtain ⟨hNull, hRdnNe, hOidPtrNe, hValPtrNe, rdn, bs, R, hbsLen, hDataNe, hNoWrap, hm, hFb,
    hPost⟩ := hspec
  have hfit : bs.length < 2 ^ 64 := hbsLen ▸ rdn.len.isLt
  refine wpRoInd_sa_cbs_zero hm fun pAtv m1 hm1 hDisj1 hNull1 dAtv hdAtv => ?_
  obtain ⟨_, hpAtvNe⟩ := hNull1 hNull
  have hFb1 : WebPkiFrameBytesReadable ro m1 R rdn.data bs :=
    frameBytesReadable_ro_inter hFb hDisj1
  have hFail : ∀ mOut, (region rdnPtr 16 ⋆ region outOidPtr 16 ⋆ region outTagPtr 1 ⋆
      region outValPtr 16 ⋆ region pAtv 16 ⋆ R) mOut → parseOneAtv bs = none →
      dAtv (0#32, ()) mOut := fun mOut hmO hNone => by
    rw [hNone] at hPost
    refine hdAtv (0#32, ()) mOut
      (region rdnPtr 16 ⋆ region outOidPtr 16 ⋆ region outTagPtr 1 ⋆ region outValPtr 16 ⋆ R)
      (by fperm hmO) fun m' hm' => hPost m' hm'
  -- 1) `bssl_der_get_tlv(rdn, 0x30, &atv)`
  refine wpRoInd_call_der24_u32_jnz hDer hRdnNe hpAtvNe hDataNe hbsLen
    (by fperm hm1)
    (frameBytesReadable_weaken_R hFb1
      (fun _ hmr => ⟨region outOidPtr 16 ⋆ region outTagPtr 1 ⋆ region outValPtr 16, by fperm hmr⟩))
    ?_ ?_
  · intro hNone
    have hP : parseOneAtv bs = none := by
      unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = none from hNone]
    exact hFail m1 (by have r := cbs_At_to_region (p := rdnPtr) (by fperm hm1); fperm r) hP
  · intro atvBs rem m2 hD30 hhdr30 hsum30 hval30 hrem30 hm2 hdom2 _ _
    let hdr30 := bs.length - (atvBs.length + rem.length)
    let rdn' : CBS :=
      { data := rdn.data + BitVec.ofNat 64 hdr30 + BitVec.ofNat 64 atvBs.length
        len := BitVec.ofNat 64 rem.length }
    let cAtv : CBS :=
      { data := rdn.data + BitVec.ofNat 64 hdr30
        len := BitVec.ofNat 64 atvBs.length }
    have hAtvLen : atvBs.length = cAtv.len.toNat := by
      simp [cAtv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : atvBs.length < 2 ^ 64)]
    have hAtvNe : cAtv.data ≠ 0#64 := ptr_add_ne_zero hDataNe hNoWrap (by omega)
    have hAtvWrap : cAtv.data.toNat + atvBs.length < 2 ^ 64 := ptr_add_no_wrap hNoWrap (by omega)
    have hInter2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ :=
      fun hd => mem_inter_ro_of_same_dom hdom2 (hDisj1 hd)
    have hFbAtv2 : WebPkiFrameBytesReadable ro m2 R cAtv.data atvBs :=
      fbr_slice_same_R hFb hInter2 (by omega) (by omega) hval30
    -- 2) `bssl_der_get_tlv(&atv, 0x06, out_oid)`
    refine wpRoInd_call_der24_u32_jnz hDer hpAtvNe hOidPtrNe hAtvNe hAtvLen
      (by fperm hm2)
      (frameBytesReadable_weaken_R hFbAtv2
        (fun _ hmr => ⟨Eq (rdn'.At rdnPtr) ⋆ region outTagPtr 1 ⋆ region outValPtr 16,
          by fperm hmr⟩)) ?_ ?_
    · intro hNone
      have hP : parseOneAtv bs = none := by
        unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = some (atvBs, rem) from hD30]
        dsimp only; rw [show derGetTlv24 atvBs 0x06 = none from hNone]
      exact hFail m2 (by
        have r1 := cbs_At_to_region (p := rdnPtr) (by fperm hm2)
        have r2 := cbs_At_to_region (p := pAtv) (by fperm r1); fperm r2) hP
    · intro oidBs atv1 m3 hD06 hhdr06 hsum06 hval06 hrem06 hm3 hdom3 _ _
      let hdr06 := atvBs.length - (oidBs.length + atv1.length)
      let cAtv1 : CBS :=
        { data := cAtv.data + BitVec.ofNat 64 hdr06 + BitVec.ofNat 64 oidBs.length
          len := BitVec.ofNat 64 atv1.length }
      let cOid : CBS :=
        { data := cAtv.data + BitVec.ofNat 64 hdr06
          len := BitVec.ofNat 64 oidBs.length }
      have hOidLen : oidBs.length = cOid.len.toNat := by
        simp [cOid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oidBs.length < 2 ^ 64)]
      have hAtv1Len : atv1.length = cAtv1.len.toNat := by
        simp [cAtv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : atv1.length < 2 ^ 64)]
      have hAtv1Data : cAtv1.data = cAtv.data + BitVec.ofNat 64 (hdr06 + oidBs.length) := by
        dsimp only [cAtv1]; rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hAtv1Ne : cAtv1.data ≠ 0#64 := hAtv1Data ▸ ptr_add_ne_zero hAtvNe hAtvWrap (by omega)
      have hFbAtv1 : WebPkiFrameBytesReadable ro m3 R cAtv1.data atv1 := by
        have h := fbr_slice_same_R (sub := atv1) hFbAtv2 (mem_inter_ro_of_same_dom hdom3)
          (off := hdr06 + oidBs.length) (len := atv1.length) (by omega) (by omega)
          (by rw [List.take_of_length_le (by simp [List.length_drop]; omega)]; exact hrem06)
        rwa [← hAtv1Data] at h
      have hFail3 : parseOneAtv bs = none → dAtv (0#32, ()) m3 := fun hP =>
        hFail m3 (by
          have r1 := cbs_At_to_region (p := rdnPtr) (by fperm hm3)
          have r2 := cbs_At_to_region (p := pAtv) (by fperm r1)
          have r3 := cbs_At_to_region (p := outOidPtr) (by fperm r2); fperm r3) hP
      refine ⟨cOid.len, load_cbs_len_ro (p := outOidPtr) (by fperm hm3), ?_⟩
      by_cases hOid0 : oidBs.length = 0
      · have hnilO : oidBs = [] := List.eq_nil_of_length_eq_zero hOid0
        have hEq0 : (cOid.len == 0#64) = true := by simp [cOid, hOid0]
        have hP : parseOneAtv bs = none := by
          unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = some (atvBs, rem) from hD30]
          dsimp only; rw [show derGetTlv24 atvBs 0x06 = some (oidBs, atv1) from hD06, hnilO]; rfl
        exact ⟨fun _ => hFail3 hP, fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
      have hOidNe0 : (cOid.len == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        rw [← hOidLen] at this; exact hOid0 this
      have hOidNE : oidBs.isEmpty = false := by
        rcases oidBs with _ | _
        · exact absurd rfl hOid0
        · rfl
      refine ⟨fun ht => absurd (hOidNe0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cAtv1.len, load_cbs_len_ro (p := pAtv) (by fperm hm3), ?_⟩
      by_cases hAtvLt2 : atv1.length < 2
      · have hUlt2 : cAtv1.len.ult 2#64 = true := by
          simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]
          omega
        have hP : parseOneAtv bs = none := by
          unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = some (atvBs, rem) from hD30]
          dsimp only; rw [show derGetTlv24 atvBs 0x06 = some (oidBs, atv1) from hD06]
          simp [hAtvLt2]
        exact ⟨fun _ => hFail3 hP, fun hf => absurd (hUlt2.symm.trans hf) (by decide)⟩
      have hUlt2F : cAtv1.len.ult 2#64 = false := by
        simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl,
          decide_eq_false_iff_not]; omega
      refine ⟨fun ht => absurd (hUlt2F.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨cAtv1.data, load_cbs_data_ro (p := pAtv) (by fperm hm3), ?_⟩
      have hAtv1Pos : 0 < atv1.length := by omega
      have hAtv1Br : BytesReadable ro m3 cAtv1.data atv1 :=
        bytesReadable_of_frame (by fperm hm3 : (_ ⋆ R) m3) hFbAtv1
      have hLdTag := load_byte_of_bytesReadable hAtv1Br hAtv1Pos (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdTag
      let vtag : UInt8 := atv1[0]'hAtv1Pos
      have hvtagGet : atv1.getD 0 0 = vtag := by
        simp [vtag, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAtv1Pos]
      refine ⟨vtag.toBitVec, by
        dsimp only [Arg.val, lift2, i64]
        rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
        exact hLdTag, ?_⟩
      change ((BitVec.setWidth 32 vtag.toBitVec &&& 31#32 == 31#32) = true → _) ∧
        ((BitVec.setWidth 32 vtag.toBitVec &&& 31#32 == 31#32) = false → _)
      rw [bv8_and1f_eq_iff vtag]
      by_cases hHigh : (vtag &&& 0x1f) = 0x1f
      · have hEq1f : ((vtag &&& 0x1f) == 0x1f) = true := beq_iff_eq.mpr hHigh
        have hP : parseOneAtv bs = none := by
          unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = some (atvBs, rem) from hD30]
          dsimp only; rw [show derGetTlv24 atvBs 0x06 = some (oidBs, atv1) from hD06]
          dsimp only; rw [hOidNE, hvtagGet, hEq1f]; simp [hAtvLt2]
        exact ⟨fun _ => hFail3 hP, fun hf => absurd (hEq1f.symm.trans hf) (by decide)⟩
      have hNe1f : ((vtag &&& 0x1f) == 0x1f) = false := beq_eq_false_iff_ne.mpr hHigh
      refine ⟨fun ht => absurd (hNe1f.symm.trans ht) (by decide), fun _ => ?_⟩
      have hParseAfterVt : parseOneAtv bs =
          match derGetTlv24 atv1 vtag with
          | some (val, []) => some ({ oid := oidBs, vtag := vtag, val := val }, rem)
          | _ => none := by
        unfold parseOneAtv; rw [show derGetTlv24 bs 0x30 = some (atvBs, rem) from hD30]
        dsimp only; rw [show derGetTlv24 atvBs 0x06 = some (oidBs, atv1) from hD06]
        dsimp only; rw [hOidNE, hvtagGet, hNe1f]
        simp only [hAtvLt2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl
      -- 3) `bssl_der_get_tlv(&atv, vtag, out_val)`
      refine wpRoInd_call_der24_get_tlv (tagArg := Arg.var vtag.toBitVec) hDer hpAtvNe hValPtrNe
        hAtv1Ne hAtv1Len (by fperm hm3)
        (frameBytesReadable_weaken_R hFbAtv1
          (fun _ hmr => ⟨Eq (rdn'.At rdnPtr) ⋆ Eq (cOid.At outOidPtr) ⋆ region outTagPtr 1,
            by fperm hmr⟩)) ?_ ?_
      · intro hNone
        exact wpRoInd_jnz_ne0_0 (hFail3 (by
          rw [hParseAfterVt, show derGetTlv24 atv1 vtag = none from hNone]))
      · intro valBs atv2 m4 hDvt hhdrVt hsumVt hvalVt _ hm4 hdom4 _ _
        let hdrVt := atv1.length - (valBs.length + atv2.length)
        let cAtv2 : CBS :=
          { data := cAtv1.data + BitVec.ofNat 64 hdrVt + BitVec.ofNat 64 valBs.length
            len := BitVec.ofNat 64 atv2.length }
        let cVal : CBS :=
          { data := cAtv1.data + BitVec.ofNat 64 hdrVt
            len := BitVec.ofNat 64 valBs.length }
        refine wpRoInd_jnz_ne0_1 ?_
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i64]
        refine ⟨cAtv2.len, load_cbs_len_ro (p := pAtv) (by fperm hm4), ?_⟩
        cases atv2 with
        | cons a0 ar =>
          have hNe0 : (cAtv2.len != 0#64) = true := by
            rw [bne_iff_ne]; intro heq
            have h0 := congrArg BitVec.toNat heq
            simp only [cAtv2, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : (a0 :: ar).length < 2 ^ 64)] at h0
            simp at h0
          have hP : parseOneAtv bs = none := by
            rw [hParseAfterVt, show derGetTlv24 atv1 vtag = some (valBs, a0 :: ar) from hDvt]
          refine ⟨fun _ => hFail m4 (by
            have r1 := cbs_At_to_region (p := rdnPtr) (by fperm hm4)
            have r2 := cbs_At_to_region (p := pAtv) (by fperm r1)
            have r3 := cbs_At_to_region (p := outOidPtr) (by fperm r2)
            have r4 := cbs_At_to_region (p := outValPtr) (by fperm r3); fperm r4) hP,
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          have hEq0 : (cAtv2.len != 0#64) = false := by simp [cAtv2]
          refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
          have hP : parseOneAtv bs = some ({ oid := oidBs, vtag := vtag, val := valBs }, rem) := by
            rw [hParseAfterVt, show derGetTlv24 atv1 vtag = some (valBs, []) from hDvt]
          rw [hP] at hPost
          obtain ⟨oldT, hm4t⟩ := region_to_cell8 (p := outTagPtr) (by fperm hm4)
          obtain ⟨hSt, hm5⟩ := store_cell (t := i8) vtag.toBitVec (by decide) hm4t
          refine ⟨hSt, ?_⟩
          have hRdnEq : rdn' =
              { data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length)
                len := BitVec.ofNat 64 rem.length } := by
            dsimp only [rdn']; congr 1
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          have hm5R : (Eq (rdn'.At rdnPtr) ⋆ Eq (cOid.At outOidPtr) ⋆
              cell8 outTagPtr vtag.toBitVec ⋆ Eq (cVal.At outValPtr) ⋆ region pAtv 16 ⋆ R)
              (storeMem m4 i8 outTagPtr vtag.toBitVec) := by
            have r := cbs_At_to_region (p := pAtv) (by fperm hm5); fperm r
          rw [hRdnEq] at hm5R
          obtain ⟨mR5, hm5Split, hR5⟩ := sep_exists_split (by fperm hm5R :
            (R ⋆ (Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
                         len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
              Eq (cOid.At outOidPtr) ⋆ cell8 outTagPtr vtag.toBitVec ⋆
              Eq (cVal.At outValPtr) ⋆ region pAtv 16)) _)
          refine hdAtv (1#32, ()) _
            (Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
                    len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
              Eq (cOid.At outOidPtr) ⋆ cell8 outTagPtr vtag.toBitVec ⋆
              Eq (cVal.At outValPtr) ⋆ Eq mR5) (by fperm hm5Split) fun mOut hmOut => ?_
          have hm5AB : ((Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
                                len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
              Eq (cOid.At outOidPtr) ⋆ cell8 outTagPtr vtag.toBitVec ⋆
              Eq (cVal.At outValPtr) ⋆ Eq mR5) ⋆ region pAtv 16)
              (storeMem m4 i8 outTagPtr vtag.toBitVec) := by fperm hm5Split
          have hSub : ∀ a, a ∈ mOut → a ∈ storeMem m4 i8 outTagPtr vtag.toBitVec := by
            refine sep_eq_sub_dom ?_ hmOut hm5AB
            exact same_dom_sep_2
              (same_dom_sep_2
                (same_dom_sep_2
                  (same_dom_sep_2 (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)
                    (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl))
                  (fun _ _ h1 h2 =>
                    region_same_dom (cell_to_region (b := 1) h1) (cell_to_region (b := 1) h2)))
                (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl))
              (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)
          have hFbOidOut : WebPkiFrameBytesReadable ro mOut R cOid.data oidBs := by
            have h1 := fbr_slice_same_R hFbAtv2
              (fun hd => mem_inter_ro_of_sub hSub
                (storeMem_inter_eq_empty_of_disjoint
                  (mem_inter_ro_of_same_dom hdom4 (mem_inter_ro_of_same_dom hdom3 hd)) hSt))
              (off := hdr06) (len := oidBs.length) (by omega) (by omega) hval06
            exact h1
          have hFbValOut : WebPkiFrameBytesReadable ro mOut R cVal.data valBs :=
            fbr_slice_same_R hFbAtv1
              (fun hd => mem_inter_ro_of_sub hSub
                (storeMem_inter_eq_empty_of_disjoint (mem_inter_ro_of_same_dom hdom4 hd) hSt))
              (off := hdrVt) (len := valBs.length) (by omega) (by omega) hvalVt
          have hmOutR : (Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
                                len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
              Eq (cOid.At outOidPtr) ⋆ cell8 outTagPtr vtag.toBitVec ⋆
              Eq (cVal.At outValPtr) ⋆ R) mOut := by
            have h := sep_subst_eq_l (by fperm hmOut : (Eq mR5 ⋆ _) mOut) hR5; fperm h
          exact hPost mOut ⟨cOid, cVal, rfl, rfl, hFbOidOut, hFbValOut, hmOutR⟩

#assert_std3 asym_parse_atv_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
