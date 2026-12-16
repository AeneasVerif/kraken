/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.V3ExtHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.CertHelpers
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `asym_extract_tbs_names`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private abbrev tbsVerSkipStep (tbs0 : List UInt8) : Option (List UInt8) :=
  match tbs0 with
  | 0xa0 :: _ =>
    match derGetTlv tbs0 0xa0 with
    | some (verWrap, tbsRest) =>
      match derGetTlv verWrap 0x02 with
      | some ([v], []) => if decide (v.toNat > 2) then none else some tbsRest
      | _ => none
    | _ => none
  | _ => some tbs0

/-- Optional `[0] EXPLICIT INTEGER` version block in `asym_extract_tbs_names`. -/
private theorem wpRoInd_tbs_opt_ver_skip {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {tbsEnd certLen : Nat}
    {tbs0 : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64} {J : Cont []} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs0.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length),
                  len := BitVec.ofNat 64 tbs0.length } : CBS).At pTbs) ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length)) tbs0)
    (hFail : ∀ m', (region pTbs 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      tbsVerSkipStep tbs0 = none → dFail (0#32, ()) m')
    (hOk : ∀ (tbs1 : List UInt8) (m' : Mem 64),
      tbs1.length ≤ tbs0.length →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
              len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      X509FrameBytesReadable ro m' F
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1 →
      tbsVerSkipStep tbs0 = some tbs1 → J () m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pTbs, Arg.imm 8#64, ()) } fun lp =>
       .load i64 (Arg.var lp.fst) fun tl =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var tl, Arg.imm 0#64, ()) } fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (.load i64 (Arg.var pTbs) fun td =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var td, Arg.var z0.fst, ()) } fun a0 =>
          .load i8 (Arg.var a0.fst) fun b0 =>
          .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b0, ()) } fun w0 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var w0.fst, Arg.imm 160#32, ()) } fun eqA0 =>
          .jnz (Arg.var eqA0.fst)
            (.stackalloc 16 8 (ts := [i32, i32]) (fun pVw dVw =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pVw)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pVw, Arg.imm 8#64, ()) } fun u1 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
               (.stackalloc 16 8 (ts := [i32, i32]) (fun pVi dVi =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var pVi)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pVi, Arg.imm 8#64, ()) } fun u2 =>
                  .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 160#32, ()) } fun tgA =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pTbs, Arg.var tgA.fst, Arg.var pVw, ()) fun r1 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                   .jnz (Arg.var ok1.fst)
                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 2#32, ()) } fun tg2 =>
                      .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                        (Arg.var pVw, Arg.var tg2.fst, Arg.var pVi, ()) fun r2 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                      .jnz (Arg.var ok2.fst)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pVw, Arg.imm 8#64, ()) } fun vlp =>
                         .load i64 (Arg.var vlp.fst) fun vl =>
                         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                 args := (Arg.var vl, Arg.imm 0#64, ()) } fun vn0 =>
                         .jnz (Arg.var vn0.fst) (.jump dVi (Arg.imm 1000#32, Arg.imm 0#32, ()))
                           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pVi, Arg.imm 8#64, ()) } fun ilp =>
                            .load i64 (Arg.var ilp.fst) fun il =>
                            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                    args := (Arg.var il, Arg.imm 1#64, ()) } fun in1 =>
                            .jnz (Arg.var in1.fst) (.jump dVi (Arg.imm 1000#32, Arg.imm 0#32, ()))
                              (.load i64 (Arg.var pVi) fun vid =>
                               .let_ { sig := [i32], code := OpCode.sext 32 64,
                                       args := (Arg.imm 0#32, ()) } fun s0 =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var vid, Arg.var s0.fst, ()) } fun va0 =>
                               .load i8 (Arg.var va0.fst) fun vb =>
                               .let_ { sig := [i8], code := OpCode.zext 8 32,
                                       args := (Arg.var vb, ()) } fun vw =>
                               .let_ { sig := [i32, i32],
                                       code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                                       args := (Arg.var vw.fst, Arg.imm 2#32, ()) } fun gt2 =>
                               .jnz (Arg.var gt2.fst)
                                 (.jump dVi (Arg.imm 1000#32, Arg.imm 0#32, ()))
                                 (.jump dVi (Arg.imm 0#32, Arg.imm 0#32, ())))))
                        (.jump dVi (Arg.imm 1000#32, Arg.imm 0#32, ())))
                     (.jump dVi (Arg.imm 1000#32, Arg.imm 0#32, ()))))) fun r =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
                .jnz (Arg.var ok.fst) (.jump dVw (Arg.imm 0#32, Arg.imm 0#32, ()))
                  (.jump dVw (Arg.imm 1000#32, Arg.var r.snd.fst, ()))))) fun r =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
             .jnz (Arg.var ok.fst) (.jump J ()) (.jump dFail (Arg.var r.snd.fst, ())))
            (.jump J ()))
         (.jump J ())) m := by
  let cTbs0 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length), len := BitVec.ofNat 64 tbs0.length }
  have hTbsFit : tbs0.length < 2 ^ 64 := by omega
  have hTbsLen : tbs0.length = cTbs0.len.toNat := by
    simp [cTbs0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTbsFit]
  refine ⟨cTbs0.len, load_cbs_len_ro (p := pTbs) (by fperm hm), ?_⟩
  cases tbs0 with
  | nil =>
    exact ⟨fun ht => absurd (show (0#64 : BitVec 64).ult 0#64 = true from ht) (by decide),
      fun _ => hOk [] m (Nat.le_refl _) hm (fun _ => Iff.rfl) hfb rfl⟩
  | cons b0 bsRest =>
    have hgt : (0#64 : BitVec 64).ult cTbs0.len = true := by
      simp only [BitVec.ult, ← hTbsLen, show (0#64 : BitVec 64).toNat = 0 from rfl,
        decide_eq_true_eq]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hBr : BytesReadable ro m cTbs0.data (b0 :: bsRest) :=
      bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfb
    have hLd0 := load_byte_of_bytesReadable hBr (i := 0) (by simp) hTbsFit
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
    refine ⟨cTbs0.data, load_cbs_data_ro (p := pTbs) (by fperm hm), b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]
      rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLd0, ?_⟩
    by_cases hA0 : b0 = 0xa0
    · subst hA0
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pVw m1 hm1 hDisj1 hNull1 dVw hdVw => ?_
      obtain ⟨hNull1', hpVwNe⟩ := hNull1 hNull
      refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pVi m2 hm2 hDisj2 hNull2 dVi hdVi => ?_
      obtain ⟨_, hpViNe⟩ := hNull2 hNull1'
      have hm2S : (region pVi 16 ⋆ region pVw 16 ⋆ Eq (cTbs0.At pTbs) ⋆ Rest ⋆ F) m2 := by
        have h1 := sep_subst_eq_l (by fperm hm1) hm
        have h2 := sep_subst_eq_l (by fperm hm2) h1; fperm h2
      have hfb2F : X509FrameBytesReadable ro m2 F cTbs0.data (0xa0 :: bsRest) :=
        frameBytesReadable_ro_inter hfb (fun h => hDisj2 (hDisj1 h))
      have hFailVi : ∀ mF, (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) mF →
          (∀ a, a ∈ m2 ↔ a ∈ mF) → tbsVerSkipStep (0xa0 :: bsRest) = none →
          dVi (1000#32, 0#32, ()) mF := fun mF hmF hdomF hN => by
        have hp1 := pop_region_same_dom hm2
          (by fperm hmF : ((region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) ⋆ region pVi 16) mF) hdomF
        refine hdVi (1000#32, 0#32, ()) mF _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
          ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide), fun _ => ?_⟩
        have hp2 := pop_region_same_dom hm1
          (by fperm hm1' : ((region pTbs 16 ⋆ Rest ⋆ F) ⋆ region pVw 16) m1') hdom1'
        exact hdVw (1000#32, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
          ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
           fun _ => hFail m' hm' hdom' hN⟩
      have hTbs0Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - (0xa0 :: bsRest).length)
        (by omega)
      refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpVwNe hTbs0Ne hTbsLen (by fperm hm2S)
        (frameBytesReadable_weaken_R hfb2F fun _ hmr => ⟨region pVi 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
      · intro hNone
        exact hFailVi m2 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm2S); fperm r)
          (fun _ => Iff.rfl)
          (by have hA : derGetTlv (0xa0 :: bsRest) 0xa0 = none := hNone; simp [tbsVerSkipStep, hA])
      · intro vwBs tbs1 m3 hDa0 hhdrA hsumA _ _ hm3 hdom3 _ _
        let hdrA := (0xa0 :: bsRest).length - (vwBs.length + tbs1.length)
        have hPtrTbs1 : cTbs0.data + BitVec.ofNat 64 hdrA + BitVec.ofNat 64 vwBs.length =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length) := by
          dsimp only [cTbs0]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add]; congr 2; omega
        have hPtrVw : cTbs0.data + BitVec.ofNat 64 hdrA =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length - vwBs.length) := by
          dsimp only [cTbs0]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        let cTbs1 : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
            len := BitVec.ofNat 64 tbs1.length }
        let cVw : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length - vwBs.length),
            len := BitVec.ofNat 64 vwBs.length }
        have hm3' : (Eq (cTbs1.At pTbs) ⋆ Eq (cVw.At pVw) ⋆ region pVi 16 ⋆ Rest ⋆ F) m3 := by
          rw [hPtrTbs1, hPtrVw] at hm3; fperm hm3
        have hfb3F := frameBytesReadable_ro_inter hfb2F (mem_inter_ro_of_same_dom hdom3)
        have hfbVwF : X509FrameBytesReadable ro m3 F cVw.data vwBs := by
          have h := frameBytesReadable_slice hfb3F (off := hdrA) (len := vwBs.length)
            (by omega) (Nat.le_of_lt hTbsFit)
          rw [hPtrVw] at h; exact (derGetTlv_some_slice hDa0).2.2.1.symm ▸ h
        have hfbTbs1F : X509FrameBytesReadable ro m3 F cTbs1.data tbs1 := by
          have h := frameBytesReadable_slice hfb3F (off := hdrA + vwBs.length) (len := tbs1.length)
            (by omega) (Nat.le_of_lt hTbsFit)
          have hP : cTbs0.data + BitVec.ofNat 64 (hdrA + vwBs.length) = cTbs1.data := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs1]
          rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrA]; omega)] at h
          exact (derGetTlv_some_slice hDa0).2.2.2.symm ▸ h
        have hDa0' : derGetTlv (0xa0 :: bsRest) 0xa0 = some (vwBs, tbs1) := hDa0
        have hVwNe := ptr_add_ne_zero hCertNe hCertNW
          (off := tbsEnd - tbs1.length - vwBs.length) (by omega)
        have hVwLen : vwBs.length = cVw.len.toNat := by
          simp [cVw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vwBs.length < 2 ^ 64)]
        refine wpRoInd_call_der_u32_jnz hDer hpVwNe hpViNe hVwNe hVwLen (by fperm hm3')
          (frameBytesReadable_weaken_R hfbVwF fun _ hmr =>
            ⟨Eq (cTbs1.At pTbs) ⋆ Rest, by fperm hmr⟩) ?_ ?_
        · intro hNone
          exact hFailVi m3 (by have r1 := cbs_At_to_region (p := pVw) (by fperm hm3')
                               have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            hdom3 (by have h02 : derGetTlv vwBs 0x02 = none := hNone
                      simp [tbsVerSkipStep, hDa0', h02])
        · intro viBs vwRem m4 hD02 hhdr2 hsum2 _ _ hm4 hdom4 _ _
          let hdr2 := vwBs.length - (viBs.length + vwRem.length)
          let cVw' : CBS :=
            { data := cVw.data + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 viBs.length
              len := BitVec.ofNat 64 vwRem.length }
          let cVi : CBS :=
            { data := cVw.data + BitVec.ofNat 64 hdr2, len := BitVec.ofNat 64 viBs.length }
          have hdom24 : ∀ a, a ∈ m2 ↔ a ∈ m4 := fun a => (hdom3 a).trans (hdom4 a)
          have hm4Reg : (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) m4 := by
            have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
            have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
            have r3 := cbs_At_to_region (p := pTbs) (by fperm r2); fperm r3
          refine ⟨cVw'.len, load_cbs_len_ro (p := pVw) (by fperm hm4), ?_⟩
          cases vwRem with
          | cons bR rR =>
            have hNe0 : (cVw'.len != 0#64) = true := by
              rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
              have hlt : (bR :: rR).length < 2 ^ 64 := by omega
              simp only [cVw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
            exact ⟨fun _ => hFailVi m4 hm4Reg hdom24
                (by have h02 : derGetTlv vwBs 0x02 = some (viBs, bR :: rR) := hD02
                    simp [tbsVerSkipStep, hDa0', h02]),
              fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          | nil =>
            have hEq0 : (cVw'.len != 0#64) = false := by simp [cVw']
            refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cVi.len, load_cbs_len_ro (p := pVi) (by fperm hm4), ?_⟩
            by_cases hvi1 : viBs.length ≠ 1
            · have hNe1 : (cVi.len != 1#64) = true := by
                rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
                simp [cVi, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : viBs.length < 2 ^ 64)] at this
                exact hvi1 this
              have hN : tbsVerSkipStep (0xa0 :: bsRest) = none := by
                have h02 : derGetTlv vwBs 0x02 = some (viBs, []) := hD02
                unfold tbsVerSkipStep; rw [hDa0']; dsimp only; rw [h02]
                rcases viBs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at hvi1 ⊢
              exact ⟨fun _ => hFailVi m4 hm4Reg hdom24 hN,
                fun hf => absurd (hNe1.symm.trans hf) (by decide)⟩
            have hviEq : viBs.length = 1 := Classical.not_not.mp hvi1
            rcases viBs with _ | ⟨vv, _ | ⟨_, _⟩⟩
            · simp at hviEq
            · have hEq1 : (cVi.len != 1#64) = false := by simp [cVi]
              refine ⟨fun ht => absurd (hEq1.symm.trans ht) (by decide), fun _ => ?_⟩
              have hfbViF : X509FrameBytesReadable ro m4 F cVi.data [vv] := by
                have h := frameBytesReadable_slice
                  (frameBytesReadable_ro_inter hfbVwF (mem_inter_ro_of_same_dom hdom4))
                  (off := hdr2) (len := 1) (by omega) (by omega)
                exact (derGetTlv_some_slice hD02).2.2.1.symm ▸ h
              have hBrVi : BytesReadable ro m4 cVi.data [vv] :=
                bytesReadable_of_frame (by fperm hm4 : (_ ⋆ F) m4) hfbViF
              have hLdV := load_byte_of_bytesReadable hBrVi (i := 0) (by simp) (by simp)
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdV
              refine ⟨cVi.data, load_cbs_data_ro (p := pVi) (by fperm hm4), vv.toBitVec, by
                dsimp only [Arg.val, lift2, i64]
                rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdV, ?_⟩
              have hD02' : derGetTlv vwBs 0x02 = some ([vv], []) := hD02
              by_cases hgt2 : vv.toNat > 2
              · have hUgt : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = true := by
                  simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec, show (2#32 : BitVec 32).toNat = 2 from rfl,
                    decide_eq_true_eq]; exact hgt2
                exact ⟨fun _ => hFailVi m4 hm4Reg hdom24
                    (by simp [tbsVerSkipStep, hDa0', hD02', hgt2]),
                  fun hf => absurd (hUgt.symm.trans hf) (by decide)⟩
              have hUgtF : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = false := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (2#32 : BitVec 32).toNat = 2 from rfl,
                  decide_eq_false_iff_not]; exact hgt2
              refine ⟨fun ht => absurd (hUgtF.symm.trans ht) (by decide), fun _ => ?_⟩
              have hp1 := pop_region_same_dom hm2
                (by have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
                    have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
                    fperm r2 : ((region pVw 16 ⋆ Eq (cTbs1.At pTbs) ⋆ Rest ⋆ F) ⋆
                      region pVi 16) m4) hdom24
              refine hdVi (0#32, 0#32, ()) m4 _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
              have hp2 := pop_region_same_dom hm1
                (by fperm hm1' : ((Eq (cTbs1.At pTbs) ⋆ Rest ⋆ F) ⋆ region pVw 16) m1') hdom1'
              refine hdVw (0#32, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
              have hDisj' : m3.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
                inter_ro_empty_of_sub fun a ha => (hdom3 a).mp
                  (mem_of_sep_eq_l (by fperm hm2 : (Eq m1 ⋆ _) m2)
                    (mem_of_sep_eq_l (by fperm hm1 : (Eq m ⋆ _) m1) ((hdom' a).mpr ha)))
              exact hOk tbs1 m' (by omega) hm' hdom' (frameBytesReadable_ro_inter hfbTbs1F hDisj')
                (by simp [tbsVerSkipStep, hDa0', hD02', hgt2])
            · simp at hviEq
    · have hNeA0 : (BitVec.setWidth 32 b0.toBitVec == 160#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hA0 ((bv8_zext32_eq_iff b0 0xa0).mp heq)
      refine ⟨fun ht => absurd (hNeA0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine hOk (b0 :: bsRest) m (Nat.le_refl _) hm (fun _ => Iff.rfl) hfb ?_
      unfold tbsVerSkipStep
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hA0
      · rfl

private noncomputable abbrev tbsNamesTail (tbs1 : List UInt8) (tbsEnd : Nat) :
    Option ExtractedTbsNames :=
  match derGetTlv tbs1 0x02 with
  | none => none
  | some (serial, tbs2) =>
    if !derIntegerValid serial false then none
    else match derGetTlv tbs2 0x30 with
    | none => none
    | some (_, tbs3) =>
      match derGetTlv tbs3 0x30 with
      | none => none
      | some (issuer, tbs4) =>
        if !checkDerName issuer then none
        else match derGetTlv tbs4 0x30 with
        | none => none
        | some (_, tbs5) =>
          match derGetTlv tbs5 0x30 with
          | none => none
          | some (subject, tbs6) =>
            if !checkDerName subject then none
            else some { issuerOff := tbsEnd - tbs4.length - issuer.length
                        issuerLen := issuer.length
                        subjectOff := tbsEnd - tbs6.length - subject.length
                        subjectLen := subject.length }

/-- Inner TBS name extraction stage (`serial`, `tbs_sig_alg`, `issuer`, `validity`, `subject`). -/
private theorem wpRoInd_tbs_names_inner {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs certPtr outIssPtr outSubjPtr : BitVec 64}
    {tbsEnd certLen : Nat} {tbs1 : List UInt8} {Rest R : Mem 64 → Prop} {m : Mem 64}
    {dDone : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hi0 : outIssPtr ≠ 0#64) (hs0 : outSubjPtr ≠ 0#64)
    (hc0 : certPtr ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs1.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
                  len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆
           Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1)
    (hFail : ∀ m', (region pTbs 16 ⋆ Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m' →
      tbsNamesTail tbs1 tbsEnd = none → dDone (0#32, ()) m')
    (hOk : ∀ (res : ExtractedTbsNames) (m' : Mem 64),
      tbsNamesTail tbs1 tbsEnd = some res →
      (region pTbs 16 ⋆ Rest ⋆
        Eq (({ data := certPtr + BitVec.ofNat 64 res.issuerOff,
               len := BitVec.ofNat 64 res.issuerLen } : CBS).At outIssPtr) ⋆
        Eq (({ data := certPtr + BitVec.ofNat 64 res.subjectOff,
               len := BitVec.ofNat 64 res.subjectLen } : CBS).At outSubjPtr) ⋆ R) m' →
      dDone (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pSer dSer =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pSer)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pSer, Arg.imm 8#64, ()) } fun u1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
         (.stackalloc 16 8 (ts := [i32]) (fun pTsa dTsa =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var pTsa)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pTsa, Arg.imm 8#64, ()) } fun u2 =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
            (.stackalloc 16 8 (ts := [i32]) (fun pVal dVal =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pVal)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pVal, Arg.imm 8#64, ()) } fun u3 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u3.fst)
               (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 2#32, ()) } fun tg1 =>
                .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                  (Arg.var pTbs, Arg.var tg1.fst, Arg.var pSer, ()) fun r1 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                .jnz (Arg.var ok1.fst)
                  (.call (as := [i64, i32]) (bs := [i32]) "asym_is_valid_der_integer"
                     (Arg.var pSer, Arg.imm 0#32, ()) fun r2 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                   .jnz (Arg.var ok2.fst)
                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 48#32, ()) } fun tg2 =>
                      .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                        (Arg.var pTbs, Arg.var tg2.fst, Arg.var pTsa, ()) fun r3 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                      .jnz (Arg.var ok3.fst)
                        (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 48#32, ()) } fun tg3 =>
                         .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                           (Arg.var pTbs, Arg.var tg3.fst, Arg.var outIssPtr, ()) fun r4 =>
                         .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                 args := (Arg.var r4.fst, Arg.imm 0#32, ()) } fun ok4 =>
                         .jnz (Arg.var ok4.fst)
                           (.call (as := [i64]) (bs := [i32]) "asym_check_der_name"
                              (Arg.var outIssPtr, ()) fun r5 =>
                            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                    args := (Arg.var r5.fst, Arg.imm 0#32, ()) } fun ok5 =>
                            .jnz (Arg.var ok5.fst)
                              (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                       args := (Arg.imm 48#32, ()) } fun tg4 =>
                               .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                                 (Arg.var pTbs, Arg.var tg4.fst, Arg.var pVal, ()) fun r6 =>
                               .let_ { sig := [i32, i32],
                                       code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                       args := (Arg.var r6.fst, Arg.imm 0#32, ()) } fun ok6 =>
                               .jnz (Arg.var ok6.fst)
                                 (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                          args := (Arg.imm 48#32, ()) } fun tg5 =>
                                  .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                                    (Arg.var pTbs, Arg.var tg5.fst, Arg.var outSubjPtr, ())
                                    fun r7 =>
                                  .let_ { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                          args := (Arg.var r7.fst, Arg.imm 0#32, ()) } fun ok7 =>
                                  .jnz (Arg.var ok7.fst)
                                    (.call (as := [i64]) (bs := [i32]) "asym_check_der_name"
                                       (Arg.var outSubjPtr, ()) fun r8 =>
                                     .let_ { sig := [i32, i32],
                                             code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                             args := (Arg.var r8.fst, Arg.imm 0#32, ()) }
                                       fun ok8 =>
                                     .jnz (Arg.var ok8.fst) (.jump dVal (Arg.imm 1#32, ()))
                                       (.jump dVal (Arg.imm 0#32, ())))
                                    (.jump dVal (Arg.imm 0#32, ())))
                                 (.jump dVal (Arg.imm 0#32, ())))
                              (.jump dVal (Arg.imm 0#32, ())))
                           (.jump dVal (Arg.imm 0#32, ())))
                        (.jump dVal (Arg.imm 0#32, ())))
                     (.jump dVal (Arg.imm 0#32, ())))
                  (.jump dVal (Arg.imm 0#32, ())))))
              fun r => .jump dTsa (Arg.var r.fst, ()))))
           fun r => .jump dSer (Arg.var r.fst, ()))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pSer mA hmA hDisjA hNullA dSer hdSer => ?_
  obtain ⟨hNullA', hpSerNe⟩ := hNullA hNull
  refine wpRoInd_sa_cbs_zero (H := Eq mA) rfl fun pTsa mB hmB hDisjB hNullB dTsa hdTsa => ?_
  obtain ⟨hNullB', hpTsaNe⟩ := hNullB hNullA'
  refine wpRoInd_sa_cbs_zero (H := Eq mB) rfl fun pVal mC hmC hDisjC hNullC dVal hdVal => ?_
  obtain ⟨hNullC', hpValNe⟩ := hNullC hNullB'
  let cTbs1 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
      len := BitVec.ofNat 64 tbs1.length }
  have hmCS : (region pVal 16 ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ Eq (cTbs1.At pTbs) ⋆
      Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mC := by
    have h1 := sep_subst_eq_l (by fperm hmA) hm
    have h2 := sep_subst_eq_l (by fperm hmB) h1
    have h3 := sep_subst_eq_l (by fperm hmC) h2; fperm h3
  have hfbC : X509FrameBytesReadable ro mC R cTbs1.data tbs1 :=
    frameBytesReadable_ro_inter hfb fun h => hDisjC (hDisjB (hDisjA h))
  have hUnw3 : ∀ (rc : BitVec 32) (H' : Mem 64 → Prop) (mF : Mem 64),
      (H' ⋆ region pVal 16 ⋆ region pTsa 16 ⋆ region pSer 16) mF →
      (∀ m', H' m' → dDone (rc, ()) m') → dVal (rc, ()) mF := fun rc H' mF hmF hq =>
    hdVal (rc, ()) mF (H' ⋆ region pTsa 16 ⋆ region pSer 16) (by fperm hmF) fun _ u1 =>
    hdTsa (rc, ()) _ (H' ⋆ region pSer 16) (by fperm u1) fun _ u2 =>
    hdSer (rc, ()) _ H' (by fperm u2) hq
  have hFail3 : ∀ mF, (region pVal 16 ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ region pTbs 16 ⋆
      Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mF →
      tbsNamesTail tbs1 tbsEnd = none → dVal (0#32, ()) mF := fun mF hmF hN =>
    hUnw3 0#32 (region pTbs 16 ⋆ Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mF
      (by fperm hmF) fun m' hm' => hFail m' hm' hN
  have hTbs1Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs1.length) (by omega)
  have hTbs1Len : tbs1.length = cTbs1.len.toNat := by
    simp [cTbs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs1.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpSerNe hTbs1Ne hTbs1Len (by fperm hmCS)
    (frameBytesReadable_weaken_R hfbC fun _ hmr =>
      ⟨region pVal 16 ⋆ region pTsa 16 ⋆ Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16,
        by fperm hmr⟩) ?_ ?_
  · intro hN
    exact hFail3 mC (by have r := cbs_At_to_region (p := pTbs) (by fperm hmCS); fperm r)
      (by have h02 : derGetTlv tbs1 0x02 = none := hN; simp [tbsNamesTail, h02])
  · intro serBs tbs2 mD hDSer hhdrS hsumS _ _ hmD hdomD _ _
    let hdrS := tbs1.length - (serBs.length + tbs2.length)
    have hPtrTbs2 : cTbs1.data + BitVec.ofNat 64 hdrS + BitVec.ofNat 64 serBs.length =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbs2.length) := by
      dsimp only [cTbs1]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add]; congr 2; omega
    let cTbs2 : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs2.length),
        len := BitVec.ofNat 64 tbs2.length }
    let cSer : CBS :=
      { data := cTbs1.data + BitVec.ofNat 64 hdrS, len := BitVec.ofNat 64 serBs.length }
    have hmD' : (Eq (cTbs2.At pTbs) ⋆ Eq (cSer.At pSer) ⋆ region pVal 16 ⋆ region pTsa 16 ⋆
        Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mD := by
      rw [hPtrTbs2] at hmD; fperm hmD
    have hfbDM := frameBytesReadable_ro_inter hfbC (mem_inter_ro_of_same_dom hdomD)
    have hfbSerD : X509FrameBytesReadable ro mD R cSer.data serBs := by
      have h := frameBytesReadable_slice hfbDM (off := hdrS) (len := serBs.length)
        (by omega) (by omega)
      exact (derGetTlv_some_slice hDSer).2.2.1.symm ▸ h
    have hfbTbs2D : X509FrameBytesReadable ro mD R cTbs2.data tbs2 := by
      have h := frameBytesReadable_slice hfbDM (off := hdrS + serBs.length) (len := tbs2.length)
        (by omega) (by omega)
      have hP : cTbs1.data + BitVec.ofNat 64 (hdrS + serBs.length) = cTbs2.data := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs2]
      rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrS]; omega)] at h
      exact (derGetTlv_some_slice hDSer).2.2.2.symm ▸ h
    have hDSer' : derGetTlv tbs1 0x02 = some (serBs, tbs2) := hDSer
    have hSerLen : serBs.length = cSer.len.toNat := by
      simp [cSer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : serBs.length < 2 ^ 64)]
    have hBrSer : BytesReadable ro mD cSer.data serBs :=
      bytesReadable_of_frame (by fperm hmD' : (_ ⋆ R) mD) hfbSerD
    refine wpRoInd_call_is_valid_der_integer hInt hpSerNe hSerLen (by fperm hmD') hBrSer ?_
    rw [show decide (0#32 ≠ 0#32) = false from rfl]
    cases hIntV : derIntegerValid serBs false
    · refine wpRoInd_jnz_ne0_0 (hFail3 mD ?_ (by simp [tbsNamesTail, hDSer', hIntV]))
      have r1 := cbs_At_to_region (p := pTbs) (by fperm hmD')
      have r2 := cbs_At_to_region (p := pSer) (by fperm r1); fperm r2
    · refine wpRoInd_jnz_ne0_1 ?_
      have hmDSerR : (Eq (cTbs2.At pTbs) ⋆ region pSer 16 ⋆ region pVal 16 ⋆ region pTsa 16 ⋆
          Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mD := by
        have r := cbs_At_to_region (p := pSer) (by fperm hmD'); fperm r
      have hTbs2Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs2.length) (by omega)
      have hTbs2Len : tbs2.length = cTbs2.len.toNat := by
        simp [cTbs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs2.length < 2 ^ 64)]
      refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpTsaNe hTbs2Ne hTbs2Len (by fperm hmDSerR)
        (frameBytesReadable_weaken_R hfbTbs2D fun _ hmr =>
          ⟨region pSer 16 ⋆ region pVal 16 ⋆ Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16,
            by fperm hmr⟩) ?_ ?_
      · intro hN
        exact hFail3 mD (by have r := cbs_At_to_region (p := pTbs) (by fperm hmDSerR); fperm r)
          (by have h30 : derGetTlv tbs2 0x30 = none := hN
              simp [tbsNamesTail, hDSer', hIntV, h30])
      · intro tsaBs tbs3 mE hDTsa hhdrT hsumT _ _ hmE hdomE _ _
        let hdrT := tbs2.length - (tsaBs.length + tbs3.length)
        have hPtrTbs3 : cTbs2.data + BitVec.ofNat 64 hdrT + BitVec.ofNat 64 tsaBs.length =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length) := by
          dsimp only [cTbs2]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add]; congr 2; omega
        let cTbs3 : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length),
            len := BitVec.ofNat 64 tbs3.length }
        have hmE' : (Eq (cTbs3.At pTbs) ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ region pVal 16 ⋆
            Rest ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mE := by
          rw [hPtrTbs3] at hmE; have r := cbs_At_to_region (p := pTsa) (by fperm hmE); fperm r
        have hfbTbs3E : X509FrameBytesReadable ro mE R cTbs3.data tbs3 := by
          have h := frameBytesReadable_slice
            (frameBytesReadable_ro_inter hfbTbs2D (mem_inter_ro_of_same_dom hdomE))
            (off := hdrT + tsaBs.length) (len := tbs3.length) (by omega) (by omega)
          have hP : cTbs2.data + BitVec.ofNat 64 (hdrT + tsaBs.length) = cTbs3.data := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs3]
          rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrT]; omega)] at h
          exact (derGetTlv_some_slice hDTsa).2.2.2.symm ▸ h
        have hDTsa' : derGetTlv tbs2 0x30 = some (tsaBs, tbs3) := hDTsa
        have hTbs3Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs3.length) (by omega)
        have hTbs3Len : tbs3.length = cTbs3.len.toNat := by
          simp [cTbs3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs3.length < 2 ^ 64)]
        refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hi0 hTbs3Ne hTbs3Len (by fperm hmE')
          (frameBytesReadable_weaken_R hfbTbs3E fun _ hmr =>
            ⟨region pTsa 16 ⋆ region pSer 16 ⋆ region pVal 16 ⋆ Rest ⋆ region outSubjPtr 16,
              by fperm hmr⟩) ?_ ?_
        · intro hN
          exact hFail3 mE (by have r := cbs_At_to_region (p := pTbs) (by fperm hmE'); fperm r)
            (by have h30 : derGetTlv tbs3 0x30 = none := hN
                simp [tbsNamesTail, hDSer', hIntV, hDTsa', h30])
        · intro issBs tbs4 mF hDIss hhdrI hsumI _ _ hmF hdomF _ _
          let hdrI := tbs3.length - (issBs.length + tbs4.length)
          have hPtrIss : cTbs3.data + BitVec.ofNat 64 hdrI =
              certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length - issBs.length) := by
            dsimp only [cTbs3]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
          have hPtrTbs4 : cTbs3.data + BitVec.ofNat 64 hdrI + BitVec.ofNat 64 issBs.length =
              certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length) := by
            rw [hPtrIss, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
          let cTbs4 : CBS :=
            { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length),
              len := BitVec.ofNat 64 tbs4.length }
          let cIss : CBS :=
            { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length - issBs.length),
              len := BitVec.ofNat 64 issBs.length }
          have hmF' : (Eq (cTbs4.At pTbs) ⋆ Eq (cIss.At outIssPtr) ⋆ region pTsa 16 ⋆
              region pSer 16 ⋆ region pVal 16 ⋆ Rest ⋆ region outSubjPtr 16 ⋆ R) mF := by
            rw [hPtrTbs4, hPtrIss] at hmF; fperm hmF
          have hfbFM := frameBytesReadable_ro_inter hfbTbs3E (mem_inter_ro_of_same_dom hdomF)
          have hfbIssF : X509FrameBytesReadable ro mF R cIss.data issBs := by
            have h := frameBytesReadable_slice hfbFM (off := hdrI) (len := issBs.length)
              (by omega) (by omega)
            rw [hPtrIss] at h; exact (derGetTlv_some_slice hDIss).2.2.1.symm ▸ h
          have hfbTbs4F : X509FrameBytesReadable ro mF R cTbs4.data tbs4 := by
            have h := frameBytesReadable_slice hfbFM (off := hdrI + issBs.length)
              (len := tbs4.length) (by omega) (by omega)
            have hP : cTbs3.data + BitVec.ofNat 64 (hdrI + issBs.length) = cTbs4.data := by
              rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs4]
            rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrI]; omega)] at h
            exact (derGetTlv_some_slice hDIss).2.2.2.symm ▸ h
          have hDIss' : derGetTlv tbs3 0x30 = some (issBs, tbs4) := hDIss
          have hNullF := nullReserved_of_same_dom
            (fun a => (hdomD a).trans ((hdomE a).trans (hdomF a))) hNullC'
          have hIssNe := ptr_add_ne_zero hc0 hCertNW
            (off := tbsEnd - tbs4.length - issBs.length) (by omega)
          have hIssNW := ptr_add_no_wrap hCertNW
            (off := tbsEnd - tbs4.length - issBs.length) (sub := issBs.length) (by omega)
          have hIssLen : issBs.length = cIss.len.toNat := by
            simp [cIss, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : issBs.length < 2 ^ 64)]
          refine wpRoInd_call_check_der_name_jnz hName hi0 hIssNe hNullF hIssLen hIssNW
            (by fperm hmF') (bytesReadable_of_frame (by fperm hmF' : (_ ⋆ R) mF) hfbIssF) ?_ ?_
          · intro hIssOk
            have hTbs4Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs4.length) (by omega)
            have hTbs4Len : tbs4.length = cTbs4.len.toNat := by
              simp [cTbs4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs4.length < 2 ^ 64)]
            refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpValNe hTbs4Ne hTbs4Len (by fperm hmF')
              (frameBytesReadable_weaken_R hfbTbs4F fun _ hmr =>
                ⟨Eq (cIss.At outIssPtr) ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ Rest ⋆
                  region outSubjPtr 16, by fperm hmr⟩) ?_ ?_
            · intro hN
              exact hFail3 mF
                (by have r1 := cbs_At_to_region (p := pTbs) (by fperm hmF')
                    have r2 := cbs_At_to_region (p := outIssPtr) (by fperm r1); fperm r2)
                (by have h30 : derGetTlv tbs4 0x30 = none := hN
                    simp [tbsNamesTail, hDSer', hIntV, hDTsa', hDIss', hIssOk, h30])
            · intro valBs tbs5 mG hDVal hhdrV hsumV _ _ hmG hdomG _ _
              let hdrV := tbs4.length - (valBs.length + tbs5.length)
              have hPtrTbs5 : cTbs4.data + BitVec.ofNat 64 hdrV + BitVec.ofNat 64 valBs.length =
                  certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length) := by
                dsimp only [cTbs4]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
                  ← BitVec.ofNat_add]; congr 2; omega
              let cTbs5 : CBS :=
                { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length),
                  len := BitVec.ofNat 64 tbs5.length }
              have hmG' : (Eq (cTbs5.At pTbs) ⋆ region pVal 16 ⋆ Eq (cIss.At outIssPtr) ⋆
                  region pTsa 16 ⋆ region pSer 16 ⋆ Rest ⋆ region outSubjPtr 16 ⋆ R) mG := by
                rw [hPtrTbs5] at hmG; have r := cbs_At_to_region (p := pVal) (by fperm hmG); fperm r
              have hfbTbs5G : X509FrameBytesReadable ro mG R cTbs5.data tbs5 := by
                have h := frameBytesReadable_slice
                  (frameBytesReadable_ro_inter hfbTbs4F (mem_inter_ro_of_same_dom hdomG))
                  (off := hdrV + valBs.length) (len := tbs5.length) (by omega) (by omega)
                have hP : cTbs4.data + BitVec.ofNat 64 (hdrV + valBs.length) = cTbs5.data := by
                  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs5]
                rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrV]; omega)] at h
                exact (derGetTlv_some_slice hDVal).2.2.2.symm ▸ h
              have hDVal' : derGetTlv tbs4 0x30 = some (valBs, tbs5) := hDVal
              have hTbs5Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd - tbs5.length) (by omega)
              have hTbs5Len : tbs5.length = cTbs5.len.toNat := by
                simp [cTbs5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs5.length < 2 ^ 64)]
              refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hs0 hTbs5Ne hTbs5Len (by fperm hmG')
                (frameBytesReadable_weaken_R hfbTbs5G fun _ hmr =>
                  ⟨region pVal 16 ⋆ Eq (cIss.At outIssPtr) ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ Rest,
                    by fperm hmr⟩) ?_ ?_
              · intro hN
                exact hFail3 mG
                  (by have r1 := cbs_At_to_region (p := pTbs) (by fperm hmG')
                      have r2 := cbs_At_to_region (p := outIssPtr) (by fperm r1); fperm r2)
                  (by have h30 : derGetTlv tbs5 0x30 = none := hN
                      simp [tbsNamesTail, hDSer', hIntV, hDTsa', hDIss', hIssOk, hDVal', h30])
              · intro subjBs tbs6 mH hDSubj hhdrSu hsumSu _ _ hmH hdomH _ _
                let hdrSu := tbs5.length - (subjBs.length + tbs6.length)
                have hPtrSubj : cTbs5.data + BitVec.ofNat 64 hdrSu =
                    certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length - subjBs.length) := by
                  dsimp only [cTbs5]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
                let cSubj : CBS :=
                  { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length - subjBs.length),
                    len := BitVec.ofNat 64 subjBs.length }
                have hmH' : (Eq (cSubj.At outSubjPtr) ⋆ Eq (cIss.At outIssPtr) ⋆ region pTbs 16 ⋆
                    region pVal 16 ⋆ region pTsa 16 ⋆ region pSer 16 ⋆ Rest ⋆ R) mH := by
                  rw [hPtrSubj] at hmH
                  have r := cbs_At_to_region (p := pTbs) (by fperm hmH); fperm r
                have hfbSubjH : X509FrameBytesReadable ro mH R cSubj.data subjBs := by
                  have h := frameBytesReadable_slice
                    (frameBytesReadable_ro_inter hfbTbs5G (mem_inter_ro_of_same_dom hdomH))
                    (off := hdrSu) (len := subjBs.length) (by omega) (by omega)
                  rw [hPtrSubj] at h; exact (derGetTlv_some_slice hDSubj).2.2.1.symm ▸ h
                have hDSubj' : derGetTlv tbs5 0x30 = some (subjBs, tbs6) := hDSubj
                have hNullH := nullReserved_of_same_dom
                  (fun a => (hdomG a).trans (hdomH a)) hNullF
                have hSubjNe := ptr_add_ne_zero hc0 hCertNW
                  (off := tbsEnd - tbs6.length - subjBs.length) (by omega)
                have hSubjNW := ptr_add_no_wrap hCertNW
                  (off := tbsEnd - tbs6.length - subjBs.length) (sub := subjBs.length) (by omega)
                have hSubjLen : subjBs.length = cSubj.len.toNat := by
                  simp [cSubj, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : subjBs.length < 2 ^ 64)]
                refine wpRoInd_call_check_der_name_jnz hName hs0 hSubjNe hNullH hSubjLen hSubjNW
                  (by fperm hmH') (bytesReadable_of_frame (by fperm hmH' : (_ ⋆ R) mH) hfbSubjH)
                  ?_ ?_
                · intro hSubjOk
                  let res : ExtractedTbsNames :=
                    { issuerOff := tbsEnd - tbs4.length - issBs.length
                      issuerLen := issBs.length
                      subjectOff := tbsEnd - tbs6.length - subjBs.length
                      subjectLen := subjBs.length }
                  have hSome : tbsNamesTail tbs1 tbsEnd = some res := by
                    simp [tbsNamesTail, res, hDSer', hIntV, hDTsa', hDIss', hIssOk, hDVal',
                      hDSubj', hSubjOk]
                  exact hUnw3 1#32 (region pTbs 16 ⋆ Rest ⋆ Eq (cIss.At outIssPtr) ⋆
                    Eq (cSubj.At outSubjPtr) ⋆ R) mH (by fperm hmH') fun m' hm' =>
                    hOk res m' hSome hm'
                · intro hSubjBad
                  exact hFail3 mH
                    (by have r1 := cbs_At_to_region (p := outSubjPtr) (by fperm hmH')
                        have r2 := cbs_At_to_region (p := outIssPtr) (by fperm r1); fperm r2)
                    (by simp [tbsNamesTail, hDSer', hIntV, hDTsa', hDIss', hIssOk, hDVal',
                          hDSubj', hSubjBad])
          · intro hIssBad
            exact hFail3 mF
              (by have r1 := cbs_At_to_region (p := pTbs) (by fperm hmF')
                  have r2 := cbs_At_to_region (p := outIssPtr) (by fperm r1); fperm r2)
              (by simp [tbsNamesTail, hDSer', hIntV, hDTsa', hDIss', hIssBad])

/-- Canonical FrameCalc V2.9 WP proof for `asym_extract_tbs_names`. -/
public theorem asym_extract_tbs_names_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro)) :
    ∀ a m Q X, asymExtractTbsNamesSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_extract_tbs_names_body a m Q X := by
  rintro ⟨certPtr, certLen, outIssPtr, outSubjPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_extract_tbs_names_body
  dsimp only [asymExtractTbsNamesSpec] at hspec
  by_cases hc0 : certPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hc0 ?_
  by_cases hi0 : outIssPtr = 0#64
  · subst hi0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hi0 ?_
  by_cases hs0 : outSubjPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inr (Or.inr rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hs0 ?_
  rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hc0 h; exact hi0 h; exact hs0 h)]
    at hspec
  obtain ⟨hNull0, certDer, R, hCertLen, hCertNW, hm0, hfb0, hMatch⟩ := hspec
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pRoot m1 hm1 hDisj1 hNull1 dRoot hdRoot => ?_
  obtain ⟨hNull1', hpRootNe⟩ := hNull1 hNull0
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pCs m2 hm2 hDisj2 hNull2 dCs hdCs => ?_
  obtain ⟨hNull2', hpCsNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pTbs m3 hm3 hDisj3 hNull3 dTbs hdTbs => ?_
  obtain ⟨hNull3', hpTbsNe⟩ := hNull3 hNull2'
  refine wpRoInd_sa_cbs_zero (H := Eq m3) rfl fun pSa m4 hm4 hDisj4 hNull4 dSa hdSa => ?_
  obtain ⟨hNull4', hpSaNe⟩ := hNull4 hNull3'
  refine wpRoInd_sa_cbs_zero (H := Eq m4) rfl fun pSb m5 hm5 hDisj5 hNull5 dSb hdSb => ?_
  obtain ⟨hNull5', hpSbNe⟩ := hNull5 hNull4'
  have hm5S : (region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16 ⋆
      region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m5 := by
    have h1 := sep_subst_eq_l (by fperm hm1) hm0
    have h2 := sep_subst_eq_l (by fperm hm2) h1
    have h3 := sep_subst_eq_l (by fperm hm3) h2
    have h4 := sep_subst_eq_l (by fperm hm4) h3
    have h5 := sep_subst_eq_l (by fperm hm5) h4; fperm h5
  have hfb5 : X509FrameBytesReadable ro m5 R certPtr certDer :=
    frameBytesReadable_ro_inter hfb0 fun h => hDisj5 (hDisj4 (hDisj3 (hDisj2 (hDisj1 h))))
  have hUnw5 : ∀ (rc : BitVec 32) (H' : Mem 64 → Prop) (mF : Mem 64),
      (H' ⋆ region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆
        region pRoot 16) mF → (∀ m', H' m' → Q (rc, ()) m') → dSb (rc, ()) mF :=
    fun rc H' mF hmF hq =>
      hdSb (rc, ()) mF (H' ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16)
        (by fperm hmF) fun _ u1 =>
      hdSa (rc, ()) _ (H' ⋆ region pTbs 16 ⋆ region pCs 16 ⋆ region pRoot 16) (by fperm u1)
        fun _ u2 =>
      hdTbs (rc, ()) _ (H' ⋆ region pCs 16 ⋆ region pRoot 16) (by fperm u2) fun _ u3 =>
      hdCs (rc, ()) _ (H' ⋆ region pRoot 16) (by fperm u3) fun _ u4 =>
      hdRoot (rc, ()) _ H' (by fperm u4) hq
  have hFail5 : ∀ mF, (region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region pCs 16 ⋆
      region pRoot 16 ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mF →
      extractTbsNames certDer = none → dSb (0#32, ()) mF := fun mF hmF hN => by
    rw [hN] at hMatch
    exact hUnw5 0#32 (region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) mF (by fperm hmF) hMatch
  -- `bssl_cbs_init(&root, cert_der, cert_len)`
  refine wpRoInd_call_cbs_init hInit (by fperm hm5S) fun m6 hm6 hdom6 => ?_
  have hfb6 := frameBytesReadable_ro_inter hfb5 (mem_inter_ro_of_same_dom hdom6)
  -- `bssl_der_get_tlv(&root, 0x30, &cert_seq) && root.len == 0`
  refine wpRoInd_call_der_u32_jnz hDer hpRootNe hpCsNe hc0 hCertLen (by fperm hm6)
    (frameBytesReadable_weaken_R hfb6 fun _ hmr =>
      ⟨region pSb 16 ⋆ region pSa 16 ⋆ region pTbs 16 ⋆ region outIssPtr 16 ⋆
        region outSubjPtr 16, by fperm hmr⟩) ?_ ?_
  · intro hN
    exact hFail5 m6 (by have r := cbs_At_to_region (p := pRoot) (by fperm hm6); fperm r)
      (by have h30 : derGetTlv certDer 0x30 = none := hN; simp [extractTbsNames, h30])
  · intro csBs rRem m7 hD1 hhdr1 hsum1 _ _ hm7 hdom7 _ _
    let hdr1 := certDer.length - (csBs.length + rRem.length)
    let cRoot' : CBS :=
      { data := certPtr + BitVec.ofNat 64 hdr1 + BitVec.ofNat 64 csBs.length
        len := BitVec.ofNat 64 rRem.length }
    let cCs : CBS :=
      { data := certPtr + BitVec.ofNat 64 hdr1, len := BitVec.ofNat 64 csBs.length }
    have hm7RootR : (region pRoot 16 ⋆ Eq (cCs.At pCs) ⋆ region pSb 16 ⋆ region pSa 16 ⋆
        region pTbs 16 ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m7 := by
      have r := cbs_At_to_region (p := pRoot) (by fperm hm7); fperm r
    refine ⟨cRoot'.len, load_cbs_len_ro (p := pRoot) (by fperm hm7), ?_⟩
    cases rRem with
    | cons bR rR =>
      have hNe0 : (cRoot'.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        have hlt : (bR :: rR).length < 2 ^ 64 := by have := certLen.isLt; omega
        simp only [cRoot', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
      exact ⟨fun _ => hFail5 m7 (by have r := cbs_At_to_region (p := pCs) (by fperm hm7RootR)
                                    fperm r)
          (by have h30 : derGetTlv certDer 0x30 = some (csBs, bR :: rR) := hD1
              simp [extractTbsNames, h30]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cRoot'.len != 0#64) = false := by simp [cRoot']
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD1' : derGetTlv certDer 0x30 = some (csBs, []) := hD1
      have hCsLen : csBs.length = cCs.len.toNat := by
        simp [cCs, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := certLen.isLt; omega : csBs.length < 2 ^ 64)]
      have hCsNe := ptr_add_ne_zero hc0 hCertNW (off := hdr1) (by omega)
      have hfbCs7 : X509FrameBytesReadable ro m7 R cCs.data csBs := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfb6 (mem_inter_ro_of_same_dom hdom7))
          (off := hdr1) (len := csBs.length) (by omega) (hCertLen ▸ Nat.le_of_lt certLen.isLt)
        exact (derGetTlv_some_slice hD1).2.2.1.symm ▸ h
      -- `bssl_der_get_tlv(&cert_seq, 0x30, &tbs)`
      refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpTbsNe hCsNe hCsLen (by fperm hm7RootR)
        (frameBytesReadable_weaken_R hfbCs7 fun _ hmr =>
          ⟨region pRoot 16 ⋆ region pSb 16 ⋆ region pSa 16 ⋆ region outIssPtr 16 ⋆
            region outSubjPtr 16, by fperm hmr⟩) ?_ ?_
      · intro hN
        exact hFail5 m7 (by have r := cbs_At_to_region (p := pCs) (by fperm hm7RootR); fperm r)
          (by have h30 : derGetTlv csBs 0x30 = none := hN; simp [extractTbsNames, hD1', h30])
      · intro tbs0 cs1 m8 hD2 hhdr2 hsum2 _ _ hm8 hdom8 _ _
        let hdr2 := csBs.length - (tbs0.length + cs1.length)
        let tbsEnd := certDer.length - cs1.length
        have hPtrTbs0 : cCs.data + BitVec.ofNat 64 hdr2 =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length) := by
          have hs1 := hsum1; have hs2 := hsum2
          dsimp only [cCs, tbsEnd, hdr1, hdr2]
          simp only [List.length_nil, Nat.add_zero] at hs1 ⊢
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        have hPtrCs1 : cCs.data + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 tbs0.length =
            certPtr + BitVec.ofNat 64 tbsEnd := by
          rw [hPtrTbs0, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        let cTbs0 : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length),
            len := BitVec.ofNat 64 tbs0.length }
        let cCs1 : CBS :=
          { data := certPtr + BitVec.ofNat 64 tbsEnd, len := BitVec.ofNat 64 cs1.length }
        have hm8' : (Eq (cCs1.At pCs) ⋆ Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region pSb 16 ⋆
            region pSa 16 ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m8 := by
          rw [hPtrCs1, hPtrTbs0] at hm8; fperm hm8
        have hfbCs8 := frameBytesReadable_ro_inter hfbCs7 (mem_inter_ro_of_same_dom hdom8)
        have hfbTbs08 : X509FrameBytesReadable ro m8 R cTbs0.data tbs0 := by
          have h := frameBytesReadable_slice hfbCs8 (off := hdr2) (len := tbs0.length)
            (by omega) (by have := certLen.isLt; omega)
          rw [hPtrTbs0] at h; exact (derGetTlv_some_slice hD2).2.2.1.symm ▸ h
        have hfbCs18 : X509FrameBytesReadable ro m8 R cCs1.data cs1 := by
          have h := frameBytesReadable_slice hfbCs8 (off := hdr2 + tbs0.length) (len := cs1.length)
            (by omega) (by have := certLen.isLt; omega)
          have hP : cCs.data + BitVec.ofNat 64 (hdr2 + tbs0.length) = cCs1.data := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrCs1]
          rw [hP, List.take_of_length_le (by simp [List.length_drop, hdr2]; omega)] at h
          exact (derGetTlv_some_slice hD2).2.2.2.symm ▸ h
        have hD2' : derGetTlv csBs 0x30 = some (tbs0, cs1) := hD2
        have hCs1Len : cs1.length = cCs1.len.toNat := by
          simp [cCs1, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := certLen.isLt; omega : cs1.length < 2 ^ 64)]
        have hCs1Ne := ptr_add_ne_zero hc0 hCertNW (off := tbsEnd) (by omega)
        -- `bssl_der_get_tlv(&cert_seq, 0x30, &sig_alg)`
        refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpSaNe hCs1Ne hCs1Len (by fperm hm8')
          (frameBytesReadable_weaken_R hfbCs18 fun _ hmr =>
            ⟨Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region pSb 16 ⋆ region outIssPtr 16 ⋆
              region outSubjPtr 16, by fperm hmr⟩) ?_ ?_
        · intro hN
          exact hFail5 m8 (by have r1 := cbs_At_to_region (p := pCs) (by fperm hm8')
                              have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            (by have h30 : derGetTlv cs1 0x30 = none := hN; simp [extractTbsNames, hD1', hD2', h30])
        · intro saBs cs2 m9 hD3 hhdr3 hsum3 _ _ hm9 hdom9 _ _
          let hdr3 := cs1.length - (saBs.length + cs2.length)
          let cCs2 : CBS :=
            { data := cCs1.data + BitVec.ofNat 64 hdr3 + BitVec.ofNat 64 saBs.length
              len := BitVec.ofNat 64 cs2.length }
          have hm9SaR : (Eq (cCs2.At pCs) ⋆ region pSa 16 ⋆ Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆
              region pSb 16 ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m9 := by
            have r := cbs_At_to_region (p := pSa) (by fperm hm9); fperm r
          have hD3' : derGetTlv cs1 0x30 = some (saBs, cs2) := hD3
          have hCs2Len : cs2.length = cCs2.len.toNat := by
            simp [cCs2, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := certLen.isLt; omega : cs2.length < 2 ^ 64)]
          have hPtrCs2 : cCs2.data = certPtr + BitVec.ofNat 64 (tbsEnd + hdr3 + saBs.length) := by
            dsimp only [cCs2, cCs1]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
              ← BitVec.ofNat_add]; congr 2; omega
          have hCs2Ne : cCs2.data ≠ 0#64 :=
            hPtrCs2 ▸ ptr_add_ne_zero hc0 hCertNW (off := tbsEnd + hdr3 + saBs.length) (by omega)
          have hfbCs29 : X509FrameBytesReadable ro m9 R cCs2.data cs2 := by
            have h := frameBytesReadable_slice
              (frameBytesReadable_ro_inter hfbCs18 (mem_inter_ro_of_same_dom hdom9))
              (off := hdr3 + saBs.length) (len := cs2.length)
              (by omega) (by have := certLen.isLt; omega)
            rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
            rw [List.take_of_length_le (by simp [List.length_drop, hdr3]; omega)] at h
            exact (derGetTlv_some_slice hD3).2.2.2.symm ▸ h
          -- `bssl_der_get_tlv(&cert_seq, 0x03, &sig_bits) && cert_seq.len == 0`
          refine wpRoInd_call_der_u32_jnz hDer hpCsNe hpSbNe hCs2Ne hCs2Len (by fperm hm9SaR)
            (frameBytesReadable_weaken_R hfbCs29 fun _ hmr =>
              ⟨region pSa 16 ⋆ Eq (cTbs0.At pTbs) ⋆ region pRoot 16 ⋆ region outIssPtr 16 ⋆
                region outSubjPtr 16, by fperm hmr⟩) ?_ ?_
          · intro hN
            exact hFail5 m9 (by have r1 := cbs_At_to_region (p := pCs) (by fperm hm9SaR)
                                have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
              (by have h03 : derGetTlv cs2 0x03 = none := hN
                  simp [extractTbsNames, hD1', hD2', hD3', h03])
          · intro sbBs cs3 m10 hD4 _ _ _ _ hm10 hdom10 _ _
            let hdr4 := cs2.length - (sbBs.length + cs3.length)
            let cCs3 : CBS :=
              { data := cCs2.data + BitVec.ofNat 64 hdr4 + BitVec.ofNat 64 sbBs.length
                len := BitVec.ofNat 64 cs3.length }
            have hm10R : (region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆ Eq (cTbs0.At pTbs) ⋆
                region pRoot 16 ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m10 := by
              have r1 := cbs_At_to_region (p := pSb) (by fperm hm10)
              have r2 := cbs_At_to_region (p := pCs) (by fperm r1); fperm r2
            refine ⟨cCs3.len, load_cbs_len_ro (p := pCs) (by fperm hm10), ?_⟩
            cases cs3 with
            | cons bR rR =>
              have hNe0 : (cCs3.len != 0#64) = true := by
                rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
                have hlt : (bR :: rR).length < 2 ^ 64 := by have := certLen.isLt; omega
                simp only [cCs3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
              exact ⟨fun _ => hFail5 m10 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm10R)
                                             fperm r)
                  (by have h03 : derGetTlv cs2 0x03 = some (sbBs, bR :: rR) := hD4
                      simp [extractTbsNames, hD1', hD2', hD3', h03]),
                fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
            | nil =>
              have hEq0 : (cCs3.len != 0#64) = false := by simp [cCs3]
              refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
              have hD4' : derGetTlv cs2 0x03 = some (sbBs, []) := hD4
              have hdom510 : ∀ a, a ∈ m5 ↔ a ∈ m10 := fun a =>
                (hdom6 a).trans ((hdom7 a).trans ((hdom8 a).trans ((hdom9 a).trans (hdom10 a))))
              have hNull10 := nullReserved_of_same_dom hdom510 hNull5'
              have hfbTbs010 : X509FrameBytesReadable ro m10 R cTbs0.data tbs0 :=
                frameBytesReadable_ro_inter hfbTbs08
                  (mem_inter_ro_of_same_dom fun a => (hdom9 a).trans (hdom10 a))
              -- Optional `[0]` version join!
              refine wpRoInd_join_group (fun () m11 =>
                  ∃ tbs1 : List UInt8,
                    tbs1.length ≤ tbs0.length ∧ tbsVerSkipStep tbs0 = some tbs1 ∧
                    x509NullReserved ro m11 ∧
                    (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
                            len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆
                      region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆ region pRoot 16 ⋆
                      region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m11 ∧
                    X509FrameBytesReadable ro m11 R
                      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1) ?_ ?_
              · rintro _ ⟨⟩ m11 ⟨tbs1, h1Le, hVerS, hNull11, hm11, hfb11⟩
                have hExtFrom1 : extractTbsNames certDer = tbsNamesTail tbs1 tbsEnd := by
                  unfold extractTbsNames tbsNamesTail; simp only [hD1', hD2', hD3', hD4']
                  change (match tbsVerSkipStep tbs0 with | none => none | some _ => _) = _
                  rw [hVerS]; rfl
                refine wpRoInd_tbs_names_inner hDer hInt hName hpTbsNe hi0 hs0 hc0 hNull11 hCertNW
                  (by omega) (by omega)
                  (by fperm hm11 : (Eq _ ⋆ (region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆
                    region pRoot 16) ⋆ region outIssPtr 16 ⋆ region outSubjPtr 16 ⋆ R) m11)
                  hfb11
                  (fun m' hm' hN => hFail5 m' (by fperm hm') (by rw [hExtFrom1, hN]))
                  (fun res m' hS hm' => by
                    rw [hExtFrom1, hS] at hMatch
                    exact hUnw5 1#32 _ m' (by fperm hm') hMatch)
              · intro JVer hJVer
                refine wpRoInd_tbs_opt_ver_skip
                  (Rest := region pSb 16 ⋆ region pCs 16 ⋆ region pSa 16 ⋆ region pRoot 16 ⋆
                    region outIssPtr 16 ⋆ region outSubjPtr 16)
                  (F := R) hDer hpTbsNe hNull10 hc0 hCertNW (by omega) (by omega)
                  (by fperm hm10R) hfbTbs010
                  (fun m' hm' _ hN => hFail5 m' (by fperm hm') (by
                    unfold extractTbsNames; simp only [hD1', hD2', hD3', hD4']
                    change (match tbsVerSkipStep tbs0 with | none => none | some _ => _) = none
                    rw [hN]))
                  fun tbs1 m11 h1Le hm11 hdom11 hfb11 hVerS =>
                    hJVer () m11 ⟨tbs1, h1Le, hVerS, nullReserved_of_same_dom hdom11 hNull10,
                      by fperm hm11, hfb11⟩

#assert_std3 asym_extract_tbs_names_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
