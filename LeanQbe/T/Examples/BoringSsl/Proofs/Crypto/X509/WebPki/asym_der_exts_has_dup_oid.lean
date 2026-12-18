/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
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
# FrameCalc V2.9 WP Proof for `asym_der_exts_has_dup_oid`

Proves `asym_der_exts_has_dup_oid_wp` against `asymDerExtsHasDupOidSpec ro`:
unbounded in-place O(n) prefix scan checking whether a previously parsed X.509 v3 extension
carries an OID equal to `cur_oid`, calling `bssl_cbs_init`, `bssl_der_get_tlv`, and
`bssl_ct_memeq`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem derExtsPrefixHasDupOidAux_fuel :
    ∀ f1 f2 bs curOid, bs.length ≤ f1 → bs.length ≤ f2 →
      derExtsPrefixHasDupOidAux f1 bs curOid = derExtsPrefixHasDupOidAux f2 bs curOid
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, [], _, _, _ => rfl
  | _ + 1, 0, [], _, _, _ => rfl
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, curOid, h1, h2 => by
    unfold derExtsPrefixHasDupOidAux
    by_cases hemp : bs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hD : derGetTlv24 bs 0x30 with
      | none => rfl
      | some p =>
        rcases p with ⟨pext, rest⟩; dsimp only
        have hlt : rest.length < bs.length := by
          have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
        cases derGetTlv24 pext 0x06 with
        | none => rfl
        | some q =>
          rcases q with ⟨poid, _⟩; dsimp only
          by_cases heq : (poid == curOid) = true
          · simp [heq]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            exact derExtsPrefixHasDupOidAux_fuel f1 f2 rest curOid (by omega) (by omega)

private theorem sep_inter_ro_of_reg_ro {ro : RoState} {p : BitVec 64} {n : Nat}
    {m m' : Mem 64} {A : Mem 64 → Prop}
    (hA : ∀ ma, A ma → region p n ma)
    (hRegRo : ∀ ms, region p n ms → ms.inter ro.mem = ∅)
    (hm : (A ⋆ Eq m) m') (hd : m.inter ro.mem = ∅) : m'.inter ro.mem = ∅ := by
  obtain ⟨ma, mb, hu, _, hma, rfl⟩ := sep_iff.mp hm
  rw [← hu]
  exact mem_union_inter_empty (hRegRo ma (hA ma hma)) hd

/-- Canonical FrameCalc V2.9 WP proof for `asym_der_exts_has_dup_oid`. -/
public theorem asym_der_exts_has_dup_oid_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_cbs_init" bsslCbsInitSpec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, asymDerExtsHasDupOidSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_der_exts_has_dup_oid_body a m Q X := by
  rintro ⟨startPtr, prefixLen, curOidPtr, ⟨⟩⟩ m Q X hspec
  obtain ⟨hNull0, curCbs, Rcur, pfxBs, curOidBs, hmCur, hpfxLen, hcurLen,
    hStartNe, hStartNW, hBrPfx, hBrCur, hQ⟩ := hspec
  unfold Func.wpRoInd asym_der_exts_has_dup_oid_body
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) (H := Eq m) rfl
    fun pPrev m1 hm1 hDisj1 hRegPrevRo hNull1 dPrev hdPrev => ?_
  obtain ⟨hNull1', hpPrevNe⟩ := hNull1 hNull0
  refine wpRoInd_call_cbs_init hInit (cbs_At_to_region hm1) fun m2 hm2 hdom2 => ?_
  have hNull2 := nullReserved_of_same_dom hdom2 hNull1'
  have hDisj2 : m.inter ro.mem = ∅ → m2.inter ro.mem = ∅ :=
    fun hd => mem_inter_ro_of_same_dom hdom2 (hDisj1 hd)
  have hfbPfx2 : WebPkiFrameBytesReadable ro m2 (Eq m) startPtr pfxBs :=
    fbr_of_br_eq hBrPfx hDisj2
  have hRetPrev : ∀ (rv : BitVec 32) mF, (region pPrev 16 ⋆ Eq m) mF →
      Q (rv, ()) m → dPrev (rv, ()) mF := fun rv mF hmF hq =>
    hdPrev (rv, ()) mF (Eq m) (by fperm hmF) fun m' hm' => hm' ▸ hq
  refine wpRoInd_loop_group (fun remL () mL =>
      ∃ (cPrev : CBS) (curBs : List UInt8),
        remL = curBs.length ∧ curBs.length = cPrev.len.toNat ∧
        (curBs ≠ [] → cPrev.data ≠ 0#64) ∧ cPrev.data.toNat + curBs.length < 2 ^ 64 ∧
        webPkiNullReserved ro mL ∧ (m.inter ro.mem = ∅ → mL.inter ro.mem = ∅) ∧
        (Eq (cPrev.At pPrev) ⋆ Eq m) mL ∧
        WebPkiFrameBytesReadable ro mL (Eq m) cPrev.data curBs ∧
        derExtsPrefixHasDupOidAux curBs.length curBs curOidBs =
          derExtsPrefixHasDupOid pfxBs curOidBs) ?_ fun J hJ =>
    hJ pfxBs.length () m2 ⟨{ data := startPtr, len := prefixLen }, pfxBs, rfl, hpfxLen,
      hStartNe, hStartNW, hNull2, hDisj2, hm2, hfbPfx2, rfl⟩
  intro J n ⟨⟩ mL ih ⟨cPrev, curBs, hRem, hcurBsLen, hDataNe, hNW, hNullL, hDisjL,
    hmL, hfbL, hInv⟩
  subst hRem
  dsimp only [Blocks.get]
  refine ⟨cPrev.len, load_cbs_len_ro (p := pPrev) hmL, ?_⟩
  cases curBs with
  | nil =>
    have hl0 : cPrev.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hcurBsLen]; rfl)
    have hgt : (0#64 : BitVec 64).ult cPrev.len = false := by rw [hl0]; rfl
    refine ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ => ?_⟩
    have hRes : derExtsPrefixHasDupOid pfxBs curOidBs = false := by rw [← hInv]; rfl
    exact hRetPrev 0#32 mL (cbs_At_to_region hmL) (by simpa [hRes] using hQ)
  | cons b0 rest0 =>
    have hgt : (0#64 : BitVec 64).ult cPrev.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      rw [← hcurBsLen]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hDataNe' : cPrev.data ≠ 0#64 := hDataNe (List.cons_ne_nil _ _)
    refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl
      fun pExt mA hmA hDisjA hNullA dExt hdExt => ?_
    obtain ⟨hNullA', hpExtNe⟩ := hNullA hNullL
    refine wpRoInd_sa_cbs_zero (H := Eq mA) rfl
      fun pOid mB hmB hDisjB hNullB dOid hdOid => ?_
    obtain ⟨hNullB', hpOidNe⟩ := hNullB hNullA'
    have hmBS : (Eq (cPrev.At pPrev) ⋆ region pExt 16 ⋆ region pOid 16 ⋆ Eq m) mB := by
      have h1 := sep_subst_eq_l (by fperm hmA) hmL
      have h2 := sep_subst_eq_l (by fperm hmB) h1; fperm h2
    have hDisjB' : m.inter ro.mem = ∅ → mB.inter ro.mem = ∅ :=
      fun hd => hDisjB (hDisjA (hDisjL hd))
    have hfbB : WebPkiFrameBytesReadable ro mB (Eq m) cPrev.data (b0 :: rest0) :=
      frameBytesReadable_ro_inter hfbL (fun hd => hDisjB (hDisjA hd))
    have hRetDup : ∀ mF,
        (region pOid 16 ⋆ region pExt 16 ⋆ region pPrev 16 ⋆ Eq m) mF →
        derExtsPrefixHasDupOid pfxBs curOidBs = true →
        dOid (1000#32, 1#32, ()) mF := fun mF hmF hTrue =>
      hdOid (1000#32, 1#32, ()) mF (region pExt 16 ⋆ region pPrev 16 ⋆ Eq m) (by fperm hmF)
        fun m1' hm1' =>
          ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide), fun _ =>
            hdExt (1000#32, 1#32, ()) m1' (region pPrev 16 ⋆ Eq m) (by fperm hm1')
              fun m2' hm2' =>
                ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide), fun _ =>
                  hRetPrev 1#32 m2' hm2' (by simpa [hTrue] using hQ)⟩⟩
    refine wpRoInd_call_der24_u32_jnz hDer hpPrevNe hpExtNe hDataNe' hcurBsLen
      (by fperm hmBS)
      (frameBytesReadable_weaken_R hfbB fun _ hmr => ⟨region pOid 16, by fperm hmr⟩) ?_ ?_
    · intro hNone
      have hT : derExtsPrefixHasDupOid pfxBs curOidBs = true := by
        have h30 : derGetTlv24 (b0 :: rest0) 0x30 = none := hNone
        rw [← hInv]; simp [derExtsPrefixHasDupOidAux, h30]
      exact hRetDup mB (by have r := cbs_At_to_region (p := pPrev) (by fperm hmBS); fperm r) hT
    · intro pext rest mC hD30 hhdr30 hsum30 _ _ hmC hdomC _ _
      let hdr30 := (b0 :: rest0).length - (pext.length + rest.length)
      let cPrev' : CBS :=
        { data := cPrev.data + BitVec.ofNat 64 hdr30 + BitVec.ofNat 64 pext.length
          len := BitVec.ofNat 64 rest.length }
      let cExt : CBS :=
        { data := cPrev.data + BitVec.ofNat 64 hdr30, len := BitVec.ofNat 64 pext.length }
      have hD30' : derGetTlv24 (b0 :: rest0) 0x30 = some (pext, rest) := hD30
      have hExtLen : pext.length = cExt.len.toNat := by
        simp [cExt, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := cPrev.len.isLt; omega : pext.length < 2 ^ 64)]
      have hRestLen : rest.length = cPrev'.len.toNat := by
        simp [cPrev', BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := cPrev.len.isLt; omega : rest.length < 2 ^ 64)]
      have hExtNe := ptr_add_ne_zero hDataNe' hNW (off := hdr30) (by omega)
      have hExtNW := ptr_add_no_wrap hNW (off := hdr30) (sub := pext.length) (by omega)
      have hPrev'Data : cPrev'.data = cPrev.data + BitVec.ofNat 64 (hdr30 + pext.length) := by
        simp only [cPrev', BitVec.ofNat_add, BitVec.add_assoc]
      have hfbCM := frameBytesReadable_ro_inter hfbB (mem_inter_ro_of_same_dom hdomC)
      have hfbExtM : WebPkiFrameBytesReadable ro mC (Eq m) cExt.data pext := by
        have h := frameBytesReadable_slice hfbCM (off := hdr30) (len := pext.length)
          (by omega) (hcurBsLen ▸ Nat.le_of_lt cPrev.len.isLt)
        exact (derGetTlv24_some_slice hD30).2.2.1.symm ▸ h
      have hfbRestM : WebPkiFrameBytesReadable ro mC (Eq m) cPrev'.data rest := by
        have h := frameBytesReadable_slice hfbCM (off := hdr30 + pext.length) (len := rest.length)
          (by omega) (hcurBsLen ▸ Nat.le_of_lt cPrev.len.isLt)
        rw [← hPrev'Data, List.take_of_length_le (by simp [List.length_drop, hdr30]; omega)] at h
        exact (derGetTlv24_some_slice hD30).2.2.2.symm ▸ h
      refine wpRoInd_call_der24_u32_jnz hDer hpExtNe hpOidNe hExtNe hExtLen
        (by fperm hmC)
        (frameBytesReadable_weaken_R hfbExtM fun _ hmr => ⟨Eq (cPrev'.At pPrev), by fperm hmr⟩)
        ?_ ?_
      · intro hNone
        have hT : derExtsPrefixHasDupOid pfxBs curOidBs = true := by
          have h06 : derGetTlv24 pext 0x06 = none := hNone
          rw [← hInv]; simp [derExtsPrefixHasDupOidAux, hD30', h06]
        refine hRetDup mC ?_ hT
        have r1 := cbs_At_to_region (p := pExt) (by fperm hmC)
        have r2 := cbs_At_to_region (p := pPrev) (by fperm r1); fperm r2
      · intro poid pextRem mD hD06 hhdr06 hsum06 _ _ hmD hdomD _ _
        let hdr06 := pext.length - (poid.length + pextRem.length)
        let cOid : CBS :=
          { data := cExt.data + BitVec.ofNat 64 hdr06, len := BitVec.ofNat 64 poid.length }
        have hD06' : derGetTlv24 pext 0x06 = some (poid, pextRem) := hD06
        have hOidLen : poid.length = cOid.len.toNat := by
          simp [cOid, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := cPrev.len.isLt; omega : poid.length < 2 ^ 64)]
        have hDisjD : m.inter ro.mem = ∅ → mD.inter ro.mem = ∅ :=
          fun hd => mem_inter_ro_of_same_dom hdomD (mem_inter_ro_of_same_dom hdomC (hDisjB' hd))
        have hmDCur : (Eq (curCbs.At curOidPtr) ⋆
            (Rcur ⋆ Eq (cOid.At pOid) ⋆ region pExt 16 ⋆ Eq (cPrev'.At pPrev))) mD := by
          have r1 := cbs_At_to_region (p := pExt) (by fperm hmD)
          have h1 := sep_subst_eq_l (by fperm r1 : (Eq m ⋆ _) mD) hmCur; fperm h1
        have hCont : poid ≠ curOidBs → dOid (0#32, 0#32, ()) mD := fun hNeOid => by
          have hmDCont : ((region pExt 16 ⋆ Eq (cPrev'.At pPrev) ⋆ Eq m) ⋆
              region pOid 16) mD := by
            have r1 := cbs_At_to_region (p := pOid) (by fperm hmD)
            have r2 := cbs_At_to_region (p := pExt) (by fperm r1); fperm r2
          refine hdOid (0#32, 0#32, ()) mD _ hmDCont fun m1' hm1' =>
            ⟨fun _ => hdExt (0#32, 0#32, ()) m1' (Eq (cPrev'.At pPrev) ⋆ Eq m) (by fperm hm1')
              fun m2' hm2' =>
                ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩,
             fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
          have hDisj2' : m.inter ro.mem = ∅ → m2'.inter ro.mem = ∅ :=
            sep_inter_ro_of_reg_ro (fun _ h => cbs_At_is_region _ _ h) hRegPrevRo hm2'
          have hNull2' : webPkiNullReserved ro m2' :=
            nullReserved_of_sep_eq hNull0 (by fperm hm2' : (Eq m ⋆ _) m2')
          have hfbRest2' : WebPkiFrameBytesReadable ro m2' (Eq m) cPrev'.data rest :=
            frameBytesReadable_ro_inter hfbRestM fun hdC =>
              hDisj2' (mem_inter_ro_of_sub (fun k hk =>
                (hdomC k).mp (mem_of_sep_eq_l
                  (by fperm hmBS : (Eq m ⋆ (Eq (cPrev.At pPrev) ⋆ region pExt 16 ⋆
                    region pOid 16)) mB) hk)) hdC)
          have hInv' : derExtsPrefixHasDupOidAux rest.length rest curOidBs =
              derExtsPrefixHasDupOid pfxBs curOidBs := by
            have hRestLt : rest.length < (b0 :: rest0).length := by omega
            have hFuel := derExtsPrefixHasDupOidAux_fuel rest0.length rest.length rest curOidBs
              (by simp at hRestLt; omega) (Nat.le_refl _)
            rw [← hInv]; simp only [derExtsPrefixHasDupOidAux, List.length_cons,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hD30', hD06',
              beq_eq_false_iff_ne.mpr hNeOid]
            exact hFuel.symm
          exact ih rest.length () m2' (by omega)
            ⟨cPrev', rest, rfl, hRestLen,
              fun _ => hPrev'Data ▸ ptr_add_ne_zero hDataNe' hNW (by omega),
              by rw [hPrev'Data]; exact ptr_add_no_wrap hNW (by omega),
              hNull2', hDisj2', hm2', hfbRest2', hInv'⟩
        refine ⟨cOid.len, load_cbs_len_ro (p := pOid) (by fperm hmD),
          curCbs.len, load_cbs_len_ro (p := curOidPtr) hmDCur, ?_⟩
        by_cases hLenEq : cOid.len = curCbs.len
        · have hEqT : (cOid.len == curCbs.len) = true := beq_iff_eq.mpr hLenEq
          refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
          have hfbDM := frameBytesReadable_ro_inter hfbExtM (mem_inter_ro_of_same_dom hdomD)
          have hfbOidD : WebPkiFrameBytesReadable ro mD (Eq m) cOid.data poid := by
            have h := frameBytesReadable_slice hfbDM (off := hdr06) (len := poid.length)
              (by omega) (hExtLen ▸ Nat.le_of_lt cExt.len.isLt)
            exact (derGetTlv24_some_slice hD06).2.2.1.symm ▸ h
          have hBrOidD : BytesReadable ro mD cOid.data poid :=
            bytesReadable_of_frame (by fperm hmD : (_ ⋆ Eq m) mD) hfbOidD
          have hBrCurD : BytesReadable ro mD curCbs.data curOidBs :=
            bytesReadable_of_frame (by fperm hmD : (_ ⋆ Eq m) mD) (fbr_of_br_eq hBrCur hDisjD)
          refine ⟨cOid.data, load_cbs_data_ro (p := pOid) (by fperm hmD),
            curCbs.data, load_cbs_data_ro (p := curOidPtr) hmDCur,
            cOid.len, load_cbs_len_ro (p := pOid) (by fperm hmD), ?_⟩
          refine wpRoInd_call_ct_memeq hEq hOidLen (hLenEq ▸ hcurLen) hBrOidD hBrCurD ?_
          by_cases hEqOid : poid = curOidBs
          · rw [ite_eq_left hEqOid]
            have hT : derExtsPrefixHasDupOid pfxBs curOidBs = true := by
              rw [← hInv]; simp [derExtsPrefixHasDupOidAux, hD30', hD06', hEqOid]
            refine ⟨fun _ => hRetDup mD ?_ hT, fun hf => absurd hf (by decide)⟩
            have r1 := cbs_At_to_region (p := pOid) (by fperm hmD)
            have r2 := cbs_At_to_region (p := pExt) (by fperm r1)
            have r3 := cbs_At_to_region (p := pPrev) (by fperm r2); fperm r3
          · rw [ite_eq_right hEqOid]
            exact ⟨fun ht => absurd ht (by decide), fun _ => hCont hEqOid⟩
        · have hEqF : (cOid.len == curCbs.len) = false := beq_eq_false_iff_ne.mpr hLenEq
          have hNeOid : poid ≠ curOidBs := fun heq => hLenEq (BitVec.eq_of_toNat_eq (by
            rw [← hOidLen, ← hcurLen, heq]))
          exact ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide), fun _ => hCont hNeOid⟩

#assert_std3 asym_der_exts_has_dup_oid_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
