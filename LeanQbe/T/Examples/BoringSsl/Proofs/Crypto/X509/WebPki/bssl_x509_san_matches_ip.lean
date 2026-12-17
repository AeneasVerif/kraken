/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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
# FrameCalc V2.9 WP Proof for `bssl_x509_san_matches_ip`

Proves `bssl_x509_san_matches_ip_wp` against `bsslX509SanMatchesIpSpec ro`:
constant-time IPv4 (4 B) / IPv6 (16 B) matching against validated DER `GeneralNames` SAN entries
(`tag == 0x87`, calling `bssl_der_get_tlv` and `bssl_ct_memeq`).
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem parseGeneralNamesAux_fuel :
    ∀ f1 f2 bs, bs.length ≤ f1 → bs.length ≤ f2 →
      parseGeneralNamesAux f1 bs = parseGeneralNamesAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | _ + 1, 0, [], _, _ => rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold parseGeneralNamesAux
    by_cases hemp : bs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hD : derGetTlv24 bs (bs.getD 0 0) with
      | none => rfl
      | some p =>
        rcases p with ⟨gn, rest⟩; dsimp only
        have hlt : rest.length < bs.length := by
          have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
        rw [parseGeneralNamesAux_fuel f1 f2 rest (by omega) (by omega)]

private theorem parseGeneralNamesAux_cons_inv {tag : UInt8} {rest0 : List UInt8}
    {sans : List GeneralName}
    (h : parseGeneralNamesAux (tag :: rest0).length (tag :: rest0) = some sans) :
    ∃ (gn rest : List UInt8) (it : GeneralName) (tl : List GeneralName),
      derGetTlv24 (tag :: rest0) tag = some (gn, rest) ∧
      sans = it :: tl ∧
      parseGeneralNamesAux rest.length rest = some tl ∧
      (tag = 0x87 → it = .ipAddress gn) ∧
      (tag ≠ 0x87 → ∀ octs, it ≠ .ipAddress octs) := by
  unfold parseGeneralNamesAux at h
  simp only [List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero] at h
  cases hD : derGetTlv24 (tag :: rest0) tag with
  | none => rw [hD] at h; cases h
  | some p =>
    rcases p with ⟨gn, rest⟩; rw [hD] at h; dsimp only at h
    have hlt : rest.length < (tag :: rest0).length := by
      have ⟨hh, hs, _, _⟩ := derGetTlv24_some_slice hD; omega
    have hFuel := parseGeneralNamesAux_fuel rest0.length rest.length rest
      (by simp at hlt; omega) (Nat.le_refl _)
    split at h
    · cases h
    · rename_i it hOpt
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨tl, htl, rfl⟩ := h
      refine ⟨gn, rest, it, tl, rfl, rfl, hFuel ▸ htl, ?_, ?_⟩
      · intro h87; subst h87
        simp only [show ((0x87 : UInt8) == 0xa0) = false from rfl,
          show ((0x87 : UInt8) == 0x81) = false from rfl,
          show ((0x87 : UInt8) == 0x82) = false from rfl,
          show ((0x87 : UInt8) == 0xa3) = false from rfl,
          show ((0x87 : UInt8) == 0xa4) = false from rfl,
          show ((0x87 : UInt8) == 0xa5) = false from rfl,
          show ((0x87 : UInt8) == 0x86) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hOpt
        split at hOpt
        · exact (Option.some.inj hOpt).symm
        · cases hOpt
      · intro hNe87 octs hEqIp
        subst hEqIp
        by_cases h1 : (tag == 0xa0) = true
        · simp [h1] at hOpt
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hOpt
          by_cases h2 : (tag == 0x81) = true
          · simp only [h2, ↓reduceIte] at hOpt; split at hOpt <;> cases hOpt
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hOpt
            by_cases h3 : (tag == 0x82) = true
            · simp only [h3, ↓reduceIte] at hOpt; split at hOpt <;> cases hOpt
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hOpt
              by_cases h4 : (tag == 0xa3) = true
              · simp [h4] at hOpt
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOpt
                by_cases h5 : (tag == 0xa4) = true
                · simp only [h5, ↓reduceIte] at hOpt
                  cases hDn : derGetTlv24 gn 0x30 with
                  | none => rw [hDn] at hOpt; cases hOpt
                  | some q =>
                    rcases q with ⟨dn, dr⟩; rw [hDn] at hOpt; cases dr with
                    | cons _ _ => cases hOpt
                    | nil => dsimp only at hOpt; split at hOpt <;> cases hOpt
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hOpt
                  by_cases h6 : (tag == 0xa5) = true
                  · simp [h6] at hOpt
                  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hOpt
                    by_cases h7 : (tag == 0x86) = true
                    · simp only [h7, ↓reduceIte] at hOpt; split at hOpt <;> cases hOpt
                    · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hOpt
                      rw [beq_eq_false_iff_ne.mpr hNe87] at hOpt
                      simp only [Bool.false_eq_true, ↓reduceIte] at hOpt
                      by_cases h8 : (tag == 0x88) = true
                      · simp only [h8, ↓reduceIte] at hOpt; split at hOpt <;> cases hOpt
                      · simp [h8] at hOpt

private theorem sep_inter_ro_of_reg_ro {ro : RoState} {p : BitVec 64} {n : Nat}
    {m m' : Mem 64} {A : Mem 64 → Prop}
    (hA : ∀ ma, A ma → region p n ma)
    (hRegRo : ∀ ms, region p n ms → ms.inter ro.mem = ∅)
    (hm : (A ⋆ Eq m) m') (hd : m.inter ro.mem = ∅) : m'.inter ro.mem = ∅ := by
  obtain ⟨ma, mb, hu, _, hma, rfl⟩ := sep_iff.mp hm
  rw [← hu]
  exact mem_union_inter_empty (hRegRo ma (hA ma hma)) hd

private theorem wpRoInd_sa_cbs_copy_ro {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {R : Mem 64 → Prop} {m : Mem 64}
    {srcPtr : BitVec 64} {cbs : CBS}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : (Eq (cbs.At srcPtr) ⋆ R) m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (Eq (cbs.At p) ⋆ Eq m) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (∀ ms, region p 16 ms → ms.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 16) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 16) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 16) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 16 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
          fun q => .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst)
            (.load i64 (Arg.var srcPtr) fun ldD =>
             .store (t := i64) (Arg.var ldD) (Arg.var p)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var srcPtr, Arg.imm 8#64, ()) } fun s1 =>
                .load i64 (Arg.var s1.fst) fun ldL =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 8#64, ()) } fun s2 =>
                .store (t := i64) (Arg.var ldL) (Arg.var s2.fst) (body p done))))) k) m := by
  refine wpRoInd_sa_cbs_init (dArg := Arg.imm 0#64) (lArg := Arg.imm 0#64) (H := Eq m) rfl
    fun p m1 hm1 hDisj1 hRegRo hNull1 done hdone => ?_
  have hm1S := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ _) m1) hm
  have hLdD : loadVal (roLoadMem ro.mem m1) i64 srcPtr = some cbs.data :=
    load_cbs_data_ro (p := srcPtr) (by fperm hm1S)
  refine ⟨cbs.data, hLdD, ?_⟩
  rw [cbs_At_eq_sep (p := p)] at hm1
  obtain ⟨hs1, hm2⟩ := store_cell64 cbs.data
    (by fperm hm1 : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) 0#64 ⋆ Eq m)) m1)
  refine ⟨hs1, ?_⟩
  have hm2S := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆ _) _) hm
  have hLdL : loadVal (roLoadMem ro.mem _) i64 (srcPtr + 8#64) = some cbs.len :=
    load_cbs_len_ro (p := srcPtr) (by fperm hm2S)
  refine ⟨cbs.len, hLdL, ?_⟩
  obtain ⟨hs2, hm3⟩ := store_cell64 cbs.len
    (by fperm hm2 : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p cbs.data ⋆ Eq m)) _)
  refine ⟨hs2, ?_⟩
  have hm3c : (Eq (cbs.At p) ⋆ Eq m)
      (storeMem (storeMem m1 i64 p cbs.data) i64 (p + 8#64) cbs.len) := by
    rw [cbs_At_eq_sep (p := p)]; fperm hm3
  exact hbody p _ hm3c
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj1 hd) hs1) hs2)
    hRegRo
    (fun hn => let ⟨hn1, hp⟩ := hNull1 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn1), hp⟩)
    done hdone

private def gnIpMatches (it : GeneralName) (ipBs : List UInt8) : Bool :=
  match it with | .ipAddress octs => octs == ipBs | _ => false

private theorem sanMatchesIp_cons_of_ipLen {it : GeneralName} {tl : List GeneralName}
    {ipBs : List UInt8} (hLen : ipBs.length = 4 ∨ ipBs.length = 16) :
    sanMatchesIp (it :: tl) ipBs = (gnIpMatches it ipBs || sanMatchesIp tl ipBs) := by
  have hOk : (ipBs.length == 4 || ipBs.length == 16) = true := by
    rcases hLen with h | h <;> simp [h]
  simp only [sanMatchesIp, hOk, Bool.true_and, List.any_cons]; rfl

/-- Canonical FrameCalc V2.9 WP proof for `bssl_x509_san_matches_ip`. -/
public theorem bssl_x509_san_matches_ip_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, bsslX509SanMatchesIpSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_san_matches_ip_body a m Q X := by
  rintro ⟨sanPtr, ipPtr, ipLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_x509_san_matches_ip_body
  dsimp only [bsslX509SanMatchesIpSpec] at hspec
  by_cases hs0 : sanPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inl rfl)] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hs0 ?_
  by_cases hi0 : ipPtr = 0#64
  · subst hi0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hi0 ?_
  refine wpRoInd_join_group (fun () mJ =>
      mJ = m ∧ (ipLen = 4#64 ∨ ipLen = 16#64)) ?_ ?_
  · rintro _ ⟨⟩ mJ ⟨hmJ, hIpLen⟩; subst mJ
    have hCondF : ¬(sanPtr = 0#64 ∨ ipPtr = 0#64 ∨ (ipLen ≠ 4#64 ∧ ipLen ≠ 16#64)) := by
      rintro (h | h | ⟨h4, h16⟩)
      · exact hs0 h
      · exact hi0 h
      · rcases hIpLen with h | h; exact h4 h; exact h16 h
    rw [ite_eq_right hCondF] at hspec
    obtain ⟨hNull0, sanCbs, Rsan, sanBs, ipBs, sans, hmSan, hsanLen, hipLen,
      hSanNe, hSanNW, hBrSan, hBrIp, hParse0, hQ⟩ := hspec
    have hIpNat : ipBs.length = 4 ∨ ipBs.length = 16 := by
      rcases hIpLen with h4 | h16
      · left; rw [hipLen, h4]; rfl
      · right; rw [hipLen, h16]; rfl
    refine wpRoInd_sa_cbs_copy_ro hmSan fun pSeq m1 hm1 hDisj1 hRegSeqRo hNull1 dSeq hdSeq => ?_
    obtain ⟨hNull1', hpSeqNe⟩ := hNull1 hNull0
    have hfbSan1 : WebPkiFrameBytesReadable ro m1 (Eq m) sanCbs.data sanBs :=
      fbr_of_br_eq hBrSan hDisj1
    have hRetSeq : ∀ (rv : BitVec 32) mF, (region pSeq 16 ⋆ Eq m) mF →
        Q (rv, ()) m → dSeq (rv, ()) mF := fun rv mF hmF hq =>
      hdSeq (rv, ()) mF (Eq m) (by fperm hmF) fun m' hm' => hm' ▸ hq
    refine wpRoInd_loop_group (fun remL () mL =>
        ∃ (cSeq : CBS) (curBs : List UInt8) (curSans : List GeneralName),
          remL = curBs.length ∧ curBs.length = cSeq.len.toNat ∧
          (curBs ≠ [] → cSeq.data ≠ 0#64) ∧ cSeq.data.toNat + curBs.length < 2 ^ 64 ∧
          webPkiNullReserved ro mL ∧ (m.inter ro.mem = ∅ → mL.inter ro.mem = ∅) ∧
          (Eq (cSeq.At pSeq) ⋆ Eq m) mL ∧
          WebPkiFrameBytesReadable ro mL (Eq m) cSeq.data curBs ∧
          parseGeneralNamesAux curBs.length curBs = some curSans ∧
          sanMatchesIp curSans ipBs = sanMatchesIp sans ipBs) ?_ fun J hJ =>
      hJ sanBs.length () m1 ⟨sanCbs, sanBs, sans, rfl, hsanLen, hSanNe, hSanNW,
        hNull1', hDisj1, hm1, hfbSan1, hParse0, rfl⟩
    intro J n ⟨⟩ mL ih ⟨cSeq, curBs, curSans, hRem, hcurLen, hDataNe, hNW, hNullL, hDisjL,
      hmL, hfbL, hParse, hInv⟩
    subst hRem
    dsimp only [Blocks.get]
    refine ⟨cSeq.len, load_cbs_len_ro (p := pSeq) hmL, ?_⟩
    cases curBs with
    | nil =>
      have hl0 : cSeq.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hcurLen]; rfl)
      have hgt : (0#64 : BitVec 64).ult cSeq.len = false := by rw [hl0]; rfl
      refine ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ => ?_⟩
      simp only [List.length_nil, parseGeneralNamesAux, Option.some.injEq] at hParse
      subst hParse
      have hF : sanMatchesIp sans ipBs = false := by rw [← hInv]; simp [sanMatchesIp]
      exact hRetSeq 0#32 mL (cbs_At_to_region hmL) (by simpa [hF] using hQ)
    | cons tag rest0 =>
      have hgt : (0#64 : BitVec 64).ult cSeq.len = true := by
        simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
        rw [← hcurLen]; simp
      refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
      have hDataNe' : cSeq.data ≠ 0#64 := hDataNe (List.cons_ne_nil _ _)
      have hBrCur : BytesReadable ro mL cSeq.data (tag :: rest0) :=
        bytesReadable_of_frame (by fperm hmL : (_ ⋆ Eq m) mL) hfbL
      have hLd0 := load_byte_of_bytesReadable hBrCur (i := 0) (by simp) (hcurLen ▸ cSeq.len.isLt)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
      refine ⟨cSeq.data, load_cbs_data_ro (p := pSeq) hmL, tag.toBitVec, by
        dsimp only [Arg.val, lift2, i64]
        rw [show BitVec.signExtend 64 0 = 0#64 by decide, BitVec.add_zero]; exact hLd0, ?_⟩
      obtain ⟨gnExp, restExp, it, tl, hDExp, rfl, hParseTl, hIsIp, hNotIp⟩ :=
        parseGeneralNamesAux_cons_inv hParse
      refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl fun pGn mA hmA hDisjA hNullA dGn hdGn => ?_
      obtain ⟨hNullA', hpGnNe⟩ := hNullA hNullL
      have hmAS : (Eq (cSeq.At pSeq) ⋆ region pGn 16 ⋆ Eq m) mA := by
        have h1 := sep_subst_eq_l (by fperm hmA) hmL; fperm h1
      have hfbA : WebPkiFrameBytesReadable ro mA (Eq m) cSeq.data (tag :: rest0) :=
        frameBytesReadable_ro_inter hfbL hDisjA
      refine wpRoInd_call_der24_get_tlv hDer hpSeqNe hpGnNe hDataNe' hcurLen
        (by fperm hmAS) hfbA ?_ ?_
      · intro hNone
        dsimp only [Arg.val] at hNone
        rw [show UInt8.ofBitVec tag.toBitVec = tag from rfl, hDExp] at hNone
        cases hNone
      · intro gn rest mB hD hhdr hsum _ _ hmB hdomB hfbRem hfbGn
        dsimp only [Arg.val] at hD
        rw [show UInt8.ofBitVec tag.toBitVec = tag from rfl, hDExp] at hD
        simp only [Option.some.injEq, Prod.mk.injEq] at hD
        rcases hD with ⟨hGnEq, hRestEq⟩; subst gnExp; subst restExp
        refine wpRoInd_jnz_ne0_1 ?_
        let hdr := (tag :: rest0).length - (gn.length + rest.length)
        let cSeq' : CBS :=
          { data := cSeq.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 gn.length
            len := BitVec.ofNat 64 rest.length }
        let cGn : CBS :=
          { data := cSeq.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 gn.length }
        have hGnLen : gn.length = cGn.len.toNat := by
          simp [cGn, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := cSeq.len.isLt; omega : gn.length < 2 ^ 64)]
        have hRestLen : rest.length = cSeq'.len.toNat := by
          simp [cSeq', BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := cSeq.len.isLt; omega : rest.length < 2 ^ 64)]
        have hSeq'Data : cSeq'.data = cSeq.data + BitVec.ofNat 64 (hdr + gn.length) := by
          simp only [cSeq', BitVec.ofNat_add, BitVec.add_assoc]
        have hDisjB : m.inter ro.mem = ∅ → mB.inter ro.mem = ∅ :=
          fun hd => mem_inter_ro_of_same_dom hdomB (hDisjA (hDisjL hd))
        have hCont : gnIpMatches it ipBs = false →
            dGn (0#32, 0#32, ()) mB := fun hNoMatch => by
          have hmBPop : ((Eq (cSeq'.At pSeq) ⋆ Eq m) ⋆ region pGn 16) mB := by
            have r := cbs_At_to_region (p := pGn) (by fperm hmB); fperm r
          refine hdGn (0#32, 0#32, ()) mB _ hmBPop fun m' hm' =>
            ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
          have hDisj' : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
            sep_inter_ro_of_reg_ro (fun _ h => cbs_At_is_region _ _ h) hRegSeqRo hm'
          have hNull' : webPkiNullReserved ro m' :=
            nullReserved_of_sep_eq hNull0 (by fperm hm' : (Eq m ⋆ _) m')
          have hfbRest' : WebPkiFrameBytesReadable ro m' (Eq m) cSeq'.data rest :=
            frameBytesReadable_ro_inter hfbRem fun hdB =>
              hDisj' (mem_inter_ro_of_sub (fun k hk =>
                (hdomB k).mp (mem_of_sep_eq_l
                  (by fperm hmAS : (Eq m ⋆ (Eq (cSeq.At pSeq) ⋆ region pGn 16)) mA) hk)) hdB)
          have hInv' : sanMatchesIp tl ipBs = sanMatchesIp sans ipBs := by
            rw [← hInv, sanMatchesIp_cons_of_ipLen hIpNat, hNoMatch, Bool.false_or]
          exact ih rest.length () m' (by omega)
            ⟨cSeq', rest, tl, rfl, hRestLen,
              fun _ => hSeq'Data ▸ ptr_add_ne_zero hDataNe' hNW (by omega),
              by rw [hSeq'Data]; exact ptr_add_no_wrap hNW (by omega),
              hNull', hDisj', hm', hfbRest', hParseTl, hInv'⟩
        by_cases hTag87 : tag = 0x87
        · have hEq135 : (BitVec.setWidth 32 tag.toBitVec == 135#32) = true := by rw [hTag87]; rfl
          refine ⟨fun _ => ?_, fun hf => absurd (hEq135.symm.trans hf) (by decide)⟩
          have hItIp : it = .ipAddress gn := hIsIp hTag87
          refine ⟨cGn.len, load_cbs_len_ro (p := pGn) (by fperm hmB), ?_⟩
          by_cases hLenEq : cGn.len = ipLen
          · have hEqL : (cGn.len == ipLen) = true := beq_iff_eq.mpr hLenEq
            refine ⟨fun _ => ?_, fun hf => absurd (hEqL.symm.trans hf) (by decide)⟩
            have hBrGnB : BytesReadable ro mB cGn.data gn :=
              bytesReadable_of_frame (by fperm hmB : (_ ⋆ Eq m) mB) hfbGn
            have hBrIpB : BytesReadable ro mB ipPtr ipBs :=
              bytesReadable_of_frame (by fperm hmB : (_ ⋆ Eq m) mB) (fbr_of_br_eq hBrIp hDisjB)
            refine ⟨cGn.data, load_cbs_data_ro (p := pGn) (by fperm hmB), ?_⟩
            refine wpRoInd_call_ct_memeq hEq (hLenEq ▸ hGnLen) hipLen hBrGnB hBrIpB ?_
            by_cases hEqIp : gn = ipBs
            · rw [ite_eq_left hEqIp]
              have hT : sanMatchesIp sans ipBs = true := by
                rw [← hInv, sanMatchesIp_cons_of_ipLen hIpNat, hItIp, hEqIp]
                simp [gnIpMatches]
              refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
              have hmBEnd : ((region pSeq 16 ⋆ Eq m) ⋆ region pGn 16) mB := by
                have r1 := cbs_At_to_region (p := pGn) (by fperm hmB)
                have r2 := cbs_At_to_region (p := pSeq) (by fperm r1); fperm r2
              exact hdGn (1000#32, 1#32, ()) mB _ hmBEnd fun m' hm' =>
                ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                 fun _ => hRetSeq 1#32 m' hm' (by simpa [hT] using hQ)⟩
            · rw [ite_eq_right hEqIp]
              refine ⟨fun ht => absurd ht (by decide), fun _ => hCont ?_⟩
              rw [hItIp]; exact beq_eq_false_iff_ne.mpr hEqIp
          · have hNeL : (cGn.len == ipLen) = false := beq_eq_false_iff_ne.mpr hLenEq
            have hNeIp : gn ≠ ipBs := fun heq => hLenEq (BitVec.eq_of_toNat_eq (by
              rw [← hGnLen, ← hipLen, heq]))
            refine ⟨fun ht => absurd (hNeL.symm.trans ht) (by decide), fun _ => hCont ?_⟩
            rw [hItIp]; exact beq_eq_false_iff_ne.mpr hNeIp
        · have hNe135 : (BitVec.setWidth 32 tag.toBitVec == 135#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            exact hTag87 ((bv8_zext32_eq_iff tag 0x87).mp heq)
          refine ⟨fun ht => absurd (hNe135.symm.trans ht) (by decide), fun _ => hCont ?_⟩
          cases hItC : it with
          | ipAddress octs => exact absurd hItC (hNotIp hTag87 octs)
          | otherName _ | rfc822Name _ | dnsName _ | x400Address _ | directoryName _
          | ediPartyName _ | uri _ | registeredId _ => rfl
  · intro J hJ
    by_cases h4 : ipLen = 4#64
    · have hNe4 : (ipLen != 4#64) = false := by rw [h4]; rfl
      exact ⟨fun ht => absurd (hNe4.symm.trans ht) (by decide),
        fun _ => hJ () m ⟨rfl, Or.inl h4⟩⟩
    · have hNe4 : (ipLen != 4#64) = true := bne_iff_ne.mpr h4
      refine ⟨fun _ => ?_, fun hf => absurd (hNe4.symm.trans hf) (by decide)⟩
      by_cases h16 : ipLen = 16#64
      · have hNe16 : (ipLen != 16#64) = false := by rw [h16]; rfl
        exact ⟨fun ht => absurd (hNe16.symm.trans ht) (by decide),
          fun _ => hJ () m ⟨rfl, Or.inr h16⟩⟩
      · have hNe16 : (ipLen != 16#64) = true := bne_iff_ne.mpr h16
        rw [ite_eq_left (Or.inr (Or.inr ⟨h4, h16⟩))] at hspec
        exact ⟨fun _ => hspec, fun hf => absurd (hNe16.symm.trans hf) (by decide)⟩

#assert_std3 bssl_x509_san_matches_ip_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
