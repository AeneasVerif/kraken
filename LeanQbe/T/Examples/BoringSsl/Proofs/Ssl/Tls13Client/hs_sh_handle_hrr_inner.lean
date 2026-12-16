/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_sh_handle_hrr_inner`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1,
    lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem hrr_bt1_props {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {cipher : BitVec 16} {c : Tls13Cipher}
    {msg : List UInt8}
    (htr0 : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)))
    (hcip : cipherIdToCipher? cipher = some c)
    (herrF : bt.err = false) (hmdOk : bt.md?.isSome = true → cid? = some c)
    (hbuf0 : bt.md?.isSome = true → hs.transcript.buffer = 0#64 ∨ bt.buffer.length = 0) :
    let bt1 := if bt.md?.isSome then bt else (bt.initHash (UInt16.ofBitVec cipher)).2
    let bt2 := bt1.updateForHrr.2
    let bt3 := (bt2.update msg).2
    bt1.err = false ∧ bt1.md? = some c.hash ∧
    (hs.transcript.buffer = 0#64 ∨ bt1.buffer.length = 0) ∧
    bt2.err = false ∧ bt2.md? = some c.hash ∧ bt3.md? = some c.hash := by
  intro bt1 bt2 bt3
  have h1e : bt1.err = false := by
    dsimp only [bt1]; split
    · exact herrF
    · unfold BufferedTranscript.initHash
      rw [show (bt.err || bt.md?.isSome) = false by simp [herrF, ‹_›],
        show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]
      exact herrF
  have h1m : bt1.md? = some c.hash := by
    dsimp only [bt1]; split
    · rename_i hs'; have hcid := hmdOk hs'
      cases hmd : bt.md? with
      | none => simp [hmd] at hs'
      | some h =>
        unfold TranscriptStructMem at htr0; rw [hmd] at htr0
        obtain ⟨c0, _, hc0, hch, _, _, _⟩ := htr0.2.2
        rw [hcid] at hc0; cases hc0; rw [hch]
    · unfold BufferedTranscript.initHash
      rw [show (bt.err || bt.md?.isSome) = false by simp [herrF, ‹_›],
        show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]; rfl
  have h1b : hs.transcript.buffer = 0#64 ∨ bt1.buffer.length = 0 := by
    dsimp only [bt1]; split
    · exact hbuf0 ‹_›
    · right; unfold BufferedTranscript.initHash
      rw [show (bt.err || bt.md?.isSome) = false by simp [herrF, ‹_›],
        show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]; rfl
  have h2e : bt2.err = false := by
    unfold bt2 BufferedTranscript.updateForHrr; rw [h1e, h1m]; rfl
  have h2m : bt2.md? = some c.hash := by
    unfold bt2 BufferedTranscript.updateForHrr; rw [h1e, h1m]; rfl
  have h3m : bt3.md? = some c.hash := by
    unfold bt3 BufferedTranscript.update; rw [h2e, h2m]; rfl
  exact ⟨h1e, h1m, h1b, h2e, h2m, h3m⟩

private theorem hrr_fb_to_tr {ro : RoState} {hsPtr inPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {msg : List UInt8} {R trBufZero : Mem 64 → Prop} {m m4 : Mem 64}
    (hfb : TrFrameBytesReadable ro m R inPtr msg) :
    TrFrameBytesReadable ro m4 (hsFieldFrame hs hsPtr 48 248 (trBufZero ⋆ R)) inPtr msg := by
  unfold hsFieldFrame
  exact trFrameBytesReadable_extend_sep (trFrameBytesReadable_extend_sep (m' := m) hfb)

/-- `hs_sh_handle_hrr_inner(hs, cipher, group, ks_len, in, in_len)` enforces single-HRR (`-10`),
extracts optional HRR cookie & validates group/cookie policy (`-47`), runs
`init_hash → update_for_hrr → update`, and advances `state := 2, wait := 3, hrr_received := 1`. -/
public theorem hs_sh_handle_hrr_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCk : Γ.Has "hs_extract_hrr_cookie" (hsExtractHrrCookieSpec ro))
    (hTrInit : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hTrHrr : Γ.Has "bssl_transcript_update_for_hrr" (bsslTranscriptUpdateForHrrSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ xs m Q X, hsShHandleHrrInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_sh_handle_hrr_inner_body xs m Q X := by
  rintro ⟨hsPtr, cipher, group, ksLen, inPtr, inLen, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h42, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_sh_handle_hrr_inner_body
  dsimp only
  obtain ⟨htr0, R1, hm_hs, hrepack, hfb1⟩ := hsWithTranscriptMem_to_hs hm
  by_cases h2nd : hs.state = 2#32 ∨ hs.hrr_received ≠ 0#8
  · rw [ite_eq_left h2nd] at hrest
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (change Q (-10#32, ()) m; exact hrest)
        | (exfalso; rcases h2nd with hst | hhrr
           · exact (show hs.state ≠ 2#32 → False from fun hn => hn hst) (by bv_omega)
           · exact hhrr (by bv_omega))
  · rw [ite_eq_right h2nd] at hrest
    rcases hrest with ⟨hwf, hrest⟩
    have hstNe2 : hs.state ≠ 2#32 := fun h => h2nd (Or.inl h)
    have hhrr0 : hs.hrr_received = 0#8 := Classical.byContradiction fun h => h2nd (Or.inr h)
    let hs0 := (hs.set_hrr_cookie_len 0#16).set_hrr_had_cookie 0#8
    sym =>
      fsteps_nogrp
      all_goals (try (tactic => exfalso; first
        | (apply hstNe2; bv_omega)
        | (apply (show hs.hrr_received ≠ 0#8 → False from fun hn => hn hhrr0); bv_omega)))
      ftactic =>
        obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm_hs
        clear hm_hs
        have hfb_rem : FrameBytesReadable ro m (Eq m_rem) inPtr msg :=
          frameBytesReadable_submap hRm hdisj
            (hfb1 inPtr msg (trFrameBytesReadable_to_frame hfb))
        cases hck : extractHrrCookiePure msg with
        | none =>
          rw [hck] at hrest
          refine wpRoInd_call_q hCk
            (fun r m1 => r.1 = 0#32 ∧ ∃ hs' : SSL_HANDSHAKE,
              hs' = { hs0 with hrr_cookie := hs'.hrr_cookie } ∧ (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m1)
            ?_ ?_
          · dsimp only [hsExtractHrrCookieSpec, vals, Arg.val]
            refine ⟨hs, msg, Eq m_rem, hml, h42, hwf, hm_eq, hfb_rem, ?_⟩
            rw [hck]; exact fun hs' m1 heq hm1 => ⟨rfl, hs', heq, hm1⟩
          · rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, hs', heq, hm1⟩
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | (change Q (-47#32, ()) m1
                   have htrEq : hs'.transcript = hs.transcript := by rw [heq]; rfl
                   exact hrest hs' m1 heq (hrepack hs' m1 htrEq (sep_eq_rem_elim hm1 hRm)))
                | (exfalso; bv_omega)
        | some ckOpt =>
          rw [hck] at hrest; dsimp only at hrest
          let hsCk : SSL_HANDSHAKE := match ckOpt with
            | none => hs0
            | some ck =>
              ((hs0.set_hrr_cookie (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
          refine wpRoInd_call_q hCk
            (fun r m1 => r.1 = 1#32 ∧ (Eq (hsCk.At hsPtr) ⋆ Eq m_rem) m1) ?_ ?_
          · dsimp only [hsExtractHrrCookieSpec, vals, Arg.val]
            refine ⟨hs, msg, Eq m_rem, hml, h42, hwf, hm_eq, hfb_rem, ?_⟩
            rw [hck]
            cases ckOpt with
            | none => exact fun m1 hm1 => ⟨rfl, hm1⟩
            | some ck => exact fun m1 hm1 => ⟨rfl, hm1⟩
          · rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, hm1⟩
            have hdisj1 : m1.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_eq hm1
            have htrCk : hsCk.transcript = hs.transcript := by cases ckOpt <;> rfl
            have hselCk : hsCk.selected_group = hs.selected_group := by cases ckOpt <;> rfl
            have hch1Ck : hsCk.ch1_sent = hs.ch1_sent := by cases ckOpt <;> rfl
            have hhadCk : hsCk.hrr_had_cookie = if ckOpt.isSome then 1#8 else 0#8 := by
              cases ckOpt <;> rfl
            let ch1Grp : BitVec 16 :=
              if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
            let policyBad : Bool :=
              if group == 0#16 then ckOpt.isNone
              else (ksLen != 0#64) ||
                (group != 0x001d#16 && group != 0x0017#16) ||
                (hs.ch1_sent != 0#8 && group == ch1Grp)
            let hsMeta1 : SSL_HANDSHAKE :=
              if group = 0#16 then hsCk.set_hrr_group group
              else (hsCk.set_hrr_group group).set_selected_group group
            let hsMeta : SSL_HANDSHAKE :=
              { hsCk with
                hrr_group := group
                selected_group := if group = 0#16 then hsCk.selected_group else group
                cipher_id := cipher
                hash_len := if cipher = 0x1302#16 then 48#8 else 32#8
                key_len := if cipher = 0x1301#16 then 16#8 else 32#8
                hrr_received := 1#8 }
            generalize hhsCkEq : hsCk = hsCkv at hm1
            have hselCkv : hsCkv.selected_group = hs.selected_group := by
              rw [← hhsCkEq]; exact hselCk
            have hch1Ckv : hsCkv.ch1_sent = hs.ch1_sent := by rw [← hhsCkEq]; exact hch1Ck
            have hhadCkv : hsCkv.hrr_had_cookie = if ckOpt.isSome then 1#8 else 0#8 := by
              rw [← hhsCkEq]; exact hhadCk
            sym =>
              fstep; fstep
              all_goals (try (tactic => exfalso; bv_omega))
              ftactic =>
                refine wpRoInd_group1 (ts := [])
                  (fun _ m2 => policyBad = false ∧ (Eq (hsMeta1.At hsPtr) ⋆ Eq m_rem) m2) ?_ ?_
                · intro J1 _
                  by_cases hpol : policyBad = true
                  · rw [ite_eq_left hpol] at hrest
                    have hQ47 : Q (-47#32, ()) m1 := by
                      have h := hrepack hsCk m1 htrCk (sep_eq_rem_elim (hhsCkEq.symm ▸ hm1) hRm)
                      cases ckOpt <;> exact hrest m1 h
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (change Q (-47#32, ()) m1; exact hQ47)
                        | (exfalso
                           dsimp only [policyBad] at hpol
                           by_cases hg0 : group = 0#16
                           · simp only [hg0, beq_self_eq_true, ↓reduceIte] at hpol
                             have hckN : ckOpt = none := by
                               cases ckOpt with | none => rfl | some _ => cases hpol
                             have hhad0 : hsCkv.hrr_had_cookie = 0#8 := by
                               rw [hhadCkv, hckN]; rfl
                             have hg0' : BitVec.setWidth 32 group = 0 := by rw [hg0]; rfl
                             have hh0' : BitVec.setWidth 32 hsCkv.hrr_had_cookie = 0 := by
                               rw [hhad0]; rfl
                             bv_omega
                           · simp only [beq_eq_false_iff_ne.mpr hg0, Bool.false_eq_true, ↓reduceIte,
                               Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
                               beq_iff_eq] at hpol
                             rcases hpol with (hksNe | ⟨hg29, hg23⟩) | ⟨hch1Ne, hgCh1⟩
                             · exact hksNe (by bv_omega)
                             · have : group = 0x001d#16 ∨ group = 0x0017#16 := by
                                 by_cases h1 : group = 0x001d#16
                                 · exact Or.inl h1
                                 · right; bv_omega
                               exact this.elim hg29 hg23
                             · have hch1' : hsCkv.ch1_sent ≠ 0#8 := by rwa [hch1Ckv]
                               dsimp only [ch1Grp] at hgCh1
                               by_cases hs0 : hs.selected_group = 0#16
                               · rw [ite_eq_right (fun h => h hs0)] at hgCh1
                                 have hsel0 : hsCkv.selected_group = 0#16 := by rw [hselCkv, hs0]
                                 bv_omega
                               · rw [ite_eq_left hs0] at hgCh1
                                 have hselEq : hsCkv.selected_group = group := by
                                   rw [hselCkv, ← hgCh1]
                                 bv_omega)
                  · have hpolF : policyBad = false := Bool.eq_false_iff.mpr hpol
                    have hpolD := hpolF
                    dsimp only [policyBad] at hpolD
                    by_cases hg0 : group = 0#16
                    · subst hg0
                      simp only [beq_self_eq_true, ↓reduceIte] at hpolD
                      have hckSome : ckOpt.isSome = true := by
                        cases ckOpt with | none => cases hpolD | some _ => rfl
                      have hhad1 : hsCkv.hrr_had_cookie = 1#8 := by rw [hhadCkv, hckSome]; rfl
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (refine ⟨hpolF, ?_⟩
                             dsimp only [hsMeta1]; rw [ite_eq_left rfl, hhsCkEq]; fperm)
                          | (exfalso; have : hsCkv.hrr_had_cookie = 1#8 := hhad1; bv_omega)
                    · simp only [beq_eq_false_iff_ne.mpr hg0, Bool.false_eq_true, ↓reduceIte,
                        Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
                        beq_eq_false_iff_ne] at hpolD
                      rcases hpolD with ⟨⟨hks0, hgrpOk⟩, hch1Ok⟩
                      have hgrp2923 : group = 0x001d#16 ∨ group = 0x0017#16 :=
                        hgrpOk.elim Or.inl Or.inr
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first
                          | (refine ⟨hpolF, ?_⟩
                             dsimp only [hsMeta1]; rw [ite_eq_right hg0, hhsCkEq]; fperm)
                          | (exfalso
                             first
                             | (apply hg0; bv_omega)
                             | (have : ksLen ≠ 0#64 := by bv_omega; exact this hks0)
                             | (rcases hgrp2923 with h | h <;>
                                (have : group ≠ _ := by bv_omega; exact this h))
                             | (rcases hch1Ok with hch0 | hneCh1
                                · have : hsCkv.ch1_sent = 0#8 := by rw [hch1Ckv, hch0]
                                  bv_omega
                                · dsimp only [ch1Grp] at hneCh1
                                  by_cases hs0 : hs.selected_group = 0#16
                                  · rw [ite_eq_right (fun h => h hs0)] at hneCh1
                                    have : hsCkv.selected_group = 0#16 := by rw [hselCkv, hs0]
                                    exact hneCh1 (by bv_omega)
                                  · rw [ite_eq_left hs0] at hneCh1
                                    have : hsCkv.selected_group = group := by bv_omega
                                    rw [hselCkv] at this; exact hneCh1 this.symm))
                · rintro _ ⟨⟩ m2 ⟨hpolF, hm2_1⟩
                  rw [ite_eq_right (show ¬ policyBad = true by rw [hpolF]; decide)] at hrest
                  generalize hhsM1Eq : hsMeta1 = hsM1v at hm2_1
                  sym =>
                    fstep; fstep
                    ftactic =>
                      refine capture_mem
                        (P := Eq ((hsM1v.set_cipher_id cipher).At hsPtr) ⋆ Eq m_rem)
                        (by fperm) fun m2a hm2a => ?_
                      let hlen8 : BitVec 8 := if cipher = 0x1302#16 then 48#8 else 32#8
                      refine wpRoInd_group1 (ts := [i32])
                        (fun hl m' => BitVec.setWidth 8 hl.1 = hlen8 ∧ m2a = m') ?_ ?_
                      · intro J2 _
                        sym =>
                          fsteps_nogrp
                          all_goals tactic =>
                            first
                            | (have h302 : cipher = 0x1302#16 := by bv_omega
                               exact ⟨by simp [hlen8, h302], rfl⟩)
                            | (have hn302 : cipher ≠ 0x1302#16 := by bv_omega
                               exact ⟨by simp [hlen8, hn302], rfl⟩)
                      · rintro _ ⟨hl32, ⟨⟩⟩ _ ⟨hhl8, rfl⟩
                        let hsM2 := (hsM1v.set_cipher_id cipher).set_hash_len hlen8
                        generalize hhsM1cEq : hsM1v.set_cipher_id cipher = hsM1cv at hm2a
                        sym =>
                          fstep; fstep; fstep
                          ftactic =>
                            refine capture_mem (P := Eq (hsM2.At hsPtr) ⋆ Eq m_rem)
                              (by dsimp only [hsM2]; rw [hhsM1cEq, ← hhl8]; fperm)
                              fun m2b hm2b => ?_
                            let klen8 : BitVec 8 := if cipher = 0x1301#16 then 16#8 else 32#8
                            refine wpRoInd_group1 (ts := [i32])
                              (fun kl m' => BitVec.setWidth 8 kl.1 = klen8 ∧ m2b = m') ?_ ?_
                            · intro J3 _
                              sym =>
                                fsteps_nogrp
                                all_goals tactic =>
                                  first
                                  | (have h301 : cipher = 0x1301#16 := by bv_omega
                                     exact ⟨by simp [klen8, h301], rfl⟩)
                                  | (have hn301 : cipher ≠ 0x1301#16 := by bv_omega
                                     exact ⟨by simp [klen8, hn301], rfl⟩)
                            · rintro _ ⟨kl32, ⟨⟩⟩ _ ⟨hkl8, rfl⟩
                              generalize hhsM2Eq : hsM2 = hsM2v at hm2b
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hsMetaEq : ((hsM2v.set_key_len
                                      (BitVec.setWidth 8 kl32)).set_hrr_received 1#8) = hsMeta := by
                                    rw [← hhsM2Eq]; dsimp only [hsM2]
                                    rw [← hhsM1Eq]; dsimp only [hsMeta1, hsMeta, hlen8, klen8]
                                    rw [hkl8]
                                    by_cases hg0 : group = 0#16
                                    · rw [ite_eq_left hg0, ite_eq_left hg0]; rfl
                                    · rw [ite_eq_right hg0, ite_eq_right hg0]; rfl
                                  refine capture_mem (P := Eq (hsMeta.At hsPtr) ⋆ Eq m_rem)
                                    (by rw [← hsMetaEq]; fperm) fun m2c hm2c => ?_
                                  have hdisj2 : m2c.inter ro.mem = ∅ :=
                                    hs_replace_disj_ro hdisj1 (hhsCkEq.symm ▸ hm1) hm2c
                                  have htrMeta : hsMeta.transcript = hs.transcript := htrCk
                                  have hm2_wt : (HsWithTranscriptMem ro hsPtr hsMeta bt cid? ⋆ R)
                                      m2c :=
                                    hrepack hsMeta m2c htrMeta (sep_eq_rem_elim hm2c hRm)
                                  have htrF := hsWithTranscriptMem_focus_tr hm2_wt
                                  have htrPtrNe : hsPtr + 48#64 ≠ 0#64 :=
                                    hsPtr_add_ne_zero hv (by decide)
                                  cases hcip : cipherIdToCipher? cipher with
                                  | none =>
                                    rw [hcip] at hrest
                                    have hQ80 : Q (-80#32, ()) m2c := by
                                      cases ckOpt <;> exact hrest m2c hm2_wt
                                    refine wpRoInd_call_m hTrInit ?_
                                    dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
                                    rw [show (48 : BitVec 64) = 48#64 from rfl,
                                      ite_eq_right htrPtrNe]
                                    refine ⟨bt, cid?, hsMeta.transcript.buffer, _, htrF, ?_⟩
                                    by_cases herr : bt.err = true
                                    · rw [ite_eq_left herr]
                                      exact wpRoInd_if_zero_ret80 (fun _ => hQ80)
                                        (fun h => absurd rfl h)
                                    · rw [ite_eq_right herr,
                                        show cipherFromId? (UInt16.ofBitVec cipher) = none
                                          from hcip]
                                      exact wpRoInd_if_zero_ret80 (fun _ => hQ80)
                                        (fun h => absurd rfl h)
                                  | some c =>
                                    rw [hcip] at hrest
                                    rcases hrest with ⟨hmdRo, hrest⟩
                                    have getMdPtr : bt.err = false →
                                        ∃ mdPtr, ro.addr (evpMdSym c.hash) = some mdPtr :=
                                      fun hne => by
                                        have hro := hmdRo hne
                                        cases hh : c.hash with
                                        | sha256 => obtain ⟨p, _, _, ha, _⟩ := hro.1; exact ⟨p, ha⟩
                                        | sha384 => obtain ⟨p, _, _, ha, _⟩ := hro.2; exact ⟨p, ha⟩
                                    by_cases hbadTr :
                                        bt.err = true ∨ (bt.md?.isSome = true ∧ cid? ≠ some c)
                                    · rw [ite_eq_left hbadTr] at hrest
                                      have hQ80 : Q (-80#32, ()) m2c := by
                                        cases ckOpt <;> exact hrest m2c hm2_wt
                                      refine wpRoInd_call_m hTrInit ?_
                                      dsimp only [bsslTranscriptInitHashSpec, vals, Arg.val]
                                      rw [show (48 : BitVec 64) = 48#64 from rfl,
                                        ite_eq_right htrPtrNe]
                                      refine ⟨bt, cid?, hsMeta.transcript.buffer, _, htrF, ?_⟩
                                      by_cases herr : bt.err = true
                                      · rw [ite_eq_left herr]
                                        exact wpRoInd_if_zero_ret80 (fun _ => hQ80)
                                          (fun h => absurd rfl h)
                                      · rw [ite_eq_right herr,
                                          show cipherFromId? (UInt16.ofBitVec cipher) = some c
                                            from hcip]
                                        obtain ⟨mdPtr, hmdAddr⟩ :=
                                          getMdPtr (Bool.eq_false_iff.mpr herr)
                                        refine ⟨mdPtr, hmdAddr, ?_⟩
                                        rw [ite_eq_left (hbadTr.resolve_left herr).1,
                                          ite_eq_right (hbadTr.resolve_left herr).2]
                                        exact wpRoInd_if_zero_ret80 (fun _ => hQ80)
                                          (fun h => absurd rfl h)
                                    · rw [ite_eq_right hbadTr] at hrest
                                      rcases hrest with ⟨_, hbuf0, hbufMax, hupdMax, hQok⟩
                                      have herrF : bt.err = false :=
                                        Bool.eq_false_iff.mpr fun h => hbadTr (Or.inl h)
                                      have hmdOk : bt.md?.isSome = true → cid? = some c :=
                                        fun hs' =>
                                          Classical.byContradiction fun hn =>
                                            hbadTr (Or.inr ⟨hs', hn⟩)
                                      obtain ⟨mdPtr, hmdAddr⟩ := getMdPtr herrF
                                      obtain ⟨hbt1_err, hbt1_md, hbt1_buf0, hbt2_err, hbt2_md,
                                          hbt3_md⟩ := hrr_bt1_props htr0 hcip herrF hmdOk hbuf0
                                      let bt1 := if bt.md?.isSome then bt
                                        else (bt.initHash (UInt16.ofBitVec cipher)).2
                                      let bt2 := bt1.updateForHrr.2
                                      let bt3 := (bt2.update msg).2
                                      let trBufZero : Mem 64 → Prop := match bt.md? with
                                        | none =>
                                          Eq ((List.replicate bt.buffer.length 0).At
                                            hsMeta.transcript.buffer) ⋆
                                          region (hsMeta.transcript.buffer +
                                            BitVec.ofNat 64 bt.buffer.length)
                                            (bt.bufferCap - bt.buffer.length)
                                        | some _ => emp
                                      refine wpRoInd_call_q hTrInit
                                        (fun r m3 => r.1 = 1#32 ∧ m3.inter ro.mem = ∅ ∧
                                          (TranscriptStructMem ro (hsPtr + 48#64) bt1 (some c)
                                            hsMeta.transcript.buffer ⋆
                                            hsFieldFrame hsMeta hsPtr 48 248 (trBufZero ⋆ R)) m3)
                                        (by dsimp only [vals, Arg.val]
                                            rw [show (48 : BitVec 64) = 48#64 from rfl]
                                            exact tr_init_hash_ok_spec hv hdisj2 hcip herrF hmdOk
                                              hmdAddr (fun _ => hbufMax) hm2_wt) ?_
                                      rintro ⟨_, ⟨⟩⟩ m3 ⟨rfl, hdisj3, hm3⟩
                                      refine wpRoInd_if_zero_ret80 (fun h => absurd h (by decide))
                                        (fun _ => ?_)
                                      obtain ⟨m3_rem, hm3_eq, hm3_R⟩ := sep_eq_rem_intro hm3
                                      step_ops
                                      refine wpRoInd_call_m hTrHrr ?_
                                      dsimp only [bsslTranscriptUpdateForHrrSpec, vals, Arg.val]
                                      rw [show (48 : BitVec 64) = 48#64 from rfl,
                                        ite_eq_right htrPtrNe]
                                      refine ⟨bt1, some c, hsMeta.transcript.buffer, Eq m3_rem,
                                        hm3_eq, ?_⟩
                                      rw [ite_eq_right (by
                                        dsimp only [bt1]; rw [hbt1_err, hbt1_md]; simp)]
                                      have hhasBufF : ¬ (hsMeta.transcript.buffer ≠ 0#64 ∧
                                          0 < bt1.buffer.length) := by
                                        rintro ⟨hbne, hpos⟩
                                        rw [htrMeta] at hbne
                                        dsimp only [bt1] at hpos
                                        rcases hbt1_buf0 with h0 | hl0
                                        · exact hbne h0
                                        · omega
                                      refine ⟨Eq m3_rem, hdisj3, ?_, fun m4 hm4 => ?_⟩
                                      · rw [ite_eq_right hhasBufF]; fperm hm3_eq
                                      · rw [ite_eq_right hhasBufF] at hm4
                                        have hm4_eq : (TranscriptStructMem ro (hsPtr + 48#64) bt2
                                            (some c) hsMeta.transcript.buffer ⋆ Eq m3_rem) m4 := by
                                          fperm hm4
                                        have hdisj4 : m4.inter ro.mem = ∅ :=
                                          tr_replace_disj_ro hdisj3 hm3_eq hm4_eq
                                        have hm4_full := sep_eq_rem_elim hm4_eq hm3_R
                                        refine wpRoInd_if_zero_ret80
                                          (fun h => absurd h (by decide)) (fun _ => ?_)
                                        step_ops
                                        refine wpRoInd_call_m hTrUpd ?_
                                        dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                                        refine ⟨bt2, some c, hsMeta.transcript.buffer,
                                          hsFieldFrame hsMeta hsPtr 48 248 (trBufZero ⋆ R), ?_⟩
                                        rw [ite_eq_right (by
                                          dsimp only [bt2, bt1]; rw [hbt2_err]; decide),
                                          show bt2.md? = some c.hash from hbt2_md]
                                        refine ⟨msg, hml, hupdMax, hdisj4, hm4_full,
                                          hrr_fb_to_tr hfb, fun m5 hm5 => ?_⟩
                                        refine wpRoInd_if_zero_ret80
                                          (fun h => absurd h (by decide)) (fun _ => ?_)
                                        obtain ⟨hs5, _, hhs5, hm5_wt⟩ :=
                                          hsWithTranscriptMem_repack_tr (bt' := bt3)
                                            (cid'? := some c)
                                            (by rw [show bt3.md? = some c.hash from hbt3_md]
                                                simp only [Option.isNone_some, Bool.false_eq_true,
                                                  ↓reduceIte, emp_sep]; exact hm5)
                                        obtain ⟨_, R5, hm5_hs, hrep5, _⟩ :=
                                          hsWithTranscriptMem_to_hs hm5_wt
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            let hs6 := (hs5.set_state 2#32).set_wait 3#32
                                            have hhs6 : hs6 = { hsMeta with
                                                transcript := hs6.transcript,
                                                state := 2#32, wait := 3#32 } := by
                                              dsimp only [hs6]; rw [hhs5]; rfl
                                            have hfin : ∀ m6, (Eq (hs6.At hsPtr) ⋆ R5) m6 →
                                                Q (1#32, ()) m6 := fun m6 hm6 => by
                                              have hm6_wt := hrep5 hs6 m6 rfl hm6
                                              cases ckOpt <;> exact hQok hs6 m6 hhs6 (by
                                                cases hmd_f : bt.md? <;>
                                                  (dsimp only [trBufZero, bt3, bt2, bt1] at hm6_wt
                                                   rw [hmd_f, htrMeta] at hm6_wt
                                                   dsimp only at hm6_wt ⊢; fperm hm6_wt))
                                            apply hfin; fperm

#assert_std3 hs_sh_handle_hrr_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
