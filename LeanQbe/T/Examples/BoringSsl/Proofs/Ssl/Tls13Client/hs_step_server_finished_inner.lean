/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Frame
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
# WP Soundness Proof for `hs_step_server_finished_inner`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem capture_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m_cur : Mem 64} {P : Mem 64 → Prop}
    (hP : P m_cur) (h : ∀ m1, P m1 → wpRoInd ro Γ Ψ Q X e m1) :
    wpRoInd ro Γ Ψ Q X e m_cur := h m_cur hP

private theorem loadVal_cell64_ro {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 a = some v := by
  unfold cell64 at h
  have hld := loadVal_toBytes_bits (n := 64) (a := a) (x := v.toInt) (by decide) h
  rw [BitVec.ofInt_toInt] at hld
  exact loadVal_roLoadMem_of_mem hld

/-- `hs_step_server_finished_inner(hs, in, in_len, out, out_len)` validates `in_len - 4 = hash_len`,
computes & verifies ServerFinished MAC in constant time, wipes stack `exp_mac[48]`, sets
`finished_verified := 1`, updates transcript, and invokes `hs_sf_install_app`. -/
public theorem hs_step_server_finished_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFinMac : Γ.Has "bssl_tls13_finished_mac" (bsslTls13FinishedMacSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hInst : Γ.Has "hs_sf_install_app" (hsSfInstallAppSpec ro)) :
    ∀ xs m Q X, hsStepServerFinishedInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_server_finished_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h4, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_step_server_finished_inner_body
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  obtain ⟨htr0, R1, hm_hs, hrepack, _⟩ := hsWithTranscriptMem_to_hs hm
  have hblenTo : (inLen - 4#64).toNat = msg.length - 4 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [← hml]; exact h4)), ← hml]; rfl
  have hhlenZ : (BitVec.setWidth 64 hs.hash_len).toNat = hs.hash_len.toNat :=
    bv8_zext64_toNat hs.hash_len
  by_cases hlenNe : msg.length - 4 ≠ hs.hash_len.toNat
  · rw [ite_eq_left hlenNe] at hrest
    have hbvNe : inLen - 4#64 ≠ BitVec.setWidth 64 hs.hash_len := fun h =>
      hlenNe (by have := congrArg BitVec.toNat h; rwa [hblenTo, hhlenZ] at this)
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; exact hbvNe ‹_›)
  · rw [ite_eq_right hlenNe] at hrest
    have hlenEq : msg.length - 4 = hs.hash_len.toNat := Classical.byContradiction hlenNe
    have hbvEq : inLen - 4#64 = BitVec.setWidth 64 hs.hash_len :=
      BitVec.eq_of_toNat_eq (by rw [hblenTo, hhlenZ, hlenEq])
    sym =>
      fstep; fstep; fstep; fstep; fstep; fstep
      all_goals (try (tactic => exfalso; exact ‹_ ≠ BitVec.setWidth 64 hs.hash_len› hbvEq))
      ftactic =>
        -- Stackalloc 1: `exp_mac[48]`
        refine ⟨⟨by decide, by decide, by decide⟩,
          fun pMac bsMac _ hbsMacL hMacRo ma1 hma1 done1 hdone1 => ?_⟩
        have hdisj_a1 : ma1.inter ro.mem = ∅ :=
          sep_inter_ro_empty hdisj hMacRo (by simpa [bytes] using hma1)
        have hma1_at : (Eq (bsMac.At pMac) ⋆ Eq m) ma1 := by
          dsimp only [bytes] at hma1; fperm hma1
        clear hma1
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rename_i _ _ _ hpk0 _ _ _ _ _ hpk1 _ _ _ _ _ hpk2 _ _ _ _ _ hpk3 _ _ _ _ _ hpk4 _ _ pk5
              _ hpk5 hm5 _
            apply capture_mem (P := Eq m ⋆ region pMac 48)
            · have h := bytes_At_to_region (by omega : pk5.length = 48) hm5; fperm h
            · intro ma1z hma1z
              have hdisj_a1z : ma1z.inter ro.mem = ∅ := by
                obtain ⟨_, mb, hu, hd, rfl, ⟨b, hl, rfl⟩⟩ := sep_iff.mp hma1z
                exact sep_inter_ro_empty hdisj
                  (bytes_inter_ro_same_len hMacRo (by rw [hbsMacL, hl]))
                  (sep_iff.mpr ⟨m, b.At pMac, hu, hd, rfl, rfl⟩)
              -- Stackalloc 2: `mac_len[1]` (8 B)
              refine ⟨⟨by decide, by decide, by decide⟩,
                fun pML bsML _ hbsMLL hMLRo ma2 hma2 done2 hdone2 => ?_⟩
              have hdisj_a2 : ma2.inter ro.mem = ∅ :=
                sep_inter_ro_empty hdisj_a1z hMLRo (by simpa [bytes] using hma2)
              have hma2_sep : (cell (t := i64) pML (BitVec.ofInt 64 (Int.ofBytes bsML)) ⋆
                  (region pMac 48 ⋆ Eq m)) ma2 := by
                have h0 : (Eq (bsML.At pML) ⋆ (region pMac 48 ⋆ Eq m)) ma2 := by
                  obtain ⟨_, _, hu, hd, rfl, h2⟩ := sep_iff.mp hma2
                  dsimp only [bytes] at h2; subst h2
                  have hcomb : ((Eq m ⋆ region pMac 48) ⋆ Eq (bsML.At pML)) ma2 :=
                    sep_iff.mpr ⟨ma1z, bsML.At pML, hu, hd, hma1z, rfl⟩
                  fperm hcomb
                exact sep_mono (fun _ h => by
                  rw [cell_i64_eq]; unfold cell64
                  rw [toBytes_ofInt_ofBytes 64 8 rfl hbsMLL]; exact h) h0
              obtain ⟨m_r2, hma2_eq, hma2_R⟩ := sep_eq_rem_intro hma2_sep
              obtain ⟨hstML, hm_s_eq⟩ := store_cell (t := i64) 0#64 (by decide) hma2_eq
              have hm_s := sep_eq_rem_elim hm_s_eq hma2_R
              let m_s := storeMem ma2 i64 pML 0#64
              have hdisj_s : m_s.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj_a2 0#64 hstML
              have hstML2 : storeOk m_s i64 pML :=
                (store_cell (t := i64) 0#64 (by decide) hm_s_eq).1
              have hm_s_idem : storeMem m_s i64 pML 0#64 = m_s := by
                have h1 := (store_cell (t := i64) 0#64 (by decide) hm_s_eq).2
                obtain ⟨a1, _, hu1, _, ha1, rfl⟩ := sep_iff.mp hm_s_eq
                obtain ⟨a2, _, hu2, _, ha2, rfl⟩ := sep_iff.mp h1
                rw [cell_i64_eq] at ha1 ha2; unfold cell64 at ha1 ha2
                rw [← ha1] at hu1; rw [← ha2] at hu2
                exact hu2.symm.trans hu1
              have hpopBoth : ∀ (rc : BitVec 32) (m_end : Mem 64),
                  (region pMac 48 ⋆ region pML 8 ⋆ Eq m) m_end →
                  Q (rc, ()) m → done2 (rc, ()) m_end := fun rc m_end hm_end hQrc => by
                have h1 : (region pML 8 ⋆ (region pMac 48 ⋆ Eq m)) m_end := by fperm hm_end
                obtain ⟨mf2, hmf2, hrest2⟩ := pop_stack_1 h1
                refine hdone2 (rc, ()) m_end ⟨mf2, hmf2, ?_⟩
                obtain ⟨mf1, hmf1, rfl⟩ := pop_stack_1 hrest2
                exact hdone1 (rc, ()) mf2 ⟨m, hmf1, hQrc⟩
              have hm_s_hs : (Eq (hs.At hsPtr) ⋆ (region pMac 48 ⋆ cell64 pML 0#64 ⋆ R1)) m_s := by
                rw [cell_i64_eq] at hm_s
                obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp hm_s
                obtain ⟨b1, _, hub, hdb, hb1, rfl⟩ := sep_iff.mp hb
                have hcomb : (cell64 pML 0#64 ⋆ (region pMac 48 ⋆ (Eq (hs.At hsPtr) ⋆ R1))) m_s :=
                  sep_iff.mpr ⟨a, b, hu, hd, ha, sep_iff.mpr ⟨b1, m, hub, hdb, hb1, hm_hs⟩⟩
                fperm hcomb
              refine ⟨hstML, ?_⟩
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide, BitVec.add_zero]
              refine ⟨hstML2, ?_⟩
              change wpRoInd ro Γ Ψ _ _ _ (storeMem m_s i64 pML 0#64)
              rw [hm_s_idem]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              cases hcip : cipherIdToCipher? hs.cipher_id with
              | none =>
                rw [hcip] at hrest
                refine wpRoInd_call_m hFinMac ?_
                dsimp only [bsslTls13FinishedMacSpec, vals, Arg.val]
                refine ⟨hs, bt, cid?, _, hv, hdisj_s, hm_s_hs, htr0, ?_⟩
                rw [hcip]; dsimp only
                sym =>
                  fsteps
                  all_goals (try (tactic => exfalso; bv_omega))
                  ftactic =>
                    refine wpRoInd_call_m hZero ?_
                    dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
  BitVec.add_zero]
                    refine ⟨cell64 pML 0#64 ⋆ Eq m,
                      by rw [cell_i64_eq] at hm_s; fperm hm_s, fun m_z hm_z => ?_⟩
                    have hm_end : (region pMac 48 ⋆ region pML 8 ⋆ Eq m) m_z := by
                      have h1 := bytes_At_to_region (n := 48) (by simp) hm_z
                      have h2 := cell64_to_region_8
                        (by fperm h1 : (cell64 pML 0#64 ⋆ (region pMac 48 ⋆ Eq m)) m_z)
                      fperm h2
                    dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                    exact hpopBoth (-80#32) m_z hm_end hrest
              | some c =>
                rw [hcip] at hrest
                rcases hrest with ⟨hhl, hrest⟩
                cases hgh : bt.getHash with
                | none =>
                  rw [hgh] at hrest
                  refine wpRoInd_call_m hFinMac ?_
                  dsimp only [bsslTls13FinishedMacSpec, vals, Arg.val]
                  refine ⟨hs, bt, cid?, _, hv, hdisj_s, hm_s_hs, htr0, ?_⟩
                  rw [hcip]; refine ⟨hhl, ?_⟩; rw [hgh]; dsimp only
                  sym =>
                    fsteps
                    all_goals (try (tactic => exfalso; bv_omega))
                    ftactic =>
                      refine wpRoInd_call_m hZero ?_
                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
  BitVec.add_zero]
                      refine ⟨cell64 pML 0#64 ⋆ Eq m,
                        by rw [cell_i64_eq] at hm_s; fperm hm_s, fun m_z hm_z => ?_⟩
                      have hm_end : (region pMac 48 ⋆ region pML 8 ⋆ Eq m) m_z := by
                        have h1 := bytes_At_to_region (n := 48) (by simp) hm_z
                        have h2 := cell64_to_region_8
                          (by fperm h1 : (cell64 pML 0#64 ⋆ (region pMac 48 ⋆ Eq m)) m_z)
                        fperm h2
                      dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                      exact hpopBoth (-80#32) m_z hm_end hrest
                | some th =>
                  rw [hgh] at hrest
                  rcases hrest with ⟨hmd, hrest⟩
                  have herrF : bt.err = false := by
                    unfold BufferedTranscript.getHash at hgh
                    cases he : bt.err <;> simp [he] at hgh; rfl
                  let hlen := c.hash.digestLen
                  have hhlNat : hs.hash_len.toNat = hlen := by
                    rw [hhl, BitVec.toNat_ofNat]; cases c <;> decide
                  have hhlBv : BitVec.setWidth 64 hs.hash_len = BitVec.ofNat 64 hlen :=
                    BitVec.eq_of_toNat_eq (by
                      rw [hhlenZ, hhlNat, bv64_ofNat_toNat (by cases c <;> decide)])
                  have hregSp : region pMac 48 =
                      (region pMac hlen ⋆ region (pMac + BitVec.ofNat 64 hlen) (48 - hlen)) := by
                    have hsp := region_split (a := pMac) (n1 := hlen) (n2 := 48 - hlen)
                      (by cases c <;> decide)
                    rwa [Nat.add_sub_of_le (by cases c <;> decide : hlen ≤ 48)] at hsp
                  obtain ⟨m_hs_rem, hm_hs_eq, hm_hs_R⟩ := sep_eq_rem_intro hm_hs
                  have hm_s_fin : (Eq (hs.At hsPtr) ⋆ region pMac hlen ⋆ region pML 8 ⋆
                      (region (pMac + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq m_hs_rem)) m_s := by
                    rw [cell_i64_eq] at hm_s
                    have h1 := cell64_to_region_8 hm_s
                    rw [hregSp] at h1
                    obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h1
                    obtain ⟨b1, _, hub, hdb, hb1, rfl⟩ := sep_iff.mp hb
                    have hcomb : (region pML 8 ⋆ ((region pMac hlen ⋆
                        region (pMac + BitVec.ofNat 64 hlen) (48 - hlen)) ⋆
                        (Eq (hs.At hsPtr) ⋆ Eq m_hs_rem))) m_s :=
                      sep_iff.mpr ⟨a, b, hu, hd, ha, sep_iff.mpr ⟨b1, m, hub, hdb, hb1, hm_hs_eq⟩⟩
                    fperm hcomb
                  let expMac := Spec.ksFinishedMac (hsToKsState c hs) true th
                  have hexpMacL : expMac.length = hlen := Tls13Hash.hmac_length c.hash _ _
                  refine wpRoInd_call_m hFinMac ?_
                  dsimp only [bsslTls13FinishedMacSpec, vals, Arg.val]
                  refine ⟨hs, bt, cid?, _, hv, hdisj_s, hm_s_hs, htr0, ?_⟩
                  rw [hcip]; refine ⟨hhl, ?_⟩; rw [hgh]; dsimp only
                  rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                    show (0#64 : BitVec 64) * 8 = 0#64 by decide,
                    BitVec.add_zero, BitVec.add_zero]
                  refine ⟨hmd,
                    region (pMac + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq m_hs_rem, hm_s_fin,
                    fun m2 hm2 => ?_⟩
                  have hm2_exp : (Eq (hs.At hsPtr) ⋆ Eq (expMac.At pMac) ⋆
                      cell64 pML (BitVec.ofNat 64 hlen) ⋆
                      region (pMac + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq m_hs_rem) m2 := by
                    rw [show decide ((1 : BitVec 32) ≠ 0#32) = true by decide] at hm2
                    fperm hm2
                  have hm2_with_m :
                      (region pMac 48 ⋆ cell64 pML (BitVec.ofNat 64 hlen) ⋆ Eq m) m2 := by
                    have h0 : ((Eq (hs.At hsPtr) ⋆ Eq m_hs_rem) ⋆
                        ((Eq (expMac.At pMac) ⋆ region (pMac + BitVec.ofNat 64 hlen) (48 - hlen)) ⋆
                          cell64 pML (BitVec.ofNat 64 hlen))) m2 := by fperm hm2_exp
                    obtain ⟨m2a, m2b, hu, hd, h2a, h2b⟩ := sep_iff.mp h0
                    have hm2a_eq : m2a = m := by
                      obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm_hs_eq
                      obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2a
                      rw [← hu1, ← hu2]
                    rw [hm2a_eq] at hu hd
                    obtain ⟨m2mac, m2ml, hu2, hd2, h2mac, h2ml⟩ := sep_iff.mp h2b
                    have hregMac : region pMac 48 m2mac := by
                      rw [hregSp]
                      exact sep_mono (fun _ heq => ⟨expMac, hexpMacL, heq.symm⟩) h2mac
                    have hcomb : (Eq m ⋆ (region pMac 48 ⋆ cell64 pML (BitVec.ofNat 64 hlen))) m2 :=
                      sep_iff.mpr ⟨m, m2b, hu, hd, rfl,
                        sep_iff.mpr ⟨m2mac, m2ml, hu2, hd2, hregMac, h2ml⟩⟩
                    fperm hcomb
                  have hdisj2 : m2.inter ro.mem = ∅ := by
                    obtain ⟨m2mac, m2rest, hu, hd, h2mac, h2rest⟩ := sep_iff.mp
                      (by fperm hm2_with_m : (region pMac 48 ⋆
                        (cell64 pML (BitVec.ofNat 64 hlen) ⋆ Eq m)) m2)
                    obtain ⟨m2ml, m_eq, hu2, hd2, h2ml, hmEq⟩ := sep_iff.mp h2rest
                    rw [← hmEq] at hu2 hd2
                    have hMac2_d : m2mac.inter ro.mem = ∅ := by
                      rcases h2mac with ⟨b, hl, rfl⟩
                      exact bytes_inter_ro_same_len hMacRo (by rw [hbsMacL, hl])
                    have hML2_d : m2ml.inter ro.mem = ∅ := by
                      rw [← h2ml]
                      exact bytes_inter_ro_same_len hMLRo (by rw [hbsMLL, Int.toBytes_length])
                    exact sep_inter_ro_empty hMac2_d (sep_inter_ro_empty hML2_d hdisj
                      (sep_iff.mpr ⟨m2ml, m, hu2, hd2, rfl, rfl⟩))
                      (sep_iff.mpr ⟨m2mac, m2rest, hu, hd, rfl, rfl⟩)
                  have hldML2 :
                      loadVal (roLoadMem ro.mem m2) i64 pML = some (BitVec.ofNat 64 hlen) :=
                    loadVal_cell64_ro (by fperm hm2_exp)
                  refine wpRoInd_group1 (ts := []) (fun _ _ => False) ?_ (fun _ _ _ h => h.elim)
                  intro Jbad _
                  sym =>
                    fstep; fstep
                    all_goals (try (tactic => exfalso; bv_omega))
                    fstep; fstep; fstep
                    ftactic =>
                      rw [wpRoInd.eq_def]; dsimp only [Arg.val]
                      rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide,
                        BitVec.add_zero]
                      refine ⟨_, hldML2, ?_⟩
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic => exfalso; rw [hhlBv] at *; bv_omega))
                        ftactic =>
                          have hbrMsg2 :
                              BytesReadable ro m2 (inPtr + 4#64) ((msg.drop 4).take hlen) := by
                            have hbr0 : BytesReadable ro m2 inPtr msg := by
                              rcases frameBytesReadable_to_bytesReadable hm
                                  (trFrameBytesReadable_to_frame hfb) with
                                ⟨R_m, hm_msg⟩ | ⟨_, R_ro, hro⟩
                              · obtain ⟨_, m2rest, hu, hd, rfl, _⟩ := sep_iff.mp
                                  (by fperm hm2_with_m : (Eq m ⋆ _) m2)
                                have hcomb : ((Eq (msg.At inPtr) ⋆ R_m) ⋆ Eq m2rest) m2 :=
                                  sep_iff.mpr ⟨m, m2rest, hu, hd, hm_msg, rfl⟩
                                exact Or.inl ⟨R_m ⋆ Eq m2rest, by fperm hcomb⟩
                              · exact Or.inr ⟨hdisj2, R_ro, hro⟩
                            exact bytesReadable_slice (off := 4) (n := hlen) (by omega) hmsgMax hbr0
                          have hbrExp2 : BytesReadable ro m2 pMac expMac :=
                            bytesReadable_of_mem (by fperm hm2_exp : (Eq (expMac.At pMac) ⋆ _) m2)
                          refine wpRoInd_call_m hEq ?_
                          dsimp only [bsslCtMemeqSpec, vals, Arg.val]
                          rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide,
                            show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                            BitVec.add_zero]
                          refine ⟨(msg.drop 4).take hlen, expMac,
                            by rw [List.length_take_of_le (by rw [List.length_drop]; omega),
                                hhlenZ, hhlNat],
                            by rw [hexpMacL, hhlenZ, hhlNat], hbrMsg2, hbrExp2, ?_⟩
                          by_cases hmatch : (msg.drop 4).take hlen = expMac
                          · rw [ite_eq_left hmatch]
                            rw [ite_eq_right (by rw [hhlNat]; exact fun h => h hmatch)] at hrest
                            rcases hrest with ⟨hmaxUpd, hrest⟩
                            rw [wpRoInd.eq_def]
                            dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                            rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                            refine wpRoInd_call_m hZero ?_
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
  BitVec.add_zero]
                            refine ⟨cell64 pML (BitVec.ofNat 64 hlen) ⋆ Eq m,
                              by fperm hm2_with_m, fun m3 hm3 => ?_⟩
                            have hdisj3 : m3.inter ro.mem = ∅ := by
                              obtain ⟨_, m3b, hu, hd, rfl, hm3b⟩ := sep_iff.mp hm3
                              obtain ⟨m3ml, _, hu2, hd2, h3ml, rfl⟩ := sep_iff.mp hm3b
                              have h3mac_d :
                                  ((List.replicate 48 (0 : UInt8)).At pMac).inter ro.mem = ∅ :=
                                bytes_inter_ro_same_len hMacRo
                                  (by rw [hbsMacL, List.length_replicate])
                              have h3ml_d : m3ml.inter ro.mem = ∅ := by
                                rw [← h3ml]
                                exact bytes_inter_ro_same_len hMLRo
                                  (by rw [hbsMLL, Int.toBytes_length])
                              exact sep_inter_ro_empty h3mac_d (sep_inter_ro_empty h3ml_d hdisj
                                (sep_iff.mpr ⟨m3ml, m, hu2, hd2, rfl, rfl⟩))
                                (sep_iff.mpr ⟨_, m3b, hu, hd, rfl, rfl⟩)
                            have hm3_reg : (region pMac 48 ⋆ region pML 8 ⋆ Eq m) m3 := by
                              have h1 := bytes_At_to_region (n := 48) (by simp) hm3
                              have h2 := cell64_to_region_8
                                (by fperm h1 : (cell64 pML _ ⋆ (region pMac 48 ⋆ Eq m)) m3)
                              fperm h2
                            have hm3_hs :
                                (Eq (hs.At hsPtr) ⋆ (region pMac 48 ⋆ region pML 8 ⋆ R)) m3 := by
                              obtain ⟨m3s, _, hu, hd, h3s, rfl⟩ := sep_iff.mp
                                (by fperm hm3_reg : ((region pMac 48 ⋆ region pML 8) ⋆ Eq m) m3)
                              obtain ⟨a, b, hum, hdm, ⟨_, hbm⟩, hRm⟩ := sep_iff.mp hm
                              rw [hmd] at hbm
                              have hcomb :
                                  ((region pMac 48 ⋆ region pML 8) ⋆ (Eq (hs.At hsPtr) ⋆ R)) m3 :=
                                sep_iff.mpr ⟨m3s, m, hu, hd, h3s,
                                  sep_iff.mpr ⟨a, b, hum, hdm, hbm, hRm⟩⟩
                              fperm hcomb
                            obtain ⟨m3_rem_s, hm3_eq_s, hm3_R_s⟩ := sep_eq_rem_intro hm3_hs
                            clear hm3_hs hm3_reg hm3
                            sym =>
                              fsteps_nogrp
                              all_goals (try (tactic => exfalso; bv_omega))
                              ftactic =>
                                let hs1 := hs.set_finished_verified 1#8
                                refine capture_mem (P := Eq (hs1.At hsPtr) ⋆ Eq m3_rem_s)
                                  (by fperm) fun m4 hm4_hs1 => ?_
                                have hdisj4 : m4.inter ro.mem = ∅ :=
                                  hs_replace_disj_ro hdisj3 hm3_eq_s hm4_hs1
                                have hm4_wt : (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆
                                    (region pMac 48 ⋆ region pML 8 ⋆ R)) m4 := by
                                  obtain ⟨a, b, hu, hd, rfl, hR4⟩ :=
                                    sep_iff.mp (sep_eq_rem_elim hm4_hs1 hm3_R_s)
                                  exact sep_iff.mpr
                                    ⟨hs1.At hsPtr, b, hu, hd, ⟨htr0, by rw [hmd]⟩, hR4⟩
                                have htrF4 := hsWithTranscriptMem_focus_tr hm4_wt
                                simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                                  emp_sep] at htrF4
                                have hfb4 : TrFrameBytesReadable ro m4
                                    (hsFieldFrame hs1 hsPtr 48 248
                                      (region pMac 48 ⋆ region pML 8 ⋆ R)) inPtr msg := by
                                  unfold hsFieldFrame
                                  exact trFrameBytesReadable_extend_sep
                                    (trFrameBytesReadable_extend_sep (m' := m) hfb)
                                refine wpRoInd_call_m hTrUpd ?_
                                dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                                rw [show (48 : BitVec 64) = 48#64 from rfl]
                                refine ⟨bt, cid?, hs1.transcript.buffer,
                                  hsFieldFrame hs1 hsPtr 48 248
                                    (region pMac 48 ⋆ region pML 8 ⋆ R), ?_⟩
                                rw [ite_eq_right (by simp [herrF]), hmd]
                                refine ⟨msg, hml, hmaxUpd, hdisj4, htrF4, hfb4, fun m5 hm5 => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  all_goals (try (tactic => exfalso; bv_omega))
                                  ftactic =>
                                    have hmd1 : (bt.update msg).2.md? = some c.hash := by
                                      unfold BufferedTranscript.update
                                      rw [ite_eq_right (by simp [herrF]), hmd]
                                    obtain ⟨hs2, hbuf2, hhs2, hm5_wt⟩ :=
                                      hsWithTranscriptMem_repack_tr
                                      (bt' := (bt.update msg).2) (cid'? := cid?)
                                      (by simp only [hmd1, Option.isNone_some, Bool.false_eq_true,
                                            ↓reduceIte, emp_sep]
                                          exact hm5)
                                    have hhm5 :
                                        ((HsWithTranscriptMem ro hsPtr hs2 (bt.update msg).2 cid? ⋆
                                          R) ⋆
                                        (region pMac 48 ⋆ region pML 8)) m5 := by fperm hm5_wt
                                    obtain ⟨m5_clean, m5_stk, hu5, hd5, hm5_clean, hm5_stk⟩ :=
                                      sep_iff.mp hhm5
                                    have hS_ro : ∀ ms, (region pMac 48 ⋆ region pML 8) ms →
                                        ms.inter ro.mem = ∅ := by
                                      intro ms hms
                                      obtain ⟨mA, mB, hu, hd, ⟨bA, hlA, rfl⟩, ⟨bB, hlB, rfl⟩⟩ :=
                                        sep_iff.mp hms
                                      exact sep_inter_ro_empty
                                        (bytes_inter_ro_same_len hMacRo (by rw [hbsMacL, hlA]))
                                        (bytes_inter_ro_same_len hMLRo (by rw [hbsMLL, hlB]))
                                        (sep_iff.mpr ⟨bA.At pMac, bB.At pML, hu, hd, rfl, rfl⟩)
                                    have hinst_clean := hrest hs2 m5_clean hbuf2 hhs2 hm5_clean
                                    refine wpRoInd_call_m hInst (hsSfInstallAppSpec_frame hS_ro
                                      (sep_iff.mpr ⟨m5_clean, m5_stk, hu5, hd5, rfl, hm5_stk⟩)
                                      ?_ hinst_clean)
                                    rintro r m_out ⟨m_fin, hm_fin, hQr⟩
                                    have h1 : (region pML 8 ⋆ (region pMac 48 ⋆ Eq m_fin)) m_out :=
                                      by fperm hm_fin
                                    obtain ⟨mf2, hmf2, hrest2⟩ := pop_stack_1 h1
                                    refine hdone2 r m_out ⟨mf2, hmf2, ?_⟩
                                    obtain ⟨mf1, hmf1, rfl⟩ := pop_stack_1 hrest2
                                    exact hdone1 r mf2 ⟨m_fin, hmf1, hQr⟩
                          · rw [ite_eq_right hmatch]
                            rw [ite_eq_left (by rw [hhlNat]; exact hmatch)] at hrest
                            rw [wpRoInd.eq_def]
                            dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                            rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                            refine wpRoInd_call_m hZero ?_
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
  BitVec.add_zero]
                            refine ⟨cell64 pML (BitVec.ofNat 64 hlen) ⋆ Eq m,
                              by fperm hm2_with_m, fun m3 hm3 => ?_⟩
                            have hm_end : (region pMac 48 ⋆ region pML 8 ⋆ Eq m) m3 := by
                              have h1 := bytes_At_to_region (n := 48) (by simp) hm3
                              have h2 := cell64_to_region_8
                                (by fperm h1 : (cell64 pML _ ⋆ (region pMac 48 ⋆ Eq m)) m3)
                              fperm h2
                            rw [wpRoInd.eq_def]
                            dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                              CmpOp.evalBits, CmpOp.evalBool, i64]
                            rw [wpRoInd.eq_def]
                            refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
                            dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                            exact hpopBoth (-51#32) m3 hm_end hrest

#assert_std3 hs_step_server_finished_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
