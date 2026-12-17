/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.ssl_flush_write_buf
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `ssl_flush_write_buf`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem unwind_slot8_fl {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_fl {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

private theorem sep_inter_empty_fl {m1 m2 m r : Mem 64}
    (hsep : (Eq m1 ⋆ Eq m2) m) (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) :
    m.inter r = ∅ := by
  obtain ⟨a, b, rfl, _, rfl, rfl⟩ := sep_iff.mp hsep
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk.1 with hka | hkb
  · have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp h1 k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0; exact h0 ⟨hka, hk.2⟩
  · have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp h2 k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0; exact h0 ⟨hkb, hk.2⟩

-- preflight: allow-maxhb: partial-write BIO_write flush loop with WANT_WRITE handling
set_option maxHeartbeats 800000 in
/-- Loop-entry helper for `ssl_flush_write_buf` after passing null/vtable checks. -/
private theorem ssl_flush_write_buf_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hDisp : BioWriteDispatch ro Ψ bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono)
    (sslPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (ssl : BSSL_SSL) (bio : BSSL_BIO) (bm : BIO_METHOD) (R1 R_ro : Mem 64 → Prop)
    (hlt : ssl.write_buf_off.toNat < ssl.write_buf_len.toNat)
    (hwbNe : ssl.wbio ≠ 0#64) (hmethNe : bio.method ≠ 0#64)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (bm.At bio.method) ⋆ R_ro) ro.mem)
    (hm1 : (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.wbio) ⋆ R1) m)
    (hvalid : ¬(bm.bwrite = 0#64 ∧ bm.bwrite_ex = 0#64))
    (n0 : Nat) (hinv0 : sslFlushLoopInv ro bwriteSpec bwriteExSpec sslPtr Q n0 m) :
    Func.wpRoInd ro Γ Ψ ssl_flush_write_buf_body (sslPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, ssl_flush_write_buf_body]
  sym =>
    fsteps_nogrp; all_goals ftactic =>
      refine aead_wpRoInd_loop1 (ts := [])
        (fun k _ ml => sslFlushLoopInv ro bwriteSpec bwriteExSpec sslPtr Q k ml) ?_ ?_
      · rintro JL k ⟨⟩ ml ih hinvK
        cases k with
        | zero =>
          rcases hinvK with ⟨sslL, RL, hle, hml, hQend⟩
          have hge : sslL.write_buf_len.toNat ≤ sslL.write_buf_off.toNat := by
            simpa [BitVec.ule] using hle
          sym => fsteps; ftactic => framecalc
        | succ k' =>
          rcases hinvK with ⟨sslL, RL, hml, hstep⟩
          by_cases hle : sslL.write_buf_len.ule sslL.write_buf_off = true
          · rw [ite_eq_left hle] at hstep
            have hge : sslL.write_buf_len.toNat ≤ sslL.write_buf_off.toNat := by
              simpa [BitVec.ule] using hle
            sym => fsteps; ftactic => framecalc
          · rw [ite_eq_right hle] at hstep
            rcases hstep with ⟨bioL, bmL, R1L, RroL, hdisjL, hroL, hm1L, hcall⟩
            clear hml
            have hltL : sslL.write_buf_off.toNat < sslL.write_buf_len.toNat := by
              simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
            let rem := sslL.write_buf_len - sslL.write_buf_off
            let chunk : BitVec 32 :=
              if (2147483647#64 : BitVec 64).ult rem then 2147483647#32
              else BitVec.setWidth 32 rem
            let postW : BitVec 32 → Mem 64 → Prop := fun w m2 =>
              if w.sle 0#32 then
                ∃ (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                  (Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                  ∀ m3, (Eq (({ ssl2 with rwstate := 3#32 }).At sslPtr) ⋆ R2) m3 →
                    Q (-1#32, ()) m3
              else
                let wn0 := BitVec.signExtend 64 w
                let wn := if rem.ult wn0 then rem else wn0
                ∃ (ssl2 : BSSL_SSL) (bio2 : BSSL_BIO) (R2 : Mem 64 → Prop),
                  (Eq (ssl2.At sslPtr) ⋆ Eq (bio2.At ssl2.wbio) ⋆ R2) m2 ∧
                  let ssl3 := { ssl2 with write_buf_off := ssl2.write_buf_off + wn }
                  let bio3 := { bio2 with num_write := bio2.num_write + wn }
                  ∀ m3, (Eq (ssl3.At sslPtr) ⋆ Eq (bio3.At ssl2.wbio) ⋆ R2) m3 →
                    sslFlushLoopInv ro bwriteSpec bwriteExSpec sslPtr Q k' m3
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep
              fstep; fstep; fstep; fstep; fstep
              ftactic =>
                refine FC.Head.wpRoInd_join_group (ts := [i32])
                  (fun (ch, ()) mc => ch = chunk ∧ mc = ml) ?_ ?_
                · rintro _ ⟨ch, ⟨⟩⟩ mc ⟨rfl, hmEq⟩
                  subst hmEq
                  sym =>
                    fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      refine FC.Head.wpRoInd_join_group (ts := [i32])
                        (fun (w, ()) m2 => postW w m2) ?_ ?_
                      · rintro _ ⟨w, ⟨⟩⟩ m2 hpw
                        dsimp only [postW] at hpw
                        by_cases hwLe : w.sle 0#32 = true
                        · rw [ite_eq_left hwLe] at hpw
                          rcases hpw with ⟨ssl2, R2, hm2, hQ2⟩
                          sym => fsteps; ftactic => framecalc
                        · rw [ite_eq_right hwLe] at hpw
                          rcases hpw with ⟨ssl2, bio2, R2, hm2, hnext⟩
                          let wn0 := BitVec.signExtend 64 w
                          let wn := if rem.ult wn0 then rem else wn0
                          have hwNotLe : w.sle 0#32 = false := Bool.eq_false_iff.mpr hwLe
                          sym =>
                            fstep; ftactic =>
                              refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hwLe)
                                fun _ => ?_
                              sym =>
                                fstep; ftactic =>
                                  refine FC.Head.wpRoInd_join_group (ts := [i64])
                                    (fun (wnV, ()) m2' => wnV = wn ∧ m2' = m2) ?_ ?_
                                  · rintro _ ⟨wnV, ⟨⟩⟩ m2' ⟨rfl, hm2Eq⟩
                                    subst hm2Eq
                                    sym => fsteps_nogrp; ftactic =>
                                      rename_i m3 hm3
                                      let ssl3 := { ssl2 with
                                        write_buf_off := ssl2.write_buf_off + wn }
                                      let bio3 := { bio2 with num_write := bio2.num_write + wn }
                                      have hm3' : (Eq (ssl3.At sslPtr) ⋆
                                          Eq (bio3.At ssl2.wbio) ⋆ R2) m3 := by
                                        dsimp only [ssl3, bio3, BSSL_SSL.At, BSSL_BIO.At]
                                        framecalc using hm3
                                      exact ih k' () m3 (Nat.lt_succ_self _) (hnext m3 hm3')
                                  · intro Jwn hJwn
                                    by_cases hgt : rem.ult wn0 = true
                                    · have hgtN : rem.toNat < wn0.toNat := by
                                        simpa [BitVec.ult] using hgt
                                      sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [wn]; rw [ite_eq_left hgt], rfl⟩
                                    · have hleN : wn0.toNat ≤ rem.toNat := by
                                        simp only [BitVec.ult, decide_eq_true_eq] at hgt; omega
                                      sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [wn]; rw [ite_eq_right hgt], rfl⟩
                      · intro Jw hJw
                        obtain ⟨hBwFn, hBweFn⟩ := hDisp bioL.method bmL RroL hroL
                        by_cases hbwL : bmL.bwrite ≠ 0#64
                        · rw [ite_eq_left hbwL] at hcall
                          sym =>
                            fsteps_nogrp; ftactic =>
                              apply FC.Head.head_wpRoInd_callInd rfl rfl
                              refine hBwFn hbwL _ mc _ _
                                (hBwMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                  hcall)
                              rintro ⟨w, ⟨⟩⟩ m2 hpw
                              sym => fsteps_nogrp; ftactic => exact hpw
                        · rw [ite_eq_right hbwL] at hcall
                          rcases hcall with ⟨hbweL, hcallEx⟩
                          have hbwL0 : bmL.bwrite = 0#64 := Classical.byContradiction hbwL
                          sym =>
                            fstep; fstep; fstep; fstep; fstep; fstep; fstep
                            ftactic =>
                              refine FC.Head.head_wpRoInd_stackalloc_direct
                                ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                              intro wrPtr segW _ hWL hdisjW mS hmSeq done hdone
                              have hdisjS : mS.inter ro.mem = ∅ :=
                                sep_inter_empty_fl hmSeq hdisjL hdisjW
                              have hmS : ((Eq (sslL.At sslPtr) ⋆ Eq (bioL.At sslL.wbio) ⋆ R1L) ⋆
                                  bytes wrPtr segW) mS :=
                                sep_mono (fun _ h => h ▸ hm1L) hmSeq
                              clear hmSeq
                              have haddr0 :
                                  wrPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                    (8 : BitVec 64) = wrPtr := by simp
                              sym =>
                                fsteps_nogrp; ftactic =>
                                  rename_i mS1 hmS1 _
                                  have hmS1' : (cell64 wrPtr 0#64 ⋆ Eq (sslL.At sslPtr) ⋆
                                      Eq (bioL.At sslL.wbio) ⋆ R1L) mS1 := by
                                    dsimp only [BSSL_SSL.At, BSSL_BIO.At]
                                    framecalc using hmS1
                                  apply FC.Head.head_wpRoInd_callInd rfl rfl
                                  refine hBweFn hbweL _ mS1 _ _
                                    (hBweMono _ _ _ _ _ _ ?_
                                      (fun _ _ _ _ hf => False.elim hf)
                                      (by dsimp only [vals, Arg.val]; rw [haddr0]
                                          exact hcallEx wrPtr mS1 hmS1'))
                                  rintro ⟨ok, ⟨⟩⟩ m2 ⟨wr, R2, hm2, hrest2⟩
                                  dsimp only at hrest2
                                  have hm2' : (cell64
                                      (wrPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                        (8 : BitVec 64)) wr ⋆ R2) m2 := by
                                    rw [haddr0]; exact hm2
                                  clear hm2
                                  by_cases hok :
                                      ok ≠ 0#32 ∧ (0#64 : BitVec 64).ult wr = true
                                  · rw [ite_eq_left hok] at hrest2
                                    rcases hok with ⟨hokNe, hwrPos⟩
                                    have hwrPosN : 0 < wr.toNat := by
                                      simpa [BitVec.ult] using hwrPos
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_fl
                                          (cell64_to_reg8_fl
                                            (by rw [haddr0] at hm2'; exact hm2'))
                                        refine ⟨mRest, hUnw, ?_⟩
                                        sym => fsteps_nogrp; ftactic =>
                                          exact hrest2 mRest hR
                                  · rw [ite_eq_right hok] at hrest2
                                    by_cases hok0 : ok = 0#32
                                    · subst hok0
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_fl
                                            (cell64_to_reg8_fl
                                              (by rw [haddr0] at hm2'; exact hm2'))
                                          refine ⟨mRest, hUnw, ?_⟩
                                          sym => fsteps_nogrp; ftactic =>
                                            exact hrest2 mRest hR
                                    · have hwr0 : wr = 0#64 := by
                                        have hnotPos : ¬(0#64 : BitVec 64).ult wr = true :=
                                          fun hp => hok ⟨hok0, hp⟩
                                        simp only [BitVec.ult, BitVec.toNat_zero,
                                          decide_eq_true_eq] at hnotPos
                                        exact BitVec.eq_of_toNat_eq (by simp; omega)
                                      subst hwr0
                                      sym =>
                                        fsteps_nogrp; ftactic =>
                                          obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_fl
                                            (cell64_to_reg8_fl
                                              (by rw [haddr0] at hm2'; exact hm2'))
                                          refine ⟨mRest, hUnw, ?_⟩
                                          sym => fsteps_nogrp; ftactic =>
                                            exact hrest2 mRest hR
                · intro Jch hJch
                  by_cases hbig : (2147483647#64 : BitVec 64).ult rem = true
                  · have hbigN : 2147483647 < rem.toNat := by
                      simpa [BitVec.ult] using hbig
                    sym => fsteps; ftactic =>
                      exact ⟨by dsimp only [chunk]; rw [ite_eq_left hbig]; rfl, rfl⟩
                  · have hleN : rem.toNat ≤ 2147483647 := by
                      simp only [BitVec.ult, BitVec.toNat_ofNat,
                        decide_eq_true_eq] at hbig; omega
                    sym => fsteps; ftactic =>
                      exact ⟨by dsimp only [chunk]; rw [ite_eq_right hbig], rfl⟩
      · intro JL hJL
        sym => fsteps_nogrp; ftactic => exact hJL n0 () m hinv0

/-- WP soundness proof for `ssl_flush_write_buf` against `sslFlushWriteBufSpec`. -/
public theorem ssl_flush_write_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {bwriteSpec : Spec [i64, i64, i32] [i32]}
    {bwriteExSpec : Spec [i64, i64, i64, i64] [i32]}
    (hDisp : BioWriteDispatch ro Ψ bwriteSpec bwriteExSpec)
    (hBwMono : bwriteSpec.Mono) (hBweMono : bwriteExSpec.Mono) :
    ∀ xs m Q X, sslFlushWriteBufSpec ro bwriteSpec bwriteExSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_flush_write_buf_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X ⟨ssl, R, hm, hrest⟩
  by_cases hempty : ssl.write_buf_len.ule ssl.write_buf_off = true
  · dsimp only [Func.wpRoInd, ssl_flush_write_buf_body]
    rw [ite_eq_left hempty] at hrest
    have hge : ssl.write_buf_len.toNat ≤ ssl.write_buf_off.toNat := by
      simpa [BitVec.ule] using hempty
    sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right hempty] at hrest
    have hlt : ssl.write_buf_off.toNat < ssl.write_buf_len.toNat := by
      simp only [BitVec.ule, decide_eq_true_eq] at hempty; omega
    by_cases hwb0 : ssl.wbio = 0#64
    · dsimp only [Func.wpRoInd, ssl_flush_write_buf_body]
      rw [ite_eq_left hwb0] at hrest
      sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hwb0] at hrest
      rcases hrest with ⟨bio, R1, hm1, hrest1⟩
      clear hm
      by_cases hmeth0 : bio.method = 0#64
      · dsimp only [Func.wpRoInd, ssl_flush_write_buf_body]
        rw [ite_eq_left hmeth0] at hrest1
        sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hmeth0] at hrest1
        rcases hrest1 with ⟨bm, R_ro, hdisj, hro, hrest2⟩
        by_cases hboth0 : bm.bwrite = 0#64 ∧ bm.bwrite_ex = 0#64
        · dsimp only [Func.wpRoInd, ssl_flush_write_buf_body]
          rw [ite_eq_left hboth0] at hrest2
          rcases hboth0 with ⟨hb1, hb2⟩
          sym => fsteps; ftactic => framecalc
        · rw [ite_eq_right hboth0] at hrest2
          rcases hrest2 with ⟨n0, hinv0⟩
          exact ssl_flush_write_buf_loop_wp ro Γ Ψ hDisp hBwMono hBweMono sslPtr m Q X
            ssl bio bm R1 R_ro hlt hwb0 hmeth0 hdisj hro hm1 hboth0 n0 hinv0

#assert_std3 ssl_flush_write_buf_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
