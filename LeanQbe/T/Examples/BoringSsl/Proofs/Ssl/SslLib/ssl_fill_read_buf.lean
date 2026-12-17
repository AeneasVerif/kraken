/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.ssl_fill_read_buf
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
# FrameCalc V2.9 WP Proof of `ssl_fill_read_buf`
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

set_option maxHeartbeats 600000 in
/-- Loop-entry helper for `ssl_fill_read_buf` after passing null/cap/vtable checks. -/
private theorem ssl_fill_read_buf_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {breadSpec : Spec [i64, i64, i32] [i32]}
    (hDisp : BioReadDispatch ro Ψ breadSpec) (hBrMono : breadSpec.Mono)
    (sslPtr target : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (ssl : BSSL_SSL) (bio : BSSL_BIO) (bm : BIO_METHOD) (R1 R_ro : Mem 64 → Prop)
    (hrbNe : ssl.srv.hs.read_buf ≠ 0#64)
    (hcapOk : target.toNat ≤ ssl.srv.hs.read_buf_cap.toNat)
    (hlt : ssl.srv.hs.read_buf_len.toNat < target.toNat)
    (hrbioNe : ssl.rbio ≠ 0#64) (hmethNe : bio.method ≠ 0#64)
    (hdisj : m.inter ro.mem = ∅) (hro : (Eq (bm.At bio.method) ⋆ R_ro) ro.mem)
    (hbrNe : bm.bread ≠ 0#64)
    (hm1 : (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.rbio) ⋆ R1) m)
    (n0 : Nat) (hinv0 : sslFillLoopInv ro breadSpec sslPtr target Q n0 m) :
    Func.wpRoInd ro Γ Ψ ssl_fill_read_buf_body (sslPtr, target, ()) m Q X := by
  dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
  sym =>
    fsteps_nogrp; ftactic =>
      refine aead_wpRoInd_loop1 (ts := [])
        (fun k _ ml => sslFillLoopInv ro breadSpec sslPtr target Q k ml) ?_ ?_
      · rintro JL k ⟨⟩ ml ih hinvK
        cases k with
        | zero =>
          rcases hinvK with ⟨sslL, RL, hle, hml, hQend⟩
          have hge : target.toNat ≤ sslL.srv.hs.read_buf_len.toNat := by
            simpa [BitVec.ule] using hle
          sym => fsteps
        | succ k' =>
          rcases hinvK with ⟨sslL, RL, hml, hstep⟩
          by_cases hle : target.ule sslL.srv.hs.read_buf_len = true
          · rw [ite_eq_left hle] at hstep
            have hge : target.toNat ≤ sslL.srv.hs.read_buf_len.toNat := by
              simpa [BitVec.ule] using hle
            sym => fsteps
          · rw [ite_eq_right hle] at hstep
            rcases hstep with ⟨bioL, bmL, R1L, RroL, hdisjL, hroL, hbrL, hm1L, hcall⟩
            clear hml
            have hltL : sslL.srv.hs.read_buf_len.toNat < target.toNat := by
              simp only [BitVec.ule, decide_eq_true_eq] at hle; omega
            let need := target - sslL.srv.hs.read_buf_len
            let ask : BitVec 32 :=
              if (2147483647#64 : BitVec 64).ult need then 2147483647#32
              else BitVec.setWidth 32 need
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
                refine FC.Head.wpRoInd_join_group (ts := [i32])
                  (fun (a, ()) ma => a = ask ∧ ma = ml) ?_ ?_
                · rintro _ ⟨a, ⟨⟩⟩ ma ⟨rfl, hmEq⟩
                  subst hmEq
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply FC.Head.head_wpRoInd_callInd rfl rfl
                      refine hDisp bioL.method bmL RroL hroL hbrL _ ma _ _
                        (hBrMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hcall)
                      rintro ⟨r, ⟨⟩⟩ m2 hr2; dsimp only at hr2
                      by_cases hr0 : r = 0#32
                      · subst hr0; rw [ite_eq_left rfl] at hr2; sym => fsteps
                      · rw [ite_eq_right hr0] at hr2
                        by_cases hrNeg : r.slt 0#32 = true
                        · rw [ite_eq_left hrNeg] at hr2
                          rcases hr2 with ⟨ssl2, R2, hm2, hQ2⟩
                          sym => fsteps; ftactic => framecalc
                        · rw [ite_eq_right hrNeg] at hr2
                          rcases hr2 with ⟨ssl2, bio2, R2, hm2, hnext⟩
                          let rn0 := BitVec.signExtend 64 r
                          let rn := if need.ult rn0 then need else rn0
                          sym =>
                            fstep; fstep; fstep
                            ftactic =>
                              refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hrNeg)
                                fun _ => ?_
                              sym =>
                                fstep; ftactic =>
                                  refine FC.Head.wpRoInd_join_group (ts := [i64])
                                    (fun (rnV, ()) m2' => rnV = rn ∧ m2' = m2) ?_ ?_
                                  · rintro _ ⟨rnV, ⟨⟩⟩ m2' ⟨rfl, hm2Eq⟩
                                    subst hm2Eq
                                    sym => fsteps_nogrp; ftactic =>
                                      rename_i m3 hm3
                                      let hs3 := { ssl2.srv.hs with
                                        read_buf_len := ssl2.srv.hs.read_buf_len + rn }
                                      let ssl3 := { ssl2 with srv := { ssl2.srv with hs := hs3 } }
                                      let bio3 := { bio2 with num_read := bio2.num_read + rn }
                                      have hm3' : (Eq (ssl3.At sslPtr) ⋆
                                          Eq (bio3.At ssl2.rbio) ⋆ R2) m3 := by
                                        dsimp only [ssl3, hs3, bio3, BSSL_SSL.At, BSSL_BIO.At]
                                        framecalc using hm3
                                      exact ih k' () m3 (Nat.lt_succ_self _) (hnext m3 hm3')
                                  · intro Jrn hJrn
                                    by_cases hgt : need.ult rn0 = true
                                    · have hgtN : need.toNat < rn0.toNat := by
                                        simpa [BitVec.ult] using hgt
                                      sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [rn]; rw [ite_eq_left hgt], rfl⟩
                                    · have hleN : rn0.toNat ≤ need.toNat := by
                                        simp only [BitVec.ult, decide_eq_true_eq] at hgt; omega
                                      sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [rn]; rw [ite_eq_right hgt], rfl⟩
                · intro Jask hJask
                  by_cases hbig : (2147483647#64 : BitVec 64).ult need = true
                  · have hbigN : 2147483647 < need.toNat := by simpa [BitVec.ult] using hbig
                    sym => fsteps; ftactic =>
                      exact ⟨by dsimp only [ask]; rw [ite_eq_left hbig]; rfl, rfl⟩
                  · have hleN : need.toNat ≤ 2147483647 := by
                      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hbig; omega
                    sym => fsteps; ftactic =>
                      exact ⟨by dsimp only [ask]; rw [ite_eq_right hbig], rfl⟩
      · intro JL hJL
        sym => fsteps_nogrp; ftactic => exact hJL n0 () m hinv0

/-- WP soundness proof for `ssl_fill_read_buf` against `sslFillReadBufSpec`. -/
public theorem ssl_fill_read_buf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {breadSpec : Spec [i64, i64, i32] [i32]}
    (hDisp : BioReadDispatch ro Ψ breadSpec) (hBrMono : breadSpec.Mono) :
    ∀ xs m Q X, sslFillReadBufSpec ro breadSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_fill_read_buf_body xs m Q X := by
  rintro ⟨sslPtr, target, ⟨⟩⟩ m Q X ⟨ssl, R, hm, hrest⟩
  by_cases hbad : ssl.srv.hs.read_buf = 0#64 ∨ ssl.srv.hs.read_buf_cap.ult target = true
  · dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
    rw [ite_eq_left hbad] at hrest
    rcases hbad with hrb0 | hcapLt
    · sym => fsteps; ftactic => framecalc
    · have hcapLtN : ssl.srv.hs.read_buf_cap.toNat < target.toNat := by
        simpa [BitVec.ult] using hcapLt
      by_cases hrb0 : ssl.srv.hs.read_buf = 0#64
      · sym => fsteps; ftactic => framecalc
      · sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right hbad] at hrest
    have hrbNe : ssl.srv.hs.read_buf ≠ 0#64 := fun h => hbad (Or.inl h)
    have hcapOk : target.toNat ≤ ssl.srv.hs.read_buf_cap.toNat := by
      have h : ¬ssl.srv.hs.read_buf_cap.ult target = true := fun x => hbad (Or.inr x)
      simp only [BitVec.ult, decide_eq_true_eq] at h; omega
    by_cases hdone : target.ule ssl.srv.hs.read_buf_len = true
    · dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
      rw [ite_eq_left hdone] at hrest
      have hge : target.toNat ≤ ssl.srv.hs.read_buf_len.toNat := by
        simpa [BitVec.ule] using hdone
      sym => fsteps
    · rw [ite_eq_right hdone] at hrest
      have hlt : ssl.srv.hs.read_buf_len.toNat < target.toNat := by
        simp only [BitVec.ule, decide_eq_true_eq] at hdone; omega
      by_cases hrbio0 : ssl.rbio = 0#64
      · dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
        rw [ite_eq_left hrbio0] at hrest
        sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hrbio0] at hrest
        rcases hrest with ⟨bio, R1, hm1, hrest1⟩
        clear hm
        by_cases hmeth0 : bio.method = 0#64
        · dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
          rw [ite_eq_left hmeth0] at hrest1
          sym => fsteps; ftactic => framecalc
        · rw [ite_eq_right hmeth0] at hrest1
          rcases hrest1 with ⟨bm, R_ro, hdisj, hro, hrest2⟩
          by_cases hbr0 : bm.bread = 0#64
          · dsimp only [Func.wpRoInd, ssl_fill_read_buf_body]
            rw [ite_eq_left hbr0] at hrest2
            sym => fsteps; ftactic => framecalc
          · rw [ite_eq_right hbr0] at hrest2
            rcases hrest2 with ⟨n0, hinv0⟩
            exact ssl_fill_read_buf_loop_wp ro Γ Ψ hDisp hBrMono sslPtr target m Q X
              ssl bio bm R1 R_ro hrbNe hcapOk hlt hrbio0 hmeth0 hdisj hro hbr0 hm1 n0 hinv0

#assert_std3 ssl_fill_read_buf_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
