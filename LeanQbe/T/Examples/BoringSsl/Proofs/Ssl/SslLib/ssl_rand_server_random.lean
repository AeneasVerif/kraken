/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `ssl_rand_server_random` (RFC 8446 §4.1.3 HRR Sentinel Guard)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

/-- WP soundness proof for `ssl_rand_server_random` against `sslRandServerRandomSpec`:
draws up to 4 non-zero 32-byte server randoms via `ssl_rand_bytes_nonzero`, rejects accidental
RFC 8446 §4.1.3 `kHelloRetryRequest` collision via constant-time `bssl_ct_memeq`, and scrubs
`out32` on failure. -/
public theorem ssl_rand_server_random_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRandNz : Γ.Has "ssl_rand_bytes_nonzero" sslRandBytesNonzeroSpec)
    (hCtMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hHrrRo : ∃ (pHrr : BitVec 64) (R_ro : Mem 64 → Prop),
      ro.addr "k_ssl_hrr_random" = some pHrr ∧ (Eq (kHelloRetryRequest.At pHrr) ⋆ R_ro) ro.mem) :
    ∀ xs m Q X, sslRandServerRandomSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_rand_server_random_body xs m Q X := by
  rintro ⟨sslPtr, out32Ptr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, ssl_rand_server_random_body, sslRandServerRandomSpec] at hpre ⊢
  obtain ⟨pHrr, R_ro, hpHrr, hroHrr⟩ := hHrrRo
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre
    refine aead_wpRoInd_loop1 (ts := [i32])
      (fun n xs ml => n = 0 ∧ xs.1 = 0#32 ∧ m = ml) ?_ ?_
    · rintro J _ ⟨att, ⟨⟩⟩ ml _ ⟨_, rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_call_m hRandNz ?_
        dsimp only [sslRandBytesNonzeroSpec, vals, Arg.val]; rw [ite_eq_left rfl]
        sym => fsteps_nogrp
    · intro J hJ; exact hJ 0 (0#32, ()) m ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R0, hm0, hrest⟩
    by_cases hbad : ssl.rand_fn = 0#64 ∨ out32Ptr = 0#64
    · rw [ite_eq_left hbad] at hrest
      refine aead_wpRoInd_loop1 (ts := [i32])
        (fun n xs ml => n = 0 ∧ xs.1 = 0#32 ∧ m = ml) ?_ ?_
      · rintro J _ ⟨att, ⟨⟩⟩ ml _ ⟨_, rfl, rfl⟩
        sym => fsteps_nogrp; ftactic =>
          refine wpRoInd_call_m hRandNz ?_
          dsimp only [sslRandBytesNonzeroSpec, vals, Arg.val]; rw [ite_eq_right hs0]
          refine ⟨ssl, R0, hm0, ?_⟩
          rw [ite_eq_left (by rcases hbad with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
          sym => fsteps_nogrp
      · intro J hJ; exact hJ 0 (0#32, ()) m ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hbad] at hrest
      rcases hrest with ⟨R, hdisj, hm, hOk, hErr⟩
      have hfnNe : ssl.rand_fn ≠ 0#64 := fun h => hbad (Or.inl h)
      have houtNe : out32Ptr ≠ 0#64 := fun h => hbad (Or.inr h)
      clear hm0
      let hmR := sep_carry_ro_disj_w hdisj hm
      obtain ⟨initBs, hinitL, hdInit, hmInit⟩ : ∃ bs : List UInt8, bs.length = 32 ∧
          (bs.At out32Ptr).inter ro.mem = ∅ ∧
          (Eq (ssl.At sslPtr) ⋆ Eq (bs.At out32Ptr) ⋆ withRoDisj R ro.mem) m := by
        obtain ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, h2, hdp, _⟩ := inter_ro_sep_elim hdisj
          (by fperm hmR : (region out32Ptr 32 ⋆ _) m)
        exact ⟨bs, hl, hdp, by have h := sep_iff.mpr ⟨bs.At out32Ptr, m2, hu, hd, rfl, h2⟩
                               fperm h⟩
      have hdSsl : (ssl.toBytes.At sslPtr).inter ro.mem = ∅ := by
        obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
          (by fperm hmR : (Eq (ssl.At sslPtr) ⋆ _) m)
        dsimp only [BSSL_SSL.At] at hmp; exact hmp ▸ hdp
      refine aead_wpRoInd_loop1 (ts := [i32])
        (fun n xs ml => xs.1.toNat ≤ 4 ∧ n = 4 - xs.1.toNat ∧
          ∃ curBs : List UInt8, curBs.length = 32 ∧
            (Eq (ssl.At sslPtr) ⋆ Eq (curBs.At out32Ptr) ⋆ withRoDisj R ro.mem) ml) ?_ ?_
      · rintro J n ⟨att, ⟨⟩⟩ ml ih ⟨hattLe, hn, curBs, hcurL, hml⟩
        dsimp only at hattLe hn
        by_cases hlt : att.toNat < 4
        · sym =>
            fsteps_nogrp; ftactic =>
              have hmlReg : (Eq (ssl.At sslPtr) ⋆ region out32Ptr 32 ⋆ withRoDisj R ro.mem) ml := by
                have h1 := eq_At_to_region_sep hcurL
                  (by fperm hml : (Eq (curBs.At out32Ptr) ⋆ _) ml)
                fperm h1
              refine wpRoInd_call_m hRandNz ?_
              dsimp only [sslRandBytesNonzeroSpec, vals, Arg.val]; rw [ite_eq_right hs0]
              refine ⟨ssl, region out32Ptr 32 ⋆ withRoDisj R ro.mem, by fperm hmlReg, ?_⟩
              rw [ite_eq_right (by intro h; rcases h with h | h | h
                                   exact hfnNe h; exact houtNe h; exact absurd h (by decide))]
              refine ⟨withRoDisj R ro.mem, by simpa using hmlReg, ?_, ?_⟩
              · intro ent m1 hentL hnz hm1
                have hent32 : ent.length = 32 := by simpa using hentL
                have hdM1 : m1.inter ro.mem = ∅ :=
                  inter_ro_sep_of (by fperm hm1 :
                    (Eq (ssl.At sslPtr) ⋆ (Eq (ent.At out32Ptr) ⋆ withRoDisj R ro.mem)) m1)
                    (fun _ h => by dsimp only [BSSL_SSL.At] at h; exact h ▸ hdSsl)
                    (fun _ h => inter_ro_sep_of h
                      (fun _ h => h ▸ inter_ro_bytes_same_len (by omega) hdInit)
                      (fun _ h => h.2))
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine wpRoInd_call_m hCtMemeq ?_
                    dsimp only [bsslCtMemeqSpec, vals, Arg.val]
                    refine ⟨ent, kHelloRetryRequest, by simpa using hent32, rfl,
                      Or.inl ⟨Eq (ssl.At sslPtr) ⋆ withRoDisj R ro.mem, by fperm hm1⟩,
                      Or.inr ⟨hdM1, R_ro,
                        by rw [show pHrr + BitVec.signExtend 64 (0 : BitVec 32) = pHrr by simp]
                           exact hroHrr⟩, ?_⟩
                    by_cases hEqHrr : ent = kHelloRetryRequest
                    · rw [ite_eq_left hEqHrr]
                      sym => fsteps_nogrp; ftactic =>
                        have hatt1 : (att + 1#32).toNat = att.toNat + 1 := by wnf; omega
                        exact ih (4 - (att.toNat + 1)) (att + 1#32, ()) m1 (by omega)
                          ⟨by dsimp only; rw [hatt1]; omega,
                            by dsimp only; rw [hatt1], ent, hent32, hm1⟩
                    · rw [ite_eq_right hEqHrr]
                      sym => fsteps_nogrp; ftactic =>
                        exact hOk ent m1 hent32 hnz hEqHrr (sep_drop_ro_perm
                          (by fperm hm1 : ((Eq (ssl.At sslPtr) ⋆ Eq (ent.At out32Ptr)) ⋆ _) m1)
                          fun h => by fperm h)
              · intro m1 hm1
                sym => fsteps_nogrp; ftactic =>
                  exact hErr m1 (sep_drop_ro_perm
                    (by fperm hm1 :
                      ((Eq (ssl.At sslPtr) ⋆ Eq ((List.replicate 32 0).At out32Ptr)) ⋆ _) m1)
                    fun h => by fperm h)
        · have hatt4 : att.toNat = 4 := by omega
          sym =>
            fsteps_nogrp; ftactic =>
              have hmlReg : (region out32Ptr 32 ⋆ (Eq (ssl.At sslPtr) ⋆ R)) ml :=
                sep_drop_ro_perm (by fperm hml :
                  ((Eq (curBs.At out32Ptr) ⋆ Eq (ssl.At sslPtr)) ⋆ _) ml)
                  fun h => sep_mono (fun _ (hx : _ = _) => ⟨curBs, hcurL, hx.symm⟩) (by fperm h)
              refine wpRoInd_call_m hMemzero ?_
              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
              refine ⟨Eq (ssl.At sslPtr) ⋆ R, by simpa using hmlReg, fun mZ hmZ => ?_⟩
              sym => fsteps_nogrp; ftactic => exact hErr mZ (by fperm hmZ)
      · intro J hJ
        dsimp only [wpRoInd, vals, Arg.val]
        exact hJ 4 (0#32, ()) m ⟨by decide, rfl, initBs, hinitL, hmInit⟩

#assert_std3 ssl_rand_server_random_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
