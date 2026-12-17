/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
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
# FrameCalc V2.9 WP Proof of `bio_ssl_bread`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

private theorem bv32_clear_0f (x : BitVec 32) :
    (x &&& 4294967280#32) = x &&& ~~~0x0f#32 := rfl

private theorem bv32_or_09 (x : BitVec 32) : (x ||| 1#32 ||| 8#32) = x ||| 0x09#32 := by
  rw [BitVec.or_assoc]; rfl

private theorem bv32_or_0a (x : BitVec 32) : (x ||| 2#32 ||| 8#32) = x ||| 0x0a#32 := by
  rw [BitVec.or_assoc]; rfl

private theorem bv32_or_0c (x : BitVec 32) : (x ||| 4#32 ||| 8#32) = x ||| 0x0c#32 := by
  rw [BitVec.or_assoc]; rfl

/-- WP soundness proof for `bio_ssl_bread` against `bioSslBreadSpec`. -/
public theorem bio_ssl_bread_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {readSpec : Spec [i64, i64, i32] [i32]} {getErrSpec : Spec [i64, i32] [i32]}
    (hRead : Γ.Has "bssl_ssl_read" readSpec) (hReadMono : readSpec.Mono)
    (hErr : Γ.Has "bssl_ssl_get_error" getErrSpec) (hErrMono : getErrSpec.Mono) :
    ∀ xs m Q X, bioSslBreadSpec readSpec getErrSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_ssl_bread_body xs m Q X := by
  rintro ⟨b, outPtr, outl, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_ssl_bread_body, bioSslBreadSpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bsslBio_At_eq_cells] at hm
    by_cases hp : bio.ptr = 0#64
    · rw [ite_eq_left hp] at hrest; sym => fsteps_nogrp
    · rw [ite_eq_right hp] at hrest
      sym =>
        fsteps_nogrp; ftactic =>
          rename_i m0 hm0
          have hm0' : (Eq (({ bio with flags := bio.flags &&& ~~~0x0f#32 }).At b) ⋆ R) m0 := by
            rw [bsslBio_At_eq_cells]; rw [bv32_clear_0f] at hm0; fperm hm0
          refine wpRoInd_call_m hRead
            (hReadMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 hm0'))
          rintro ⟨ret, ⟨⟩⟩ m1 hGet
          refine wpRoInd_call_m hErr
            (hErrMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hGet)
          rintro ⟨err, ⟨⟩⟩ m2 ⟨bio2, R2, hm2, hQ⟩
          rw [bsslBio_At_eq_cells] at hm2
          dsimp only [bioSslReadRetryUpdate] at hQ
          by_cases h2 : err = 2#32
          · subst h2; rw [ite_eq_left rfl] at hQ
            sym => fsteps; ftactic =>
              rename_i m3 hm3
              rw [bsslBio_At_eq_cells, ← bv32_or_09]; fperm hm3
          · rw [ite_eq_right h2] at hQ
            by_cases h3 : err = 3#32
            · subst h3; rw [ite_eq_left rfl] at hQ
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                rw [bsslBio_At_eq_cells, ← bv32_or_0a]; fperm hm3
            · rw [ite_eq_right h3] at hQ
              by_cases h8 : err = 8#32
              · subst h8; rw [ite_eq_left rfl] at hQ
                sym => fsteps; ftactic =>
                  rename_i m3 hm3
                  rw [bsslBio_At_eq_cells, ← bv32_or_0c]; fperm hm3
              · rw [ite_eq_right h8] at hQ
                by_cases h7 : err = 7#32
                · subst h7; rw [ite_eq_left rfl] at hQ
                  sym => fsteps; ftactic =>
                    rename_i m3 hm3
                    rw [bsslBio_At_eq_cells, ← bv32_or_0c]; fperm hm3
                · rw [ite_eq_right h7] at hQ
                  sym => fsteps; ftactic =>
                    rw [bsslBio_At_eq_cells]; exact hm2

#assert_std3 bio_ssl_bread_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl
