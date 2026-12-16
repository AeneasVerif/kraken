/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# FrameCalc WP Proof of `aead_key_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
open scoped LeanQbe.T.FC

/-- WP soundness proof for `aead_key_init` against `aeadKeyInitSpec`. -/
public theorem aead_key_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, aeadKeyInitSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ aead_key_init_body xs m Q X := by
  rintro ⟨rawCtx, keyPtr, keyLen, wantLen, tagLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, aead_key_init_body, aeadKeyInitSpec] at hspec ⊢
  by_cases hbad : keyLen ≠ wantLen ∨ tagLen ≠ 16#64
  · rw [ite_eq_left hbad] at hspec; rcases hbad with hkn | htn
    · sym => fsteps_nogrp
    · by_cases hkeq : keyLen = wantLen
      · subst hkeq; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨key, R, hkl, hle32, hm, hread, hQ⟩
    have hkeq : keyLen = wantLen := Classical.byContradiction fun h => hbad (Or.inl h)
    have hteq : tagLen = 16#64 := Classical.byContradiction fun h => hbad (Or.inr h)
    subst hkeq hteq
    rcases sep_iff.mp hm with ⟨m0, mR, hu0, hd0, hreg0, hmR⟩
    have hmEq : (region rawCtx 560 ⋆ Eq mR) m := sep_iff.mpr ⟨m0, mR, hu0, hd0, hreg0, rfl⟩
    sym => fsteps_nogrp; tactic =>
      refine wpRoInd_call_m hZero ⟨Eq mR, by dsimp only [Arg.val]; exact hmEq, fun m1 hm1 => ?_⟩
      dsimp only [Arg.val] at hm1
      have hro1 : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅ := fun hd =>
        region_replace_preserves_ro_disj (List.length_replicate ..) hmEq hm1 hd
      have hsp : (region rawCtx key.length ⋆
          (Eq ((List.replicate (32 - key.length) 0).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
           cell64 (rawCtx + 32#64) 0#64 ⋆ cell64 (rawCtx + 40#64) 0#64 ⋆
           Eq ((List.replicate 512 0).At (rawCtx + 48#64)) ⋆ Eq mR)) m1 := by
        rw [show BitVec.toNat (560 : BitVec 64) = 560 from rfl,
          show (560 : Nat) = key.length + ((32 - key.length) + (8 + (8 + 512))) by omega,
          sep_rep_split _ key.length _ 0 (by omega),
          sep_rep_split _ (32 - key.length) _ 0 (by omega),
          sep_rep_split _ 8 _ 0 (by decide), sep_rep_split _ 8 _ 0 (by decide)] at hm1
        rw [show rawCtx + BitVec.ofNat 64 key.length + BitVec.ofNat 64 (32 - key.length) =
              rawCtx + 32#64 from by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show key.length + (32 - key.length) = 32
                by omega],
          show rawCtx + 32#64 + 8#64 = rawCtx + 40#64 from by rw [BitVec.add_assoc]; rfl,
          show rawCtx + 40#64 + 8#64 = rawCtx + 48#64 from by rw [BitVec.add_assoc]; rfl] at hm1
        rw [cell64_to_bytes_eq, cell64_to_bytes_eq,
          show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide]
        have hr := eq_At_to_region_sep (bs := List.replicate key.length 0) (n := key.length)
          (List.length_replicate ..) (by fperm hm1)
        fperm hr
      have hread1 : AeadFrameBytesReadable ro m1
          (Eq ((List.replicate (32 - key.length) 0).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
           cell64 (rawCtx + 32#64) 0#64 ⋆ cell64 (rawCtx + 40#64) 0#64 ⋆
           Eq ((List.replicate 512 0).At (rawCtx + 48#64)) ⋆ Eq mR) keyPtr key := by
        rcases hread with hram | ⟨hdm, hroK⟩
        · exact aeadFrameBytes_weaken_sep (Or.inl fun mr hmr => hmr ▸ hram mR hmR)
        · exact Or.inr ⟨hro1 hdm, hroK⟩
      refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨key, _, hkl,
        by dsimp only [Arg.val]; rw [← hkl]; exact hsp,
        hread1, fun m2 hm2 => ?_⟩))
      dsimp only [Arg.val] at hm2
      sym => fsteps_nogrp; tactic =>
        rename_i m_end hm_after
        have hm_end' : (AeadStateMem key rawCtx ⋆ Eq mR) m_end := by
          dsimp only [AeadStateMem]
          rw [show BitVec.ofNat 64 key.length = keyLen by rw [hkl]; simp] at hm_after ⊢
          fperm hm_after
        exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => h ▸ hmR) hm_end'

#assert_std3 aead_key_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
