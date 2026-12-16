/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.Basic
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
# FrameCalc WP Proof of `bssl_md_sha256_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_md_sha256_init` against `bsslMdSha256InitSpec`. -/
public theorem bssl_md_sha256_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hIv : Γ.Has "sha256_init_iv" HmacHkdf.sha256InitIvSpec) :
    ∀ xs m Q X, bsslMdSha256InitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha256_init_body xs m Q X := by
  rintro ⟨rawCtx, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpRoInd, bssl_md_sha256_init_body]
  refine wpRoInd_call_m hZero ⟨R, by dsimp only [Arg.val]; exact hm, fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1
  have hsp : (Eq ((List.replicate 32 (0 : UInt8)).At rawCtx) ⋆
      cell (t := i32) (rawCtx + 32#64) 0#32 ⋆ cell (t := i32) (rawCtx + 36#64) 0#32 ⋆
      Eq ((List.replicate 64 (0 : UInt8)).At (rawCtx + 40#64)) ⋆
      cell (t := i32) (rawCtx + 104#64) 0#32 ⋆ cell (t := i32) (rawCtx + 108#64) 0#32 ⋆ R)
      m1 := by
    rw [show BitVec.toNat (112 : BitVec 64) = 32 + (4 + (4 + (64 + (4 + 4)))) from rfl,
      sep_rep_split _ 32 _ 0 (by decide), sep_rep_split _ 4 _ 0 (by decide),
      sep_rep_split _ 4 _ 0 (by decide), sep_rep_split _ 64 _ 0 (by decide),
      sep_rep_split _ 4 _ 0 (by decide)] at hm1
    simp only [BitVec.add_assoc] at hm1
    rw [show (32#64 : BitVec 64) + 4#64 = 36#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + 4#64) = 40#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + (4#64 + 64#64)) = 104#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + (4#64 + (64#64 + 4#64))) = 108#64 from rfl] at hm1
    rw [cell_i32_to_bytes_eq, cell_i32_to_bytes_eq, cell_i32_to_bytes_eq,
      cell_i32_to_bytes_eq, int_toBytes4_zero]; fperm hm1
  have hm1r := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32) rfl (by fperm hsp)
  refine wpRoInd_call_m hIv ⟨_, hm1r, fun m2 hm2 => ?_⟩
  dsimp only [Arg.val] at hm2
  sym => fsteps_nogrp; tactic =>
    rename_i hm_after; dsimp only [BsslSha256CtxMem, List.length_nil]
    have hreg := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64) rfl (by fperm hm_after)
    rw [show HmacHkdf.sha256Tail [] = [] from rfl, eq_nil_At_eq_emp,
      show (0 : Nat) * 8 = 0 from rfl, show (0 : Nat) / 2 ^ 32 = 0 from rfl,
      show (0 : Nat) % 64 = 0 from rfl, show (64 : Nat) - 0 = 64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, show BitVec.ofNat 32 0 = 0#32 from rfl,
      BitVec.add_zero]; fperm hreg

#assert_std3 bssl_md_sha256_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
