/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr

/-!
# WP Soundness Proof for `bn_int_len` (`Runtime.Proofs.BigNum.bn_int_len`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `bn_int_len` against `bnIntLenSpec`. -/
public theorem bn_int_len_wp (Γ : Env) :
    ∀ xs m Q X, bnIntLenSpec xs m Q X → Func.wp Γ bn_int_len.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hQ⟩
  dsimp only [Func.wp, bn_int_len, bn_int_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hne : (a &&& 1#64) ≠ 0#64 := by bv_omega
        obtain ⟨hsm, rfl⟩ := intRep_small_of_odd hrep hne
        by_cases hv0 : val = 0
        · subst hv0
          sym => fsteps
        · have hs1 := (intSmallEnc_sshiftRight1 hsm.1 hsm.2).2
          have hna : val.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
          have hlt : val.natAbs < 2 ^ 64 := by omega
          rw [limbLenNat_eq_one (by omega) hlt] at hQ
          have hnz : BitVec.ofInt 64 val ≠ 0#64 := by
            intro h0
            have h1 := congrArg BitVec.toInt h0
            rw [BitVec.toInt_ofInt, show (0#64 : BitVec 64).toInt = 0 from rfl] at h1
            unfold Int.bmod at h1
            have hpow : (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
            rw [hpow] at h1
            dsimp only at h1
            split at h1 <;> omega
          rw [hs1]
          sym => fsteps
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by bv_omega
        have hbig : ¬ (-2 ^ 62 ≤ val ∧ val < 2 ^ 62) := intRep_big_of_even hrep hev
        simp only [intRep, hbig, ↓reduceIte] at hrep
        obtain ⟨_, obj, hIn, haddr, hwf, htag, _, hsz, hpos, _, htrim, hval, _⟩ := hrep
        obtain ⟨idx, hlt, heq, hlen, hlt64, hmeta, hmF⟩ :=
          mpz_focus_meta hIn haddr hwf htag hsz.symm (by omega) htrim hval hm
        sym =>
          fsteps
          ftactic =>
            change Q (obj.mpzMeta >>> 32#64, ()) m
            rw [hmeta, ← hlen]
            exact hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
