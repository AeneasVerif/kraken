/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRefine
import LeanQbe.T.Examples.Flint.Proofs.QqbarFactor
import LeanQbe.T.Examples.Flint.Proofs.QqbarSqfree
import LeanQbe.T.Examples.Flint.Proofs.QqbarQuad
import LeanQbe.T.Examples.Flint.Proofs.QqbarEqual
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlg
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdMain
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCyc
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewton
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyComposed
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyComposedOps
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyModule
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Wf
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Dependency & Namespace Bridges for `Proofs/QqbarModule.lean` (`Proofs/QqbarDepsBridge.lean`)

Provides:
* `qqbarAllocZpWideSpecMod` & `fmpzPolyEvaluateFmpqCapSpecMod` plus private-import re-exports of
  the `QqbarFactor`/`QqbarSqfree`/`QqbarQuad`/`QqbarEqual` WP theorems (isolating `QqbarFactor`'s
  `qqbarAllocZpWideSpecF` from `QqbarScale`'s identical definition).
* `Spec.Le` bridges from `FmpqMatFull`'s `br{Add,Mul}OomAliasSpec` to
  `QqbarDeps.br{Add,Mul}OomSpec`.
  * `flintFmpzPolyQqbarSpecs`: `36`-row `fmpz_poly` spec table adding `QqbarDeps` `Cap`/`Ptrs`
    modes via `Spec.or`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum.Proofs
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps

@[expose] public section

/-- Module-level copy of `qqbarAllocZpWideSpecF` (`cap.toNat < 2 ^ 60`), definitionally identical
to both `QqbarFactor.qqbarAllocZpWideSpecF` and `QqbarScale.qqbarAllocZpWideSpecF`. -/
def qqbarAllocZpWideSpecMod : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ cap.toNat < 2 ^ 60 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (24 + 8 * c) ∧
        ∃ ws : List (BitVec 64), ws.length = c ∧
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- Module-level copy of `fmpzPolyEvaluateFmpqCapSpec` (capacity/domain-preserving read-only `p`),
definitionally identical to `QqbarFactor.fmpzPolyEvaluateFmpqCapSpec`. -/
def fmpzPolyEvaluateFmpqCapSpecMod : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot resPtr ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' resPtr (evalZPoly P x) ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot resPtr ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (0#64, ()) m')

/-- Domain- and capacity-preserving `fmpz_poly_power_sums_naive` contract. -/
def fmpzPolyPowerSumsNaiveDomSpecMod : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, psPtr, monicPtr, maxK, ()) m Q _ =>
    ∃ (st : PoolState) (M : FmpzPoly) (allocM : Nat) (dM : BitVec 64 → Prop)
      (psWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ maxK.toNat + 1 ≤ psWs.length ∧ psWs.length < 2 ^ 58 ∧
      (BiPool.At poolPtr st ⋆ array64 psPtr psWs ⋆
       WithDom (FmpzPolyAtCap st monicPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (psWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → psWs'.length = psWs.length →
        (rc = 1#64 → 2 ≤ M.length → ∀ psZs : List Int, psZs.length = maxK.toNat + 1 →
          BigIntListDenotes st' (psWs'.take (maxK.toNat + 1)) psZs →
          (∀ k, k ≤ maxK.toNat → psZs.getD k 0 = zPolyPowerSumSpec M k) →
          (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆
           WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆
          WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (0#64, ()) m')

/-- Domain-preserving `fmpz_poly_power_sums_to_poly` contract. -/
def fmpzPolyPowerSumsToPolyDomSpecMod : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, psPtr, deg, ()) m Q _ =>
    ∃ (st : PoolState) (psHs : List (BitVec 64)) (psZs : List Int) (cap : Nat)
      (dOut : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ 1 ≤ deg.toNat ∧ deg.toNat + 1 ≤ psHs.length ∧ psHs.length < 2 ^ 58 ∧
      psZs.length = deg.toNat + 1 ∧ BigIntListDenotes st (psHs.take (deg.toNat + 1)) psZs ∧
      (BiPool.At poolPtr st ⋆ WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
       array64 psPtr psHs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ Out : FmpzPoly, Out.length = deg.toNat + 1 → Out.getD deg.toNat 0 = 1 →
          (∀ k, 1 ≤ k → k ≤ deg.toNat →
            let acc := psZs.getD k 0 + zPolyIntSumSpec (fun j =>
              Out.getD (deg.toNat - (j + 1)) 0 * psZs.getD (k - (j + 1)) 0) (k - 1)
            Out.getD (deg.toNat - k) 0 = (-acc).ediv (k : Int)) →
          (BiPool.At poolPtr st' ⋆ WithDom (FmpzPolyAtCap st' outPtr Out cap) dOut ⋆
           array64 psPtr psHs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (BiPool.At poolPtr st' ⋆ WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
          array64 psPtr psHs ⋆ R) m' → Q (0#64, ()) m')

/-- Domain-preserving in-place `fmpz_poly_mulmod_monic` contract (`res = a`). -/
def fmpzPolyMulmodMonicInplaceADomSpecMod : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M A B : FmpzPoly)
      (allocM : Nat) (dM : BitVec 64 → Prop) (aHs bHs : List (BitVec 64)) (R : Mem 64 → Prop),
      resPtr = aPtr ∧ st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      aHs.length = d ∧ bHs.length = d ∧ A.length = d ∧ B.length = d ∧
      BigIntListDenotes st aHs A ∧ BigIntListDenotes st bHs B ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 aPtr aHs ⋆
       array64 bPtr bHs ⋆ WithDom (FmpzPolyAtCap st monicPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (aHs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → aHs'.length = d →
        (rc = 1#64 → ∀ Res Qp : FmpzPoly, Res.length = d → BigIntListDenotes st' aHs' Res →
          zPolyMul A B = zPolyAdd (zPolyMul Qp M) Res →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
           array64 bPtr bHs ⋆ WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
          array64 bPtr bHs ⋆ WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' →
            Q (0#64, ()) m')

/-- Domain-preserving squaring `fmpz_poly_mulmod_monic` contract (`res = a = b`). -/
def fmpzPolyMulmodMonicSqDomSpecMod : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M A : FmpzPoly)
      (allocM : Nat) (dM : BitVec 64 → Prop) (aHs : List (BitVec 64)) (R : Mem 64 → Prop),
      resPtr = aPtr ∧ bPtr = aPtr ∧ st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      aHs.length = d ∧ A.length = d ∧ BigIntListDenotes st aHs A ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 aPtr aHs ⋆
       WithDom (FmpzPolyAtCap st monicPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (aHs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → aHs'.length = d →
        (rc = 1#64 → ∀ Res Qp : FmpzPoly, Res.length = d → BigIntListDenotes st' aHs' Res →
          zPolyMul A A = zPolyAdd (zPolyMul Qp M) Res →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
           WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
          WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (0#64, ()) m')

/-- Extended `36`-row `fmpz_poly` spec table adding the `QqbarDeps` `Cap`/`Ptrs`/`Dom` modes via
`Spec.or` while preserving every row of `flintFmpzPolyFullSpecs`. -/
def flintFmpzPolyQqbarSpecs : List SpecEntry :=
  [ ⟨"fmpz_poly_arena_alloc", [i64, i64], [i64], fmpzPolyArenaAllocSpec, false⟩
  , ⟨"fmpz_poly_fit_length", [i64, i64, i64], [i64], fmpzPolyFitLengthSpec, false⟩
  , ⟨"fmpz_poly_pow_bi", [i64, i64, i64], [i64], fmpzPolyPowBiSpec, false⟩
  , ⟨"fmpz_poly_normalise", [i64], [], fmpzPolyNormaliseFullSpec, false⟩
  , ⟨"fmpz_poly_zero", [i64], [], fmpzPolyZeroSpec, false⟩
  , ⟨"fmpz_poly_one", [i64, i64], [i64], fmpzPolyOneSpec, false⟩
  , ⟨"fmpz_poly_set_si", [i64, i64, i64], [i64], fmpzPolySetSiSpec, false⟩
  , ⟨"fmpz_poly_set", [i64, i64, i64], [i64], fmpzPolySetFullSpec, false⟩
  , ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩
  , ⟨"fmpz_poly_equal", [i64, i64, i64], [i64], fmpzPolyEqualSpec, false⟩
  , ⟨"fmpz_poly_neg", [i64, i64, i64], [i64], fmpzPolyNegFullSpec, false⟩
  , ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64],
      fmpzPolyAddSpec.or QqbarDeps.fmpzPolyAddCapSpec, false⟩
  , ⟨"fmpz_poly_sub", [i64, i64, i64, i64], [i64], fmpzPolySubSpec, false⟩
  , ⟨"fmpz_poly_scalar_mul_fmpz", [i64, i64, i64, i64], [i64],
      fmpzPolyScalarMulFmpzFullSpec, false⟩
  , ⟨"fmpz_poly_scalar_divexact_fmpz", [i64, i64, i64, i64], [i64],
      fmpzPolyScalarDivexactFmpzFullSpec, false⟩
  , ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64],
      fmpzPolyMulSpec.or QqbarDeps.fmpzPolyMulCapSpec, false⟩
  , ⟨"fmpz_poly_content", [i64, i64], [i64], fmpzPolyContentFullSpec, false⟩
  , ⟨"fmpz_poly_primitive_part", [i64, i64, i64], [i64], fmpzPolyPrimitivePartFullSpec, false⟩
  , ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64],
      fmpzPolyDerivativeSpec.or QqbarDeps.fmpzPolyDerivativeCapSpec, false⟩
  , ⟨"fmpz_poly_pseudo_rem", [i64, i64, i64, i64], [i64], fmpzPolyPseudoRemFullSpec, false⟩
  , ⟨"fmpz_poly_divexact", [i64, i64, i64, i64], [i64], fmpzPolyDivexactFullSpec, false⟩
  , ⟨"fmpz_poly_nmod_pow", [i64, i64, i64], [i64], fmpzPolyNmodPowSpec, false⟩
  , ⟨"fmpz_poly_is_prime31", [i64], [i64], fmpzPolyIsPrime31Spec, false⟩
  , ⟨"fmpz_poly_bi_mod_p", [i64, i64, i64, i64, i64], [i64], fmpzPolyBiModPSpec, false⟩
  , ⟨"fmpz_poly_nmod_gcd", [i64, i64, i64, i64, i64], [i64], fmpzPolyNmodGcdSpec, false⟩
  , ⟨"fmpz_poly_gcd_modular", [i64, i64, i64, i64], [i64], fmpzPolyGcdModularSpec, false⟩
  , ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64],
      fmpzPolyGcdSpec.or QqbarDeps.fmpzPolyGcdCapSpec, false⟩
  , ⟨"fmpz_poly_inflate", [i64, i64, i64, i64], [i64], fmpzPolyInflateFullSpec, false⟩
  , ⟨"fmpz_poly_cyclotomic", [i64, i64, i64], [i64],
      fmpzPolyCyclotomicSpec.or QqbarDeps.fmpzPolyCyclotomicPtrsSpec, false⟩
  , ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64],
      fmpzPolyEvaluateFmpqSpec.or fmpzPolyEvaluateFmpqCapSpecMod, false⟩
  , ⟨"fmpz_poly_resultant", [i64, i64, i64], [i64], fmpzPolyResultantSpec, false⟩
  , ⟨"fmpz_poly_power_sums_naive", [i64, i64, i64, i64], [i64],
      fmpzPolyPowerSumsNaiveSpec.or fmpzPolyPowerSumsNaiveDomSpecMod, false⟩
  , ⟨"fmpz_poly_power_sums_to_poly", [i64, i64, i64, i64], [i64],
      fmpzPolyPowerSumsToPolySpec.or fmpzPolyPowerSumsToPolyDomSpecMod, false⟩
  , ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64],
      fmpzPolyMulmodMonicSpec.or
        (fmpzPolyMulmodMonicInplaceADomSpecMod.or fmpzPolyMulmodMonicSqDomSpecMod), false⟩
  , ⟨"fmpz_poly_composed_pow_monic", [i64, i64, i64, i64], [i64],
      fmpzPolyComposedPowMonicSpec.or QqbarDeps.fmpzPolyComposedPowMonicPtrsSpec, false⟩
  , ⟨"fmpz_poly_composed_op_monic", [i64, i64, i64, i64, i64], [i64],
      fmpzPolyComposedOpMonicSpec.or QqbarDeps.fmpzPolyComposedOpMonicPtrsSpec, false⟩
  ]

end

/-! ## 1. `BigRat` OOM `Spec.Le` Bridges (`FmpqMatFull` → `QqbarDeps`) -/

private theorem qdb_sep_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := by framecalc using h
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  exact eq_empty_iff_forall_not_mem.mp hd12 p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

private theorem qdb_bigRat_slot_ne_atRat {st : PoolState} {p q : BitVec 64} {v : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.AtRat st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hm' : (BigRat.Slot p ⋆ (BigRat.AtRat st p v ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, ⟨w0, w1, hs⟩, hm2⟩
  rcases sep_iff.mp hm2 with ⟨m21, m22, hu2, hd2, ⟨_, _, ha, _, _⟩, hr⟩
  have h1 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hs, sep_iff.mpr ⟨m21, m22, hu2, hd2, ha, hr⟩⟩
  exact qdb_sep_cell64_disjoint (by framecalc using h1 : (cell64 p w0 ⋆ cell64 p _ ⋆ _) m)

private theorem qdb_bigRat_atRat_ne_atRat {st : PoolState} {p q : BitVec 64} {vp vq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st p vp ⋆ BigRat.AtRat st q vq ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hm' : (BigRat.AtRat st p vp ⋆ (BigRat.AtRat st p vq ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hd, ⟨_, _, ha1, _, _⟩, hm2⟩
  rcases sep_iff.mp hm2 with ⟨m21, m22, hu2, hd2, ⟨_, _, ha2, _, _⟩, hr⟩
  have h1 : ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆
      ((cell64 p _ ⋆ cell64 (p + 8#64) _) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ha1, sep_iff.mpr ⟨m21, m22, hu2, hd2, ha2, hr⟩⟩
  exact qdb_sep_cell64_disjoint (by framecalc using h1 : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)

public section

theorem flintFmpzPolyQqbarSpecs_sigs :
    flintFmpzPolyQqbarSpecs.map SpecEntry.sig = flintFmpzPoly_fns.map Fn.sig := rfl

theorem sat_fmpzPolyFullSpecs_of_qqbar {Γ : Env} (h : Γ.Sat flintFmpzPolyQqbarSpecs) :
    Γ.Sat flintFmpzPolyFullSpecs := by
  intro e he
  simp only [flintFmpzPolyFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_add", [i64, i64, i64, i64], [i64],
          fmpzPolyAddSpec.or QqbarDeps.fmpzPolyAddCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_mul", [i64, i64, i64, i64], [i64],
          fmpzPolyMulSpec.or QqbarDeps.fmpzPolyMulCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64],
          fmpzPolyDerivativeSpec.or QqbarDeps.fmpzPolyDerivativeCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64],
          fmpzPolyGcdSpec.or QqbarDeps.fmpzPolyGcdCapSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_cyclotomic", [i64, i64, i64], [i64],
          fmpzPolyCyclotomicSpec.or QqbarDeps.fmpzPolyCyclotomicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64],
          fmpzPolyEvaluateFmpqSpec.or fmpzPolyEvaluateFmpqCapSpecMod, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact h _ (by simp [flintFmpzPolyQqbarSpecs])
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_power_sums_naive", [i64, i64, i64, i64], [i64],
          fmpzPolyPowerSumsNaiveSpec.or fmpzPolyPowerSumsNaiveDomSpecMod, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_power_sums_to_poly", [i64, i64, i64, i64], [i64],
          fmpzPolyPowerSumsToPolySpec.or fmpzPolyPowerSumsToPolyDomSpecMod, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64],
          fmpzPolyMulmodMonicSpec.or
            (fmpzPolyMulmodMonicInplaceADomSpecMod.or fmpzPolyMulmodMonicSqDomSpecMod), false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_composed_pow_monic", [i64, i64, i64, i64], [i64],
          fmpzPolyComposedPowMonicSpec.or QqbarDeps.fmpzPolyComposedPowMonicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left
  · exact (Env.Sat.has_of_noExit_false h
      (by simp [flintFmpzPolyQqbarSpecs] :
        ⟨"fmpz_poly_composed_op_monic", [i64, i64, i64, i64, i64], [i64],
          fmpzPolyComposedOpMonicSpec.or QqbarDeps.fmpzPolyComposedOpMonicPtrsSpec, false⟩ ∈
            flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_left

theorem brAddOomAliasSpec_le_qqbar : Spec.Le QqbarDeps.brAddOomSpec brAddOomAliasSpec := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  have hoa : out ≠ a := qdb_bigRat_slot_ne_atRat
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  have hob : out ≠ b := qdb_bigRat_slot_ne_atRat
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ _) m)
  have hab : a ≠ b := qdb_bigRat_atRat_ne_atRat
    (by framecalc using hm : (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ _) m)
  refine ⟨st, qa, qb, R, hwf, ?_, fun rc st' m' h01 hwf' hExt =>
    ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · unfold BigRatBinPre; simp only [hoa, hob, hab, ↓reduceIte]; framecalc using hm
  · unfold BigRatBinPost BigRatBinRest at hm'; simp only [hoa, hob, hab, ↓reduceIte] at hm'
    exact (hQ rc st' m' h01 hwf' hExt).1 h1 (by framecalc using hm')
  · unfold BigRatBinFail BigRatBinRest at hm'; simp only [hoa, hob, hab, ↓reduceIte] at hm'
    exact (hQ rc st' m' h01 hwf' hExt).2 h0 (by framecalc using hm')

theorem brMulOomAliasSpec_le_qqbar : Spec.Le QqbarDeps.brMulOomSpec brMulOomAliasSpec := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  have hoa : out ≠ a := qdb_bigRat_slot_ne_atRat
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  have hob : out ≠ b := qdb_bigRat_slot_ne_atRat
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ _) m)
  have hab : a ≠ b := qdb_bigRat_atRat_ne_atRat
    (by framecalc using hm : (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ _) m)
  refine ⟨st, qa, qb, R, hwf, ?_, fun rc st' m' h01 hwf' hExt =>
    ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · unfold BigRatBinPre; simp only [hoa, hob, hab, ↓reduceIte]; framecalc using hm
  · unfold BigRatBinPost BigRatBinRest at hm'; simp only [hoa, hob, hab, ↓reduceIte] at hm'
    exact (hQ rc st' m' h01 hwf' hExt).1 h1 (by framecalc using hm')
  · unfold BigRatBinFail BigRatBinRest at hm'; simp only [hoa, hob, hab, ↓reduceIte] at hm'
    exact (hQ rc st' m' h01 hwf' hExt).2 h0 (by framecalc using hm')

/-! ## 2. Private-Import Re-Exports of `QqbarFactor`/`QqbarSqfree`/`QqbarQuad`/`QqbarEqual` WPs -/

theorem qqbar_alloc_zp_wide_mod_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, qqbarAllocZpWideSpecMod xs m Q X → Func.wp Γ qqbar_alloc_zp.body xs m Q X :=
  qqbar_alloc_zp_wide_wp Γ hAlloc

theorem qqbar_select_sqfree_factor_mod_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" QqbarDeps.fmpzPolyDerivativeCapSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" QqbarDeps.fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosurePresZSpec) :
    ∀ xs m Q X, qqbarSelectSqfreeFactorSpec xs m Q X →
      Func.wp Γ qqbar_select_sqfree_factor.body xs m Q X :=
  qqbar_select_sqfree_factor_wp Γ hAllocZp hArenaAlloc hDeriv hGcd hPrimPart hCommit hDivex hSet
    hScrAlloc hMaxBits hClamp hEval hAcbCon0 hRefine

theorem qqbar_verify_factor_div_mod_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec) :
    ∀ xs m Q X, qqbarVerifyFactorDivSpec xs m Q X →
      Func.wp Γ qqbar_verify_factor_div.body xs m Q X :=
  qqbar_verify_factor_div_wp Γ hAllocZp hScrAlloc hDivex hMaxBits hEval hAcbCon0

theorem qqbar_find_exact_rat_root_mod_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbUniqZ : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzFullSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hEvalQ : Γ.Has "fmpz_poly_evaluate_fmpq" fmpzPolyEvaluateFmpqCapSpecMod) :
    ∀ xs m Q X, qqbarFindExactRatRootSpec xs m Q X →
      Func.wp Γ qqbar_find_exact_rat_root.body xs m Q X :=
  qqbar_find_exact_rat_root_wp Γ hScrAlloc hArbSetZ hArbMul hArbUniqZ hBrNorm hEvalQ

theorem qqbar_try_rat_root_mod_wp (Γ : Env)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hFindRat : Γ.Has "qqbar_find_exact_rat_root" qqbarFindExactRatRootSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X → Func.wp Γ qqbar_try_rat_root.body xs m Q X :=
  qqbar_try_rat_root_wp Γ hArbCon0 hBitlen hRefine hScrAlloc hFindRat hAllocZp hBiNeg hSetLin
    hVerDiv hCommit hAcbSetFmpq

theorem qqbar_try_even_quad_factor_mod_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hFindRat : Γ.Has "qqbar_find_exact_rat_root" qqbarFindExactRatRootSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X →
      Func.wp Γ qqbar_try_even_quad_factor.body xs m Q X :=
  qqbar_try_even_quad_factor_wp Γ hAllocZp hBitlen hScrAlloc hAcbMul hArbCon0 hFindRat hBiNeg
    hVerDiv hCommit

theorem qqbar_try_complex_quad_factor_mod_wp (Γ : Env)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbSqr : Γ.Has "arb_sqr" arbSqrFullSpec)
    (hArbAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hArbUniqZ : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzFullSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X →
      Func.wp Γ qqbar_try_complex_quad_factor.body xs m Q X :=
  qqbar_try_complex_quad_factor_wp Γ hArbCon0 hBitlen hAllocZp hScrAlloc hArbSetZ hArbSqr hArbAdd
    hArbMul hArbMul2 hArbUniqZ hBiNeg hPrimPart hVerDiv hCommit

theorem qqbar_simplify_poly_mod_wp (Γ : Env)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hSelectSq : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hTryRat : Γ.Has "qqbar_try_rat_root" qqbarTryFactorSpec)
    (hTryEven : Γ.Has "qqbar_try_even_quad_factor" qqbarTryFactorSpec)
    (hTryCplx : Γ.Has "qqbar_try_complex_quad_factor" qqbarTryFactorSpec) :
    ∀ xs m Q X, qqbarSimplifyPolyFullSpec xs m Q X →
      Func.wp Γ qqbar_simplify_poly.body xs m Q X :=
  qqbar_simplify_poly_wp Γ hPrimPart hRefine hSelectSq hArbCon0 hAcbReal hCertReal hTryRat
    hTryEven hTryCplx

theorem qqbar_equal_mod_wp (Γ : Env)
    (hPolyEq : Γ.Has "fmpz_poly_equal" fmpzPolyEqualSpec)
    (hAcbOvl : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecMod)
    (hGcd : Γ.Has "fmpz_poly_gcd" QqbarDeps.fmpzPolyGcdCapSpec)
    (hPrimPart : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbHull : Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec)
    (hDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarEqualFullSpec xs m Q X → Func.wp Γ qqbar_equal.body xs m Q X :=
  qqbar_equal_wp Γ hPolyEq hAcbOvl hAllocZp hGcd hPrimPart hDivex hScrAlloc hAcbSet hMaxBits
    hClamp hEval hAcbCon0 hAcbHull hDeriv hRefine

#assert_std3 brAddOomAliasSpec_le_qqbar
#assert_std3 brMulOomAliasSpec_le_qqbar
#assert_std3 qqbar_equal_mod_wp

/-! ## 3. Domain-Preservation (`wp_dom_eq`) & `fmpz_poly_evaluate_fmpq_cap_wp` -/

private theorem storeMem_dom_eq {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : storeOk m t a) : ∀ k, k ∈ storeMem m t a v ↔ k ∈ m := by
  obtain ⟨i, hi⟩ := hok
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, -⟩ := hi
  have hmap : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ m :=
    fun j hj => Mem.mem_of_loadBytes hbs hj
  intro k
  simp only [storeMem, mem_storeInt_def, mem_storeBytes_def, union_eq, mem_union_iff]
  constructor
  · rintro (hk | hk)
    · exact hk
    · obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hk
      exact hmap j (by simpa [Int.toBytes_length] using hj)
  · intro hk; exact .inl hk

private theorem argRel_eq {G : Ctx Val Val}
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    {t : Ty} {a1 a2 : Arg Val t} (h : ArgRel G t a1 a2) : a1.val = a2.val := by
  cases h with
  | var hmem => exact hG hmem
  | imm _ => rfl

private theorem trel_argRel_eq {G : Ctx Val Val}
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    {ts : List Ty} {a1 a2 : Tup (Arg Val) ts} (h : TRel (ArgRel G) a1 a2) :
    vals a1 = vals a2 := by
  induction h with
  | nil => rfl
  | cons ha _ ih => exact Prod.ext (argRel_eq hG ha) ih

private theorem mem_zip_eq {ts : List Ty} {xs : Tup Val ts} :
    ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ Tup.zip xs xs → v1 = v2 := by
  induction ts with
  | nil => intro _ _ _ h; cases h
  | cons a as ih =>
    rcases xs with ⟨x, xs⟩
    intro t v1 v2 h
    simp only [Tup.zip, List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq; rfl
    · exact ih hmem

private def liftDomJs (m0 : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (fun xs m' => (∀ k, k ∈ m' ↔ k ∈ m0) → J xs m', liftDomJs m0 Js)

private theorem mem_zip_liftDomJs (m0 : Mem 64) :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {ts} {j1 j2 : Cont ts},
      ⟨ts, j1, j2⟩ ∈ Tup.zip (liftDomJs m0 Js) Js →
      ∀ xs (m' : Mem 64), (∀ k, k ∈ m' ↔ k ∈ m0) → j1 xs m' → j2 xs m'
  | [], (), _, _, _, hmem => by cases hmem
  | _ :: _, (J, Js), _, _, _, hmem => by
    simp only [liftDomJs, Tup.zip, List.mem_cons] at hmem
    rcases hmem with heq | htl
    · cases heq; exact fun xs m' hdm hj => hj hdm
    · exact mem_zip_liftDomJs m0 Js htl

private theorem dom_eq_of_sep_region {m m' m_all m_out : Mem 64} {p : BitVec 64}
    {size : Nat} {bs : List UInt8} (hlen : bs.length = size)
    (h1 : (Eq m ⋆ bytes p bs) m_all) (h2 : (Eq m' ⋆ region p size) m_out)
    (hdom : ∀ k, k ∈ m_out ↔ k ∈ m_all) : ∀ k, k ∈ m' ↔ k ∈ m := by
  rcases sep_iff.mp h1 with ⟨_, _, hu1, hd1, rfl, rfl⟩
  rcases sep_iff.mp h2 with ⟨_, _, hu2, hd2, rfl, ⟨bs', hlen', rfl⟩⟩
  intro k
  have hreg : k ∈ bs'.At p ↔ k ∈ bs.At p := by rw [mem_At_iff, mem_At_iff, hlen', hlen]
  have hdisj1 : ¬ (k ∈ m ∧ k ∈ bs.At p) := fun ⟨hm1, hb1⟩ =>
    eq_empty_iff_forall_not_mem.mp hd1 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hb1⟩)
  have hdisj2 : ¬ (k ∈ m' ∧ k ∈ bs'.At p) := fun ⟨hm2, hb2⟩ =>
    eq_empty_iff_forall_not_mem.mp hd2 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hm2, hb2⟩)
  have hall := hdom k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff] at hall
  grind

mutual
private theorem wp_dom_eq_wf {Γ1 Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ f as bs xs (m : Mem 64) P E, Γ1 f as bs xs m P E →
      Γ f as bs xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    {m0 : Mem 64} {G : Ctx Val Val} {D : Ctx Cont Cont} {e1 e2 : Expr Val Cont rs}
    (hwf : Wf G D e1 e2)
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    (hD : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ D →
      ∀ xs (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) → j1 xs m → j2 xs m) :
    ∀ (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) →
      wp Γ1 Q X e1 m → wp Γ (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) X e2 m := by
  cases hwf with
  | let_ hop hk =>
    intro m hdom h
    cases hop with
    | mk code hargs =>
      dsimp only [wp, Op.wp] at h ⊢
      rw [← trel_argRel_eq hG hargs]
      exact OpCode.wp_mono code _ (fun r => wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr
        · exact mem_zip_eq hl
        · exact hG hr) hD m hdom) h
  | roAddr _ _ =>
    intro _ _ h
    exact False.elim h
  | fnAddr _ _ =>
    intro _ _ h
    exact False.elim h
  | load t ha hk =>
    intro m hdom ⟨v, hv, h⟩
    rw [argRel_eq hG ha] at hv
    exact ⟨v, hv, wp_dom_eq_wf hΓ (hk v v) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hr
      · cases heq; rfl
      · exact hG hr) hD m hdom h⟩
  | store hv ha hk =>
    intro m hdom ⟨hok, h⟩
    dsimp only [wp]
    rw [argRel_eq hG ha] at hok h
    rw [argRel_eq hG hv] at h
    exact ⟨hok, wp_dom_eq_wf hΓ hk hG hD _ (fun k => (storeMem_dom_eq hok k).trans (hdom k)) h⟩
  | call f hargs hk =>
    intro m hdom ⟨P, E, hcall, hP, hE⟩
    rw [trel_argRel_eq hG hargs] at hcall
    exact ⟨fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m, E, hΓ f _ _ _ m P E hcall,
      fun r m' ⟨hr, hd'⟩ => wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact mem_zip_eq hl
        · exact hG hr') hD m' (fun k => (hd' k).trans (hdom k)) (hP r m' hr), hE⟩
  | callTable tbl hidx hargs hk =>
    intro m hdom ⟨f, htbl, P, E, hcall, hP, hE⟩
    rw [argRel_eq hG hidx] at htbl
    rw [trel_argRel_eq hG hargs] at hcall
    exact ⟨f, htbl, fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m, E, hΓ f _ _ _ m P E hcall,
      fun r m' ⟨hr, hd'⟩ => wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact mem_zip_eq hl
        · exact hG hr') hD m' (fun k => (hd' k).trans (hdom k)) (hP r m' hr), hE⟩
  | callInd _ _ _ =>
    intro _ _ h
    exact False.elim h
  | stackalloc size align hbody hk =>
    intro m hdom ⟨hsok, h⟩
    refine ⟨hsok, fun p bs halign hlen m_all hm_all done hdone => ?_⟩
    let done1 : Cont _ := fun res m_out => (∀ k, k ∈ m_out ↔ k ∈ m_all) → done res m_out
    have hbody1 := h p bs halign hlen m_all hm_all done1 (fun res m_out ⟨m', hm', hwk⟩ hdomOut =>
      hdone res m_out ⟨m', hm', wp_dom_eq_wf hΓ (hk res res) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact mem_zip_eq hl
        · exact hG hr') hD m'
        (fun k => (dom_eq_of_sep_region hlen hm_all hm' hdomOut k).trans (hdom k)) hwk⟩)
    refine wp_mono
      (Q := fun r m_out => (∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m') ∧
        ∀ k, k ∈ m_out ↔ k ∈ m_all)
      (fun r m_out ⟨⟨m', hm', hq⟩, hdomOut⟩ =>
        ⟨m', hm', hq, fun k => (dom_eq_of_sep_region hlen hm_all hm' hdomOut k).trans (hdom k)⟩)
      (fun _ _ _ _ hx => hx) _ m_all ?_
    exact wp_dom_eq_wf hΓ (hbody p p done1 done) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hr
      · cases heq; rfl
      · exact hG hr) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hnil
      · cases heq; exact fun xs m' hd hd1 => hd1 hd
      · nomatch hnil) m_all (fun _ => Iff.rfl) hbody1
  | jnz hc ht he =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [argRel_eq hG hc] at h
    exact ⟨fun htrue => wp_dom_eq_wf hΓ ht hG hD m hdom (h.1 htrue),
      fun hfalse => wp_dom_eq_wf hΓ he hG hD m hdom (h.2 hfalse)⟩
  | jump hj hargs =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [trel_argRel_eq hG hargs] at h
    exact hD hj _ m hdom h
  | ret hargs =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [trel_argRel_eq hG hargs] at h
    exact ⟨h, hdom⟩
  | exit f hargs =>
    intro m _ h
    dsimp only [wp] at h ⊢
    rw [trel_argRel_eq hG hargs] at h
    exact h
  | hlt => intro _ _ h; exact h
  | group hb hk =>
    intro m hdom h Js2 hc2
    have hDall : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ Tup.zip (liftDomJs m0 Js2) Js2 ++ D →
        ∀ xs (m' : Mem 64), (∀ k, k ∈ m' ↔ k ∈ m0) → j1 xs m' → j2 xs m' := by
      intro ts j1 j2 hmem
      rcases List.mem_append.mp hmem with hl | hr
      · exact mem_zip_liftDomJs m0 Js2 hl
      · exact hD hr
    have hClosed1 : Closed Γ1 Q X _ (liftDomJs m0 Js2) :=
      wp_dom_eq_wfb hΓ (hb (liftDomJs m0 Js2) Js2) hG hDall Js2 hc2
    exact wp_dom_eq_wf hΓ (hk (liftDomJs m0 Js2) Js2) hG hDall m hdom
      (h (liftDomJs m0 Js2) hClosed1)

private theorem wp_dom_eq_wfb {Γ1 Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ f as bs xs (m : Mem 64) P E, Γ1 f as bs xs m P E →
      Γ f as bs xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    {m0 : Mem 64} {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs1 bs2 : Blocks Val Cont rs sig} (hwf : WfB G D bs1 bs2)
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    (hD : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ D →
      ∀ xs (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) → j1 xs m → j2 xs m) :
    ∀ (Js : Tup Cont sig),
      Closed Γ (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) X bs2 Js →
      Closed Γ1 Q X bs1 (liftDomJs m0 Js) := by
  cases hwf with
  | nil => intro _ _; trivial
  | cons hb hrest =>
    rintro ⟨J, Js⟩ ⟨hJ, hJs⟩
    refine ⟨fun xs m' hwp hdm => hJ xs m' (wp_dom_eq_wf hΓ (hb xs xs) (fun hmem => by
      rcases List.mem_append.mp hmem with hl | hr
      · exact mem_zip_eq hl
      · exact hG hr) hD m' hdm hwp), wp_dom_eq_wfb hΓ hrest hG hD Js hJs⟩
end

/-- Domain-preservation wrapper for any well-formed `Func`. -/
private theorem wp_dom_eq {Γ1 Γ : Env} {as rs : List Ty} {f : Func as rs}
    (hf : Func.Wf f) {Q : Post rs} {X : XPost}
    (hΓ : ∀ g cs ds xs (m : Mem 64) P E, Γ1 g cs ds xs m P E →
      Γ g cs ds xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    (xs : Tup Val as) (m : Mem 64) (h : Func.wp Γ1 f xs m Q X) :
    Func.wp Γ f xs m (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) X :=
  wp_dom_eq_wf hΓ (hf Val Val Cont Cont xs xs) mem_zip_eq (fun hmem => nomatch hmem) m
    (fun _ => Iff.rfl) h

private theorem cell64_dom {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) :
    ∀ k, k ∈ m ↔ inRange p 8 k := by
  intro k
  rw [← h, mem_At_iff]
  simp only [Int.toBytes_length, inRange]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hsub : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
  · intro hk
    refine ⟨(k - p).toNat, hk, ?_⟩
    have : BitVec.ofNat 64 (k - p).toNat = k - p := by simpa using BitVec.ofNat_toNat 64 (k - p)
    rw [this]; bv_omega

private theorem array64_dom {p : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {m : Mem 64}, 8 * xs.length ≤ 2 ^ 64 → array64 p xs m →
      ∀ k, k ∈ m ↔ inRange p (8 * xs.length) k
  | [], m, _, hm, k => by
    have : m = ∅ := emp_iff.mp (by simpa [array64] using hm)
    subst this; simp [inRange]
  | x :: xs, m, hlen, hm, k => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
    have ih := array64_dom (p := p + 8#64) (xs := xs) (m := m2) (by simp at hlen; omega) h2 k
    have hc := cell64_dom h1 k
    rw [← hu, union_eq, mem_union_iff, hc, ih]
    simp only [inRange, List.length_cons] at hlen ⊢
    constructor
    · rintro (h | h)
      · omega
      · have h8n : (8#64 : BitVec 64).toNat = 8 := rfl
        have : (k - p).toNat = 8 + (k - (p + 8#64)).toNat := by
          have hk8 : k - p = 8#64 + (k - (p + 8#64)) := by bv_omega
          rw [hk8, BitVec.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro hk
      by_cases h8 : (k - p).toNat < 8
      · exact .inl h8
      · right
        have : (k - (p + 8#64)).toNat = (k - p).toNat - 8 := by
          have hk8 : k - (p + 8#64) = (k - p) - 8#64 := by bv_omega
          rw [hk8, BitVec.toNat_sub]
          have : (8#64 : BitVec 64).toNat = 8 := rfl
          omega
        omega

private theorem sep_dom_iff {P Q : Mem 64 → Prop} {dP dQ : BitVec 64 → Prop} {m : Mem 64}
    (hP : ∀ m1, P m1 → ∀ k, k ∈ m1 ↔ dP k) (hQ : ∀ m2, Q m2 → ∀ k, k ∈ m2 ↔ dQ k)
    (hm : (P ⋆ Q) m) : ∀ k, k ∈ m ↔ dP k ∨ dQ k := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
  intro k; rw [← hu, union_eq, mem_union_iff, hP m1 h1 k, hQ m2 h2 k]

private theorem biPool_limbsAt_dom {pool : BitVec 64} {st1 st2 : PoolState}
    {m1 m2 : Mem 64} (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hExt : st1.Extends st2)
    (h1 : BiPool.LimbsAt pool st1 m1) (h2 : BiPool.LimbsAt pool st2 m2) :
    ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  rcases hExt with ⟨hLp, _, hLl, _, _, _⟩
  have hdom : ∀ {st : PoolState} {m : Mem 64}, st.Wf → BiPool.LimbsAt pool st m →
      ∀ k, k ∈ m ↔
        inRange pool 8 k ∨ inRange (pool + 8#64) 8 k ∨ inRange (pool + 16#64) 8 k ∨
        inRange (pool + 24#64) 8 k ∨ inRange (pool + 32#64) 8 k ∨
        inRange st.limbsPtr (8 * st.limbs.length) k := by
    intro st m hwf hm
    have hm' : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
        (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 st.limbsPtr st.limbs))))) m := by
      unfold BiPool.LimbsAt at hm; framecalc using hm
    exact sep_dom_iff (fun _ => cell64_dom)
      (fun _ => sep_dom_iff (fun _ => cell64_dom)
        (fun _ => sep_dom_iff (fun _ => cell64_dom)
          (fun _ => sep_dom_iff (fun _ => cell64_dom)
            (fun _ => sep_dom_iff (fun _ => cell64_dom)
              (fun _ ha => array64_dom (by have := hwf.2.1; omega) ha))))) hm'
  intro k
  rw [hdom hwf1 h1 k, hdom hwf2 h2 k, hLp, hLl]

private theorem biPool_at_dom {pool : BitVec 64} {st1 st2 : PoolState}
    {m1 m2 : Mem 64} (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hExt : st1.Extends st2)
    (h1 : BiPool.At pool st1 m1) (h2 : BiPool.At pool st2 m2) :
    ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  rcases sep_iff.mp h1 with ⟨ml1, ms1, hu1, _, hl1, hs1⟩
  rcases sep_iff.mp h2 with ⟨ml2, ms2, hu2, _, hl2, hs2⟩
  intro k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff]
  have hlm := biPool_limbsAt_dom hwf1 hwf2 hExt hl1 hl2 k
  have hsc1 := array64_dom (by have := hwf1.2.2; omega) hs1 k
  have hsc2 := array64_dom (by have := hwf2.2.2; omega) hs2 k
  rw [hlm, hsc1, hsc2, hExt.2.1, hExt.2.2.2.1]

private theorem bigRat_slot_dom {p : BitVec 64} {m : Mem 64} (h : BigRat.Slot p m) :
    ∀ k, k ∈ m ↔ inRange p 8 k ∨ inRange (p + 8#64) 8 k := by
  rcases h with ⟨w0, w1, hm⟩
  exact sep_dom_iff (fun _ => cell64_dom) (fun _ => cell64_dom) hm

private theorem bigRat_atRat_dom {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (h : BigRat.AtRat st p q m) : ∀ k, k ∈ m ↔ inRange p 8 k ∨ inRange (p + 8#64) 8 k := by
  rcases h with ⟨_, _, hm, _, _⟩
  exact sep_dom_iff (fun _ => cell64_dom) (fun _ => cell64_dom) hm

private theorem inRange_eq_iff {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (hn1 : n1 < 2 ^ 64) (hn2 : n2 < 2 ^ 64)
    (hiff : ∀ k, inRange a1 n1 k ↔ inRange a2 n2 k) : n1 = n2 := by
  by_cases h1 : n1 = 0
  · subst h1
    by_cases h2 : n2 = 0
    · exact h2.symm
    · have h0 : inRange a2 n2 a2 := by simp [inRange]; omega
      exact absurd ((hiff a2).mpr h0) (by simp [inRange])
  · have h2 : n2 ≠ 0 := by
      intro hz; subst hz
      have h0 : inRange a1 n1 a1 := by simp [inRange]; omega
      exact absurd ((hiff a1).mp h0) (by simp [inRange])
    have ha1_in : inRange a2 n2 a1 := (hiff a1).mp (by simp [inRange]; omega)
    have ha1_prev : ¬ inRange a2 n2 (a1 - 1#64) := by
      intro hin
      have hbad := (hiff (a1 - 1#64)).mpr hin
      simp only [inRange] at hbad
      have : (a1 - 1#64 - a1).toNat = 2 ^ 64 - 1 := by
        have : a1 - 1#64 - a1 = (-1#64 : BitVec 64) := by bv_omega
        rw [this]; decide
      omega
    have haEq : a1 = a2 := by
      by_cases hne : a1 = a2
      · exact hne
      · exfalso
        have hpos : 0 < (a1 - a2).toNat := by
          have : a1 - a2 ≠ 0#64 := by intro h0; exact hne (by bv_omega)
          have h0 : (a1 - a2).toNat ≠ 0 := fun hz => this (BitVec.eq_of_toNat_eq hz)
          omega
        have hprev : (a1 - 1#64 - a2).toNat = (a1 - a2).toNat - 1 := by
          have : a1 - 1#64 - a2 = (a1 - a2) - 1#64 := by bv_omega
          rw [this, BitVec.toNat_sub]
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        exact ha1_prev (by simp only [inRange] at ha1_in ⊢; omega)
    subst haEq
    by_cases hne : n1 = n2
    · exact hne
    · exfalso
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hin : inRange a1 n2 (a1 + BitVec.ofNat 64 n1) := by
          simp only [inRange]
          have : a1 + BitVec.ofNat 64 n1 - a1 = BitVec.ofNat 64 n1 := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1]; exact hlt
        have hout := (hiff (a1 + BitVec.ofNat 64 n1)).mpr hin
        simp only [inRange] at hout
        have : a1 + BitVec.ofNat 64 n1 - a1 = BitVec.ofNat 64 n1 := by bv_omega
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1] at hout; omega
      · have hin : inRange a1 n1 (a1 + BitVec.ofNat 64 n2) := by
          simp only [inRange]
          have : a1 + BitVec.ofNat 64 n2 - a1 = BitVec.ofNat 64 n2 := by bv_omega
          rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2]; exact hgt
        have hout := (hiff (a1 + BitVec.ofNat 64 n2)).mp hin
        simp only [inRange] at hout
        have : a1 + BitVec.ofNat 64 n2 - a1 = BitVec.ofNat 64 n2 := by bv_omega
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2] at hout; omega

private theorem fmpzPolyAtCap_dom_split {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {m : Mem 64} (h : FmpzPolyAtCap st p P alloc m) :
    ∃ cPtr : BitVec 64, alloc < 2 ^ 58 ∧
      (∀ k, ¬ (inRange p 8 k ∨ inRange (p + 8#64) 8 k ∨ inRange (p + 16#64) 8 k) ∨
        ¬ inRange cPtr (8 * alloc) k) ∧
      ∀ k, k ∈ m ↔ (inRange p 8 k ∨ inRange (p + 8#64) 8 k ∨ inRange (p + 16#64) 8 k) ∨
        inRange cPtr (8 * alloc) k := by
  rcases h with ⟨_, cPtr, hs, tail, _, hsum, hlt, _, hm⟩
  have hm' : ((cell64 p cPtr ⋆ (cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc))) ⋆ array64 cPtr (hs ++ tail)) m := by
    framecalc using hm
  rcases sep_iff.mp hm' with ⟨mh, mb, hu, hd, hmh, hmb⟩
  have hdomH : ∀ k, k ∈ mh ↔
      inRange p 8 k ∨ inRange (p + 8#64) 8 k ∨ inRange (p + 16#64) 8 k :=
    sep_dom_iff (fun _ => cell64_dom)
      (fun _ => sep_dom_iff (fun _ => cell64_dom) (fun _ => cell64_dom)) hmh
  have hlen : (hs ++ tail).length = alloc := by simp [hsum]
  have hdomB : ∀ k, k ∈ mb ↔ inRange cPtr (8 * alloc) k := by
    simpa [hlen] using array64_dom (by omega) hmb
  refine ⟨cPtr, hlt, fun k => ?_, fun k => ?_⟩
  · by_cases hk : k ∈ mh
    · right; intro hkb
      exact eq_empty_iff_forall_not_mem.mp hd k
        (by rw [inter_eq, mem_inter_iff]; exact ⟨hk, (hdomB k).mpr hkb⟩)
    · left; exact fun h => hk ((hdomH k).mpr h)
  · rw [← hu, union_eq, mem_union_iff, hdomH k, hdomB k]

private theorem fmpzPolyAt_to_atCap_of_dom {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {m0 m1 : Mem 64}
    (h0 : WithDom (FmpzPolyAtCap st p P alloc) dP m0) (h1 : FmpzPolyAt st' p P m1)
    (hdom : ∀ k, k ∈ m1 ↔ k ∈ m0) : WithDom (FmpzPolyAtCap st' p P alloc) dP m1 := by
  rcases h1 with ⟨hnorm, cPtr, hs, tail, hhs, hlt, hden, hm1⟩
  have h1Cap : FmpzPolyAtCap st' p P (hs.length + tail.length) m1 :=
    ⟨hnorm, cPtr, hs, tail, hhs, rfl, hlt, hden, hm1⟩
  obtain ⟨c0, hlt0, hdisj0, hdom0⟩ := fmpzPolyAtCap_dom_split h0.1
  obtain ⟨c1, hlt1, hdisj1, hdom1⟩ := fmpzPolyAtCap_dom_split h1Cap
  have hiff : ∀ k, inRange c1 (8 * (hs.length + tail.length)) k ↔ inRange c0 (8 * alloc) k := by
    intro k
    have h10 := (hdom1 k).symm.trans ((hdom k).trans (hdom0 k))
    rcases hdisj0 k with hnh0 | hnb0 <;> rcases hdisj1 k with hnh1 | hnb1
    · constructor <;> intro hk
      · exact (h10.mp (.inr hk)).resolve_left hnh0
      · exact (h10.mpr (.inr hk)).resolve_left hnh1
    · simp only [hnb1, false_iff]; intro hk; exact hnh0 ((h10.mpr (.inr hk)).resolve_right hnb1)
    · simp only [hnb0, iff_false]; intro hk; exact hnh1 ((h10.mp (.inr hk)).resolve_right hnb0)
    · simp [hnb0, hnb1]
  have hEq : hs.length + tail.length = alloc := by
    have h8 := inRange_eq_iff (n1 := 8 * (hs.length + tail.length)) (n2 := 8 * alloc)
      (by omega) (by omega) hiff
    omega
  exact ⟨hEq ▸ h1Cap, fun k => (hdom k).trans (h0.2 k)⟩

private theorem sep_sub_dom_eq {P1 P2 Q1 Q2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hAll : ∀ k, k ∈ m2 ↔ k ∈ m1)
    (hQ : ∀ mq1 mq2, Q1 mq1 → Q2 mq2 → ∀ k, k ∈ mq2 ↔ k ∈ mq1) :
    ∀ mp1 mp2, P1 mp1 → P2 mp2 →
      (∃ mq1, mp1.union mq1 = m1 ∧ mp1.inter mq1 = ∅ ∧ Q1 mq1) →
      (∃ mq2, mp2.union mq2 = m2 ∧ mp2.inter mq2 = ∅ ∧ Q2 mq2) →
      ∀ k, k ∈ mp2 ↔ k ∈ mp1 := by
  intro mp1 mp2 _ _ ⟨mq1, hu1, hd1, hq1⟩ ⟨mq2, hu2, hd2, hq2⟩ k
  have hq := hQ mq1 mq2 hq1 hq2 k
  have ha := hAll k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff] at ha
  constructor
  · intro hk2
    have hnq2 : k ∉ mq2 := fun hm =>
      eq_empty_iff_forall_not_mem.mp hd2 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk2, hm⟩)
    exact (ha.mp (.inl hk2)).resolve_right (fun hm => hnq2 (hq.mpr hm))
  · intro hk1
    have hnq1 : k ∉ mq1 := fun hm =>
      eq_empty_iff_forall_not_mem.mp hd1 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk1, hm⟩)
    exact (ha.mpr (.inl hk1)).resolve_right (fun hm => hnq1 (hq.mp hm))

theorem fmpz_poly_evaluate_fmpq_cap_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hBrNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, fmpzPolyEvaluateFmpqCapSpecMod xs m Q X →
      Func.wp Γ fmpz_poly_evaluate_fmpq.body xs m Q X := by
  rintro ⟨pool, res, p, x, ⟨⟩⟩ m Q X ⟨st, P, allocP, dP, q, R, hwf, hm, hQ⟩
  let Γ1 : Env := fun f as bs xs m0 P0 E0 =>
    Γ f as bs xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0
  have hBiDom : ∀ {pool0 : BitVec 64} {st0 st' : PoolState} {mR0 m0 m' : Mem 64},
      st0.Wf → st'.Wf → st0.Extends st' →
      (BiPool.At pool0 st0 ⋆ Eq mR0) m0 → (BiPool.At pool0 st' ⋆ Eq mR0) m' →
      ∀ k, k ∈ m' ↔ k ∈ m0 := by
    intro pool0 st0 st' mR0 m0 m' hw0 hw' he h0 h' k
    rcases sep_iff.mp h0 with ⟨mp0, mr0, hu0, _, hmp0, rfl⟩
    rcases sep_iff.mp h' with ⟨mp', mr', hu', _, hmp', rfl⟩
    rw [← hu0, ← hu', union_eq, union_eq, mem_union_iff, mem_union_iff,
      biPool_at_dom hw0 hw' he hmp0 hmp' k]
  have hMul1 : Γ1.Has "bi_mul" biMulOomSpec := by
    rintro ⟨p0, a, b, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, R0, hw0, ha, hb, hm0, hP0⟩
    rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
    refine hMulOom (p0, a, b, ()) m0 _ E0
      ⟨st0, za, zb, Eq mr0, hw0, ha, hb, sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
        fun r st' m' hw' he hres hm' => ⟨hP0 r st' m' hw' he hres ?_,
          hBiDom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩
    exact sep_mono_r (fun _ h => h ▸ hmr0) hm'
  have hAdd1 : Γ1.Has "bi_add" biAddOomSpec := by
    rintro ⟨p0, a, b, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, R0, hw0, ha, hb, hm0, hP0⟩
    rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
    refine hAddOom (p0, a, b, ()) m0 _ E0
      ⟨st0, za, zb, Eq mr0, hw0, ha, hb, sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
        fun r st' m' hw' he hres hm' => ⟨hP0 r st' m' hw' he hres ?_,
          hBiDom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩
    exact sep_mono_r (fun _ h => h ▸ hmr0) hm'
  have hNorm1 : Γ1.Has "br_normalize" brNormalizeOomSpec := by
    rintro ⟨p0, out0, nh, dh, ⟨⟩⟩ m0 P0 E0 ⟨st0, zn, zd, R0, hw0, hn, hd, hm0, hP0⟩
    have hm0' : (BiPool.At p0 st0 ⋆ (BigRat.Slot out0 ⋆ R0)) m0 := by framecalc using hm0
    rcases sep_iff.mp hm0' with ⟨mp0, mrest, hu0, hd0, hmp0, hrest⟩
    rcases sep_iff.mp hrest with ⟨ms0, mr0, hur, hdr, hms0, hmr0⟩
    refine hBrNormOom (p0, out0, nh, dh, ()) m0 _ E0
      ⟨st0, zn, zd, Eq mr0, hw0, hn, hd, ?_, fun rc st' m' h01 hw' he => ⟨fun h1 hzd hm' => ?_,
        fun h0 hm' => ?_⟩⟩
    · have h1 : (BiPool.At p0 st0 ⋆ (BigRat.Slot out0 ⋆ Eq mr0)) m0 :=
        sep_iff.mpr ⟨mp0, mrest, hu0, hd0, hmp0, sep_iff.mpr ⟨ms0, mr0, hur, hdr, hms0, rfl⟩⟩
      framecalc using h1
    · have hm'' : (BiPool.At p0 st' ⋆ (BigRat.At st' out0 (BigRat.mkNorm zn zd hzd) ⋆
          Eq mr0)) m' := by framecalc using hm'
      have hmR : (BiPool.At p0 st' ⋆ (BigRat.At st' out0 (BigRat.mkNorm zn zd hzd) ⋆ R0)) m' :=
        sep_mono_r (fun _ => sep_mono_r (fun _ h => h ▸ hmr0)) hm''
      refine ⟨(hP0 rc st' m' h01 hw' he).1 h1 hzd (by framecalc using hmR), fun k => ?_⟩
      rcases sep_iff.mp hm'' with ⟨mp', mr1, hu', _, hmp', hmr1⟩
      rcases sep_iff.mp hmr1 with ⟨mo', mr', huo, _, hmo', rfl⟩
      rcases hmo' with ⟨_, _, hmoCells, _, _⟩
      have hmoDom := sep_dom_iff (fun _ => cell64_dom) (fun _ => cell64_dom) hmoCells k
      rw [← hu0, ← hur, ← hu', ← huo, union_eq, union_eq, union_eq, union_eq,
        mem_union_iff, mem_union_iff, mem_union_iff, mem_union_iff,
        biPool_at_dom hw0 hw' he hmp0 hmp' k, hmoDom, bigRat_slot_dom hms0 k]
    · have hm'' : (BiPool.At p0 st' ⋆ (BigRat.Slot out0 ⋆ Eq mr0)) m' := by framecalc using hm'
      have hmR : (BiPool.At p0 st' ⋆ (BigRat.Slot out0 ⋆ R0)) m' :=
        sep_mono_r (fun _ => sep_mono_r (fun _ h => h ▸ hmr0)) hm''
      refine ⟨(hP0 rc st' m' h01 hw' he).2 h0 (by framecalc using hmR), fun k => ?_⟩
      rcases sep_iff.mp hm'' with ⟨mp', mr1, hu', _, hmp', hmr1⟩
      rcases sep_iff.mp hmr1 with ⟨mo', mr', huo, _, hmo', rfl⟩
      rw [← hu0, ← hur, ← hu', ← huo, union_eq, union_eq, union_eq, union_eq,
        mem_union_iff, mem_union_iff, mem_union_iff, mem_union_iff,
        biPool_at_dom hw0 hw' he hmp0 hmp' k, bigRat_slot_dom hmo' k, bigRat_slot_dom hms0 k]
  have hmSplit : (WithDom (FmpzPolyAtCap st p P allocP) dP ⋆
      ((BiPool.At pool st ⋆ BigRat.Slot res ⋆ BigRat.AtRat st x q) ⋆ R)) m := by
    framecalc using hm
  rcases sep_iff.mp hmSplit with ⟨mp0, mRest0, hu0, hd0, hmp0, hmRest0⟩
  rcases sep_iff.mp hmRest0 with ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, hmR0⟩
  have hmSpec : (BiPool.At pool st ⋆ BigRat.Slot res ⋆ FmpzPolyAt st p P ⋆
      BigRat.AtRat st x q ⋆ Eq mR0) m := by
    have h1 : (FmpzPolyAt st p P ⋆
        ((BiPool.At pool st ⋆ BigRat.Slot res ⋆ BigRat.AtRat st x q) ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mp0, mRest0, hu0, hd0,
        ⟨hmp0.1.1, by
          rcases hmp0.1.2 with ⟨c, hs, tl, hhs, hsum, hlt, hden, hmem⟩
          exact ⟨c, hs, tl, hhs, by omega, hden, by simpa [hsum] using hmem⟩⟩,
        sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
    framecalc using h1
  refine wp_mono (Q := fun r m' => ((∀ k, k ∈ m' ↔ k ∈ m) → Q r m') ∧ ∀ k, k ∈ m' ↔ k ∈ m)
    (fun r m' ⟨h1, h2⟩ => h1 h2) (fun _ _ _ _ h => h) _ m ?_
  refine wp_dom_eq fmpz_poly_evaluate_fmpq_wf (fun _ _ _ _ _ _ _ h => h) _ m ?_
  refine fmpz_poly_evaluate_fmpq_wp Γ1 hMul1 hAdd1 hNorm1 (pool, res, p, x, ()) m
    (fun r m' => (∀ k, k ∈ m' ↔ k ∈ m) → Q r m') X
    ⟨st, P, q, Eq mR0, hwf, hmSpec, fun rc st' m' h01 hwf' hExt =>
      ⟨fun h1 hm' hdomAll => ?_, fun h0 hm' hdomAll => ?_⟩⟩
  · have hm'S : (FmpzPolyAt st' p P ⋆
        ((BiPool.At pool st' ⋆ BigRat.AtRat st' res (evalZPoly P q) ⋆
          BigRat.AtRat st' x q) ⋆ Eq mR0)) m' := by framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1, hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st p P allocP) dP) (P2 := FmpzPolyAt st' p P)
        (Q1 := (BiPool.At pool st ⋆ BigRat.Slot res ⋆ BigRat.AtRat st x q) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ BigRat.AtRat st' res (evalZPoly P q) ⋆
          BigRat.AtRat st' x q) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          have hmc1' : (BiPool.At pool st ⋆ (BigRat.Slot res ⋆ BigRat.AtRat st x q)) mc1 := by
            framecalc using hmc1
          have hmc2' : (BiPool.At pool st' ⋆ (BigRat.AtRat st' res (evalZPoly P q) ⋆
              BigRat.AtRat st' x q)) mc2 := by framecalc using hmc2
          rcases sep_iff.mp hmc1' with ⟨mb1, msx1, hub1, _, hmb1, hmsx1⟩
          rcases sep_iff.mp hmc2' with ⟨mb2, msx2, hub2, _, hmb2, hmsx2⟩
          rcases sep_iff.mp hmsx1 with ⟨mr_1, mx_1, husx1, _, hmr_1, hmx_1⟩
          rcases sep_iff.mp hmsx2 with ⟨mr_2, mx_2, husx2, _, hmr_2, hmx_2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2, ← husx1, ← husx2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            bigRat_slot_dom hmr_1 k, bigRat_atRat_dom hmr_2 k,
            bigRat_atRat_dom hmx_1 k, bigRat_atRat_dom hmx_2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1, hmRest1⟩
    have hmp1Cap := fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP
    have hFin : (WithDom (FmpzPolyAtCap st' p P allocP) dP ⋆
        ((BiPool.At pool st' ⋆ BigRat.AtRat st' res (evalZPoly P q) ⋆
          BigRat.AtRat st' x q) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1, hmp1Cap,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' m' h01 hwf' hExt).1 h1 (by framecalc using hFin)
  · have hm'S : (FmpzPolyAt st' p P ⋆
        ((BiPool.At pool st' ⋆ BigRat.Slot res ⋆ BigRat.AtRat st' x q) ⋆ Eq mR0)) m' := by
      framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1, hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st p P allocP) dP) (P2 := FmpzPolyAt st' p P)
        (Q1 := (BiPool.At pool st ⋆ BigRat.Slot res ⋆ BigRat.AtRat st x q) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ BigRat.Slot res ⋆ BigRat.AtRat st' x q) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          have hmc1' : (BiPool.At pool st ⋆ (BigRat.Slot res ⋆ BigRat.AtRat st x q)) mc1 := by
            framecalc using hmc1
          have hmc2' : (BiPool.At pool st' ⋆ (BigRat.Slot res ⋆ BigRat.AtRat st' x q)) mc2 := by
            framecalc using hmc2
          rcases sep_iff.mp hmc1' with ⟨mb1, msx1, hub1, _, hmb1, hmsx1⟩
          rcases sep_iff.mp hmc2' with ⟨mb2, msx2, hub2, _, hmb2, hmsx2⟩
          rcases sep_iff.mp hmsx1 with ⟨mr_1, mx_1, husx1, _, hmr_1, hmx_1⟩
          rcases sep_iff.mp hmsx2 with ⟨mr_2, mx_2, husx2, _, hmr_2, hmx_2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2, ← husx1, ← husx2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            bigRat_slot_dom hmr_1 k, bigRat_slot_dom hmr_2 k,
            bigRat_atRat_dom hmx_1 k, bigRat_atRat_dom hmx_2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1, hmRest1⟩
    have hmp1Cap := fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP
    have hFin : (WithDom (FmpzPolyAtCap st' p P allocP) dP ⋆
        ((BiPool.At pool st' ⋆ BigRat.Slot res ⋆ BigRat.AtRat st' x q) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1, hmp1Cap,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' m' h01 hwf' hExt).2 h0 (by framecalc using hFin)

#assert_std3 fmpz_poly_evaluate_fmpq_cap_wp


/-! ## 5. Domain-Preserving Wrappers for `power_sums_naive`, `power_sums_to_poly`, `mulmod_monic` -/

private theorem qdb_bi_dom {pool0 : BitVec 64} {st0 st' : PoolState} {mR0 m0 m' : Mem 64}
    (hw0 : st0.Wf) (hw' : st'.Wf) (he : st0.Extends st')
    (h0 : (BiPool.At pool0 st0 ⋆ Eq mR0) m0) (h' : (BiPool.At pool0 st' ⋆ Eq mR0) m') :
    ∀ k, k ∈ m' ↔ k ∈ m0 := by
  intro k
  rcases sep_iff.mp h0 with ⟨mp0, mr0, hu0, _, hmp0, rfl⟩
  rcases sep_iff.mp h' with ⟨mp', mr', hu', _, hmp', rfl⟩
  rw [← hu0, ← hu', union_eq, union_eq, mem_union_iff, mem_union_iff,
    biPool_at_dom hw0 hw' he hmp0 hmp' k]

private theorem qdb_biFromI64_dom {Γ : Env} (h : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biFromI64OomSpec xs m0 P0 E0 →
      Γ "bi_from_i64" [i64, i64] [i64] xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, x, ⟨⟩⟩ m0 P0 E0 ⟨st0, R0, hw0, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
  exact h (p0, x, ()) m0 _ E0 ⟨st0, Eq mr0, hw0, sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
    fun r st' m' hw' he hres hm' =>
      ⟨hP0 r st' m' hw' he hres (sep_mono_r (fun _ h => h ▸ hmr0) hm'),
       qdb_bi_dom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩

private theorem qdb_biNeg_dom {Γ : Env} (h : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biNegOomSpec xs m0 P0 E0 →
      Γ "bi_neg" [i64, i64] [i64] xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, a, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, R0, hw0, ha, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
  exact h (p0, a, ()) m0 _ E0 ⟨st0, za, Eq mr0, hw0, ha,
    sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
    fun r st' m' hw' he hres hm' =>
      ⟨hP0 r st' m' hw' he hres (sep_mono_r (fun _ h => h ▸ hmr0) hm'),
       qdb_bi_dom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩

private theorem qdb_biMul_dom {Γ : Env} (h : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biMulOomSpec xs m0 P0 E0 →
      Γ "bi_mul" [i64, i64, i64] [i64] xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, a, b, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, R0, hw0, ha, hb, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
  exact h (p0, a, b, ()) m0 _ E0 ⟨st0, za, zb, Eq mr0, hw0, ha, hb,
    sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
    fun r st' m' hw' he hres hm' =>
      ⟨hP0 r st' m' hw' he hres (sep_mono_r (fun _ h => h ▸ hmr0) hm'),
       qdb_bi_dom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩

private theorem qdb_biAdd_dom {Γ : Env} (h : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biAddOomSpec xs m0 P0 E0 →
      Γ "bi_add" [i64, i64, i64] [i64] xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, a, b, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, R0, hw0, ha, hb, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
  exact h (p0, a, b, ()) m0 _ E0 ⟨st0, za, zb, Eq mr0, hw0, ha, hb,
    sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
    fun r st' m' hw' he hres hm' =>
      ⟨hP0 r st' m' hw' he hres (sep_mono_r (fun _ h => h ▸ hmr0) hm'),
       qdb_bi_dom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩

private theorem qdb_biSub_dom {Γ : Env} (h : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biSubOomSpec xs m0 P0 E0 →
      Γ "bi_sub" [i64, i64, i64] [i64] xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, a, b, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, R0, hw0, ha, hb, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨mp0, mr0, hu0, hd0, hmp0, hmr0⟩
  exact h (p0, a, b, ()) m0 _ E0 ⟨st0, za, zb, Eq mr0, hw0, ha, hb,
    sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩,
    fun r st' m' hw' he hres hm' =>
      ⟨hP0 r st' m' hw' he hres (sep_mono_r (fun _ h => h ▸ hmr0) hm'),
       qdb_bi_dom hw0 hw' he (sep_iff.mpr ⟨mp0, mr0, hu0, hd0, hmp0, rfl⟩) hm'⟩⟩

private theorem optCell64_dom {p v1 v2 : BitVec 64} {m1 m2 : Mem 64}
    (h1 : optCell64 p v1 m1) (h2 : optCell64 p v2 m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  intro k
  unfold optCell64 at h1 h2
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at h1 h2
    rw [emp_iff.mp h1, emp_iff.mp h2]
  · simp only [hp, ↓reduceIte] at h1 h2
    rw [cell64_dom h1 k, cell64_dom h2 k]

private theorem qdb_biDivMod_dom {Γ : Env} (h : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, biDivModOomSpec xs m0 P0 E0 →
      Γ "bi_divmod" [i64, i64, i64, i64] [i64] xs m0
        (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨p0, a, b, remOut, ⟨⟩⟩ m0 P0 E0 ⟨st0, za, zb, oldRem, R0, hw0, ha, hb, hm0, hP0⟩
  have hm0' : (BiPool.At p0 st0 ⋆ (optCell64 remOut oldRem ⋆ R0)) m0 := by framecalc using hm0
  rcases sep_iff.mp hm0' with ⟨mp0, mrest, hu0, hd0, hmp0, hrest⟩
  rcases sep_iff.mp hrest with ⟨mc0, mr0, hur, hdr, hmc0, hmr0⟩
  refine h (p0, a, b, remOut, ()) m0 _ E0 ⟨st0, za, zb, oldRem, Eq mr0, hw0, ha, hb, ?_,
    fun qh newRem st' m' hw' he hres hm' => ?_⟩
  · have h1 : (BiPool.At p0 st0 ⋆ (optCell64 remOut oldRem ⋆ Eq mr0)) m0 :=
      sep_iff.mpr ⟨mp0, mrest, hu0, hd0, hmp0, sep_iff.mpr ⟨mc0, mr0, hur, hdr, hmc0, rfl⟩⟩
    framecalc using h1
  · have hm'' : (BiPool.At p0 st' ⋆ (optCell64 remOut newRem ⋆ Eq mr0)) m' := by framecalc using hm'
    have hmR : (BiPool.At p0 st' ⋆ (optCell64 remOut newRem ⋆ R0)) m' :=
      sep_mono_r (fun _ => sep_mono_r (fun _ h => h ▸ hmr0)) hm''
    refine ⟨hP0 qh newRem st' m' hw' he hres (by framecalc using hmR), fun k => ?_⟩
    rcases sep_iff.mp hm'' with ⟨mp', mr1, hu', _, hmp', hmr1⟩
    rcases sep_iff.mp hmr1 with ⟨mc', mr', huc, _, hmc', rfl⟩
    rw [← hu0, ← hur, ← hu', ← huc, union_eq, union_eq, union_eq, union_eq,
      mem_union_iff, mem_union_iff, mem_union_iff, mem_union_iff,
      biPool_at_dom hw0 hw' he hmp0 hmp' k, optCell64_dom hmc' hmc0 k]

private theorem region_dom {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (hm : region a n m) : ∀ k, k ∈ m ↔ inRange a n k :=
  region_to_memDom hn hm

private theorem flintArenaAt_dom {arena : BitVec 64} {ar : ArenaState} {m : Mem 64}
    (hwf : ar.Wf) (hm : FlintArenaAt arena ar m) :
    ∀ k, k ∈ m ↔ inRange arena 8 k ∨ inRange (arena + 8#64) 8 k ∨
      inRange (arena + 16#64) 8 k ∨
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) k ∨
      ar.retired k := by
  have hm' : (cell64 arena ar.bufPtr ⋆ (cell64 (arena + 8#64) (BitVec.ofNat 64 ar.top) ⋆
      (cell64 (arena + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
      (region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ MemDom ar.retired)))) m := by
    unfold FlintArenaAt at hm; framecalc using hm
  exact sep_dom_iff (fun _ => cell64_dom) (fun _ => sep_dom_iff (fun _ => cell64_dom)
    (fun _ => sep_dom_iff (fun _ => cell64_dom)
      (fun _ => sep_dom_iff (fun _ hr => region_dom (by have := hwf.2.1; omega) hr)
        (fun _ hd => hd)))) hm'

private theorem qdb_arenaAlloc_dom {Γ : Env}
    (h : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs (m0 : Mem 64) P0 E0, fmpzPolyArenaAllocSpec xs m0 P0 E0 →
      Γ "fmpz_poly_arena_alloc" [i64, i64] [i64] xs m0
        (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0 := by
  rintro ⟨arPtr, nb, ⟨⟩⟩ m0 P0 E0 ⟨ar, R0, harWf, hm0, hP0⟩
  rcases sep_iff.mp hm0 with ⟨ma0, mr0, hu0, hd0, hma0, hmr0⟩
  refine h (arPtr, nb, ()) m0 _ E0 ⟨ar, Eq mr0, harWf, sep_iff.mpr ⟨ma0, mr0, hu0, hd0, hma0, rfl⟩,
    fun ret m' hres => ?_⟩
  rcases hres with ⟨hret0, hm'⟩ | ⟨hretEq, hne, hle, harBwf, harBext, hm'⟩
  · refine ⟨hP0 ret m' (Or.inl ⟨hret0, sep_mono_r (fun _ h => h ▸ hmr0) hm'⟩), fun k => ?_⟩
    rcases sep_iff.mp hm' with ⟨ma', mr', hu', _, hma', rfl⟩
    rw [← hu0, ← hu', union_eq, union_eq, mem_union_iff, mem_union_iff,
      flintArenaAt_dom harWf hma' k, flintArenaAt_dom harWf hma0 k]
  · let al := (((if nb.toNat = 0 then 8 else nb.toNat) + 7) / 8) * 8
    have hm'' : (FlintArenaAt arPtr (ar.bump al) ⋆ (region ret al ⋆ Eq mr0)) m' := by
      framecalc using hm'
    have hmR : (FlintArenaAt arPtr (ar.bump al) ⋆ (region ret al ⋆ R0)) m' :=
      sep_mono_r (fun _ => sep_mono_r (fun _ h => h ▸ hmr0)) hm''
    refine ⟨hP0 ret m' (Or.inr ⟨hretEq, hne, hle, harBwf, harBext, by framecalc using hmR⟩),
      fun k => ?_⟩
    rcases sep_iff.mp hm'' with ⟨ma', mrr, hu', _, hma', hmrr⟩
    rcases sep_iff.mp hmrr with ⟨mreg, mr', hur, _, hmreg, rfl⟩
    rw [← hu0, ← hu', ← hur, union_eq, union_eq, union_eq, mem_union_iff, mem_union_iff,
      mem_union_iff, flintArenaAt_dom harBwf hma' k, flintArenaAt_dom harWf hma0 k,
      region_dom (by have := harWf.2.1; omega) hmreg k]
    have hregEq : inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) k ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + al)) (ar.cap - (ar.top + al)) k ∨
        inRange ret al k := by
      have hcap58 := harWf.2.1
      rw [hretEq]; simp only [inRange]
      have hsub : k - (ar.bufPtr + BitVec.ofNat 64 (ar.top + al)) =
          (k - (ar.bufPtr + BitVec.ofNat 64 ar.top)) - BitVec.ofNat 64 al := by
        rw [BitVec.ofNat_add]; bv_omega
      have halLt : al < 2 ^ 64 := by omega
      have halNat : (BitVec.ofNat 64 al).toNat = al := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halLt]
      rw [hsub]
      by_cases hlt : (k - (ar.bufPtr + BitVec.ofNat 64 ar.top)).toNat < al
      · constructor <;> intro _
        · exact .inr hlt
        · omega
      · have hsubNat : ((k - (ar.bufPtr + BitVec.ofNat 64 ar.top)) - BitVec.ofNat 64 al).toNat =
            (k - (ar.bufPtr + BitVec.ofNat 64 ar.top)).toNat - al := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, halNat]; omega), halNat]
        rw [hsubNat]
        constructor
        · intro h; exact .inl (by omega)
        · rintro (h | h) <;> omega
    dsimp only [ArenaState.bump]; grind

private theorem flintPolyCtxPtrs_dom {ctx pool arena : BitVec 64} {st1 st2 : PoolState}
    {ar : ArenaState} {m1 m2 : Mem 64} (hw1 : st1.Wf) (hw2 : st2.Wf) (hExt : st1.Extends st2)
    (harWf : ar.Wf) (h1 : FlintPolyCtxPtrs ctx pool arena st1 ar m1)
    (h2 : FlintPolyCtxPtrs ctx pool arena st2 ar m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  have h1' : (cell64 ctx pool ⋆ (cell64 (ctx + 8#64) arena ⋆
      (BiPool.At pool st1 ⋆ FlintArenaAt arena ar))) m1 := by
    unfold FlintPolyCtxPtrs at h1; framecalc using h1
  have h2' : (cell64 ctx pool ⋆ (cell64 (ctx + 8#64) arena ⋆
      (BiPool.At pool st2 ⋆ FlintArenaAt arena ar))) m2 := by
    unfold FlintPolyCtxPtrs at h2; framecalc using h2
  rcases sep_iff.mp h1' with ⟨c1, r1, hu1, _, hc1, hr1⟩
  rcases sep_iff.mp h2' with ⟨c2, r2, hu2, _, hc2, hr2⟩
  rcases sep_iff.mp hr1 with ⟨c1', r1', hu1', _, hc1', hr1'⟩
  rcases sep_iff.mp hr2 with ⟨c2', r2', hu2', _, hc2', hr2'⟩
  rcases sep_iff.mp hr1' with ⟨b1, a1, hub1, _, hb1, ha1⟩
  rcases sep_iff.mp hr2' with ⟨b2, a2, hub2, _, hb2, ha2⟩
  intro k
  rw [← hu1, ← hu2, ← hu1', ← hu2', ← hub1, ← hub2]
  simp only [union_eq, mem_union_iff, cell64_dom hc1 k, cell64_dom hc2 k,
    cell64_dom hc1' k, cell64_dom hc2' k, biPool_at_dom hw1 hw2 hExt hb1 hb2 k,
    flintArenaAt_dom harWf ha1 k, flintArenaAt_dom harWf ha2 k]

theorem fmpz_poly_power_sums_naive_dom_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzPolyPowerSumsNaiveDomSpecMod xs m Q X →
      Func.wp Γ fmpz_poly_power_sums_naive.body xs m Q X := by
  rintro ⟨pool, psPtr, monicPtr, maxK, ⟨⟩⟩ m Q X
    ⟨st, M, allocM, dM, psWs, R, hwf, hpsLe, hps58, hm, hQ⟩
  let Γ1 : Env := fun f as bs xs m0 P0 E0 =>
    Γ f as bs xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0
  have hmSplit : (WithDom (FmpzPolyAtCap st monicPtr M allocM) dM ⋆
      ((BiPool.At pool st ⋆ array64 psPtr psWs) ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hmSplit with ⟨mp0, mRest0, hu0, hd0, hmp0, hmRest0⟩
  rcases sep_iff.mp hmRest0 with ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, hmR0⟩
  have hmSpec : (BiPool.At pool st ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st monicPtr M ⋆ Eq mR0) m := by
    have h1 : (FmpzPolyAt st monicPtr M ⋆
        ((BiPool.At pool st ⋆ array64 psPtr psWs) ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mp0, mRest0, hu0, hd0,
        ⟨hmp0.1.1, by rcases hmp0.1.2 with ⟨c, hs, tl, hhs, hsum, hlt, hden, hmem⟩
                      exact ⟨c, hs, tl, hhs, by omega, hden, by simpa [hsum] using hmem⟩⟩,
        sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
    framecalc using h1
  refine wp_mono (Q := fun r m' => ((∀ k, k ∈ m' ↔ k ∈ m) → Q r m') ∧ ∀ k, k ∈ m' ↔ k ∈ m)
    (fun r m' ⟨h1, h2⟩ => h1 h2) (fun _ _ _ _ h => h) _ m ?_
  refine wp_dom_eq fmpz_poly_power_sums_naive_wf (fun _ _ _ _ _ _ _ h => h) _ m ?_
  refine fmpz_poly_power_sums_naive_wp Γ1 (qdb_biFromI64_dom hFromOom) (qdb_biMul_dom hMulOom)
    (qdb_biAdd_dom hAddOom) (qdb_biNeg_dom hNegOom) (pool, psPtr, monicPtr, maxK, ()) m
    (fun r m' => (∀ k, k ∈ m' ↔ k ∈ m) → Q r m') X
    ⟨st, M, psWs, Eq mR0, hwf, hpsLe, hps58, hmSpec, fun rc st' psWs' m' h01 hwf' hExt hLen =>
      ⟨fun h1 hM2 psZs hZLen hDen hVals hm' hdomAll => ?_, fun h0 hm' hdomAll => ?_⟩⟩
  · have hm'S : (FmpzPolyAt st' monicPtr M ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ Eq mR0)) m' := by framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1, hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monicPtr M allocM) dM)
        (P2 := FmpzPolyAt st' monicPtr M)
        (Q1 := (BiPool.At pool st ⋆ array64 psPtr psWs) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mb1, ma1, hub1, _, hmb1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mb2, ma2, hub2, _, hmb2, hma2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, hLen])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1, hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1, fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' psWs' m' h01 hwf' hExt hLen).1 h1 hM2 psZs hZLen hDen hVals
      (by framecalc using hFin)
  · have hm'S : (FmpzPolyAt st' monicPtr M ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ Eq mR0)) m' := by framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1, hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monicPtr M allocM) dM)
        (P2 := FmpzPolyAt st' monicPtr M)
        (Q1 := (BiPool.At pool st ⋆ array64 psPtr psWs) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mb1, ma1, hub1, _, hmb1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mb2, ma2, hub2, _, hmb2, hma2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, hLen])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1, hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psWs') ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1, fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' psWs' m' h01 hwf' hExt hLen).2 h0 (by framecalc using hFin)

theorem fmpz_poly_power_sums_to_poly_dom_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpzPolyPowerSumsToPolyDomSpecMod xs m Q X →
      Func.wp Γ fmpz_poly_power_sums_to_poly.body xs m Q X := by
  rintro ⟨pool, outPtr, psPtr, deg, ⟨⟩⟩ m Q X
    ⟨st, psHs, psZs, cap, dOut, R, hwf, hd1, hpsLe, hps58, hzLen, hDen, hm, hQ⟩
  let Γ1 : Env := fun f as bs xs m0 P0 E0 =>
    Γ f as bs xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0
  have hmSplit : (WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
      ((BiPool.At pool st ⋆ array64 psPtr psHs) ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hmSplit with ⟨mp0, mRest0, hu0, hd0, hmp0, hmRest0⟩
  rcases sep_iff.mp hmRest0 with ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, hmR0⟩
  have hmSpec :
      (BiPool.At pool st ⋆ FmpzPolySlotCap outPtr cap ⋆ array64 psPtr psHs ⋆ Eq mR0) m := by
    have h1 : (FmpzPolySlotCap outPtr cap ⋆
        ((BiPool.At pool st ⋆ array64 psPtr psHs) ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mp0, mRest0, hu0, hd0, hmp0.1, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
    framecalc using h1
  refine wp_mono (Q := fun r m' => ((∀ k, k ∈ m' ↔ k ∈ m) → Q r m') ∧ ∀ k, k ∈ m' ↔ k ∈ m)
    (fun r m' ⟨h1, h2⟩ => h1 h2) (fun _ _ _ _ h => h) _ m ?_
  refine wp_dom_eq fmpz_poly_power_sums_to_poly_wf (fun _ _ _ _ _ _ _ h => h) _ m ?_
  refine fmpz_poly_power_sums_to_poly_wp Γ1 (qdb_biFromI64_dom hFromOom) (qdb_biMul_dom hMulOom)
    (qdb_biAdd_dom hAddOom) (qdb_biNeg_dom hNegOom) (qdb_biDivMod_dom hDivOom)
    (pool, outPtr, psPtr, deg, ()) m (fun r m' => (∀ k, k ∈ m' ↔ k ∈ m) → Q r m') X
    ⟨st, psHs, psZs, cap, Eq mR0, hwf, hd1, hpsLe, hps58, hzLen, hDen, hmSpec,
      fun rc st' m' h01 hwf' hExt =>
      ⟨fun h1 Out hOL hOLead hORec hm' hdomAll => ?_, fun h0 hm' hdomAll => ?_⟩⟩
  · have hm'S : (FmpzPolyAtCap st' outPtr Out cap ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ Eq mR0)) m' := by framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolySlotCap outPtr cap) dOut)
        (P2 := FmpzPolyAtCap st' outPtr Out cap)
        (Q1 := (BiPool.At pool st ⋆ array64 psPtr psHs) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mb1, ma1, hub1, _, hmb1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mb2, ma2, hub2, _, hmb2, hma2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' outPtr Out cap) dOut ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', ⟨hmp1, fun k => (hdomP k).trans (hmp0.2 k)⟩,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' m' h01 hwf' hExt).1 h1 Out hOL hOLead hORec (by framecalc using hFin)
  · have hm'S : (FmpzPolySlotCap outPtr cap ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ Eq mR0)) m' := by framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolySlotCap outPtr cap) dOut)
        (P2 := FmpzPolySlotCap outPtr cap)
        (Q1 := (BiPool.At pool st ⋆ array64 psPtr psHs) ⋆ Eq mR0)
        (Q2 := (BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mb1, ma1, hub1, _, hmb1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mb2, ma2, hub2, _, hmb2, hma2⟩
          rw [← huc1, ← huc2, ← hub1, ← hub2]
          simp only [union_eq, mem_union_iff, biPool_at_dom hwf hwf' hExt hmb1 hmb2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolySlotCap outPtr cap) dOut ⋆
        ((BiPool.At pool st' ⋆ array64 psPtr psHs) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', ⟨hmp1, fun k => (hdomP k).trans (hmp0.2 k)⟩,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' m' h01 hwf' hExt).2 h0 (by framecalc using hFin)

theorem fmpz_poly_mulmod_monic_inplace_a_dom_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicInplaceADomSpecMod xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, b, monic, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, A, B, allocM, dM, aHs, bHs, R, hEqA, hwf, harWf, hM2, hMlead,
      haL, hbL, hAL, hBL, hdA, hdB, hm, hQ⟩
  let Γ1 : Env := fun f as bs xs m0 P0 E0 =>
    Γ f as bs xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0
  have hmSplit : (WithDom (FmpzPolyAtCap st monic M allocM) dM ⋆
      ((FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆ array64 b bHs) ⋆ R)) m := by
    framecalc using hm
  rcases sep_iff.mp hmSplit with ⟨mp0, mRest0, hu0, hd0, hmp0, hmRest0⟩
  rcases sep_iff.mp hmRest0 with ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, hmR0⟩
  have hMlt : M.length < 2 ^ 58 := by
    rcases hmp0.1.2 with ⟨_, hs, tl, hhs, hsum, hlt, _, _⟩; omega
  have hmSpec : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆ array64 b bHs ⋆
      FmpzPolyAt st monic M ⋆ Eq mR0) m := by
    have h1 : (FmpzPolyAt st monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆ array64 b bHs) ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mp0, mRest0, hu0, hd0,
        ⟨hmp0.1.1, by rcases hmp0.1.2 with ⟨c, hs, tl, hhs, hsum, hlt, hden, hmem⟩
                      exact ⟨c, hs, tl, hhs, by omega, hden, by simpa [hsum] using hmem⟩⟩,
        sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
    framecalc using h1
  refine wp_mono (Q := fun r m' => ((∀ k, k ∈ m' ↔ k ∈ m) → Q r m') ∧ ∀ k, k ∈ m' ↔ k ∈ m)
    (fun r m' ⟨h1, h2⟩ => h1 h2) (fun _ _ _ _ h => h) _ m ?_
  refine wp_dom_eq fmpz_poly_mulmod_monic_wf (fun _ _ _ _ _ _ _ h => h) _ m ?_
  refine fmpz_poly_mulmod_monic_inplace_a_wp Γ1 (qdb_arenaAlloc_dom hAlloc) (qdb_biMul_dom hMulOom)
    (qdb_biAdd_dom hAddOom) (qdb_biSub_dom hSubOom) (ctx, res, a, b, monic, ()) m
    (fun r m' => (∀ k, k ∈ m' ↔ k ∈ m) → Q r m') X
    ⟨pool, arena, st, ar, M, A, B, aHs, bHs, Eq mR0, hEqA, hwf, harWf, hM2, hMlead,
      haL, hbL, hAL, hBL, hdA, hdB, hmSpec, fun rc st' aHs' m' h01 hwf' hExt haL' =>
      ⟨fun h1 Res Qp hRL hRD hRM hm' hdomAll => ?_, fun h0 hm' hdomAll => ?_⟩⟩
  · have hm'S : (FmpzPolyAt st' monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ Eq mR0))
        m' := by
      framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monic M allocM) dM)
        (P2 := FmpzPolyAt st' monic M)
        (Q1 := (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆ array64 b bHs) ⋆ Eq mR0)
        (Q2 := (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          have hc1' : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
              (array64 a aHs ⋆ array64 b bHs)) mc1 := by
            framecalc using hmc1
          have hc2' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆
              (array64 a aHs' ⋆ array64 b bHs)) mc2 := by
            framecalc using hmc2
          rcases sep_iff.mp hc1' with ⟨mp_1, mab1, hup1, _, hmp_1, hmab1⟩
          rcases sep_iff.mp hc2' with ⟨mp_2, mab2, hup2, _, hmp_2, hmab2⟩
          rcases sep_iff.mp hmab1 with ⟨ma1, mb1, huab1, _, hma1, hmb1⟩
          rcases sep_iff.mp hmab2 with ⟨ma2, mb2, huab2, _, hma2, hmb2⟩
          rw [← huc1, ← huc2, ← hup1, ← hup2, ← huab1, ← huab2]
          simp only [union_eq, mem_union_iff,
            flintPolyCtxPtrs_dom hwf hwf' hExt harWf hmp_1 hmp_2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, haL, haL',
            array64_dom (by omega) hmb1 k, array64_dom (by omega) hmb2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monic M allocM) dM ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' aHs' m' h01 hwf' hExt haL').1 h1 Res Qp hRL hRD hRM (by framecalc using hFin)
  · have hm'S : (FmpzPolyAt st' monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ Eq mR0))
        m' := by
      framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monic M allocM) dM)
        (P2 := FmpzPolyAt st' monic M)
        (Q1 := (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆ array64 b bHs) ⋆ Eq mR0)
        (Q2 := (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          have hc1' : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
              (array64 a aHs ⋆ array64 b bHs)) mc1 := by
            framecalc using hmc1
          have hc2' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆
              (array64 a aHs' ⋆ array64 b bHs)) mc2 := by
            framecalc using hmc2
          rcases sep_iff.mp hc1' with ⟨mp_1, mab1, hup1, _, hmp_1, hmab1⟩
          rcases sep_iff.mp hc2' with ⟨mp_2, mab2, hup2, _, hmp_2, hmab2⟩
          rcases sep_iff.mp hmab1 with ⟨ma1, mb1, huab1, _, hma1, hmb1⟩
          rcases sep_iff.mp hmab2 with ⟨ma2, mb2, huab2, _, hma2, hmb2⟩
          rw [← huc1, ← huc2, ← hup1, ← hup2, ← huab1, ← huab2]
          simp only [union_eq, mem_union_iff,
            flintPolyCtxPtrs_dom hwf hwf' hExt harWf hmp_1 hmp_2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, haL, haL',
            array64_dom (by omega) hmb1 k, array64_dom (by omega) hmb2 k])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monic M allocM) dM ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs' ⋆ array64 b bHs) ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' aHs' m' h01 hwf' hExt haL').2 h0 (by framecalc using hFin)

theorem fmpz_poly_mulmod_monic_sq_dom_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec) :
    ∀ xs m Q X, fmpzPolyMulmodMonicSqDomSpecMod xs m Q X →
      Func.wp Γ fmpz_poly_mulmod_monic.body xs m Q X := by
  rintro ⟨ctx, res, a, b, monic, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, A, allocM, dM, aHs, R, hEqA, hEqB, hwf, harWf, hM2, hMlead,
      haL, hAL, hdA, hm, hQ⟩
  let Γ1 : Env := fun f as bs xs m0 P0 E0 =>
    Γ f as bs xs m0 (fun r m' => P0 r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) E0
  have hmSplit : (WithDom (FmpzPolyAtCap st monic M allocM) dM ⋆
      ((FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs) ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hmSplit with ⟨mp0, mRest0, hu0, hd0, hmp0, hmRest0⟩
  rcases sep_iff.mp hmRest0 with ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, hmR0⟩
  have hMlt : M.length < 2 ^ 58 := by
    rcases hmp0.1.2 with ⟨_, hs, tl, hhs, hsum, hlt, _, _⟩; omega
  have hmSpec : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs ⋆
      FmpzPolyAt st monic M ⋆ Eq mR0) m := by
    have h1 : (FmpzPolyAt st monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs) ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mp0, mRest0, hu0, hd0,
        ⟨hmp0.1.1, by rcases hmp0.1.2 with ⟨c, hs, tl, hhs, hsum, hlt, hden, hmem⟩
                      exact ⟨c, hs, tl, hhs, by omega, hden, by simpa [hsum] using hmem⟩⟩,
        sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
    framecalc using h1
  refine wp_mono (Q := fun r m' => ((∀ k, k ∈ m' ↔ k ∈ m) → Q r m') ∧ ∀ k, k ∈ m' ↔ k ∈ m)
    (fun r m' ⟨h1, h2⟩ => h1 h2) (fun _ _ _ _ h => h) _ m ?_
  refine wp_dom_eq fmpz_poly_mulmod_monic_wf (fun _ _ _ _ _ _ _ h => h) _ m ?_
  refine fmpz_poly_mulmod_monic_sq_wp Γ1 (qdb_arenaAlloc_dom hAlloc) (qdb_biMul_dom hMulOom)
    (qdb_biAdd_dom hAddOom) (qdb_biSub_dom hSubOom) (ctx, res, a, b, monic, ()) m
    (fun r m' => (∀ k, k ∈ m' ↔ k ∈ m) → Q r m') X
    ⟨pool, arena, st, ar, M, A, aHs, Eq mR0, hEqA, hEqB, hwf, harWf, hM2, hMlead,
      haL, hAL, hdA, hmSpec, fun rc st' aHs' m' h01 hwf' hExt haL' =>
      ⟨fun h1 Res Qp hRL hRD hRM hm' hdomAll => ?_, fun h0 hm' hdomAll => ?_⟩⟩
  · have hm'S : (FmpzPolyAt st' monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ Eq mR0)) m' := by
      framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monic M allocM) dM)
        (P2 := FmpzPolyAt st' monic M)
        (Q1 := (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs) ⋆ Eq mR0)
        (Q2 := (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mp_1, ma1, hup1, _, hmp_1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mp_2, ma2, hup2, _, hmp_2, hma2⟩
          rw [← huc1, ← huc2, ← hup1, ← hup2]
          simp only [union_eq, mem_union_iff,
            flintPolyCtxPtrs_dom hwf hwf' hExt harWf hmp_1 hmp_2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, haL, haL'])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monic M allocM) dM ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' aHs' m' h01 hwf' hExt haL').1 h1 Res Qp hRL hRD hRM (by framecalc using hFin)
  · have hm'S : (FmpzPolyAt st' monic M ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ Eq mR0)) m' := by
      framecalc using hm'
    rcases sep_iff.mp hm'S with ⟨mp1, mRest1, hu1, hd1', hmp1, hmRest1⟩
    have hdomP : ∀ k, k ∈ mp1 ↔ k ∈ mp0 :=
      sep_sub_dom_eq (P1 := WithDom (FmpzPolyAtCap st monic M allocM) dM)
        (P2 := FmpzPolyAt st' monic M)
        (Q1 := (FlintPolyCtxPtrs ctx pool arena st ar ⋆ array64 a aHs) ⋆ Eq mR0)
        (Q2 := (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ Eq mR0)
        hdomAll (fun mq1 mq2 hq1 hq2 k => by
          rcases sep_iff.mp hq1 with ⟨mc1, mr1, huc1, _, hmc1, rfl⟩
          rcases sep_iff.mp hq2 with ⟨mc2, mr2, huc2, _, hmc2, rfl⟩
          rcases sep_iff.mp hmc1 with ⟨mp_1, ma1, hup1, _, hmp_1, hma1⟩
          rcases sep_iff.mp hmc2 with ⟨mp_2, ma2, hup2, _, hmp_2, hma2⟩
          rw [← huc1, ← huc2, ← hup1, ← hup2]
          simp only [union_eq, mem_union_iff,
            flintPolyCtxPtrs_dom hwf hwf' hExt harWf hmp_1 hmp_2 k,
            array64_dom (by omega) hma1 k, array64_dom (by omega) hma2 k, haL, haL'])
        mp0 mp1 hmp0 hmp1 ⟨mRest0, hu0, hd0, sep_iff.mpr ⟨mCtx0, mR0, huR0, hdR0, hmCtx0, rfl⟩⟩
        ⟨mRest1, hu1, hd1', hmRest1⟩
    have hFin : (WithDom (FmpzPolyAtCap st' monic M allocM) dM ⋆
        ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆ array64 a aHs') ⋆ R)) m' :=
      sep_iff.mpr ⟨mp1, mRest1, hu1, hd1', fmpzPolyAt_to_atCap_of_dom hmp0 hmp1 hdomP,
        sep_mono_r (fun _ h => h ▸ hmR0) hmRest1⟩
    exact (hQ rc st' aHs' m' h01 hwf' hExt haL').2 h0 (by framecalc using hFin)

/-! ## 6. `fmpz_poly_composed_{pow,op}_monic_ptrs_wp` & `flintFmpzPolyQqbarSegCert` -/

private theorem comp_pow_deg1_ptrs_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    {ctx rz monic e pool arena cRz m0H : BitVec 64} {st : PoolState} {ar : ArenaState}
    {c0 : Int} {nRz cap allocM : Nat} {dRz dM : BitVec 64 → Prop}
    {wsRz : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hePos : 1 ≤ e.toNat) (hnRzLe : nRz ≤ cap)
    (hwsRzLen : wsRz.length = cap) (hcapGe : 2 ≤ cap) (hltRz : cap < 2 ^ 58)
    (hdRz : ∀ k, dRz k ↔ inRange rz 24 k ∨ inRange cRz (8 * cap) k)
    (hdM0 : BigInt.Denotes st m0H c0)
    (hflatRz : (cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
      cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
        WithDom (FmpzPolyAtCap st monic [c0, 1] allocM) dM ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, 1 ≤ e.toNat → Rz.length = 2 → zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (qMatPowSpec (companionMatSpec
            (([c0, 1] : FmpzPoly).map fun c : Int => (c : Rat))) e.toNat) →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzPolyAtCap st' rz Rz cap) dRz ⋆
          WithDom (FmpzPolyAtCap st' monic [c0, 1] allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzPolySlotCap rz cap) dRz ⋆
          WithDom (FmpzPolyAtCap st' monic [c0, 1] allocM) dM ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var pool, Arg.var m0H, ())
      fun p_12 => Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_13 =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_14 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p_14.1, Arg.imm 0, ()) } fun p_15 =>
          Expr.jnz (Arg.var p_15.1) (Expr.ret (Arg.imm 0, ()))
            (Expr.load i64 (Arg.var rz) fun ld =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.imm 0, Arg.imm 8, ()) } fun p_16 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ld, Arg.var p_16.1, ()) } fun p_17 =>
             Expr.store (t := i64) (Arg.var p_14.1) (Arg.var p_17.1)
               (Expr.load i64 (Arg.var rz) fun ld =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p_18 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ld, Arg.var p_18.1, ()) } fun p_19 =>
                Expr.store (t := i64) (Arg.imm 3) (Arg.var p_19.1)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var rz, Arg.imm 8, ()) } fun p =>
                   Expr.store (t := i64) (Arg.imm 2) (Arg.var p.1)
                     (Expr.ret (Arg.imm 1, ())))))) Blocks.nil)
          (fun Js =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                args := (Arg.var p_13.1, Arg.imm 0, ()) } fun p =>
            Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
              (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
                (Arg.var pool, Arg.var p_13.1, ()) fun p =>
                Expr.jump Js.1 (Arg.var p.1, ())))) Blocks.nil)
        (fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p_12.1, Arg.imm 0, ()) } fun p_13 =>
          Expr.jnz (Arg.var p_13.1) (Expr.jump Js.1 (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
              (Arg.var pool, Arg.var p_12.1, Arg.var e, ()) fun p =>
              Expr.jump Js.1 (Arg.var p.1, ())))) m := by
  refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, c0, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
    cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
    cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
    WithDom (FmpzPolyAtCap st monic [c0, 1] allocM) dM ⋆ R,
    hwf, hdM0, by framecalc using hflatRz, ?_⟩
  dsimp only; intro r0 st1 m1 hwf1 hExt1 hr0Res hm1
  have hm1M := sep_mono (P' := WithDom (FmpzPolyAtCap st1 monic [c0, 1] allocM) dM)
    (fun _ h => ⟨FmpzPolyAtCap.mono hExt1 h.1, h.2⟩)
    (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st monic [c0, 1] allocM) dM ⋆ _) m1)
  fjoin_vars (inv := fun reH m2 =>
    ∃ st2 : PoolState, st2.Wf ∧ st.Extends st2 ∧
      (reH = 0#64 ∨ BigInt.Denotes st2 reH (polyIntPow (-c0) e.toNat)) ∧
      (BiPool.At pool st2 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
       cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
       cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
       WithDom (FmpzPolyAtCap st2 monic [c0, 1] allocM) dM ⋆ R) m2)
  · rintro ⟨st2, hwf2, hExt02, hreRes, hm2⟩
    fjoin_vars (inv := fun c0H m3 =>
      ∃ st3 : PoolState, st3.Wf ∧ st.Extends st3 ∧
        (c0H = 0#64 ∨ BigInt.Denotes st3 c0H (-(polyIntPow (-c0) e.toNat))) ∧
        (BiPool.At pool st3 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
         cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
         cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
         WithDom (FmpzPolyAtCap st3 monic [c0, 1] allocM) dM ⋆ R) m3)
    · rintro ⟨st3, hwf3, hExt03, hc0Res, hm3⟩
      fbranch hc00 hc0Nz
      · have hsp := fmpzPolySlotCap_withDom_pack (D := dRz) hnRzLe hwsRzLen hltRz hdRz
          (by framecalc using hm3 : (cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
            cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆ _) m3)
        have hctx3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
          (arenaPtr := arena) (st := st3) (ar := ar)
          (by framecalc using hsp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st3 ⋆ FlintArenaAt arena ar ⋆ _) m3)
        exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl (by framecalc using hctx3)
      · have hc0Den := hc0Res.resolve_left hc0Nz
        have hldCRz : loadVal m3 i64 rz = some cRz := loadVal_cell64 (by framecalc using hm3)
        obtain ⟨hs1, hmr1⟩ := array64_store_idx (i := 0#64) (v := c0H)
          (by change 0 < wsRz.length; omega)
          (by framecalc using hm3 : (array64 cRz wsRz ⋆ _) m3)
        obtain ⟨hs2, hmr2⟩ := array64_store_idx (m := storeMem m3 i64 (cRz + 0#64 * 8#64) c0H)
          (i := 1#64) (v := 3#64)
          (by change 1 < (wsRz.set 0 c0H).length; simp [hwsRzLen]; omega)
          (by framecalc using hmr1)
        obtain ⟨hs3, hmr3⟩ := store_cell64 (a := rz + 8#64)
          (m := storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64 (cRz + 1#64 * 8#64) 3#64)
          2#64 (by framecalc using hmr2)
        have hset2 : (wsRz.set 0 c0H).set 1 3#64 = [c0H, 3#64] ++ wsRz.drop 2 := by
          cases wsRz with
          | nil => simp at hwsRzLen; omega
          | cons a0 tl =>
            cases tl with
            | nil => simp at hwsRzLen; omega
            | cons a1 tl2 => rfl
        let Rz : FmpzPoly := [-(polyIntPow (-c0) e.toNat), 1]
        have hRzNorm : zPolyIsNormal Rz := by simp [Rz, zPolyIsNormal, zPolyNormalise]
        have hmr3' : (cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 Rz.length) ⋆
            cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆
            array64 cRz ([c0H, 3#64] ++ wsRz.drop 2) ⋆
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
              FlintArenaAt arena ar ⋆ WithDom (FmpzPolyAtCap st3 monic [c0, 1] allocM) dM ⋆ R))
            (storeMem (storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64
              (cRz + 1#64 * 8#64) 3#64) i64 (rz + 8#64) 2#64) := by
          rw [← hset2]
          change (cell64 rz cRz ⋆ cell64 (rz + 8#64) 2#64 ⋆
            cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆
            array64 cRz ((wsRz.set 0 c0H).set 1 3#64) ⋆ _) _
          framecalc using hmr3
        have hpackRz := fmpzPolyAtCap_withDom_pack (st := st3) (p := rz) (cPtr := cRz)
          (P := Rz) (hs := [c0H, 3#64]) (tail := wsRz.drop 2) (alloc := cap) (D := dRz)
          hRzNorm rfl (by simp [hwsRzLen]; omega) hltRz
          ⟨hc0Den, BigInt.Denotes.one st3, trivial⟩ hdRz hmr3'
        have hctx3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
          (arenaPtr := arena) (st := st3) (ar := ar)
          (m := storeMem (storeMem (storeMem m3 i64 (cRz + 0#64 * 8#64) c0H) i64
            (cRz + 1#64 * 8#64) 3#64) i64 (rz + 8#64) 2#64)
          (by framecalc using hpackRz)
        wp_unfold
        refine ⟨cRz, hldCRz, hs1, cRz, loadVal_cell64 (by framecalc using hmr1), hs2, hs3, ?_⟩
        exact (hQ 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl Rz hePos rfl
          (by simp [Rz, zPolyLead, zPolyNormalise, polyLastD])
          (by rw [qMatPowSpec_eq, companionMatSpec_eq]; exact evalMatPoly_deg1_pow)
          (by framecalc using hctx3)
    · fbranch hre0 hreNz
      · exact hJ 0#64 m2 ⟨st2, hwf2, hExt02, Or.inl rfl, hm2⟩
      · have hreDen := hreRes.resolve_left hreNz
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, polyIntPow (-c0) e.toNat, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          FlintArenaAt arena ar ⋆ cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
          cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
          WithDom (FmpzPolyAtCap st2 monic [c0, 1] allocM) dM ⋆ R,
          hwf2, hreDen, by framecalc using hm2, ?_⟩
        dsimp only; intro c0H st3 m3 hwf3 hExt23 hc0Res hm3
        have hm3M := sep_mono (P' := WithDom (FmpzPolyAtCap st3 monic [c0, 1] allocM) dM)
          (fun _ h => ⟨FmpzPolyAtCap.mono hExt23 h.1, h.2⟩)
          (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st2 monic [c0, 1] allocM) dM ⋆ _) m3)
        exact hJ c0H m3 ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt23, hc0Res,
          by framecalc using hm3M⟩
  · fbranch hr00 hr0Nz
    · exact hJ 0#64 m1 ⟨st1, hwf1, hExt1, Or.inl rfl, by framecalc using hm1M⟩
    · have hr0Den := hr0Res.resolve_left hr0Nz
      refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, -c0, cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
        cell64 rz cRz ⋆ cell64 (rz + 8#64) (BitVec.ofNat 64 nRz) ⋆
        cell64 (rz + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cRz wsRz ⋆
        WithDom (FmpzPolyAtCap st1 monic [c0, 1] allocM) dM ⋆ R,
        hwf1, hr0Den, by framecalc using hm1M, ?_⟩
      dsimp only; intro reH st2 m2 hwf2 hExt12 hreRes hm2
      have hm2M := sep_mono (P' := WithDom (FmpzPolyAtCap st2 monic [c0, 1] allocM) dM)
        (fun _ h => ⟨FmpzPolyAtCap.mono hExt12 h.1, h.2⟩)
        (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st1 monic [c0, 1] allocM) dM ⋆ _) m2)
      exact hJ reH m2 ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt12, hreRes,
        by framecalc using hm2M⟩


private theorem comp_pow_binpow_dom_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulModA : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceADomSpecMod)
    (hMulModSq : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqDomSpecMod)
    {ctx pool arena rz monic e paP psP accP pwrP curP : BitVec 64}
    {st st1 : PoolState} {ar arF : ArenaState} {d cap allocM : Nat}
    {dRz dM : BitVec 64 → Prop}
    {paWs1 psWs0 accWs0 pwrWs0 curWs0 : List (BitVec 64)} {accZ0 pwrZ0 M : FmpzPoly}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {eAfter : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hmonM : zPolyIsMonic M) (hM2 : 2 ≤ M.length) (hd : d = M.length - 1)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (harFWf : arF.Wf)
    (haccL0 : accWs0.length = d) (hpwrL0 : pwrWs0.length = d)
    (haccZL0 : accZ0.length = d) (hpwrZL0 : pwrZ0.length = d)
    (haccDen0 : BigIntListDenotes st1 accWs0 accZ0) (hpwrDen0 : BigIntListDenotes st1 pwrWs0 pwrZ0)
    (hEvAcc0 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) accZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 0).get i j)
    (hEvPwr0 : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) pwrZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 1).get i j)
    (hm0 : CompPowHeapP ctx pool arena paP psP accP pwrP curP st1 ar arF paWs1 psWs0 accWs0 pwrWs0
      curWs0 (WithDom (FmpzPolySlotCap rz cap) dRz)
      (fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM) R m0)
    (hAfter : ∀ (okL curE : BitVec 64) (stL : PoolState) (accL pwrL : List (BitVec 64))
      (accZ : FmpzPoly) (mL : Mem 64),
      stL.Wf → st.Extends stL → st1.Extends stL → (okL = 0#64 ∨ okL = 1#64) →
      (curE = 0#64 ∨ okL = 0#64) → accL.length = d → pwrL.length = d →
      (okL = 1#64 → accZ.length = d ∧ BigIntListDenotes stL accL accZ ∧
        ∀ i j, i < d → j < d →
          (evalMatPoly (companionMat (zPolyToQ M)) accZ d).get i j =
            (qMatPow (companionMat (zPolyToQ M)) e.toNat).get i j) →
      CompPowHeapP ctx pool arena paP psP accP pwrP curP stL ar arF paWs1 psWs0 accL pwrL curWs0
        (WithDom (FmpzPolySlotCap rz cap) dRz)
        (fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM) R mL →
      wp Γ Q X (eAfter (okL, curE, ())) mL) :
    wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_36 =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eAfter p_36) Blocks.nil) fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
            args := (Arg.var p_36.2.1, Arg.imm 0, ()) } fun p_37 =>
        Expr.jnz (Arg.var p_37.1)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
              args := (Arg.var p_36.1, Arg.imm 0, ()) } fun p_38 =>
          Expr.jnz (Arg.var p_38.1) (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_39 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_40 =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons
                (fun p => Expr.jump Js_2.1 (Arg.var p.1, Arg.var p_40.1, ()))
                Blocks.nil) fun Js =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                  args := (Arg.var p_40.1, Arg.imm 0, ()) } fun p_41 =>
              Expr.jnz (Arg.var p_41.1)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                    args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_42 =>
                Expr.jnz (Arg.var p_42.1)
                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                    "fmpz_poly_mulmod_monic"
                    (Arg.var ctx, Arg.var pwrP, Arg.var pwrP, Arg.var pwrP, Arg.var monic, ())
                    fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                  Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                    (Expr.jump Js.1 (Arg.var p_39.1, ())))
                (Expr.jump Js.1 (Arg.var p_39.1, ())))
                (Expr.jump Js.1 (Arg.var p_39.1, ()))) Blocks.nil) fun Js =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.and i64,
                args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_39 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_40 =>
            Expr.jnz (Arg.var p_40.1)
              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_mulmod_monic"
              (Arg.var ctx, Arg.var accP, Arg.var accP, Arg.var pwrP, Arg.var monic, ()) fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                (Expr.jump Js.1 (Arg.var p_36.1, ())))
            (Expr.jump Js.1 (Arg.var p_36.1, ())))
          (Expr.jump Js.1 ())) (Expr.jump Js.1 ())) Blocks.nil)
      (fun Js => Expr.jump Js.1 (Arg.imm 1, Arg.var e, ()))) m0 := by
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hCMsq : CM.rows = CM.cols := rfl
  fwhile_vars (μ := fun _ ce => ce.toNat)
    (inv := fun okL curE mL =>
      ∃ (stL : PoolState) (accL pwrL : List (BitVec 64)) (accZ pwrZ : FmpzPoly) (eAcc ePwr : Nat),
        stL.Wf ∧ st.Extends stL ∧ st1.Extends stL ∧ (okL = 0#64 ∨ okL = 1#64) ∧
        accL.length = d ∧ pwrL.length = d ∧
        (okL = 1#64 → accZ.length = d ∧ pwrZ.length = d ∧
          BigIntListDenotes stL accL accZ ∧ BigIntListDenotes stL pwrL pwrZ ∧
          eAcc + ePwr * curE.toNat = e.toNat ∧
          (∀ i j, i < d → j < d → (evalMatPoly CM accZ d).get i j = (qMatPow CM eAcc).get i j) ∧
          (curE ≠ 0#64 → ∀ i j, i < d → j < d →
            (evalMatPoly CM pwrZ d).get i j = (qMatPow CM ePwr).get i j)) ∧
        CompPowHeapP ctx pool arena paP psP accP pwrP curP stL ar arF
          paWs1 psWs0 accL pwrL curWs0 (WithDom (FmpzPolySlotCap rz cap) dRz)
          (fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM) R mL)
  · rintro ⟨stL, accL, pwrL, accZ, pwrZ, eAcc, ePwr, hwfL, hExt0L, hExt1L,
      hokL01, haccLL, hpwrLL, hinvOkL, hmL⟩
    refine wp_join_state0 (α := Unit)
      (Inv := fun _ m' => m' = mL ∧ (curE = 0#64 ∨ okL = 0#64)) ?_ ?_
    · rintro _ _ m' ⟨hm', hExit⟩; subst m'
      refine hAfter okL curE stL accL pwrL accZ mL hwfL hExt0L hExt1L hokL01 hExit
        haccLL hpwrLL (fun h1 => ?_) hmL
      have hce0 : curE.toNat = 0 := by
        rcases hExit with rfl | h0
        · rfl
        · exact absurd (h1.symm.trans h0) (by decide)
      obtain ⟨haccZL, _, hdAccL, _, heSum, hEvAcc, _⟩ := hinvOkL h1
      rw [hce0, Nat.mul_zero, Nat.add_zero] at heSum; rw [heSum] at hEvAcc
      exact ⟨haccZL, hdAccL, hEvAcc⟩
    · intro J0 hJ0
      fbranch hceNz hce0
      · fbranch hokL1Nz hokL0
        · have hokL1 : okL = 1#64 := hokL01.resolve_left hokL1Nz
          obtain ⟨haccZL, hpwrZL, hdAccL, hdPwrL, heSum, hEvAcc, hEvPwr0⟩ := hinvOkL hokL1
          have hEvPwr := hEvPwr0 hceNz
          have hcePos : 0 < curE.toNat := bv64_ne_zero_toNat_pos hceNz
          have hbit : (curE &&& 1).toNat = curE.toNat % 2 := by
            rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
          have hshr : (curE >>> 1).toNat = curE.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          fjoin_vars (inv := fun ok2 m2 =>
            ∃ (st2 : PoolState) (acc2 : List (BitVec 64)) (accZ2 : FmpzPoly) (eAcc2 : Nat),
              st2.Wf ∧ st.Extends st2 ∧ st1.Extends st2 ∧ stL.Extends st2 ∧
              (ok2 = 0#64 ∨ ok2 = 1#64) ∧ acc2.length = d ∧
              (ok2 = 1#64 → accZ2.length = d ∧ BigIntListDenotes st2 acc2 accZ2 ∧
                eAcc2 + (2 * ePwr) * (curE.toNat / 2) = e.toNat ∧
                (∀ i j, i < d → j < d →
                  (evalMatPoly CM accZ2 d).get i j = (qMatPow CM eAcc2).get i j)) ∧
              CompPowHeapP ctx pool arena paP psP accP pwrP curP st2 ar arF
                paWs1 psWs0 acc2 pwrL curWs0 (WithDom (FmpzPolySlotCap rz cap) dRz)
                (fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM) R m2)
          · rintro ⟨st2, acc2, accZ2, eAcc2, hwf2, hExt02, hExt12, hExtL2,
              hok201, hacc2L, hinv2, hm2⟩
            wp_unfold
            fjoin_vars (inv := fun ok3 m3 =>
              ∃ (st3 : PoolState) (pwr3 : List (BitVec 64)) (pwrZ3 : FmpzPoly),
                st3.Wf ∧ st.Extends st3 ∧ st1.Extends st3 ∧ st2.Extends st3 ∧
                (ok3 = 0#64 ∨ ok3 = 1#64) ∧ pwr3.length = d ∧
                (ok3 = 1#64 → accZ2.length = d ∧ pwrZ3.length = d ∧
                  BigIntListDenotes st3 acc2 accZ2 ∧ BigIntListDenotes st3 pwr3 pwrZ3 ∧
                  eAcc2 + (2 * ePwr) * (curE >>> 1).toNat = e.toNat ∧
                  (∀ i j, i < d → j < d →
                    (evalMatPoly CM accZ2 d).get i j = (qMatPow CM eAcc2).get i j) ∧
                  ((curE >>> 1) ≠ 0#64 → ∀ i j, i < d → j < d →
                    (evalMatPoly CM pwrZ3 d).get i j = (qMatPow CM (2 * ePwr)).get i j)) ∧
                CompPowHeapP ctx pool arena paP psP accP pwrP curP st3 ar arF
                  paWs1 psWs0 acc2 pwr3 curWs0 (WithDom (FmpzPolySlotCap rz cap) dRz)
                  (fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM) R m3)
            · rintro ⟨st3, pwr3, pwrZ3, hwf3, hExt03, hExt13, _, hok301, hpwr3L, hinv3, hm3⟩
              exact hBack ok3 (curE >>> 1) m3 (by omega)
                ⟨st3, acc2, pwr3, accZ2, pwrZ3, eAcc2, 2 * ePwr, hwf3, hExt03, hExt13,
                 hok301, hacc2L, hpwr3L, hinv3, hm3⟩
            · fbranch hshrNz hshr0
              · fbranch hok2Nz hok20
                · have hok21 : ok2 = 1#64 := hok201.resolve_left hok2Nz
                  obtain ⟨haccZ2L, hdAcc2, heSum2, hEvAcc2⟩ := hinv2 hok21
                  refine wp_call_spec hMulModSq ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, arena, st2, arF, M, pwrZ, allocM, dM, pwrL, _, rfl, rfl,
                    hwf2, harFWf,
                    hM2, hmonM.2.2, by rw [← hd]; exact hpwrLL, by rw [← hd]; exact hpwrZL,
                    BigIntListDenotes.mono hExtL2 hdPwrL,
                    by unfold CompPowHeapP at hm2; dsimp only at hm2; framecalc using hm2, ?_⟩
                  dsimp only; intro rcSq st3 pwr3 m3 hrcSq hwf3 hExt23 hpwr3L
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  have hExt13 := PoolState.Extends.trans hExt12 hExt23
                  rw [← hd] at hpwr3L
                  constructor
                  · intro _ pwrZ3 Qp hpwrZ3L hdPwr3 hmul3 hm3
                    rw [← hd] at hpwrZ3L
                    fbranch hsq0 hsqNz
                    · exact absurd hsq0 (by decide)
                    · refine hJ ok2 m3 ⟨st3, pwr3, pwrZ3, hwf3, hExt03, hExt13, hExt23, hok201,
                        hpwr3L, fun _ => ⟨haccZ2L, hpwrZ3L, BigIntListDenotes.mono hExt23 hdAcc2,
                          hdPwr3, by rw [hshr]; exact heSum2, hEvAcc2, fun _ i j hi hj => ?_⟩,
                        by unfold CompPowHeapP; dsimp only; framecalc using hm3⟩
                      rw [show 2 * ePwr = ePwr + ePwr by omega]
                      exact comp_pow_mul_ev hmonM hM2 hd hCMrows hCMsq hpwrZL hpwrZL hpwrZ3L hmul3
                        hEvPwr hEvPwr i j hi hj
                  · intro _ hm3
                    fbranch hsq0 hsqNz
                    · exact hJ 0#64 m3 ⟨st3, pwr3, pwrZ, hwf3, hExt03, hExt13, hExt23, Or.inl rfl,
                        hpwr3L, fun h => absurd h (by decide),
                        by unfold CompPowHeapP; dsimp only; framecalc using hm3⟩
                    · exact absurd rfl hsqNz
                · exact hJ ok2 m2 ⟨st2, pwrL, pwrZ, hwf2, hExt02, hExt12,
                    PoolState.Extends.refl st2, hok201, hpwrLL,
                    fun h => absurd (hok20.symm.trans h) (by decide), hm2⟩
              · refine hJ ok2 m2 ⟨st2, pwrL, pwrZ, hwf2, hExt02, hExt12,
                  PoolState.Extends.refl st2, hok201, hpwrLL, fun hok21 => ?_, hm2⟩
                obtain ⟨haccZ2L, hdAcc2, heSum2, hEvAcc2⟩ := hinv2 hok21
                have hdiv0 : curE.toNat / 2 = 0 := by
                  have := congrArg BitVec.toNat hshr0; rwa [hshr] at this
                exact ⟨haccZ2L, hpwrZL, hdAcc2, BigIntListDenotes.mono hExtL2 hdPwrL,
                  by rw [hshr]; exact heSum2, hEvAcc2, fun hne => absurd hshr0 hne⟩
          · fbranch hodd heven
            · have hmod1 : curE.toNat % 2 = 1 := by
                have : curE.toNat % 2 ≠ 0 := fun h0 =>
                  hodd (BitVec.eq_of_toNat_eq (by rw [hbit]; exact h0))
                omega
              refine wp_call_spec hMulModA ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stL, arF, M, accZ, pwrZ, allocM, dM, accL, pwrL, _, rfl,
                hwfL, harFWf,
                hM2, hmonM.2.2, by rw [← hd]; exact haccLL, by rw [← hd]; exact hpwrLL,
                by rw [← hd]; exact haccZL, by rw [← hd]; exact hpwrZL, hdAccL, hdPwrL,
                by unfold CompPowHeapP at hmL; dsimp only at hmL; framecalc using hmL, ?_⟩
              dsimp only; intro rcA st2 acc2 m2 hrcA hwf2 hExtL2 hacc2L
              have hExt02 := PoolState.Extends.trans hExt0L hExtL2
              have hExt12 := PoolState.Extends.trans hExt1L hExtL2
              rw [← hd] at hacc2L
              constructor
              · intro _ accZ2 Qp haccZ2L hdAcc2 hmul2 hm2
                rw [← hd] at haccZ2L
                fbranch ha0 haNz
                · exact absurd ha0 (by decide)
                · refine hJ okL m2 ⟨st2, acc2, accZ2, eAcc + ePwr, hwf2, hExt02, hExt12, hExtL2,
                    hokL01, hacc2L, fun _ => ⟨haccZ2L, hdAcc2, by
                      have : curE.toNat = 2 * (curE.toNat / 2) + 1 := by omega
                      rw [this, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm ePwr 2]
                        at heSum; omega,
                      comp_pow_mul_ev hmonM hM2 hd hCMrows hCMsq haccZL hpwrZL haccZ2L hmul2
                        hEvAcc hEvPwr⟩,
                    by unfold CompPowHeapP; dsimp only; framecalc using hm2⟩
              · intro _ hm2
                fbranch ha0 haNz
                · exact hJ 0#64 m2 ⟨st2, acc2, accZ, eAcc + ePwr, hwf2, hExt02, hExt12, hExtL2,
                    Or.inl rfl, hacc2L, fun h => absurd h (by decide),
                    by unfold CompPowHeapP; dsimp only; framecalc using hm2⟩
                · exact absurd rfl haNz
            · have hmod0 : curE.toNat % 2 = 0 := by
                have := congrArg BitVec.toNat heven; simpa [hbit] using this
              refine hJ okL mL ⟨stL, accL, accZ, eAcc, hwfL, hExt0L, hExt1L,
                PoolState.Extends.refl stL, hokL01, haccLL, fun _ => ⟨haccZL, hdAccL, by
                  have : curE.toNat = 2 * (curE.toNat / 2) := by omega
                  rw [this, ← Nat.mul_assoc, Nat.mul_comm ePwr 2] at heSum; exact heSum,
                  hEvAcc⟩, hmL⟩
        · exact hJ0 () mL ⟨rfl, Or.inr hokL0⟩
      · exact hJ0 () mL ⟨rfl, Or.inl hce0⟩
  · exact hJ 1#64 e m0 ⟨st1, accWs0, pwrWs0, accZ0, pwrZ0, 0, 1, hwf1, hExt1,
      PoolState.Extends.refl st1, Or.inr rfl, haccL0, hpwrL0,
      fun _ => ⟨haccZL0, hpwrZL0, haccDen0, hpwrDen0, by simp, hEvAcc0, fun _ => hEvPwr0⟩, hm0⟩



theorem fmpz_poly_composed_pow_monic_ptrs_wp (Γ : Env)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPsNaive : Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveDomSpecMod)
    (hMulModA : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceADomSpecMod)
    (hMulModSq : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqDomSpecMod)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hPsToPoly : Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolyDomSpecMod) :
    ∀ xs m Q X, QqbarDeps.fmpzPolyComposedPowMonicPtrsSpec xs m Q X →
      Func.wp Γ fmpz_poly_composed_pow_monic.body xs m Q X := by
  rintro ⟨ctx, rz, monic, e, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, M, cap, allocM, dRz, dM, R, hwf, harWf, hM2, hMlead, hm, hQ⟩
  have hctx := flintPolyCtxPtrs_unpack
    (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨cRz, nRz, wsRz, hnRzLe, hwsRzLen, hltRz, hdRz, hflatRz⟩ := fmpzPolySlotCap_withDom_unpack
    (by framecalc using hctx : (WithDom (FmpzPolySlotCap rz cap) dRz ⋆ _) m)
  exact fmpz_poly_composed_pow_monic_core_wp Γ hAlloc hMulOom hAddOom
    (PRzPre := WithDom (FmpzPolySlotCap rz cap) dRz)
    (PRzPost := fun s Rz => WithDom (FmpzPolyAtCap s rz Rz cap) dRz)
    (PM := fun s => WithDom (FmpzPolyAtCap s monic M allocM) dM)
    (fun hE h => ⟨FmpzPolyAtCap.mono hE h.1, h.2⟩)
    (fun h => fmpzPolyAtCap_reads (withDom_elim h)) (fun h => withDom_elim h)
    (fun c0 m0H hMc hePos hcap2 hdM0 =>
      comp_pow_deg1_ptrs_wp Γ hNegOom hPow (ctx := ctx) (rz := rz) (monic := monic) (pool := pool)
        (arena := arena) (cRz := cRz) (ar := ar) (allocM := allocM) (dM := dM) (R := R)
        hwf hePos hnRzLe hwsRzLen hcap2 hltRz hdRz hdM0
        (by rw [hMc] at hflatRz; framecalc using hflatRz) (by rw [hMc] at hQ; exact hQ))
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, M, allocM, dM, psWs, F, h0, h1, h2, heq ▸ hm0,
        fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, p0, a0, s0, ar0, A0, B0, aH, bH, F, h0, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, hm0, hP⟩ =>
      hMulModA xs m0 P0 E0 ⟨p0, a0, s0, ar0, M, A0, B0, allocM, dM, aH, bH, F, h0, h1, h2, h3, h4,
        h5, h6, h7, h8, h9, h10, heq ▸ hm0, fun rc s1 aH' m1 hr hw he hl =>
        ⟨fun h1' Res Qp hL hD hEq hm1 =>
           (hP rc s1 aH' m1 hr hw he hl).1 h1' Res Qp hL hD hEq (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 aH' m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm0 hA =>
      comp_pow_binpow_dom_wp Γ hMulModA hMulModSq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        hm0 hA)
    (fun xs m0 P0 E0 ⟨heq, s0, psHs, psZs, F, h0, h1, h2, h3, h4, h5, hm0, hP⟩ =>
      hPsToPoly xs m0 P0 E0 ⟨s0, psHs, psZs, cap, dRz, F, h0, h1, h2, h3, h4, h5, heq ▸ hm0,
        fun rc s1 m1 hr hw he =>
        ⟨fun h1' Out hL hD hR hm1 => (hP rc s1 m1 hr hw he).1 h1' Out hL hD hR (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 m1 hr hw he).2 h0' (heq ▸ hm1)⟩⟩)
    hwf harWf hM2 hMlead hm hQ

theorem fmpz_poly_composed_op_monic_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPsNaive : Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveDomSpecMod)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec) (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hPsToPoly : Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolyDomSpecMod) :
    ∀ xs m Q X, QqbarDeps.fmpzPolyComposedOpMonicPtrsSpec xs m Q X →
      Func.wp Γ fmpz_poly_composed_op_monic.body xs m Q X := by
  rintro ⟨ctx, rz, pa, pb, isMul, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, PA, PB, cap, allocA, allocB, dRz, dA, dB, R,
      hwf, harWf, hPA2, hPB2, hPAlead, hPBlead, hmn56, hm, hQ⟩
  exact fmpz_poly_composed_op_monic_core_wp Γ hAlloc hFromOom hAddOom hMulOom
    (PAp := fun s => WithDom (FmpzPolyAtCap s pa PA allocA) dA)
    (PBp := fun s => WithDom (FmpzPolyAtCap s pb PB allocB) dB)
    (PRzPre := WithDom (FmpzPolySlotCap rz cap) dRz)
    (PRzPost := fun s Rz => WithDom (FmpzPolyAtCap s rz Rz cap) dRz)
    (fun hE h => ⟨FmpzPolyAtCap.mono hE h.1, h.2⟩)
    (fun hE h => ⟨FmpzPolyAtCap.mono hE h.1, h.2⟩)
    (fun h => fmpzPolyAtCap_reads (withDom_elim h))
    (fun h => fmpzPolyAtCap_reads (withDom_elim h)) (fun h => withDom_elim h)
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, PA, allocA, dA, psWs, F, h0, h1, h2, heq ▸ hm0,
        fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, PB, allocB, dB, psWs, F, h0, h1, h2, heq ▸ hm0,
        fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, s0, psHs, psZs, F, h0, h1, h2, h3, h4, h5, hm0, hP⟩ =>
      hPsToPoly xs m0 P0 E0 ⟨s0, psHs, psZs, cap, dRz, F, h0, h1, h2, h3, h4, h5, heq ▸ hm0,
        fun rc s1 m1 hr hw he =>
        ⟨fun h1' Out hL hD hR hm1 => (hP rc s1 m1 hr hw he).1 h1' Out hL hD hR (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 m1 hr hw he).2 h0' (heq ▸ hm1)⟩⟩)
    hwf harWf hPA2 hPB2 hPAlead hPBlead hmn56 hm hQ

/-- Closed unconditional `36/36`-row segment certificate for `flintFmpzPoly_fns` over
`fmpqMatBigNumOomSpecs` discharging every `QqbarDeps` `Cap`/`Ptrs`/`Dom` contract (`<= std3`). -/
theorem flintFmpzPolyQqbarSegCert :
    SegCert fmpqMatBigNumOomSpecs flintFmpzPoly_fns flintFmpzPolyQqbarSpecs := by
  intro Γ hBnMat hPoly
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBi := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn)
  have hPolyFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hPoly
  have hBase := flintFmpzPolySegCert Γ hBn hPolyFull
  have hPsNaiveDom : Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveDomSpecMod :=
    (Env.Sat.has_of_noExit_false hPoly (by simp [flintFmpzPolyQqbarSpecs] :
      ⟨"fmpz_poly_power_sums_naive", [i64, i64, i64, i64], [i64],
        fmpzPolyPowerSumsNaiveSpec.or fmpzPolyPowerSumsNaiveDomSpecMod, false⟩ ∈
          flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_right
  have hPsToPolyDom : Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolyDomSpecMod :=
    (Env.Sat.has_of_noExit_false hPoly (by simp [flintFmpzPolyQqbarSpecs] :
      ⟨"fmpz_poly_power_sums_to_poly", [i64, i64, i64, i64], [i64],
        fmpzPolyPowerSumsToPolySpec.or fmpzPolyPowerSumsToPolyDomSpecMod, false⟩ ∈
          flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_right
  have hMulModADom : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceADomSpecMod :=
    ((Env.Sat.has_of_noExit_false hPoly (by simp [flintFmpzPolyQqbarSpecs] :
      ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64],
        fmpzPolyMulmodMonicSpec.or
          (fmpzPolyMulmodMonicInplaceADomSpecMod.or fmpzPolyMulmodMonicSqDomSpecMod), false⟩ ∈
          flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hMulModSqDom : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqDomSpecMod :=
    ((Env.Sat.has_of_noExit_false hPoly (by simp [flintFmpzPolyQqbarSpecs] :
      ⟨"fmpz_poly_mulmod_monic", [i64, i64, i64, i64, i64], [i64],
        fmpzPolyMulmodMonicSpec.or
          (fmpzPolyMulmodMonicInplaceADomSpecMod.or fmpzPolyMulmodMonicSqDomSpecMod), false⟩ ∈
          flintFmpzPolyQqbarSpecs) rfl).of_le Spec.le_or_right).of_le Spec.le_or_right
  simp only [TableImpl, flintFmpzPoly_fns, flintFmpzPolyFullSpecs] at hBase
  rcases hBase with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, _⟩
  simp only [TableImpl, flintFmpzPoly_fns, flintFmpzPolyQqbarSpecs]
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h12.2 (fmpz_poly_add_cap_wp Γ
      (has_fmpz_poly_fit_length hPolyFull) (has_bi_add_oom hBn)
      (has_fmpz_poly_normalise_cap hPolyFull))⟩,
    h13, h14, h15,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h16.2 (fmpz_poly_mul_cap_wp Γ
      (has_fmpz_poly_arena_alloc hPolyFull) (has_bi_mul_oom hBn) (has_bi_add_oom hBn))⟩,
    h17, h18,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h19.2 (fmpz_poly_derivative_cap_wp Γ
      (has_fmpz_poly_fit_length hPolyFull) (has_bi_from_i64_oom hBn) (has_bi_mul_oom hBn)
      (has_fmpz_poly_normalise_cap hPolyFull))⟩,
    h20, h21, h22, h23, h24, h25, h26,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h27.2 (fmpz_poly_gcd_cap_wp Γ (has_bi_is_neg hBi)
      (has_fmpz_poly_neg_cap hPolyFull) (has_fmpz_poly_set_cap hPolyFull)
      (has_fmpz_poly_content_cap hPolyFull) (has_bi_gcd_oom hBn)
      (has_fmpz_poly_fit_length hPolyFull) (has_fmpz_poly_arena_alloc hPolyFull)
      (has_fmpz_poly_primitive_part_cap hPolyFull) (has_fmpz_poly_gcd_modular hPolyFull)
      (has_fmpz_poly_scalar_mul_fmpz_cap hPolyFull) (has_fmpz_poly_pseudo_rem_cap hPolyFull))⟩,
    h28,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h29.2 (fmpz_poly_cyclotomic_cap_wp Γ
      (has_fmpz_poly_one hPolyFull) (has_fmpz_poly_fit_length hPolyFull)
      (has_fmpz_poly_arena_alloc hPolyFull) (has_fmpz_poly_inflate_cap hPolyFull)
      (has_fmpz_poly_divexact_cap hPolyFull) (has_fmpz_poly_set_cap hPolyFull))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h30.2 (fmpz_poly_evaluate_fmpq_cap_wp Γ
      (has_bi_mul_oom hBn) (has_bi_add_oom hBn) (has_br_normalize_oom hBn))⟩,
    h31,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h32.2 (fmpz_poly_power_sums_naive_dom_wp Γ
      (has_bi_from_i64_oom hBn) (has_bi_mul_oom hBn) (has_bi_add_oom hBn)
      (has_bi_neg_oom hBn))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h33.2 (fmpz_poly_power_sums_to_poly_dom_wp Γ
      (has_bi_from_i64_oom hBn) (has_bi_mul_oom hBn) (has_bi_add_oom hBn)
      (has_bi_neg_oom hBn) (has_bi_divmod_oom hBn))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h34.2 (Spec.impl_or
      (fmpz_poly_mulmod_monic_inplace_a_dom_wp Γ (has_fmpz_poly_arena_alloc hPolyFull)
        (has_bi_mul_oom hBn) (has_bi_add_oom hBn) (has_bi_sub_oom hBn))
      (fmpz_poly_mulmod_monic_sq_dom_wp Γ (has_fmpz_poly_arena_alloc hPolyFull)
        (has_bi_mul_oom hBn) (has_bi_add_oom hBn) (has_bi_sub_oom hBn)))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h35.2 (fmpz_poly_composed_pow_monic_ptrs_wp Γ
      (has_bi_neg_oom hBn) (has_fmpz_poly_pow_bi hPolyFull)
      (has_fmpz_poly_arena_alloc hPolyFull) hPsNaiveDom hMulModADom hMulModSqDom
      (has_bi_mul_oom hBn) (has_bi_add_oom hBn) hPsToPolyDom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h36.2 (fmpz_poly_composed_op_monic_ptrs_wp Γ
      (has_fmpz_poly_arena_alloc hPolyFull) hPsNaiveDom (has_bi_from_i64_oom hBn)
      (has_bi_add_oom hBn) (has_bi_mul_oom hBn) hPsToPolyDom)⟩,
    trivial⟩

#assert_std3 flintFmpzPolyQqbarSegCert

end

end LeanQbe.T.Examples.Flint.Proofs
