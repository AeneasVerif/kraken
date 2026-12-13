/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalCompMath`: Pure Accuracy Lemmas for `bwen_primal_upper` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-! ## 1. Bounded Per-Row & Column Residual Invariants -/

/-- Bounded-finiteness companion to `PrimalResRowState`: guarantees `rBit` and `aBit` remain
finite and tracks both lower and upper relative-error bounds on `aBit` and `Pabs`. -/
@[expose] public def PrimalResRowComp (rBit aBit : BitVec 64) (nnz : Nat)
    (exactR M_y M_X M_β : Rat) : Prop :=
  ∃ Sp Pabs : Rat,
    f64IsFinite rBit = true ∧ f64IsFinite aBit = true ∧
    0 ≤ Pabs ∧ Sp.abs ≤ Pabs ∧
    Pabs ≤ M_y + (nnz : Rat) * ((1 + u64) * (M_X * M_β) + eta64) ∧
    (nnz = 0 → Sp = exactR) ∧
    0 ≤ f64ValRat aBit ∧
    (f64ValRat rBit - Sp).abs ≤ (ratPow (1 + u64) nnz - 1) * Pabs ∧
    ratPow (1 - u64) nnz * Pabs ≤ f64ValRat aBit ∧
    f64ValRat aBit ≤ ratPow (1 + u64) nnz * Pabs ∧
    (Sp - exactR).abs ≤ (u64 / (1 - u64)) * Pabs + ((nnz : Rat) / (1 - u64)) * eta64

@[expose] public def PrimalResOuterComp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz : Nat) (rWs aWs : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ nnz ≤ j ∧ rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
      (P.y i - rangeSum 0 j (fun c => P.X i c * β c)) M_y M_X M_β

@[expose] public def PrimalResColComp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz k : Nat) (rWs aWs : List (BitVec 64)) : Prop :=
  rWs.length = P.n ∧ aWs.length = P.n ∧
  ∀ i : Fin P.n,
    if i.val < k then
      PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) (nnz + 1)
        (P.y i - rangeSum 0 (j + 1) (fun c => P.X i c * β c)) M_y M_X M_β
    else
      PrimalResRowComp (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) nnz
        (P.y i - rangeSum 0 j (fun c => P.X i c * β c)) M_y M_X M_β

public theorem primalResRowComp_to_state {rBit aBit : BitVec 64} {nnz : Nat}
    {exactR M_y M_X M_β : Rat}
    (h : PrimalResRowComp rBit aBit nnz exactR M_y M_X M_β) :
    PrimalResRowState rBit aBit nnz exactR := by
  rcases h with ⟨Sp, Pabs, _, _, hPnn, hSpAbs, _, h0, haNN, hsErr, haLo, _, hprod⟩
  exact ⟨Sp, Pabs, hPnn, hSpAbs, h0, fun _ => ⟨haNN, hsErr, haLo, hprod⟩⟩

public theorem u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)

public theorem u64_lt_one : u64 < 1 := by
  have h1 := pow2Z_le_of_le (show (-53 : Int) ≤ -1 by omega)
  rw [pow2Z_neg_one] at h1; unfold u64; grind

public theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 := by
  have h51 : 4 * u64 = pow2Z (-51) := by
    unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
      show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
  have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
    rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
  rw [h51, h8]; exact pow2Z_le_of_le (by omega)

public theorem pow2Z_20_mul_u64 : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
  unfold u64; rw [← pow2Z_add]; rfl

public theorem pow2Z_20_mul_eta64 : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
  unfold eta64; rw [← pow2Z_add]; rfl

public theorem primalResRowComp_init {yBit : BitVec 64} {M_y M_X M_β : Rat}
    (hyF : f64IsFinite yBit = true) (hyBd : (f64ValRat yBit).abs ≤ M_y) :
    PrimalResRowComp yBit (yBit &&& ivAbsMask) 0 (f64ValRat yBit) M_y M_X M_β := by
  have hnn := rat_abs_nonneg (f64ValRat yBit)
  have hu0 := Rat.le_of_lt u64_pos; have hu1 := u64_lt_one
  have hfrac : 0 ≤ u64 / (1 - u64) := rat_div_nonneg hu0 (by grind)
  have hmul : 0 ≤ (u64 / (1 - u64)) * (f64ValRat yBit).abs := Rat.mul_nonneg hfrac hnn
  have habsF : f64IsFinite (yBit &&& ivAbsMask) = true := by
    unfold ivAbsMask; rwa [f64IsFinite_fabs]
  refine ⟨f64ValRat yBit, (f64ValRat yBit).abs, hyF, habsF, hnn, Rat.le_refl,
    by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ivAbsMask, f64ValRat_fabs]; exact hnn
  · rw [ratPow_zero, show f64ValRat yBit - f64ValRat yBit = 0 by grind,
      show (0 : Rat).abs = 0 by decide]; grind
  · rw [ratPow_zero, ivAbsMask, f64ValRat_fabs]; grind
  · rw [ratPow_zero, ivAbsMask, f64ValRat_fabs]; grind
  · rw [show f64ValRat yBit - f64ValRat yBit = 0 by grind,
      show (0 : Rat).abs = 0 by decide, show ((0 : Nat) : Rat) = 0 from rfl]; grind

public theorem fsub_finite_of_abs_le {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxA : (f64ValRat x).abs ≤ bx) (hyA : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.sub .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Sub x y) = true := by
  have ⟨hnan, hno⟩ := fsub_nearestOrOverflow hxF hyF
  have htri : (f64ValRat x - f64ValRat y).abs ≤ bx + by_ := by
    have h1 := rat_abs_add_le (f64ValRat x) (-f64ValRat y)
    rw [rat_abs_neg, show f64ValRat x + -f64ValRat y = f64ValRat x - f64ValRat y by grind] at h1
    grind
  have hlt := pow2Z_le_lt_maxFinP_1000 (Rat.le_trans htri hsum) (by omega)
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno hlt⟩

public theorem fadd_finite_of_abs_le {x y : BitVec 64} {bx by_ : Rat}
    (hxF : f64IsFinite x = true) (hyF : f64IsFinite y = true)
    (hxA : (f64ValRat x).abs ≤ bx) (hyA : (f64ValRat y).abs ≤ by_)
    (hsum : bx + by_ ≤ pow2Z 890) :
    (UnpackedFloat.add .binary64 (unpackFloat .d x) (unpackFloat .d y)).isNaN = false ∧
    f64IsFinite (f64Add x y) = true := by
  have ⟨hnan, hno⟩ := fadd_nearestOrOverflow hxF hyF
  have htri := rat_abs_add_le (f64ValRat x) (f64ValRat y)
  have hlt := pow2Z_le_lt_maxFinP_1000
    (Rat.le_trans (by grind : (f64ValRat x + f64ValRat y).abs ≤ bx + by_) hsum) (by omega)
  exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno hlt⟩

public theorem primalResRowComp_step {rOld aOld xBit bBit pNew rNew aNew : BitVec 64}
    {nnz : Nat} {exactOld M_y M_X M_β : Rat}
    (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (_hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxF : f64IsFinite xBit = true) (hbF : f64IsFinite bBit = true)
    (hxBd : (f64ValRat xBit).abs ≤ M_X) (hbBd : (f64ValRat bBit).abs ≤ M_β)
    (hOld : PrimalResRowComp rOld aOld nnz exactOld M_y M_X M_β)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rOld) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d aOld) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResRowComp rNew aNew (nnz + 1) (exactOld - f64ValRat xBit * f64ValRat bBit)
      M_y M_X M_β := by
  rcases hOld with ⟨SpOld, PabsOld, hrOldF, haOldF, hPnn, hSpAbs, hPbd, _, haOldNN,
    hsErr, haLo, haHi, hprodOld⟩
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hXB : M_X * M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul hMX0 hMβ0 hMXBd hMβBd
    rw [← pow2Z_add] at hm; exact hm
  have hXB870 : M_X * M_β ≤ pow2Z 870 := Rat.le_trans hXB (pow2Z_le_of_le (by omega))
  have ⟨hpNan, hpF⟩ : (UnpackedFloat.mul .binary64 (unpackFloat .d xBit)
      (unpackFloat .d bBit)).isNaN = false ∧ f64IsFinite (f64Mul xBit bBit) = true := by
    have ⟨hnan, hno⟩ := fmul_nearestOrOverflow hxF hbF
    have habs : (f64ValRat xBit * f64ValRat bBit).abs ≤ pow2Z 870 := by
      rw [rat_abs_mul]
      exact Rat.le_trans (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxBd hbBd) hXB870
    exact ⟨hnan, f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by omega))⟩
  have hpEq : pNew = f64Mul xBit bBit := floatResultRel_eq_pack_of_res_not_nan hpRel hpNan
  have hpNewF : f64IsFinite pNew = true := hpEq ▸ hpF
  have hpAbsF : f64IsFinite (pNew &&& ivAbsMask) = true := by
    unfold ivAbsMask; rwa [f64IsFinite_fabs]
  have hmix := fmul_mixedRnErr hxF hbF hpF
  let prodR : Rat := f64ValRat (f64Mul xBit bBit)
  have hpAbs : prodR.abs ≤ (1 + u64) * (M_X * M_β) + eta64 := by
    have htri := rat_abs_add_le (prodR - f64ValRat xBit * f64ValRat bBit)
      (f64ValRat xBit * f64ValRat bBit)
    rw [show prodR - f64ValRat xBit * f64ValRat bBit + f64ValRat xBit * f64ValRat bBit =
      prodR by grind] at htri
    have hxb : (f64ValRat xBit * f64ValRat bBit).abs ≤ M_X * M_β := by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxBd hbBd
    unfold MixedRnErr at hmix
    have hmu := Rat.mul_le_mul_of_nonneg_left hxb (Rat.le_of_lt u64_pos)
    grind
  have hu1 := u64_le_one
  have h1u : 1 + u64 ≤ 2 := by grind
  have hTermLe : (1 + u64) * (M_X * M_β) + eta64 ≤ pow2Z 402 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hXB (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1u (Rat.le_of_lt (pow2Z_pos 400))
    have h3 : eta64 ≤ pow2Z 400 := pow2Z_le_of_le (by omega)
    have h4 : pow2Z 402 = 4 * pow2Z 400 := by
      rw [show (402 : Int) = 401 + 1 by omega, pow2Z_add_one,
          show (401 : Int) = 400 + 1 by omega, pow2Z_add_one]; grind
    have := pow2Z_pos 400; grind
  have hPabs430 : PabsOld ≤ pow2Z 430 := by
    have hnnz20 : (nnz : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr (by omega)
    have hTermNN : 0 ≤ (1 + u64) * (M_X * M_β) + eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) (Rat.mul_nonneg hMX0 hMβ0)
      have := eta64_pos; grind
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := nnz)) hTermNN hnnz20 hTermLe
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 422 := pow2Z_le_of_le (by omega)
    have h2 : pow2Z 423 = 2 * pow2Z 422 := pow2Z_add_one 422
    have h3 : pow2Z 423 ≤ pow2Z 430 := pow2Z_le_of_le (by omega)
    grind
  have hpow2 : ratPow (1 + u64) nnz ≤ 2 := by
    have := ratPow_one_add_u64_le_5_4 (k := nnz) (by omega); grind
  have hrOldAbs : (f64ValRat rOld).abs ≤ 2 * PabsOld := by
    have htri := rat_abs_add_le (f64ValRat rOld - SpOld) SpOld
    rw [show f64ValRat rOld - SpOld + SpOld = f64ValRat rOld by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_right hpow2 hPnn; grind
  have haOldAbs : (f64ValRat aOld).abs ≤ 2 * PabsOld := by
    rw [rat_abs_eq, ite_eq_left haOldNN]
    have hm := Rat.mul_le_mul_of_nonneg_right hpow2 hPnn; grind
  have hSum890 : 2 * PabsOld + ((1 + u64) * (M_X * M_β) + eta64) ≤ pow2Z 890 := by
    have h1 : pow2Z 402 ≤ pow2Z 430 := pow2Z_le_of_le (by omega)
    have h432 : pow2Z 432 = 4 * pow2Z 430 := by
      rw [show (432 : Int) = 431 + 1 by omega, pow2Z_add_one,
          show (431 : Int) = 430 + 1 by omega, pow2Z_add_one]; grind
    have h2 : pow2Z 432 ≤ pow2Z 890 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 430; grind
  have ⟨hrNan, hrF⟩ := fsub_finite_of_abs_le hrOldF hpNewF hrOldAbs (hpEq ▸ hpAbs) hSum890
  have ⟨haNan, haF⟩ := fadd_finite_of_abs_le haOldF hpAbsF haOldAbs
    (by rw [ivAbsMask, f64ValRat_fabs, rat_abs_eq, ite_eq_left (rat_abs_nonneg _),
      hpEq]; exact hpAbs)
    hSum890
  have hrEq : rNew = f64Sub rOld pNew := floatResultRel_eq_pack_of_res_not_nan hrRel hrNan
  have haEq : aNew = f64Add aOld (pNew &&& ivAbsMask) :=
    floatResultRel_eq_pack_of_res_not_nan haRel haNan
  have hrNewF : f64IsFinite rNew = true := hrEq ▸ hrF
  have haNewF : f64IsFinite aNew = true := haEq ▸ haF
  -- Re-extract the exact `SpOld - prodR, PabsOld + prodR.abs` witnesses directly
  have hsubErr := fsub_exact_subnormal_relErr hrOldF hpNewF hrF
  have haddErr := fadd_exact_subnormal_relErr haOldF hpAbsF haF
  rw [← hrEq, hpEq] at hsubErr
  rw [← haEq, ivAbsMask, f64ValRat_fabs, hpEq] at haddErr
  have haNewNN : 0 ≤ f64ValRat aNew := by
    rw [haEq]; exact fadd_nonneg_of_nonneg haOldF hpAbsF haF haOldNN (f64ValRat_nonneg_of_fabs pNew)
  have hsumNew : (f64ValRat rNew - (SpOld - prodR)).abs ≤
      (ratPow (1 + u64) (nnz + 1) - 1) * (PabsOld + prodR.abs) := by
    have hc := pureRelAdd_combine (dL := nnz) (dR := 0) (sL := f64ValRat rOld) (sR := -prodR)
      (E_L := SpOld) (E_R := -prodR) (A_L := PabsOld) (A_R := prodR.abs) (s := f64ValRat rNew)
      (Rat.le_of_lt u64_pos) hPnn (rat_abs_nonneg prodR) hSpAbs
      (by rw [rat_abs_neg]; exact Rat.le_refl) hsErr
      (by rw [ratPow_zero, show -prodR - -prodR = 0 by grind, show (0 : Rat).abs =
        0 by decide]; grind)
      (by rw [show f64ValRat rOld + -prodR = f64ValRat rOld - prodR by grind]; exact hsubErr)
    rw [Nat.max_eq_left (Nat.zero_le _), show SpOld + -prodR = SpOld - prodR by grind] at hc
    exact hc
  have habsLoNew : ratPow (1 - u64) (nnz + 1) * (PabsOld + prodR.abs) ≤ f64ValRat aNew := by
    have hc := pureRelAbsAdd_combine (dL := nnz) (dR := 0) (aL := f64ValRat aOld) (aR := prodR.abs)
      (A_L := PabsOld) (A_R := prodR.abs) (a := f64ValRat aNew)
      (Rat.le_of_lt u64_pos) hu1 hPnn (rat_abs_nonneg prodR) haLo
      (by rw [ratPow_zero]; grind) haddErr
    rw [Nat.max_eq_left (Nat.zero_le _)] at hc; exact hc
  have habsHiNew : f64ValRat aNew ≤ ratPow (1 + u64) (nnz + 1) * (PabsOld + prodR.abs) := by
    have hpowGe : 1 ≤ ratPow (1 + u64) nnz := by
      have := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le nnz)
      rwa [ratPow_zero] at this
    have hm1 := Rat.mul_le_mul_of_nonneg_right hpowGe (rat_abs_nonneg prodR)
    have hsumLe : f64ValRat aOld + prodR.abs ≤ ratPow (1 + u64) nnz * (PabsOld + prodR.abs) := by
      grind
    rw [rat_abs_eq (f64ValRat aOld + prodR.abs),
      ite_eq_left (by have := rat_abs_nonneg prodR; grind)] at haddErr
    have haLe : f64ValRat aNew ≤ (1 + u64) * (f64ValRat aOld + prodR.abs) := by
      rw [rat_abs_le_iff] at haddErr; grind
    have hm2 := Rat.mul_le_mul_of_nonneg_left hsumLe (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have hassoc : (1 + u64) * (ratPow (1 + u64) nnz * (PabsOld + prodR.abs)) =
        ratPow (1 + u64) (nnz + 1) * (PabsOld + prodR.abs) := by rw [ratPow_succ]; grind
    rw [hassoc] at hm2; grind
  have hprodNew : ((SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit)).abs ≤
      (u64 / (1 - u64)) * (PabsOld + prodR.abs) +
      (((nnz + 1 : Nat) : Rat) / (1 - u64)) * eta64 := by
    have hinv := mixedRnErr_inv_bound (Rat.le_of_lt u64_pos) u64_lt_one hmix
    have htri := rat_abs_add_le (SpOld - exactOld) (-(prodR - f64ValRat xBit * f64ValRat bBit))
    rw [rat_abs_neg,
      show SpOld - exactOld + -(prodR - f64ValRat xBit * f64ValRat bBit) =
        (SpOld - prodR) - (exactOld - f64ValRat xBit * f64ValRat bBit) by grind] at htri
    have hden : 1 - u64 ≠ 0 := by have := u64_lt_one; grind
    rw [Rat.natCast_add]; dsimp only [prodR] at htri hinv ⊢; grind
  have hSpNew : (SpOld - prodR).abs ≤ PabsOld + prodR.abs := by
    have h1 := rat_abs_add_le SpOld (-prodR)
    rw [rat_abs_neg, show SpOld + -prodR = SpOld - prodR by grind] at h1; grind
  have hPbdNew : PabsOld + prodR.abs ≤
      M_y + ((nnz + 1 : Nat) : Rat) * ((1 + u64) * (M_X * M_β) + eta64) := by
    rw [Rat.natCast_add]; grind
  exact ⟨SpOld - prodR, PabsOld + prodR.abs, hrNewF, haNewF,
    by have := rat_abs_nonneg prodR; grind, hSpNew, hPbdNew, fun h => by omega,
    haNewNN, hsumNew, habsLoNew, habsHiNew, hprodNew⟩

public theorem primalResOuterComp_of_init {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {yWs rWs aWs : List (BitVec 64)}
    (hrL : rWs.length = P.n) (haL : aWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64IsFinite (yWs.getD i.val 0#64) = true ∧
      f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hYbd : ∀ i : Fin P.n, (P.y i).abs ≤ M_y)
    (hInit : ∀ i : Fin P.n,
      rWs.getD i.val 0#64 = yWs.getD i.val 0#64 ∧
      aWs.getD i.val 0#64 = (yWs.getD i.val 0#64) &&& ivAbsMask) :
    PrimalResOuterComp P β M_y M_X M_β 0 0 rWs aWs := by
  refine ⟨Nat.zero_le _, Nat.le_refl _, hrL, haL, fun i => ?_⟩
  rw [rangeSum_empty, show P.y i - 0 = P.y i by grind, ← (hY i).2, (hInit i).1, (hInit i).2]
  exact primalResRowComp_init (hY i).1 ((hY i).2.symm ▸ hYbd i)

public theorem primalResOuterComp_step_zero {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hInv : PrimalResOuterComp P β M_y M_X M_β j nnz rWs aWs)
    (hb0 : β ⟨j, hj⟩ = 0) :
    PrimalResOuterComp P β M_y M_X M_β (j + 1) nnz rWs aWs := by
  rcases hInv with ⟨_, hnnzLe, hrL, haL, hrows⟩
  refine ⟨by omega, by omega, hrL, haL, fun i => ?_⟩
  rw [rangeSum_step (Nat.zero_le j) hj, hb0,
    show P.X i ⟨j, hj⟩ * 0 = 0 by grind,
    show rangeSum 0 j (fun c => P.X i c * β c) + 0 =
      rangeSum 0 j (fun c => P.X i c * β c) by grind]
  exact hrows i

public theorem primalResColComp_of_outer {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hInv : PrimalResOuterComp P β M_y M_X M_β j nnz rWs aWs) :
    PrimalResColComp P β M_y M_X M_β j nnz 0 rWs aWs :=
  ⟨hInv.2.2.1, hInv.2.2.2.1, fun i =>
    by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hInv.2.2.2.2 i⟩

public theorem primalResOuterComp_of_col_done {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hj : j < P.p) (hnnzLe : nnz ≤ j)
    (hCol : PrimalResColComp P β M_y M_X M_β j nnz P.n rWs aWs) :
    PrimalResOuterComp P β M_y M_X M_β (j + 1) (nnz + 1) rWs aWs :=
  ⟨by omega, by omega, hCol.1, hCol.2.1, fun i => by
    have h := hCol.2.2 i; simp only [i.isLt, ↓reduceIte] at h; exact h⟩

public theorem primalResColComp_step1 {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat} {rWs aWs : List (BitVec 64)}
    {xBit bBit pNew rNew aNew : BitVec 64}
    (hj : j < P.p) (hk : k < P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hxF : f64IsFinite xBit = true) (hbF : f64IsFinite bBit = true)
    (hxVal : f64ValRat xBit = P.X ⟨k, hk⟩ ⟨j, hj⟩) (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : (P.X ⟨k, hk⟩ ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hInv : PrimalResColComp P β M_y M_X M_β j nnz k rWs aWs)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xBit) (unpackFloat .d bBit)) pNew)
    (hrRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rWs.getD k 0#64)) (unpackFloat .d pNew)) rNew)
    (haRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aWs.getD k 0#64)) (unpackFloat .d (pNew &&& ivAbsMask))) aNew) :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 1) (rWs.set k rNew) (aWs.set k aNew) := by
  rcases hInv with ⟨hrL, haL, hrows⟩
  refine ⟨by simp [hrL], by simp [haL], fun i => ?_⟩
  by_cases hik : i.val = k
  · have hiEq : i = ⟨k, hk⟩ := Fin.ext hik; subst hiEq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self rWs k rNew 0#64 (by omega), getD_set_self aWs k aNew 0#64 (by omega)]
    have hprev := hrows ⟨k, hk⟩; simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    have hstep := primalResRowComp_step hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
      hxF hbF (hxVal.symm ▸ hxBd) (hbVal.symm ▸ hbBd) hprev hpRel hrRel haRel
    rw [hxVal, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y ⟨k, hk⟩ - (rangeSum 0 j (fun c => P.X ⟨k, hk⟩ c * β c) +
        P.X ⟨k, hk⟩ ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y ⟨k, hk⟩ - rangeSum 0 j (fun c => P.X ⟨k, hk⟩ c * β c) -
        P.X ⟨k, hk⟩ ⟨j, hj⟩ * β ⟨j, hj⟩ by grind]
    exact hstep
  · rw [getD_set_ne rWs k i.val rNew 0#64 hik, getD_set_ne aWs k i.val aNew 0#64 hik]
    have hprev := hrows i
    by_cases hlt : i.val < k
    · simp only [hlt, show i.val < k + 1 by omega, ↓reduceIte] at hprev ⊢; exact hprev
    · simp only [hlt, show ¬(i.val < k + 1) by omega, ↓reduceIte] at hprev ⊢; exact hprev

public theorem primalResColComp_step4_pk {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat}
    {rW aW pr0 pr1 pr2 pr3 pa0 pa1 pa2 pa3 : List (BitVec 64)}
    {x0 x1 x2 x3 bBit p0 p1 p2 p3 r0 r1 r2 r3 a0 a1 a2 a3 : BitVec 64}
    (hj : j < P.p) (hk3 : k + 3 < P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hInv : PrimalResColComp P β M_y M_X M_β j nnz k rW aW)
    (hx0F : f64IsFinite x0 = true) (hx1F : f64IsFinite x1 = true)
    (hx2F : f64IsFinite x2 = true) (hx3F : f64IsFinite x3 = true)
    (hbF : f64IsFinite bBit = true)
    (hx0 : f64ValRat x0 = P.X ⟨k, by omega⟩ ⟨j, hj⟩)
    (hx1 : f64ValRat x1 = P.X ⟨k + 1, by omega⟩ ⟨j, hj⟩)
    (hx2 : f64ValRat x2 = P.X ⟨k + 2, by omega⟩ ⟨j, hj⟩)
    (hx3 : f64ValRat x3 = P.X ⟨k + 3, by omega⟩ ⟨j, hj⟩)
    (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hp0 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x0) (unpackFloat .d bBit))
      p0)
    (hp1 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x1) (unpackFloat .d bBit))
      p1)
    (hp2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x2) (unpackFloat .d bBit))
      p2)
    (hp3 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d x3) (unpackFloat .d bBit))
      p3)
    (hpr0 : pr0 = rW.set k r0) (hpr1 : pr1 = pr0.set (k + 1) r1)
    (hpr2 : pr2 = pr1.set (k + 2) r2) (hpr3 : pr3 = pr2.set (k + 3) r3)
    (hpa0 : pa0 = aW.set k a0) (hpa1 : pa1 = pa0.set (k + 1) a1)
    (hpa2 : pa2 = pa1.set (k + 2) a2) (hpa3 : pa3 = pa2.set (k + 3) a3)
    (hr0 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (rW[k]'(by have := hInv.1; omega))) (unpackFloat .d p0)) r0)
    (hr1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((rW.set k r0)[k + 1]'(by have := hInv.1; simp; omega)))
      (unpackFloat .d p1)) r1)
    (hr2 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr0.set (k + 1) r1)[k + 2]'(by have := hInv.1; simp [hpr0]; omega)))
      (unpackFloat .d p2)) r2)
    (hr3 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ((pr1.set (k + 2) r2)[k + 3]'(by have := hInv.1; simp [hpr1, hpr0]; omega)))
      (unpackFloat .d p3)) r3)
    (ha0 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (aW[k]'(by have := hInv.2.1; omega)))
      (unpackFloat .d (p0 &&& ivAbsMask))) a0)
    (ha1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((aW.set k a0)[k + 1]'(by have := hInv.2.1; simp; omega)))
      (unpackFloat .d (p1 &&& ivAbsMask))) a1)
    (ha2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa0.set (k + 1) a1)[k + 2]'(by have := hInv.2.1; simp [hpa0]; omega)))
      (unpackFloat .d (p2 &&& ivAbsMask))) a2)
    (ha3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d ((pa1.set (k + 2) a2)[k + 3]'(by have := hInv.2.1; simp [hpa1, hpa0]; omega)))
      (unpackFloat .d (p3 &&& ivAbsMask))) a3) :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 4) pr3 pa3 := by
  have hrL := hInv.1; have haL := hInv.2.1
  subst hpr3 hpr2 hpr1 hpr0 hpa3 hpa2 hpa1 hpa0
  rw [getElem_eq_getD rW 0#64 (by omega) rfl] at hr0
  rw [getElem_eq_getD (rW.set k r0) 0#64 (by simp; omega) rfl] at hr1
  rw [getElem_eq_getD ((rW.set k r0).set (k + 1) r1) 0#64 (by simp; omega) rfl] at hr2
  rw [getElem_eq_getD (((rW.set k r0).set (k + 1) r1).set (k +
    2) r2) 0#64 (by simp; omega) rfl] at hr3
  rw [getElem_eq_getD aW 0#64 (by omega) rfl] at ha0
  rw [getElem_eq_getD (aW.set k a0) 0#64 (by simp; omega) rfl] at ha1
  rw [getElem_eq_getD ((aW.set k a0).set (k + 1) a1) 0#64 (by simp; omega) rfl] at ha2
  rw [getElem_eq_getD (((aW.set k a0).set (k + 1) a1).set (k +
    2) a2) 0#64 (by simp; omega) rfl] at ha3
  have h1 := primalResColComp_step1 hj (by omega) hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx0F hbF hx0 hbVal (hxBd _) hbBd hInv hp0 hr0 ha0
  have h2 := primalResColComp_step1 hj (by omega) hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx1F hbF hx1 hbVal (hxBd _) hbBd h1 hp1 hr1 ha1
  have h3 := primalResColComp_step1 hj (by omega) hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx2F hbF hx2 hbVal (hxBd _) hbBd h2 hp2 hr2 ha2
  exact primalResColComp_step1 hj hk3 hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
    hx3F hbF hx3 hbVal (hxBd _) hbBd h3 hp3 hr3 ha3

public theorem primalResColComp_stepVec {d : Nat} {P : UnifiedProb} {β : RVec P.p}
    {M_y M_X M_β : Rat} {j nnz k : Nat} {xjWs rW aW : List (BitVec 64)} {bBit : BitVec 64}
    {vbj vp vr' va' : Val (Ty.vec d f64)}
    (hj : j < P.p) (hk : k + 2 ^ d ≤ P.n) (hnnzM : nnz + 1 ≤ bwenMaxDim)
    (hxjL : xjWs.length = P.n)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hCol : PrimalResColComp P β M_y M_X M_β j nnz k rW aW)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩)
    (hbF : f64IsFinite bBit = true) (hbVal : f64ValRat bBit = β ⟨j, hj⟩)
    (hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) (hbBd : (β ⟨j, hj⟩).abs ≤ M_β)
    (hvbj : ∀ l : Fin (2 ^ d), lane d vbj l.val = bBit)
    (hpRel : vecFloatRel2 UnpackedFloat.mul d
      (vecF64OfList d ((xjWs.drop k).take (2 ^ d))) vbj vp)
    (hrRel : vecFloatRel2 UnpackedFloat.sub d
      (vecF64OfList d ((rW.drop k).take (2 ^ d))) vp vr')
    (haRel : vecFloatRel2 UnpackedFloat.add d
      (vecF64OfList d ((aW.drop k).take (2 ^ d)))
      (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) d vp) va') :
    PrimalResColComp P β M_y M_X M_β j nnz (k + 2 ^ d)
      (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d))
      (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)) := by
  rcases hCol with ⟨hrL, haL, hrows⟩
  have hkle : k ≤ P.n := Nat.le_trans (Nat.le_add_right k (2 ^ d)) hk
  have hNewR : (rW.take k ++ vecF64ToList d vr' ++ rW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, hrL, Nat.min_eq_left hkle]; omega
  have hNewA : (aW.take k ++ vecF64ToList d va' ++ aW.drop (k + 2 ^ d)).length = P.n := by
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      vecF64ToList_length, haL, Nat.min_eq_left hkle]; omega
  refine ⟨hNewR, hNewA, fun idx => ?_⟩
  rw [array64_splice_vecF64_getD (by omega) (by omega),
    array64_splice_vecF64_getD (by omega) (by omega)]
  by_cases hmid : k ≤ idx.val ∧ idx.val < k + 2 ^ d
  · simp only [hmid, and_self, ↓reduceIte]
    let l : Fin (2 ^ d) := ⟨idx.val - k, by omega⟩
    have hidxEq : k + l.val = idx.val := by dsimp [l]; omega
    have hprev := hrows idx
    have hnot : ¬(idx.val < k) := by omega
    simp only [hnot, ↓reduceIte] at hprev
    have hp := vecFloatRel2_lane UnpackedFloat.mul d _ vbj vp hpRel l.val
    have hr := vecFloatRel2_lane UnpackedFloat.sub d _ vp vr' hrRel l.val
    have ha := vecFloatRel2_lane UnpackedFloat.add d _ _ va' haRel l.val
    rw [lane_vecF64OfList_slice (by omega) l.isLt, hvbj l, hidxEq] at hp
    rw [lane_vecF64OfList_slice (by omega) l.isLt, hidxEq] at hr
    rw [lane_vecF64OfList_slice (by omega) l.isLt, vecF64Map_lane, hidxEq] at ha
    have hxEq : xjWs.getD idx.val 0#64 = xjWs[idx.val]'(by omega) :=
      (getElem_eq_getD xjWs 0#64 (by omega) rfl).symm
    have hstep := primalResRowComp_step hnnzM hMy0 hMX0 hMβ0 hMyBd hMXBd hMβBd
      (hxEq.symm ▸ (hxjGet idx.val idx.isLt).1) hbF
      (by rw [hxEq, (hxjGet idx.val idx.isLt).2]; exact hxBd idx)
      (hbVal.symm ▸ hbBd) hprev hp hr ha
    rw [hxEq, (hxjGet idx.val idx.isLt).2, hbVal] at hstep
    rw [rangeSum_step (Nat.zero_le j) hj,
      show P.y idx - (rangeSum 0 j (fun c => P.X idx c * β c) + P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩) =
        P.y idx - rangeSum 0 j (fun c => P.X idx c * β c) - P.X idx ⟨j, hj⟩ * β ⟨j, hj⟩ by grind]
    exact hstep
  · simp only [hmid, ↓reduceIte]
    have hprev := hrows idx
    by_cases hlt : idx.val < k
    · have hlt2 : idx.val < k + 2 ^ d := Nat.lt_of_lt_of_le hlt (Nat.le_add_right k (2 ^ d))
      simp only [hlt, hlt2, ↓reduceIte] at hprev ⊢; exact hprev
    · have hnot2 : ¬(idx.val < k + 2 ^ d) := by omega
      simp only [hlt, hnot2, ↓reduceIte] at hprev ⊢; exact hprev

/-! ## 2. Pure Rump Fit, Regularizer, & Final `P_hi` Accuracy Lemmas -/

/-- Completeness-enriched Rump coefficient predicate for `bwen_primal_upper`. -/
@[expose] public def PrimalRumpCoeffsComp (nnz : Nat) (coeff_hi eta_term_hi : BitVec 64) : Prop :=
  f64IsFinite coeff_hi = true ∧ f64IsFinite eta_term_hi = true ∧
  PrimalRumpCoeffs nnz coeff_hi eta_term_hi ∧
  (0 < nnz →
    0 ≤ f64ValRat coeff_hi ∧
    f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 ∧
    0 ≤ f64ValRat eta_term_hi ∧
    f64ValRat eta_term_hi ≤ 7 * (nnz : Rat) * eta64)

public theorem primalComp_rump_coeffs_bounds {nnz : Nat}
    {ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi : BitVec 64}
    (hnnz1 : 1 ≤ nnz) (hnnzM : nnz ≤ bwenMaxDim)
    (hkuGe : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (hkuLe : f64ValRat ku_hi ≤ ((nnz + 1 : Nat) : Rat) * u64 +
      4 * u64 * (((nnz + 1 : Nat) : Rat) * u64) + 4 * eta64)
    (h2kuGe : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (h2kuLe : f64ValRat two_ku_hi ≤ 2 * f64ValRat ku_hi +
      4 * u64 * (2 * f64ValRat ku_hi) + 4 * eta64)
    (hdenGe : 1 - f64ValRat two_ku_hi - 4 * u64 * (1 - f64ValRat two_ku_hi) - 4 * eta64 ≤
      f64ValRat denom_lo)
    (hcoeffGe : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (hcoeffLe : f64ValRat coeff_hi ≤ f64ValRat ku_hi / f64ValRat denom_lo +
      4 * u64 * (f64ValRat ku_hi / f64ValRat denom_lo) + 4 * eta64)
    (hetaGe : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (hetaLe : f64ValRat eta_term_hi ≤ (nnz : Rat) * (2 * eta64) +
      4 * u64 * ((nnz : Rat) * (2 * eta64)) + 4 * eta64) :
    (3 : Rat) / 4 ≤ f64ValRat denom_lo ∧
    0 ≤ f64ValRat coeff_hi ∧
    f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 ∧
    0 ≤ f64ValRat eta_term_hi ∧
    f64ValRat eta_term_hi ≤ 7 * (nnz : Rat) * eta64 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hu4 : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h51, h16]; exact pow2Z_le_of_le (by omega)
  have hnnz21 : ((nnz + 1 : Nat) : Rat) ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hku32 : ((nnz + 1 : Nat) : Rat) * u64 ≤ pow2Z (-32) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hnnz21 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have h1le : (1 : Rat) ≤ ((nnz + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (show 1 ≤ nnz + 1 by omega)
  have h1leN : (1 : Rat) ≤ (nnz : Rat) := Rat.natCast_le_natCast.mpr hnnz1
  have he4Le : 4 * eta64 ≤ (1 / 8) * (((nnz + 1 : Nat) : Rat) * u64) := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 / 8) * u64 = pow2Z (-56) := by
      unfold u64; have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8, ← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -56 by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h1le (Rat.le_of_lt u64_pos)
    grind
  have hkuNN : 0 ≤ f64ValRat ku_hi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hkuGe
  have hmKu := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz + 1)) (Rat.le_of_lt u64_pos))
  have hkuUp : f64ValRat ku_hi ≤ (5 / 4) * (((nnz + 1 : Nat) : Rat) * u64) := by grind
  have h29 : pow2Z (-29) = 8 * pow2Z (-32) := by
    rw [show (-29 : Int) = (-30) + 1 by omega, pow2Z_add_one,
        show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
        show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one]; grind
  have h29le : pow2Z (-29) ≤ (1 : Rat) / 8 := by
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h8]; exact pow2Z_le_of_le (by omega)
  have h32p := pow2Z_pos (-32)
  have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 2 * f64ValRat ku_hi)
  have h2kuTiny : f64ValRat two_ku_hi ≤ (1 : Rat) / 8 := by grind
  have hmD := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat two_ku_hi)
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denom_lo := by grind
  have hdenPos : 0 < f64ValRat denom_lo := by grind
  have hdivNN : 0 ≤ f64ValRat ku_hi / f64ValRat denom_lo := rat_div_nonneg hkuNN hdenPos
  have hd1 : f64ValRat ku_hi / f64ValRat denom_lo ≤ (4 / 3) * f64ValRat ku_hi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat ku_hi)
    grind
  have hmC := Rat.mul_le_mul_of_nonneg_right hu4 hdivNN
  have hcoeffNN : 0 ≤ f64ValRat coeff_hi := Rat.le_trans hdivNN hcoeffGe
  have hcoeffBd : f64ValRat coeff_hi ≤ (5 / 2) * ((nnz + 1 : Nat) : Rat) * u64 := by grind
  have hneNN : 0 ≤ (nnz : Rat) * (2 * eta64) :=
    Rat.mul_nonneg Rat.natCast_nonneg (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
  have hmE1 := Rat.mul_le_mul_of_nonneg_right hu4 hneNN
  have hmE2 := Rat.mul_le_mul_of_nonneg_right h1leN (Rat.le_of_lt eta64_pos)
  exact ⟨hden34, hcoeffNN, hcoeffBd, Rat.le_trans hneNN hetaGe, by grind⟩

public theorem primalComp_pre_rump {nnz : Nat} {ku_hi : BitVec 64}
    (_hnnz1 : 1 ≤ nnz) (hnnzM : nnz ≤ bwenMaxDim)
    (hkuGe : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (hkuLe : f64ValRat ku_hi ≤ ((nnz + 1 : Nat) : Rat) * u64 +
      4 * u64 * (((nnz + 1 : Nat) : Rat) * u64) + 4 * eta64) :
    0 ≤ f64ValRat ku_hi ∧
    (2 * f64ValRat ku_hi).abs ≤ pow2Z 950 ∧
    (∀ two_ku_hi : BitVec 64,
      2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi →
      f64ValRat two_ku_hi ≤ 2 * f64ValRat ku_hi + 4 * u64 * (2 * f64ValRat ku_hi) + 4 * eta64 →
      f64ValRat two_ku_hi ≤ (1 : Rat) / 2 ∧
      (1 - f64ValRat two_ku_hi).abs ≤ pow2Z 950 ∧
      (∀ denom_lo : BitVec 64,
        1 - f64ValRat two_ku_hi - 4 * u64 * (1 - f64ValRat two_ku_hi) - 4 * eta64 ≤
          f64ValRat denom_lo →
        (1 : Rat) / 4 ≤ f64ValRat denom_lo ∧
        (f64ValRat ku_hi / f64ValRat denom_lo).abs ≤ pow2Z 950)) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hu4 := u64_4_le_one_div_8
  have hnnz21 : ((nnz + 1 : Nat) : Rat) ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hku32 : ((nnz + 1 : Nat) : Rat) * u64 ≤ pow2Z (-32) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hnnz21 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have he4 : 4 * eta64 ≤ pow2Z (-32) := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    rw [h1]; exact pow2Z_le_of_le (by omega)
  have hkuNN : 0 ≤ f64ValRat ku_hi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hkuGe
  have hmKu := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz + 1)) (Rat.le_of_lt u64_pos))
  have h32p := pow2Z_pos (-32)
  have h28 : pow2Z (-28) = 16 * pow2Z (-32) := by
    rw [show (-28 : Int) = (-29) + 1 by omega, pow2Z_add_one,
        show (-29 : Int) = (-30) + 1 by omega, pow2Z_add_one,
        show (-30 : Int) = (-31) + 1 by omega, pow2Z_add_one,
        show (-31 : Int) = (-32) + 1 by omega, pow2Z_add_one]; grind
  have h28le : pow2Z (-28) ≤ (1 : Rat) / 8 := by
    have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
      rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
    rw [h8]; exact pow2Z_le_of_le (by omega)
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := by
    rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hku3 : f64ValRat ku_hi ≤ 3 * pow2Z (-32) := by grind
  refine ⟨hkuNN, by rw [rat_abs_eq, ite_eq_left (by grind)]; grind,
    fun two_ku_hi h2kuGe h2kuLe => ?_⟩
  have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 2 * f64ValRat ku_hi)
  have h2kuHalf : f64ValRat two_ku_hi ≤ (1 : Rat) / 2 := by grind
  refine ⟨h2kuHalf, by rw [rat_abs_eq, ite_eq_left (by grind)]; grind,
    fun denom_lo hdenGe => ?_⟩
  have hmD := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat two_ku_hi)
  have hdenQ : (1 : Rat) / 4 ≤ f64ValRat denom_lo := by grind
  have hdenPos : 0 < f64ValRat denom_lo := by grind
  have hdivLe : f64ValRat ku_hi / f64ValRat denom_lo ≤ 4 * f64ValRat ku_hi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hdenQ (by grind : 0 ≤ 4 * f64ValRat ku_hi)
    grind
  exact ⟨hdenQ, by rw [rat_abs_eq, ite_eq_left (rat_div_nonneg hkuNN hdenPos)]; grind⟩

/-- Per-row magnitude & error bounds before and after `r_abs_hi` in Loop 4. -/
public theorem primalComp_row_rAbs_ub {p nnz : Nat} {exactR M_y M_X M_β : Rat}
    {rBit aBit coeff_hi eta_term_hi : BitVec 64}
    (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hnnzLe : nnz ≤ p)
    (hMy0 : 0 ≤ M_y) (hMX0 : 0 ≤ M_X) (hMβ0 : 0 ≤ M_β)
    (hMyBd : M_y ≤ pow2Z 200) (hMXBd : M_X ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hRow : PrimalResRowComp rBit aBit nnz exactR M_y M_X M_β)
    (hExBd : exactR.abs ≤ M_y + (p : Rat) * M_X * M_β)
    (hCoeffs : PrimalRumpCoeffsComp nnz coeff_hi eta_term_hi)
    (hnnzPos : 0 < nnz) :
    let M_r := M_y + (p : Rat) * M_X * M_β
    (f64ValRat coeff_hi * f64ValRat aBit).abs ≤ pow2Z 950 ∧
    (∀ ca : BitVec 64,
      f64ValRat coeff_hi * f64ValRat aBit ≤ f64ValRat ca →
      f64ValRat ca ≤ f64ValRat coeff_hi * f64ValRat aBit +
        4 * u64 * (f64ValRat coeff_hi * f64ValRat aBit).abs + 4 * eta64 →
      (f64ValRat ca + f64ValRat eta_term_hi).abs ≤ pow2Z 950 ∧
      (∀ err_i : BitVec 64,
        f64ValRat ca + f64ValRat eta_term_hi ≤ f64ValRat err_i →
        f64ValRat err_i ≤ f64ValRat ca + f64ValRat eta_term_hi +
          4 * u64 * (f64ValRat ca + f64ValRat eta_term_hi).abs + 4 * eta64 →
        ((f64ValRat rBit).abs + f64ValRat err_i).abs ≤ pow2Z 950 ∧
        (∀ rAbsHi : BitVec 64,
          (f64ValRat rBit).abs + f64ValRat err_i ≤ f64ValRat rAbsHi →
          f64ValRat rAbsHi ≤ (f64ValRat rBit).abs + f64ValRat err_i +
            4 * u64 * ((f64ValRat rBit).abs + f64ValRat err_i).abs + 4 * eta64 →
          0 ≤ f64ValRat rAbsHi ∧
          exactR.abs ≤ f64ValRat rAbsHi ∧
          f64ValRat rAbsHi ≤ exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r +
            28 * ((p : Rat) + 1) * eta64 ∧
          (f64ValRat rAbsHi * f64ValRat rAbsHi).abs ≤ pow2Z 950))) := by
  intro M_r
  rcases hRow with ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, _, haNN, hsErr, haLo, haHi, hprod⟩
  rcases hCoeffs with ⟨hcoeffF, hetaF, hC_sound, hC_ub⟩
  obtain ⟨hcNN, hcUb, heNN, heUb⟩ := hC_ub hnnzPos
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMrNN : 0 ≤ M_r := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg hMX0 hMβ0)
    dsimp only [M_r]; grind
  have hMr430 : M_r ≤ pow2Z 430 := by
    have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
    have hXB : M_X * M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul hMX0 hMβ0 hMXBd hMβBd; rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg hMX0 hMβ0) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h2 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    have h3 : pow2Z 421 ≤ pow2Z 430 := pow2Z_le_of_le (by omega)
    dsimp only [M_r]; grind
  have hu4 := u64_4_le_one_div_8
  have h1u : 1 + u64 ≤ (6 : Rat) / 5 := by
    have : 4 * u64 ≤ (1 : Rat) / 8 := hu4; grind
  have hp1R : ((nnz + 1 : Nat) : Rat) ≤ (p : Rat) + 1 := by
    rw [Rat.natCast_add]; have : (nnz : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe; grind
  have hnnzR : (nnz : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
  have hp21 : (p : Rat) + 1 ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; have := Rat.natCast_le_natCast.mpr (show p + 1 ≤ 2 ^ 21 by omega)
    rw [Rat.natCast_add] at this; exact this
  have hpu32 : ((p : Rat) + 1) * u64 ≤ pow2Z (-32) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp21 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hpEta : (p : Rat) * eta64 ≤ pow2Z (-1055) := by
    have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    rw [pow2Z_20_mul_eta64] at hm; exact hm
  have hPabsLe : Pabs ≤ (6 / 5) * M_r + (p : Rat) * eta64 := by
    have hTermNN : 0 ≤ (1 + u64) * (M_X * M_β) + eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) (Rat.mul_nonneg hMX0 hMβ0)
      have := eta64_pos; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hnnzR hTermNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right h1u
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg hMX0 hMβ0))
    dsimp only [M_r]; grind
  have hpow54 : ratPow (1 + u64) nnz ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4 (by omega)
  have haUb : f64ValRat aBit ≤ (3 / 2) * M_r + 2 * (p : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hpow54 hPnn
    have hm2 := Rat.mul_le_mul_of_nonneg_left hPabsLe (by grind : (0 : Rat) ≤ 5 / 4)
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    grind
  have hcUbP : f64ValRat coeff_hi ≤ (5 / 2) * ((p : Rat) + 1) * u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.le_of_lt u64_pos)
    grind
  have hcLe1 : f64ValRat coeff_hi ≤ (1 : Rat) / 8 := by
    have h32 : pow2Z (-32) ≤ (1 : Rat) / 32 := by
      have h1 : (1 : Rat) / 32 = pow2Z (-5) := by
        rw [show (-5 : Int) = -(5 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 5]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    grind
  have hcaProd : f64ValRat coeff_hi * f64ValRat aBit ≤
      4 * ((p : Rat) + 1) * u64 * M_r + (p : Rat) * eta64 := by
    have hm1 := rat_mul_le_mul hcNN haNN hcUbP haUb
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have hm2 := Rat.mul_le_mul_of_nonneg_right
      (by have h32 : pow2Z (-32) ≤ (1 : Rat) / 32 := by
            have h1 : (1 : Rat) / 32 = pow2Z (-5) := by
              rw [show (-5 : Int) = -(5 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 5]; grind
            rw [h1]; exact pow2Z_le_of_le (by omega)
          grind : 5 * (((p : Rat) + 1) * u64) ≤ 1) hne
    have hpuM := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) hMrNN
    grind
  have h435 : 4 * ((p : Rat) + 1) * u64 * M_r + (p : Rat) * eta64 ≤ pow2Z 435 := by
    have h32 : 4 * (((p : Rat) + 1) * u64) ≤ 1 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 4 := by
        have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
          rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
        rw [h4]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h32 hMrNN
    have he := Rat.le_trans hpEta (pow2Z_le_of_le (show (-1055 : Int) ≤ 430 by omega))
    have h431 : pow2Z 431 = 2 * pow2Z 430 := pow2Z_add_one 430
    have hle := pow2Z_le_of_le (show (431 : Int) ≤ 435 by omega)
    grind
  have hcaAbs950 : (f64ValRat coeff_hi * f64ValRat aBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcNN haNN)]
    exact Rat.le_trans (Rat.le_trans hcaProd h435) (pow2Z_le_of_le (by omega))
  refine ⟨hcaAbs950, fun ca hcaGe hcaLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcNN haNN)] at hcaLe
  have hcaNN : 0 ≤ f64ValRat ca := Rat.le_trans (Rat.mul_nonneg hcNN haNN) hcaGe
  have h1leP : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hmCa := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.mul_nonneg hcNN haNN)
  have hcaUb : f64ValRat ca ≤ 5 * ((p : Rat) + 1) * u64 * M_r + 6 * ((p : Rat) + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1leP (Rat.le_of_lt eta64_pos)
    have hpuM := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) hMrNN
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    grind
  have heUbP : f64ValRat eta_term_hi ≤ 7 * ((p : Rat) + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : (nnz : Rat) ≤ (p : Rat) + 1)
      (Rat.le_of_lt eta64_pos)
    grind
  have hsum440 : f64ValRat ca + f64ValRat eta_term_hi ≤ pow2Z 440 := by
    have h32 : 5 * (((p : Rat) + 1) * u64) ≤ 1 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 8 := by
        have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
          rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
        rw [h8]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h32 hMrNN
    have hne : 13 * ((p : Rat) + 1) * eta64 ≤ pow2Z 430 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hp21 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((21 : Nat) : Int) * eta64 = pow2Z (-1054) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h50 : 16 * pow2Z (-1054) = pow2Z (-1050) := by
        rw [show (-1050 : Int) = (-1051) + 1 by omega, pow2Z_add_one,
            show (-1051 : Int) = (-1052) + 1 by omega, pow2Z_add_one,
            show (-1052 : Int) = (-1053) + 1 by omega, pow2Z_add_one,
            show (-1053 : Int) = (-1054) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-1050 : Int) ≤ 430 by omega)
      have := pow2Z_pos (-1054); grind
    have h431 : pow2Z 431 = 2 * pow2Z 430 := pow2Z_add_one 430
    have hle := pow2Z_le_of_le (show (431 : Int) ≤ 440 by omega)
    grind
  refine ⟨by rw [rat_abs_eq,
    ite_eq_left (by grind)]; exact Rat.le_trans hsum440 (pow2Z_le_of_le (by omega)),
    fun err_i herrGe herrLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at herrLe
  have herrNN : 0 ≤ f64ValRat err_i := by grind
  have hmE :=
    Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ f64ValRat ca + f64ValRat eta_term_hi)
  have herrUb : f64ValRat err_i ≤
    6 * ((p : Rat) + 1) * u64 * M_r + 19 * ((p : Rat) + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right h1leP (Rat.le_of_lt eta64_pos)
    have hpuM := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) hMrNN
    have hne := Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)
    grind
  -- Bound `|ri - exactR|` via `|ri - Sp| + |Sp - exactR|`
  have hriDiff : (f64ValRat rBit - exactR).abs ≤
      5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 := by
    have hpuP : (p : Rat) * u64 ≤ ((p : Rat) + 1) * u64 :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt u64_pos)
    have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) nnz (by
      have hm := Rat.mul_le_mul_of_nonneg_right hnnzR (Rat.le_of_lt u64_pos)
      have h32 : pow2Z (-32) < 1 := by
        have := pow2Z_le_of_le (show (-32 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at this; grind
      grind)
    have hgamLe : ratPow (1 + u64) nnz - 1 ≤ 2 * (p : Rat) * u64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hnnzR (Rat.le_of_lt u64_pos)
      have h32 : pow2Z (-32) ≤ (1 : Rat) / 2 := by
        rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      have hden : (1 : Rat) / 2 ≤ 1 - (nnz : Rat) * u64 := by grind
      have hdiv : (nnz : Rat) * u64 / (1 - (nnz : Rat) * u64) ≤ 2 * (p : Rat) * u64 := by
        rw [rat_div_le_iff (by grind)]
        have hm := Rat.mul_le_mul_of_nonneg_left hden
          (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := p)))
            (Rat.le_of_lt u64_pos))
        grind
      exact Rat.le_trans hgam hdiv
    have h1mu : (1 : Rat) / 2 ≤ 1 - u64 := by
      have : u64 ≤ (1 : Rat) / 2 := by
        unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      grind
    have hinvU : u64 / (1 - u64) ≤ 2 * u64 := by
      rw [rat_div_le_iff (by grind)]
      have hm := Rat.mul_le_mul_of_nonneg_left h1mu (by have := u64_pos; grind : 0 ≤ 2 * u64)
      grind
    have hinvN : (nnz : Rat) / (1 - u64) ≤ 2 * (p : Rat) := by
      rw [rat_div_le_iff (by grind)]
      have hm := Rat.mul_le_mul_of_nonneg_left h1mu
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := p)))
      grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hgamLe hPnn
    have hm2 := Rat.mul_le_mul_of_nonneg_right hinvU hPnn
    have hm3 := Rat.mul_le_mul_of_nonneg_right hinvN (Rat.le_of_lt eta64_pos)
    have hsumP := Rat.mul_le_mul_of_nonneg_left hPabsLe
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos)
          have := u64_pos; grind : 0 ≤ 2 * (p : Rat) * u64 + 2 * u64)
    have hpuSmall : 2 * ((p : Rat) + 1) * u64 ≤ 1 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 2 := by
        rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      grind
    have hmE' := Rat.mul_le_mul_of_nonneg_right hpuSmall
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos))
    have htri := rat_abs_add_le (f64ValRat rBit - Sp) (Sp - exactR)
    rw [show f64ValRat rBit - Sp + (Sp - exactR) = f64ValRat rBit - exactR by grind] at htri
    have hpuM := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) hMrNN
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hriAbs : (f64ValRat rBit).abs ≤ exactR.abs +
      5 * ((p : Rat) + 1) * u64 * M_r + 3 * ((p : Rat) + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat rBit - exactR) exactR
    rw [show f64ValRat rBit - exactR + exactR = f64ValRat rBit by grind] at htri; grind
  have hArg445 : (f64ValRat rBit).abs + f64ValRat err_i ≤
    2 * M_r + 22 * ((p : Rat) + 1) * eta64 := by
    have h11 : 11 * (((p : Rat) + 1) * u64) ≤ 1 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 16 := by
        have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
          rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
        rw [h16]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h11 hMrNN
    grind
  have hArg450 : (f64ValRat rBit).abs + f64ValRat err_i ≤ pow2Z 450 := by
    have hne : 22 * ((p : Rat) + 1) * eta64 ≤ pow2Z 430 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hp21 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((21 : Nat) : Int) * eta64 = pow2Z (-1054) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h49 : 32 * pow2Z (-1054) = pow2Z (-1049) := by
        rw [show (-1049 : Int) = (-1050) + 1 by omega, pow2Z_add_one,
            show (-1050 : Int) = (-1051) + 1 by omega, pow2Z_add_one,
            show (-1051 : Int) = (-1052) + 1 by omega, pow2Z_add_one,
            show (-1052 : Int) = (-1053) + 1 by omega, pow2Z_add_one,
            show (-1053 : Int) = (-1054) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-1049 : Int) ≤ 430 by omega)
      have := pow2Z_pos (-1054); grind
    have h432 : pow2Z 432 = 4 * pow2Z 430 := by
      rw [show (432 : Int) = 431 + 1 by omega, pow2Z_add_one,
          show (431 : Int) = 430 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (432 : Int) ≤ 450 by omega)
    have := pow2Z_pos 430; grind
  have hArgNN : 0 ≤ (f64ValRat rBit).abs + f64ValRat err_i := by
    have := rat_abs_nonneg (f64ValRat rBit); grind
  refine ⟨by rw [rat_abs_eq,
    ite_eq_left hArgNN]; exact Rat.le_trans hArg450 (pow2Z_le_of_le (by omega)),
    fun rAbsHi hrabsGe hrabsLe => ?_⟩
  rw [rat_abs_eq ((f64ValRat rBit).abs + f64ValRat err_i), ite_eq_left hArgNN] at hrabsLe
  have hrabsNN : 0 ≤ f64ValRat rAbsHi := by grind
  have hExLe : exactR.abs ≤ f64ValRat rAbsHi := by
    obtain ⟨ku_hi, two_ku_hi, denom_lo, hdenPos, hku, h2ku, hden, hcoeff, heta⟩ := hC_sound hnnzPos
    have hRowS := primalResRowComp_to_state
      ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, fun h => by omega, haNN, hsErr, haLo, haHi, hprod⟩
    exact (primalResRowState_rump_upper hnnzPos (by omega) hRowS hrF haF
      hku h2ku hden hdenPos (hcoeff hcoeffF) (heta hetaF) (by grind) hrabsGe).1
  have hrabsUb : f64ValRat rAbsHi ≤
      exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r + 28 * ((p : Rat) + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hArg445 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h88u : 88 * u64 ≤ 1 := by
      have h46 : 128 * u64 = pow2Z (-46) := by
        unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hle := pow2Z_le_of_le (show (-46 : Int) ≤ 0 by omega)
      rw [pow2Z_zero] at hle; have := u64_pos; grind
    have hm2 := Rat.mul_le_mul_of_nonneg_right h88u
      (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos))
    have hm3 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (p : Rat) + 1)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMrNN)
    have hm4 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (p : Rat) + 1)
      (Rat.le_of_lt eta64_pos)
    have hpuM := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) hMrNN
    have hpeN := Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)
    have hDist : 4 * u64 * (2 * M_r + 22 * ((p : Rat) + 1) * eta64) =
        8 * u64 * M_r + (88 * u64) * (((p : Rat) + 1) * eta64) := by grind
    grind
  have hsq950 : (f64ValRat rAbsHi * f64ValRat rAbsHi).abs ≤ pow2Z 950 := by
    have hrabs452 : f64ValRat rAbsHi ≤ pow2Z 452 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hu4 hArgNN
      have he : 4 * eta64 ≤ pow2Z 450 := by
        have h1 : 4 * eta64 = pow2Z (-1073) := by
          unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
            show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
        rw [h1]; exact pow2Z_le_of_le (by omega)
      have h452 : pow2Z 452 = 4 * pow2Z 450 := by
        rw [show (452 : Int) = 451 + 1 by omega, pow2Z_add_one,
            show (451 : Int) = 450 + 1 by omega, pow2Z_add_one]; grind
      have := pow2Z_pos 450; grind
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrabsNN hrabsNN)]
    have hm := rat_mul_le_mul hrabsNN hrabsNN hrabs452 hrabs452
    rw [← pow2Z_add] at hm
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  exact ⟨hrabsNN, hExLe, hrabsUb, hsq950⟩

/-- Row squaring upper bound (`f64_mul_hi rAbsHi rAbsHi`). -/
public theorem primalComp_row_sq_ub {p : Nat} {exactR M_r : Rat} {rAbsHi sq : BitVec 64}
    (_hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hMr0 : 0 ≤ M_r)
    (hExBd : exactR.abs ≤ M_r) (hrabsNN : 0 ≤ f64ValRat rAbsHi)
    (hExLe : exactR.abs ≤ f64ValRat rAbsHi)
    (hrabsUb : f64ValRat rAbsHi ≤ exactR.abs + 20 * ((p : Rat) + 1) * u64 * M_r +
      28 * ((p : Rat) + 1) * eta64)
    (hsqGe : f64ValRat rAbsHi * f64ValRat rAbsHi ≤ f64ValRat sq)
    (hsqLe : f64ValRat sq ≤ f64ValRat rAbsHi * f64ValRat rAbsHi +
      4 * u64 * (f64ValRat rAbsHi * f64ValRat rAbsHi).abs + 4 * eta64) :
    ratSq exactR ≤ f64ValRat sq ∧
    f64ValRat sq ≤ ratSq exactR +
      64 * ((p : Rat) + 1) * u64 * ratSq M_r +
      88 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp21 : (p : Rat) + 1 ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; have := Rat.natCast_le_natCast.mpr (show p + 1 ≤ 2 ^ 21 by omega)
    rw [Rat.natCast_add] at this; exact this
  have hpu32 : ((p : Rat) + 1) * u64 ≤ pow2Z (-32) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp21 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * u64 = pow2Z (-32) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hpe : ((p : Rat) + 1) * eta64 ≤ pow2Z (-1054) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp21 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((21 : Nat) : Int) * eta64 = pow2Z (-1054) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    grind
  have hLo : ratSq exactR ≤ f64ValRat sq := by
    have h1 := rat_sq_le_sq_of_abs_le (a := exactR) (b := f64ValRat rAbsHi)
      (by rw [rat_abs_eq (f64ValRat rAbsHi), ite_eq_left hrabsNN]; exact hExLe)
    unfold ratSq at h1 ⊢; grind
  let δ := 20 * ((p : Rat) + 1) * u64 * M_r + 28 * ((p : Rat) + 1) * eta64
  have hδNN : 0 ≤ δ := by
    dsimp only [δ]
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 20 * ((p : Rat) + 1))
      (Rat.le_of_lt u64_pos)) hMr0
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 28 * ((p : Rat) + 1)) (Rat.le_of_lt eta64_pos)
    grind
  have hSq1 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤
      ratSq exactR + 2 * exactR.abs * δ + δ * δ := by
    have hm := rat_mul_le_mul hrabsNN hrabsNN hrabsUb hrabsUb
    have heq : exactR.abs * exactR.abs = ratSq exactR := by rw [← rat_abs_sq]; rfl
    dsimp only [δ] at hm ⊢; grind
  have h2ex : 2 * exactR.abs * δ ≤ 2 * M_r * δ :=
    Rat.mul_le_mul_of_nonneg_right (by grind : 2 * exactR.abs ≤ 2 * M_r) hδNN
  have hδSmall : δ ≤ (1 / 4) * M_r + 28 * ((p : Rat) + 1) * eta64 := by
    have h20 : 20 * (((p : Rat) + 1) * u64) ≤ (1 : Rat) / 4 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 128 := by
        have h128 : (1 : Rat) / 128 = pow2Z (-7) := by
          rw [show (-7 : Int) = -(7 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 7]; grind
        rw [h128]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h20 hMr0
    dsimp only [δ]; grind
  have hδSq : δ * δ ≤ 8 * ((p : Rat) + 1) * u64 * ratSq M_r +
      20 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm := rat_mul_le_mul hδNN hδNN (show δ ≤ δ from Rat.le_refl) hδSmall
    have hpeNN : 0 ≤ ((p : Rat) + 1) * eta64 :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt eta64_pos)
    have hpuM2 : 0 ≤ ((p : Rat) + 1) * u64 * ratSq M_r :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
    have hmulNN := Rat.mul_nonneg hMr0 hpeNN
    have h20q : 20 * (((p : Rat) + 1) * u64) ≤ (1 : Rat) / 4 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 128 := by
        have h128 : (1 : Rat) / 128 = pow2Z (-7) := by
          rw [show (-7 : Int) = -(7 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 7]; grind
        rw [h128]; exact pow2Z_le_of_le (by omega)
      grind
    have hmAq := Rat.mul_le_mul_of_nonneg_right h20q hmulNN
    have h28h : 28 * (((p : Rat) + 1) * eta64) ≤ (1 : Rat) / 2 := by
      have h32 : 32 * pow2Z (-1054) = pow2Z (-1049) := by
        rw [show (-1049 : Int) = (-1050) + 1 by omega, pow2Z_add_one,
            show (-1050 : Int) = (-1051) + 1 by omega, pow2Z_add_one,
            show (-1051 : Int) = (-1052) + 1 by omega, pow2Z_add_one,
            show (-1052 : Int) = (-1053) + 1 by omega, pow2Z_add_one,
            show (-1053 : Int) = (-1054) + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (-1049 : Int) ≤ -1 by omega)
      rw [pow2Z_neg_one] at hle; have := pow2Z_pos (-1054); grind
    have hmBh := Rat.mul_le_mul_of_nonneg_right h28h hpeNN
    have h1 : (20 * ((p : Rat) + 1) * u64 * M_r) * ((1 / 4) * M_r) =
        5 * ((p : Rat) + 1) * u64 * ratSq M_r := by unfold ratSq; grind
    have h2 : (20 * ((p : Rat) + 1) * u64 * M_r) * (28 * ((p : Rat) + 1) * eta64) =
        28 * (20 * (((p : Rat) + 1) * u64) * (M_r * (((p : Rat) + 1) * eta64))) := by grind
    have h3 : (28 * ((p : Rat) + 1) * eta64) * ((1 / 4) * M_r) =
        7 * (M_r * (((p : Rat) + 1) * eta64)) := by grind
    have h4 : (28 * ((p : Rat) + 1) * eta64) * (28 * ((p : Rat) + 1) * eta64) =
        28 * (28 * (((p : Rat) + 1) * eta64) * (((p : Rat) + 1) * eta64)) := by grind
    have hExpand : δ * ((1 / 4) * M_r + 28 * ((p : Rat) + 1) * eta64) =
        (20 * ((p : Rat) + 1) * u64 * M_r) * ((1 / 4) * M_r) +
        (20 * ((p : Rat) + 1) * u64 * M_r) * (28 * ((p : Rat) + 1) * eta64) +
        (28 * ((p : Rat) + 1) * eta64) * ((1 / 4) * M_r) +
        (28 * ((p : Rat) + 1) * eta64) * (28 * ((p : Rat) + 1) * eta64) := by
      dsimp only [δ]; grind
    grind
  have hSq2 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤ ratSq exactR +
      48 * ((p : Rat) + 1) * u64 * ratSq M_r + 76 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hpeNN : 0 ≤ ((p : Rat) + 1) * eta64 :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt eta64_pos)
    have h2m : 2 * M_r * δ =
        40 * ((p : Rat) + 1) * u64 * ratSq M_r + 56 * ((p : Rat) + 1) * M_r * eta64 := by
      dsimp only [δ]; unfold ratSq; grind
    have h56 : 56 * ((p : Rat) + 1) * M_r * eta64 ≤ 56 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have := Rat.mul_nonneg (by grind : 0 ≤ 56 * ((p : Rat) + 1)) (Rat.le_of_lt eta64_pos); grind
    grind
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrabsNN hrabsNN)] at hsqLe
  have hExSq : ratSq exactR ≤ ratSq M_r := rat_sq_le_sq_of_abs_le
    (by rw [rat_abs_eq M_r, ite_eq_left hMr0]; exact hExBd)
  have h4uProd : 4 * u64 * (f64ValRat rAbsHi * f64ValRat rAbsHi) ≤
      16 * ((p : Rat) + 1) * u64 * ratSq M_r + 8 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h48u : 48 * (((p : Rat) + 1) * u64) ≤ 1 := by
      have : pow2Z (-32) ≤ (1 : Rat) / 64 := by
        have h64 : (1 : Rat) / 64 = pow2Z (-6) := by
          rw [show (-6 : Int) = -(6 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 6]; grind
        rw [h64]; exact pow2Z_le_of_le (by omega)
      grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right h48u (ratSq_nonneg M_r)
    have hSq3 : f64ValRat rAbsHi * f64ValRat rAbsHi ≤
        2 * ratSq M_r + 76 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by grind
    have hm2 := Rat.mul_le_mul_of_nonneg_left hSq3 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h304u : 304 * u64 ≤ 8 := by
      have h44 : 512 * u64 = pow2Z (-44) := by
        unfold u64; rw [show (-44 : Int) = ((9 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 9]; grind
      have hle := pow2Z_le_of_le (show (-44 : Int) ≤ 0 by omega)
      rw [pow2Z_zero] at hle; have := u64_pos; grind
    have hpeM :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (by grind : 0 ≤ M_r + 1))
      (Rat.le_of_lt eta64_pos)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h304u hpeM
    have h1leP : (1 : Rat) ≤ (p : Rat) + 1 := by have := Rat.natCast_nonneg (a := p); grind
    have hm4 := Rat.mul_le_mul_of_nonneg_right h1leP
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg M_r))
    have hpuM2 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
    grind
  have h1lePM : (1 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
    have hm := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
      (by have := Rat.natCast_nonneg (a := p); grind : (1 : Rat) ≤ (p : Rat) + 1)
      (by grind : (1 : Rat) ≤ M_r + 1)
    grind
  have hm5 := Rat.mul_le_mul_of_nonneg_right h1lePM (Rat.le_of_lt eta64_pos)
  exact ⟨hLo, by grind⟩

/-- Loop 4 accumulation step: `r2_hi = f64_add_hi(r2_hi, sq)` stays finite and within linear error.
-/
public theorem primalComp_r2_step {n p i : Nat} {M_r sumPrev sqV : Rat}
    {r2Old sq : BitVec 64}
    (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hi : i < n)
    (hMr0 : 0 ≤ M_r) (hMr430 : M_r ≤ pow2Z 430)
    (hSumNN : 0 ≤ sumPrev) (hSumBd : sumPrev ≤ (i : Rat) * ratSq M_r)
    (hSqNN : 0 ≤ sqV) (hSqBd : sqV ≤ ratSq M_r)
    (hr2Lo : sumPrev ≤ f64ValRat r2Old)
    (hr2Ub : f64ValRat r2Old ≤ sumPrev +
      (i : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
      (i : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hsqLo : sqV ≤ f64ValRat sq)
    (hsqUb : f64ValRat sq ≤ sqV +
      64 * ((p : Rat) + 1) * u64 * ratSq M_r +
      88 * ((p : Rat) + 1) * (M_r + 1) * eta64) :
    (f64ValRat r2Old + f64ValRat sq).abs ≤ pow2Z 950 ∧
    (∀ r2New : BitVec 64,
      f64ValRat r2Old + f64ValRat sq ≤ f64ValRat r2New →
      f64ValRat r2New ≤ f64ValRat r2Old + f64ValRat sq +
        4 * u64 * (f64ValRat r2Old + f64ValRat sq).abs + 4 * eta64 →
      sumPrev + sqV ≤ f64ValRat r2New ∧
      f64ValRat r2New ≤ (sumPrev + sqV) +
        ((i + 1 : Nat) : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
        ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hArgNN : 0 ≤ f64ValRat r2Old + f64ValRat sq := by grind
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp21 : (p : Rat) + 1 ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; have := Rat.natCast_le_natCast.mpr (show p + 1 ≤ 2 ^ 21 by omega)
    rw [Rat.natCast_add] at this; exact this
  have hiLeN : (i : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hi1LeN : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hBigU : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 ≤ 1 := by
    have h1 : 16 * (n : Rat) + 64 * ((p : Rat) + 1) ≤ pow2Z ((28 : Nat) : Int) := by
      have h28 : pow2Z ((28 : Nat) : Int) = 256 * pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 28, pow2Z_ofNat_eq 20]; grind
      have h21 : pow2Z ((21 : Nat) : Int) = 2 * pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 21, pow2Z_ofNat_eq 20]; grind
      have := pow2Z_pos ((20 : Nat) : Int); grind
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n))
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind) hn20 h1
    rw [← pow2Z_add] at hm
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt u64_pos)
    have hpow : pow2Z (((20 : Nat) : Int) + ((28 : Nat) : Int)) * u64 = pow2Z (-5) := by
      unfold u64; rw [← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-5 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
  have hArgLe : f64ValRat r2Old + f64ValRat sq ≤
      2 * (n : Rat) * ratSq M_r +
        ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ((i + 1 : Nat) : Rat) ≤ (n : Rat))
      (ratSq_nonneg M_r)
    have hTermNN : 0 ≤ (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r :=
      Rat.mul_nonneg (Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind)
        (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
    have hm2 := Rat.mul_le_mul_of_nonneg_right hi1LeN hTermNN
    have hm3 := Rat.mul_le_mul_of_nonneg_right hBigU (ratSq_nonneg M_r)
    have hm4 := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show 1 ≤ n by omega)) (ratSq_nonneg M_r)
    have hpe := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1)
      (by grind : 0 ≤ M_r + 1)) (Rat.le_of_lt eta64_pos)
    have hnu := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
    rw [Rat.natCast_add] at hm1 hm2 ⊢; grind
  have hArg950 : (f64ValRat r2Old + f64ValRat sq).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hArgNN]
    have hMrSq : ratSq M_r ≤ pow2Z 860 := by
      have hm := rat_mul_le_mul hMr0 hMr0 hMr430 hMr430; rw [← pow2Z_add] at hm; exact hm
    have h2nSq : 2 * (n : Rat) * ratSq M_r ≤ pow2Z 881 := by
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r) hn20 hMrSq
      rw [← pow2Z_add] at hm
      have h881 : pow2Z 881 = 2 * pow2Z (((20 : Nat) : Int) + 860) := by
        rw [show (881 : Int) = (((20 : Nat) : Int) + 860) + 1 by omega, pow2Z_add_one]
      grind
    have heTerm : ((i + 1 : Nat) : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 ≤ pow2Z 881 := by
      have hnp := rat_mul_le_mul (Rat.natCast_nonneg (a := i + 1)) (by grind)
        (Rat.le_trans hi1LeN hn20) hp21
      rw [← pow2Z_add] at hnp
      have hMr1 : M_r + 1 ≤ pow2Z 431 := by
        have h1 : (1 : Rat) ≤ pow2Z 430 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h431 : pow2Z 431 = 2 * pow2Z 430 := pow2Z_add_one 430
        grind
      have hm1 := rat_mul_le_mul
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := i + 1)) (by grind : 0 ≤ (p : Rat) + 1))
        (by grind) hnp hMr1
      rw [← pow2Z_add] at hm1
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((((20 : Nat) : Int) + ((21 : Nat) : Int)) + 431) * eta64 =
        pow2Z (-603) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h596 : 128 * pow2Z (-603) = pow2Z (-596) := by
        rw [show (-596 : Int) = ((7 : Nat) : Int) + (-603) by omega,
          pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hle := pow2Z_le_of_le (show (-596 : Int) ≤ 881 by omega)
      have := pow2Z_pos (-603); grind
    have h882 : pow2Z 882 = 2 * pow2Z 881 := pow2Z_add_one 881
    have hle := pow2Z_le_of_le (show (882 : Int) ≤ 950 by omega)
    grind
  refine ⟨hArg950, fun r2New hge hle => ?_⟩
  rw [rat_abs_eq, ite_eq_left hArgNN] at hle
  have hm4u := Rat.mul_le_mul_of_nonneg_left hArgLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h384nu : 384 * (n : Rat) * u64 ≤ 4 := by
    have h1 : (n : Rat) * u64 ≤ pow2Z (-33) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
      rwa [pow2Z_20_mul_u64] at hm
    have h24 : 512 * pow2Z (-33) = pow2Z (-24) := by
      rw [show (-24 : Int) = ((9 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 9]; grind
    have hle' := pow2Z_le_of_le (show (-24 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle'
    have := pow2Z_pos (-33); grind
  have hm1 := Rat.mul_le_mul_of_nonneg_right hi1LeN
    (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 384 * ((p : Rat) + 1)) (by grind : 0 ≤ M_r + 1))
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)))
  have hm2 := Rat.mul_le_mul_of_nonneg_right h384nu
    (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (by grind : 0 ≤ M_r + 1))
      (Rat.le_of_lt eta64_pos))
  have h1lePM : (1 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
    have hm := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
      (by have := Rat.natCast_nonneg (a := p); grind : (1 : Rat) ≤ (p : Rat) + 1)
      (by grind : (1 : Rat) ≤ M_r + 1)
    grind
  have hm3 := Rat.mul_le_mul_of_nonneg_right h1lePM (Rat.le_of_lt eta64_pos)
  have hnu := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
  rw [Rat.natCast_add]; refine ⟨by grind, by grind⟩

/-- Tier-1 regularizer inner-loop step (`j < p`) with tight error tracking. -/
public theorem primalComp_reg_l1_ub {M_lam M_β M_reg M_ρ : Rat} {j : Nat}
    {lamBit bBit regOld : BitVec 64} {prevSum : Rat}
    (hpM : j + 1 ≤ bwenMaxDim) (hMlam : 0 ≤ M_lam) (hMβ : 0 ≤ M_β)
    (hMreg : 0 ≤ M_reg) (hMρ : 0 ≤ M_ρ)
    (hMlamBd : M_lam ≤ pow2Z 200) (hMβBd : M_β ≤ pow2Z 200)
    (hMρBd : M_ρ ≤ pow2Z 200)
    (hTermLeReg : M_lam * M_β ≤ M_reg) (hMregBd : M_reg ≤ pow2Z 625)
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamBd : f64ValRat lamBit ≤ M_lam)
    (hb0 : 0 ≤ f64ValRat bBit) (hbBd : f64ValRat bBit ≤ M_β)
    (hPrevNN : 0 ≤ prevSum) (hPrevBd : prevSum ≤ M_reg)
    (hregLo : prevSum ≤ f64ValRat regOld)
    (hregUb : f64ValRat regOld ≤ prevSum +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64)) :
    (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    (∀ prod : BitVec 64,
      f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat prod →
      f64ValRat prod ≤ f64ValRat lamBit * f64ValRat bBit +
        4 * u64 * (f64ValRat lamBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 ∧
      (∀ regNew : BitVec 64,
        f64ValRat regOld + f64ValRat prod ≤ f64ValRat regNew →
        f64ValRat regNew ≤ f64ValRat regOld + f64ValRat prod +
          4 * u64 * (f64ValRat regOld + f64ValRat prod).abs + 4 * eta64 →
        prevSum + f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat regNew ∧
        f64ValRat regNew ≤ prevSum + f64ValRat lamBit * f64ValRat bBit +
          (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
          20 * u64 * M_reg + 12 * (M_ρ + 1) * eta64)) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hprodNN := Rat.mul_nonneg hlam0 hb0
  have hprodLe : f64ValRat lamBit * f64ValRat bBit ≤ M_lam * M_β :=
    rat_mul_le_mul hlam0 hb0 hlamBd hbBd
  have hMB400 : M_lam * M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul hMlam hMβ hMlamBd hMβBd; rwa [← pow2Z_add] at hm
  have h1 : (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hprodNN]
    exact Rat.le_trans (Rat.le_trans hprodLe hMB400) (pow2Z_le_of_le (by omega))
  refine ⟨h1, fun prod hpGe hpLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hprodNN] at hpLe
  have hj20 : (j : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hj32u : 48 * (j : Rat) * u64 ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hj20 (Rat.le_of_lt u64_pos)
    rw [pow2Z_20_mul_u64] at hm
    have h27 : 64 * pow2Z (-33) = pow2Z (-27) := by
      rw [show (-27 : Int) = ((6 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 6]; grind
    have hle := pow2Z_le_of_le (show (-27 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-33); grind
  have hj32e : 32 * (j : Rat) * (M_ρ + 1) * eta64 ≤ pow2Z (-840) := by
    have hMr1 : M_ρ + 1 ≤ pow2Z 201 := by
      have h1 : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h201 : pow2Z 201 = 2 * pow2Z 200 := pow2Z_add_one 200
      grind
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := j)) (by grind) hj20 hMr1
    rw [← pow2Z_add] at hm
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z (((20 : Nat) : Int) + 201) * eta64 = pow2Z (-854) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h49 : 32 * pow2Z (-854) = pow2Z (-849) := by
      rw [show (-849 : Int) = ((5 : Nat) : Int) + (-854) by omega, pow2Z_add, pow2Z_ofNat_eq 5]
      grind
    have hle := pow2Z_le_of_le (show (-849 : Int) ≤ -840 by omega)
    grind
  have hu4 := u64_4_le_one_div_8
  have hmU := Rat.mul_le_mul_of_nonneg_right hu4 hprodNN
  have hsumNN : 0 ≤ f64ValRat regOld + f64ValRat prod := by grind
  have hsumLe : f64ValRat regOld + f64ValRat prod ≤
      4 * M_reg + (32 * (j : Rat) * (M_ρ + 1) + 4) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hj32u hMreg
    have hm2 := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : 4 * u64 ≤ 1) hprodNN
    grind
  have hsum950 : (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hsumNN]
    have he1 : 4 * eta64 ≤ pow2Z 625 := by
      have h1 : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have he2 : pow2Z (-840) ≤ pow2Z 625 := pow2Z_le_of_le (by omega)
    have h628 : pow2Z 628 = 8 * pow2Z 625 := by
      rw [show (628 : Int) = 627 + 1 by omega, pow2Z_add_one,
          show (627 : Int) = 626 + 1 by omega, pow2Z_add_one,
          show (626 : Int) = 625 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (628 : Int) ≤ 950 by omega)
    have := pow2Z_pos 625; grind
  refine ⟨hsum950, fun regNew haGe haLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hsumNN] at haLe
  have hm4u := Rat.mul_le_mul_of_nonneg_left hsumLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4e : 4 * u64 * (32 * (j : Rat) * (M_ρ + 1) * eta64) ≤ 2 * (M_ρ + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hj32u
      (Rat.mul_nonneg (by grind : 0 ≤ 4 * (M_ρ + 1)) (Rat.le_of_lt eta64_pos))
    have : 4 * u64 * (32 * (j : Rat) * (M_ρ + 1) * eta64) =
        (32 * (j : Rat) * u64) * (4 * (M_ρ + 1) * eta64) := by grind
    have hj128 : 128 * (j : Rat) * u64 ≤ 2 := by
      have hm' := Rat.mul_le_mul_of_nonneg_right hj20 (Rat.le_of_lt u64_pos)
      rw [pow2Z_20_mul_u64] at hm'
      have h26 : 128 * pow2Z (-33) = pow2Z (-26) := by
        rw [show (-26 : Int) = ((7 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      have hle' := pow2Z_le_of_le (show (-26 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle'; grind
    have hm'' := Rat.mul_le_mul_of_nonneg_right hj128
      (Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos))
    grind
  have h16u : 16 * u64 * eta64 ≤ eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 16 * u64 ≤ 1) (Rat.le_of_lt eta64_pos)
    grind
  have hm4u' : 4 * u64 * (4 * M_reg + (32 * (j : Rat) * (M_ρ + 1) + 4) * eta64) =
      16 * u64 * M_reg + 4 * u64 * (32 * (j : Rat) * (M_ρ + 1) * eta64) + 16 * u64 * eta64 := by
    grind
  have hmRho :=
    Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos)
  have h4uBound : 4 * u64 * (f64ValRat regOld + f64ValRat prod) ≤
      16 * u64 * M_reg + 3 * (M_ρ + 1) * eta64 := by grind
  have hmProd := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hprodLe hTermLeReg)
    (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hpe := Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos)
  exact ⟨by grind, by grind⟩

/-- Tier-1 regularizer quadratic (`(rho / 2) * b^2`) step with tight error tracking. -/
public theorem primalComp_reg_rho_ub {M_β M_ρ M_reg : Rat} {j : Nat}
    {rhoBit bBit reg1 : BitVec 64} {prevSum : Rat}
    (hpM : j + 1 ≤ bwenMaxDim) (hMβ : 0 ≤ M_β) (hMρ : 0 ≤ M_ρ) (hMreg : 0 ≤ M_reg)
    (hMβBd : M_β ≤ pow2Z 200) (hMρBd : M_ρ ≤ pow2Z 200)
    (hTermLeReg : M_ρ * ratSq M_β ≤ M_reg) (hMregBd : M_reg ≤ pow2Z 625)
    (hrho0 : 0 ≤ f64ValRat rhoBit) (hrhoBd : f64ValRat rhoBit ≤ M_ρ)
    (hbBd : (f64ValRat bBit).abs ≤ M_β)
    (hPrevNN : 0 ≤ prevSum) (hPrevBd : prevSum ≤ M_reg)
    (hregLo : prevSum ≤ f64ValRat reg1)
    (hregUb : f64ValRat reg1 ≤ prevSum +
      (j : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64) +
      20 * u64 * M_reg + 12 * (M_ρ + 1) * eta64) :
    (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    (∀ b2 : BitVec 64,
      f64ValRat bBit * f64ValRat bBit ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bBit * f64ValRat bBit +
        4 * u64 * (f64ValRat bBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 ∧
      (∀ rb2 : BitVec 64,
        f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2 →
        f64ValRat rb2 ≤ f64ValRat rhoBit * f64ValRat b2 +
          4 * u64 * (f64ValRat rhoBit * f64ValRat b2).abs + 4 * eta64 →
        ((1 / 2) * f64ValRat rb2).abs ≤ pow2Z 950 ∧
        (∀ halfRb2 : BitVec 64,
          (1 / 2) * f64ValRat rb2 ≤ f64ValRat halfRb2 →
          f64ValRat halfRb2 ≤ (1 / 2) * f64ValRat rb2 +
            4 * u64 * ((1 / 2) * f64ValRat rb2).abs + 4 * eta64 →
          (f64ValRat reg1 + f64ValRat halfRb2).abs ≤ pow2Z 950 ∧
          (∀ reg2 : BitVec 64,
            f64ValRat reg1 + f64ValRat halfRb2 ≤ f64ValRat reg2 →
            f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat halfRb2 +
              4 * u64 * (f64ValRat reg1 + f64ValRat halfRb2).abs + 4 * eta64 →
            prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat reg2 ∧
            f64ValRat reg2 ≤ prevSum + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
              ((j + 1 : Nat) : Rat) * (48 * u64 * M_reg + 32 * (M_ρ + 1) * eta64))))) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hu4 := u64_4_le_one_div_8
  have hb2NN : 0 ≤ f64ValRat bBit * f64ValRat bBit := ratSq_nonneg (f64ValRat bBit)
  have hb2Le : f64ValRat bBit * f64ValRat bBit ≤ ratSq M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq M_β, ite_eq_left hMβ]; exact hbBd)
  have hMβSq400 : ratSq M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul hMβ hMβ hMβBd hMβBd; rwa [← pow2Z_add] at hm
  refine ⟨(by rw [rat_abs_eq, ite_eq_left hb2NN]
              exact Rat.le_trans (Rat.le_trans hb2Le hMβSq400) (pow2Z_le_of_le (by omega))),
    fun b2 hb2Ge hb2Le' => ?_⟩
  rw [rat_abs_eq, ite_eq_left hb2NN] at hb2Le'
  have hb2NN' : 0 ≤ f64ValRat b2 := Rat.le_trans hb2NN hb2Ge
  have hmU1 := Rat.mul_le_mul_of_nonneg_right hu4 hb2NN
  have hrb2NN := Rat.mul_nonneg hrho0 hb2NN'
  have hrb2Ub : f64ValRat rhoBit * f64ValRat b2 ≤
      f64ValRat rhoBit * ratSq (f64ValRat bBit) + 4 * u64 * M_reg + 4 * M_ρ * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hb2Le' hrho0
    have hm2 := rat_mul_le_mul hrho0 hb2NN hrhoBd hb2Le
    have hm3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm2 hTermLeReg)
      (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hm4 := Rat.mul_le_mul_of_nonneg_right hrhoBd (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    unfold ratSq at hm2 hm3 ⊢; grind
  have hrb2_605 : f64ValRat rhoBit * f64ValRat b2 ≤ 2 * M_reg + 4 * M_ρ * eta64 := by
    have hm1 : f64ValRat rhoBit * ratSq (f64ValRat bBit) ≤ M_reg :=
      Rat.le_trans (rat_mul_le_mul hrho0 hb2NN hrhoBd hb2Le) hTermLeReg
    have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 4 * u64 ≤ 1) hMreg
    grind
  have h4Me : 4 * M_ρ * eta64 ≤ pow2Z 625 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hMρBd (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    rw [h1, ← pow2Z_add] at hm
    have h2 : 4 * M_ρ * eta64 = M_ρ * (4 * eta64) := by grind
    rw [h2, h1]; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have hrb2_950 : (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hrb2NN]
    have h627 : pow2Z 627 = 4 * pow2Z 625 := by
      rw [show (627 : Int) = 626 + 1 by omega, pow2Z_add_one,
          show (626 : Int) = 625 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (627 : Int) ≤ 950 by omega)
    have := pow2Z_pos 625; grind
  refine ⟨hrb2_950, fun rb2 hrb2Ge hrb2Le => ?_⟩
  rw [rat_abs_eq, ite_eq_left hrb2NN] at hrb2Le
  have hrb2NN' : 0 ≤ f64ValRat rb2 := Rat.le_trans hrb2NN hrb2Ge
  have hmU2 := Rat.mul_le_mul_of_nonneg_left hrb2_605 (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h16uE : 16 * u64 * M_ρ * eta64 ≤ M_ρ * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 16 * u64 ≤ 1)
      (Rat.mul_nonneg hMρ (Rat.le_of_lt eta64_pos)); grind
  have hrb2Le' : f64ValRat rb2 ≤
      f64ValRat rhoBit * ratSq (f64ValRat bBit) + 12 * u64 * M_reg + (5 * M_ρ + 4) * eta64 := by
    grind
  have hhalfAbs950 : ((1 / 2) * f64ValRat rb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : 4 * u64 ≤ 1) hrb2NN
    have he4 : 4 * eta64 ≤ pow2Z 625 := by
      have h1 : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have h628 : pow2Z 628 = 8 * pow2Z 625 := by
      rw [show (628 : Int) = 627 + 1 by omega, pow2Z_add_one,
          show (627 : Int) = 626 + 1 by omega, pow2Z_add_one,
          show (626 : Int) = 625 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (628 : Int) ≤ 950 by omega)
    have := pow2Z_pos 625; grind
  refine ⟨hhalfAbs950, fun halfRb2 hhGe hhLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hhLe
  have hhNN : 0 ≤ f64ValRat halfRb2 := by grind
  have hrb2Le2 : f64ValRat rb2 ≤ 2 * M_reg + (5 * M_ρ + 4) * eta64 := by
    have hm1 : f64ValRat rhoBit * ratSq (f64ValRat bBit) ≤ M_reg :=
      Rat.le_trans (rat_mul_le_mul hrho0 hb2NN hrhoBd hb2Le) hTermLeReg
    have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : 12 * u64 ≤ 1) hMreg
    grind
  have hmU3 := Rat.mul_le_mul_of_nonneg_left (show (1 / 2) * f64ValRat rb2 ≤
    M_reg + (3 * M_ρ + 2) * eta64 by
      have := Rat.mul_nonneg hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind)
    (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h12uE : 4 * u64 * ((3 * M_ρ + 2) * eta64) ≤ (M_ρ + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 12 * u64 ≤ 1)
      (Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos))
    have := Rat.mul_nonneg hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hhUb : f64ValRat halfRb2 ≤
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 10 * u64 * M_reg +
        7 * (M_ρ + 1) * eta64 := by
    have := Rat.mul_nonneg hMρ (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hj20 : (j : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hj128u : 128 * (j : Rat) * u64 ≤ 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hj20 (Rat.le_of_lt u64_pos)
    rw [pow2Z_20_mul_u64] at hm
    have h26 : 128 * pow2Z (-33) = pow2Z (-26) := by
      rw [show (-26 : Int) = ((7 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 7]; grind
    have hle := pow2Z_le_of_le (show (-26 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
  have hu100 : 100 * u64 ≤ (1 : Rat) / 4 := by
    have h46 : 128 * u64 = pow2Z (-46) := by
      unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
        pow2Z_add, pow2Z_ofNat_eq 7]; grind
    have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
      rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
    have hle := pow2Z_le_of_le (show (-46 : Int) ≤ -2 by omega); rw [← h4] at hle
    have := u64_pos; grind
  have hsumNN : 0 ≤ f64ValRat reg1 + f64ValRat halfRb2 := by grind
  have hsumLe : f64ValRat reg1 + f64ValRat halfRb2 ≤
      3 * M_reg + (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64 := by
    have hm1 : f64ValRat rhoBit * ratSq (f64ValRat bBit) ≤ M_reg :=
      Rat.le_trans (rat_mul_le_mul hrho0 hb2NN hrhoBd hb2Le) hTermLeReg
    have hm2 :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 48 * (j : Rat) * u64 + 30 * u64 ≤ 1) hMreg
    grind
  have hsum950 : (f64ValRat reg1 + f64ValRat halfRb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hsumNN]
    have heTerm : (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64 ≤ pow2Z 625 := by
      have hMr1 : M_ρ + 1 ≤ pow2Z 201 := by
        have h1 : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h201 : pow2Z 201 = 2 * pow2Z 200 := pow2Z_add_one 200; grind
      have h26 : 32 * (j : Rat) + 19 ≤ pow2Z ((26 : Nat) : Int) := by
        have h1 : pow2Z ((26 : Nat) : Int) = 64 * pow2Z ((20 : Nat) : Int) := by
          rw [pow2Z_ofNat_eq 26, pow2Z_ofNat_eq 20]; grind
        have h20ge1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
          rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        grind
      have hm := rat_mul_le_mul (by have := Rat.natCast_nonneg (a := j); grind) (by grind) h26 hMr1
      rw [← pow2Z_add] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z (((26 : Nat) : Int) + 201) * eta64 = pow2Z (-848) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      exact Rat.le_trans (hpow ▸ hm2) (pow2Z_le_of_le (by omega))
    have h627 : pow2Z 627 = 4 * pow2Z 625 := by
      rw [show (627 : Int) = 626 + 1 by omega, pow2Z_add_one,
          show (626 : Int) = 625 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (627 : Int) ≤ 950 by omega)
    have := pow2Z_pos 625; grind
  refine ⟨hsum950, fun reg2 haGe haLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hsumNN] at haLe
  have hm4u := Rat.mul_le_mul_of_nonneg_left hsumLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hm4u' : 4 * u64 * (3 * M_reg + (32 * (j : Rat) + 19) * (M_ρ + 1) * eta64) =
      12 * u64 * M_reg + 4 * u64 * ((32 * (j : Rat) + 19) * (M_ρ + 1) * eta64) := by grind
  have h4uE : 4 * u64 * ((32 * (j : Rat) + 19) * (M_ρ + 1) * eta64) ≤ 3 * (M_ρ + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : 128 * (j : Rat) * u64 + 76 * u64 ≤ 3)
      (Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos))
    grind
  have hmRho :=
    Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos)
  rw [Rat.natCast_add]
  have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMreg
  have hpe := Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos)
  have hLoChain : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat halfRb2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hb2Ge hrho0
    unfold ratSq; grind
  exact ⟨by grind, by grind⟩

public theorem regime_M_r_le_430 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 430 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
    rwa [← pow2Z_add] at hm
  have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
  rw [← pow2Z_add] at hm
  have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
  have h2 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
  have h3 : pow2Z 421 ≤ pow2Z 430 := pow2Z_le_of_le (by omega)
  unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind

public theorem regime_M_reg_le_625 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_reg ≤ pow2Z 625 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hLB : R.M_lam * R.M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1
    rwa [← pow2Z_add] at hm
  have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
    rwa [← pow2Z_add] at hm
  have hRB2 : R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by
    have hm := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
    rwa [← pow2Z_add] at hm
  have h400 : pow2Z 400 ≤ pow2Z 600 := pow2Z_le_of_le (by omega)
  have h601 : pow2Z 601 = 2 * pow2Z 600 := pow2Z_add_one 600
  have hInner : R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β ≤ pow2Z 601 := by grind
  have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
    (by have := Rat.mul_nonneg R.hMlam R.hMβ; have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
        grind) hp20 hInner
  rw [← pow2Z_add] at hm
  exact Rat.le_trans hm (pow2Z_le_of_le (by omega))

public theorem primalComp_fit_final {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {r2_hi : BitVec 64} {normSqRes : Rat}
    (hnsNN : 0 ≤ normSqRes) (hnsBd : normSqRes ≤ R.M_fit)
    (hr2Lo : normSqRes ≤ f64ValRat r2_hi)
    (hr2Ub : f64ValRat r2_hi ≤ normSqRes +
      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq R.M_r +
      (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64) :
    ((1 / 2) * f64ValRat r2_hi).abs ≤ pow2Z 950 ∧
    (∀ fit_hi : BitVec 64,
      (1 / 2) * f64ValRat r2_hi ≤ f64ValRat fit_hi →
      f64ValRat fit_hi ≤ (1 / 2) * f64ValRat r2_hi +
        4 * u64 * ((1 / 2) * f64ValRat r2_hi).abs + 4 * eta64 →
      (1 / 2) * normSqRes ≤ f64ValRat fit_hi ∧
      f64ValRat fit_hi ≤ (1 / 2) * normSqRes +
        128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit +
        128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn1 := R.hDims.1; have hnM := R.hDims.2.1; have hp1 := R.hDims.2.2.1
  have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp21 : (p : Rat) + 1 ≤ pow2Z ((21 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 21]; have := Rat.natCast_le_natCast.mpr (show p + 1 ≤ 2 ^ 21 by omega)
    rw [Rat.natCast_add] at this; exact this
  have hMr0 := R.M_r_nonneg
  have hMr430 := regime_M_r_le_430 R
  have hMfitDef : R.M_fit = (n : Rat) * ratSq R.M_r := rfl
  have hBigU : (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 ≤ 1 := by
    have h1 : 16 * (n : Rat) + 64 * ((p : Rat) + 1) ≤ pow2Z ((28 : Nat) : Int) := by
      have h28 : pow2Z ((28 : Nat) : Int) = 256 * pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 28, pow2Z_ofNat_eq 20]; grind
      have h21 : pow2Z ((21 : Nat) : Int) = 2 * pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 21, pow2Z_ofNat_eq 20]; grind
      have := pow2Z_pos ((20 : Nat) : Int); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((28 : Nat) : Int) * u64 = pow2Z (-25) := by unfold u64; rw [← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-25 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
  have hr2Le : f64ValRat r2_hi ≤
    2 * R.M_fit + (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hBigU R.M_fit_nonneg
    have heq : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq R.M_r =
        (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * R.M_fit := by rw [hMfitDef]; grind
    grind
  have hHalfNN : 0 ≤ (1 / 2) * f64ValRat r2_hi := by grind
  have hMfit880 : R.M_fit ≤ pow2Z 880 := by
    have hMrSq : ratSq R.M_r ≤ pow2Z 860 := by
      have hm := rat_mul_le_mul hMr0 hMr0 hMr430 hMr430; rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_r) hn20 hMrSq
    rwa [← pow2Z_add] at hm
  have heTerm880 : (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64 ≤ pow2Z 880 := by
    have hnp := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (by grind) hn20 hp21
    rw [← pow2Z_add] at hnp
    have hMr1 : R.M_r + 1 ≤ pow2Z 431 := by
      have h1 : (1 : Rat) ≤ pow2Z 430 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h431 : pow2Z 431 = 2 * pow2Z 430 := pow2Z_add_one 430; grind
    have hm1 := rat_mul_le_mul
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by grind : 0 ≤ (p : Rat) + 1))
      (by grind) hnp hMr1
    rw [← pow2Z_add] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((((20 : Nat) : Int) + ((21 : Nat) : Int)) + 431) * eta64 = pow2Z (-603) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h596 : 128 * pow2Z (-603) = pow2Z (-596) := by
      rw [show (-596 : Int) = ((7 : Nat) : Int) + (-603) by omega,
        pow2Z_add, pow2Z_ofNat_eq 7]; grind
    have hle := pow2Z_le_of_le (show (-596 : Int) ≤ 880 by omega)
    have := pow2Z_pos (-603); grind
  have h950 : ((1 / 2) * f64ValRat r2_hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN]
    have h882 : pow2Z 882 = 4 * pow2Z 880 := by
      rw [show (882 : Int) = 881 + 1 by omega, pow2Z_add_one,
          show (881 : Int) = 880 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (882 : Int) ≤ 950 by omega)
    have := pow2Z_pos 880; grind
  refine ⟨h950, fun fit_hi hfGe hfLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hHalfNN] at hfLe
  have hm4u := Rat.mul_le_mul_of_nonneg_left hr2Le (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have hu4 := u64_4_le_one_div_8
  have hmE1 := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * u64 ≤ (1 : Rat) / 8)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (by grind : 0 ≤ 96 * ((p : Rat) + 1))) (Rat.mul_nonneg (by grind : 0 ≤ R.M_r + 1)
      (Rat.le_of_lt eta64_pos)))
  have hFitM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.M_fit_nonneg
  have h1leNP : (1 : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 := by
    have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
  have hmE2 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ (R.M_r + 1))
    (Rat.le_of_lt eta64_pos)
  have hmE3 := Rat.mul_le_mul_of_nonneg_right h1leNP (Rat.mul_nonneg (by grind : 0 ≤ R.M_r + 1)
    (Rat.le_of_lt eta64_pos))
  have hmF1 := Rat.mul_le_mul_of_nonneg_right
    (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
        grind : (1 : Rat) ≤ (n : Rat) + (p : Rat) + 1) hFitM
  have heq : (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq R.M_r =
      (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * R.M_fit := by rw [hMfitDef]; grind
  have hnNN := Rat.natCast_nonneg (a := n); have hpNN := Rat.natCast_nonneg (a := p)
  have hnpE := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.mul_nonneg hnNN hpNN; grind :
    0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) (by grind : 0 ≤ R.M_r + 1))
    (Rat.le_of_lt eta64_pos)
  have hmN := Rat.mul_nonneg hnNN hFitM; have hmP := Rat.mul_nonneg hpNN hFitM
  have hpe :=
    Rat.mul_nonneg (Rat.mul_nonneg hpNN (by grind : 0 ≤ R.M_r + 1)) (Rat.le_of_lt eta64_pos)
  have hne :=
    Rat.mul_nonneg (Rat.mul_nonneg hnNN (by grind : 0 ≤ R.M_r + 1)) (Rat.le_of_lt eta64_pos)
  have hnpe := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hnNN hpNN)
    (by grind : 0 ≤ R.M_r + 1)) (Rat.le_of_lt eta64_pos)
  have hm4u' : 2 * u64 * (2 * R.M_fit + (n : Rat) * 96 * ((p : Rat) + 1) * (R.M_r + 1) * eta64) =
      4 * u64 * R.M_fit +
        (2 * u64) * ((n : Rat) * (96 * ((p : Rat) + 1)) * ((R.M_r + 1) * eta64)) := by
    grind
  have hEq42 : 4 * u64 * ((1 / 2) * f64ValRat r2_hi) = 2 * u64 * f64ValRat r2_hi := by grind
  have h2uBd : 2 * u64 * f64ValRat r2_hi ≤ 4 * u64 * R.M_fit +
      12 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by grind
  have hHalfR2 : (1 / 2) * f64ValRat r2_hi ≤ (1 / 2) * normSqRes +
      (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit +
      48 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 := by grind
  have hExp1 : 60 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 =
      60 * ((n : Rat) * (p : Rat) * (R.M_r + 1) * eta64) +
        60 * ((n : Rat) * (R.M_r + 1) * eta64) := by
    grind
  have hU1 : (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit + 4 * u64 * R.M_fit ≤
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit := by
    have he1 : (8 * (n : Rat) + 32 * ((p : Rat) + 1)) * u64 * R.M_fit + 4 * u64 * R.M_fit =
        8 * ((n : Rat) * (u64 * R.M_fit)) + 32 * ((p : Rat) * (u64 * R.M_fit)) +
          36 * (u64 * R.M_fit) := by
      grind
    have he2 : 128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit =
        128 * ((n : Rat) * (u64 * R.M_fit)) + 128 * ((p : Rat) * (u64 * R.M_fit)) +
          128 * (u64 * R.M_fit) := by
      grind
    rw [he1, he2]; grind
  have hE1' : 60 * (n : Rat) * ((p : Rat) + 1) * (R.M_r + 1) * eta64 + 4 * eta64 ≤
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have he2 : 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 =
        128 * ((n : Rat) * (p : Rat) * (R.M_r + 1) * eta64) +
          128 * ((n : Rat) * (R.M_r + 1) * eta64) +
        128 * ((p : Rat) * (R.M_r + 1) * eta64) + 128 * ((R.M_r + 1) * eta64) := by grind
    have hMrE := Rat.mul_nonneg (by grind : 0 ≤ R.M_r + 1) (Rat.le_of_lt eta64_pos)
    rw [hExp1, he2]; grind
  exact ⟨by grind, by grind⟩

public theorem primalComp_final_P_hi {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} {fit_hi reg_hi : BitVec 64}
    (hFitLo : (1 / 2) * normSq (B.res β) ≤ f64ValRat fit_hi)
    (hFitBd : (1 / 2) * normSq (B.res β) ≤ R.M_fit)
    (hFitUb : f64ValRat fit_hi ≤ (1 / 2) * normSq (B.res β) +
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit +
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64)
    (hRegLo : finSum (fun c => B.penCoord c (β c)) ≤ f64ValRat reg_hi)
    (hRegNN : 0 ≤ finSum (fun c => B.penCoord c (β c)))
    (hRegBd : finSum (fun c => B.penCoord c (β c)) ≤ R.M_reg)
    (hRegUb : f64ValRat reg_hi ≤ finSum (fun c => B.penCoord c (β c)) +
      (p : Rat) * (48 * u64 * R.M_reg + 32 * (R.M_ρ + 1) * eta64)) :
    (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 ∧
    (∀ pHi : BitVec 64,
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi →
      f64ValRat pHi ≤ f64ValRat fit_hi + f64ValRat reg_hi +
        4 * u64 * (f64ValRat fit_hi + f64ValRat reg_hi).abs + 4 * eta64 →
      B.obj β ≤ f64ValRat pHi ∧ f64ValRat pHi ≤ B.obj β + R.E_primal_hi) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hMr0 := R.M_r_nonneg; have hMr430 := regime_M_r_le_430 R
  have hMfit880 : R.M_fit ≤ pow2Z 880 := by
    have hMrSq : ratSq R.M_r ≤ pow2Z 860 := by
      have hm := rat_mul_le_mul hMr0 hMr0 hMr430 hMr430; rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_r) hn20 hMrSq
    rwa [← pow2Z_add] at hm
  have hMreg880 : R.M_reg ≤ pow2Z 880 :=
    Rat.le_trans (regime_M_reg_le_625 R) (pow2Z_le_of_le (by omega))
  have hFitNN : 0 ≤ f64ValRat fit_hi := by have := normSq_nonneg (B.res β); grind
  have hRegNN' : 0 ≤ f64ValRat reg_hi := by grind
  have hUsmall : 128 * ((n : Rat) + (p : Rat) + 1) * u64 ≤ 1 := by
    have h29 : 128 * ((n : Rat) + (p : Rat) + 1) ≤ pow2Z ((29 : Nat) : Int) := by
      have h1 : pow2Z ((29 : Nat) : Int) = 512 * pow2Z ((20 : Nat) : Int) := by
        rw [pow2Z_ofNat_eq 29, pow2Z_ofNat_eq 20]; grind
      have h20ge1 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h29 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((29 : Nat) : Int) * u64 = pow2Z (-24) := by unfold u64; rw [← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-24 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
  have hSumLe : f64ValRat fit_hi + f64ValRat reg_hi ≤
      2 * (R.M_fit + R.M_reg) +
      160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hUsmall R.M_fit_nonneg
    have h48pu : 48 * (p : Rat) * u64 ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
      rw [pow2Z_20_mul_u64] at hm
      have h27 : 64 * pow2Z (-33) = pow2Z (-27) := by
        rw [show (-27 : Int) = ((6 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 6]
        grind
      have hle := pow2Z_le_of_le (show (-27 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-33); grind
    have hm2 := Rat.mul_le_mul_of_nonneg_right h48pu R.M_reg_nonneg
    have hm3 := Rat.mul_le_mul_of_nonneg_left
      (by have := R.hMρ; grind : R.M_r + 1 ≤ R.M_r + R.M_ρ + 1)
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
          grind : 0 ≤ 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1))
    have hm3' := Rat.mul_le_mul_of_nonneg_right hm3 (Rat.le_of_lt eta64_pos)
    have hm4 := Rat.mul_le_mul_of_nonneg_right
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
          grind : (p : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1)
      (Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 * (R.M_ρ + 1)) (Rat.le_of_lt eta64_pos))
    have hm5 := Rat.mul_le_mul_of_nonneg_left
      (by grind : R.M_ρ + 1 ≤ R.M_r + R.M_ρ + 1)
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
          grind : 0 ≤ 32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1))
    have hm5' := Rat.mul_le_mul_of_nonneg_right hm5 (Rat.le_of_lt eta64_pos)
    grind
  have hArg950 : (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have heTerm : 160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
        (R.M_r + R.M_ρ + 1) * eta64 ≤ pow2Z 880 := by
      have hnp : (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1 ≤ pow2Z ((42 : Nat) : Int) := by
        have hm :=
          rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)) hn20 hp20
        rw [← pow2Z_add] at hm
        have h20le : pow2Z ((20 : Nat) : Int) ≤ pow2Z ((40 : Nat) : Int) :=
          pow2Z_le_of_le (by omega)
        have h1le : (1 : Rat) ≤ pow2Z ((40 : Nat) : Int) := by
          rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h42 : pow2Z ((42 : Nat) : Int) = 4 * pow2Z ((40 : Nat) : Int) := by
          rw [pow2Z_ofNat_eq 42, pow2Z_ofNat_eq 40]; grind
        have := pow2Z_pos ((40 : Nat) : Int); grind
      have hMr : R.M_r + R.M_ρ + 1 ≤ pow2Z 432 := by
        have h1 : R.M_ρ ≤ pow2Z 430 :=
          Rat.le_trans R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by omega))
        have h2 : (1 : Rat) ≤ pow2Z 430 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h432 : pow2Z 432 = 4 * pow2Z 430 := by
          rw [show (432 : Int) = 431 + 1 by omega, pow2Z_add_one,
              show (431 : Int) = 430 + 1 by omega, pow2Z_add_one]; grind
        have := pow2Z_pos 430; grind
      have hm := rat_mul_le_mul
        (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
            grind)
        (by have := R.hMρ; grind) hnp hMr
      rw [← pow2Z_add] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z (((42 : Nat) : Int) + 432) * eta64 = pow2Z (-601) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h593 : 256 * pow2Z (-601) = pow2Z (-593) := by
        rw [show (-593 : Int) = ((8 : Nat) : Int) + (-601) by omega,
          pow2Z_add, pow2Z_ofNat_eq 8]; grind
      have hle := pow2Z_le_of_le (show (-593 : Int) ≤ 880 by omega)
      have := pow2Z_pos (-601); grind
    have h883 : pow2Z 883 = 8 * pow2Z 880 := by
      rw [show (883 : Int) = 882 + 1 by omega, pow2Z_add_one,
          show (882 : Int) = 881 + 1 by omega, pow2Z_add_one,
          show (881 : Int) = 880 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (883 : Int) ≤ 950 by omega)
    have := pow2Z_pos 880; grind
  refine ⟨hArg950, fun pHi hpGe hpLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hpLe
  have hm4u := Rat.mul_le_mul_of_nonneg_left hSumLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hu4 := u64_4_le_one_div_8
  have hE1 : 4 * u64 * (160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) *
      (R.M_r + R.M_ρ + 1) * eta64) ≤
      20 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4
      (Rat.mul_nonneg (Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
            grind : 0 ≤ 160 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1))
        (by have := R.hMρ; grind : 0 ≤ R.M_r + R.M_ρ + 1)) (Rat.le_of_lt eta64_pos))
    grind
  have hE2 : 4 * eta64 ≤
      4 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have h1 : (1 : Rat) ≤
      ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) := by
      have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
      have := R.hMρ
      have hm := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
        (by grind : (1 : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1)
        (by grind : (1 : Rat) ≤ R.M_r + R.M_ρ + 1)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    grind
  have hF1 : 8 * u64 * (R.M_fit + R.M_reg) ≤
      8 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          grind : (1 : Rat) ≤ (n : Rat) + (p : Rat) + 1)
      (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (by have := R.M_fit_nonneg; have := R.M_reg_nonneg; grind : 0 ≤ R.M_fit + R.M_reg))
    grind
  have hF2 : 48 * (p : Rat) * u64 * R.M_reg ≤
      48 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right
      (by have := Rat.natCast_nonneg (a := n); grind : (p : Rat) ≤ (n : Rat) + (p : Rat) + 1)
      (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 48 * u64) R.M_reg_nonneg)
    have h48NN : 0 ≤ 48 * ((n : Rat) + (p : Rat) + 1) * u64 :=
      Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind)
        (Rat.le_of_lt u64_pos)
    have hm2 :=
      Rat.mul_le_mul_of_nonneg_left (by have := R.M_fit_nonneg; grind : R.M_reg ≤ R.M_fit + R.M_reg)
      h48NN
    grind
  have hF3 : 128 * ((n : Rat) + (p : Rat) + 1) * u64 * R.M_fit ≤
      128 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) := by
    have h128NN : 0 ≤ 128 * ((n : Rat) + (p : Rat) + 1) * u64 :=
      Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p); grind)
        (Rat.le_of_lt u64_pos)
    exact Rat.mul_le_mul_of_nonneg_left (by have := R.M_reg_nonneg; grind) h128NN
  have hE3 : 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + 1) * eta64 ≤
      128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have h128np : 0 ≤ 128 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) := by
      have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (by have := R.hMρ; grind) h128np) (Rat.le_of_lt eta64_pos)
  have hE4 : (p : Rat) * (32 * (R.M_ρ + 1) * eta64) ≤
      32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
          grind : (p : Rat) ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1)
      (Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 * (R.M_ρ + 1)) (Rat.le_of_lt eta64_pos))
    have h32np : 0 ≤ 32 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) := by
      have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p)); grind
    have hm2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (by grind : R.M_ρ + 1 ≤ R.M_r + R.M_ρ + 1) h32np)
      (Rat.le_of_lt eta64_pos)
    grind
  have hTotNN1 := Rat.mul_nonneg
    (Rat.mul_nonneg
      (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
          grind : 0 ≤ (n : Rat) + (p : Rat) + 1)
      (Rat.le_of_lt u64_pos))
    (by have := R.M_fit_nonneg; have := R.M_reg_nonneg; grind : 0 ≤ R.M_fit + R.M_reg)
  have hTotNN2 := Rat.mul_nonneg
    (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); have := Rat.natCast_nonneg (a := p)
                        have :=
                          Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := p))
                        grind : 0 ≤ (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1)
      (by have := R.hMρ; grind : 0 ≤ R.M_r + R.M_ρ + 1))
    (Rat.le_of_lt eta64_pos)
  unfold BwenProblem.obj BwenBoxRegime.E_primal_hi
  exact ⟨by grind, by grind⟩


end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
