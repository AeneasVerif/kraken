/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Nat/MPZ & Recursor/Ctor/Quot `LkTwoZoneExtInv` + `LkRcInv` Foundation
(`SingleFile/UnivAlgNatRecWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared foundation for all **7**
remaining Nat/Ctor/Recursor compiled C0 helper functions (`lk_nat_succ`, `lk_expr_to_nat_val`,
`lk_nat_lit_to_ctor`, `lk_reduce_nat_binop`, `lk_tc_get_rec_rule_for`, `lk_tc_is_constructor_app`,
`lk_tc_is_quot_name`):

1. **Exact `lkSfFullMod.fns` Membership (`t_kernel_rfl`):** proves direct `Fn ∈ lkSfFullMod.fns`
   membership (exact `Fn` equality, ZERO mocks / ZERO `Env.override`) for all `7` targets and all
   `17` MPZ runtime callees (`bn_bitwise`, `lk_nat_bitwise_slow`, `lk_nat_{add..shr}`).
2. **Heap & Exact-RC Invariant Bundles (`LkAlgHeapInv`, `LkAlgHeapInvLe`, `LkFreshMpzStep`):**
   unifies `LkHeapWf`, `LkHeapNoDanglingH`, `LkHeapTcWf`, `LkHeapMpzWf`, `LkHeapMpzBoundWf`
   (strict `< lkMaxMpzLimbs`) / `LkHeapMpzBoundLe` (unconditional `≤ lkMaxMpzLimbs`),
   `LkObjCsSzWf`, and `LkRcInv H R`.
3. **Exact `LkTwoZoneExtInv` View Unpackers & `LkNatOut` Packers:** unpacks `lkNatViewMem` /
   `lkNatPairViewMem` (handling BOTH aliased `a = b` and disjoint `a ≠ b`, leaving headers/slack in
   the caller frame so every existing `LkHeapObj` in `H` is recovered verbatim!) and packs
   `LkNatOut` / `LkNatOutOom` / `LkNatOutMaybeOom` back into `LkTwoZoneExtInv` + `LkFreshMpzStep`.
4. **Shared Constructor, OOM-Safe `lk_dec`, & Read-Only String/Name Matchers:** lifts `lk_dec`,
   `lk_lit_mk_nat`, `lk_expr_mk_lit`, `lk_expr_mk_app`, `lk_mk_const_str2`, `lk_str_eq_u64_le`,
   `lk_name_is_str1`, and full `16`-op `lk_name_is_nat_op` onto `LkTwoZoneExtInv` + `LkAlgHeapInv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpBase leaked arch imports: {arch.toList}"

/-! ## 1. Exact `lkSfFullMod.fns` Membership Proofs (Real Compiled C0 Bodies) -/

private theorem mem_lkSfFullMod_of_l1 {f : Fn} (hpool : f ∈ lkSfRtCoreEnv_fns)
    (hlive : lkSfRtLiveNames.contains f.name = true) : f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLive_fns]
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hpool, hlive⟩))))

private theorem mem_lkSfRtCoreEnv_of_mpzBridge {f : Fn} (hf : f ∈ lkMpzBridgeMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  simp only [lkSfRtCoreEnv_fns, lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    Core.Expr.lkExprMod, Core.Level.lkLevelMod, Core.Name.lkNameMod, List.mem_append]
  repeat (first | exact hf | left)

private theorem mem_lkSfRtCoreEnv_of_whnfLit {f : Fn} (hf : f ∈ lkWhnfLitUnfold_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  simp only [lkSfRtCoreEnv_fns, lkWhnfCore_fns, List.mem_append, hf, true_or, or_true]

private theorem mem_lkSfFullMod_of_tcState {f : Fn} (hf : f ∈ lkTcState_fns)
    (hne1 : (f.name != "lk_tc_set_err") = true)
    (hne2 : (f.name == "lk_tc_unfold_definition") = false) :
    f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfTcEngine_fns]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, ?_, by simp [hne2]⟩)
  refine List.mem_filter.mpr ⟨?_, hne1⟩
  dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]; left; left; left; left; exact hf

private theorem mem_mpzArith {f : Fn} (hf : f ∈ lkMpzArith_fns) : f ∈ lkMpzBridgeMod.fns := by
  dsimp only [lkMpzBridgeMod, lkMpz_fns]; simp only [List.mem_append]; right; right; exact hf

private theorem mem_mpzPrims {f : Fn} (hf : f ∈ lkMpzLimbPrims) : f ∈ lkMpzBridgeMod.fns := by
  dsimp only [lkMpzBridgeMod]; simp only [List.mem_append]; left; left; right; exact hf

public section

theorem lk_nat_succ_mem_lkSfFullMod : lk_nat_succ ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
    (by t_kernel_rfl)

theorem lk_expr_to_nat_val_mem_lkSfFullMod : lk_expr_to_nat_val ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_whnfLit (by simp [lkWhnfLitUnfold_fns]))
    (by t_kernel_rfl)

theorem lk_nat_lit_to_ctor_mem_lkSfFullMod : lk_nat_lit_to_ctor ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_whnfLit (by simp [lkWhnfLitUnfold_fns]))
    (by t_kernel_rfl)

theorem lk_reduce_nat_binop_mem_lkSfFullMod : lk_reduce_nat_binop ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_whnfLit (by simp [lkWhnfLitUnfold_fns]))
    (by t_kernel_rfl)

theorem lk_tc_get_rec_rule_for_mem_lkSfFullMod : lk_tc_get_rec_rule_for ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_tcState (by simp [lkTcState_fns, lkTcStateSrc_fns])
    (by t_kernel_rfl) (by t_kernel_rfl)

theorem lk_tc_is_constructor_app_mem_lkSfFullMod : lk_tc_is_constructor_app ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_tcState (by simp [lkTcState_fns, lkTcStateSrc_fns])
    (by t_kernel_rfl) (by t_kernel_rfl)

theorem lk_tc_is_quot_name_mem_lkSfFullMod : lk_tc_is_quot_name ∈ lkSfFullMod.fns :=
  mem_lkSfFullMod_of_tcState (by simp [lkTcState_fns, lkTcStateSrc_fns])
    (by t_kernel_rfl) (by t_kernel_rfl)

/-- Conjunction verifying ALL `7` real compiled C0 helper `Fn`s belong to `lkSfFullMod.fns`. -/
theorem lk_alg_natrec_all7_mem_lkSfFullMod :
    lk_nat_succ ∈ lkSfFullMod.fns ∧
    lk_expr_to_nat_val ∈ lkSfFullMod.fns ∧
    lk_nat_lit_to_ctor ∈ lkSfFullMod.fns ∧
    lk_reduce_nat_binop ∈ lkSfFullMod.fns ∧
    lk_tc_get_rec_rule_for ∈ lkSfFullMod.fns ∧
    lk_tc_is_constructor_app ∈ lkSfFullMod.fns ∧
    lk_tc_is_quot_name ∈ lkSfFullMod.fns :=
  ⟨lk_nat_succ_mem_lkSfFullMod, lk_expr_to_nat_val_mem_lkSfFullMod,
   lk_nat_lit_to_ctor_mem_lkSfFullMod, lk_reduce_nat_binop_mem_lkSfFullMod,
   lk_tc_get_rec_rule_for_mem_lkSfFullMod, lk_tc_is_constructor_app_mem_lkSfFullMod,
   lk_tc_is_quot_name_mem_lkSfFullMod⟩

/-- Real compiled C0 runtime MPZ helpers used inside `lk_reduce_nat_binop` & `lk_nat_succ` also
belong to `lkSfFullMod.fns`. -/
theorem lk_alg_mpz_callees_mem_lkSfFullMod :
    bn_bitwise ∈ lkSfFullMod.fns ∧ lk_mpz_add_u64 ∈ lkSfFullMod.fns ∧
    lk_mpz_add_mpz ∈ lkSfFullMod.fns ∧ lk_nat_bitwise_slow ∈ lkSfFullMod.fns ∧
    lk_nat_divmod ∈ lkSfFullMod.fns ∧ lk_nat_add ∈ lkSfFullMod.fns ∧
    lk_nat_sub ∈ lkSfFullMod.fns ∧ lk_nat_mul ∈ lkSfFullMod.fns ∧
    lk_nat_div ∈ lkSfFullMod.fns ∧ lk_nat_mod ∈ lkSfFullMod.fns ∧
    lk_nat_gcd ∈ lkSfFullMod.fns ∧ lk_nat_pow ∈ lkSfFullMod.fns ∧
    lk_nat_land ∈ lkSfFullMod.fns ∧ lk_nat_lor ∈ lkSfFullMod.fns ∧
    lk_nat_lxor ∈ lkSfFullMod.fns ∧ lk_nat_shl ∈ lkSfFullMod.fns ∧
    lk_nat_shr ∈ lkSfFullMod.fns :=
  ⟨mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzPrims (by simp [lkMpzLimbPrims])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl),
   mem_lkSfFullMod_of_l1 (mem_lkSfRtCoreEnv_of_mpzBridge (mem_mpzArith (by simp [lkMpzArith_fns])))
      (by t_kernel_rfl)⟩

/-! ## 2. Unified Heap + Exact-`LkRcInv` Invariant Bundles (`LkAlgHeapInv`, `LkAlgHeapInvLe`) -/

/-- Inclusive limb-length bound `≤ lkMaxMpzLimbs` (`0x0FFFFFFF`), unconditionally preserved by
`lk_finish_mpz_limbs`, `lk_alloc_mpz_limbs`, and all growing MPZ ops (`succ`, `add`, `mul`, `pow`,
`shl`)! -/
@[expose] def LkHeapMpzBoundLe (H : LkHeapMap) : Prop :=
  ∀ p o mpA mpS mpD limbs lcap, H p = some o → o.pay = .mpz mpA mpS mpD limbs lcap →
    limbs.length ≤ lkMaxMpzLimbs

/-- Full strict heap + exact-`LkRcInv` bundle matching `SfUnifiedTcInvAt` & `TcConcreteCastInvH`. -/
@[expose] def LkAlgHeapInv (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf M H ∧
  LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H R ∧ (∀ p, rcSupp R p → LkLiveObjAtH H p)

/-- Unconditional `≤ lkMaxMpzLimbs` heap + exact-`LkRcInv` bundle for the `0x0FFFFFFF` boundary
on growing MPZ ops (`lk_nat_succ`, `add`, `mul`, `pow`, `shl`). -/
@[expose] def LkAlgHeapInvLe (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧
  (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) ∧
  LkHeapMpzWf H ∧ LkHeapMpzBoundLe H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H R ∧ (∀ p, rcSupp R p → LkLiveObjAtH H p)

theorem LkAlgHeapInv.to_le {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (h : LkAlgHeapInv M H R) : LkAlgHeapInvLe M H R :=
  ⟨h.1, h.2.1, h.2.2.1.2.2, h.2.2.2.1,
   fun p o a s d ls c hp hpay => Nat.le_of_lt (h.2.2.2.2.1 p o a s d ls c hp hpay),
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem LkAlgHeapInvLe.to_strict {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (h : LkAlgHeapInvLe M H R) (hb : LkHeapMpzBoundWf H) : LkAlgHeapInv M H R :=
  ⟨h.1, h.2.1, ⟨hb, h.2.1, h.2.2.1⟩, h.2.2.2.1, hb, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2⟩

/-- Read-only view well-formedness strengthened with inclusive `≤ lkMaxMpzLimbs` bound
(inductively preserved across ALL MPZ operations with ZERO extra hypotheses!). -/
@[expose] def lkNatViewBoundLe (o : BitVec 64) (n : Nat)
    (v : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) : Prop :=
  lkNatViewWf o n v ∧ match v with | none => True | some (_, _, ls) => ls.length ≤ lkMaxMpzLimbs

/-- Read-only view well-formedness strengthened with strict `< lkMaxMpzLimbs` bound. -/
@[expose] def lkNatViewBoundWf (o : BitVec 64) (n : Nat)
    (v : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) : Prop :=
  lkNatViewWf o n v ∧ match v with | none => True | some (_, _, ls) => ls.length < lkMaxMpzLimbs

theorem lkNatViewBoundWf.to_le {o : BitVec 64} {n : Nat}
    {v : Option (BitVec 32 × BitVec 64 × List (BitVec 64))}
    (h : lkNatViewBoundWf o n v) : lkNatViewBoundLe o n v :=
  ⟨h.1, by cases v with | none => trivial | some _ => exact Nat.le_of_lt h.2⟩

/-- Single-object fresh-`LkMpz` / inline-scalar / OOM heap transition produced by every MPZ runtime
function (`lk_nat_succ`, `add`, `sub`, `mul`, `div`, `mod`, `gcd`, `pow`, `land`, `lor`, `lxor`,
`shl`, `shr`). -/
@[expose] def LkFreshMpzStep (H H' : LkHeapMap) (p : BitVec 64) (resVal : Nat) : Prop :=
  (H' = H ∨
    (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ eo : LkHeapObj,
        H p = none ∧ H' = H.insert p eo ∧ eo.hdr = lkMkMpzHdr ∧
        eo.pay.children = [] ∧ LkObjCsSzWf eo ∧
        (∀ a s d ls c, eo.pay = .mpz a s d ls c →
          ls.length = limbLenNat resVal ∧ ls.length ≤ lkMaxMpzLimbs))) ∧
  (p ≠ 0#64 → LiveNatIn H' p resVal ∧ (H p = none ∨ isTaggedScalar p = true))

/-- Any `LkFreshMpzStep` whose mathematical result exceeds `lkMaxMpzLimbs` limbs MUST return
`p = 0#64` (OOM) with `H' = H`! -/
theorem lkFreshMpzStep_overflow_zero {H H' : LkHeapMap} {p : BitVec 64} {resVal : Nat}
    (hwf : LkHeapWf H) (hstep : LkFreshMpzStep H H' p resVal)
    (hov : lkMaxMpzLimbs < limbLenNat resVal) :
    p = 0#64 ∧ H' = H := by
  have hgtSmall : lkMaxSmallNat < resVal := by
    by_cases hsm : resVal ≤ lkMaxSmallNat
    · exfalso
      have h1 : limbLenNat resVal ≤ 1 := by
        unfold limbLenNat; by_cases hz : resVal = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          have hlog : resVal.log2 < 64 :=
            (Nat.log2_lt hz).mpr (by unfold lkMaxSmallNat at hsm; omega)
          omega
      unfold lkMaxMpzLimbs at hov; omega
    · omega
  rcases hstep with ⟨rfl | ⟨hp0, _, eo, _, rfl, _, _, _, hmpzLen⟩, hpLive⟩
  · refine ⟨Classical.byContradiction fun hp0 => ?_, rfl⟩
    obtain ⟨hpN, hFrSc⟩ := hpLive hp0
    rcases hpN with (⟨hle, _⟩ | ⟨_, eo, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · omega
    · rcases hFrSc with hnone | hsc
      · rw [hnone] at ho; cases ho
      · rw [(hwf p eo ho).2] at hsc; cases hsc
    · cases hp
  · exfalso
    obtain ⟨hpN, _⟩ := hpLive hp0
    rcases hpN with (⟨hle, _⟩ | ⟨_, eo', ma, ms, md, ls, lc, ho', _, hpay', _⟩) |
        ⟨_, _, _, _, hp, _⟩
    · omega
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
      have hlen := hmpzLen ma ms md ls lc hpay'
      omega
    · cases hp

/-- Exact small-`Nat` result extraction from non-OOM `LkNatOut` (`resVal ≤ lkMaxSmallNat →
p = lkBox (BitVec.ofNat 64 resVal)` unconditionally!). -/
theorem lkNatOut_small_eq {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F : Mem 64 → Prop} {m' : Mem 64}
    (hsm : resVal ≤ lkMaxSmallNat) (hout : LkNatOut rt regs live rm resVal p F m') :
    p = lkBox (BitVec.ofNat 64 resVal) := by
  unfold LkNatOut at hout; rw [ite_eq_left hsm] at hout; exact hout.1

end

/-! ## 3. Private MultiHeap, `LkHeapObjsMem`, & View Extraction Helpers -/

private theorem slabStride_le_2048_an (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; repeat (split <;> try omega)

private theorem heapState_liveAt_cap_le_an {st : HeapState} {p : BitVec 64} {c : Nat}
    (hlive : st.liveAt p = some c) : c ≤ 2 ^ 64 := by
  unfold HeapState.liveAt at hlive; split at hlive
  · cases hpm : st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => simp [hpm] at hlive
    | some pm =>
      simp only [hpm] at hlive; split at hlive
      · simp only [Option.some.injEq] at hlive; subst hlive
        have := pm.run_pages.isLt; unfold pageSize; omega
      · split at hlive
        · split at hlive
          · simp only [Option.some.injEq] at hlive; subst hlive
            have := slabStride_le_2048_an pm.sc_or_ord.toNat; omega
          · simp at hlive
        · simp at hlive
  · simp at hlive

private theorem multiHeapInv_live_cap_le_an {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv mh regs live m) (hlive : live p = some c) : c ≤ 2 ^ 64 := by
  obtain ⟨st, _, rfl, hliveEq, hmM⟩ := hm; rw [← hliveEq] at hlive; unfold mheapMem at hmM
  rcases sep_iff.mp hmM with ⟨_, mr, _, _, _, hmr⟩
  have hgo : ∀ rs mr, multiLive rs p = some c → regionsMem rs mr → c ≤ 2 ^ 64 := by
    intro rs; induction rs with
    | nil => intro _ h _; simp [multiLive, AllocMap.empty] at h
    | cons r rs ih =>
      intro mr h hrm; simp only [multiLive] at h
      rcases sep_iff.mp hrm with ⟨_, m2, _, _, hAlloc, hRest⟩
      cases hrl : r.live p with
      | some c' =>
        rw [hrl, Option.some.injEq] at h; subst h
        obtain ⟨_, _, hliveAt, _⟩ := hAlloc
        exact heapState_liveAt_cap_le_an (hliveAt.symm ▸ hrl)
      | none => rw [hrl] at h; exact ih m2 h hRest
  exact hgo st.regs mr hlive hmr

private theorem isTaggedScalar_lkBox_an (n : Nat) :
    isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
  unfold isTaggedScalar lkBox
  have h0 : ((BitVec.ofNat 64 n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
    omega
  rw [BitVec.and_or_distrib_right, h0]; decide

private theorem lkHeapObjsMem_extract_one_an {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o) :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → (lkHeapObjsMem H addrs ⋆ F) m →
      ∃ R, (o.atPtr p ⋆ R) m ∧ ∀ m', (o.atPtr p ⋆ R) m' → (lkHeapObjsMem H addrs ⋆ F) m'
  | [], _, _, _, hm, _ => by cases hm
  | a :: tl, F, m, hnd, hmem, hm => by
    rcases List.nodup_cons.mp hnd with ⟨_, hndTl⟩
    unfold lkHeapObjsMem at hm ⊢
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [ho] at hm ⊢
      exact ⟨lkHeapObjsMem H tl ⋆ F, by fperm hm, fun m' hm' => by fperm hm'⟩
    · cases ha : H a with
      | none =>
        rw [ha] at hm; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
        obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
      | some oa =>
        rw [ha] at hm
        obtain ⟨R, hR, hBack⟩ :=
          lkHeapObjsMem_extract_one_an ho (F := oa.atPtr a ⋆ F) hndTl htl (by fperm hm)
        exact ⟨R, hR, fun m' hm' => by dsimp only; have h1 := hBack m' hm'; fperm h1⟩

private theorem lkHeapObjsMem_extract_two_an {H : LkHeapMap} {p q : BitVec 64} {op oq : LkHeapObj}
    (hpq : p ≠ q) (hp : H p = some op) (hq : H q = some oq) :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → q ∈ addrs → (lkHeapObjsMem H addrs ⋆ F) m →
      ∃ R, (op.atPtr p ⋆ oq.atPtr q ⋆ R) m ∧
        ∀ m', (op.atPtr p ⋆ oq.atPtr q ⋆ R) m' → (lkHeapObjsMem H addrs ⋆ F) m'
  | [], _, _, _, hm, _, _ => by cases hm
  | a :: tl, F, m, hnd, hmp, hmq, hm => by
    rcases List.nodup_cons.mp hnd with ⟨_, hndTl⟩
    unfold lkHeapObjsMem at hm ⊢
    rcases List.mem_cons.mp hmp with rfl | hptl
    · have hqtl : q ∈ tl := (List.mem_cons.mp hmq).resolve_left (Ne.symm hpq)
      rw [hp] at hm ⊢
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm :
        (op.atPtr p ⋆ (lkHeapObjsMem H tl ⋆ F)) m)
      obtain ⟨R, hR, hBack⟩ := lkHeapObjsMem_extract_one_an hq hndTl hqtl hm2
      refine ⟨R, by have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR⟩; fperm h0, fun m' hm' => ?_⟩
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (by fperm hm' :
        (op.atPtr p ⋆ (oq.atPtr q ⋆ R)) m')
      have h0 := sep_iff.mpr ⟨ma, mb, hua, hda, hma, hBack mb hmb⟩; fperm h0
    · rcases List.mem_cons.mp hmq with rfl | hqtl
      · rw [hq] at hm ⊢
        obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm :
          (oq.atPtr q ⋆ (lkHeapObjsMem H tl ⋆ F)) m)
        obtain ⟨R, hR, hBack⟩ := lkHeapObjsMem_extract_one_an hp hndTl hptl hm2
        refine ⟨R, by have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR⟩; fperm h0, fun m' hm' => ?_⟩
        obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (by fperm hm' :
          (oq.atPtr q ⋆ (op.atPtr p ⋆ R)) m')
        have h0 := sep_iff.mpr ⟨ma, mb, hua, hda, hma, hBack mb hmb⟩; fperm h0
      · cases ha : H a with
        | none =>
          rw [ha] at hm; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
          obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
        | some oa =>
          rw [ha] at hm
          obtain ⟨R, hR, hBack⟩ :=
            lkHeapObjsMem_extract_two_an hpq hp hq (F := oa.atPtr a ⋆ F) hndTl hptl hqtl
              (by fperm hm)
          exact ⟨R, hR, fun m' hm' => by have h1 := hBack m' hm'; fperm h1⟩

private theorem lkNatOut_pack_twoZoneExt_core {rt p : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {addrs dsRest : List (BitVec 64)}
    {dsCapBytes resVal : Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hextra : ∀ q c, ext q = some c → live q = some c)
    (hobjWf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
      q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
       ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hResLimbs : p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs)
    (hout : LkNatOut rt regs live rm resVal p
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m') :
    ∃ H' : LkHeapMap,
      LkFreshMpzStep H H' p resVal ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' := by
  have hPackSame : ∀ (regs' : List RegionEntry) (m1 : Mem 64),
      (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F) m1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 := by
    intro regs' m1 hm1
    have hcore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m1 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
        ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆
         (LkPersistMem LkPersistMap.empty ⋆ F)) m1)
      refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
      exact ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil,
        (fun _ => Or.inr rfl), hdom, (fun _ => by simp [LkHeapMap.empty]),
        hdelLen, hdelLe, Nat.zero_le _, (by simpa using hliveObjs), hcap0,
        (fun hp => by simpa using hcapPos hp), hextra,
        (fun q o hqo => by rcases hqo with h1 | h2; exact hobjWf q o h1; cases h2),
        (fun q => by
          rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
          constructor
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
            · cases hr), hA⟩
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  unfold LkNatOut at hout
  by_cases hsm : resVal ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at hout; rcases hout with ⟨rfl, regs', _, hm1⟩
    exact ⟨H,
      ⟨Or.inl rfl, fun _ => ⟨Or.inl (Or.inl ⟨hsm, rfl⟩), Or.inr (isTaggedScalar_lkBox_an _)⟩⟩,
      hPackSame regs' m' (by fperm hm1)⟩
  · rw [ite_eq_right hsm] at hout
    rcases hout with ⟨rfl, regs', _, hm1⟩ |
        ⟨regs', lp, limbs, lcap, zcap, _, hp0, hpNs, hpAl, hlp0, hlpNeP, hlpAl,
         hlimLen, hlimPos, hlimTop, hlimVal, hlcapGe, hzcapGe, hlpNone, hpNone, hm1⟩
    · exact ⟨H, ⟨Or.inl rfl, fun h => absurd rfl h⟩, hPackSame regs' m' (by fperm hm1)⟩
    · have hlenLe : limbs.length ≤ lkMaxMpzLimbs := hlimLen ▸ hResLimbs hp0
      have hpNotA : p ∉ addrs := fun hmem => by
        have ⟨c, hc⟩ := (hliveDom p).mpr (Or.inl hmem); rw [hpNone] at hc; cases hc
      have hHpNone : H p = none := by
        cases hq : H p with
        | none => rfl
        | some o => exact absurd ((hdom p).mp ⟨o, hq⟩) hpNotA
      let eo : LkHeapObj :=
        { hdr := lkMkMpzHdr, cap := zcap
          pay := .mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap }
      have hwfP : eo.pay.Wf eo.hdr zcap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        have hzcapLe : zcap ≤ 2 ^ 64 := by
          obtain ⟨_, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm1 :
            (MultiHeapInv rt regs'
              (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆ _) m')
          exact multiHeapInv_live_cap_le_an hM (AllocMap.insert_self _ _ _)
        have hlcapLe : lcap ≤ 2 ^ 64 := by
          obtain ⟨_, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm1 :
            (MultiHeapInv rt regs'
              (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆ _) m')
          have hl : (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) lp = some lcap := by
            rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]
          exact multiHeapInv_live_cap_le_an hM hl
        refine ⟨rfl, hzcapGe, hzcapLe, (fun h => absurd h hlp0),
          fun _ => ⟨?_, ?_, hlcapGe, hlcapLe⟩⟩
        · have hlt31 : limbs.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hlenLe; omega
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [ite_eq_left (by omega)]; exact Int.natAbs_natCast _
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenLe; omega)]
          exact Nat.le_refl _
      have haddrsLt : addrs.length + 1 < 2 ^ 64 := by
        have hndA : (p :: lp :: addrs).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩⟩
          · rcases List.mem_cons.mp hm with h | h
            · exact hlpNeP h.symm
            · exact hpNotA h
          · have ⟨c, hc⟩ := (hliveDom lp).mpr (Or.inl hm); rw [hlpNone] at hc; cases hc
        have hlt2 := nodup_bv64_nonzero_len_lt hndA fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hp0
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact hlp0
            · obtain ⟨ox, hox⟩ := (hdom x).mpr hx2; exact (hobjWf x ox hox).1
        simp only [List.length_cons] at hlt2; omega
      let rm' : LkRtMeta :=
        { rm with
            liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
            liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat }
      have hrmObjs : rm'.liveObjs = (p :: addrs).length := by
        dsimp only [rm']; rw [hliveObjs, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), List.length_cons]
      have hcongr := lkHeapObjsMem_congr addrs fun q hq => by
        have hne : q ≠ p := fun h => hpNotA (h ▸ hq)
        exact (lkHeapMap_insert_ne H hne eo).symm
      have hcore : (LkZoneCoreInv rt (H.insert p eo) [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
        have hdsEq : lkDelStackMem rm' [] dsRest dsCapBytes =
            lkDelStackMem rm [] dsRest dsCapBytes := rfl
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by
          dsimp only [rm', eo]; rw [hdsEq]; fperm hm1 :
          ((MultiHeapInv rt regs' (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem rm' [] dsRest dsCapBytes ⋆
            (eo.atPtr p ⋆ lkHeapObjsMem H addrs) ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
           (LkPersistMem LkPersistMap.empty ⋆ F)) m')
        refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
        refine ⟨regs', AllocMap.insert (AllocMap.insert live lp lcap) p zcap, rm',
          p :: addrs, dsRest, dsCapBytes,
          List.nodup_cons.mpr ⟨hpNotA, hnd⟩, List.Pairwise.nil, (fun _ => Or.inr rfl),
          (fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqp, hdom q]),
          (fun _ => by simp [LkHeapMap.empty]),
          hdelLen, hdelLe, Nat.zero_le _, (by simpa using hrmObjs), hcap0,
          (fun hpos => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hpos
            have hneP : rm.delStack ≠ p := fun h => by rw [h, hpNone] at h2; cases h2
            have hneL : rm.delStack ≠ lp := fun h => by rw [h, hlpNone] at h2; cases h2
            exact ⟨h1, by rw [AllocMap.insert_ne _ hneP, AllocMap.insert_ne _ hneL]; exact h2,
              h3, h4, by simpa using h5⟩),
          (fun q c hqc => by
            have hl := hextra q c hqc
            have hneP : q ≠ p := fun h => by rw [h, hpNone] at hl; cases hl
            have hneL : q ≠ lp := fun h => by rw [h, hlpNone] at hl; cases hl
            rw [AllocMap.insert_ne _ hneP, AllocMap.insert_ne _ hneL]; exact hl),
          (fun q o hqo => by
            rcases hqo with h1 | h2
            · by_cases hqp : q = p
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                subst h1
                refine ⟨hp0, hpNs, hpAl, by dsimp only [eo, lkMkMpzHdr]; decide,
                  AllocMap.insert_self _ _ _, hwfP, fun d l hdl => ?_⟩
                dsimp only [eo, LkObjPayload.mpzBuf?] at hdl
                rw [ite_eq_right hlp0] at hdl
                injection hdl with hdl'; injection hdl' with hdEq hlEq
                subst hdEq; subst hlEq
                exact ⟨hlp0, hlpNeP, by rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]⟩
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at h1
                have hw := hobjWf q o h1
                have hneL : q ≠ lp := fun h => by rw [h, hlpNone] at hw; cases hw.2.2.2.2.1
                refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                  by rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hneL]; exact hw.2.2.2.2.1,
                  hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
                have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
                have hdP : d ≠ p := fun h => by rw [h, hpNone] at hl; cases hl
                have hdL : d ≠ lp := fun h => by rw [h, hlpNone] at hl; cases hl
                exact ⟨a, b, by rw [AllocMap.insert_ne _ hdP, AllocMap.insert_ne _ hdL]; exact hl⟩
            · cases h2),
          (fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqp]
              by_cases hql : q = lp
              · subst hql
                simp only [AllocMap.insert_self, Option.some.injEq, exists_eq', true_iff]
                right; right; right; right
                exact ⟨p, eo, lcap, Or.inl (by simp [LkHeapMap.insert]),
                  by dsimp only [eo, LkObjPayload.mpzBuf?]; rw [ite_eq_right hlp0]⟩
              · rw [AllocMap.insert_ne _ hql, hliveDom q]
                simp only [List.mem_cons, hqp, false_or, List.not_mem_nil]
                constructor
                · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (Or.inl h3))
                  · have hrne : r ≠ p := fun h => by rw [h, hHpNone] at hr; cases hr
                    exact Or.inr (Or.inr (Or.inr
                      ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrne]; exact hr), hm⟩))
                · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (Or.inl h3))
                  · by_cases hrp : r = p
                    · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hr
                      subst hr; dsimp only [eo, LkObjPayload.mpzBuf?] at hm
                      rw [ite_eq_right hlp0] at hm
                      injection hm with hm'; injection hm' with hqEq _
                      exact absurd hqEq.symm hql
                    · rw [lkHeapMap_insert_ne _ hrp] at hr
                      exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
                  · cases hr),
          by
            have hcons : lkHeapObjsMem (H.insert p eo) (p :: addrs) =
                (eo.atPtr p ⋆ lkHeapObjsMem H addrs) := by
              simp only [lkHeapObjsMem, lkHeapMap_insert_self, ← hcongr]
            rw [hcons]; exact hA⟩
      have hNat' : LiveNatIn (H.insert p eo) p resVal :=
        Or.inl (Or.inr ⟨Nat.lt_of_not_ge hsm, eo,
          BitVec.ofNat 32 limbs.length, BitVec.ofNat 32 limbs.length, lp, limbs, lcap,
          by simp [LkHeapMap.insert], by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide,
          rfl, hlp0,
          (by rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenLe; omega)]),
          hlimPos, hlimTop, hlimVal⟩)
      exact ⟨H.insert p eo,
        ⟨Or.inr ⟨hp0, hpNs, eo, hHpNone, rfl, rfl, rfl, (fun _ _ h => by cases h),
           fun a s d ls c hpay => by
             dsimp only [eo] at hpay; injection hpay with _ _ _ hls _; subst hls
             exact ⟨hlimLen, hlenLe⟩⟩,
         fun _ => ⟨hNat', Or.inl hHpNone⟩⟩,
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩⟩

private theorem lkNatOutOom_pack_twoZoneExt_core {rt p : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {addrs dsRest : List (BitVec 64)}
    {dsCapBytes resVal : Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hextra : ∀ q c, ext q = some c → live q = some c)
    (hobjWf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
      q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
       ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hResLimbs : p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs)
    (hout : LkNatOutOom rt regs live rm resVal p
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m') :
    ∃ H' : LkHeapMap,
      LkFreshMpzStep H H' p resVal ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' := by
  rcases hout with ⟨rfl, regs', _, hm1⟩ | hout'
  · have hcore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
        ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆
         (LkPersistMem LkPersistMap.empty ⋆ F)) m')
      refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
      exact ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil,
        (fun _ => Or.inr rfl), hdom, (fun _ => by simp [LkHeapMap.empty]),
        hdelLen, hdelLe, Nat.zero_le _, (by simpa using hliveObjs), hcap0,
        (fun hp => by simpa using hcapPos hp), hextra,
        (fun q o hqo => by rcases hqo with h1 | h2; exact hobjWf q o h1; cases h2),
        (fun q => by
          rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
          constructor
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
            · cases hr), hA⟩
    exact ⟨H, ⟨Or.inl rfl, fun h => absurd rfl h⟩,
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩⟩
  · exact lkNatOut_pack_twoZoneExt_core hnd hdom hdelLen hdelLe hliveObjs hcap0 hcapPos
      hextra hobjWf hliveDom hResLimbs hout'

private theorem lkNatView_extract_one_le {H : LkHeapMap} {a : BitVec 64} {aVal : Nat}
    {addrs : List (BitVec 64)} {G : Mem 64 → Prop} {m : Mem 64}
    (hwfH : LkHeapWf H) (hmpz : LkHeapMpzBoundLe H) (hnd : addrs.Nodup)
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (ha : LiveNatIn H a aVal) (hm : (lkHeapObjsMem H addrs ⋆ G) m) :
    ∃ (va : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R1 : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ (lkNatViewMem a va ⋆ R1) m ∧
      ∀ m', (lkNatViewMem a va ⋆ R1) m' → (lkHeapObjsMem H addrs ⋆ G) m' := by
  rcases ha with (⟨hle, rfl⟩ | ⟨hgt, eA, ma, ms, md, ls, lc, hoA, _, hpayA, hmd, hms, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · exact ⟨none, lkHeapObjsMem H addrs ⋆ G, ⟨⟨hle, rfl⟩, trivial⟩,
      by dsimp only [lkNatViewMem]; rw [emp_sep]; exact hm,
      fun m' hm' => by dsimp only [lkNatViewMem] at hm'; rwa [emp_sep] at hm'⟩
  · obtain ⟨Ro, hRo, hBack⟩ := lkHeapObjsMem_extract_one_an hoA hnd ((hdom a).mp ⟨eA, hoA⟩) hm
    have hlimB := hmpz a eA ma ms md ls lc hoA hpayA
    let Ra : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) ma ⋆
      region (a + 24#64) (eA.cap - 24) ⋆
      region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ Ro
    unfold LkHeapObj.atPtr at hRo; rw [hpayA] at hRo
    dsimp only [LkObjPayload.atPtr] at hRo; rw [ite_eq_right hmd] at hRo
    refine ⟨some (ms, md, ls), Ra,
      ⟨⟨hgt, (hwfH a eA hoA).2, hmd, hms, hpos, htop, hval⟩, hlimB⟩,
      by dsimp only [lkNatViewMem, Ra]; fperm hRo,
      fun m' hm' => hBack m' ?_⟩
    unfold LkHeapObj.atPtr; rw [hpayA]; dsimp only [LkObjPayload.atPtr]; rw [ite_eq_right hmd]
    dsimp only [lkNatViewMem, Ra] at hm'; fperm hm'
  · cases hp

private theorem lkNatView_extract_pair_le {H : LkHeapMap} {a b : BitVec 64} {aVal bVal : Nat}
    {addrs : List (BitVec 64)} {G : Mem 64 → Prop} {m : Mem 64}
    (hwfH : LkHeapWf H) (hmpz : LkHeapMpzBoundLe H) (hnd : addrs.Nodup)
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal) (hm : (lkHeapObjsMem H addrs ⋆ G) m) :
    ∃ (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R1 : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (lkNatPairViewMem a b va vb ⋆ R1) m ∧
      ∀ m', (lkNatPairViewMem a b va vb ⋆ R1) m' → (lkHeapObjsMem H addrs ⋆ G) m' := by
  by_cases hab : a = b
  · subst hab
    have hEqVal : aVal = bVal := by
      have haD : LkNatDenotes H a aVal := ha.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
      have hbD : LkNatDenotes H a bVal := hb.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
      exact lkNatDenotes_functional (fun p e hp => (hwfH p e hp).2) haD hbD
    subst hEqVal
    obtain ⟨va, R1, hwfA, hm1, hBack1⟩ := lkNatView_extract_one_le hwfH hmpz hnd hdom ha hm
    refine ⟨va, va, R1, hwfA, hwfA,
      sep_mono (P := lkNatViewMem a va) (P' := lkNatPairViewMem a a va va)
        (fun _ h => Or.inl ⟨rfl, rfl, h⟩) hm1, fun m' hm' => ?_⟩
    rcases sep_or_l.mp hm' with hAl | hDj
    · rw [sep_pure_l, sep_pure_l] at hAl; exact hBack1 m' hAl.2.2
    · cases va with
      | none =>
        dsimp only [lkNatViewMem] at hDj; rw [emp_sep, emp_sep] at hDj
        exact hBack1 m' (by dsimp only [lkNatViewMem]; rw [emp_sep]; exact hDj)
      | some t =>
        exfalso; dsimp only [lkNatViewMem] at hDj
        exact sep_disjoint_mem_ne (by fperm hDj :
          (cell64 (a + 16#64) t.2.1 ⋆ (cell64 (a + 16#64) t.2.1 ⋆
            (cell (t := i32) (a + 12#64) t.1 ⋆ cell (t := i32) (a + 12#64) t.1 ⋆
             array64 t.2.1 t.2.2 ⋆ array64 t.2.1 t.2.2 ⋆ R1))) m')
          (fun _ => cell64_mem_base)
          (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)) rfl
  · have ha0 := ha
    rcases ha with (⟨hleA, rfl⟩ | ⟨hgtA, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA, hmdA, hmsA,
        hposA, htopA, hvalA⟩) | ⟨_, _, _, _, hp, _⟩
    · obtain ⟨vb, R1, hwfB, hm1, hBack1⟩ := lkNatView_extract_one_le hwfH hmpz hnd hdom hb hm
      refine ⟨none, vb, R1, ⟨⟨hleA, rfl⟩, trivial⟩, hwfB,
        sep_mono (P := lkNatViewMem b vb) (P' := lkNatPairViewMem _ b none vb)
          (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [emp_sep]; exact h)) hm1,
        fun m' hm' => ?_⟩
      rcases sep_or_l.mp hm' with hAl | hDj
      · rw [sep_pure_l] at hAl; exact absurd hAl.1 hab
      · dsimp only [lkNatViewMem] at hDj; rw [emp_sep] at hDj; exact hBack1 m' hDj
    · rcases hb with (⟨hleB, rfl⟩ | ⟨hgtB, eB, maB, msB, mdB, lsB, lcB, hoB, _, hpayB, hmdB, hmsB,
          hposB, htopB, hvalB⟩) | ⟨_, _, _, _, hp, _⟩
      · obtain ⟨va, R1, hwfA, hm1, hBack1⟩ := lkNatView_extract_one_le hwfH hmpz hnd hdom ha0 hm
        refine ⟨va, none, R1, hwfA, ⟨⟨hleB, rfl⟩, trivial⟩,
          sep_mono (P := lkNatViewMem a va) (P' := lkNatPairViewMem a _ va none)
            (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h)) hm1,
          fun m' hm' => ?_⟩
        rcases sep_or_l.mp hm' with hAl | hDj
        · rw [sep_pure_l] at hAl; exact absurd hAl.1 hab
        · dsimp only [lkNatViewMem] at hDj; rw [sep_emp] at hDj; exact hBack1 m' hDj
      · obtain ⟨Ro, hRo, hBack⟩ := lkHeapObjsMem_extract_two_an hab hoA hoB hnd
          ((hdom a).mp ⟨eA, hoA⟩) ((hdom b).mp ⟨eB, hoB⟩) hm
        have hlimA := hmpz a eA maA msA mdA lsA lcA hoA hpayA
        have hlimB := hmpz b eB maB msB mdB lsB lcB hoB hpayB
        let Rab : Mem 64 → Prop :=
          LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
          region (a + 24#64) (eA.cap - 24) ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
          LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
          region (b + 24#64) (eB.cap - 24) ⋆
          region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ Ro
        unfold LkHeapObj.atPtr at hRo; rw [hpayA, hpayB] at hRo
        dsimp only [LkObjPayload.atPtr] at hRo; rw [ite_eq_right hmdA, ite_eq_right hmdB] at hRo
        refine ⟨some (msA, mdA, lsA), some (msB, mdB, lsB), Rab,
          ⟨⟨hgtA, (hwfH a eA hoA).2, hmdA, hmsA, hposA, htopA, hvalA⟩, hlimA⟩,
          ⟨⟨hgtB, (hwfH b eB hoB).2, hmdB, hmsB, hposB, htopB, hvalB⟩, hlimB⟩,
          sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆
              lkNatViewMem b (some (msB, mdB, lsB)))
            (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)))
            (fun _ h => Or.inr h) (by dsimp only [lkNatViewMem, Rab]; fperm hRo),
          fun m' hm' => ?_⟩
        rcases sep_or_l.mp hm' with hAl | hDj
        · rw [sep_pure_l] at hAl; exact absurd hAl.1 hab
        · refine hBack m' ?_
          unfold LkHeapObj.atPtr; rw [hpayA, hpayB]
          dsimp only [LkObjPayload.atPtr]; rw [ite_eq_right hmdA, ite_eq_right hmdB]
          dsimp only [lkNatViewMem, Rab] at hDj; fperm hDj
      · cases hp
    · cases hp

public section

/-! ## 4. Universal `LkTwoZoneExtInv` Nat/Pair Unpackers & `LkAlgHeapInv` Transitions -/

/-- Read-only extraction of `LkNatPairMem a b aVal bVal` (supporting BOTH aliased `a = b` and
disjoint `a ≠ b`) out of `LkTwoZoneExtInv` for `lk_nat_beq` and `lk_nat_ble`. -/
theorem lkTwoZoneExt_liveNatPair_readOnly {rt a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ R, (LkNatPairMem a b aVal bVal ⋆ R) m := by
  have hwfH := lkTwoZoneExt_heapWf hm
  obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  by_cases hab : a = b
  · subst hab
    have hEqVal : aVal = bVal := by
      have haD : LkNatDenotes H a aVal := ha.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
      have hbD : LkNatDenotes H a bVal := hb.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
      exact lkNatDenotes_functional (fun p e hp => (hwfH p e hp).2) haD hbD
    subst hEqVal
    rcases ha with (⟨hleA, rfl⟩ | ⟨hgtA, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA, hmdA, hmsA,
        hposA, htopA, hvalA⟩) | ⟨_, _, _, _, hp, _⟩
    · have haEmp : LkNatMem (lkBox (BitVec.ofNat 64 aVal)) aVal = emp := by
        funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hleA]; simp)
      exact ⟨Eq m, sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (by rw [haEmp, emp_sep])⟩
    · obtain ⟨Ro, hRo, _⟩ := lkHeapObjsMem_extract_one_an hoA hnd ((hdom a).mp ⟨eA, hoA⟩) hObjs
      have hlimA := hmpz a eA maA msA mdA lsA lcA hoA hpayA
      refine ⟨Ro, sep_mono (fun mx hx => Or.inl ⟨rfl, rfl, ?_⟩) hRo⟩
      unfold LkNatMem; rw [ite_eq_right (by omega)]
      exact ⟨eA, maA, msA, mdA, lsA, lcA, (hwfH a eA hoA).2, hpayA, hwfO a eA hoA, hmdA, hmsA,
        hlimA, hposA, htopA, hvalA, hx⟩
    · cases hp
  · rcases ha with (⟨hleA, rfl⟩ | ⟨hgtA, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA, hmdA, hmsA,
        hposA, htopA, hvalA⟩) | ⟨_, _, _, _, hp, _⟩
    · have haEmp : LkNatMem (lkBox (BitVec.ofNat 64 aVal)) aVal = emp := by
        funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hleA]; simp)
      rcases hb with (⟨hleB, rfl⟩ | ⟨hgtB, eB, maB, msB, mdB, lsB, lcB, hoB, _, hpayB, hmdB, hmsB,
          hposB, htopB, hvalB⟩) | ⟨_, _, _, _, hp, _⟩
      · have hbEmp : LkNatMem (lkBox (BitVec.ofNat 64 bVal)) bVal = emp := by
          funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hleB]; simp)
        exact ⟨Eq m, sep_mono (fun _ h => Or.inr h) (by rw [haEmp, hbEmp, emp_sep, emp_sep])⟩
      · obtain ⟨Ro, hRo, _⟩ := lkHeapObjsMem_extract_one_an hoB hnd ((hdom b).mp ⟨eB, hoB⟩) hObjs
        have hlimB := hmpz b eB maB msB mdB lsB lcB hoB hpayB
        refine ⟨Ro, sep_mono (fun mx hx => Or.inr ?_) hRo⟩
        rw [haEmp, emp_sep]; unfold LkNatMem; rw [ite_eq_right (by omega)]
        exact ⟨eB, maB, msB, mdB, lsB, lcB, (hwfH b eB hoB).2, hpayB, hwfO b eB hoB, hmdB, hmsB,
          hlimB, hposB, htopB, hvalB, hx⟩
      · cases hp
    · rcases hb with (⟨hleB, rfl⟩ | ⟨hgtB, eB, maB, msB, mdB, lsB, lcB, hoB, _, hpayB, hmdB, hmsB,
          hposB, htopB, hvalB⟩) | ⟨_, _, _, _, hp, _⟩
      · have hbEmp : LkNatMem (lkBox (BitVec.ofNat 64 bVal)) bVal = emp := by
          funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hleB]; simp)
        obtain ⟨Ro, hRo, _⟩ := lkHeapObjsMem_extract_one_an hoA hnd ((hdom a).mp ⟨eA, hoA⟩) hObjs
        have hlimA := hmpz a eA maA msA mdA lsA lcA hoA hpayA
        refine ⟨Ro, sep_mono (fun mx hx => Or.inr ?_) hRo⟩
        rw [hbEmp, sep_emp]; unfold LkNatMem; rw [ite_eq_right (by omega)]
        exact ⟨eA, maA, msA, mdA, lsA, lcA, (hwfH a eA hoA).2, hpayA, hwfO a eA hoA, hmdA, hmsA,
          hlimA, hposA, htopA, hvalA, hx⟩
      · obtain ⟨Ro, hRo, _⟩ := lkHeapObjsMem_extract_two_an hab hoA hoB hnd
          ((hdom a).mp ⟨eA, hoA⟩) ((hdom b).mp ⟨eB, hoB⟩) hObjs
        have hlimA := hmpz a eA maA msA mdA lsA lcA hoA hpayA
        have hlimB := hmpz b eB maB msB mdB lsB lcB hoB hpayB
        refine ⟨Ro, sep_mono (P := eA.atPtr a ⋆ eB.atPtr b) (fun mx hx => Or.inr ?_) (by fperm hRo)⟩
        have h1 : (LkNatMem a aVal ⋆ eB.atPtr b) mx := sep_mono (fun m1 h1 => by
          unfold LkNatMem; rw [ite_eq_right (by omega)]
          exact ⟨eA, maA, msA, mdA, lsA, lcA, (hwfH a eA hoA).2, hpayA, hwfO a eA hoA, hmdA, hmsA,
            hlimA, hposA, htopA, hvalA, h1⟩) hx
        have h2 : (LkNatMem b bVal ⋆ LkNatMem a aVal) mx := sep_mono (fun m2 h2 => by
          unfold LkNatMem; rw [ite_eq_right (by omega)]
          exact ⟨eB, maB, msB, mdB, lsB, lcB, (hwfH b eB hoB).2, hpayB, hwfO b eB hoB, hmdB, hmsB,
            hlimB, hposB, htopB, hvalB, h2⟩) (by fperm h1 : (eB.atPtr b ⋆ LkNatMem a aVal) mx)
        fperm h2
      · cases hp
    · cases hp

/-- Read-only extraction of `lkNatPairViewMem a b va vb` (under inclusive `LkHeapMpzBoundLe H`,
supporting BOTH aliased `a = b` and disjoint `a ≠ b`) for view-level `lk_nat_beq` & `lk_nat_ble`. -/
theorem lkTwoZoneExt_liveNatPairView_readOnly_le {rt a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (lkNatPairViewMem a b va vb ⋆ R) m := by
  have hwfH := lkTwoZoneExt_heapWf hm
  obtain ⟨addrs, F0, hnd, hdom, _, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  obtain ⟨va, vb, R1, hwfA, hwfB, hm1, _⟩ :=
    lkNatView_extract_pair_le hwfH hmpz hnd hdom ha hb hObjs
  exact ⟨va, vb, R1, hwfA, hwfB, hm1⟩

/-- Exact unary `lkNatViewMem` unpacker + `LkNatOut` repacker over inclusive `LkHeapMpzBoundLe H`:
preserves every existing `LkHeapObj` in `H` verbatim! -/
theorem lkTwoZoneExt_liveNatView_unpack_le {rt a : BitVec 64} {aVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (va : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatViewMem a va ⋆ R) m ∧
      (∀ (resVal : Nat) (p : BitVec 64) (m' : Mem 64),
        (p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) →
        LkNatOutOom rt regs live rm resVal p (lkNatViewMem a va ⋆ R) m' →
        ∃ H' : LkHeapMap,
          LkFreshMpzStep H H' p resVal ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') := by
  have hwfH := lkTwoZoneExt_heapWf hm
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨mCore, mRest0, hu0, hd0, hCore, hRest0⟩ := sep_iff.mp (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  rcases hCore with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
    hdelLen, hdelLe, _, hliveObjs, hcap0, hcapPos, hextra, hobjWf, hliveDom, hmCore⟩
  have hliveObjs0 : rm.liveObjs = addrs.length := by simpa using hliveObjs
  have hcapPos0 : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap :=
    fun hp => by simpa using hcapPos hp
  have hobjWf0 : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
      q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap :=
    fun q o hq => hobjWf q o (Or.inl hq)
  have hliveDom0 : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
       ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)) := fun q => by
    rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
    constructor
    · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
      · cases hr
    · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
  let FrameTail : Mem 64 → Prop :=
    lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F
  have hmFull : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
      (lkHeapObjsMem H addrs ⋆ FrameTail)) m := by
    have h0 := sep_iff.mpr ⟨mCore, mRest0, hu0, hd0, hmCore, hRest0⟩
    dsimp only [FrameTail]; fperm h0
  obtain ⟨mA, mB, huAB, hdAB, hmA, hmB⟩ := sep_iff.mp hmFull
  obtain ⟨va, R1, hwfA, hm1B, hBack1⟩ := lkNatView_extract_one_le hwfH hmpz hnd hdom ha hmB
  refine ⟨regs, live, rm, va, R1, hwfA,
    by have h0 := sep_iff.mpr ⟨mA, mB, huAB, hdAB, hmA, hm1B⟩; fperm h0,
    fun resVal p m' hResLimbs hout => ?_⟩
  have hMono : ∀ m0, (lkNatViewMem a va ⋆ R1) m0 →
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m0 := fun m0 h0 => by
    have h1 := hBack1 m0 h0; dsimp only [FrameTail] at h1; fperm h1
  have hout' : LkNatOutOom rt regs live rm resVal p
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m' := by
    rcases hout with ⟨rfl, regs', hgeom', hm'⟩ | hout1
    · exact Or.inl ⟨rfl, regs', hgeom', by
        have h1 := sep_mono hMono (by fperm hm' : ((lkNatViewMem a va ⋆ R1) ⋆ _) m'); fperm h1⟩
    · right
      unfold LkNatOut at hout1 ⊢
      by_cases hsm : resVal ≤ lkMaxSmallNat
      · rw [ite_eq_left hsm] at hout1 ⊢
        rcases hout1 with ⟨rfl, regs', hgeom', hm'⟩
        exact ⟨rfl, regs', hgeom', by
          have h1 := sep_mono hMono (by fperm hm' : ((lkNatViewMem a va ⋆ R1) ⋆ _) m'); fperm h1⟩
      · rw [ite_eq_right hsm] at hout1 ⊢
        rcases hout1 with ⟨rfl, regs', hgeom', hm'⟩ |
            ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
             h13, h14, hm'⟩
        · exact Or.inl ⟨rfl, regs', hgeom', by
            have h1 := sep_mono hMono (by fperm hm' : ((lkNatViewMem a va ⋆ R1) ⋆ _) m'); fperm h1⟩
        · exact Or.inr ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            h12, h13, h14, by
              have h1 := sep_mono hMono (by fperm hm' : ((lkNatViewMem a va ⋆ R1) ⋆ _) m')
              fperm h1⟩
  exact lkNatOutOom_pack_twoZoneExt_core hnd hdom hdelLen hdelLe hliveObjs0 hcap0 hcapPos0
    hextra hobjWf0 hliveDom0 hResLimbs hout'

/-- Strict `< lkMaxMpzLimbs` specialization of `lkTwoZoneExt_liveNatView_unpack_le`. -/
theorem lkTwoZoneExt_liveNatView_unpack {rt a : BitVec 64} {aVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (va : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal va ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatViewMem a va ⋆ R) m ∧
      (∀ (resVal : Nat) (p : BitVec 64) (m' : Mem 64),
        (p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) →
        LkNatOutOom rt regs live rm resVal p (lkNatViewMem a va ⋆ R) m' →
        ∃ H' : LkHeapMap,
          LkFreshMpzStep H H' p resVal ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') := by
  obtain ⟨regs, live, rm, va, R, hwfA, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatView_unpack_le (fun p o a s d ls c hp hp' =>
      Nat.le_of_lt (hmpz p o a s d ls c hp hp')) ha hm
  have hwfA' : lkNatViewBoundWf a aVal va := by
    refine ⟨hwfA.1, ?_⟩
    cases va with
    | none => trivial
    | some t =>
      rcases t with ⟨ms, md, ls⟩
      rcases ha with (⟨hle, _⟩ | ⟨_, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA, _, _, hposA,
          htopA, hvalA⟩) | ⟨_, _, _, _, hp, _⟩
      · have := hwfA.1.1; omega
      · have h1 := limbLenNat_eq_of_nonzero_last hwfA.1.2.2.2.2.1 hwfA.1.2.2.2.2.2.1
        have h2 := limbLenNat_eq_of_nonzero_last hposA htopA
        rw [hwfA.1.2.2.2.2.2.2] at h1; rw [hvalA] at h2
        dsimp only; rw [h1, ← h2]; exact hmpz a eA maA msA mdA lsA lcA hoA hpayA
      · cases hp
  exact ⟨regs, live, rm, va, R, hwfA', hmU, hPack⟩

/-- Exact binary `lkNatPairViewMem` unpacker + `LkNatOutOom` repacker over inclusive
`LkHeapMpzBoundLe H`: supports BOTH aliased (`a = b`) and disjoint (`a ≠ b`) operands! -/
theorem lkTwoZoneExt_liveNatPairView_unpack_le {rt a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      (∀ (resVal : Nat) (p : BitVec 64) (m' : Mem 64),
        (p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) →
        LkNatOutOom rt regs live rm resVal p (lkNatPairViewMem a b va vb ⋆ R) m' →
        ∃ H' : LkHeapMap,
          LkFreshMpzStep H H' p resVal ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') := by
  have hwfH := lkTwoZoneExt_heapWf hm
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨mCore, mRest0, hu0, hd0, hCore, hRest0⟩ := sep_iff.mp (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  rcases hCore with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
    hdelLen, hdelLe, _, hliveObjs, hcap0, hcapPos, hextra, hobjWf, hliveDom, hmCore⟩
  have hliveObjs0 : rm.liveObjs = addrs.length := by simpa using hliveObjs
  have hcapPos0 : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap :=
    fun hp => by simpa using hcapPos hp
  have hobjWf0 : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
      q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap :=
    fun q o hq => hobjWf q o (Or.inl hq)
  have hliveDom0 : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
       ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)) := fun q => by
    rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
    constructor
    · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
      · cases hr
    · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
  let FrameTail : Mem 64 → Prop :=
    lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F
  have hmFull : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
      (lkHeapObjsMem H addrs ⋆ FrameTail)) m := by
    have h0 := sep_iff.mpr ⟨mCore, mRest0, hu0, hd0, hmCore, hRest0⟩
    dsimp only [FrameTail]; fperm h0
  obtain ⟨mA, mB, huAB, hdAB, hmA, hmB⟩ := sep_iff.mp hmFull
  obtain ⟨va, vb, R1, hwfA, hwfB, hm1B, hBack1⟩ :=
    lkNatView_extract_pair_le hwfH hmpz hnd hdom ha hb hmB
  refine ⟨regs, live, rm, va, vb, R1, hwfA, hwfB,
    by have h0 := sep_iff.mpr ⟨mA, mB, huAB, hdAB, hmA, hm1B⟩; fperm h0,
    fun resVal p m' hResLimbs hout => ?_⟩
  have hMono : ∀ m0, (lkNatPairViewMem a b va vb ⋆ R1) m0 →
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m0 := fun m0 h0 => by
    have h1 := hBack1 m0 h0; dsimp only [FrameTail] at h1; fperm h1
  have hout' : LkNatOutOom rt regs live rm resVal p
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m' := by
    rcases hout with ⟨rfl, regs', hgeom', hm'⟩ | hout1
    · exact Or.inl ⟨rfl, regs', hgeom', by
        have h1 := sep_mono hMono (by fperm hm' : ((lkNatPairViewMem a b va vb ⋆ R1) ⋆ _) m')
        fperm h1⟩
    · right
      unfold LkNatOut at hout1 ⊢
      by_cases hsm : resVal ≤ lkMaxSmallNat
      · rw [ite_eq_left hsm] at hout1 ⊢
        rcases hout1 with ⟨rfl, regs', hgeom', hm'⟩
        exact ⟨rfl, regs', hgeom', by
          have h1 := sep_mono hMono (by fperm hm' : ((lkNatPairViewMem a b va vb ⋆ R1) ⋆ _) m')
          fperm h1⟩
      · rw [ite_eq_right hsm] at hout1 ⊢
        rcases hout1 with ⟨rfl, regs', hgeom', hm'⟩ |
            ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
             h13, h14, hm'⟩
        · exact Or.inl ⟨rfl, regs', hgeom', by
            have h1 := sep_mono hMono (by fperm hm' : ((lkNatPairViewMem a b va vb ⋆ R1) ⋆ _) m')
            fperm h1⟩
        · exact Or.inr ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            h12, h13, h14, by
              have h1 := sep_mono hMono (by fperm hm' : ((lkNatPairViewMem a b va vb ⋆ R1) ⋆ _) m')
              fperm h1⟩
  exact lkNatOutOom_pack_twoZoneExt_core hnd hdom hdelLen hdelLe hliveObjs0 hcap0 hcapPos0
    hextra hobjWf0 hliveDom0 hResLimbs hout'

/-- Strict `< lkMaxMpzLimbs` specialization of `lkTwoZoneExt_liveNatPairView_unpack_le`. -/
theorem lkTwoZoneExt_liveNatPairView_unpack {rt a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBoundWf H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundWf a aVal va ∧ lkNatViewBoundWf b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      (∀ (resVal : Nat) (p : BitVec 64) (m' : Mem 64),
        (p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) →
        LkNatOutOom rt regs live rm resVal p (lkNatPairViewMem a b va vb ⋆ R) m' →
        ∃ H' : LkHeapMap,
          LkFreshMpzStep H H' p resVal ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') := by
  obtain ⟨regs, live, rm, va, vb, R, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le (fun p o a s d ls c hp hp' =>
      Nat.le_of_lt (hmpz p o a s d ls c hp hp')) ha hb hm
  have mkStrict : ∀ {x : BitVec 64} {xVal : Nat} {vx},
      LiveNatIn H x xVal → lkNatViewBoundLe x xVal vx → lkNatViewBoundWf x xVal vx :=
    fun {x xVal vx} hx hwf => by
      refine ⟨hwf.1, ?_⟩
      cases vx with
      | none => trivial
      | some t =>
        rcases t with ⟨ms, md, ls⟩
        rcases hx with (⟨hle, _⟩ | ⟨_, eX, maX, msX, mdX, lsX, lcX, hoX, _, hpayX, _, _, hposX,
            htopX, hvalX⟩) | ⟨_, _, _, _, hp, _⟩
        · have := hwf.1.1; omega
        · have h1 := limbLenNat_eq_of_nonzero_last hwf.1.2.2.2.2.1 hwf.1.2.2.2.2.2.1
          have h2 := limbLenNat_eq_of_nonzero_last hposX htopX
          rw [hwf.1.2.2.2.2.2.2] at h1; rw [hvalX] at h2
          dsimp only; rw [h1, ← h2]; exact hmpz x eX maX msX mdX lsX lcX hoX hpayX
        · cases hp
  exact ⟨regs, live, rm, va, vb, R, mkStrict ha hwfA, mkStrict hb hwfB, hmU, hPack⟩

/-- Unconditional inductive `LkAlgHeapInvLe` preservation across any `LkFreshMpzStep` (ZERO
limb-length precondition on BOTH input and output!), plus strict `LkAlgHeapInv` whenever
`LkHeapMpzBoundWf H` and `limbLenNat resVal ≠ lkMaxMpzLimbs` (covers BOTH `<` and `>` overflow!).
-/
theorem lkAlgHeapInvLe_of_freshMpzStep {M : Nat} {H H' : LkHeapMap} {R : BitVec 64 → Nat}
    {p : BitVec 64} {resVal : Nat}
    (hinv : LkAlgHeapInvLe M H R) (hstep : LkFreshMpzStep H H' p resVal) :
    H ⊆_heap H' ∧
    LkAlgHeapInvLe M H' (if p = 0#64 then R else rcAdd1 R p) ∧
    (LkHeapMpzBoundWf H → limbLenNat resVal ≠ lkMaxMpzLimbs →
      LkAlgHeapInv M H' (if p = 0#64 then R else rcAdd1 R p)) := by
  obtain ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, hrcH, hRliveH⟩ := hinv
  rcases hstep with ⟨hEq | ⟨hp0, hpNs, eoP, hHnone, rfl, hhdrP, hchP, hcsP, hmpzLenP⟩, hpLive⟩
  · subst H'
    have hrc' : LkRcInv H (if p = 0#64 then R else rcAdd1 R p) := by
      by_cases h0 : p = 0#64
      · rw [ite_eq_left h0]; exact hrcH
      · rw [ite_eq_right h0]
        obtain ⟨hpN, hFrSc⟩ := hpLive h0
        have hsc : isTaggedScalar p = true := by
          rcases hFrSc with hnone | hsc
          · rcases hpN with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
            · exact isTaggedScalar_lkBox_an _
            · rw [hnone] at ho; cases ho
            · cases hp
          · exact hsc
        obtain ⟨addrs, hacc⟩ := hrcH
        refine ⟨addrs, hacc.1, hacc.2.1, fun q o hqo => ?_⟩
        have hqp : q ≠ p := fun h => by subst h; rw [(hwfH q o hqo).2] at hsc; cases hsc
        have hEqQ : rcAdd1 R p q = R q := by unfold rcAdd1; rw [ite_eq_right hqp, Nat.add_zero]
        rw [hEqQ]; exact hacc.2.2 q o hqo
    have hRlive' : ∀ q, rcSupp (if p = 0#64 then R else rcAdd1 R p) q → LkLiveObjAtH H q := by
      intro q hq; by_cases h0 : p = 0#64
      · rw [ite_eq_left h0] at hq; exact hRliveH q hq
      · rw [ite_eq_right h0] at hq
        by_cases hqp : q = p
        · subst hqp; exact liveNatIn_liveObjAt (hpLive h0).1
        · exact hRliveH q (by
            unfold rcSupp at hq ⊢; unfold rcAdd1 at hq
            rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hq)
    have hLe : LkAlgHeapInvLe M H (if p = 0#64 then R else rcAdd1 R p) :=
      ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, hrc', hRlive'⟩
    exact ⟨LkHeapLe.refl _, hLe, fun hb _ => hLe.to_strict hb⟩
  · rw [ite_eq_right hp0]
    have hle1 := lkHeapLe_of_alloc (obj := eoP) hHnone
    obtain ⟨hpN, _⟩ := hpLive hp0
    have hwf1 : LkHeapWf (H.insert p eoP) := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwfH q o hq
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eoP) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hnd1 : LkHeapNoDanglingH (H.insert p eoP) := fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; rw [hchP] at hc; cases hc
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hndH q o hq c hc)
    have hmd1 : ∀ q ex, LiveExprIn (H.insert p eoP) q ex →
        lkMDataDepth ex ≤ M ∧ LkExprEmptyMData ex := fun q ex hex => by
      have hleBack : LkHeapLeOn (LkLiveObjAtH H) (H.insert p eoP) H := fun r o hr h1 => by
        have hrp : r ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hr
        simp only [LkHeapMap.insert, hrp, ↓reduceIte] at h1; exact ⟨o, h1, rfl, rfl, rfl, rfl⟩
      have hclDom : HeapClosed (H.insert p eoP) (LkLiveObjAtH H) := by
        intro r c hr hedge
        have hrp : r ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hr
        rcases hr with rfl | hsc | ⟨or0, hor0⟩
        · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
          · exact absurd rfl hc'.1
          · exact absurd rfl ha'.1
        · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
          · rw [hc'.2.1] at hsc; cases hsc
          · rw [ha'.2.1] at hsc; cases hsc
        · have hcMem : c ∈ or0.pay.children := by
            rcases hedge with ⟨_, objs, sc, hc', hcm⟩ | ⟨elems, ha', hcm⟩
            · rcases hc' with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
              · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
              · cases hp'
            · rcases ha' with ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩
              · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
              · cases hp'
          exact hndH r or0 hor0 c hcMem
      by_cases hqp : q = p
      · subst hqp
        have htagMpz : eoP.hdr.tag.toNat = lkTagMpz := by rw [hhdrP]; decide
        have hnotE : ∀ t objs sc, t < 12 →
            LkTwoZoneCtor (H.insert q eoP) LkPersistMap.empty q t objs sc → False := by
          intro t _ _ ht ⟨_, _, h⟩
          rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
            rw [htagMpz] at htg; unfold lkTagMpz at htg; omega
          · cases hp'
        cases ex <;>
          first
          | (rcases hex with ⟨_, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
          | (rcases hex with ⟨_, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
          | (rcases hex with ⟨_, _, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
          | (rcases hex with ⟨_, _, _, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
      · obtain ⟨o1, ho1⟩ := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.2
        simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho1
        exact hmdH q ex (liveExprIn_mono_on hleBack hclDom (Or.inr (Or.inr ⟨o1, ho1⟩)) hex)
    have hmpzW1 : LkHeapMpzWf (H.insert p eoP) := fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rcases hpN with (⟨_, hbox⟩ | ⟨_, eo', ma', ms', md', ls', lc', ho', _, hpay',
            hmd', hms', hpos', htop', _⟩) | ⟨_, _, _, _, hp', _⟩
        · rw [hbox] at hpNs; rw [isTaggedScalar_lkBox_an] at hpNs; cases hpNs
        · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
          rw [hpay] at hpay'; injection hpay' with _ hs' hd' hls' _
          subst hs'; subst hd'; subst hls'; exact ⟨hmd', hms', hpos', htop'⟩
        · cases hp'
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzH q o a s d ls c hq hpay
    have hmpzLe1 : LkHeapMpzBoundLe (H.insert p eoP) := fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact (hmpzLenP a s d ls c hpay).2
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact hmpzLeH q o a s d ls c hq hpay
    have hcs1 : ∀ q o, (H.insert p eoP) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact hcsP
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcsH q o hq
    obtain ⟨addrs, hacc⟩ := hrcH
    have hRp0 : R p = 0 := by
      by_cases hz : R p = 0
      · exact hz
      · exfalso
        rcases hRliveH p (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, ho⟩
        · exact hp0 h0
        · rw [hpNs] at hsc; cases hsc
        · rw [hHnone] at ho; cases ho
    have hrc1 : LkRcInv (H.insert p eoP) (rcAdd1 R p) :=
      ⟨p :: addrs, lkRcAcc_alloc_leaf hacc hndH hp0 hpNs hHnone
        (by rw [hhdrP]; rfl) hRp0 (by rw [hchP]; intro _ h; cases h)⟩
    have hRlive1 : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eoP) q := fun q hq => by
      unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eoP, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRliveH q hq)
    have hLe : LkAlgHeapInvLe M (H.insert p eoP) (rcAdd1 R p) :=
      ⟨hwf1, hnd1, hmd1, hmpzW1, hmpzLe1, hcs1, hrc1, hRlive1⟩
    refine ⟨hle1, hLe, fun hb hneq => hLe.to_strict fun q o a s d ls c hq hpay => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      obtain ⟨hEqL, hLeL⟩ := hmpzLenP a s d ls c hpay
      omega
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hb q o a s d ls c hq hpay

/-- Unconditional `LkAlgHeapInvLe` preservation across any `LkFreshMpzStep`, plus strict
`LkAlgHeapInv` whenever `limbLenNat resVal ≠ lkMaxMpzLimbs` (covers BOTH `<` and `>` overflow!). -/
theorem lkAlgHeapInv_of_freshMpzStep {M : Nat} {H H' : LkHeapMap} {R : BitVec 64 → Nat}
    {p : BitVec 64} {resVal : Nat}
    (hinv : LkAlgHeapInv M H R) (hstep : LkFreshMpzStep H H' p resVal) :
    H ⊆_heap H' ∧
    LkAlgHeapInvLe M H' (if p = 0#64 then R else rcAdd1 R p) ∧
    (limbLenNat resVal ≠ lkMaxMpzLimbs →
      LkAlgHeapInv M H' (if p = 0#64 then R else rcAdd1 R p)) := by
  obtain ⟨hle, hLe, hSt⟩ := lkAlgHeapInvLe_of_freshMpzStep hinv.to_le hstep
  exact ⟨hle, hLe, hSt hinv.2.2.2.2.1⟩

/-! ## 5. Unconditional OOM-Safe `lk_dec` & Stealing Constructor Steps on `LkAlgHeapInv` -/

/-- Unconditional OOM-safe `lk_dec` step over `LkAlgHeapInvLe` (`rcAdd1 R o -> R`), preserving
`LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and strict `LkAlgHeapInv` whenever `LkHeapMpzBoundWf H`
holds! -/
theorem lkAlg_dec_step_le {M : Nat} {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R →
      (LkHeapMpzBoundWf H → LkAlgHeapInv M H' R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  obtain ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, hrcH, hRliveH⟩ := hinv
  have hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p := fun p hp =>
    hRliveH p (rcSupp_sub_add1 R o p hp)
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
        · rw [(hwfH o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm hnf fun m' hm' => ?_
    rw [hEq] at hm'
    have hLe' : LkAlgHeapInvLe M H R :=
      ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, lkRcInv_weaken_R (rc_le_add1 R o) hrcH, hRlive⟩
    exact hQ 0#32 H m' (LkHeapLeOn.refl _ H) hLe' (fun hb => hLe'.to_strict hb) hm'
  · have hoLive : LkLiveObjAtH H o := hRliveH o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrcH
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop := lkRcAcc_drop_oom_safe hwfH hndH hacc heo hlast
      refine lkTwoZoneExt_dec_free_step hExtFr hm heo hlast hdrop fun H' m' hPost hm' => ?_
      obtain ⟨hwf', hnd', hrc', hpaySub, hleRc⟩ := hPost
      have hmd' : ∀ p e, LiveExprIn H' p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := by
        intro p e hex
        have hleBack : LkHeapLeOn (fun _ => True) H' H := fun q o' _ hq => by
          obtain ⟨o0, ho0, hp, ht, ho_, hcs_, _⟩ := hpaySub q o' hq
          exact ⟨o0, ho0, hp.symm, ht.symm, ho_.symm, hcs_.symm⟩
        exact hmdH p e (liveExprIn_mono_on hleBack (heapClosed_true H') trivial hex)
      have hmpz' : LkHeapMpzWf H' := fun q o' a s d ls c hq hpay => by
        obtain ⟨o0, ho0, hpEq, _⟩ := hpaySub q o' hq
        exact hmpzH q o0 a s d ls c ho0 (hpEq.symm.trans hpay)
      have hmpzLe' : LkHeapMpzBoundLe H' := fun q o' a s d ls c hq hpay => by
        obtain ⟨o0, ho0, hpEq, _⟩ := hpaySub q o' hq
        exact hmpzLeH q o0 a s d ls c ho0 (hpEq.symm.trans hpay)
      have hcs' : ∀ q o', H' q = some o' → LkObjCsSzWf o' := fun q o' hq => by
        obtain ⟨o0, ho0, hpEq, _, _, hcsEq, hcapEq⟩ := hpaySub q o' hq
        intro objs sc hpay; have h0 := hcsH q o0 ho0 objs sc (hpEq.symm.trans hpay)
        rw [hcsEq, hcapEq]; exact h0
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp => by
        rcases hRlive p hp with rfl | hsc | ⟨op, hop⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨op', hop', _⟩ := hleRc p op (TwoZoneReach.root hp) hop
          exact Or.inr (Or.inr ⟨op', hop'⟩)
      have hLe' : LkAlgHeapInvLe M H' R :=
        ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs', hrc', hRlive'⟩
      refine hQ 1#32 H' m' hleRc hLe' (fun hb => hLe'.to_strict fun q o' a s d ls c hq hpay => ?_)
        hm'
      obtain ⟨o0, ho0, hpEq, _⟩ := hpaySub q o' hq
      exact hb q o0 a s d ls c ho0 (hpEq.symm.trans hpay)
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      have hwf' : LkHeapWf (H.decSharedAt o) := fun p x hx => by
        unfold LkHeapMap.decSharedAt at hx; cases ho : H o with
        | none => rw [ho] at hx; exact hwfH p x hx
        | some obj =>
          rw [ho] at hx; by_cases hpo : p = o
          · subst hpo; exact hwfH p obj ho
          · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hwfH p x hx
      have hnd' : LkHeapNoDanglingH (H.decSharedAt o) := fun p x hx c hc => by
        unfold LkHeapMap.decSharedAt at hx; cases ho : H o with
        | none => rw [ho] at hx; exact hup c (hndH p x hx c hc)
        | some obj =>
          rw [ho] at hx; by_cases hpo : p = o
          · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
            subst hx; exact hup c (hndH p obj ho c hc)
          · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hup c (hndH p x hx c hc)
      have hmd' : ∀ p e, LiveExprIn (H.decSharedAt o) p e →
          lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun p e hex => by
        have hleBack : LkHeapLeOn (fun _ => True) (H.decSharedAt o) H := fun q x _ hq => by
          unfold LkHeapMap.decSharedAt at hq; cases ho : H o with
          | none => rw [ho] at hq; exact ⟨x, hq, rfl, rfl, rfl, rfl⟩
          | some obj =>
            rw [ho] at hq; by_cases hqo : q = o
            · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
              subst hq
              refine ⟨obj, ho, rfl,
                by dsimp only [lkDecRc1]; split <;> first | rfl | (split <;> rfl),
                by dsimp only [lkDecRc1]; split <;> first | rfl | (split <;> rfl),
                by dsimp only [lkDecRc1]; split <;> first | rfl | (split <;> rfl)⟩
            · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq
              exact ⟨x, hq, rfl, rfl, rfl, rfl⟩
        exact hmdH p e (liveExprIn_mono_on hleBack (heapClosed_true _) trivial hex)
      have hmpz' : LkHeapMpzWf (H.decSharedAt o) := fun p x a s d ls c hx hpay => by
        unfold LkHeapMap.decSharedAt at hx; cases ho : H o with
        | none => rw [ho] at hx; exact hmpzH p x a s d ls c hx hpay
        | some obj =>
          rw [ho] at hx; by_cases hpo : p = o
          · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
            subst hx; exact hmpzH p obj a s d ls c ho hpay
          · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hmpzH p x a s d ls c hx hpay
      have hmpzLe' : LkHeapMpzBoundLe (H.decSharedAt o) := fun p x a s d ls c hx hpay => by
        unfold LkHeapMap.decSharedAt at hx; cases ho : H o with
        | none => rw [ho] at hx; exact hmpzLeH p x a s d ls c hx hpay
        | some obj =>
          rw [ho] at hx; by_cases hpo : p = o
          · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
            subst hx; exact hmpzLeH p obj a s d ls c ho hpay
          · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx
            exact hmpzLeH p x a s d ls c hx hpay
      have hLe' : LkAlgHeapInvLe M (H.decSharedAt o) R :=
        ⟨hwf', hnd', hmd', hmpz', hmpzLe', lkObjCsSzWf_decSharedAt hcsH o,
         ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hRlive q hq)⟩
      refine hQ 0#32 (H.decSharedAt o) m' hle.to_on hLe' (fun hb => hLe'.to_strict
        fun p x a s d ls c hx hpay => ?_) hm'
      unfold LkHeapMap.decSharedAt at hx; cases ho : H o with
      | none => rw [ho] at hx; exact hb p x a s d ls c hx hpay
      | some obj =>
        rw [ho] at hx; by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
          subst hx; exact hb p obj a s d ls c ho hpay
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hx; exact hb p x a s d ls c hx hpay

/-- Strict `LkAlgHeapInv` specialization of `lkAlg_dec_step_le`. -/
theorem lkAlg_dec_step {M : Nat} {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInv M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInv M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  lkAlg_dec_step_le hExtFr hinv.to_le hm fun r H' m' hle _ hSt hm' =>
    hQ r H' m' hle (hSt hinv.2.2.2.2.1) hm'

private theorem lkAlg_steal1_insert_le {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {p ch : BitVec 64} {eo : LkHeapObj}
    (hinv : LkAlgHeapInvLe M H (rcAdd1 R ch)) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hrc1 : eo.hdr.rc = 1#32) (hchPay : eo.pay.children = [ch])
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (heoTag : eo.hdr.tag.toNat = 0 ∨ eo.hdr.tag.toNat = 9) (heoCs : LkObjCsSzWf eo) :
    H ⊆_heap H.insert p eo ∧
    LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p) ∧
    (LkHeapMpzBoundWf H → LkAlgHeapInv M (H.insert p eo) (rcAdd1 R p)) := by
  obtain ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs, hacc⟩, hRlive1⟩ := hinv
  have hchLive : LkLiveObjAtH H ch := hRlive1 ch (rcAdd1_self_pos R ch)
  have hRlive : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hRlive1 q (rcSupp_sub_add1 R ch q hq)
  have hchNe : ch ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hpNs hchLive
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; exact ⟨hp0, hpNs⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq
  have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; rw [hchPay, List.mem_singleton] at hc; exact hup c (hc ▸ hchLive)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)
  have hmd' : ∀ q ex, LiveExprIn (H.insert p eo) q ex →
      lkMDataDepth ex ≤ M ∧ LkExprEmptyMData ex := fun q ex hex => by
    by_cases hqp : q = p
    · subst hqp
      have htag09 : ∀ t objs sc, LkTwoZoneCtor (H.insert q eo) LkPersistMap.empty q t objs sc →
          t = 0 ∨ t = 9 := fun _ _ _ ⟨_, _, h⟩ => by
        rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩
        · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
          rw [← htg]; exact heoTag
        · cases hp
      cases ex with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
      | app _ _ | mdata _ _ =>
        rcases hex with ⟨_, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases hex with ⟨_, _, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h
      | letE _ _ _ _ _ =>
        rcases hex with ⟨_, _, _, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h
    · have hleBack : LkHeapLeOn (LkLiveObjAtH H) (H.insert p eo) H := fun r o hr h1 => by
        have hrp : r ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hpNs hr
        simp only [LkHeapMap.insert, hrp, ↓reduceIte] at h1; exact ⟨o, h1, rfl, rfl, rfl, rfl⟩
      have hclDom : HeapClosed (H.insert p eo) (LkLiveObjAtH H) := by
        intro r c hr hedge
        have hrp : r ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hpNs hr
        rcases hr with rfl | hsc | ⟨or0, hor0⟩
        · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
          · exact absurd rfl hc'.1
          · exact absurd rfl ha'.1
        · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
          · rw [hc'.2.1] at hsc; cases hsc
          · rw [ha'.2.1] at hsc; cases hsc
        · have hcMem : c ∈ or0.pay.children := by
            rcases hedge with ⟨_, objs, sc, hc', hcm⟩ | ⟨elems, ha', hcm⟩
            · rcases hc' with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
              · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
              · cases hp'
            · rcases ha' with ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩
              · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
              · cases hp'
          exact hnd r or0 hor0 c hcMem
      obtain ⟨o1, ho1⟩ := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.2
      simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho1
      exact hmd q ex (liveExprIn_mono_on hleBack hclDom (Or.inr (Or.inr ⟨o1, ho1⟩)) hex)
  have hmpz' : LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact absurd hpay (hnm a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay
  have hmpzLe' : LkHeapMpzBoundLe (H.insert p eo) := fun q o a s d ls c hq hpay => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact absurd hpay (hnm a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzLe q o a s d ls c hq hpay
  have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact heoCs
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq
  have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
    ⟨p :: addrs, lkRcAcc_alloc_steal1 hacc hnd hRlive hp0 hpNs hfresh hrc1 hchPay hchNe⟩
  have hRlive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
    unfold rcSupp rcAdd1 at hq; by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRlive q hq)
  have hLe' : LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p) :=
    ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs', hrc', hRlive'⟩
  refine ⟨hle, hLe', fun hb => hLe'.to_strict fun q o a s d ls c hq hpay => ?_⟩
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
    subst hq; exact absurd hpay (hnm a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hb q o a s d ls c hq hpay

private theorem allocCap_le_2p64_an {n : Nat} (hn : n ≤ 41) : allocCap n ≤ 2 ^ 64 := by
  have hall : ∀ k : Fin 42, allocCap k.1 ≤ 2 ^ 64 := by decide
  exact hall ⟨n, by omega⟩

private theorem ctor1_0_atPtr_an (p a : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] []) =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, bytes_nil, sep_emp, sep_emp]; rfl

private theorem ctor1_8_atPtr_an (p a d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 d)) =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, sep_emp]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]; rfl

private theorem ctor2_8_atPtr_an (p a b d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 d)) =
      ((cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b) ⋆
        cell64 (p + 24#64) d ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]; rfl

private theorem lkObjCsSzWf_ctor_cap_an {tag nObjs scSz cap : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (ho : objs.length = nObjs) (hs : sc.length = scSz)
    (hlt : lkCtorAlignedSize nObjs scSz < 65536) (hcap : lkCtorAlignedSize nObjs scSz ≤ cap) :
    LkObjCsSzWf { hdr := lkMkCtorHdr tag nObjs scSz, cap := cap, pay := .ctor objs sc } := by
  have h := lkObjCsSzWf_mkCtor (tag := tag) (objs := objs) (sc := sc) (cap := cap)
    (by rw [ho, hs]; exact hlt) (by rw [ho, hs]; exact hcap)
  rw [ho, hs] at h; exact h

/-- Stealing `lk_lit_mk_nat(rt, v)` step over `LkTwoZoneExtInv` + `LkAlgHeapInvLe` (handling BOTH
success and unconditional OOM-safe `lk_dec(rt, v)` cleanup!). -/
theorem lkAlg_litMkNat_step_le {M : Nat} {rt v : BitVec 64} {n : Nat} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H (rcAdd1 R v))
    (hv : LiveNatIn H v n) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ lit H' m',
      ((lit = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        LkAlgHeapInvLe M H' R ∧ (LkHeapMpzBoundWf H → LkAlgHeapInv M H' R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (lit ≠ 0#64 ∧ H ⊆_heap H' ∧ H lit = none ∧
        LkAlgHeapInvLe M H' (rcAdd1 R lit) ∧
        (LkHeapMpzBoundWf H → LkAlgHeapInv M H' (rcAdd1 R lit)) ∧
        LiveLitIn H' lit (.natVal n) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (lit, ()) m') :
    lkLitMkExtSpec 0 (rt, v, ()) m Q X := by
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, Rm, hmU,
    fun m1 _ hm1 => lkAlg_dec_step_le hExtFr hinv (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H' m' hle hLe' hSt' hm' => hQ 0#64 H' m' (Or.inl ⟨rfl, hle, hLe', hSt', hm'⟩),
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h16le, hcapAc, hnone, hm1⟩ => ?_⟩
  let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap1, pay := .ctor [v] [] }
  have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_an (by decide)
  have hwfP : eo.pay.Wf eo.hdr cap1 := by
    dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
    exact ⟨by decide, by simp, by simp, by simp; omega, hcapLe⟩
  have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
    dsimp only [eo]; rw [ctor1_0_atPtr_an]; fperm hm1
  obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
    (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
  have heoCs : LkObjCsSzWf eo := lkObjCsSzWf_ctor_cap_an rfl rfl (by decide) h16le
  obtain ⟨hle, hLe', hSt'⟩ := lkAlg_steal1_insert_le hinv hHnone hp0 hpNs
    rfl rfl (fun _ _ _ _ _ h => by cases h)
    (Or.inl (by dsimp only [eo, lkMkCtorHdr]; decide)) heoCs
  have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 0 [v] [] :=
    ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
      by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
  have hLit' : LiveLitIn (H.insert p eo) p (.natVal n) := ⟨v, hCtor, liveNatIn_mono hle hv⟩
  exact hQ p (H.insert p eo) m1 (Or.inr ⟨hp0, hle, hHnone, hLe', hSt', hLit', hmIns⟩)

/-- Stealing `lk_expr_mk_lit(rt, lit)` for `.natVal n` over `LkTwoZoneExtInv` + `LkAlgHeapInvLe`
(handles BOTH `limbs.length ≤ lkMaxMpzLimbs` AND strict `LkHeapMpzBoundWf` + OOM-safe `lk_dec`!).
-/
theorem lkAlg_exprMkLit_nat_step_le {M : Nat} {rt lit : BitVec 64} {n : Nat} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H (rcAdd1 R lit))
    (hl : LiveLitIn H lit (.natVal n)) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ e H' m',
      ((e = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        LkAlgHeapInvLe M H' R ∧ (LkHeapMpzBoundWf H → LkAlgHeapInv M H' R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (e ≠ 0#64 ∧ H ⊆_heap H' ∧ H e = none ∧
        LkAlgHeapInvLe M H' (rcAdd1 R e) ∧
        (LkHeapMpzBoundWf H → LkAlgHeapInv M H' (rcAdd1 R e)) ∧
        LiveExprIn H' e (.lit (.natVal n)) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (e, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  have hwfH := hinv.1
  have hmpzLeH := hinv.2.2.2.2.1
  have hLitH : lkLitHashAt lit (LkLiteral.natVal n).hash m := by
    obtain ⟨addrs, Fr0, hnd, hdom, _, hObjs⟩ := lkTwoZoneExt_objs_mem hm
    rcases hl with ⟨vp, hc, hv⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have hmem := (hdom lit).mp ⟨o, ho⟩
      have hObjsL := hObjs
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsL
      unfold LkHeapObj.atPtr at hObjsL; rw [hpay] at hObjsL
      unfold LkObjPayload.atPtr at hObjsL; simp only [array64, sep_emp] at hObjsL
      have htag0 : o.hdr.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hns, o.hdr, vp, _, by fperm hObjsL, ?_⟩
      rw [ite_eq_left htag0]
      change lkNatHashAt vp (lkNatHash n) m
      rcases hv with (⟨hle, rfl⟩ | ⟨_, eV, maV, msV, mdV, lsV, lcV, hoV, _, hpayV, hmdV, hmsV,
          hposV, htopV, hvalV⟩) | ⟨_, _, _, _, hp, _⟩
      · unfold lkNatHashAt; rw [ite_eq_left (isTaggedScalar_lkBox _)]
        have hsm : (BitVec.ofNat 64 n).toNat ≤ lkMaxSmallNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
          exact hle
        rw [lkBox_unbox_small _ hsm, lkNatHash_small hle]
      · unfold lkNatHashAt; rw [ite_eq_right (by simp [(hwfH vp eV hoV).2])]
        have hmemV := (hdom vp).mp ⟨eV, hoV⟩
        rw [lkHeapObjsMem_split_mem H hnd hmemV hoV] at hObjs
        unfold LkHeapObj.atPtr at hObjs; rw [hpayV] at hObjs
        unfold LkObjPayload.atPtr at hObjs; simp only [hmdV, ↓reduceIte] at hObjs
        have hleMax := hmpzLeH vp eV maV msV mdV lsV lcV hoV hpayV
        have hlt31 : lsV.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hleMax; omega
        have hsle : msV.sle 0#32 = false := by
          unfold BitVec.sle
          rw [BitVec.toInt_eq_toNat_cond (n := 32) msV, show (0#32 : BitVec 32).toInt = 0 by decide]
          simp only [show 2 * msV.toNat < 2 ^ 32 by omega, ↓reduceIte]
          exact decide_eq_false (by omega)
        refine ⟨msV, mdV, lsV,
          LeanObjHdr.bytesRep.atPtr vp eV.hdr ⋆ cell (t := i32) (vp + 8#64) maV ⋆
          region (vp + 24#64) (eV.cap - 24) ⋆
          region (mdV + BitVec.ofNat 64 (lsV.length * 8)) (lcV - lsV.length * 8) ⋆
          lkHeapObjsMem H (addrs.erase vp) ⋆ Fr0, ?_⟩
        rw [ite_eq_right (by simp [hsle])]
        refine ⟨hmsV, hlt31, by fperm hObjs, ?_⟩
        rw [← hvalV, lkNatHash, lkNatLimbs_limbsVal hposV htopV]
      · cases hp
    · cases hp0
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨(LkLiteral.natVal n).hash, regs, live, rm, Rm, hLitH, hmU,
    fun m1 _ hm1 => lkAlg_dec_step_le hExtFr hinv (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H' m' hle hLe' hSt' hm' => hQ 0#64 H' m' (Or.inl ⟨rfl, hle, hLe', hSt', hm'⟩),
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  let eo : LkHeapObj :=
    { hdr := lkMkCtorHdr 9 1 8, cap := cap1
      pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit (.natVal n)).data) }
  have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_an (by decide)
  have hwfP : eo.pay.Wf eo.hdr cap1 := by
    dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
    exact ⟨by decide, by simp, by simp,
      by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
  have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
    dsimp only [eo]; rw [ctor1_8_atPtr_an, ← lkExprLitData_eq_data]; fperm hm1
  obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
    (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
  have heoCs : LkObjCsSzWf eo :=
    lkObjCsSzWf_ctor_cap_an rfl (by rw [scalarToBytes_length]; rfl) (by decide) h24le
  obtain ⟨hle, hLe', hSt'⟩ := lkAlg_steal1_insert_le hinv hHnone hp0 hpNs
    rfl rfl (fun _ _ _ _ _ h => by cases h)
    (Or.inr (by dsimp only [eo, lkMkCtorHdr]; decide)) heoCs
  have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 9 [lit]
      (scalarToBytes i64 (LkExpr.lit (.natVal n)).data) :=
    ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
      by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
  have hE' : LiveExprIn (H.insert p eo) p (.lit (.natVal n)) := ⟨lit, hCtor, liveLitIn_mono hle hl⟩
  exact hQ p (H.insert p eo) m1 (Or.inr ⟨hp0, hle, hHnone, hLe', hSt', hE', hmIns⟩)

/-- Stealing `lk_expr_mk_app(rt, fnP, argP)` step over `LkTwoZoneExtInv` + `LkAlgHeapInv` (handling
BOTH success and unconditional OOM-safe double `lk_dec` cleanup!). -/
theorem lkAlg_exprMkApp_step {M : Nat} {rt fnP argP : BitVec 64} {fnE argE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInv M H (rcAdd1 (rcAdd1 R argP) fnP))
    (hFn : LiveExprIn H fnP fnE) (hArg : LiveExprIn H argP argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ e H' m',
      ((e = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        LkAlgHeapInv M H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (e ≠ 0#64 ∧ H ⊆_heap H' ∧ H e = none ∧
        LkAlgHeapInv M H' (rcAdd1 R e) ∧ LiveExprIn H' e (.app fnE argE) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (e, ()) m') :
    lkExprMkAppExtSpec (rt, fnP, argP, ()) m Q X := by
  obtain ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive2⟩ := hinv
  have hinvL := lkTwoZoneExt_to_liveHeapInv hm hcs
  obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinvL hFn
  obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinvL hArg
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fHdr, aHdr, fnE.data, argE.data, regs, live, rm, Rm, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU,
    fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · have hinv0 : LkAlgHeapInv M H (rcAdd1 (rcAdd1 R argP) fnP) :=
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive2⟩
    refine lkAlg_dec_step hExtFr hinv0 (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hle1 hinv1 hm2 => ?_
    refine lkAlg_dec_step hExtFr hinv1 hm2 fun _ H2 m3 hle2 hinv2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) :=
      liveFootprint_reach hnd fun p hp =>
        hRlive2 p (rcSupp_sub_add1 _ fnP p (rcSupp_sub_add1 R argP p hp))
    have hsub1 : ∀ p, HeapReach H (rcSupp R) p → HeapReach H (rcSupp (rcAdd1 R argP)) p :=
      heapReach_mono_root (rcSupp_sub_add1 R argP)
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 := hle1.anti hsub1
    have hreach1 : ∀ p, HeapReach H (rcSupp R) p → HeapReach H1 (rcSupp R) p := fun p hp =>
      heapReach_of_heapLeOn hfpR hle1R (fun _ h => TwoZoneReach.root h) p hp
    exact hQ 0#64 H2 m3 (Or.inl ⟨rfl, hle1R.trans (hle2.anti hreach1), hinv2, hm3⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap1
        pay := .ctor [fnP, argP] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_an (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr_an, ← lkExprMkAppData_eq_app_data fnE argE]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hfnLive : LkLiveObjAtH H fnP := hRlive2 fnP (rcAdd1_self_pos _ fnP)
    have hargLive : LkLiveObjAtH H argP :=
      hRlive2 argP (rcSupp_sub_add1 _ fnP argP (rcAdd1_self_pos R argP))
    have hRlive : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
      hRlive2 q (rcSupp_sub_add1 _ fnP q (rcSupp_sub_add1 R argP q hq))
    have hfnNe : fnP ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hfnLive
    have hargNe : argP ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hargLive
    have hacc' : LkRcAcc H addrs (rcAdd1 (rcAdd1 R fnP) argP) := by
      have hcomm : rcAdd1 (rcAdd1 R argP) fnP = rcAdd1 (rcAdd1 R fnP) argP := by
        funext q; unfold rcAdd1; omega
      rwa [← hcomm]
    have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq
    have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl
        · exact hup _ hfnLive
        · exact hup _ hargLive
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 5 [fnP, argP]
        (scalarToBytes i64 (LkExpr.app fnE argE).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hE' : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fnP, argP, hCtor, liveExprIn_mono hle hFn, liveExprIn_mono hle hArg⟩
    have htc' : LkHeapTcWf M (H.insert p eo) := by
      refine lkHeapTcWf_of_fresh_insert htc hHnone hp0 hpNs (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hfnLive
          · exact hargLive) fun ex hex => ?_
      have heq := liveExprIn_func hwf' hex hE'; subst heq
      have h1 := htc.2.2 fnP fnE hFn; have h2 := htc.2.2 argP argE hArg
      exact ⟨by dsimp only [lkMDataDepth]; omega, ⟨h1.2, h2.2⟩⟩
    have hmpz' : LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; cases hpay
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay
    have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) := htc'.1
    have heoCs : LkObjCsSzWf eo :=
      lkObjCsSzWf_ctor_cap_an rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le
    have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq
    have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal2 hacc' hnd hRlive hp0 hpNs hHnone
        rfl rfl hfnNe hargNe⟩
    have hRlive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
      unfold rcSupp rcAdd1 at hq; by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRlive q hq)
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hHnone, ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩, hE',
        hmIns⟩)

/-- Fresh `lk_mk_const_str2(rt, l1, w1, l2, w2, 1#64)` step over `LkTwoZoneExtInv` +
`LkAlgHeapInv` (lifted cleanly from `lkFresh_mkConstStr2_step` + `lkFreshRcOk_to_lkRcAcc`!). -/
theorem lkAlg_mkConstStr2_nil_step {M : Nat} {rt l1 w1 l2 w2 : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hl1 : l1.toNat ≤ 8) (hl2 : l2.toNat ≤ 8)
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInv M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ H ⊆_heap H' ∧ LkAlgHeapInv M H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ H p = none ∧
        LkAlgHeapInv M H' (rcAdd1 R p) ∧
        LiveExprIn H' p
          (.const (.str (.str .anonymous (lkAsciiPackedBytes l1.toNat w1))
            (lkAsciiPackedBytes l2.toNat w2)) []) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkMkConstStr2ExtSpec (rt, l1, w1, l2, w2, 1#64, ()) m Q X := by
  obtain ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hRlive⟩ := hinv
  have hFr0 : LkFreshRcOk H H [1#64] :=
    lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) (lkFreshRcOk_init hm)
  refine lkFresh_mkConstStr2_step hl1 hl2 hExtFr hcs hFr0 (us := []) rfl (fun _ h => by cases h)
    hm fun p H' m' hres => ?_
  rcases hres with ⟨rfl, hFr', hm'⟩ | ⟨hp0, hle', hFr', hE', _, hm'⟩
  · obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hRlive'⟩ :=
      lkFreshRcOk_to_lkRcAcc hwf hnd hmpz hmpzB hrc hRlive hFr'
    have hEqR : (fun q => R q + ([] : List (BitVec 64)).count q) = R := by funext q; simp
    rw [hEqR] at hrc' hRlive'
    have htc' : LkHeapTcWf M H' := lkFreshRcOk_to_heapTcWf htc hFr'
    have hcs' : ∀ q o, H' q = some o → LkObjCsSzWf o := lkFreshRcOk_to_csSzWf hcs hFr'
    have hle0 : H ⊆_heap H' := lkFreshRcOk_to_heapLe hFr'
    exact hQ 0#64 H' m' (Or.inl ⟨rfl, hle0, ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩,
      hm'⟩)
  · obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hRlive'⟩ :=
      lkFreshRcOk_to_lkRcAcc hwf hnd hmpz hmpzB hrc hRlive hFr'
    have hEqR : (fun q => R q + [p].count q) = rcAdd1 R p := by
      funext q; unfold rcAdd1; by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Ne.symm hqp]
    rw [hEqR] at hrc' hRlive'
    have htc' : LkHeapTcWf M H' := lkFreshRcOk_to_heapTcWf htc hFr'
    have hcs' : ∀ q o, H' q = some o → LkObjCsSzWf o := lkFreshRcOk_to_csSzWf hcs hFr'
    have hHpNone : H p = none := by
      obtain ⟨_, _, _, _, _, _, _, _, hRootsFr, _⟩ := hFr'
      rcases hRootsFr p (by simp) with h0 | hsc | ⟨hnone, _⟩
      · exact absurd h0 hp0
      · have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hE').2.1
        rw [hns] at hsc; cases hsc
      · exact hnone
    exact hQ p H' m' (Or.inr ⟨hp0, hle', hHpNone,
      ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩, hE', hm'⟩)

/-! ## 6. Public Read-Only String/Name Matchers & Packed-ASCII Lemmas -/

private theorem bytes_u8_cons_an (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (h : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have hc : cell (t := i8) p b.toBitVec = bytes p [b] := by
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
  rw [show b :: rest = [b] ++ rest from rfl,
    bytes_append_split p [b] rest 1 rfl (by simpa using h), ← hc]

/-- Lift `lkStrEqU64LeSpec` onto any live `LkString` in `LkLiveHeapInv`. -/
theorem lkAlg_liveStr_eqU64Le {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → lkBytesMatchU64Le bs len.toNat w0 w1) → Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 fun h => absurd rfl h
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have heq := Decidable.of_not_not hsz; have htn := congrArg BitVec.toNat heq
      have h1 : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have h2 : (len + 1#64).toNat = len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen]
      omega
    suffices ∀ (i rem : Nat), i + rem = len.toNat →
        (∀ j (hj : j < i) (hjb : j < bs.length), (bs[j]'hjb).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) w0 w1) →
        lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _) fun j hj _ => by omega
    intro i rem; induction rem generalizing i with
    | zero =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      exact hQ 1#32 fun _ => ⟨hblen, fun j hj => hprev j (by omega) (by omega)⟩
    | succ r ih =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      have hsp : bs = bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1)) := by
        rw [← List.drop_eq_getElem_cons hiB, List.take_append_drop]
      have hbi : (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i) (bs[i]'hiB).toBitVec ⋆
          (bytes (s + 32#64) (bs.take i) ⋆
           bytes (s + 32#64 + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
        have hm' : (bytes (s + 32#64) (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))) ⋆
            (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
          rw [← hsp]; fperm hm
        have hlenSum : (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))).length ≤ 2 ^ 64 := by
          rw [← hsp]; omega
        rw [bytes_append_split (s + 32#64) (bs.take i) (bs[i]'hiB :: bs.drop (i + 1)) i
            (List.length_take_of_le (by omega)) hlenSum,
          bytes_u8_cons_an _ _ _ (by simp; omega)] at hm'; fperm hm'
      refine ⟨(bs[i]'hiB).toBitVec, _, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]; exact hQ 0#32 fun h => absurd rfl h
      · rw [ite_eq_right hb]
        refine ih (i + 1) (by omega) fun j hj hjb => ?_
        by_cases hji : j < i
        · exact hprev j hji hjb
        · have hjeq : j = i := by omega
          subst hjeq; exact Decidable.of_not_not hb

/-- Lift `lkNameIsStr1Spec` onto any live `LkName` in `LkLiveHeapInv`. -/
theorem lkAlg_liveName_isStr1 {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ bs, n = .str .anonymous bs ∧ lkBytesMatchU64Le bs len.toNat w0 0#64) →
      Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h)
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        exact lkAlg_liveStr_eqU64Le hinv hs hlen fun r hr => hQ r fun hne => ⟨bs, rfl, hr hne⟩
      | str _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h
      | num _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h)

/-- Lift `lkNameIsNatOpSpec` onto any live `LkName` in `LkLiveHeapInv` (for `op = 16#32 -> Nat.zero`
and `op = 1#32 -> Nat.succ`). -/
theorem lkAlg_liveName_isNatOp {rt : BitVec 64} {H : LkHeapMap} {nm : BitVec 64} {n : LkName}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n)
    (hQ : ∀ op : BitVec 32,
      (op = 16#32 → n = lkStrName2 "Nat" "zero") → (op = 1#32 → n = lkStrName2 "Nat" "succ") →
      Q (op, ()) m) :
    lkCps lkNameIsNatOpSpec (nm, ()) Q m := by
  dsimp only [lkCps, lkNameIsNatOpSpec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]
    exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_left (by decide)]
      exact hQ 0#32 (fun h => by cases h) (fun h => by cases h))
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isN hN => ?_; dsimp only
      by_cases h0 : isN = 0#32
      · rw [ite_eq_left h0]; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hN h0
        have hpNat : pbs = "Nat".toUTF8.toList := lkBytesMatchU64Le_nat hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        suffices ∀ tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32),
            (∀ l w0 w1 c, (l, w0, w1, c) ∈ tbl → l.toNat + 1 < 2 ^ 64 ∧
              (c = 16#32 → l = 4#64 ∧ w0 = 0x000000006F72657A#64 ∧ w1 = 0#64) ∧
              (c = 1#32 → l = 4#64 ∧ w0 = 0x0000000063637573#64 ∧ w1 = 0#64)) →
            lkStrMatchChain sp tbl Q m from
          this lkNatOpTable (by intro l w0 w1 c hm; simp [lkNatOpTable] at hm; rcases hm with
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ <;> refine ⟨by decide, fun h => ?_, fun h => ?_⟩ <;>
              first | exact ⟨rfl, rfl, rfl⟩ | cases h)
        intro tbl; induction tbl with
        | nil => intro _; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
        | cons hd tl ih =>
          rcases hd with ⟨l, w0, w1, c⟩; intro hall
          have hhd := hall l w0 w1 c (List.mem_cons_self ..)
          dsimp only [lkStrMatchChain]
          refine lkAlg_liveStr_eqU64Le hinv hs hhd.1 fun r hr => ?_; dsimp only
          by_cases hr0 : r ≠ 0#32
          · rw [ite_eq_left hr0]; refine hQ c (fun hc16 => ?_) (fun hc1 => ?_)
            · obtain ⟨rfl, rfl, rfl⟩ := hhd.2.1 hc16
              have hbs := lkBytesMatchU64Le_zero (hr hr0)
              rw [hpNat, hbs]; rfl
            · obtain ⟨rfl, rfl, rfl⟩ := hhd.2.2 hc1
              have hbs := lkBytesMatchU64Le_succ (hr hr0)
              rw [hpNat, hbs]; rfl
          · rw [ite_eq_right hr0]
            exact ih fun l' w0' w1' c' hm => hall l' w0' w1' c' (List.mem_cons_of_mem _ hm))

/-- Packed-ASCII equality helpers matching the exact constants in `Env/WhnfLit.lean`. -/
theorem lkAsciiPackedBytes_nat :
    lkAsciiPackedBytes 3 0x000000000074614E#64 = "Nat".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

theorem lkAsciiPackedBytes_zero :
    lkAsciiPackedBytes 4 0x000000006F72657A#64 = "zero".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

theorem lkAsciiPackedBytes_succ :
    lkAsciiPackedBytes 4 0x0000000063637573#64 = "succ".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

theorem lkAsciiPackedBytes_bool :
    lkAsciiPackedBytes 4 0x000000006C6F6F42#64 = "Bool".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

theorem lkAsciiPackedBytes_true :
    lkAsciiPackedBytes 4 0x0000000065757274#64 = "true".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

theorem lkAsciiPackedBytes_false :
    lkAsciiPackedBytes 5 0x00000065736C6166#64 = "false".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

private theorem ui8_eq_of_setWidth32_an (b c : UInt8) (w : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = w) (h2 : c.toBitVec.setWidth 32 = w) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := BitVec.eq_of_toNat_eq (by
    have h := congrArg BitVec.toNat (h1.trans h2.symm)
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := b.toBitVec.isLt; omega),
      Nat.mod_eq_of_lt (by have := c.toBitVec.isLt; omega)] at h; exact h)
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

theorem lkBytesMatchU64Le_quot {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x00000000746F7551#64 0#64) : bs = "Quot".toUTF8.toList := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32_an b0 0x51 _ (hb 0 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b1 0x75 _ (hb 1 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b2 0x6F _ (hb 2 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b3 0x74 _ (hb 3 (by decide)) (by decide),
      byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_mk {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 2 0x0000000000006B6D#64 0#64) : bs = "mk".toUTF8.toList := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32_an b0 0x6D _ (hb 0 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b1 0x6B _ (hb 1 (by decide)) (by decide),
      byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_lift {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x000000007466696C#64 0#64) : bs = "lift".toUTF8.toList := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32_an b0 0x6C _ (hb 0 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b1 0x69 _ (hb 1 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b2 0x66 _ (hb 2 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b3 0x74 _ (hb 3 (by decide)) (by decide),
      byteArray_toList_eq_data_toList]; decide

theorem lkBytesMatchU64Le_ind {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 3 0x0000000000646E69#64 0#64) : bs = "ind".toUTF8.toList := by
  rcases h with ⟨hlen, hb⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (simp at hlen)
  rw [ui8_eq_of_setWidth32_an b0 0x69 _ (hb 0 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b1 0x6E _ (hb 1 (by decide)) (by decide),
      ui8_eq_of_setWidth32_an b2 0x64 _ (hb 2 (by decide)) (by decide),
      byteArray_toList_eq_data_toList]; decide

end

/-! ## 7. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lk_nat_succ_mem_lkSfFullMod
#assert_std3 lk_expr_to_nat_val_mem_lkSfFullMod
#assert_std3 lk_nat_lit_to_ctor_mem_lkSfFullMod
#assert_std3 lk_reduce_nat_binop_mem_lkSfFullMod
#assert_std3 lk_tc_get_rec_rule_for_mem_lkSfFullMod
#assert_std3 lk_tc_is_constructor_app_mem_lkSfFullMod
#assert_std3 lk_tc_is_quot_name_mem_lkSfFullMod
#assert_std3 lk_alg_natrec_all7_mem_lkSfFullMod
#assert_std3 lk_alg_mpz_callees_mem_lkSfFullMod
#assert_std3 LkHeapMpzBoundLe
#assert_std3 LkAlgHeapInv
#assert_std3 LkAlgHeapInvLe
#assert_std3 LkAlgHeapInv.to_le
#assert_std3 LkAlgHeapInvLe.to_strict
#assert_std3 lkNatViewBoundLe
#assert_std3 lkNatViewBoundWf
#assert_std3 lkNatViewBoundWf.to_le
#assert_std3 LkFreshMpzStep
#assert_std3 lkFreshMpzStep_overflow_zero
#assert_std3 lkNatOut_small_eq
#assert_std3 lkTwoZoneExt_liveNatPair_readOnly
#assert_std3 lkTwoZoneExt_liveNatPairView_readOnly_le
#assert_std3 lkTwoZoneExt_liveNatView_unpack_le
#assert_std3 lkTwoZoneExt_liveNatView_unpack
#assert_std3 lkTwoZoneExt_liveNatPairView_unpack_le
#assert_std3 lkTwoZoneExt_liveNatPairView_unpack
#assert_std3 lkAlgHeapInvLe_of_freshMpzStep
#assert_std3 lkAlgHeapInv_of_freshMpzStep
#assert_std3 lkAlg_dec_step_le
#assert_std3 lkAlg_dec_step
#assert_std3 lkAlg_litMkNat_step_le
#assert_std3 lkAlg_exprMkLit_nat_step_le
#assert_std3 lkAlg_exprMkApp_step
#assert_std3 lkAlg_mkConstStr2_nil_step
#assert_std3 lkAlg_liveStr_eqU64Le
#assert_std3 lkAlg_liveName_isStr1
#assert_std3 lkAlg_liveName_isNatOp
#assert_std3 lkAsciiPackedBytes_nat
#assert_std3 lkAsciiPackedBytes_zero
#assert_std3 lkAsciiPackedBytes_succ
#assert_std3 lkAsciiPackedBytes_bool
#assert_std3 lkAsciiPackedBytes_true
#assert_std3 lkAsciiPackedBytes_false
#assert_std3 lkBytesMatchU64Le_quot
#assert_std3 lkBytesMatchU64Le_mk
#assert_std3 lkBytesMatchU64Le_lift
#assert_std3 lkBytesMatchU64Le_ind

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
