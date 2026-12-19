/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E4 Zero-Algebraic TypeChecker Unification: Closed Env & Invariants (`UnivTcZeroAlgBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for Wave-E4 Worker
`SF-E4-TcZeroAlg`, unifying ALL SIX compiled layers strictly via **`envOr`** (ZERO mocks, ZERO
`Env.override` shadowing!):

1. **Unified Zero-Shadowing Closed Compiled Environment (`sfFullCompiledTcEnv Ψ`)**:
   - Joins `sfAssemblyCoreCompiledEnv Ψ` (`804` fns), LIVE `lkTcStateLiveCertEnv Ψ` (`336` fns),
     `sfAlgNatRecCompiledEnv Ψ` (`23` real C0 Nat/MPZ/Ctor/Rec fns), `sfAlgExprCompiledEnv Ψ`
     (`31` real C0 Expr/Level/Vec/Inst/Beta fns), `sfAlgLctxCompiledEnv Ψ` (`20` real C0
     LocalCtx/Bind fns), and `sfAlgLevelCompiledEnv Ψ` (`11` real C0 Level/Canon/Equiv fns)
     strictly via **`envOr`** (`1,225` entries / `614` unique compiled fns, `0` mocks, `0`
     externs, `0` exits!).
   - `sfFullCompiledTcEnv_sound`: `Func.wpRoInd` soundness onto `sfFullCompiledTcMod.fns`.
   - `sfAlgAllTargets_mem_lkSfFullMod` (`23/23`) & `sfAlgAll25Targets_mem_lkSfFullMod` (`25/25`):
     ALL `25/25` merged algebraic targets are literally members of `lkSfFullMod.fns`.
   - `sfFullCompiledTcEnv_disjoint_fullRec`: disjoint from all `102` cyclic `lkTcFullRecMod.fns`,
     yielding zero-shadowing `sfFullTcEnv Ψ Γrem` with `sfFullCompiledTc_envSub_full`.
2. **Unified Strict, Inclusive-MPZ, Core, and LocalCtx Assembly Invariants**:
   - `SfUnifiedTcBodyAtLe` / `SfAssemblyInvHLe` (Audit Fact 2: `≤ lkMaxMpzLimbs`, eliminating
     `limbLenNat ≠ lkMaxMpzLimbs` on `lk_nat_succ` & `lk_reduce_nat_binop`),
   - `SfAssemblyInvHCore` / `SfAssemblyInvHCoreLe` (live `lkNameGenMem (st + 24)` + exact `LkRcInv`
     + `headPin`, preserved unconditionally across ALL `25/25` real C0 specs),
   - `SfAssemblyLctxInvH` (enriches `SfAssemblyInvH` with `LkNameGenModel` freshness for all 5
     `LocalCtx` targets, projecting to BOTH `SfAssemblyInvH` and `SfAssemblyInvHCore`).
3. **Reusable `SfAssemblyCoreBodyAt` Unpack, Non-LCtx Allocation, & `BorrowStepH`/`FreshOwnedH`
   Lemmas**:
   - `liveVLCtxChainWfCastB_back_of_nonLctx`: any single-object allocation `H.insert p eo` with
     `¬ (eo.hdr.tag = 0#8 ∧ eo.hdr.other = 2#8)` preserves `LiveVLCtxChainWfCastB` backwards (`hLc`,
     `hLu`) unconditionally.
   - `freshOwnedH_of_leaf_alloc`: any fresh leaf allocation (`rc = 1#32`, scalar/null children)
     yields `BorrowStepH` AND `FreshOwnedH` unconditionally (`0` `LkAllStuck`!).
   - `freshOwnedH_of_scalar`: any null/tagged-scalar handle satisfies `FreshOwnedH` on `H ⊆_heap H`.
   - `sfAssemblyCoreBodyAt_unpack` & `sfAssemblyCoreBodyAtLe_unpack`: reusable `LkTwoZoneExtInv`
     unpack/repack combinators for strict and inclusive-MPZ core invariants.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   heapReach_mono_root heapReach_of_heapLeOn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcAcc_drop_oom_safe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd (lkNatSuccViewSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcZeroAlgBase leaked arch imports: {arch.toList}"

private theorem sfAlgNatRecExtraFns_disjoint_fullRec_bool :
    (sfAlgNatRecExtraFns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAlgExprExtraFns_disjoint_fullRec_bool :
    (sfAlgExprExtraFns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAlgLctxExtraFns_disjoint_fullRec_bool :
    (sfAlgLctxExtraFns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfAlgLevelExtraFns_disjoint_fullRec_bool :
    (sfAlgLevelExtraFns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem disjoint_of_bool_check {fs : List Fn}
    (hb : (fs.all fun f => !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true) :
    ∀ fn ∈ fs, fn.name ∉ lkTcFullRecMod.fns.map Fn.name := by
  intro fn hfn hmem
  have hall := List.all_eq_true.mp hb fn hfn
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
  have hany : (lkTcFullRecMod.fns.any fun g => g.name == fn.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgnm⟩
  rw [hany] at hall; cases hall

private theorem wpRoInd_env_lift_z {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : ∀ nm a b x m0 P E, Γ1 nm a b x m0 P E → Γ2 nm a b x m0 P E)
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) : Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hle (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem lkDecChildOomPost_mono_z {Hp : LkPersistMap} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hR : ∀ a b d, R1 a b d → R2 a b d) (h : LkDecChildOomPost H Hq Hp Q c R1) :
    LkDecChildOomPost H Hq Hp Q c R2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · simp only [hsc, ↓reduceIte] at h ⊢; exact hR _ _ _ h
  · simp only [hsc, ↓reduceIte] at h ⊢
    cases hP : Hp c with
    | some _ => rw [hP] at h; exact hR _ _ _ h
    | none =>
      rw [hP] at h
      cases hH : H c with
      | none => rw [hH] at h; exact False.elim h
      | some eo =>
        rw [hH] at h
        by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
        · simp only [hlast, ↓reduceIte] at h ⊢; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2⟩
        · simp only [hlast] at h ⊢; exact hR _ _ _ h

private theorem lkDecChildrenOomPost_mono_z {Hp : LkPersistMap}
    {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hR : ∀ a b d, R1 a b d → R2 a b d) :
    ∀ (cs : List (BitVec 64)) {H Q Hq},
      LkDecChildrenOomPost Hp H Q Hq cs R1 → LkDecChildrenOomPost Hp H Q Hq cs R2
  | [], _, _, _, h => hR _ _ _ h
  | _ :: cs, _, _, _, h =>
    lkDecChildOomPost_mono_z (fun _ _ _ h' => lkDecChildrenOomPost_mono_z hR cs h') h

private theorem lkWorklistDropOomSafe_mono_z {Hp : LkPersistMap} {P1 P2 : LkHeapMap → Prop}
    (hP : ∀ H', P1 H' → P2 H') :
    ∀ (steps : Nat) {o eo H Q Hq},
      LkWorklistDropOomSafe Hp P1 steps o eo H Q Hq →
      LkWorklistDropOomSafe Hp P2 steps o eo H Q Hq
  | 0, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono_z (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hP _ h3⟩) _ h
  | n + 1, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono_z (fun _ _ _ hbr =>
      hbr.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1, h2, hP _ h3⟩)
        (fun ⟨Q', nxt, o1, h1, h2, hw⟩ =>
          Or.inr ⟨Q', nxt, o1, h1, h2, lkWorklistDropOomSafe_mono_z hP n hw⟩)) _ h

public section

/-! ## 1. Unified Zero-Shadowing Closed Compiled Environment (`sfFullCompiledTcEnv Ψ`) -/

/-- Pure `envOr` union of ALL 4 Wave-E3 real-C0 algebraic compiled environments (`AlgNatRec` +
`AlgExpr` + `AlgLctx` + `AlgLevel`, `0` mocks, `0` `Env.override` shadowing!). -/
abbrev sfAlgAllCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr
    (envOr (envOr (sfAlgNatRecCompiledEnv Ψ) (sfAlgExprCompiledEnv Ψ)) (sfAlgLctxCompiledEnv Ψ))
    (sfAlgLevelCompiledEnv Ψ)

/-- **Unified Zero-Shadowing Closed Compiled TypeChecker Environment (`sfFullCompiledTcEnv Ψ`)**:
joins ALL SIX merged compiled layers (`sfAssemblyCoreCompiledEnv Ψ` 804 fns +
LIVE `lkTcStateLiveCertEnv Ψ` 336 fns + `sfAlgNatRecCompiledEnv Ψ` 23 extra fns +
`sfAlgExprCompiledEnv Ψ` 31 extra fns + `sfAlgLctxCompiledEnv Ψ` 20 extra fns +
`sfAlgLevelCompiledEnv Ψ` 11 extra fns) strictly via **`envOr`** (`1,225` entries / `614` unique
real compiled functions, `0` mocks, `0` `Env.override` shadowing, `0` externs, `0` exits!). -/
abbrev sfFullCompiledTcEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfAssemblyCompiledEnv Ψ) (sfAlgAllCompiledEnv Ψ)

/-- Backing closed compiled module (`1,225` entries / `614` unique real compiled functions, `0`
externs, `0` exits, `0` overlap with `102`-fn cyclic `lkTcFullRecMod`) for
`sfFullCompiledTcEnv Ψ`! -/
@[expose] def sfFullCompiledTcMod : LeanQbe.T.Module :=
  { fns := sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns ++
      sfAlgNatRecExtraFns ++ sfAlgExprExtraFns ++ sfAlgLctxExtraFns ++ sfAlgLevelExtraFns
    externs := []
    exits := [] }

/-- Literal list of ALL `23/23` merged Wave-E3 NatRec/Expr/LocalCtx algebraic extern targets. -/
@[expose] def sfAlgAll23TargetFns : List Fn :=
  [ lk_nat_succ, lk_expr_to_nat_val, lk_nat_lit_to_ctor, lk_reduce_nat_binop
  , lk_tc_get_rec_rule_for, lk_tc_is_constructor_app, lk_tc_is_quot_name
  , lk_expr_mk_bvar, lk_expr_mk_lam, lk_expr_mk_proj, lk_level_mk_imax
  , lk_tc_mk_dont_care, lk_tc_obj_vec_free, lk_tc_mk_app_slice
  , lk_expr_instantiate_rev, lk_expr_instantiate, lk_expr_instantiate1
  , lk_expr_cheap_beta_reduce
  , lk_lctx_mk_cdecl_fresh, lk_lctx_mk_ldecl_fresh, lk_lctx_validate_fvars
  , lk_lctx_mk_pi, lk_lctx_mk_lambda ]

/-- Complete list of ALL `25/25` merged Wave-E3 real-C0 algebraic extern targets (`7` `AlgNatRec` +
`11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel`: `lk_level_is_equivalent` &
`lk_tc_level_list_equiv`). -/
@[expose] def sfAlgAll25TargetFns : List Fn :=
  sfAlgAll23TargetFns ++ [lk_level_is_equivalent, lk_tc_level_list_equiv]

/-- Zero-shadowing external callee environment joining `sfFullCompiledTcEnv Ψ` with minimal residual
`Γrem` (literally definitionally equal to `sfAssemblyExtEnv Ψ (envOr (sfAlgAllCompiledEnv Ψ)
Γrem)` so every `SF-E1` theorem applies with ZERO transport!). -/
abbrev sfFullTcExtEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  sfAssemblyExtEnv Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)

/-- **Full `102 + 614`-Unique-Fn Zero-Shadowing Execution Environment (`sfFullTcEnv Ψ Γrem`)**:
executes ALL `102` cyclic `lkTcFullRecMod` functions over unshadowed `sfFullTcExtEnv Ψ Γrem`! -/
abbrev sfFullTcEnv (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  sfAssemblyFullEnv Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)

/-- **Closed Zero-Mock Compiled Soundness (`sfFullCompiledTcEnv_sound`)**:
EVERY call accepted by `sfFullCompiledTcEnv Ψ` is implemented by a real compiled function
`f ∈ sfFullCompiledTcMod.fns` whose `.body` satisfies `Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ`
(`0` mocks, `0` `Env.override` shadowing, `0` externs, `0` exits!). -/
theorem sfFullCompiledTcEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfFullCompiledTcEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hAsm | ((((hNat | hExpr) | hLctx) | hLvl))
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAssemblyCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hAsm
    refine ⟨f, ?_, hfn, has, hrs, wpRoInd_env_lift_z (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
    dsimp only [sfFullCompiledTcMod]
    rcases List.mem_append.mp hf with h1 | h2
    · simp [h1]
    · simp [h2]
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAlgNatRecCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hNat
    refine ⟨f, ?_, hfn, has, hrs,
      wpRoInd_env_lift_z (fun _ _ _ _ _ _ _ hg => Or.inr (Or.inl (Or.inl (Or.inl hg)))) hwp⟩
    dsimp only [sfFullCompiledTcMod, sfAssemblyCoreMod]
    rcases hf with h1 | h2
    · simp [h1]
    · simp [h2]
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAlgExprCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hExpr
    refine ⟨f, ?_, hfn, has, hrs,
      wpRoInd_env_lift_z (fun _ _ _ _ _ _ _ hg => Or.inr (Or.inl (Or.inl (Or.inr hg)))) hwp⟩
    dsimp only [sfFullCompiledTcMod, sfAssemblyCoreMod]; simp [hf]
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAlgLctxCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hLctx
    refine ⟨f, ?_, hfn, has, hrs,
      wpRoInd_env_lift_z (fun _ _ _ _ _ _ _ hg => Or.inr (Or.inl (Or.inr hg))) hwp⟩
    dsimp only [sfFullCompiledTcMod, sfAssemblyCoreMod, sfAlgLctxCompiledMod] at hf ⊢
    rcases List.mem_append.mp hf with h1 | h2
    · simp [h1]
    · simp [h2]
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAlgLevelCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hLvl
    refine ⟨f, ?_, hfn, has, hrs,
      wpRoInd_env_lift_z (fun _ _ _ _ _ _ _ hg => Or.inr (Or.inr hg)) hwp⟩
    dsimp only [sfFullCompiledTcMod]
    rcases hf with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · simp [h1a]
      · simp [h1b]
    · simp [h2]

/-- **Literal `lkSfFullMod` Membership of ALL `23/23` Merged Wave-E3 Algebraic Targets**:
EVERY SINGLE ONE of the 7 `AlgNatRec` + 11 `AlgExpr` + 5 `AlgLctx` targets is literally an element
of the shipped single-file kernel module `lkSfFullMod.fns`! -/
theorem sfAlgAllTargets_mem_lkSfFullMod :
    ∀ f ∈ sfAlgAll23TargetFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lk_alg_natrec_all7_mem_lkSfFullMod
  have hE := sfAlgExpr_in_lkSfFullMod
  have hL := sfAlgLctxExtraFns_mem_fullMod
  simp only [sfAlgAll23TargetFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hE _ (by simp)
  · exact hL _ (by simp [sfAlgLctxExtraFns])
  · exact hL _ (by simp [sfAlgLctxExtraFns])
  · exact hL _ (by simp [sfAlgLctxExtraFns])
  · exact hL _ (by simp [sfAlgLctxExtraFns])
  · exact hL _ (by simp [sfAlgLctxExtraFns])

/-- **Literal `lkSfFullMod` Membership of ALL `25/25` Merged Wave-E3 Algebraic Targets**
(`7` `AlgNatRec` + `11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel`!)! -/
theorem sfAlgAll25Targets_mem_lkSfFullMod :
    ∀ f ∈ sfAlgAll25TargetFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  rcases List.mem_append.mp hf with h23 | h2
  · exact sfAlgAllTargets_mem_lkSfFullMod f h23
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact sfAlgLevelExtraFns_sub_lkSfFullMod _ (by simp [sfAlgLevelExtraFns])
    · exact sfAlgLevelExtraFns_sub_lkSfFullMod _ (by simp [sfAlgLevelExtraFns])

/-- **Complete Disjointness from `102`-Fn Cyclic `lkTcFullRecMod`**
(`sfFullCompiledTcEnv_disjoint_fullRec`): ZERO function names in `sfFullCompiledTcMod.fns` overlap
with `lkTcFullRecMod.fns`! -/
theorem sfFullCompiledTcEnv_disjoint_fullRec :
    ∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name := by
  intro fn hfn
  dsimp only [sfFullCompiledTcMod] at hfn
  simp only [List.mem_append, or_assoc] at hfn
  rcases hfn with h1 | h2 | h3 | h4 | h5 | h6
  · exact sfAssemblyCoreMod_disjoint_fullRec fn h1
  · exact lkTcStateLiveCertMod_disjoint_fullRecMod fn h2
  · exact disjoint_of_bool_check sfAlgNatRecExtraFns_disjoint_fullRec_bool fn h3
  · exact disjoint_of_bool_check sfAlgExprExtraFns_disjoint_fullRec_bool fn h4
  · exact disjoint_of_bool_check sfAlgLctxExtraFns_disjoint_fullRec_bool fn h5
  · exact disjoint_of_bool_check sfAlgLevelExtraFns_disjoint_fullRec_bool fn h6

/-- Lift `sfFullCompiledTcEnv Ψ` into `sfFullTcExtEnv Ψ Γrem` (`0` shadowing!). -/
theorem sfFullCompiledTc_lift_ext {Ψ : CodeSpecEnv} {Γrem : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfFullCompiledTcEnv Ψ).Has nm S) :
    (sfFullTcExtEnv Ψ Γrem).Has nm S := by
  intro xs m Q X hs
  rcases h xs m Q X hs with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

theorem sfAssemblyCore_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAssemblyCoreCompiledEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs))

theorem lkTcStateLiveCert_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (lkTcStateLiveCertEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs))

theorem sfAlgNatRec_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAlgNatRecCompiledEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inr (Or.inl (Or.inl (Or.inl (h xs m Q X hs))))

theorem sfAlgExpr_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAlgExprCompiledEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inr (Or.inl (Or.inl (Or.inr (h xs m Q X hs))))

theorem sfAlgLctx_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAlgLctxCompiledEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inr (Or.inl (Or.inr (h xs m Q X hs)))

theorem sfAlgLevel_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfAlgLevelCompiledEnv Ψ).Has nm S) : (sfFullCompiledTcEnv Ψ).Has nm S :=
  fun xs m Q X hs => Or.inr (Or.inr (h xs m Q X hs))

theorem sfRem_lift_ext {Ψ : CodeSpecEnv} {Γrem : Env} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γrem.Has nm S) : (sfFullTcExtEnv Ψ Γrem).Has nm S :=
  fun xs m Q X hs => Or.inr (Or.inr (h xs m Q X hs))

/-- Zero-shadowing `EnvSub`: `sfFullCompiledTcEnv Ψ` embeds UNSHADOWED into `sfFullTcEnv Ψ Γrem`!
-/
theorem sfFullCompiledTc_envSub_full (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) (Γrem : Env) :
    EnvSub (sfFullCompiledTcEnv Ψ) (sfFullTcEnv Ψ Γrem) := by
  intro f as bs xs m Q X h
  obtain ⟨fn, hfn, hfnEq, _⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM f as bs xs m Q X h
  have hnot : f ∉ lkTcFullRecMod.fns.map Fn.name :=
    hfnEq ▸ sfFullCompiledTcEnv_disjoint_fullRec fn hfn
  rcases h with hAsm | hAlg
  · exact (Env.override_neg hnot).mpr (Or.inl hAsm)
  · exact (Env.override_neg hnot).mpr (Or.inr (Or.inl hAlg))

theorem sfFullRec_envSub_full (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfFullTcExtEnv Ψ Γrem))
        (sfFullTcExtEnv Ψ Γrem))
      (sfFullTcEnv Ψ Γrem) :=
  sfAssemblyRec_envSub_full Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)

/-- Direct extraction of ALL 7 `AlgNatRec` specs on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfFullCompiledTcEnv_algNatRec (Ψ : CodeSpecEnv) :
    (sfFullCompiledTcEnv Ψ).Has "lk_nat_succ" lkNatSuccViewSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_constructor_app"
      (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec) ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec :=
  let h := sfAlgNatRecCalleeEnv_compiled Ψ
  ⟨sfAlgNatRec_lift_full h.hNatSucc, sfAlgNatRec_lift_full h.hExprToNatVal,
   sfAlgNatRec_lift_full h.hNatLitToCtor, sfAlgNatRec_lift_full h.hReduceNatBinop,
   sfAlgNatRec_lift_full h.hGetRecRuleFor, sfAlgNatRec_lift_full h.hIsCtorApp,
   sfAlgNatRec_lift_full h.hIsQuotName⟩

/-- Direct extraction of ALL 11 `AlgExpr` specs on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!). -/
theorem sfFullCompiledTcEnv_algExpr (Ψ : CodeSpecEnv) :
    SfAlgExprUnifiedBundle (sfFullCompiledTcEnv Ψ) :=
  let h := sfAlgExprUnifiedBundle_compiled Ψ
  { hMkBVar := sfAlgExpr_lift_full h.hMkBVar
    hMkLam := sfAlgExpr_lift_full h.hMkLam
    hMkProj := sfAlgExpr_lift_full h.hMkProj
    hMkIMax := sfAlgExpr_lift_full h.hMkIMax
    hMkDontCare := sfAlgExpr_lift_full h.hMkDontCare
    hObjVecFree := sfAlgExpr_lift_full h.hObjVecFree
    hMkAppSlice := sfAlgExpr_lift_full h.hMkAppSlice
    hInstRev := sfAlgExpr_lift_full h.hInstRev
    hInst := sfAlgExpr_lift_full h.hInst
    hInst1 := sfAlgExpr_lift_full h.hInst1
    hCheapBeta := sfAlgExpr_lift_full h.hCheapBeta }

/-- Direct extraction of ALL 5 `AlgLctx` specs (+ `lk_lctx_mk_binding`) on `sfFullCompiledTcEnv Ψ`
(`0` `Γrem`!). -/
theorem sfFullCompiledTcEnv_algLctx (Ψ : CodeSpecEnv) :
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_binding"
      (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_pi"
      (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_lctx_mk_lambda"
      (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
        lkExprLowerLooseBVarsFastSpec) :=
  let ⟨h1, h2, h3, h4, h5, h6⟩ := sfAlgLctxCompiledEnv_has_targets Ψ
  ⟨sfAlgLctx_lift_full h1, sfAlgLctx_lift_full h2, sfAlgLctx_lift_full h3,
   sfAlgLctx_lift_full h4, sfAlgLctx_lift_full h5, sfAlgLctx_lift_full h6⟩

/-- Direct extraction of BOTH `AlgLevel` targets (`lk_level_is_equivalent` &
`lk_tc_level_list_equiv`) on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `LkBaseWorld`!). -/
theorem sfFullCompiledTcEnv_algLevel (Ψ : CodeSpecEnv) :
    (sfFullCompiledTcEnv Ψ).Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec ∧
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_level_list_equiv"
      (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec) :=
  ⟨sfAlgLevel_lift_full (sfAlgLevelCompiledEnv_has_levelEquiv Ψ),
   sfAlgLevel_lift_full (sfAlgLevelCompiledEnv_has_levelListEquiv Ψ)⟩

/-! ## 2. Inclusive-MPZ (`SfAssemblyInvHLe`), Core, and LocalCtx Assembly Invariants -/

/-- Inclusive-MPZ-bound (`≤ lkMaxMpzLimbs`) mirror of `SfUnifiedTcBodyAt` (Audit Fact 2):
eliminates `limbLenNat ≠ lkMaxMpzLimbs` on `lk_nat_succ` & `lk_reduce_nat_binop`! -/
@[expose] def SfUnifiedTcBodyAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧
    (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ cfg.base.M ∧ LkExprEmptyMData e) ∧
    UnivTcWhnfDeepWpBase.LkHeapMpzWf H ∧ LkHeapMpzBoundLe H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    (∀ (Δ0 : VLCtx) p, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ0.entries →
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0) ∧
    (∀ (Δ0 : VLCtx) p1 p2, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p1 Δ0.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p2 Δ0.entries → p1 = p2) ∧
    LiveLpsIn H dyn.lpP lps ∧
    LiveNameIn H ngPfx pfxNm ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Inclusive-MPZ-bound (`≤ lkMaxMpzLimbs`) mirror of `SfAssemblyInvH` (Audit Fact 2). -/
@[expose] def SfAssemblyInvHLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R,
    SfUnifiedTcBodyAtLe cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    SfAssemblyHeapWf H ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

theorem SfUnifiedTcBodyAt.to_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    SfUnifiedTcBodyAtLe cfg Ψ fvSt H R A F Δ lps k m := by
  rcases h with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  exact ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, htc.2.2, hmpz,
    fun p o a s d ls c hp hpay => Nat.le_of_lt (hmpzB p o a s d ls c hp hpay),
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩

theorem SfUnifiedTcBodyAtLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfUnifiedTcBodyAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfUnifiedTcBodyAt cfg Ψ fvSt H R A F Δ lps k m := by
  rcases h with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, hmd, hmpz, _, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  exact ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hwf, hnd, ⟨hmpzB, hnd, hmd⟩, hmpz, hmpzB,
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩

theorem SfAssemblyInvH.to_le {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvHLe cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hw, hp⟩ := h; ⟨fvSt, R, SfUnifiedTcBodyAt.to_le hb, hw, hp⟩

theorem SfAssemblyInvHLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hw, hp⟩ := h; ⟨fvSt, R, SfUnifiedTcBodyAtLe.to_strict hb hmpzB, hw, hp⟩

theorem SfAssemblyInvHLe.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvHLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcs0, _, _, _, _, _, _, _, _, _, _, _,
    hm⟩, _, _⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcs0

/-- Core live-`lkNameGenMem` assembly body (exact `LkTwoZoneExtInv` + `LkRcInv` + 19-rule caches +
live `lkNameGenMem (st + 24)` + `LiveVLCtxChainWfCastB` + `LiveLpsIn` + `lkEnvLiveMemVerCov` +
`SfUnifiedHooksMem`, without the 3 heap-wide universal quantifiers `hLc`/`hLu`/`SfAssemblyHeapWf`
that abstract `H ⊆_heap H'` specs do not constrain). -/
@[expose] def SfAssemblyCoreBodyAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    LiveNameIn H ngPfx pfxNm ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Inclusive-MPZ-bound (`≤ lkMaxMpzLimbs`) mirror of `SfAssemblyCoreBodyAt` (Audit Fact 2). -/
@[expose] def SfAssemblyCoreBodyAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkAlgHeapInvLe cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    LiveNameIn H ngPfx pfxNm ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Core assembly invariant (`SfAssemblyInvHCore`) with optional `headPin`, preserved across ALL
`25/25` merged real-C0 algebraic externs directly in `sfFullCompiledTcEnv Ψ`! -/
@[expose] def SfAssemblyInvHCore {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R,
    SfAssemblyCoreBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- Inclusive-MPZ core assembly invariant (`SfAssemblyInvHCoreLe`). -/
@[expose] def SfAssemblyInvHCoreLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt R,
    SfAssemblyCoreBodyAtLe cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

theorem SfAssemblyCoreBodyAt.to_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    (h : SfAssemblyCoreBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m) :
    SfAssemblyCoreBodyAtLe cfg Ψ fvSt H R A F Δ lps k m := by
  rcases h with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch,
    hlp, hrlp, hng, hmem⟩
  exact ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj,
    ⟨hSt.1, hSt.2.1, hSt.2.2.1.2.2, hSt.2.2.2.1,
     fun p o a s d ls c hp hpy => Nat.le_of_lt (hSt.2.2.2.2.1 p o a s d ls c hp hpy),
     hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩

theorem SfAssemblyInvHCore.to_le {InBound bud env oc lkenv v okV cfg Ψ H Fr Δ lps k m}
    (h : SfAssemblyInvHCore (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvHCoreLe cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hp⟩ := h; ⟨fvSt, R, SfAssemblyCoreBodyAt.to_le hb, hp⟩

/-- `LocalCtx`-enriched `SfAssemblyInvH` (`SfAssemblyLctxInvH`): combines `SfAlgLctxInvAt`
(live `lkNameGenMem`, global `LkNameGenModel` freshness, `SfFVarStorePrefCoh`) with `hLc`, `hLu`,
`SfAssemblyHeapWf H`, and `headPin`, projecting directly to BOTH `SfAssemblyInvH` and
`SfAlgLctxInvAt`! -/
@[expose] def SfAssemblyLctxInvH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (H : LkHeapMap) (R : BitVec 64 → Nat)
    (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  SfAlgLctxInvAt cfg Ψ fvSt ng H (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m ∧
  (∀ (Δ0 : VLCtx) p, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ0.entries →
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0) ∧
  (∀ (Δ0 : VLCtx) p1 p2, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p1 Δ0.entries →
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p2 Δ0.entries → p1 = p2) ∧
  SfAssemblyHeapWf H ∧
  (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- Direct projection `SfAssemblyLctxInvH → SfAssemblyInvH` (`0` extra hypotheses!). -/
theorem SfAssemblyLctxInvH.to_assembly {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfAssemblyLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m := by
  rcases h with ⟨⟨_, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, _, hndV, hch, hlp, _, hng, _, _, _, _, _, hmem⟩, hLc, hLu, hw, hp⟩
  let R' : BitVec 64 → Nat := fun p => rcUnit dyn.head p + R p
  have hEq : (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R' p) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) := by
    funext p; simp only [R', rcFull]; omega
  exact ⟨fvSt, R', ⟨dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0,
    hEq.symm ▸ hrc, hEq.symm ▸ hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩,
    hw, hp⟩

/-- Direct projection `SfAssemblyLctxInvH → SfAssemblyInvHCore` (`0` extra hypotheses!). -/
theorem SfAssemblyLctxInvH.to_core {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R Fr Δ lps
    k m}
    (h : SfAssemblyLctxInvH (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H R Fr Δ lps k m) :
    SfAssemblyInvHCore cfg Ψ H Fr Δ lps k m := by
  rcases h with ⟨⟨_, dyn, cs, R_pin, ngPfx, ngIdx, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc,
    hRlive, hcs, hfl, hcompat, _, hndV, hch, hlp, hrlp, hng, _, _, _, _, _, hmem⟩, _, _, _, hp⟩
  have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R p) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) := by
    funext p; unfold rcFull; omega
  exact ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, ng.pfx, hdisj,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs0, hEq.symm ▸ hrc, hEq.symm ▸ hRlive⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩

/-! ## 3. Shared Non-LCtx Allocation, `LkHeapExt`, & `BorrowStepH`/`FreshOwnedH` Lemmas -/

/-- `LiveFootprint H (LkLiveObjAtH H)` implies `HeapClosed (H.insert p eo) (LkLiveObjAtH H)`
whenever `H p = none`! -/
theorem heapClosed_insert_old {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none) :
    HeapClosed (H.insert p eo) (LkLiveObjAtH H) := by
  intro q c hq hch
  rcases hq with rfl | hsc | ⟨oq, hoq⟩
  · rcases hch with ⟨_, _, _, ⟨h0, _, _⟩, _⟩ | ⟨_, ⟨h0, _, _⟩, _⟩ <;> exact absurd rfl h0
  · rcases hch with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      (rw [hsc] at hns; cases hns)
  · have hqp : q ≠ p := fun hEq => by rw [hEq, hfresh] at hoq; cases hoq
    rcases hch with ⟨tag, objs, sc, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩, hmem⟩ |
        ⟨es, ⟨_, _, ⟨o1, _, ho1, _, hpay⟩ | ⟨_, _, _, hp0, _⟩⟩, hmem⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte, hoq, Option.some.injEq] at ho1; subst ho1
      exact hnd q oq hoq c (by rw [hpay]; exact hmem)
    · cases hp0
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte, hoq, Option.some.injEq] at ho1; subst ho1
      exact hnd q oq hoq c (by rw [hpay]; exact hmem)
    · cases hp0

/-- Exact `LkHeapLeOn (LkLiveObjAtH H) (H.insert p eo) H` whenever `p ≠ 0#64 ∧ isTaggedScalar p =
false ∧ H p = none`! -/
theorem lkHeapLeOn_insert_back_live {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false) (hfresh : H p = none) :
    LkHeapLeOn (LkLiveObjAtH H) (H.insert p eo) H := by
  intro q o' hq ho'
  have hqp : q ≠ p := by
    intro hEq; subst hEq
    rcases hq with rfl | hsc | ⟨o0, ho0⟩
    · exact hp0 rfl
    · rw [hpNs] at hsc; cases hsc
    · rw [hfresh] at ho0; cases ho0
  simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho'
  exact ⟨o', ho', rfl, rfl, rfl, rfl⟩

/-- **Non-LCtx Single-Object Allocation Preserves `LiveVLCtxChainWfCastB` (`hLc` & `hLu`)**:
if `H.insert p eo` allocates a fresh node `p` that is NOT a `LocalCtx` cons node
(`¬ (eo.hdr.tag = 0#8 ∧ eo.hdr.other = 2#8)`), then EVERY `LiveVLCtxChainWfCastB` in `H.insert p eo`
already holds in `H`! -/
theorem liveVLCtxChainWfCastB_back_of_nonLctx {InBound bud env oc lkenv lps v}
    {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hfresh : H p = none) (hnot : ¬ (eo.hdr.tag = 0#8 ∧ eo.hdr.other = 2#8))
    {es : List (Option LkName × VLocalDecl)} {q : BitVec 64}
    (h : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.insert p eo) q es) :
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H q es := by
  have hliveQ : LkLiveObjAtH H q := by
    cases es with
    | nil => rw [h]; exact Or.inr (Or.inl (by decide))
    | cons entry rest =>
      rcases entry with ⟨fv?, decl⟩
      have hCtor :
          ∃ dp np sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty q 0 [dp, np] sc := by
        cases decl with
        | vlam _ =>
          rcases h with ⟨dp, np, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact ⟨dp, np, _, hc⟩
        | vlet _ _ =>
          rcases h with ⟨dp, np, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact ⟨dp, np, _, hc⟩
      rcases hCtor with ⟨dp, np, sc, _, _, ⟨o, ho, htg, hoth, _⟩ | ⟨_, hp', _⟩⟩
      · have hqp : q ≠ p := by
          intro hEq; subst hEq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
          subst ho
          exact hnot ⟨BitVec.eq_of_toNat_eq (by rw [htg]; rfl),
            BitVec.eq_of_toNat_eq (by rw [hoth]; rfl)⟩
        simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho
        exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp'
  exact liveVLCtxChainWfCastB_mono_on (lkHeapLeOn_insert_back_live hp0 hpNs hfresh)
    (heapClosed_insert_old hnd hfresh) hliveQ h

/-- **Unconditional `0`-`LkAllStuck` Leaf `FreshOwnedH`**:
if `H' = H.insert p eo` allocates a fresh leaf (`H p = none`, `eo.hdr.rc = 1#32`, all children
null or tagged scalar), then **`BorrowStepH S H H'` AND `FreshOwnedH H H' S p`** hold for ANY
`LiveFootprint H S` (ZERO `LkAllStuck H` required!)! -/
theorem freshOwnedH_of_leaf_alloc {H : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {eo : LkHeapObj} (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hfp : LiveFootprint H S) (hp0 : p ≠ 0#64)
    (hpNs : isTaggedScalar p = false) (hfresh : H p = none) (hrc1 : eo.hdr.rc = 1#32)
    (hsc : ∀ c ∈ eo.pay.children, c = 0#64 ∨ isTaggedScalar c = true) :
    BorrowStepH S H (H.insert p eo) ∧ FreshOwnedH H (H.insert p eo) S p :=
  have hfr := freshOwnedH_of_fresh_leaf hwf hnd hfp hp0 hpNs hfresh hrc1 hsc
  ⟨hfr.1, hfr⟩

/-- Unconditional `FreshOwnedH` for a null or tagged-scalar return value (`H' = H`). -/
theorem freshOwnedH_of_scalar {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hsc : r = 0#64 ∨ isTaggedScalar r = true) : FreshOwnedH H H S r := by
  have hIns : ∀ (S0 : BitVec 64 → Prop) (l1 l2 : List (BitVec 64)) (Hcur : LkHeapMap),
      LkHandlesSafe Hcur S0 (l1 ++ l2) → LkHandlesSafe Hcur S0 (l1 ++ r :: l2) := by
    intro S0 l1; induction l1 with
    | nil =>
      intro l2 Hcur hSafe H0 hwf0 hnd0 hext0
      refine ⟨hsc.elim Or.inl (Or.inr ∘ Or.inl), fun H' _ _ hst => ?_⟩
      have hnone : H0 r = none := by
        cases hr : H0 r with
        | none => rfl
        | some o =>
          rcases hsc with rfl | hs
          · exact False.elim ((hwf0 0#64 o hr).1 rfl)
          · rw [(hwf0 r o hr).2] at hs; cases hs
      have hExtStep : LkHeapExt H0 H' := by
        have hnrAll : ∀ q o0, H0 q = some o0 → ¬ HeapReach H0 (fun x => x = r) q := by
          intro q o0 hq0 hr
          have hnrU : ∀ {w}, HeapReach H0 (fun x => x = r) w → H0 w = none := by
            intro w hw; induction hw with
            | root hrt => subst hrt; exact hnone
            | step _ hc' ih' =>
              rcases hc' with ⟨_, _, _, ⟨_, _, ⟨o2, ho2, _⟩ | ⟨_, hp2, _⟩⟩, _⟩ |
                  ⟨_, ⟨_, _, ⟨o2, _, ho2, _⟩ | ⟨_, _, _, hp2, _⟩⟩, _⟩ <;>
                (try cases hp2) <;> (rw [ih'] at ho2; cases ho2)
          rw [hnrU hr] at hq0; cases hq0
        refine ⟨fun q o0 _ hq0 => ⟨o0, hst.2.2.1 q o0 hq0 (hnrAll q o0 hq0), rfl, rfl, rfl, rfl⟩,
          fun q o0 o' _ hq0 hq' hrc => ?_⟩
        have heq := hst.2.2.1 q o0 hq0 (hnrAll q o0 hq0)
        rw [heq] at hq'; cases hq'; exact hrc
      exact lkHandlesSafe_mono_ext (hext0.trans hExtStep) hSafe
    | cons a rest ih =>
      intro l2 Hcur hSafe H0 hwf0 hnd0 hext0
      obtain ⟨hd, hcont⟩ := hSafe H0 hwf0 hnd0 hext0
      have hnone : H0 r = none := by
        cases hr : H0 r with
        | none => rfl
        | some o =>
          rcases hsc with rfl | hs
          · exact False.elim ((hwf0 0#64 o hr).1 rfl)
          · rw [(hwf0 r o hr).2] at hs; cases hs
      have hReachDrop : ∀ q, H0 q ≠ none →
          HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: l2, p = x) q →
          HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ l2, p = x) q := by
        intro q hqNe hr
        have hNotR : ∀ {w}, HeapReach H0 (fun p => p = r) w → H0 w = none := by
          intro w hw; induction hw with
          | root hrt => subst hrt; exact hnone
          | step _ hc' ih' =>
            rcases hc' with ⟨_, _, _, ⟨_, _, ⟨o2, ho2, _⟩ | ⟨_, hp2, _⟩⟩, _⟩ |
                ⟨_, ⟨_, _, ⟨o2, _, ho2, _⟩ | ⟨_, _, _, hp2, _⟩⟩, _⟩ <;>
              (try cases hp2) <;> (rw [ih'] at ho2; cases ho2)
        have hSplit : ∀ {w}, HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: l2, p = x) w →
            HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ l2, p = x) w ∨
              HeapReach H0 (fun p => p = r) w := by
          intro w hw; induction hw with
          | root hrt =>
            rcases hrt with hs0 | ⟨x, hx, hxw⟩
            · exact Or.inl (TwoZoneReach.root (Or.inl hs0))
            · subst hxw
              rcases List.mem_append.mp hx with h1 | h2
              · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_left _ h1, rfl⟩))
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact Or.inr (TwoZoneReach.root rfl)
                · exact Or.inl (TwoZoneReach.root (Or.inr ⟨_, List.mem_append_right _ h2', rfl⟩))
          | step _ hch ih' =>
            exact ih'.elim (fun h1 => Or.inl (TwoZoneReach.step h1 hch))
              (fun h2 => Or.inr (TwoZoneReach.step h2 hch))
        exact (hSplit hr).resolve_right fun hrR => hqNe (hNotR hrR)
      have hStepEq : ∀ H', LkDecStep (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ l2, p = x))
          a H0 H' → LkDecStep (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: l2, p = x))
          a H0 H' := fun H' hst =>
        ⟨fun q o hq ho => hst.1 q o (hReachDrop q (by simp [ho]) hq) ho, hst.2⟩
      have hd' : LkDecDropSafe H0 (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ r :: l2, p = x)) a :=
        by
        rcases hd with rfl | hscA | hnr | ⟨eo, steps, hoa, hlast, hdrop⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hscA)
        · exact Or.inr (Or.inr (Or.inl hnr))
        · exact Or.inr (Or.inr (Or.inr ⟨eo, steps, hoa, hlast,
            lkWorklistDropOomSafe_mono_z hStepEq steps hdrop⟩))
      refine ⟨hd', fun H' hwf' hnd' hst => ih l2 H' (hcont H' hwf' hnd'
        ⟨LkHeapLeOn.anti (fun q hq =>
          heapReach_mono_root (fun x hx => hx.elim Or.inl fun ⟨y, hy, hyEq⟩ => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact Or.inr ⟨y, List.mem_append_left _ h1, hyEq⟩
            · exact Or.inr ⟨y, List.mem_append_right _ (List.mem_cons_of_mem _ h2), hyEq⟩) q hq)
          hst.1, hst.2⟩)⟩
  exact ⟨borrowStepH_refl S H, hsc.elim Or.inl (Or.inr ∘ Or.inl),
    fun S0 hs1 hs2 _ _ _ hSafe => hIns S0 hs1 hs2 H hSafe⟩

/-- Unpack `SfAssemblyCoreBodyAt` into `LkTwoZoneExtInv` + `LkAlgRcState` + repack continuity! -/
theorem sfAssemblyCoreBodyAt_unpack {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hFr : LkExtFramed A F)
    (hm : SfAssemblyCoreBodyAt cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx : BitVec 64) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
      LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + rcFull cfg.R_env R p))) H H' →
        LkAlgRcState cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest)
          m' →
        SfAssemblyCoreBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m')) := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch,
    hlp, hrlp, hng, hmem⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hndH := hSt.2.1; have hRlive := hSt.2.2.2.2.2.2.2
  refine ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt,
    by dsimp only [Frest]; fperm hmem, fun R' H' m' hleTot hSt' hm' => ?_⟩
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega))
    hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hng' := liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hng
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn ⟨hfpPinEnv.2, hfpPinEnv.1⟩ hlePinEnv
        (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot, R_loc] at hp ⊢; unfold rcFull; omega))
      hleEnv hx) (by dsimp only [Frest] at hm'; fperm hm')
  refine ⟨⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
    hlp', hrlp', hng', by fperm hmEnv⟩, fun h ⟨R0, hR0⟩ => ?_⟩
  have heq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [heq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

/-- Unpack `SfAssemblyCoreBodyAtLe` into `LkTwoZoneExtInv` + `LkAlgHeapInvLe` + repack! -/
theorem sfAssemblyCoreBodyAtLe_unpack {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hFr : LkExtFramed A F)
    (hm : SfAssemblyCoreBodyAtLe cfg Ψ fvSt H R A F Δ lps k m) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx : BitVec 64) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
      LkAlgHeapInvLe cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + rcFull cfg.R_env R p))) H H' →
        LkAlgHeapInvLe cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest)
          m' →
        SfAssemblyCoreBodyAtLe cfg Ψ fvSt H' R' A F Δ lps k m' ∧
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m')) := by
  rcases hm with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch,
    hlp, hrlp, hng, hmem⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hndH := hSt.2.1; have hRlive := hSt.2.2.2.2.2.2.2
  refine ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt,
    by dsimp only [Frest]; fperm hmem, fun R' H' m' hleTot hSt' hm' => ?_⟩
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega))
    hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hng' := liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hng
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn ⟨hfpPinEnv.2, hfpPinEnv.1⟩ hlePinEnv
        (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot, R_loc] at hp ⊢; unfold rcFull; omega))
      hleEnv hx) (by dsimp only [Frest] at hm'; fperm hm')
  refine ⟨⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
    hlp', hrlp', hng', by fperm hmEnv⟩, fun h ⟨R0, hR0⟩ => ?_⟩
  have heq : h = dyn.head :=
    Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  rw [heq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAlgAllCompiledEnv
#assert_std3 sfFullCompiledTcEnv
#assert_std3 sfFullCompiledTcMod
#assert_std3 sfAlgAll23TargetFns
#assert_std3 sfAlgAll25TargetFns
#assert_std3 sfFullTcExtEnv
#assert_std3 sfFullTcEnv
#assert_std3 sfFullCompiledTcEnv_sound
#assert_std3 sfAlgAllTargets_mem_lkSfFullMod
#assert_std3 sfAlgAll25Targets_mem_lkSfFullMod
#assert_std3 sfFullCompiledTcEnv_disjoint_fullRec
#assert_std3 sfFullCompiledTc_lift_ext
#assert_std3 sfAssemblyCore_lift_full
#assert_std3 lkTcStateLiveCert_lift_full
#assert_std3 sfAlgNatRec_lift_full
#assert_std3 sfAlgExpr_lift_full
#assert_std3 sfAlgLctx_lift_full
#assert_std3 sfAlgLevel_lift_full
#assert_std3 sfRem_lift_ext
#assert_std3 sfFullCompiledTc_envSub_full
#assert_std3 sfFullRec_envSub_full
#assert_std3 sfFullCompiledTcEnv_algNatRec
#assert_std3 sfFullCompiledTcEnv_algExpr
#assert_std3 sfFullCompiledTcEnv_algLctx
#assert_std3 sfFullCompiledTcEnv_algLevel
#assert_std3 SfUnifiedTcBodyAtLe
#assert_std3 SfAssemblyInvHLe
#assert_std3 SfUnifiedTcBodyAt.to_le
#assert_std3 SfUnifiedTcBodyAtLe.to_strict
#assert_std3 SfAssemblyInvH.to_le
#assert_std3 SfAssemblyInvHLe.to_strict
#assert_std3 SfAssemblyInvHLe.to_liveHeapInv
#assert_std3 SfAssemblyCoreBodyAt
#assert_std3 SfAssemblyCoreBodyAtLe
#assert_std3 SfAssemblyInvHCore
#assert_std3 SfAssemblyInvHCoreLe
#assert_std3 SfAssemblyCoreBodyAt.to_le
#assert_std3 SfAssemblyInvHCore.to_le
#assert_std3 SfAssemblyLctxInvH
#assert_std3 SfAssemblyLctxInvH.to_assembly
#assert_std3 SfAssemblyLctxInvH.to_core
#assert_std3 heapClosed_insert_old
#assert_std3 lkHeapLeOn_insert_back_live
#assert_std3 liveVLCtxChainWfCastB_back_of_nonLctx
#assert_std3 freshOwnedH_of_leaf_alloc
#assert_std3 freshOwnedH_of_scalar
#assert_std3 sfAssemblyCoreBodyAt_unpack
#assert_std3 sfAssemblyCoreBodyAtLe_unpack

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
