/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeGate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-3 Safe-Opaque & Arbitrary-Fuel Soundness Bridge (`MR 144` + `MR 149` -> `MR 145` + `MR 151`)

Arch-free top-level soundness bridge (`<= std3`, `0` open hypothesis structures, `0` ISA imports)
connecting our formally-verified V3 theorems directly onto the ACTUAL compiled C++0 functions of
`SimpleInductV3` (`MR 145`) and `KernelV3Opaque` (`MR 151`):

1. **Stage-3 `8 MiB` & `32 MiB` Stack-Budget Decoupling (`sfTcStackFuel_8MiB_v3_stage3_bounds`):**
   - `rdCap = 64` (`ndCap ∈ {0, 64, 256}`) and **`rdCap = 128`** (Stage-3 `KernelV3Opaque` default
     AND `SimpleInductV3` hard cap, `ndCap ∈ {0, 64}`) fit strictly inside **`8 MiB` (`8_388_608`
     B)** for **EVERY** dynamic fuel `fl : Nat` (`65536`, `262144`, `2^64 - 1`, UNBOUNDED `Nat`!).
   - `rdCap = 512` (`KernelV3Opaque` probe cap, `ndCap ∈ {0, 64}`) fits strictly inside `32 MiB`.
2. **Direct Plug-In into `MR 149` (`lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb`):**
   - `sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb` lifts ALL `6` compiled TypeChecker entry
     points (`lk_tc_{whnf,infer,check,ensure_sort,is_prop,is_def_eq}`) into BOTH `sfCanonΓ2` AND
     Pass-2 `sfCanonΓWithNb` for arbitrary `fl : Nat` (`0` `fl` in `maxB`!).
   - `lk_sf_v3o_all4_ad_mr149_compiled_stack_fuel_sound` plugs compiled
     `KernelV3Opaque.lk_sf_v3o_alloc_tc` + ALL `4` `lk_sf_v3o_ad_*` adapters directly onto
     `MR 149` (faithfully preserving `sfTcStackExt` / `noEta` / `M` / `rdCap` / `ndCap`
     preconditions 1:1!).
   - `lk_v3_ind_all5_tc_mr149_compiled_stack_fuel_sound` plugs compiled
     `SimpleInductV3.lk_sf_v3_alloc_tc_budget` + ALL `5` `SimpleInductV3.lk_v2_ind_tc_*` adapters
     directly onto `MR 149`!
3. **Direct Plug-In into `MR 144` (`lk_env_add_decl_safe_opaque_*`):**
   - `lk_sf_v3o_ad_is_def_eq_discharges_add_decl_op` verifies compiled `lk_sf_v3o_ad_is_def_eq`
     directly discharges `add_decl_tc_is_def_eq`'s exact contract `lkTcIsDefEqExtSpec`.
   - `lk_sf_v3o_gate_and_add_decl_safe_opaque_castB_sound`,
     `lk_sf_v3o_gate_and_add_decl_safe_opaque_gEnvInd_sound`, and
     `lk_sf_v3o_gate_and_add_decl_body_safe_opaque_v2_total_safe` chain compiled
     `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`XPost := False`, `0` leaks) directly into
     `MR 144` (`WFStd3CastB` + `TrEnvCastB` + `GEnvIndState` + `EnvModel` + `Sort 0..8`
     consistency for safe opaques like `String.Internal.append`!).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundLift
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeGate
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m => let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "UnivV3OpaqueBridgeTop leaked arch imports: {arch.toList}"

private abbrev t1 := [i64]
private abbrev t2 := [i64, i64]
private abbrev t3 := [i64, i64, i64]

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb

local macro "mlistV3" : tactic =>
  `(tactic| (repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem sfV3Tc6Disj_b :
    ((["lk_tc_whnf", "lk_tc_infer", "lk_tc_check", "lk_tc_ensure_sort",
       "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
        !(lkSfIndHelperSrc_fns.map Fn.name).contains n) &&
     (["lk_tc_whnf", "lk_tc_infer", "lk_tc_check", "lk_tc_ensure_sort",
       "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
        !(sf3aPostFns.map Fn.name).contains n) &&
     (["lk_tc_whnf", "lk_tc_infer", "lk_tc_check", "lk_tc_ensure_sort",
       "lk_tc_is_prop", "lk_tc_is_def_eq"].all fun n =>
        !(lkSfAdCbSrc_fns.map Fn.name).contains n)) = true := by
  t_kernel_rfl

private theorem not_mem_of_disj_v3 {xs : List String} {x : String} (h : xs.contains x = false) :
    x ∉ xs := fun hm => by
  have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht

public section

/-! ## 1. Stage-3 `8 MiB` & `32 MiB` Stack-Budget Decoupling & Clamping Bounds -/

/-- Exact Stage-3 stack-decoupled budget bounds (`0` `fl` dependence!):
- `rdCap = 64` (`ndCap ∈ {0, 64, 256}`) fits strictly inside `8 MiB` (`8_388_608` B).
- **`rdCap = 128`** (`KernelV3Opaque` default & `SimpleInductV3` hard cap, `ndCap ∈ {0, 64}`) fits
  strictly inside **`8 MiB`** (`≤ 7.54 MiB`) for **EVERY** `fl : Nat` (`65536`, `262144`,
  `2^64 - 1`).
- `rdCap = 512` (`KernelV3Opaque` probe cap, `ndCap ∈ {0, 64}`) fits strictly inside `32 MiB`.
- Both legacy fuel-coupled bounds at `fl = 65536` and `fl = 262144` exceed `8 MiB`. -/
theorem sfTcStackFuel_8MiB_v3_stage3_bounds :
    (sfTcNonRecDepth + kStackBudget 0 64 0 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 64 64 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 64 256 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 128 0 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 512 0 6 0) * 2048 ≤ 33554432 ∧
    (sfTcNonRecDepth + kStackBudget 0 512 64 6 0) * 2048 ≤ 33554432 ∧
    8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048 ∧
    8388608 < sfTcSoundBudgetC 0 * (262144 + 1) * 2048 := by
  decide

/-- Exact clamping & `rd = 0` budget summary for `KernelV3Opaque.lk_sf_v3o_alloc_tc`:
every `(mrd, fuel)` clamps into `max_rd ∈ [1, 512]` and `fuel ∈ [1, 262144]`, with `rd = 0` giving
`max_rd.toNat - 0 ≤ 512` (and `≤ 128`, fitting in `8 MiB`, whenever `mrd = 0` or `mrd ≤ 128`), and
exact preservation of `65536` and `262144` fuel. -/
theorem lk_sf_v3o_alloc_tc_clamped_budget_bounds (mrd fuel : BitVec 64) :
    1 ≤ (lkSfV3oClampMrd mrd).toNat ∧ (lkSfV3oClampMrd mrd).toNat ≤ 512 ∧
    (lkSfV3oClampMrd mrd).toNat - (0#64 : BitVec 64).toNat ≤ 512 ∧
    (mrd = 0#64 ∨ mrd.toNat ≤ 128 →
      (lkSfV3oClampMrd mrd).toNat - (0#64 : BitVec 64).toNat ≤ 128) ∧
    1 ≤ (lkSfV3oClampFuel fuel).toNat ∧ (lkSfV3oClampFuel fuel).toNat ≤ 262144 ∧
    lkSfV3oClampFuel 65536#64 = 65536#64 ∧
    lkSfV3oClampFuel 262144#64 = 262144#64 ∧
    lkSfV3oClampFuel (BitVec.ofNat 64 (2 ^ 64 - 1)) = 262144#64 := by
  obtain ⟨hM1, hM2⟩ := lkSfV3oClampMrd_bounds mrd
  obtain ⟨hF1, hF2⟩ := lkSfV3oClampFuel_bounds fuel
  refine ⟨hM1, hM2, by simp; omega, ?_, hF1, hF2,
    lkSfV3oClampFuel_in_range (by decide) (by decide),
    lkSfV3oClampFuel_in_range (by decide) (by decide), by decide⟩
  rintro (rfl | hle)
  · decide
  · by_cases h0 : mrd = 0#64
    · subst h0; decide
    · have hpos : 1 ≤ mrd.toNat := by
        cases Nat.eq_zero_or_pos mrd.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h0
        | inr hp => exact hp
      rw [lkSfV3oClampMrd_in_range hpos (by omega)]; simp; omega

/-- Exact clamping & `rd = 0` budget summary for `SimpleInductV3.lk_sf_v3_alloc_tc_budget`:
every `(mrd, fuel)` clamps into `max_rd ∈ [1, 128]` (ALWAYS fitting inside `8 MiB`!) and
`fuel ∈ [1, 65536]`, with `rd = 0` giving `max_rd.toNat - 0 ≤ 128`, preserving `65536` fuel
unclamped and capping `262144` / `2^64 - 1` to `65536`. -/
theorem lk_sf_v3_alloc_tc_budget_clamped_budget_bounds (mrd fuel : BitVec 64) :
    1 ≤ (lkSfV3IndClampMrd mrd).toNat ∧ (lkSfV3IndClampMrd mrd).toNat ≤ 128 ∧
    (lkSfV3IndClampMrd mrd).toNat - (0#64 : BitVec 64).toNat ≤ 128 ∧
    1 ≤ (lkSfV3IndClampFuel fuel).toNat ∧ (lkSfV3IndClampFuel fuel).toNat ≤ 65536 ∧
    lkSfV3IndClampFuel 65536#64 = 65536#64 ∧
    lkSfV3IndClampFuel 262144#64 = 65536#64 ∧
    lkSfV3IndClampFuel (BitVec.ofNat 64 (2 ^ 64 - 1)) = 65536#64 := by
  obtain ⟨hM1, hM2⟩ := lkSfV3IndClampMrd_bounds mrd
  obtain ⟨hF1, hF2⟩ := lkSfV3IndClampFuel_bounds fuel
  exact ⟨hM1, hM2, by simp; omega, hF1, hF2,
    lkSfV3IndClampFuel_in_range (by decide) (by decide), by decide, by decide⟩

/-! ## 2. Direct Plug-In into `MR 149` (`UnivTcStackFuelSoundTop`) for Arbitrary `fl` -/

section Mr149PlugIn
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- Lifts ALL `6` compiled TypeChecker entry points (`lk_tc_{whnf,infer,check,ensure_sort,is_prop,
is_def_eq}`) with `SpecMono` stack-guarded specs `sfStackBelowSpec ... (kBudget M fl 6 0 + 1)`
into BOTH `sfCanonΓ2` AND Pass-2 `sfCanonΓWithNb`, for **EVERY `fl : Nat`** (`65536`, `262144`,
`2^64 - 1`, UNBOUNDED `Nat`) inside the stack-only bound
`minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB` (`0` `fl` in
`maxB`!). -/
theorem sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (tc : BitVec 64) (M rdCap ndCap fl : Nat) (mdOf : BitVec 64 → Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB) :
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
    let Γ2 := sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro
    let Γnb := sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro
    (Γ2.Has "lk_tc_whnf" (Γs "lk_tc_whnf" t2 t1) ∧
     Γ2.Has "lk_tc_infer" (Γs "lk_tc_infer" t2 t1) ∧
     Γ2.Has "lk_tc_check" (Γs "lk_tc_check" t3 t1) ∧
     Γ2.Has "lk_tc_ensure_sort" (Γs "lk_tc_ensure_sort" t3 t1) ∧
     Γ2.Has "lk_tc_is_prop" (Γs "lk_tc_is_prop" t2 [i32]) ∧
     Γ2.Has "lk_tc_is_def_eq" (Γs "lk_tc_is_def_eq" t3 [i32])) ∧
    (Γnb.Has "lk_tc_whnf" (Γs "lk_tc_whnf" t2 t1) ∧
     Γnb.Has "lk_tc_infer" (Γs "lk_tc_infer" t2 t1) ∧
     Γnb.Has "lk_tc_check" (Γs "lk_tc_check" t3 t1) ∧
     Γnb.Has "lk_tc_ensure_sort" (Γs "lk_tc_ensure_sort" t3 t1) ∧
     Γnb.Has "lk_tc_is_prop" (Γs "lk_tc_is_prop" t2 [i32]) ∧
     Γnb.Has "lk_tc_is_def_eq" (Γs "lk_tc_is_def_eq" t3 [i32])) := by
  have hBsplit : minFloor + sfTcNonRecDepth * stepCost +
      kStackBudget M rdCap ndCap 6 0 * stepCost ≤ maxB := by rw [Nat.add_mul] at hB; omega
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro)
        (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q
        (fun _ _ _ _ => False) := fun ex hex _ _ _ he =>
    sfTcCompiledExtEnv_115_le_semAt deps api hL2Sub true ro hL1Le hΨM hΨLe (by omega) hex he
  have hL2Wrap : ∀ {fn inner : Fn}, fn ∈ lkTcCoreRecFns → inner ∈ lkTcCoreRecFns →
      sfTcStackReach inner.name = true → sfTcStackRank inner.name < sfTcStackRank fn.name →
      sfTcStackRank fn.name ≤ 6 →
      (∀ (Γ1 Γ2 : Env) (rd maxRd : BitVec 64) (nd : BitVec 32) (xs : Tup Val fn.as) (m : Mem 64)
          (Q1 Q2 : Post fn.rs),
        sfGuardExtOk tc rd maxRd nd M mdOf Γ1 Γ2 →
        sfGuardCallOk tc rd maxRd nd Γ1 Γ2 inner.name inner.as inner.rs →
        sfTcGuardMem tc rd maxRd nd m → sfTcArgOk tc fn.name fn.as xs →
        lkTcCoreStepEnv Γ1 fn.name fn.as fn.rs xs m Q1 (fun _ _ _ _ => False) →
        (∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') →
        lkTcCoreStepEnv Γ2 fn.name fn.as fn.rs xs m Q2 (fun _ _ _ _ => False)) →
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has fn.name
        (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
          fn.name fn.as fn.rs) := by
    intro fn inner hfn hinner hreachI hrkLt hrkLe hStepWrap xs m Q X
      ⟨rd, maxRd, nd, Q0, hg, harg, hrd, hnd, hQ, hbelow⟩
    obtain ⟨j, _, hrec⟩ := (lkTcFullRecBelow_iff _ _ _ _ _ _ _ _ _).mp hbelow
    cases j with
    | zero => exact hrec.elim
    | succ j' =>
      let B5 := minFloor + sfTcNonRecDepth * stepCost
      let K := kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
        (sfTcStackRank fn.name) 0
      have hKpos : 0 < K := kStackBudget_pos _ _ _ _ _
      have hKle : K ≤ kStackBudget M rdCap ndCap 6 0 :=
        kStackBudget_mono hrd hnd hrkLe (Nat.le_refl _)
      have hMulK := Nat.mul_le_mul_right stepCost hKle
      have hBfn : B5 + K * stepCost ≤ maxB := by omega
      have hSc : stepCost ≤ B5 + K * stepCost := by
        have := Nat.mul_le_mul_right stepCost hKpos; omega
      have hSub : B5 + K * stepCost - stepCost = B5 + (K - 1) * stepCost := by
        have h1 : K * stepCost = (K - 1) * stepCost + stepCost := by
          have hEq : K = (K - 1) + 1 := by omega
          exact (congrArg (· * stepCost) hEq).trans (Nat.succ_mul _ _)
        omega
      have hfnM : fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hfn
      have hinM : inner ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hinner
      refine sfCanonΓ2_of_l2Api api hL2Sub true ro (lkTcFullRecMod_fns_sub_l2 fn hfnM)
        (api.hbmono _ (B5 + K * stepCost) maxB hBfn _ _ _ xs m Q _
          (api.step (lkTcFullRecMod_fns_sub_l2 fn hfnM) (by omega) hSc hBfn ?_))
      rw [hSub]
      let Γ2 := semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro) (B5 + (K - 1) * stepCost)
      let Γ1 := lkTcFullStepPrev (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) j'
      refine lkTcFullRecMod_step_wp Γ2 Γ2 (fun _ _ _ _ _ _ _ h => h) fn hfnM xs m Q _ ?_
      refine (lkTcFullStepEnv_core hfn).mpr (hStepWrap Γ1 Γ2 rd maxRd nd xs m Q0 Q
        (sfGuardExtOk_of_stackExt hmd fun ex hex ys m0 P0 he =>
          api.hbmono _ B5 (B5 + (K - 1) * stepCost) (Nat.le_add_right _ _) _ _ _ ys m0 P0 _
            (hExt ex hex ys m0 P0 he))
        (fun ys m0 P0 hargI hgI hprev => by
          rcases hprev with ⟨_, hbelI⟩ | ⟨hsig, _⟩
          · obtain ⟨i, _, hiRec⟩ := (lkTcFullRecBelow_iff _ (j' + 1) _ _ _ _ _ _ _).mp hbelI
            have hKi : kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank inner.name) (sfTcFnArgMd mdOf inner.name inner.as ys) ≤ K - 1 :=
              Nat.le_sub_one_of_lt (kStackBudget_rank_lt hrkLt (sfTcFnArgMd_le hmd _ _ ys))
            have hMul1 := Nat.mul_le_mul_right stepCost hKi
            have hMul2 := Nat.mul_le_mul_right stepCost (Nat.sub_le K 1)
            have hBi : B5 + kStackBudget M (maxRd.toNat - rd.toNat) (sfTcNatDepthRem nd)
                (sfTcStackRank inner.name) (sfTcFnArgMd mdOf inner.name inner.as ys) * stepCost ≤
                maxB := by omega
            refine ⟨fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ P0 r m',
              api.hbmono _ _ (B5 + (K - 1) * stepCost) (by omega) _ _ _ ys m0 _ _
                (lkTcFullRecEnv_stack_le_semAt api (Nat.le_add_right _ _) hmd hExt i inner hinM
                  hreachI rd maxRd nd ys m0 P0 hgI hargI hBi hiRec),
              fun _ _ h => h⟩
          · obtain ⟨ex, hex, hE⟩ := List.mem_map.mp hsig
            have hnm : ex.name = inner.name := congrArg Prod.fst hE
            exact (lkTcFullRecExterns_no_internal ex hex (hnm ▸ List.mem_map_of_mem hinM)).elim)
        hg harg ((lkTcFullStepEnv_core hfn).mp hrec) hQ)
  have hWh2 := hL2Wrap (fn := lk_tc_whnf) (inner := lean__tc_whnf)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_whnf, lkTcWhnfSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hIn2 := hL2Wrap (fn := lk_tc_infer) (inner := lean__tc_infer)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_infer, lkTcInferSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hCh2 := hL2Wrap (fn := lk_tc_check) (inner := lean__tc_check)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, lp, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_check, lkTcCheckSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hEs2 := hL2Wrap (fn := lk_tc_ensure_sort) (inner := lean__tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, s, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_ensure_sort, lkTcEnsureSortSpec] at hstep ⊢
      exact cWrapExpE_g hext hcal hg hstep (fun _ => rfl) hQ
  have hIp2 := hL2Wrap (fn := lk_tc_is_prop) (inner := lean__tc_is_prop)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', e, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_is_prop, TypeChecker.EngineWpCore.lkTcIsPropSpec]
        at hstep ⊢
      exact cWrapExpB_g hext hcal hg hstep (fun _ => rfl) hQ
  have hDe2 := hL2Wrap (fn := lk_tc_is_def_eq) (inner := lean__tc_is_def_eq)
    (by dsimp only [lkTcCoreRecFns]; mlistV3) (by dsimp only [lkTcCoreRecFns]; mlistV3)
    rfl (by decide) (by decide)
    fun Γ1 Γ2 rd maxRd nd ⟨tc', t, s, ⟨⟩⟩ m Q1 Q2 hext hcal hg harg hstep hQ => by
      dsimp only [sfTcArgOk, sfTcIsLeanFn, sfTcIsLkFn] at harg; rcases harg with rfl
      dsimp only [lkTcCoreStepEnv, lk_tc_is_def_eq, TypeChecker.EngineWpCore.lkTcIsDefEqSpec]
        at hstep ⊢
      exact cWrapExpB_g hext hcal hg hstep (fun _ => rfl) hQ
  have hD := sfV3Tc6Disj_b
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hD
  have toNb : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      nm ∈ ["lk_tc_whnf", "lk_tc_infer", "lk_tc_check", "lk_tc_ensure_sort",
            "lk_tc_is_prop", "lk_tc_is_def_eq"] →
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has nm S →
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro).Has nm S :=
    fun {_nm _as _bs _S} hmem h xs m Q X hs =>
      sfCanonΓ_le_withNb deps bins ro _ _ _ xs m Q X
        (sfCanonΓ_of_L3bPre deps true ro _ _ _ xs m Q X
          (sfCanonΓ3bPre_of_Γ2 true ro
            (not_mem_of_disj_v3 (hD.1.1 _ hmem))
            (not_mem_of_disj_v3 (hD.1.2 _ hmem))
            (not_mem_of_disj_v3 (hD.2 _ hmem)) (h xs m Q X hs)))
  have hWh2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_whnf"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_whnf" t2 t1) := hWh2
  have hIn2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_infer"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_infer" t2 t1) := hIn2
  have hCh2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_check"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_check" t3 t1) := hCh2
  have hEs2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_ensure_sort"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_ensure_sort" t3 t1) := hEs2
  have hIp2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_is_prop"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_is_prop" t2 [i32]) := hIp2
  have hDe2' : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro).Has "lk_tc_is_def_eq"
      (sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
        "lk_tc_is_def_eq" t3 [i32]) := hDe2
  exact ⟨⟨hWh2', hIn2', hCh2', hEs2', hIp2', hDe2'⟩,
    ⟨toNb (by simp) hWh2', toNb (by simp) hIn2', toNb (by simp) hCh2',
     toNb (by simp) hEs2', toNb (by simp) hIp2', toNb (by simp) hDe2'⟩⟩

/-- **Master `KernelV3Opaque` (`MR 151`) × `MR 149` Arbitrary-Fuel Soundness Bridge:**
under the exact `MR 149` preconditions (`sfTcStackExt` framing, `.mdata` bound `M`, `noEta` /
`lk_induct_val_has_eta = 0#32`, `rdCap`, `ndCap`, and stack-only bound
`minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB` — `0` `fl` in
`maxB`!), plugs compiled **`KernelV3Opaque.lk_sf_v3o_alloc_tc.body`** AND **ALL `4` compiled
`KernelV3Opaque.lk_sf_v3o_ad_{check,ensure_sort,is_prop,is_def_eq}.body`** directly onto
`MR 149`'s `lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb` for **EVERY `fl : Nat`**
(including `65536`, `262144`, `2^64 - 1`, and unbounded `Nat`!). -/
theorem lk_sf_v3o_all4_ad_mr149_compiled_stack_fuel_sound
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (Γ : Env) (hSub : Env.le (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) Γ)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []} {S_free : Spec [i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hFrM : SpecMono S_free)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync) (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hAl : Γ.Has "lk_sf_v3o_alloc_tc"
      (lkSfV3AllocTcSpec lkSfV3oClampMrd lkSfV3oClampFuel S_sync S_mal S_init))
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    let S_alloc := lkSfV3AllocTcSpec lkSfV3oClampMrd lkSfV3oClampFuel S_sync S_mal S_init
    (∀ xs m Q X, S_alloc xs m Q X → Func.wp Γ lk_sf_v3o_alloc_tc.body xs m Q X) ∧
    (∀ fl : Nat,
      let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) ∧
      (∀ xs m Q X, lkSfAdExprCbSpec S_alloc (Γs "lk_tc_check" t3 t1) S_free 13#32 xs m Q X →
        Func.wp Γ lk_sf_v3o_ad_check.body xs m Q X) ∧
      (∀ xs m Q X, lkSfAdExprCbSpec S_alloc (Γs "lk_tc_ensure_sort" t3 t1) S_free 7#32 xs m Q X →
        Func.wp Γ lk_sf_v3o_ad_ensure_sort.body xs m Q X) ∧
      (∀ xs m Q X, lkSfV3oAdIsPropSpec S_alloc (Γs "lk_tc_is_prop" t2 [i32]) S_free xs m Q X →
        Func.wp Γ lk_sf_v3o_ad_is_prop.body xs m Q X) ∧
      (∀ xs m Q X, lkSfV3oAdIsDefEqSpec S_alloc (Γs "lk_tc_is_def_eq" t3 [i32]) S_free xs m Q X →
        Func.wp Γ lk_sf_v3o_ad_is_def_eq.body xs m Q X)) := by
  have hAll7 := lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb deps api hL2Sub bins ro hL1Le
    hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE
  have hAlM := lkSfV3AllocTcSpec_mono (clampMrd := lkSfV3oClampMrd) (clampFuel := lkSfV3oClampFuel)
    hSyM hMaM hInM
  refine ⟨lk_sf_v3o_alloc_tc_wp Γ hSyM hMaM hInM hSync hMal hInit hInc, fun fl => ?_⟩
  let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
  rcases sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb deps api hL2Sub bins ro hL1Le hΨM hΨLe
    tc M rdCap ndCap fl mdOf hmd hB with ⟨_, ⟨_, _, hCh0, hEs0, hIp0, hDe0⟩⟩
  have hChk : Γ.Has "lk_tc_check" (Γs "lk_tc_check" t3 t1) :=
    fun xs m Q X hs => hSub _ _ _ xs m Q X (hCh0 xs m Q X hs)
  have hEs : Γ.Has "lk_tc_ensure_sort" (Γs "lk_tc_ensure_sort" t3 t1) :=
    fun xs m Q X hs => hSub _ _ _ xs m Q X (hEs0 xs m Q X hs)
  have hIp : Γ.Has "lk_tc_is_prop" (Γs "lk_tc_is_prop" t2 [i32]) :=
    fun xs m Q X hs => hSub _ _ _ xs m Q X (hIp0 xs m Q X hs)
  have hDe : Γ.Has "lk_tc_is_def_eq" (Γs "lk_tc_is_def_eq" t3 [i32]) :=
    fun xs m Q X hs => hSub _ _ _ xs m Q X (hDe0 xs m Q X hs)
  exact ⟨(hAll7 fl).1, (hAll7 fl).2,
    lk_sf_v3o_ad_check_wp Γ hAlM sfStackBelowSpec_mono hFrM hAl hChk hMap hFree,
    lk_sf_v3o_ad_ensure_sort_wp Γ hAlM sfStackBelowSpec_mono hFrM hAl hEs hMap hFree,
    lk_sf_v3o_ad_is_prop_wp Γ hAlM sfStackBelowSpec_mono hFrM hAl hIp hMap hFree,
    lk_sf_v3o_ad_is_def_eq_wp Γ hAlM sfStackBelowSpec_mono hFrM hAl hDe hMap hFree⟩

/-- **Master `SimpleInductV3` (`MR 145`) × `MR 149` Arbitrary-Fuel Soundness Bridge:**
under the exact `MR 149` preconditions (`sfTcStackExt` framing, `.mdata` bound `M`, `noEta` /
`lk_induct_val_has_eta = 0#32`, `rdCap`, `ndCap`, and parametric stack-only bound
`hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB`, with `0`
`fl` in `maxB`, instantiating to `8 MiB` for `M = 0, rdCap ≤ 128, ndCap ≤ 64, minFloor = 0,
stepCost = 2048` via `sfTcStackFuel_8MiB_v3_stage3_bounds`) plus `v2EnvSub Γc Γ`, plugs compiled
**`SimpleInductV3.lk_sf_v3_alloc_tc_budget.body`** AND **ALL `5` compiled
`SimpleInductV3.lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}.body`** directly onto
`MR 149`'s `lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb` for **EVERY `fl : Nat`**
(including `65536`, `262144`, `2^64 - 1`, and unbounded `Nat`!), exporting
`Γ.Has "lk_tc_*" (Γs ...)` for all `5` inductive TC entrypoints (`whnf`, `infer`, `check`,
`ensure_sort`, `is_def_eq`)! -/
theorem lk_v3_ind_all5_tc_mr149_compiled_stack_fuel_sound
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : minFloor + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (Γ Γc : Env) (hsub : v2EnvSub Γc Γ)
    (hSubNb : Env.le (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) Γ)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync) (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    let S_alloc := lkSfV3AllocTcSpec lkSfV3IndClampMrd lkSfV3IndClampFuel S_sync S_mal S_init
    (∀ xs m Q X, S_alloc xs m Q X → Func.wp Γ lk_sf_v3_alloc_tc_budget.body xs m Q X) ∧
    (∀ xs m Q X, v3IndTcWhnfSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_whnf.body xs m Q X) ∧
    (∀ xs m Q X, v3IndTcInferSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_infer.body xs m Q X) ∧
    (∀ xs m Q X, v3IndTcCheckSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_check.body xs m Q X) ∧
    (∀ xs m Q X, v3IndTcEnsureSortSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_ensure_sort.body xs m Q X) ∧
    (∀ xs m Q X, v3IndTcIsDefEqSpec Γc xs m Q X →
      Func.wp Γ SimpleInductV3.lk_v2_ind_tc_is_def_eq.body xs m Q X) ∧
    (∀ fl : Nat,
      let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) (kBudget M fl 6 0 + 1)
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro) ∧
      Γ.Has "lk_tc_whnf" (Γs "lk_tc_whnf" t2 t1) ∧
      Γ.Has "lk_tc_infer" (Γs "lk_tc_infer" t2 t1) ∧
      Γ.Has "lk_tc_check" (Γs "lk_tc_check" t3 t1) ∧
      Γ.Has "lk_tc_ensure_sort" (Γs "lk_tc_ensure_sort" t3 t1) ∧
      Γ.Has "lk_tc_is_def_eq" (Γs "lk_tc_is_def_eq" t3 [i32])) := by
  have hAll7 := lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb deps api hL2Sub bins ro hL1Le
    hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE
  refine ⟨lk_sf_v3_alloc_tc_budget_wp Γ hSyM hMaM hInM hSync hMal hInit hInc,
    lk_v3_ind_tc_whnf_wp hsub, lk_v3_ind_tc_infer_wp hsub, lk_v3_ind_tc_check_wp hsub,
    lk_v3_ind_tc_ensure_sort_wp hsub, lk_v3_ind_tc_is_def_eq_wp hsub, fun fl => ?_⟩
  rcases sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb deps api hL2Sub bins ro hL1Le hΨM hΨLe
    tc M rdCap ndCap fl mdOf hmd hB with ⟨_, ⟨hWh0, hIn0, hCh0, hEs0, _, hDe0⟩⟩
  exact ⟨(hAll7 fl).1, (hAll7 fl).2,
    fun xs m Q X hs => hSubNb _ _ _ xs m Q X (hWh0 xs m Q X hs),
    fun xs m Q X hs => hSubNb _ _ _ xs m Q X (hIn0 xs m Q X hs),
    fun xs m Q X hs => hSubNb _ _ _ xs m Q X (hCh0 xs m Q X hs),
    fun xs m Q X hs => hSubNb _ _ _ xs m Q X (hEs0 xs m Q X hs),
    fun xs m Q X hs => hSubNb _ _ _ xs m Q X (hDe0 xs m Q X hs)⟩

end Mr149PlugIn

/-! ## 3. Direct Plug-In into `MR 144` (`lk_env_add_decl` Safe-Opaque Soundness & Total Safety) -/

/-- Compiled `KernelV3Opaque.lk_sf_v3o_ad_is_def_eq` directly discharges `add_decl_tc_is_def_eq`'s
exact contract `lkTcIsDefEqExtSpec Ψ` (showing `r = 2#32` on OOM/error is always paired with
`*out_err ≠ 0#32`, and when `*out_err = 0#32`, `r ≠ 0#32` reflects exact TC defeq!). -/
theorem lk_sf_v3o_ad_is_def_eq_discharges_add_decl_op (Γ : Env) (Ψ : CodeSpecEnv)
    {S_alloc : Spec [i64, i64, i64, i32] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hDeqM : SpecMono S_deq) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v3o_alloc_tc" S_alloc) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free)
    {rt opsRaw envRaw tP sP pDE ctxRaw : BitVec 64} {safety es0 : BitVec 32}
    {Rops : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, .bool, i32]}
    (hΨDE : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v3o_ad_is_def_eq.body xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hm : (cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) es0 ⋆ Rops) m)
    (hPre : ∀ mw, (cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ Rops) mw →
      lkSfV3oAdIsDefEqSpec S_alloc S_deq S_free (ctxRaw, envRaw, safety, tP, sP, opsRaw + 48#64, ())
        mw (fun (r, ()) m1 => ∃ (es1 : BitVec 32) (R1 : Mem 64 → Prop),
          (cell (t := i32) (opsRaw + 48#64) es1 ⋆ R1) m1 ∧
          if es1 ≠ 0#32 then Q (false, false, es1, ()) m1
          else Q (true, decide (r ≠ 0#32), 0#32, ()) m1)
        (fun _ _ _ _ => False)) :
    lkTcIsDefEqExtSpec Ψ (rt, opsRaw, envRaw, safety, tP, sP, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcIsDefEqExtSpec]
  refine ⟨pDE, ctxRaw, es0, Rops, hm, fun mw hmw => ?_⟩
  have hwp := lk_sf_v3o_ad_is_def_eq_wp Γ hAlM hDeqM hFrM hAlloc hDeq hMap hFree
    (ctxRaw, envRaw, safety, tP, sP, opsRaw + 48#64, ()) mw _ (fun _ _ _ _ => False) (hPre mw hmw)
  exact ⟨_, hΨDE _ _ _ _ hwp, fun _ _ h1 => h1⟩

/-- **End-to-End Compiled `lk_sf_v3o_check_std3_decl` -> `MR 144`
`lk_env_add_decl_safe_opaque_castB_sound`:**
runs compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`XPost := False`, `0` leaks) on an
opaque declaration satisfying `LkDeclGuardOk maxDepth (.opaqueDecl ov)` (`M = 0`), proves acceptance
(`rcGate = 1#32`) yields `LkSafeOpaqueOk maxDepth ov`, and plugs directly into `MR 144`'s
`lk_env_add_decl_safe_opaque_castB_sound` (preserving `WFStd3CastB` + `TrEnvCastB` + non-unfolding
semantics!). -/
theorem lk_sf_v3o_gate_and_add_decl_safe_opaque_castB_sound
    {maxDepth : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γg Γext : Env}
    {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    (hSc : Γg.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γg.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γg.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γg.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γg.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γg.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γg.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {ov : LkOpaqueVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {okVal : List Nat → Prop}
    (hrt : rt ≠ 0#64) (henv : envPtr ≠ 0#64) (hdecl : declPtr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envPtr envD) (hLive : LiveDeclIn st.1 declPtr (.opaqueDecl ov))
    (hGuard : LkDeclGuardOk maxDepth (.opaqueDecl ov))
    (hmGate : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆ R) m)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.opaqueDecl ov))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m) (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wp Γg lk_sf_v3o_check_std3_decl.body (rt, pool, envPtr, declPtr, ()) m
      (fun (rcGate, ()) mGate =>
        mGate = m ∧ (rcGate = 0#32 ∨ rcGate = 1#32) ∧
        (rcGate = 1#32 →
          LkSafeOpaqueOk maxDepth ov ∧
          Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
            (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) mGate
            (fun (rc, ()) m' => Q (rc, ()) m' ∧
              (rc = 0#32 → sfV3OpaqueCastBPost budSub bud oc den env lkenv envPtr ov okVal m'))
            (fun _ _ _ _ => False)))
      (fun _ _ _ _ => False) := by
  refine lk_sf_v3o_check_std3_decl_sound Γg hSc hDk hGet hOpqU hQTag hS1 hV2
    hrt henv hdecl hEnv hLive hGuard hmGate fun rc st' ex m' hrc hnq _ _ _ _ hopq _ => ?_
  obtain ⟨hNe2, _, _, hmEq⟩ := hnq (fun h => by cases h)
  have hrc01 : rc = 0#32 ∨ rc = 1#32 := by
    rcases hrc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hNe2
  refine ⟨hmEq, hrc01, fun h1 => ?_⟩
  have hSafe : LkSafeOpaqueOk maxDepth ov := (hopq ov rfl).mp h1
  subst hmEq
  exact ⟨hSafe, lk_env_add_decl_safe_opaque_castB_sound hΨm hcs htr hal hSafe htc hLvlB
    hpay hDen hPre⟩

/-- **End-to-End Compiled `lk_sf_v3o_check_std3_decl` -> `MR 144`
`lk_env_add_decl_safe_opaque_gEnvInd_sound` (`Sort 0..8` Consistency!):**
runs compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`XPost := False`, `0` leaks) on a
depth/M=0-guarded opaque declaration (such as `String.Internal.append`), proves acceptance
(`rcGate = 1#32`) yields `LkSafeOpaqueOk maxDepth ov`, and chains directly into `MR 144`'s
`lk_env_add_decl_safe_opaque_gEnvInd_sound`, delivering `WFStd3CastB`, `TrEnvCastB`,
`GEnvIndState`, `EnvModel`, AND `Sort 0..8` consistency (`¬ ∃ t, HasTypeB ... t False`)! -/
theorem lk_sf_v3o_gate_and_add_decl_safe_opaque_gEnvInd_sound
    {maxDepth : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γg Γext : Env}
    {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    (hSc : Γg.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γg.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γg.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γg.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γg.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γg.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γg.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {ov : LkOpaqueVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {okVal : List Nat → Prop}
    (hrt : rt ≠ 0#64) (henv : envPtr ≠ 0#64) (hdecl : declPtr ≠ 0#64)
    (hEnv : sfSafeEnvInv st envPtr envD) (hLive : LiveDeclIn st.1 declPtr (.opaqueDecl ov))
    (hGuard : LkDeclGuardOk maxDepth (.opaqueDecl ov))
    (hmGate : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆ R) m)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.opaqueDecl ov))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m) (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False))
    (S : GEnvIndState boundedHierarchy8 bud env)
    {M : ConstInterp boundedHierarchy8} (hM : EnvModel boundedHierarchy8 bud env M)
    (hNotIndTy : ∀ ty',
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' →
      ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = lkNameToVName ov.toConstantVal.name →
        ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBCheck : ∀ ty' val',
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' →
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' →
      (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
        HasTypeB (fun k => k ≤ 8) bud env ov.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] val' ty') ∧
      (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
        ∃ u, u.WF ov.toConstantVal.levelParams.length ∧ u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeSynB (fun k => k ≤ 8) bud env ov.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] ty' (.sort u))) :
    Func.wp Γg lk_sf_v3o_check_std3_decl.body (rt, pool, envPtr, declPtr, ()) m
      (fun (rcGate, ()) mGate =>
        mGate = m ∧ (rcGate = 0#32 ∨ rcGate = 1#32) ∧
        (rcGate = 1#32 →
          LkSafeOpaqueOk maxDepth ov ∧
          Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
            (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) mGate
            (fun (rc, ()) m' => Q (rc, ()) m' ∧
              (rc = 0#32 →
                let nm := lkNameToVName ov.toConstantVal.name
                let uv := ov.toConstantVal.levelParams.length
                ∃ (lkenv' : LkEnv) (ty' val' : VExpr),
                  let env' := env.addConstRaw nm ⟨uv, ty'⟩
                  let budSub' := budSafeOpaque budSub nm okVal
                  let bud' := budSafeOpaque bud nm okVal
                  let M' := M.update nm (fun us =>
                    evalExpr boundedHierarchy8 M (fun i => us.getD i 0) [] val')
                  den.denEnv m' envPtr lkenv' ∧ lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
                  WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
                  TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
                  Nonempty (GEnvIndState boundedHierarchy8 bud' env') ∧
                  EnvModel boundedHierarchy8 bud' env' M' ∧
                  (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                    M.val stdFalseName [] = boundedHierarchy8.propFalse →
                    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                      (.const stdFalseName []))))
            (fun _ _ _ _ => False)))
      (fun _ _ _ _ => False) := by
  refine lk_sf_v3o_check_std3_decl_sound Γg hSc hDk hGet hOpqU hQTag hS1 hV2
    hrt henv hdecl hEnv hLive hGuard hmGate fun rc st' ex m' hrc hnq _ _ _ _ hopq _ => ?_
  obtain ⟨hNe2, _, _, hmEq⟩ := hnq (fun h => by cases h)
  have hrc01 : rc = 0#32 ∨ rc = 1#32 := by
    rcases hrc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hNe2
  refine ⟨hmEq, hrc01, fun h1 => ?_⟩
  have hSafe : LkSafeOpaqueOk maxDepth ov := (hopq ov rfl).mp h1
  subst hmEq
  exact ⟨hSafe, lk_env_add_decl_safe_opaque_gEnvInd_sound hΨm hcs htr hal hSafe htc hLvlB
    hpay hDen hPre S hM hNotIndTy hBCheck⟩

/-- **End-to-End Compiled `lk_sf_v3o_check_std3_decl` -> `MR 144`
`lk_env_add_decl_body_safe_opaque_v2_total_safe`:**
chains compiled `KernelV3Opaque.lk_sf_v3o_check_std3_decl.body` (`XPost := False`, `0` leaks)
directly into `MR 144`'s total-memory-safety theorem for compiled `lk_env_add_decl.body` (`XPost :=
False`, `0` leaks) on safe `LK_DECL_OPAQUE`! -/
theorem lk_sf_v3o_gate_and_add_decl_body_safe_opaque_v2_total_safe
    (ro : RoState) (Γg Γ : Env) {maxDepth : Nat}
    {Ψ : CodeSpecEnv} {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_chk S_es : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_free : Spec [i64] []} {S_st : Spec [i64, i64] [i32]}
    {S_upd : Spec [i64, i64, i64, i64] [i32]} {S_quot : Spec [i64, i64, i64] [i32]}
    {rt pool envRaw stRaw ctxRaw opsRaw declPtr pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {ov : LkOpaqueVal} {st : DecodeSt} {restRoots : Bag}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {F_frame : Mem 64 → Prop} {m : Mem 64}
    (hSc : Γg.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γg.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γg.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpqU : Γg.Has "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24))
    (hQTag : Γg.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hS1 : Γg.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hV2 : Γg.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hGuard : LkDeclGuardOk maxDepth (.opaqueDecl ov))
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw tcData)
    (hden : lkDecodeModel.denDecl st declPtr (.opaqueDecl ov))
    (hrootD : 0 < restRoots declPtr)
    (hopsLive : lkDecodeModel.rawLive st opsRaw 56 oCap)
    (hAllocSafe : sfV3OpaqueAllocSafe rt envRaw stRaw ctxRaw envData S_alloc S_free)
    (hChkSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
      (fun H p => ∃ lps, LiveLpsIn H p lps) S_chk)
    (hEsSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
      (fun H p => ∃ e, LiveExprIn H p e) S_es)
    (hDeqSafe : sfV3OpaqueDeqSafe rt envRaw stRaw ctxRaw envData S_deq)
    (hStSafe : sfV3OpaqueStSafe rt S_st) (hUpdSafe : sfV3OpaqueUpdSafe rt envRaw S_upd)
    (hm : (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st bagEmpty envData tcData restRoots ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m)
    (hAlM : SpecMono S_alloc) (hChkM : SpecMono S_chk) (hEsM : SpecMono S_es)
    (hDeqM : SpecMono S_deq) (hFrM : SpecMono S_free) (hStM : SpecMono S_st)
    (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hChk : Γ.Has "lk_tc_check" S_chk)
    (hEs : Γ.Has "lk_tc_ensure_sort" S_es) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free)
    (hLean : Γ.Has "lean__add_decl" (sfV3OpaqueLeanAddDeclSpec Ψ S_st S_upd S_quot))
    (hΨChkBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_check.body xs m0 Q0 X0 →
      Ψ pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨESBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_ensure_sort.body xs m0 Q0 X0 →
      Ψ pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨDEBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_is_def_eq.body xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0) :
    Func.wp Γg lk_sf_v3o_check_std3_decl.body (rt, pool, envRaw, declPtr, ()) m
      (fun (rcGate, ()) mGate =>
        mGate = m ∧ (rcGate = 0#32 ∨ rcGate = 1#32) ∧
        (rcGate = 1#32 →
          LkSafeOpaqueOk maxDepth ov ∧
          Func.wpRoInd ro Γ Ψ lk_env_add_decl.body (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ())
            mGate (sfV3OpaquePost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              cCap oCap ov st restRoots F_frame) (fun _ _ _ _ => False)))
      (fun _ _ _ _ => False) := by
  have hmG : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag restRoots)) ⋆
      envData.mem st envRaw ⋆
      (tcData.mem st stRaw rt 0#64 envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)) m := by
    have hm1 := hm
    unfold sfV3OpaqueCoreMem at hm1
    rw [bagAdd_empty_left] at hm1
    fperm hm1
  refine lk_sf_v3o_check_std3_decl_sound Γg hSc hDk hGet hOpqU hQTag hS1 hV2
    hrtNe henvNe hden.1 hEnv hden.2 hGuard hmG fun rc st' ex m' hrc hnq _ _ _ _ hopq _ => ?_
  obtain ⟨hNe2, _, _, hmEq⟩ := hnq (fun h => by cases h)
  have hrc01 : rc = 0#32 ∨ rc = 1#32 := by
    rcases hrc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hNe2
  refine ⟨hmEq, hrc01, fun h1 => ?_⟩
  have hSafe : LkSafeOpaqueOk maxDepth ov := (hopq ov rfl).mp h1
  subst hmEq
  exact ⟨hSafe, lk_env_add_decl_body_safe_opaque_v2_total_safe hrtNe henvNe hSafe hEnv hTc hden
    hrootD hopsLive hAllocSafe hChkSafe hEsSafe hDeqSafe hStSafe hUpdSafe hm ro Γ
    hAlM hChkM hEsM hDeqM hFrM hStM hUpdM hQM hAlloc hChk hEs hDeq hMap hFree hLean
    hΨChkBody hΨESBody hΨDEBody⟩

#assert_std3 sfTcStackFuel_8MiB_v3_stage3_bounds
#assert_std3 lk_sf_v3o_alloc_tc_clamped_budget_bounds
#assert_std3 lk_sf_v3_alloc_tc_budget_clamped_budget_bounds
#assert_std3 sfStackBelowSpec_has_all6_sfCanonΓ2_and_withNb
#assert_std3 lk_sf_v3o_all4_ad_mr149_compiled_stack_fuel_sound
#assert_std3 lk_v3_ind_all5_tc_mr149_compiled_stack_fuel_sound
#assert_std3 lk_sf_v3o_ad_is_def_eq_discharges_add_decl_op
#assert_std3 lk_sf_v3o_gate_and_add_decl_safe_opaque_castB_sound
#assert_std3 lk_sf_v3o_gate_and_add_decl_safe_opaque_gEnvInd_sound
#assert_std3 lk_sf_v3o_gate_and_add_decl_body_safe_opaque_v2_total_safe

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop
