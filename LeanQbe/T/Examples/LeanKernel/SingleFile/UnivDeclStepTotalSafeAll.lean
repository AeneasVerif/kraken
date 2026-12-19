/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Plain-Mode Per-Declaration Total Safety Capstone & Arena Snap-In
(`SingleFile/UnivDeclStepTotalSafeAll`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` capstone discharging `SfDeclStepTotalSafe` for real compiled `lk_sf_check_decl_hooks`
(`lkSfCheckDeclHooksSpec`) inside `sf3bEnvAt ... sf3bPreDeclsHooks` and snapping it directly into:
1. **`sf3b_has_check_decl_hooks_total_safe`**: lifts real compiled `lk_sf_check_decl_hooks` into
   `sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks` backed by
   `sf3b_has_env_add_decl_ext`.
2. **`sfDeclStepTotalSafe_plain_checkDeclHooks`**: unconditionally discharges
   `SfDeclStepTotalSafe S_decl (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty rt 0#64
   sfPlainHookInv (fun _ => False)` from `SfTcCoreTotalSafe` + `SfAddDeclLeafTotalSafe` +
   `SfAdCbAddrs` + `SfIndCbAddrs` (covering ALL 7 declaration kinds, OOM rollbacks, rejected
   declarations, arbitrary `rm.delCap ≥ 0`, and `.quotDecl` with `quotInit = false`/`true`!).
3. **`lkSfPlainArenaSpec_univ_total_safe_of_core_leaf`**: snaps directly into `SF-E2b`'s
   `lkSfPlainArenaSpec_univ_total_safe_dom` with ZERO `hEnvInit` / `hTcInit` / `hStep` obligations!
4. **`lk_sf_check_arena_native_plain_hbody_castB_total_of_core_leaf`** &
   **`lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total_of_core_leaf`**: snap directly
   into `SF-E2b` & `SF-E2c`'s top-level `hbody_castB` bridges, completely discharging `hDeclOut`,
   `hOutM`, `hEnvInit`, `hTcInit`, AND `hSafeOut`! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Env.Spec Env.QuotProofs Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy Spec.TcEnvMetaCastCore
open Kernel Wp ByteSemBridge FullWpBadHdr FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open NativeBinWp
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivAddDeclIndWpBase UnivAddDeclIndWp UnivSingleFileDeclLoop UnivSingleFileTopWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivDeclStepTotalSafeAddDecl

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeAll leaked arch imports: {arch.toList}"

private theorem not_mem_of_contains_false_all {a : Sym} {l : List Sym}
    (h : l.contains a = false) : a ∉ l := fun hm => by
  have ht : l.contains a = true := List.contains_iff_mem.mpr hm
  rw [ht] at h; cases h

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. Real Compiled `lk_sf_check_decl_hooks` Spec & `sf3bEnvAt` Lifter -/

/-- Exact total-safety `lk_sf_check_decl_hooks` specification backed by `lkEnvAddDeclExtSpec`. -/
abbrev lkSfCheckDeclHooksTotalSafeSpec (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState)
    (S_st : Spec [i64, i64] [i32]) (S_upd : Spec [i64, i64, i64, i64] [i32])
    (S_quot : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
    (lkEnvAddDeclExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      S_st S_upd S_quot)

theorem lkSfCheckDeclHooksTotalSafeSpec_mono {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState}
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot) :
    SpecMono (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      S_st S_upd S_quot) :=
  lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkEnvAddDeclExtSpec_mono _ hStM hUpdM hQM)

/-- Lift real compiled `lk_sf_check_decl_hooks` directly into
`sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks`! -/
theorem sf3b_has_check_decl_hooks_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hSt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" S_st)
    (hUpd : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single" S_upd)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" S_quot) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        S_st S_upd S_quot) := by
  have hAddDecl := sf3b_has_env_add_decl_ext deps modeV ro hL1Le hndRt hStM hUpdM hQM hSt hUpd hQuot
  have hMal : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "c0_mheap_malloc" c0MheapMallocSpec :=
    sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
  have hFree : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "c0_mheap_free" c0MheapFreeSpec :=
    sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
      (not_mem_of_contains_false_all (by t_kernel_rfl))
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  have hAdM := lkEnvAddDeclExtSpec_mono
    (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) hStM hUpdM hQM
  have hM := lkSfCheckDeclHooksSpec_mono (ro := ro) c0MheapMallocSpec_mono_d2
    c0MheapFreeSpec_mono_d2 hAdM
  unfold sf3bEnvAt sf3bPreDeclsHooks
  exact foldFnEnv_has_of_wpRoInd_split hxb
    (not_mem_of_contains_false_all (by t_kernel_rfl))
    (fun xs m Q hs => lk_sf_check_decl_hooks_wp ro _ _
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM hMal hFree hAddDecl xs m Q _ hs)
    (fun _ _ _ _ _ h => hM _ _ _ _ _ _ h fun _ _ hr => hr)

/-! ## 2. Master Plain-Mode `SfDeclStepTotalSafe` Theorem & Monotonicity -/

/-- **Master Plain-Mode `SfDeclStepTotalSafe` (`sfDeclStepTotalSafe_plain_checkDeclHooks`):**
proves `SfDeclStepTotalSafe` for real compiled `lk_sf_check_decl_hooks`
(`lkSfCheckDeclHooksTotalSafeSpec`) on `(fun _ => True)` (`∀ d, SfSupportedDecl d → ...`),
`sfSafeEnvInv`, `sfSafeTcInv`, and `sfPlainHookInv`! -/
theorem sfDeclStepTotalSafe_plain_checkDeclHooks {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro) {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (leaf : SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        leaf.S_st leaf.S_upd leaf.S_quot)
      (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty rt 0#64 sfPlainHookInv (fun _ => False) :=
  sfDeclStepTotalSafe_of_checkDeclHooks
    (lkEnvAddDeclExtSpec_mono _ leaf.hStM leaf.hUpdM leaf.hQM) addrs
    (sfAddDeclStepTotalSafe_of_core_leaf deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      addrs iAddrs core leaf)

/-! ## 3. Direct Snap-Ins into `SF-E2b` & `SF-E2c` Arena Capstones -/

/-- Direct snap-in into `SF-E2b`'s `lkSfPlainArenaSpec_univ_total_safe_dom`: eliminates `hEnvInit`,
`hTcInit`, `hStep`, AND `hDeclM` completely! -/
theorem lkSfPlainArenaSpec_univ_total_safe_of_core_leaf {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hFileNe : (inBufs[0]!).1 ≠ 0#64)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro (scrBufs[0]!).1)
    (leaf : SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) (scrBufs[0]!).1) :
    lkSfPlainArenaSpec lkTcStateDestroyExtSpec
      (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        leaf.S_st leaf.S_upd leaf.S_quot)
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun _ _ => True) (fun _ _ _ _ => False) :=
  lkSfPlainArenaSpec_univ_total_safe_dom hSlabFit
    (lkSfCheckDeclHooksTotalSafeSpec_mono leaf.hStM leaf.hUpdM leaf.hQM)
    hsz hin hscr hnwi hm hFileNe (fun _ _ _ _ => trivial)
    sfSafeEnvInv_empty sfSafeTcInv_init
    (sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
      addrs iAddrs core leaf)

/-- Direct snap-in into `SF-E2b`'s `lk_sf_check_arena_native_plain_hbody_castB_total`:
eliminates `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, AND `hSafeOut` completely! -/
theorem lk_sf_check_arena_native_plain_hbody_castB_total_of_core_leaf
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hStHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" S_st)
    (hUpdHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single" S_upd)
    (hQuotHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" S_quot)
    (hCoreAll : ∀ rt, rt ≠ 0#64 →
      SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hLeafAll : ∀ rt, rt ≠ 0#64 →
      ∃ lf : SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt,
        lf.S_st = S_st ∧ lf.S_upd = S_upd ∧ lf.S_quot = S_quot)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
          S_st S_upd S_quot)
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn
        (fun d => ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d)
        sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfDriverNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_hbody_castB_total deps api hL2Sub modeV ro hL1Le hndRt
    (by omega) (by omega) hSlabFit hInM
    (lkSfCheckDeclHooksTotalSafeSpec_mono hStM hUpdM hQM)
    (sf3b_has_check_decl_hooks_total_safe deps modeV ro hL1Le hndRt hStM hUpdM hQM
      hStHas hUpdHas hQuotHas)
    hsz hin hscr hnwi hm hStep sfSafeEnvInv_empty sfSafeTcInv_init hSafeIn
    fun slabPtr envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m hrtNe => by
      obtain ⟨lf, h1, h2, h3⟩ := hLeafAll slabPtr hrtNe
      rw [← h1, ← h2, ← h3]
      exact sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
        addrs iAddrs (hCoreAll slabPtr hrtNe) lf envRaw stRaw declPtr d st restRoots hBag envData
        tcData F_frame m hrtNe

/-- Direct snap-in into `SF-E2c`'s `lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total`:
eliminates `hOutM`, `hDeclOut`, `hEnvInit`, `hTcInit`, AND `hSafeOut` completely! -/
theorem lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total_of_core_leaf
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (addrs : SfAdCbAddrs ro) (iAddrs : SfIndCbAddrs ro)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hStHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" S_st)
    (hUpdHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single" S_upd)
    (hQuotHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" S_quot)
    (hCoreAll : ∀ rt, rt ≠ 0#64 →
      SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hLeafAll : ∀ rt, rt ≠ 0#64 →
      ∃ lf : SfAddDeclLeafTotalSafe (sfCanonΓL1 lkSfRtLiveMod ro) rt,
        lf.S_st = S_st ∧ lf.S_upd = S_upd ∧ lf.S_quot = S_quot)
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64)
    {S_declIn : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hInM : SpecMono S_declIn)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbi slabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn
        (lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
          S_st S_upd S_quot)
        slabPtr 0#64 stRaw envRaw declsPtr 0#64)
    (hSafeIn : ∀ slabPtr,
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty
        slabPtr 0#64 sfPlainHookInv (fun _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbi slabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbi slabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total deps api hL2Sub modeV ro hL1Le hndRt
    (by omega) (by omega) hSlabFit hInM
    (lkSfCheckDeclHooksTotalSafeSpec_mono hStM hUpdM hQM)
    (sf3b_has_check_decl_hooks_total_safe deps modeV ro hL1Le hndRt hStM hUpdM hQM
      hStHas hUpdHas hQuotHas)
    hsz hin hscr hnwi hm hStep sfSafeEnvInv_empty sfSafeTcInv_init hSafeIn
    fun slabPtr envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m hrtNe => by
      obtain ⟨lf, h1, h2, h3⟩ := hLeafAll slabPtr hrtNe
      rw [← h1, ← h2, ← h3]
      exact sfDeclStepTotalSafe_plain_checkDeclHooks deps api hL2Sub modeV ro hL1Le hndRt hfl hsc
        addrs iAddrs (hCoreAll slabPtr hrtNe) lf envRaw stRaw declPtr d st restRoots hBag envData
        tcData F_frame m hrtNe

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfCheckDeclHooksTotalSafeSpec
#assert_std3 lkSfCheckDeclHooksTotalSafeSpec_mono
#assert_std3 sf3b_has_check_decl_hooks_total_safe
#assert_std3 sfDeclStepTotalSafe_plain_checkDeclHooks
#assert_std3 lkSfPlainArenaSpec_univ_total_safe_of_core_leaf
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_total_of_core_leaf
#assert_std3 lk_sf_check_arena_native_plain_hbody_castB_stepPolicy_total_of_core_leaf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll
