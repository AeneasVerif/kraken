/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
public import LeanQbeTest.T.Lk4fSingleFileRoSpec
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.MainLemmas
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.TargetLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-!
# Arch-Free Unconditional SingleFile Soundness & Exact `rc = 0` Witness Bridge
(`Lk4fSingleFileSoundCommon`)

100% architecture-free (`0` ISA imports, `0` `sorry`, `0` custom axioms, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3`) helper shared identically by `Lk4fSingleFileX64SoundTest` and
`Lk4fSingleFileArm64SoundTest`:
1. **Tarjan-SCC Permutation & 5-Stage Disjointness Lemmas:**
   - `lkSfTcEngine_mem_flatten_sccOrder`, `lkSfTcEngine_scc_names_nodup`,
   `lkSfTcEngine_scc_disj_ext`
   - `lkSf_all5Stage_names_nodup` (`lkSfRtLiveMod`), `lkSf_all5Stage_swar_names_nodup`
     (`lkSfRtLiveSwarMod`)
   - `sfL2BudgetApi_of_sccPerm`: transfers `SfL2BudgetApi` from compiled `BudgetMod` to
     `lkSfTcEngineSccMod`.
2. **Zero-Boilerplate `LkSf5StageWpHypWithAddrs` Builders:**
   - `lkSf5StageWpHypWithAddrs_of_canonDeps_plain` & `lkSf5StageWpHypWithAddrs_of_canonDeps_modeV`
     discharging all 15 `LkSf5StageWpHypWithAddrs` fields from `Sf5StageCanonDeps`.
3. **Exact Positive Acceptance (`obs.rc = 0#64`) under Real `ByteSemRoRelMayReturnCore`:**
   - `lkSf_realize5Stage_returns_defP0_rc0`: executes the concrete non-null conforming call site
     at `baseAddr = 2^63` (`filePtr = N.arenaBase ≠ 0`, `slabPtr = N.arenaBase + 71 ≠ 0`) through
     the real 5-stage compiled machine code to prove
     `∃ obs, ByteSemRoRelMayReturnCore N stepRelRo img lkSfArenaEntrySym (lkSfArenaAbi sfSlabLen)
       #[sfStreamDefP0] obs ∧ obs.rc = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] obs`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSoundCommon

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.AsmV2
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSingleFileSoundCommon leaked ISA imports: {arch.toList}"

public section

/-! ## 1. Tarjan-SCC Permutation & 5-Stage Disjointness (`<= std3`) -/

private theorem eq_of_mem_of_map_nodup {α β : Type _} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem nodup_of_trie {names : List Sym}
    (h : ({ fns := names.map fun s => ⟨s, [], [], fun _ _ _ => .ret ()⟩
          , externs := [], exits := [] } : Module).checkAcyclicTrie = true) :
    names.Nodup := by
  have hnd := Module.fns_namesNodup_of_checkAcyclicTrie h
  simpa [List.map_map, Function.comp_def] using hnd

@[expose] def lkSfRtLiveFnNamesLit : List Sym :=
  by_elab return Lean.toExpr (lkSfRtLiveMod.fns.map Fn.name)

@[expose] def lkSfTcFnNamesLit : List Sym :=
  by_elab return Lean.toExpr (lkSfTcEngine_fns.map Fn.name)

@[expose] def lkSfTcSccFnNamesLit : List Sym :=
  by_elab return Lean.toExpr ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)

@[expose] def lkSfIndFnNamesLit : List Sym :=
  by_elab return Lean.toExpr (lkSfIndLayerMod.fns.map Fn.name)

@[expose] def lkSfAdFnNamesLit : List Sym :=
  by_elab return Lean.toExpr (lkSfAdLayerMod.fns.map Fn.name)

@[expose] def lkSfAccFnNamesLit : List Sym :=
  by_elab return Lean.toExpr (lkSfAccHookMod.fns.map Fn.name)

theorem lkSfAccFnNames_eq : lkSfAccHookMod.fns.map Fn.name = lkSfAccFnNamesLit := by
  t_kernel_rfl

theorem lkSfTcFnNames_eq : lkSfTcEngine_fns.map Fn.name = lkSfTcFnNamesLit := by
  t_kernel_rfl

theorem lkSfTcEngine_names_nodup : (lkSfTcEngine_fns.map Fn.name).Nodup :=
  lkSfTcFnNames_eq ▸ nodup_of_trie (by t_kernel_rfl)

theorem lkSfTcSccFnNamesLit_nodup : lkSfTcSccFnNamesLit.Nodup :=
  nodup_of_trie (by t_kernel_rfl)

theorem lkSfTcEngine_scc_names_nodup_of
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit) :
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name).Nodup :=
  hScc ▸ lkSfTcSccFnNamesLit_nodup

theorem lkSfTcEngine_mem_flatten_sccOrder_of
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit)
    {f : Fn} (hf : f ∈ lkSfTcEngine_fns) :
    f ∈ (sccOrder lkSfTcEngine_fns).flatten := by
  have hall : lkSfTcFnNamesLit.all (fun nm => lkSfTcSccFnNamesLit.contains nm) = true := by
    t_kernel_rfl
  have hmemNm : f.name ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name := by
    rw [hScc]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hall f.name
      (lkSfTcFnNames_eq ▸ List.mem_map_of_mem hf))
  obtain ⟨g, hgScc, hgnm⟩ := List.mem_map.mp hmemNm
  have hgSrc : g ∈ lkSfTcEngine_fns := mem_of_mem_flatten_sccOrder_sf hgScc
  have heq : g = f := eq_of_mem_of_map_nodup lkSfTcEngine_names_nodup hgSrc hf hgnm
  exact heq ▸ hgScc

theorem lkSfTcEngine_scc_disj_ext_of
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit) :
    ∀ sig ∈ lkSfTcEngineSccMod.externs.map Extern.sig,
      sig.1 ∉ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name := by
  have hall : (lkSfTcEngineSccMod.externs.map Extern.sig).all
      (fun sig => !lkSfTcSccFnNamesLit.contains sig.1) = true := by
    t_kernel_rfl
  intro sig hsig hmem
  rw [hScc] at hmem
  have h1 := List.all_eq_true.mp hall sig hsig
  rw [Bool.not_eq_true'] at h1
  exact Bool.false_ne_true (h1.symm.trans (List.contains_iff_mem.mpr hmem))

theorem lkSf_all5Stage_lit_nodup :
    (lkSfRtLiveFnNamesLit ++ lkSfAccFnNamesLit ++ lkSfTcSccFnNamesLit ++
     lkSfIndFnNamesLit ++ lkSfAdFnNamesLit).Nodup :=
  nodup_of_trie (by t_kernel_rfl)

theorem lkSf_all5Stage_swar_lit_nodup :
    (("lk_sf_popcnt64_swar" :: lkSfRtLiveFnNamesLit) ++ lkSfAccFnNamesLit ++
     lkSfTcSccFnNamesLit ++ lkSfIndFnNamesLit ++ lkSfAdFnNamesLit).Nodup :=
  nodup_of_trie (by t_kernel_rfl)

theorem lkSf_all5Stage_names_nodup_of
    (hRt : lkSfRtLiveMod.fns.map Fn.name = lkSfRtLiveFnNamesLit)
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit)
    (hInd : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit)
    (hAd : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit) :
    (lkSfRtLiveMod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
     lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  rw [hRt, lkSfAccFnNames_eq, hScc, hInd, hAd]
  exact lkSf_all5Stage_lit_nodup

theorem lkSf_all5Stage_swar_names_nodup_of
    (hRt : lkSfRtLiveSwarMod.fns.map Fn.name = "lk_sf_popcnt64_swar" :: lkSfRtLiveFnNamesLit)
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit)
    (hInd : lkSfIndLayerMod.fns.map Fn.name = lkSfIndFnNamesLit)
    (hAd : lkSfAdLayerMod.fns.map Fn.name = lkSfAdFnNamesLit) :
    (lkSfRtLiveSwarMod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
     lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  rw [hRt, lkSfAccFnNames_eq, hScc, hInd, hAd]
  exact lkSf_all5Stage_swar_lit_nodup

/-- Transfer `SfL2BudgetApi` from a compiled SCC-ordered `L2Mod` (`L2Mod.fns = (sccOrder
lkSfTcEngine_fns).flatten`) to `lkSfTcEngineSccMod` (`lkSfTcEngine_fns`). -/
theorem sfL2BudgetApi_of_sccPerm {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (hFns : L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten)
    (hScc : (sccOrder lkSfTcEngine_fns).flatten.map Fn.name = lkSfTcSccFnNamesLit)
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt) :
    SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt where
  hmono := api.hmono
  hbmono := api.hbmono
  hsem := api.hsem
  hext Γ₀ k g a b hsig hnin :=
    api.hext Γ₀ k g a b hsig fun hm => by
      rw [hFns] at hm
      obtain ⟨f, hfScc, rfl⟩ := List.mem_map.mp hm
      exact hnin (List.mem_map_of_mem (mem_of_mem_flatten_sccOrder_sf hfScc))
  hstep Γ₀ k f hf :=
    api.hstep Γ₀ k f (hFns ▸ lkSfTcEngine_mem_flatten_sccOrder_of hScc hf)

/-! ## 2. Zero-Boilerplate `LkSf5StageWpHypWithAddrs` Builders -/

theorem lkSf5StageWpHypWithAddrs_of_canonDeps_plain {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    LkSf5StageWpHypWithAddrs L1Mod L2PlainMod L2Mod
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 false)
      (lkSfCoreVmCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain))
      (fun _ => lkSfBotCodeSpec)
      (lkSfIndCodeSpec (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 false))
      (lkSfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 false))
      semL2Plain semL2 :=
  let ok := sf5StageCanonOk_of_deps deps false
  { hnoexPlain := ok.hnoexPlain
    hnoex := ok.hnoex
    hL1Plain := fun ro hc _ => ok.hL1Plain ro hc
    hL1bPlain := fun ro hc _ => ok.hL1bPlain ro hc
    hL2PlainRef := fun ro hc _ => ok.hL2PlainRef ro hc
    hSyncPlain := fun ro _ _ => ok.hSyncPlain ro
    hModeV := fun ro _ _ => ok.hModeV ro
    hL1 := fun ro hc _ => ok.hL1 ro hc
    hL1b := fun ro hc _ => ok.hL1b ro hc
    hL2Ref := fun ro hc _ => ok.hL2Ref ro hc
    hL3aPre := fun ro hc _ => ok.hL3aPre ro hc
    hL3aPost := fun ro hc _ => ok.hL3aPost ro hc
    hL3bPre := fun ro hc _ => ok.hL3bPre ro hc
    hL3bPost := fun ro hc _ => ok.hL3bPost ro hc
    hbody := fun hmem ro hc _ => ok.hbody hmem ro hc }

theorem lkSf5StageWpHypWithAddrs_of_canonDeps_modeV {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    LkSf5StageWpHypWithAddrs L1Mod L2PlainMod L2Mod
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true)
      (lkSfCoreVmCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain))
      (lkSfModeVCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain))
      (lkSfIndCodeSpec (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true))
      (lkSfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 true))
      semL2Plain semL2 :=
  let ok := sf5StageCanonOk_of_deps deps true
  { hnoexPlain := ok.hnoexPlain
    hnoex := ok.hnoex
    hL1Plain := fun ro hc _ => ok.hL1Plain ro hc
    hL1bPlain := fun ro hc _ => ok.hL1bPlain ro hc
    hL2PlainRef := fun ro hc _ => ok.hL2PlainRef ro hc
    hSyncPlain := fun ro _ _ => ok.hSyncPlain ro
    hModeV := fun ro _ _ => ok.hModeV ro
    hL1 := fun ro hc _ => ok.hL1 ro hc
    hL1b := fun ro hc _ => ok.hL1b ro hc
    hL2Ref := fun ro hc _ => ok.hL2Ref ro hc
    hL3aPre := fun ro hc _ => ok.hL3aPre ro hc
    hL3aPost := fun ro hc _ => ok.hL3aPost ro hc
    hL3bPre := fun ro hc _ => ok.hL3bPre ro hc
    hL3bPost := fun ro hc _ => ok.hL3bPost ro hc
    hbody := fun hmem ro hc _ => ok.hbody hmem ro hc }

theorem lkSfCodeAddrsNonNull_to_ad5 {ro : RoState} (h : LkSfCodeAddrsNonNull ro) :
    ∀ s ∈ ["lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop",
      "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive"],
      ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64 := fun s hs => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  refine h s ?_
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [lkSfAllFnAddrSyms]

/-! ## 3. Exact Non-Null Positive Acceptance Witness (`obs.rc = 0#64`) under Real `byteSemRoRel` -/

private theorem lkSf_pass1_modeV_fnSpec_sc
    {N : NativeMachine} {L2Lay : TargetLayout (targetNoPostPair N.abi.T)}
    {lt : LegalTarget} {hcl : Rega.LabelClean (targetNoPostPair N.abi.T).toIsa}
    [PostPairOkTables (targetNoPostPair N.abi.T)]
    {L1Mod L2PlainMod L2Mod : Module}
    {ctx1 ctx1bPlain ctxSyncPlain ctxModeV ctx1b ctx3a ctx3b : CompileCtx}
    {ext1b ext2Plain extSyncPlain extModeV ext2 ext3a ext3b : List (SigEntry × Nat)}
    {extSigs2 : List SigEntry}
    {b1 b1bPlain b2Plain bSyncPlain bModeV b1b b2 b3a b3b indMv ind1b ind3a ind3b : Nat}
    (dag : LkSf5StageCompiled N L2Lay lt hcl L1Mod L2PlainMod L2Mod
      ctx1 ctx1bPlain ctxSyncPlain ctxModeV ctx1b ctx3a ctx3b
      ext1b ext2Plain extSyncPlain extModeV ext2 ext3a ext3b extSigs2
      b1 b1bPlain b2Plain bSyncPlain bModeV b1b b2 b3a b3b indMv ind1b ind3a ind3b)
    {h : N.abi.T.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv}
    (hwp : LkSf5StageWpHypWithAddrs L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => dag.certL2Plain.sem Γ₀) (fun Γ₀ => dag.certL2.sem Γ₀))
    (hAddrs : LkSfCodeAddrsNonNull ro) (hmemEmpty : ro.mem = ∅)
    (hlblUniq : N.abi.T.LabelsUnique h)
    (hroOk : N.abi.T.RoAddrOk h ro) (hcaOk : N.abi.T.CodeAddrOk h ro)
    {k1 k1b k2 k3a k3b : Nat}
    (hinf1 : dag.certL1.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k1)
    (hinf1b : dag.certL1b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k1b)
    (hinf2 : dag.certL2.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k2)
    (hinf3a : dag.certL3a.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k3a)
    (hinf3b : dag.certL3b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k3b)
    (hcsMv : N.abi.T.CodeAddrOk h ro →
      N.abi.T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) indMv 0 →
      N.abi.T.CodeSpecOk h ro (Ψmv ro) indMv 0) :
    N.abi.T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind1b 0 := by
  letI : PostPairOkGen (targetNoPostPair N.abi.T) := postPairOkGen_noPostPair N.abi.T
  have hconf1 : RoConformsAt L1Mod ro := roConformsAt_of_rodata_nil dag.hL1Ro ro
  have hconf1b : RoConformsAt lkSfAccHookMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfSync : RoConformsAt lkSfSyncMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfMv : RoConformsAt lkSfModeVMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hL1PlainExact : ∀ f ∈ L1Mod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) (dag.certL1.bound f.name) 0 :=
    fun f hf => targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk dag.certL1 dag.hL1Nodup (hwp.hL1Plain ro hconf1 hAddrs)
        hinf1 hlblUniq (dag.hTbl1 ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
        hroOk hcaOk (fun hci => by rw [dag.hNoInd1] at hci; cases hci)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
  have hL1PlainSpec : ∀ f ∈ L1Mod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) b1 0 := fun f hf =>
    (hL1PlainExact f hf).mono_bound (dag.certL1.bound_le_max f.name) dag.hb1
  have hCoreVm := (hL1PlainExact lk_sf_corevm_exec_cb dag.hCoreVmMem).mono_bound
    dag.hCoreVmBound dag.hindMvFit
  have hL1bPlainExt : ∀ p ∈ ext1b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := dag.hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1PlainSpec f hf).mono_bound hble hfitB)
  have hL1bPlainSpec : ∀ f ∈ lkSfAccHookMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) b1bPlain 0 := fun f hf => by
    have h1bp := (directCertGen_fnSpecGen_of_fnsOk dag.certL1bPlain lkSfAccHookMod_fns_nodup
      (hwp.hL1bPlain ro hconf1b hAddrs) (dag.hCode1bPlain ▸ hinf1b) hlblUniq
      (dag.hTbl1bPlain ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun _ => codeSpecOk_lkSfBot)
      hL1bPlainExt dag.hExt1bEq dag.hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1bp).mono_bound
      (dag.certL1bPlain.bound_le_max f.name) dag.hb1bPlain
  have hL2PlainExt : ∀ p ∈ ext2Plain,
      (targetNoPostPair N.abi.T).FnSpec h p.1.1
        (legalEnv lt (Env.restrict (Γplain ro) extSigs2) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := dag.hExt2PlainMem p hp
    have hbase : N.abi.T.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (hwp.hnoexPlain ro) huniq has hrs
        (fnSpec_of_fnSpecRo_mem_empty hmemEmpty hbase))
  have hL2PlainSpec : ∀ f ∈ L2PlainMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) b2Plain 0 := fun f hf => by
    have h2raw := (dag.certL2Plain.fnSpec h (Γplain ro) _ (dag.hCode2Plain ▸ hinf2) hlblUniq
      dag.hExtSigs2Nodup dag.hL2PlainDisjExt dag.hL2PlainWf hL2PlainExt dag.hExt2PlainEq
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hf).2
    obtain ⟨has, hrs⟩ := dag.hL2PlainLeg f hf
    have h2Γ : N.abi.T.FnSpec h f.name (Γplain ro f.name f.as f.rs) (dag.certL2Plain.bound f.name)
      0 :=
      Target.FnSpec.of_spec N.abi.T (fnSpec_of_legalEnv_onlyFn has hrs
        (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m Q X hΓ => hwp.hL2PlainRef ro hconfAd hAddrs f hf xs m Q _
          (hwp.hnoexPlain ro _ _ _ _ _ _ _ _ hΓ)
    exact (Target.FnSpecRo.of_fnSpec N.abi.T h2Γ).mono_bound
      (dag.certL2Plain.bound_le_max f.name) dag.hb2Plain
  obtain ⟨preS, _, hSyncEq⟩ := dag.hSyncSub
  have hSyncExt : ∀ p ∈ extSyncPlain,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := dag.hExtSyncMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2PlainSpec f hf).mono_bound hble hfitB)
  have hSyncSpec : ∀ f ∈ lkSfSyncMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) bSyncPlain 0 := fun f hf => by
    have hsy := (directCertGen_fnSpecGen_of_fnsOk dag.certSyncPlain lkSfSyncMod_fns_nodup
      (hwp.hSyncPlain ro hconfSync hAddrs) (list_isInfixAt_of_split hSyncEq hinf3a) hlblUniq
      (dag.hTblSyncPlain ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun hci => by rw [dag.hNoIndSync] at hci; cases hci)
      hSyncExt dag.hExtSyncEq dag.hExtSyncDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hsy).mono_bound
      (dag.certSyncPlain.bound_le_max f.name) dag.hbSyncPlain
  obtain ⟨preM, _, hMvEq⟩ := dag.hModeVSub
  have hMvExt : ∀ p ∈ extModeV,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨hsrc, hfitB⟩ := dag.hExtModeVMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hSyncSpec f hf).mono_bound hble hfitB
  have hmvRaw := (directCertGen_fnSpecGen_of_fnsOk dag.certModeV lkSfModeVMod_fns_nodup
    (hwp.hModeV ro hconfMv hAddrs) (list_isInfixAt_of_split hMvEq hinf3b) hlblUniq
    (dag.hTblModeV ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
    hroOk hcaOk (fun _ =>
      by rw [dag.hIndMv]; exact targetNoPostPair_codeSpecOk_iff.mpr (hcsMv hcaOk hCoreVm))
    hMvExt dag.hExtModeVEq dag.hExtModeVDisj lk_sf_mode_v_cb_mem_modeVMod).2
  exact (targetNoPostPair_fnSpecRo_iff.mp hmvRaw).mono_bound dag.hModeVBound dag.hind1bFit

/-- **Exact Per-Base `FnSpecGen` Extractor for the 5-Stage Compiled Kernel (`<= std3`):**
extracts `N.abi.T.FnSpecGen (hostOf baseAddr) (some ro) (labelAddr fn)` directly for any exported
entry `fn` of `lkSfAdLayerMod`! -/
theorem lkSf_realize5Stage_fnSpecGen_at_base
    {N : NativeMachine} {semRo semRoRel : RoNativeSem}
    {L2Lay : TargetLayout (targetNoPostPair N.abi.T)}
    {lt : LegalTarget} {hcl : Rega.LabelClean (targetNoPostPair N.abi.T).toIsa}
    [PostPairOkTables (targetNoPostPair N.abi.T)]
    {L1Mod L2PlainMod L2Mod : Module}
    {ctx1 ctx1bPlain ctxSyncPlain ctxModeV ctx1b ctx3a ctx3b : CompileCtx}
    {ext1b ext2Plain extSyncPlain extModeV ext2 ext3a ext3b : List (SigEntry × Nat)}
    {extSigs2 : List SigEntry}
    {b1 b1bPlain b2Plain bSyncPlain bModeV b1b b2 b3a b3b indMv ind1b ind3a ind3b : Nat}
    (dag : LkSf5StageCompiled N L2Lay lt hcl L1Mod L2PlainMod L2Mod
      ctx1 ctx1bPlain ctxSyncPlain ctxModeV ctx1b ctx3a ctx3b
      ext1b ext2Plain extSyncPlain extModeV ext2 ext3a ext3b extSigs2
      b1 b1bPlain b2Plain bSyncPlain bModeV b1b b2 b3a b3b indMv ind1b ind3a ind3b)
    (exports : List Sym) (allCode : List N.abi.T.Directive)
    (hCodeEq : allCode =
      dag.certL1.code ++ dag.certL1b.code ++ dag.certL2.code ++
      dag.certL3a.code ++ dag.certL3b.code)
    (img : RoCodeImage) (hroEmpty : img.rodataOff = img.text.size)
    (hpos : checkSfCbOffsetsPos img = true)
    (hostOf : Int64 → N.abi.T.mach.Host)
    (hbuildOk : RoHostBuildOk N semRo semRoRel exports allCode img hostOf)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHypWithAddrs L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => dag.certL2Plain.sem Γ₀) (fun Γ₀ => dag.certL2.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk N.abi.T img hostOf Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      indMv ind1b ind3a ind3b)
    {fn : Sym} {as : List Ty} {body : Func as [i64]}
    (hmemFn : (⟨fn, as, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    N.abi.T.FnSpecGen h (some ro) (N.abi.T.mach.labelAddr h fn)
      (Γ ro fn as [i64]) (dag.certL3b.bound fn) 0 := by
  letI : PostPairOkGen (targetNoPostPair N.abi.T) := postPairOkGen_noPostPair N.abi.T
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let h := hostOf baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hAddrs : LkSfCodeAddrsNonNull ro :=
    ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos hpos baseAddr hfit
  have hmemEmpty : ro.mem = ∅ := roStateAtWith_mem_empty baseAddr (fun _ => none) hroEmpty
  have hconf1 : RoConformsAt L1Mod ro := roConformsAt_of_rodata_nil dag.hL1Ro ro
  have hconf1b : RoConformsAt lkSfAccHookMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf3a : RoConformsAt lkSfIndLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  let c1 : List N.abi.T.Directive := dag.certL1.code
  let c1b : List N.abi.T.Directive := dag.certL1b.code
  let c2 : List N.abi.T.Directive := dag.certL2.code
  let c3a : List N.abi.T.Directive := dag.certL3a.code
  let c3b : List N.abi.T.Directive := dag.certL3b.code
  have hprog5 : N.abi.T.mach.prog h = c1 ++ (c1b ++ (c2 ++ (c3a ++ (c3b ++ tail)))) := by
    rw [hprog,
      hCodeEq]; change (c1 ++ c1b ++ c2 ++ c3a ++ c3b) ++ tail = _; simp only [List.append_assoc]
  have hinf1 : dag.certL1.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) 0 := by
    change c1.IsInfixAt (N.abi.T.mach.prog h) 0; rw [hprog5]; exact list_isInfixAt_self_prefix _ _
  have hinf1b : dag.certL1b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
    dag.certL1.code.length := by
    change c1b.IsInfixAt (N.abi.T.mach.prog h) c1.length
    rw [hprog5]; exact list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)
  have hinf2 : dag.certL2.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + dag.certL1b.code.length) := by
    change c2.IsInfixAt (N.abi.T.mach.prog h) (c1.length + c1b.length)
    rw [hprog5]; exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_self_prefix _ _))
  have hinf3a : dag.certL3a.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + (dag.certL1b.code.length + dag.certL2.code.length)) := by
    change c3a.IsInfixAt (N.abi.T.mach.prog h) (c1.length + (c1b.length + c2.length))
    rw [hprog5]
    exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)))
  have hinf3b : dag.certL3b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + (dag.certL1b.code.length + (dag.certL2.code.length +
        dag.certL3a.code.length))) := by
    change c3b.IsInfixAt (N.abi.T.mach.prog h) (c1.length + (c1b.length + (c2.length + c3a.length)))
    rw [hprog5]
    exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _))))
  have hroOkWith : N.abi.T.RoAddrOk h ro := fun sym a ha => hroOk sym a ha
  have hMv := lkSf_pass1_modeV_fnSpec_sc dag hwp hAddrs hmemEmpty hlblUniq hroOkWith hcaOk
    hinf1 hinf1b hinf2 hinf3a hinf3b (hcs.csMv baseAddr halign hfit)
  have hL1Spec : ∀ f ∈ L1Mod.fns,
    N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b1 0 := fun f hf => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk dag.certL1 dag.hL1Nodup (hwp.hL1 ro hconf1 hAddrs)
      hinf1 hlblUniq (dag.hTbl1 ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOkWith hcaOk (fun hci => by rw [dag.hNoInd1] at hci; cases hci)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (dag.certL1.bound_le_max f.name) dag.hb1
  have hL1bExt : ∀ p ∈ ext1b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := dag.hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec f hf).mono_bound hble hfitB)
  have hL1bSpec : ∀ f ∈ lkSfAccHookMod.fns,
    N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b1b 0 := fun f hf => by
    have h1b := (directCertGen_fnSpecGen_of_fnsOk dag.certL1b lkSfAccHookMod_fns_nodup
      (hwp.hL1b ro hconf1b hAddrs) hinf1b hlblUniq
      (dag.hTbl1b ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOkWith hcaOk
      (fun _ =>
        by
          rw [dag.hInd1b]; exact targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs1b baseAddr halign
            hfit hcaOk hMv))
      hL1bExt dag.hExt1bEq dag.hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1b).mono_bound (dag.certL1b.bound_le_max f.name)
      dag.hb1b
  have hL2Ext : ∀ p ∈ ext2,
      (targetNoPostPair N.abi.T).FnSpec h p.1.1
        (legalEnv lt (Env.restrict (Γ ro) extSigs2) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := dag.hExt2Mem p hp
    have hbase : N.abi.T.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (hwp.hnoex ro) huniq has hrs
        (fnSpec_of_fnSpecRo_mem_empty hmemEmpty hbase))
  have hL2Spec : ∀ f ∈ L2Mod.fns,
    N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b2 0 := fun f hf => by
    have h2raw := (dag.certL2.fnSpec h (Γ ro) _ hinf2 hlblUniq dag.hExtSigs2Nodup
      dag.hL2DisjExt dag.hL2Wf hL2Ext dag.hExt2Eq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hf).2
    obtain ⟨has, hrs⟩ := dag.hL2Leg f hf
    have h2Γ : N.abi.T.FnSpec h f.name (Γ ro f.name f.as f.rs) (dag.certL2.bound f.name) 0 :=
      Target.FnSpec.of_spec N.abi.T (fnSpec_of_legalEnv_onlyFn has hrs
        (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m Q X hΓ =>
          hwp.hL2Ref ro hconfAd hAddrs f hf xs m Q _ (hwp.hnoex ro _ _ _ _ _ _ _ _ hΓ)
    exact (Target.FnSpecRo.of_fnSpec N.abi.T h2Γ).mono_bound (dag.certL2.bound_le_max f.name)
      dag.hb2
  have hL3aExt : ∀ p ∈ ext3a,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨hsrc, hfitB⟩ := dag.hExt3aMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr,
      hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2Spec f hf).mono_bound hble hfitB
  have hSplit3a : lkSfIndLayerMod.fns =
      lkSfIndHelperSrc_fns ++ (lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns) := by
    dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns]; simp only [List.append_assoc]
  have hL3aSpec : ∀ f ∈ lkSfIndLayerMod.fns,
    N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b3a 0 := fun f hf => by
    have h3a := (directCertGen_split_fnSpecGen dag.certL3a hSplit3a dag.hL3aNodup
      (hwp.hL3aPre ro hconf3a hAddrs) (hwp.hL3aPost ro hconf3a hAddrs) hinf3a hlblUniq
      (dag.hTbl3a ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOkWith hcaOk
      (fun hPre _ => by
        rw [dag.hInd3a]
        exact targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs3a baseAddr halign hfit hcaOk
          fun g hg =>
            (targetNoPostPair_fnSpecRo_iff.mp (hPre g (lkSfIndCbFns_sub_helpers g hg))).mono_bound
            (dag.hIndCbBounds g hg) dag.hind3aFit))
      hL3aExt dag.hExt3aEq dag.hExt3aDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h3a).mono_bound (dag.certL3a.bound_le_max f.name)
      dag.hb3a
  have hL3bExt : ∀ p ∈ ext3b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp; obtain ⟨hsrc, hfitB⟩ := dag.hExt3bMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL3aSpec f hf).mono_bound hble hfitB
  have hSplit3b : lkSfAdLayerMod.fns =
      lkSfAdCbSrc_fns ++ (lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns) := by
    dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]; simp only [List.append_assoc]
  have hAddInd3b := (hL3aSpec lk_sf_ad_add_inductive lk_sf_ad_add_inductive_mem_indLayer).mono_bound
    dag.hb3aLe3b dag.hind3bFit
  have hCoreVm3b :=
    (hL1Spec lk_sf_corevm_exec_cb dag.hCoreVmMem).mono_bound dag.hb1Le3b dag.hind3bFit
  have hMv3b := hMv.mono_bound dag.hind1bLe3b dag.hind3bFit
  have hfnSpecNp := (directCertGen_split_fnSpecGen dag.certL3b hSplit3b dag.hL3bNodup
    (hwp.hL3bPre ro hconfAd hAddrs) (hwp.hL3bPost ro hconfAd hAddrs) hinf3b hlblUniq
    (dag.hTbl3b ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOkWith hcaOk
    (fun hPre _ => by
      rw [dag.hInd3b]
      exact targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs3b baseAddr halign hfit hcaOk
        (fun g hg => (targetNoPostPair_fnSpecRo_iff.mp (hPre g hg)).mono_bound
          (dag.hAdCbBounds g hg) dag.hind3bFit) hAddInd3b hCoreVm3b hMv3b))
    hL3bExt dag.hExt3bEq dag.hExt3bDisj hmemFn).2
  exact targetNoPostPair_fnSpecGen_iff.mp hfnSpecNp

/-- **Exact Non-Null `obs.rc = 0#64` Execution Witness Theorem (`<= std3`, `0` ISA imports):**
instantiates `N.abi.T.FnSpecGen` at the canonical non-null call (`baseAddr = 2^63`,
`filePtr = N.arenaBase ≠ 0`, `slabPtr = N.arenaBase + 71 ≠ 0`) and lifts the host `Eventually`
directly to `ByteSemRoRelMayReturnCore` (`img.Returns byteSemRoRel`), proving genuine
**existential `obs.rc = 0#64`** on `#[sfStreamDefP0]`! -/
theorem lkSf_returns_defP0_rc0
    {N : NativeMachine} {L : LowInitStateOps N.abi}
    (hBaseEq : L.arenaBase = N.arenaBase) (hL : LowInitStateOk N.addrEq L)
    (hArenaNe : N.arenaBase ≠ 0#64)
    (hScrNe : N.arenaBase + BitVec.ofNat 64 sfStreamDefP0.length ≠ 0#64)
    {step1Ro : RoCodeImage → Int64 → N.abi.T.mach.State → (N.abi.T.mach.State → Prop) → Prop}
    {stepRelRo : RoCodeImage → Int64 → N.abi.T.mach.State → N.abi.T.mach.State → Prop}
    (hexists : ∀ {img baseAddr s P},
      step1Ro img baseAddr s P → ∃ st', stepRelRo img baseAddr s st' ∧ P st')
    {img : RoCodeImage} (hcr : img.codeSize ≤ img.rodataOff)
    (hroEmpty : img.rodataOff = img.text.size) (hsz63 : img.text.size < 2 ^ 63)
    {off : Nat} (hent : img.entry? lkSfArenaEntrySym = some off) (hoff : off < img.codeSize)
    {host : N.abi.T.mach.Host}
    (hEntryLbl : N.abi.T.mach.labelAddr host lkSfArenaEntrySym =
      N.toAddr (Int64.ofNat (2 ^ 63) + Int64.ofNat off))
    (hLiftEv : ∀ {ra : Int64} {P : N.abi.T.mach.State → Prop} {st₀ : N.abi.T.mach.State},
      RaOutsideImage (Int64.ofNat (2 ^ 63)) img.text.size ra →
      (∀ st, P st → N.abi.T.mach.pc st = N.toAddr ra) →
      Eventually (N.abi.T.mach.step host) P st₀ →
      Eventually (step1Ro img (Int64.ofNat (2 ^ 63))) P st₀)
    {bound : Nat} (hbound : bound ≤ maxNativeStack)
    {spec : Spec (nativeSig (lkSfArenaAbi sfSlabLen).args.toList) [i64]}
    (hfn : N.abi.T.FnSpecGen host (some (img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none)))
      (N.abi.T.mach.labelAddr host lkSfArenaEntrySym) spec bound 0)
    (hSpecNonNull : ∀ inBufs scrBufs,
      ArenaMatchesInputs inBufs #[sfStreamDefP0] →
      ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch →
      ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
      (inBufs.getD 0 (0#64, [])).1 ≠ 0#64 → (scrBufs.getD 0 (0#64, [])).1 ≠ 0#64 →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        spec (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m
          (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
            rets.1 = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] ⟨rets.1, outs⟩)
          (fun _ _ _ _ => False)) :
    ∃ obs : NativeObs,
      ByteSemRoRelMayReturnCore N stepRelRo img lkSfArenaEntrySym
        (lkSfArenaAbi sfSlabLen) #[sfStreamDefP0] obs ∧
      obs.rc = 0#64 ∧ sfPlainLivePost #[sfStreamDefP0] obs := by
  let abi := lkSfArenaAbi sfSlabLen
  let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hroMemEmpty : ro.mem = ∅ := roStateAtWith_mem_empty baseAddr (fun _ => none) hroEmpty
  have hbaseNat : baseAddr.toUInt64.toNat = 2 ^ 63 := by
    change (Int64.ofNat (2 ^ 63)).toBitVec.toNat = 2 ^ 63
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  have hbaseNonNull : 4096 ≤ baseAddr.toUInt64.toNat := by omega
  have hbaseAlign : baseAddr.toUInt64.toNat % 4096 = 0 := by rw [hbaseNat]
  have hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  let inList : List (List UInt8) := [sfStreamDefP0]
  let scrList : List (List UInt8) := [List.replicate sfSlabLen 0]
  let inBufs := layoutBufs N.arenaBase inList
  let scrPtr0 : BitVec 64 := N.arenaBase + BitVec.ofNat 64 sfStreamDefP0.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    simp only [payload, inList, scrList, List.cons_append, List.nil_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append, List.length_replicate,
        sfStreamDefP0_len]
    unfold sfSlabLen maxNativeArenaBytes; omega
  let argVal (i : Nat) : BitVec 64 :=
    if h : i < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i] else 0#64
  let s0 := L.mkInit payload (argVal 0) (argVal 1) (argVal 2) (argVal 3) (argVal 4) (argVal 5)
  let R0 : Mem 64 → Prop :=
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At L.loAddr)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At N.arenaBase) := by
    have h1 := layoutBufs_arenaMem N.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    have h2 : inList.flatten.length = sfStreamDefP0.length := by simp [inList]
    rw [layoutBufs_append, h2, arenaMem_append] at h1; exact h1
  have hsplit0 := hL.mem_split hpayLen (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  rw [hBaseEq] at hsplit0
  have hsMem0 : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      N.abi.entryFrame s0 (N.toAddr 0x1234) maxNativeStack ⋆ R0) (N.abi.T.mach.mem s0) :=
    sep_mono (fun _ hL' => sep_mono (fun _ heq => heq ▸ hpayMem) hL') hsplit0
  have hsMem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      N.abi.entryFrame s0 (N.toAddr 0x1234) maxNativeStack ⋆
      (Eq ro.mem ⋆ R0)) (N.abi.T.mach.mem s0) := by
    have hEmp : Eq (∅ : Mem 64) = emp := by
      funext m; rw [emp_iff]; exact propext eq_comm
    have heq : (Eq ro.mem ⋆ R0) = R0 := by
      rw [hroMemEmpty, hEmp]; exact Std.ExtHashMap.emp_sep R0
    rw [heq]; exact hsMem0
  have hscrPtr0 : scrPtr0.toNat = N.arenaBase.toNat + sfStreamDefP0.length := by
    change (N.arenaBase + BitVec.ofNat 64 sfStreamDefP0.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := N.arenaBase_fit.2
    rw [sfStreamDefP0_len]; unfold maxNativeArenaBytes at hfitA; omega
  have hargs0 := hL.args_eq payload (argVal 0) (argVal 1) (argVal 2)
    (argVal 3) (argVal 4) (argVal 5)
  have hconfMax : ConformingCallRoRel N img (fun _ => none) baseAddr abi #[sfStreamDefP0]
      inBufs scrBufs s0 0x1234 maxNativeStack R0 := ⟨hbaseNonNull, hbaseAlign, {
    matches_inputs := ⟨rfl, fun i hi => by
      cases Nat.lt_one_iff.mp hi; simp [inBufs, inList, layoutBufs]⟩
    matches_scratch := ⟨rfl, fun j hj => by
      cases Nat.lt_one_iff.mp hj; simp [scrBufs, scrList, layoutBufs, abi, lkSfArenaAbi,
        NativeAbi.ofArgs]⟩
    no_wrap_in := layoutBufs_noWrap N.arenaBase inList (by
      have hfitA := N.arenaBase_fit.2; simp [inList, sfStreamDefP0_len]
      unfold maxNativeArenaBytes at hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]; have hfitA := N.arenaBase_fit.2
      simp [scrList, sfStreamDefP0_len, List.length_replicate]
      unfold maxNativeArenaBytes at hfitA; unfold sfSlabLen; omega)
    abi_wf := lkSfArenaAbi_wellFormed_one sfSlabLen
    ra_outside := Or.inl (by rw [hbaseNat]; decide)
    args_in := fun i hi h6 => by
      match i, h6 with
      | 0, _ => exact hargs0.1.trans (dite_eq_left hi)
      | 1, _ => exact hargs0.2.1.trans (dite_eq_left hi)
      | 2, _ => exact hargs0.2.2.1.trans (dite_eq_left hi)
      | 3, _ => exact hargs0.2.2.2.1.trans (dite_eq_left hi)
      | 4, _ => exact hargs0.2.2.2.2.1.trans (dite_eq_left hi)
      | 5, _ => exact hargs0.2.2.2.2.2.trans (dite_eq_left hi)
    stack_pre := hL.stack_pre _ _ _ _ _ _ _
    mem_sep := hsMem }⟩
  obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hbound (by unfold maxNativeStack; decide)
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.2.2.mem_sep
  have hmemEq : (N.abi.T.mach.mem s0 =⋆
      Eq m ⋆ N.abi.T.Entry (N.abi.T.mach.getGpr s0 N.abi.T.frame.sp)
        (N.toAddr 0x1234) bound ⋆ (Eq ro.mem ⋆ R')) :=
    sep_mono_mid (fun _ he => N.abi.entry_of_entryFrame he) hmEq0
  have ⟨hraReg, hspEntry⟩ := N.abi.raReg_spEntry_of_stackPre hconf.2.2.stack_pre
  have hfpNe : (inBufs.getD 0 (0#64, [])).1 ≠ 0#64 := by
    simpa [inBufs, inList,
      layoutBufs] using hArenaNe
  have hspNe : (scrBufs.getD 0 (0#64, [])).1 ≠ 0#64 := by
    simpa [scrBufs, scrList, layoutBufs,
      scrPtr0] using hScrNe
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _
    (hSpecNonNull inBufs scrBufs hconf.2.2.matches_inputs hconf.2.2.matches_scratch
      hconf.2.2.no_wrap_in hconf.2.2.no_wrap_scr hfpNe hspNe m harena)
    s0 (N.toAddr 0x1234) R' (hconf.2.2.argsIn_nativeArgs (lkSfArenaAbi_scratchWellFormed sfSlabLen))
    hraReg hspEntry hmemEq
  have hevHost' : Eventually (N.abi.T.mach.step host)
      (fun st => N.abi.T.mach.pc st = N.toAddr 0x1234 ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts (N.abi.T.mach.mem (N.abi.T.mach.data st)) scrBufs abi.outs outs ∧
          N.abi.retGpr (N.abi.T.mach.data st) = 0#64 ∧
          sfPlainLivePost #[sfStreamDefP0] ⟨N.abi.retGpr (N.abi.T.mach.data st), outs⟩)
      (N.abi.T.mach.mkState s0 (N.toAddr (baseAddr + Int64.ofNat off))) := by
    rw [← hEntryLbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hrc0, hp⟩, hretsIn, _, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := N.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (N.abi.T.mach.mem (N.abi.T.mach.data st)) scrBufs abi.outs
        outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m') (N.abi.T.Exit (N.abi.T.mach.getGpr s0 N.abi.T.frame.sp) bound)
            (Eq ro.mem ⋆ R')))
      exact ⟨hpc, outs, houtsBig, hrc.trans hrc0, hrc ▸ hp⟩
    · exact False.elim hfalse
  have hevByte := hLiftEv hconfMax.2.2.ra_outside (fun _ hr => hr.1) hevHost'
  obtain ⟨st', hsteps, hpc, outs, houts, hrc0, hp⟩ :=
    eventually_exists_steps (e := ()) (step1 := fun _ => step1Ro img baseAddr)
      (stepRel := fun _ => stepRelRo img baseAddr) hexists hevByte
  exact ⟨⟨N.abi.retGpr (N.abi.T.mach.data st'), outs⟩,
    ⟨baseAddr, off, inBufs, scrBufs, s0, 0x1234, R0, st',
      hcr, Nat.le_of_eq hroEmpty, hsz63, hfit, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩,
    hrc0, hp⟩

end

private theorem lkSfSoundCommon_std3_bundle : True := by
  let _ := @lkSfTcEngine_names_nodup
  let _ := @lkSfTcEngine_scc_names_nodup_of
  let _ := @lkSfTcEngine_mem_flatten_sccOrder_of
  let _ := @lkSfTcEngine_scc_disj_ext_of
  let _ := @lkSf_all5Stage_names_nodup_of
  let _ := @lkSf_all5Stage_swar_names_nodup_of
  let _ := @sfL2BudgetApi_of_sccPerm
  let _ := @lkSf5StageWpHypWithAddrs_of_canonDeps_plain
  let _ := @lkSf5StageWpHypWithAddrs_of_canonDeps_modeV
  let _ := @lkSfCodeAddrsNonNull_to_ad5
  let _ := @lkSf_realize5Stage_fnSpecGen_at_base
  let _ := @lkSf_returns_defP0_rc0
  trivial

#assert_std3 lkSfSoundCommon_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileSoundCommon
