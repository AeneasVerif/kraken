/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 Final Total Memory Safety on `lkSfV2KissatX64Img`
(`Lk4fSfV2MemSafeFinalX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**, and compile-time `MetaM` guard
verifying BOTH raw `ci.type.isForall = false` AND `(← Lean.Meta.whnf ci.type).isForall = false`:

1. **`lkSfV2KissatX64_v2Std3_noMData_totalMemSafe_byteSemRoRel8M`**:
   Instantiates `UnivV2LoopAlignDriverTop.v2AlignCheckSingleFileStd3_noMData_totalMemSafe` on the
   REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary
   `lkSfV2KissatX64Img` under `Amd64.Native.byteSemRoRel8M` with **ZERO memory-safety hooks**
   (only `hSlabFit : slabLen < 2 ^ 64`!):
   total memory safety (`0` leaks, `XPost := False`, `8`-byte `hits` output) across the entire
   `lkSfV2SingleFileStd3NoMDataDom slabLen maxNativeArenaBytes` domain!
2. **`lkSfV2MemSafeFinalX64_zero_hyp_witness`**:
   Compile-time `#eval`-verified **ZERO-hypothesis** (`raw & Meta.whnf isForall = false`) witness
   instantiating total memory safety on concrete `#[bs_kissat]` at concrete `slabLen = 1024 * 1024`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2MemSafeFinalX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.AccelHook TypeChecker.Engine TypeChecker.State TypeChecker.Proofs
  TypeChecker.LiveAccelWp
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpL1Env SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpBase
open SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaSnapWpBase
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivV2CapstoneWireGates
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open SingleFile.UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open SingleFile.UnivV2DriverWpDeclStep SingleFile.UnivV2DriverWpTop
open SingleFile.UnivV2DriverBodyCloseChain
open SingleFile.UnivV2LoopInvAlignState
open SingleFile.UnivV2LoopInvAlignDecode
open SingleFile.UnivV2LoopAlignPostLeavesGuard
open SingleFile.UnivV2LoopAlignDriverRoDisj
open SingleFile.UnivV2LoopAlignDriverBase
open SingleFile.UnivV2LoopAlignDriverTopBase
open SingleFile.UnivV2LoopAlignDriverTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2MemSafeFinalX64Test"

/-! ## 1. RO-Disjointness Lifting for `LinkedCertSccTables`, `nativeBinRcSpec`, & Pass-1/Pass-2 -/

private theorem mf_env_semScc_roDisj_lift {roMem : Mem 64} {M : Module} {Γ₁ Γ₂ : Env}
    (hwf : ∀ f ∈ M.fns, f.Wf ∧ v2DrvFnNoStackalloc f = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ → Env.semScc M Γ₁ g a b xs m P E →
      Env.semScc M Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  let S₂ := Env.semScc M Γ₂
  let H : Env := fun g a b xs m P E =>
    m.inter roMem = ∅ → S₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  have hpre : Env.le (Env.sccOp M Γ₁ H) H := by
    intro g a b xs m P E ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ hd
    subst hr
    have ⟨hfWf, hfNo⟩ := hwf fn hmem
    have hstep : ∀ g0 a0 b0 xs0 m0 P0 E0, m0.inter roMem = ∅ →
        Env.sccStep M H Γ₁ g0 a0 b0 xs0 m0 P0 E0 →
        Env.sccStep M S₂ Γ₂ g0 a0 b0 xs0 m0 (fun r m' => m'.inter roMem = ∅ ∧ P0 r m') E0 := by
      intro g0 a0 b0 xs0 m0 P0 E0 hd0 h0
      rcases h0 with ⟨hf, hh⟩ | hExt
      · exact Or.inl ⟨hf, hh hd0⟩
      · exact Or.inr ⟨hExt.1, hΓ g0 a0 b0 xs0 m0 P0 E0 hd0 hExt.2⟩
    have hwp' := v2Drv_wp_noStackalloc_roDisj_lift hfWf hfNo hstep hd hwp
    exact Env.lfp_pre (sccOp_mono M Γ₂) g a fn.rs xs m _ E ⟨hsig, fn, hmem, hnm, ha, rfl, hwp'⟩
  intro g a b xs m P E hd hS
  exact Env.lfp_le hpre g a b xs m P E hS hd

private theorem mf_budgetEnv_semScc_roDisj_lift {roMem : Mem 64} {BM : BudgetModule} {Γ₁ Γ₂ : Env}
    (hwf : ∀ bf ∈ BM.fns, bf.toFn.Wf ∧ v2DrvFnNoStackalloc bf.toFn = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ sb g a b xs m P E, m.inter roMem = ∅ → BudgetEnv.semScc BM Γ₁ sb g a b xs m P E →
      BudgetEnv.semScc BM Γ₂ sb g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  let S₂ := BudgetEnv.semScc BM Γ₂
  let H : BudgetEnv := fun sb g a b xs m P E =>
    m.inter roMem = ∅ → S₂ sb g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  have hpre : BudgetEnv.le (BudgetEnv.sccOp BM Γ₁ H) H := by
    intro sb g a b xs m P E ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ hd
    subst hr
    have ⟨hfWf, hfNo⟩ := hwf bfn hmem
    have hstep : ∀ g0 a0 b0 xs0 m0 P0 E0, m0.inter roMem = ∅ →
        BudgetEnv.callSlot BM bfn (BudgetEnv.const Γ₁) H sb g0 a0 b0 xs0 m0 P0 E0 →
        BudgetEnv.callSlot BM bfn (BudgetEnv.const Γ₂) S₂ sb g0 a0 b0 xs0 m0
          (fun r m' => m'.inter roMem = ∅ ∧ P0 r m') E0 := by
      intro g0 a0 b0 xs0 m0 P0 E0 hd0 h0
      unfold BudgetEnv.callSlot BudgetEnv.sccStep BudgetEnv.const at h0 ⊢
      rcases h0 with ⟨h1, h2⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1, h2 hd0⟩
      · exact Or.inr ⟨h3, hΓ g0 a0 b0 xs0 m0 P0 E0 hd0 h4⟩
    have hwp' := v2Drv_wp_noStackalloc_roDisj_lift hfWf hfNo hstep hd hwp
    exact BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono BM Γ₂) sb g a bfn.toFn.rs xs m _ E
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin, hwp'⟩
  intro sb g a b xs m P E hd hS
  exact BudgetEnv.lfp_le hpre sb g a b xs m P E hS hd

private theorem mf_chunkTables_roDisj_lift {roMem : Mem 64} {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₁ Γ₂ : Env}
    (hwf : ∀ f ∈ c.fns, f.Wf ∧ v2DrvFnNoStackalloc f = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ → c.sem extSigs Γ₁ g a b xs m P E →
      c.sem extSigs Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  cases c with
  | legacy lc _ =>
    cases lc with
    | acyc cc =>
      intro g a b xs m P E hd h
      rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
      · exact Or.inl ⟨hf, mf_env_semScc_roDisj_lift hwf hΓ g a b xs m P E hd h1⟩
      · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
    | recBudgetSCC _ bfs _ _ _ _ =>
      intro g a b xs m P E hd h
      rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
      · exact Or.inl ⟨hf, mf_budgetEnv_semScc_roDisj_lift
          (fun bf hbf => hwf bf.toFn (List.mem_map_of_mem hbf)) hΓ _ g a b xs m P E hd h1⟩
      · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
  | acyc cc =>
    intro g a b xs m P E hd h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, mf_env_semScc_roDisj_lift hwf hΓ g a b xs m P E hd h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
  | recBudgetSCC _ bfs _ _ _ _ =>
    intro g a b xs m P E hd h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, mf_budgetEnv_semScc_roDisj_lift
        (fun bf hbf => hwf bf.toFn (List.mem_map_of_mem hbf)) hΓ _ g a b xs m P E hd h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩

private theorem mf_semChunksTables_roDisj_lift {roMem : Mem 64} {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env},
      (∀ f ∈ sccChunksFnsTables cs, f.Wf ∧ v2DrvFnNoStackalloc f = true) →
      (∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
        Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) →
      ∀ g a b xs m P E, m.inter roMem = ∅ → semChunksTables extSigs Γ₁ cs g a b xs m P E →
        semChunksTables extSigs Γ₂ cs g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  | [], _, _, _, _, hΓ => hΓ
  | c :: cs, extSigs, _, _, hwf, hΓ =>
    mf_semChunksTables_roDisj_lift cs (c.fns.map Fn.sig ++ extSigs)
      (fun f hf => hwf f (List.mem_append_right _ hf))
      (mf_chunkTables_roDisj_lift extSigs c (fun f hf => hwf f (List.mem_append_left _ hf)) hΓ)

private theorem mf_tcEngine_noStackalloc :
    ∀ f ∈ lkSfTcEngine_fns, f.Wf ∧ v2DrvFnNoStackalloc f = true := by
  have hchk : lkSfTcEngine_fns.all v2DrvFnNoStackalloc = true := by t_kernel_rfl
  exact fun f hf => ⟨lkSfTcEngine_fns_wf f hf, List.all_eq_true.mp hchk f hf⟩

private theorem mf_tcPlainCert_roDisj_lift {roMem : Mem 64} {Γ₁ Γ₂ : Env}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ →
      lkSfV2TcX64PlainSccCert.sem Γ₁ g a b xs m P E →
      lkSfV2TcX64PlainSccCert.sem Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E :=
  mf_semChunksTables_roDisj_lift lkSfV2TcX64PlainSccCert.chunks _
    (fun f hf => mf_tcEngine_noStackalloc f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ lkSfV2TcX64PlainSccCert.fns_eq ▸ hf))) hΓ

private theorem mf_tcCert_roDisj_lift {roMem : Mem 64} {Γ₁ Γ₂ : Env}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ →
      lkSfV2TcX64SccCert.sem Γ₁ g a b xs m P E →
      lkSfV2TcX64SccCert.sem Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E :=
  mf_semChunksTables_roDisj_lift lkSfV2TcX64SccCert.chunks _
    (fun f hf => mf_tcEngine_noStackalloc f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ lkSfV2TcX64SccCert.fns_eq ▸ hf))) hΓ

private theorem mf_nativeBins_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b) := by
  intro p a b xs m Q1 Q2 _ _ ⟨bin, hmem, ha, hb, haddr, hsp⟩ hImp
  subst ha; subst hb
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
  exact ⟨bin, hmem, rfl, rfl, haddr, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hm, fun m' hm' => hImp _ _ (hk m' hm')⟩

private theorem mf_nativeBins_roDisj (ro : RoState) :
    ∀ p a b xs m P E, m.inter ro.mem = ∅ →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m P E →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  intro p a b xs m P E hd ⟨bin, hmem, ha, hb, haddr, hsp⟩
  subst ha; subst hb
  rcases xs with ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
  obtain ⟨mB0, mR0, hu0, hd0, hB0, hm1⟩ := sep_iff.mp (by fperm hm :
    (bytes p0 b0.data.toList ⋆ (bytes p1 b1.data.toList ⋆ (bytes p2 (zeroByteArray wc).data.toList ⋆
      R))) m)
  obtain ⟨mB1, mR1, hu1, hd1, hB1, hm2⟩ := sep_iff.mp hm1
  obtain ⟨mB2, mR2, hu2, hd2, hB2, hR2⟩ := sep_iff.mp hm2
  have hNotRo : ∀ k, k ∈ m → k ∉ ro.mem := fun k hkm hkr => by
    have hi : k ∈ m.inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkm, hkr⟩
    rw [hd] at hi; exact ExtHashMap.not_mem_empty hi
  have hSubB0 : ∀ k, k ∈ mB0 → k ∈ m := fun k hk => by
    rw [← hu0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hk
  have hSubB1 : ∀ k, k ∈ mB1 → k ∈ m := fun k hk => by
    rw [← hu0, ← hu1, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]; exact Or.inr (Or.inl hk)
  have hSubB2 : ∀ k, k ∈ mB2 → k ∈ m := fun k hk => by
    rw [← hu0, ← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    exact Or.inr (Or.inr (Or.inl hk))
  have hSubR : ∀ k, k ∈ mR2 → k ∈ m := fun k hk => by
    rw [← hu0, ← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    exact Or.inr (Or.inr (Or.inr hk))
  have hmEq : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray wc).data.toList ⋆ Eq mR2) m := by
    have t := sep_iff.mpr ⟨mB0, mR0, hu0, hd0, hB0,
      sep_iff.mpr ⟨mB1, mR1, hu1, hd1, hB1, sep_iff.mpr ⟨mB2, mR2, hu2, hd2, hB2, rfl⟩⟩⟩
    fperm t
  refine ⟨bin, hmem, rfl, rfl, haddr, b0, b1, wc, hwp, Eq mR2, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, hmEq, fun m' hm' => ?_⟩
  have hDomSub : ∀ k, k ∈ m' → k ∈ m := by
    intro k hk
    obtain ⟨m0', mr0', hu0', _, h0', hm1'⟩ := sep_iff.mp (by fperm hm' :
      (region p0 b0.size ⋆ (region p1 b1.size ⋆ (region p2 wc ⋆ Eq mR2))) m')
    obtain ⟨m1', mr1', hu1', _, h1', hm2'⟩ := sep_iff.mp hm1'
    obtain ⟨m2', mr2', hu2', _, h2', hR'⟩ := sep_iff.mp hm2'
    subst hR'
    rw [← hu0', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk0 | hk1
    · have hB0' : region p0 b0.size mB0 := by
        refine ⟨b0.data.toList, ?_, ?_⟩
        · exact Array.length_toList
        · unfold bytes at hB0; exact hB0.symm
      exact hSubB0 k ((UnivAddDeclIndWpBase.region_mem_iff hB0' k).mpr
        ((UnivAddDeclIndWpBase.region_mem_iff h0' k).mp hk0))
    · rw [← hu1', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk1
      rcases hk1 with hk1 | hk2
      · have hB1' : region p1 b1.size mB1 := by
          refine ⟨b1.data.toList, ?_, ?_⟩
          · exact Array.length_toList
          · unfold bytes at hB1; exact hB1.symm
        exact hSubB1 k ((UnivAddDeclIndWpBase.region_mem_iff hB1' k).mpr
          ((UnivAddDeclIndWpBase.region_mem_iff h1' k).mp hk1))
      · rw [← hu2', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk2
        rcases hk2 with hk2 | hkr
        · have hB2' : region p2 wc mB2 := by
            refine ⟨(zeroByteArray wc).data.toList, ?_, ?_⟩
            · rw [zeroByteArray_data_toList, List.length_replicate]
            · unfold bytes at hB2; exact hB2.symm
          exact hSubB2 k ((UnivAddDeclIndWpBase.region_mem_iff hB2' k).mpr
            ((UnivAddDeclIndWpBase.region_mem_iff h2' k).mp hk2))
        · exact hSubR k hkr
  have hd' : m'.inter ro.mem = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hkr : k ∈ ro.mem
    · rw [ite_eq_left hkr]; exact ExtHashMap.getElem?_eq_none fun hkm' =>
        hNotRo k (hDomSub k hkm') hkr
    · rw [ite_eq_right hkr]
  have hm'R : (region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 wc ⋆ R) m' :=
    sep_mono_r (fun _ he => he ▸ hR2) hm'
  exact ⟨hd', hk m' hm'R⟩

private theorem mf_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  unfold sfCanonΓL1
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

private theorem mf_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem mf_sfCanonΓL1_wp (ro : RoState) :
    ∀ f ∈ lkSfRtLiveMod.fns, ∀ xs m P E, sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (sfCanonΓL1 lkSfRtLiveMod ro) sfBotCodeSpec f.body xs m P E :=
  foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup (fun _ _ h => nomatch h)

private theorem mf_sfCanonΓL1_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ → sfCanonΓL1 lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓL1 lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  intro g a b xs m P E hd h
  have hwf : ∀ f ∈ lkSfRtLive_fns, f.Wf := lkSfRtLive_fns_wf
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m P E at h
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m _ E
  generalize lkSfRtLive_fns = fns at hwf h ⊢
  exact v2Drv_foldFnEnv_roDisj_lift
    (fun _ _ _ _ _ _ _ _ hf => False.elim hf) (fun _ _ _ _ _ _ _ _ hf => False.elim hf)
    fns hwf g a b xs m P E hd h

private theorem mf_sfCanonΓL1_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) := by
  intro g a b xs m P Q E hImp h
  unfold sfCanonΓL1 at h ⊢
  generalize lkSfRtLiveMod.fns = fns at h ⊢
  exact v2Drv_foldFnEnv_post_mono ro sfBotCodeSpec fns
    (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ hf _ => False.elim hf)
    g a b xs m P Q E h hImp

attribute [local irreducible] sfCanonΓL1

private theorem mf_canonΓ2Plain_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod (fun G => lkSfV2TcX64PlainSccCert.sem G)
        ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod (fun G => lkSfV2TcX64PlainSccCert.sem G)
        ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  have h1b : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift (mf_sfCanonΓL1_roDisj ro) (fun _ _ _ _ _ _ _ _ h => False.elim h)
      lkSfAccHookMod.fns lkSfAccHook_fns_wf
  intro g a b xs m P E hd h
  dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
  by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
  · rw [ite_eq_left hm] at h ⊢; exact mf_tcPlainCert_roDisj_lift h1b g a b xs m P _ hd h
  · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ hd h

private theorem mf_canonΓ2Plain_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
  have h1b : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (mf_sfCanonΓL1_postMono ro)
  exact extendSemEnv_postMono _ h1b (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)

private theorem mf_canonPlain_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      lkSfV2X64CanonΓPlain ro g a b xs m P E →
      lkSfV2X64CanonΓPlain ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  have hL1 := mf_sfCanonΓL1_roDisj ro
  have h1b : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hL1 (fun _ _ _ _ _ _ _ _ h => False.elim h)
      lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h2P : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro g a b xs m P E hd h; dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢; exact mf_tcPlainCert_roDisj_lift h1b g a b xs m P _ hd h
    · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ hd h
  have hNb := v2Drv_foldFnEnv_roDisj_lift h2P (mf_nativeBins_roDisj ro)
    lkSfV2NbHelperMod.fns lkSfV2NbHelper_fns_wf
  have hSync := v2Drv_foldFnEnv_roDisj_lift (Ψ₁ := lkSfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
    hNb (fun _ _ _ _ _ _ _ _ h => False.elim h)
    lkSfV2SyncMod.fns lkSfV2Sync_fns_wf
  have hCbCode : ∀ p a b xs m P E, m.inter ro.mem = ∅ →
      lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro p a b xs m P E →
      lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro p a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro p a b xs m P E hd h
    rcases h with hNb0 | ⟨ha, hb, hca, hvm⟩
    · exact Or.inl (mf_nativeBins_roDisj ro p a b xs m P E hd hNb0)
    · subst ha; subst hb
      exact Or.inr ⟨rfl, rfl, hca, hL1 _ _ _ _ m P E hd hvm⟩
  have hCb := v2Drv_foldFnEnv_roDisj_lift hSync hCbCode lkSfV2CbCoreMod.fns lkSfV2CbCore_fns_wf
  exact v2Drv_foldFnEnv_roDisj_lift hCb (fun _ _ _ _ _ _ _ _ h => False.elim h)
    lkSfV2AccelCbMod.fns lkSfV2AccelCb_fns_wf

private theorem mf_canonPlain_postMono (ro : RoState) : EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
  have h1b : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (mf_sfCanonΓL1_postMono ro)
  have h2P : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) :=
    extendSemEnv_postMono _ h1b (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)
  have hNb := foldFnEnv_postMono ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    lkSfV2NbHelperMod.fns h2P
  have hSync := foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2SyncMod.fns hNb
  have hCb := foldFnEnv_postMono ro
    (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    lkSfV2CbCoreMod.fns hSync
  exact foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2AccelCbMod.fns hCb

/-! ## 2. Disjoint Pass-2 Canonical Env (`mfΓ`) & Exact Stage-Inclusion / Adapter Lifts -/

private def mfΨ1b (ro : RoState) : CodeSpecEnv :=
  fun p a b xs m Q X =>
    m.inter ro.mem = ∅ → lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b xs m Q X

private def mfΓ1b (ro : RoState) : Env :=
  foldFnEnv ro (mfΨ1b ro) (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns

private def mfΓ2 (ro : RoState) : Env :=
  extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) (mfΓ1b ro)

private def mfΓnb (ro : RoState) : Env :=
  foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (mfΓ2 ro) lkSfV2NbHelperMod.fns

private def mfΓpre (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2AdPre_fns

private def mfΨad (ro : RoState) : CodeSpecEnv :=
  lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain mfΓpre (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro

private def mfΓraw (ro : RoState) : Env :=
  foldFnEnv ro (mfΨad ro) (mfΓpre ro) lkSfV2AdPost_fns

private def mfΓ (ro : RoState) : Env :=
  fun g a b xs m P E => m.inter ro.mem = ∅ ∧ mfΓraw ro g a b xs m P E

private theorem mf_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem mf_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem mf_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem mf_full6_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++
     (lkSfAccHookMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2AdPre_fns.map Fn.name ++ lkSfV2AdPost_fns.map Fn.name))))).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨h1, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, ⟨hpost, _, _⟩, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩,
    d1Rest⟩ := hnd
  have hTc := mf_tcNames_iff
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨mf_tcBudget_nodup, hNbRest, fun a ha b hb =>
    dTcRest a ((hTc a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((hTc b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hTc b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem mf_canon_disj :
    (∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) ∧
    (∀ nm ∈ lkSfV2AdPre_fns.map Fn.name,
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) ∧
    (∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
  have hnd := mf_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, dPP⟩, dNA⟩, dTR⟩, d1bR⟩, d1R⟩ := hnd
  refine ⟨fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl,
    fun n hn h => (List.mem_append.mp h).elim
      (fun h => d1bR n h n (List.mem_append_left _ hn) rfl)
      (fun h => d1R n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl),
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h
      · exact dTR n h n (List.mem_append_left _ hn) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h
      · exact dNA n h n (List.mem_append_left _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h | h
      · exact dPP n h n hn rfl
      · exact dNA n h n (List.mem_append_right _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_right _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hn)))) rfl⟩

private theorem mf_canonPlain_xFree (ro : RoState) : EnvXFree (lkSfV2X64CanonΓPlain ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem mf_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {P : Post rs} {E : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q X, Ψ₁ p a b x m0 Q X → Ψ₂ p a b x m0 Q X)
    (h : Func.wpRoInd ro Γ₁ Ψ₁ f xs m P E) : Func.wpRoInd ro Γ₂ Ψ₂ f xs m P E :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q _ hg => hΓ g a b x m0 Q _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem mf_plain_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64PlainSccCert.sem (lkSfV2X64CanonΓPlain ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) := by
  have hnd := mf_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, _, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2B, dNb, dPre', dPost'⟩ := mf_canon_disj
  have hSyncPre : ∀ nm ∈ lkSfV2SyncMod.fns.map Fn.name, nm ∈ lkSfV2AdPre_fns.map Fn.name := by
    have h : (lkSfV2SyncMod.fns.map Fn.name).all
        (fun s => (lkSfV2AdPre_fns.map Fn.name).contains s) = true := by t_kernel_rfl
    exact fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)
  have hCbPost : ∀ nm ∈ lkSfV2CbCoreMod.fns.map Fn.name, nm ∈ lkSfV2AdPost_fns.map Fn.name := by
    have h : (lkSfV2CbCoreMod.fns.map Fn.name).all
        (fun s => (lkSfV2AdPost_fns.map Fn.name).contains s) = true := by t_kernel_rfl
    exact fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)
  have hAccPost : ∀ nm ∈ lkSfV2AccelCbMod.fns.map Fn.name, nm ∈ lkSfV2AdPost_fns.map Fn.name := by
    have h : (lkSfV2AccelCbMod.fns.map Fn.name).all
        (fun s => (lkSfV2AdPost_fns.map Fn.name).contains s) = true := by t_kernel_rfl
    exact fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)
  have hSyncNd : (lkSfV2SyncMod.fns.map Fn.name).Nodup := by decide
  have hCbNd : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by decide
  have hAccNd : (lkSfV2AccelCbMod.fns.map Fn.name).Nodup := by decide
  have dCbAcc : ∀ a ∈ lkSfV2CbCoreMod.fns.map Fn.name,
      ∀ b ∈ lkSfV2AccelCbMod.fns.map Fn.name, a ≠ b := by
    have h : (lkSfV2CbCoreMod.fns.map Fn.name).all
        (fun s => !(lkSfV2AccelCbMod.fns.map Fn.name).contains s) = true := by t_kernel_rfl
    intro a ha b hb heq; subst heq
    have hc := List.all_eq_true.mp h a ha
    rw [Bool.not_eq_true', List.contains_iff_mem.mpr hb] at hc; cases hc
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hdom1 := mf_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2P (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    mf_tcPlainNames_eq ▸ envDomSub_extendSem hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncMod.fns) hdomNb
  have hdomCb := envDomSub_foldFn (ro := ro)
    (Ψ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    (fns := lkSfV2CbCoreMod.fns) hdomSync
  have hx1 := mf_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (sfCanonΓ1bPlain lkSfRtLiveMod ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2P := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hxCb : EnvXFree Γcb := foldFnEnv_xFree _ _ _ _
  have d2 : ∀ n ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      n ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn => d2B n (mf_tcPlainNames_eq ▸ hn)
  have dSync : ∀ n ∈ lkSfV2SyncMod.fns.map Fn.name, n ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    fun n hn => dPre' n (hSyncPre n hn)
  have dCb : ∀ n ∈ lkSfV2CbCoreMod.fns.map Fn.name, n ∉ lkSfV2SyncMod.fns.map Fn.name ++
      (lkSfV2NbHelperMod.fns.map Fn.name ++ (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
    fun n hn hm => dPost' n (hCbPost n hn) ((List.mem_append.mp hm).elim
      (fun h => List.mem_append_left _ (hSyncPre n h)) (List.mem_append_right _))
  have dAcc : ∀ n ∈ lkSfV2AccelCbMod.fns.map Fn.name, n ∉ lkSfV2CbCoreMod.fns.map Fn.name ++
      (lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    fun n hn hm => (List.mem_append.mp hm).elim (fun h => dCbAcc n h n hn rfl) fun h =>
      dPost' n (hAccPost n hn) ((List.mem_append.mp h).elim
        (fun hs => List.mem_append_left _ (hSyncPre n hs)) (List.mem_append_right _))
  have hle_cb_acc : Env.le Γcb (lkSfV2X64CanonΓPlain ro) :=
    foldFnEnv_le (ro := ro) (Ψ := lkSfBotCodeSpec) hxCb hdomCb hAccNd dAcc
  have hle_sync_fin : Env.le Γsync (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_cb_acc g a b x m P E (foldFnEnv_le hxSync hdomSync hCbNd dCb g a b x m P E h)
  have hle_nb_fin : Env.le Γnb (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_sync_fin g a b x m P E (foldFnEnv_le hxNb hdomNb hSyncNd dSync g a b x m P E h)
  have hle_2_fin : Env.le Γ2P (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_nb_fin g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_fin : Env.le (sfCanonΓ1bPlain lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_2_fin g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_fin : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_1b_fin g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, lkSfV2X64CanonΓPlain ro s a b x m P E →
        Γ2P s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hm))))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h1
    have h3 := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' (List.mem_append_right _ hm))).mp h2
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h3
  have hL1Wp := mf_sfCanonΓL1_wp ro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h4'
    exact wpRoInd_mono (fun _ _ hp => hp) (fun _ _ _ _ hf0 => False.elim hf0) _ _
      (mf_wpRoInd_lift hle_1_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
        (hL1Wp f hf xs m P (fun _ _ _ _ => False)
          ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h4')))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h4'
    exact wpRoInd_mono (fun _ _ hp => hp) (fun _ _ _ _ hf0 => False.elim hf0) _ _
      (mf_wpRoInd_lift hle_1b_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
        (foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P (fun _ _ _ _ => False) h4'))
  · intro f hf xs m P E h; have hfmP := List.mem_map_of_mem (f := Fn.name) hf
    have h4' := hTo2 (List.mem_append_left _ (mf_tcPlainNames_eq ▸ hfmP)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'; rw [ite_eq_left hfmP] at h4'
    have hxm : EnvXMono (lkSfV2X64CanonΓPlain ro) :=
      fun _ _ _ _ _ _ _ _ _ h' => mf_canonPlain_xFree ro _ _ _ _ _ _ _ _ h'
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert hle_1b_fin _ _ _ _ _ _ _ h4')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' (List.mem_append_right _ hm))).mp h1'
    have h3' := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' hm)).mp h2'
    exact wpRoInd_mono (fun _ _ hp => hp) (fun _ _ _ _ hf0 => False.elim hf0) _ _
      (mf_wpRoInd_lift hle_nb_fin (fun _ _ _ _ _ _ _ h' => h')
        (foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P (fun _ _ _ _ => False) h3'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2Sync_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' hm)).mp h1'
    exact wpRoInd_mono (fun _ _ hp => hp) (fun _ _ _ _ hf0 => False.elim hf0) _ _
      (mf_wpRoInd_lift hle_sync_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
        (foldFnEnv_wp hxNb hdomNb hSyncNd dSync f hf xs m P (fun _ _ _ _ => False) h2'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2CbCore_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_left _ hfm))).mp h
    exact wpRoInd_mono (fun _ _ hp => hp) (fun _ _ _ _ hf0 => False.elim hf0) _ _
      (mf_wpRoInd_lift hle_cb_acc (fun p a b x m0 Q X h0 => by
          rcases h0 with h1 | ⟨ha, hb, hc, hv⟩
          · exact Or.inl h1
          · subst ha; subst hb; exact Or.inr ⟨rfl, rfl, hc, hle_1_fin _ _ _ _ m0 _ _ hv⟩)
        (foldFnEnv_wp hxSync hdomSync hCbNd dCb f hf xs m P (fun _ _ _ _ => False) h1'))
  · intro f hf; exact ⟨lkSfV2AccelCb_fns_wf f hf, foldFnEnv_wp hxCb hdomCb hAccNd dAcc f hf⟩

private theorem mf_pass2_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E, mfΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (mfΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E, mfΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (mfΓ ro)
        (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, ∀ xs m P E,
      mfΓ ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64SccCert.sem (mfΓ ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E, mfΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (mfΓ ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧ ∀ xs m P E, mfΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (mfΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧ ∀ xs m P E, mfΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (mfΓ ro)
        (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain mfΓ
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) := by
  have hnd := mf_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := mf_canon_disj
  have hdom1 := mf_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := mfΨ1b ro) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 := mf_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (mfΓ1b ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree (mfΓ2 ro) := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree (mfΓnb ro) := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (mfΓpre ro) := foldFnEnv_xFree _ _ _ _
  have hle_pre_raw : Env.le (mfΓpre ro) (mfΓraw ro) :=
    foldFnEnv_le (ro := ro) (Ψ := mfΨad ro) hxPre hdomPre hpost dPost'
  have hle_nb_raw : Env.le (mfΓnb ro) (mfΓraw ro) := fun g a b x m P E h =>
    hle_pre_raw g a b x m P E (foldFnEnv_le hxNb hdomNb hpre dPre' g a b x m P E h)
  have hle_2_raw : Env.le (mfΓ2 ro) (mfΓraw ro) := fun g a b x m P E h =>
    hle_nb_raw g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_raw : Env.le (mfΓ1b ro) (mfΓraw ro) := fun g a b x m P E h =>
    hle_2_raw g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_raw : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (mfΓraw ro) :=
    fun g a b x m P E h => hle_1b_raw g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hPresL1 := mf_sfCanonΓL1_roDisj ro
  have hPresΨ1b : ∀ p a b xs m P E, m.inter ro.mem = ∅ → mfΨ1b ro p a b xs m P E →
      lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro p a b xs m P E hd h
    obtain ⟨hca, ha, hb, hpl⟩ := h hd; subst ha; subst hb
    exact ⟨hca, rfl, rfl, mf_canonPlain_roDisj ro _ _ _ xs m P E hd hpl⟩
  have hPresΨ1bSelf : ∀ p a b xs m P E, m.inter ro.mem = ∅ → mfΨ1b ro p a b xs m P E →
      mfΨ1b ro p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    fun p a b xs m P E hd h _ => hPresΨ1b p a b xs m P E hd h
  have hPres1b : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓ1b ro g a b xs m P E →
      mfΓ1b ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hPresL1 hPresΨ1bSelf lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have hPres2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓ2 ro g a b xs m P E →
      mfΓ2 ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro g a b xs m P E hd h; dsimp only [mfΓ2, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢; exact mf_tcCert_roDisj_lift hPres1b g a b xs m P _ hd h
    · rw [ite_eq_right hm] at h ⊢; exact hPres1b g a b xs m P _ hd h
  have hPresNb : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓnb ro g a b xs m P E →
      mfΓnb ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hPres2 (mf_nativeBins_roDisj ro)
      lkSfV2NbHelperMod.fns lkSfV2NbHelper_fns_wf
  have hSplit3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  have hPreWf : ∀ f ∈ lkSfV2AdPre_fns, f.Wf := fun f hf =>
    lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_left _ hf)
  have hPostWf : ∀ f ∈ lkSfV2AdPost_fns, f.Wf := fun f hf =>
    lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_right _ hf)
  have hPresPre : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓpre ro g a b xs m P E →
      mfΓpre ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hPresNb (fun _ _ _ _ _ _ _ _ h => False.elim h)
      lkSfV2AdPre_fns hPreWf
  have hLiftPre : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓpre ro g a b xs m P E →
      mfΓ ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    fun g a b xs m P E hd0 h0 =>
      ⟨hd0, hle_pre_raw g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E
        (hPresPre g a b xs m P E hd0 h0)⟩
  have hPresAdCode : ∀ p a b xs m P E, m.inter ro.mem = ∅ → mfΨad ro p a b xs m P E →
      lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain mfΓ (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
        p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro p a b xs m P E hd h
    rcases h with ⟨g, hg, hca, ha, hb, h1⟩ | ⟨hca, ha, hb, h2⟩ | ⟨hca, ha, hb, h3⟩ |
        ⟨hca, ha, hb, h4⟩ | h5
    · subst ha; subst hb
      exact Or.inl ⟨g, hg, hca, rfl, rfl, hLiftPre g.name g.as g.rs xs m P E hd h1⟩
    · subst ha; subst hb
      exact Or.inr (Or.inl ⟨hca, rfl, rfl, hLiftPre _ _ _ xs m P E hd h2⟩)
    · subst ha; subst hb
      exact Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl, mf_canonPlain_roDisj ro _ _ _ xs m P E hd h3⟩))
    · subst ha; subst hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl, hLiftPre _ _ _ xs m P E hd h4⟩)))
    · dsimp only [lkSfV2CbCoreCodeSpec, lkSfCoreVmCodeSpec, lkSfSingletonCodeSpec] at h5
      rcases h5 with hNb0 | ⟨rfl, rfl, hca, hvm⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (mf_nativeBins_roDisj ro p a b xs m P E hd hNb0)))))
      · have hcv := mf_canonPlain_roDisj ro "lk_sf_corevm_exec_cb"
          [i64, i64, i64, i64, i64, i64] [i32] xs m P E hd hvm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca, hcv⟩))))
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, mfΓraw ro s a b x m P E → mfΓ2 ro s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [mfΓraw, mfΓpre] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' (List.mem_append_right _ hm))).mp h1
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h2
  have hL1Wp := mf_sfCanonΓL1_wp ro
  have hDrop : ∀ {rs : List Ty} {ΓX : Env} {ΨX : CodeSpecEnv} {e : Expr Val Cont rs} {m : Mem 64}
      {P : Post rs} {E : XPost},
      wpRoInd ro ΓX ΨX (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') (fun _ _ _ _ => False) e m →
      wpRoInd ro ΓX ΨX P E e m :=
    fun h => wpRoInd_mono (fun _ _ ⟨_, hp⟩ => hp) (fun _ _ _ _ hx => False.elim hx) _ _ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E ⟨hd, h⟩ => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [mfΓ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h3'
    have h1w := hL1Wp f hf xs m P _ ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h3')
    exact hDrop (v2Drv_wpRoInd_roDisj_lift (lkSfRtLive_fns_wf f hf)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0, hle_1_raw g a b x m0 _ X (hPresL1 g a b x m0 Q X hd0 hg)⟩)
      (fun _ _ _ _ _ _ _ _ h0 => False.elim h0) hd h1w)
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E ⟨hd, h⟩ => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [mfΓ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h3'
    have h1bw := foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P _ h3'
    exact hDrop (v2Drv_wpRoInd_roDisj_lift (lkSfAccHook_fns_wf f hf)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0,
        hle_1b_raw g a b x m0 _ X (hPres1b g a b x m0 Q X hd0 hg)⟩)
      hPresΨ1b hd h1bw)
  · intro f hf xs m P E ⟨hd, h⟩; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    have h3' := hTo2 (List.mem_append_left _ hfm) h
    dsimp only [mfΓ2, extendSemEnv] at h3'; rw [ite_eq_left hfm] at h3'
    have hLift := mf_tcCert_roDisj_lift (Γ₂ := mfΓ ro)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0,
        hle_1b_raw g a b x m0 _ X (hPres1b g a b x m0 Q X hd0 hg)⟩)
      f.name f.as f.rs xs m P _ hd h3'
    have hPm1b : EnvPostMono (mfΓ1b ro) :=
      foldFnEnv_postMono ro (mfΨ1b ro) lkSfAccHookMod.fns (mf_sfCanonΓL1_postMono ro)
    have hPmΓ : EnvPostMono (mfΓ ro) := fun g a b x m0 P1 P2 E0 hImp h => by
      dsimp only [mfΓ] at h ⊢
      rcases h with ⟨hd0, h0⟩
      exact ⟨hd0, foldFnEnv_postMono ro (mfΨad ro) lkSfV2AdPost_fns
        (foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2AdPre_fns
          (foldFnEnv_postMono ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            lkSfV2NbHelperMod.fns
            (extendSemEnv_postMono _ hPm1b
              (linkedCertSccTables_sem_postMono lkSfV2TcX64SccCert hPm1b))))
        g a b x m0 P1 P2 E0 hImp h0⟩
    have hPm := linkedCertSccTables_sem_postMono lkSfV2TcX64SccCert hPmΓ
    have hxm : EnvXMono (mfΓ ro) :=
      fun _ _ _ _ _ _ _ _ _ ⟨hd0, h'⟩ => ⟨hd0, foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h'⟩
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (hPm f.name f.as f.rs xs m _ P _ (fun _ _ ⟨_, hp⟩ => hp) hLift)
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E ⟨hd, h⟩ => ?_⟩
    dsimp only [mfΓraw, mfΓpre] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h'
      (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' hm)).mp h1'
    have hnbw := foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P _ h2'
    exact hDrop (v2Drv_wpRoInd_roDisj_lift (lkSfV2NbHelper_fns_wf f hf)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0,
        hle_nb_raw g a b x m0 _ X (hPresNb g a b x m0 Q X hd0 hg)⟩)
      (mf_nativeBins_roDisj ro) hd hnbw)
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨hPreWf f hf, fun xs m P E ⟨hd, h⟩ => ?_⟩
    dsimp only [mfΓraw] at h
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h' (List.mem_append_left _ hfm))).mp h
    have hprew := foldFnEnv_wp hxNb hdomNb hpre dPre' f hf xs m P _ h1'
    exact hDrop (v2Drv_wpRoInd_roDisj_lift (hPreWf f hf)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0,
        hle_pre_raw g a b x m0 _ X (hPresPre g a b x m0 Q X hd0 hg)⟩)
      (fun _ _ _ _ _ _ _ _ h0 => False.elim h0) hd hprew)
  · intro f hf; refine ⟨hPostWf f hf, fun xs m P E ⟨hd, h⟩ => ?_⟩
    have hpostw := foldFnEnv_wp hxPre hdomPre hpost dPost' f hf xs m P (fun _ _ _ _ => False)
      (foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h)
    have hPresRaw : ∀ g a b xs m P E, m.inter ro.mem = ∅ → mfΓraw ro g a b xs m P E →
        mfΓraw ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
      v2Drv_foldFnEnv_roDisj_lift hPresPre
        (fun p a b x m0 Q X hd0 hp => by
          rcases hp with ⟨g, hg, hca, ha, hb, h1⟩ | ⟨hca, ha, hb, h2⟩ | ⟨hca, ha, hb, h3⟩ |
              ⟨hca, ha, hb, h4⟩ | h5
          · subst ha; subst hb; exact Or.inl ⟨g, hg, hca, rfl, rfl, hPresPre _ _ _ x m0 Q X hd0 h1⟩
          · subst ha; subst hb; exact Or.inr (Or.inl ⟨hca, rfl, rfl,
              hPresPre _ _ _ x m0 Q X hd0 h2⟩)
          · subst ha; subst hb; exact Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl,
              mf_canonPlain_roDisj ro _ _ _ x m0 Q X hd0 h3⟩))
          · subst ha; subst hb; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl,
              hPresPre _ _ _ x m0 Q X hd0 h4⟩)))
          · dsimp only [lkSfV2CbCoreCodeSpec, lkSfCoreVmCodeSpec, lkSfSingletonCodeSpec] at h5
            rcases h5 with hNb0 | ⟨rfl, rfl, hca, hvm⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (mf_nativeBins_roDisj ro p a b x m0 Q X hd0 hNb0)))))
            · have hcv := mf_canonPlain_roDisj ro "lk_sf_corevm_exec_cb"
                [i64, i64, i64, i64, i64, i64] [i32] x m0 Q X hd0 hvm
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca, hcv⟩)))))
        lkSfV2AdPost_fns hPostWf
    exact hDrop (v2Drv_wpRoInd_roDisj_lift (hPostWf f hf)
      (fun g a b x m0 Q X hd0 hg => ⟨hd0, hPresRaw g a b x m0 Q X hd0 hg⟩)
      hPresAdCode hd hpostw)

/-! ## 3. Real X64 `hCb`, `hAdRo`, Lifecycle, Guard, & Non-Null `.rodata` Discharges -/

mutual
private theorem mf_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → exprNoCallInd e₂ = true →
      ∀ {Q : Post rs} {X : XPost} m,
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hno
  cases hwf with
  | let_ _ hk => intro Q X m h; exact Op.wp_mono (fun r =>
      mf_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk => intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp,
      mf_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk => intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp,
      mf_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk => intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv,
      mf_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, mf_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk =>
    intro Q X m ⟨P, E, hc, hP, hE⟩
    exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => mf_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk =>
    intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => mf_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone => ?_⟩
    exact mf_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
      (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ =>
        hdone res mout ⟨m', hm', mf_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => mf_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => mf_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno
    intro Q X m h Js hcl
    refine mf_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (mf_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem mf_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → blocksNoCallInd bs₂ = true →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) m,
        wpRoInd ro Γ₁ Ψ₁ Q X (bs₁.get i xs) m → wpRoInd ro Γ₂ Ψ₂ Q X (bs₁.get i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hno
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | cons hb hbs =>
    simp only [blocksNoCallInd, Bool.and_eq_true] at hno
    intro Q X ts i xs m h
    cases i with
    | here => exact mf_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact mf_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem mf_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf ∧ fnNoCallInd f = true) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hwf => by
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, mf_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact mf_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem mf_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, mf_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact mf_foldFnEnv_le_code hstep hΨ fs

private theorem mf_accelCbEnv_le_canonPlain (ro : RoState) :
    Env.le (sfV2AccelCbEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)) (lkSfV2X64CanonΓPlain ro) := by
  have hSplit : lkSfV2CbAll_fns = lkSfV2NbHelperMod.fns ++
      (lkSfV2SyncMod.fns ++ (lkSfV2CbCoreMod.fns ++ lkSfV2AccelCbMod.fns)) := by
    dsimp only [lkSfV2CbAll_fns, UnivV2AccelTcSafeCbLifts.lkSfV2CbPreAccel_fns,
      lkSfV2NbHelperMod, lkSfV2SyncMod, lkSfV2CbCoreMod, lkSfV2AccelCbMod,
      lkSfV2NbHelper_fns, lkSfV2SyncSrc_fns, lkSfV2NbCbSrc_fns, lkSfV2ModeVSrc_fns]
    rfl
  have hBaseEq : Env.le
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
    intro g a b xs m P E h; dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left (mf_tcPlainNames_eq ▸ (mf_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((mf_tcNames_iff g).mp (mf_tcPlainNames_eq ▸ h')))]; exact h
  have hSyncNo : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2SyncMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2Sync_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hAccNo : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2AccelCbMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2AccelCb_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hx0 : EnvXFree (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := extendSemEnv_xFree _ _ _
  dsimp only [sfV2AccelCbEnv, lkSfV2X64CanonΓPlain]
  rw [hSplit, foldFnEnv_append _ _ hx0, foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _)]
  have h1 := mf_foldFnEnv_le_code (ro := ro) (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := mf_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := mf_foldFnEnv_le_code (ro := ro) (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) h2
    (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact mf_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h3 lkSfV2AccelCbMod.fns hAccNo

private theorem mf_adTc_and_ind_le_pre (ro : RoState) :
    Env.le (sfV2AdTcEnv ro (mfΨ1b ro) (fun G => lkSfV2TcX64SccCert.sem G) (mfΓ1b ro)) (mfΓpre ro) ∧
    Env.le (sfV2SimpleIndEnv ro sfBotCodeSpec
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) (mfΓ1b ro))) (mfΓpre ro) := by
  have hnd := mf_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨hnb, ⟨hpre, _, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨_, _, dNb, _, _⟩ := mf_canon_disj
  have hdom1 := mf_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := mfΨ1b ro) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have h2sLe : Env.le
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) (mfΓ1b ro)) (mfΓ2 ro) := by
    intro g a b xs m Q X h; dsimp only [mfΓ2, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h; rw [ite_eq_left ((mf_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((mf_tcNames_iff g).mp h'))]; exact h
  have h2sToNb : Env.le
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G) (mfΓ1b ro)) (mfΓnb ro) := fun g a b xs m Q X h =>
    foldFnEnv_le (extendSemEnv_xFree _ _ _) hdom2 hnb dNb g a b xs m Q X (h2sLe g a b xs m Q X h)
  have hSyncNo : ∀ f ∈ lkSfV2SyncSrc_fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2SyncSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2SimpleInd_fns_wf f (by
      dsimp only [lkSfV2SimpleInd_fns]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hf)))), List.all_eq_true.mp hc f hf⟩
  have hAdCbNo : ∀ f ∈ lkSfV2AdCbSrc_fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2AdCbSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    have hSp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns,
        lkSfV2AdPost_fns]; simp only [List.append_assoc]
    exact fun f hf => ⟨lkSfV2AdLayer_fns_wf f (hSp ▸ List.mem_append_left _
      (by dsimp only [lkSfV2AdPre_fns]; exact List.mem_append_right _ hf)),
      List.all_eq_true.mp hc f hf⟩
  have hIndNo : ∀ f ∈ lkSfV2SimpleInd_fns, f.Wf ∧ fnNoCallInd f = true := by
    have h1 : lkSfV2SyncSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    have h2 : lkSfV2IndHelperSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    have h3 : lkSfV2IndCheckSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    have h4 : lkSfV2IndBuildSrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    have h5 : lkSfV2IndEntrySrc_fns.all fnNoCallInd = true := by t_kernel_rfl
    intro f hf; refine ⟨lkSfV2SimpleInd_fns_wf f hf, ?_⟩
    simp only [lkSfV2SimpleInd_fns, List.mem_append, or_assoc] at hf
    rcases hf with h | h | h | h | h
    · exact List.all_eq_true.mp h1 f h
    · exact List.all_eq_true.mp h2 f h
    · exact List.all_eq_true.mp h3 f h
    · exact List.all_eq_true.mp h4 f h
    · exact List.all_eq_true.mp h5 f h
  have hxNb : EnvXFree (mfΓnb ro) := foldFnEnv_xFree _ _ _ _
  constructor
  · let midPre := lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
      lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns
    have hPreSp : lkSfV2AdPre_fns = (lkSfV2SyncSrc_fns ++ midPre) ++ lkSfV2AdCbSrc_fns := by
      dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns, midPre]; simp only [List.append_assoc]
    have hpre' := hpre
    rw [hPreSp, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hpre'
    obtain ⟨⟨_, hMidNd, dSyncMid⟩, _, _⟩ := hpre'
    have hSyncLe := mf_foldFnEnv_noCallInd_le (ro := ro) (Ψ₁ := mfΨ1b ro) (Ψ₂ := lkSfBotCodeSpec)
      h2sToNb lkSfV2SyncSrc_fns hSyncNo
    have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
      (fns := lkSfV2SyncSrc_fns) hdomNb
    have hMidLe : Env.le (foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2SyncSrc_fns)
        (foldFnEnv ro lkSfBotCodeSpec (foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2SyncSrc_fns)
          midPre) :=
      foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomSync hMidNd fun nm hnm hm => by
        rcases List.mem_append.mp hm with hs | hrest
        · exact dSyncMid nm hs nm hnm rfl
        · exact mf_canon_disj.2.2.2.1 nm
            (hPreSp ▸ List.map_append .. ▸ List.mem_append_left _
              (List.map_append .. ▸ List.mem_append_right _ hnm)) hrest
    have hPre2 : mfΓpre ro = foldFnEnv ro lkSfBotCodeSpec
        (foldFnEnv ro lkSfBotCodeSpec (foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2SyncSrc_fns)
          midPre) lkSfV2AdCbSrc_fns := by
      dsimp only [mfΓpre]
      rw [hPreSp, foldFnEnv_append ro lkSfBotCodeSpec hxNb,
        foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    rw [hPre2]
    dsimp only [sfV2AdTcEnv, UnivV2AccelTcSafeTop.lkSfV2AdTc_fns]
    rw [foldFnEnv_append _ _ (extendSemEnv_xFree _ _ _)]
    exact mf_foldFnEnv_noCallInd_le (ro := ro) (Ψ₁ := mfΨ1b ro) (Ψ₂ := lkSfBotCodeSpec)
      (fun g a b x m Q X h => hMidLe g a b x m Q X (hSyncLe g a b x m Q X h))
      lkSfV2AdCbSrc_fns hAdCbNo
  · have hPreSp :
      lkSfV2AdPre_fns = lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
      dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns]; simp only [List.append_assoc]
    have hpre' := hpre
    rw [hPreSp, List.map_append, List.nodup_append] at hpre'
    obtain ⟨_, hTailNd, dIndTail⟩ := hpre'
    have hIndLe := mf_foldFnEnv_noCallInd_le (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ :=
      lkSfBotCodeSpec)
      h2sToNb lkSfV2SimpleInd_fns hIndNo
    have hdomInd := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
      (fns := lkSfV2SimpleInd_fns) hdomNb
    have hPre2 : mfΓpre ro = foldFnEnv ro lkSfBotCodeSpec
        (foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2SimpleInd_fns)
        (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
      dsimp only [mfΓpre]; rw [hPreSp, foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    rw [hPre2]
    intro g a b x m Q X h
    exact foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomInd hTailNd (fun nm hnm hm => by
      rcases List.mem_append.mp hm with hi | hrest
      · exact dIndTail nm hi nm hnm rfl
      · exact mf_canon_disj.2.2.2.1 nm
          (hPreSp ▸ List.map_append .. ▸ List.mem_append_right _ hnm) hrest)
      g a b x m Q X (hIndLe g a b x m Q X h)

private theorem mf_pre_lifecycle_and_guard (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (mfΓpre ro) ∧
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (mfΓpre ro) ∧
    (mfΓpre ro).Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) ∧
    (mfΓpre ro).Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec ∧
    (mfΓpre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec ∧
    (mfΓpre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec ∧
    (mfΓpre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec := by
  have hnd := mf_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, _, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', _⟩ := mf_canon_disj
  have hdom1 := mf_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := mfΨ1b ro) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have h1_1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (mfΓ1b ro) :=
    foldFnEnv_le (mf_sfCanonΓL1_xFree ro) hdom1 h1b d1b
  have h1b_2 : Env.le (mfΓ1b ro) (mfΓ2 ro) :=
    extendSemEnv_le (foldFnEnv_xFree _ _ _ _) hdom1b d2
  have h2_nb : Env.le (mfΓ2 ro) (mfΓnb ro) :=
    foldFnEnv_le (extendSemEnv_xFree _ _ _) hdom2 hnb dNb
  have hnb_pre : Env.le (mfΓnb ro) (mfΓpre ro) :=
    foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre dPre'
  have h1_nb : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (mfΓnb ro) := fun g a b x m P E h =>
    h2_nb g a b x m P E (h1b_2 g a b x m P E (h1_1b g a b x m P E h))
  have h1_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (mfΓpre ro) := fun g a b x m P E h =>
    hnb_pre g a b x m P E (h1_nb g a b x m P E h)
  have h1E_nb : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (mfΓnb ro) :=
    fun g a b x m P E h => h1_nb g a b x m P E (sfCanonΓL1_empty_le_ro ro g a b x m P E h)
  have h1E_pre : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (mfΓpre ro) :=
    fun g a b x m P E h => hnb_pre g a b x m P E (h1E_nb g a b x m P E h)
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hTcInitMem : "lk_tc_state_init" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
    have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains "lk_tc_state_init" =
      true := by
      rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
    exact List.contains_iff_mem.mp h
  have hTcDestMem : "lk_tc_state_destroy" ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
    have h : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).contains "lk_tc_state_destroy" =
      true := by
      rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]; t_kernel_rfl
    exact List.contains_iff_mem.mp h
  have hStInitSem := sfL2_has_tc_state_init_ext lkSfV2TcX64BudgetApi h1_1b hndRt
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStDestSem := sfL2_has_tc_state_destroy_ext lkSfV2TcX64BudgetApi h1_1b hndRt
    (k := 7864320) (by decide) (by decide) (Nat.le_refl _)
  have hStInit : (mfΓpre ro).Has "lk_tc_state_init" lkTcStateInitExtSpec := fun xs m Q X hs => by
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold mfΓ2 extendSemEnv; rw [ite_eq_left hTcInitMem]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStInitSem xs m Q _ hs)
  have hStDest : (mfΓpre ro).Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := fun xs m Q X hs =>
    by
    refine hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X ?_)
    unfold mfΓ2 extendSemEnv; rw [ite_eq_left hTcDestMem]
    exact lkSfV2TcX64BudgetApi.hsem _ _ _ _ xs m Q _ (hStDestSem xs m Q _ hs)
  have hHkInit1b : (mfΓ1b ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec := by
    unfold mfΓ1b
    exact foldFnEnv_has_of_wpRoInd_split (pre := [lk_tc_set_err])
      (post := lkTcAccel_fns.drop 1 ++ lkTcAccelLive_fns)
      (mf_sfCanonΓL1_xFree ro) (by decide)
      (fun xs m Q hs => lk_cpp0_accel_hooks_init_wpRoInd ro _ _ xs m Q _ hs)
      lkCpp0AccelHooksInitSpec_xfree
  have hHkInit : (mfΓpre ro).Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec :=
    fun xs m Q X hs => hnb_pre _ _ _ xs m Q X (h2_nb _ _ _ xs m Q X
      (h1b_2 _ _ _ xs m Q X (hHkInit1b xs m Q X hs)))
  have hShort : (mfΓpre ro).Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]) := by
    let hPre := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 1
    let hMid := lkSfV2IndHelperSrc_fns.drop 3 ++ lkSfV2IndCheckSrc_fns ++
      lkSfV2IndBuildSrc_fns ++ lkSfV2IndEntrySrc_fns
    have hSplitPre : lkSfV2AdPre_fns =
        hPre ++ lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name ::
          (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
      have hH : lkSfV2IndHelperSrc_fns =
          lkSfV2IndHelperSrc_fns.take 1 ++
            lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name :: lkSfV2IndHelperSrc_fns.drop 3 :=
              rfl
      dsimp only [lkSfV2AdPre_fns, lkSfV2SimpleInd_fns, hPre, hMid]
      conv => lhs; rw [hH]
      simp only [List.append_assoc, List.cons_append]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        have hH : lkSfV2IndHelperSrc_fns =
            lkSfV2IndHelperSrc_fns.take 1 ++
              lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name :: lkSfV2IndHelperSrc_fns.drop 3 :=
                rfl
        dsimp only [lkSfV2SimpleInd_fns]; rw [hH]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))))
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        have hH : lkSfV2IndHelperSrc_fns =
            lkSfV2IndHelperSrc_fns.take 1 ++
              lk_v2_ind_mk_short_str :: lk_v2_ind_mk_short_name :: lkSfV2IndHelperSrc_fns.drop 3 :=
                rfl
        dsimp only [lkSfV2SimpleInd_fns]; rw [hH]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have hNmNotSuf : "lk_v2_ind_mk_short_name" ∉
        (hMid ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name := by
      have hnd0 := hpre
      rw [hSplitPre, List.map_append, List.map_cons, List.map_cons,
        List.nodup_append, List.nodup_cons, List.nodup_cons] at hnd0
      exact hnd0.2.1.2.1
    let Γa := foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) hPre
    have hL1a : ∀ g a b, g ∈ ["lk_alloc_string", "lk_name_anon", "lk_name_mk_str"] →
        ∀ xs m P E, sfCanonΓL1 lkSfRtLiveMod ro g a b xs m P E → Γa g a b xs m P E := by
      intro g a b hgm xs m P E hg
      have hnin : g ∉ hPre.map Fn.name := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm
        rcases hgm with rfl | rfl | rfl <;> decide
      dsimp only [Γa]; rw [foldFnEnv_eq_of_not_mem hnin]; exact h1_nb g a b xs m P E hg
    have hStrLe : ∀ xs m P E,
        extendFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lk_v2_ind_mk_short_str
          "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m P E →
        extendFnEnv ro lkSfBotCodeSpec Γa lk_v2_ind_mk_short_str
          "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m P E := by
      intro xs m P E h
      dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢
      obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' Q' X' hg =>
          ?_) xs m P _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact hL1a _ _ _ (by simp) x m' Q' X' hg
    have hxNb : EnvXFree (mfΓnb ro) := foldFnEnv_xFree _ _ _ _
    intro xs m Q X hs
    dsimp only [mfΓpre]
    rw [hSplitPre, foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    dsimp only [foldFnEnv]
    rw [foldFnEnv_eq_of_not_mem hNmNotSuf]
    dsimp only [foldFnEnv, extendFnEnv] at hs ⊢
    have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
    rw [ite_eq_left hEqNm] at hs ⊢
    obtain ⟨_, _, hw⟩ := hs
    refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
      (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
        ("lk_name_mk_str", [i64, i64, i64], [i64])])
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' Q' X' hg => ?_) xs m Q _ hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hStrLe x m' Q' X' hg
    · dsimp only [extendFnEnv] at hg ⊢
      have hneA : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name := by decide
      rw [ite_eq_right hneA] at hg ⊢
      exact hL1a _ _ _ (by simp) x m' Q' _ hg
    · dsimp only [extendFnEnv] at hg ⊢
      have hneM : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name := by decide
      rw [ite_eq_right hneM] at hg ⊢
      exact hL1a _ _ _ (by simp) x m' Q' _ hg
  have hGd : (mfΓpre ro).Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec := by
    have hSp : lkSfV2AdPre_fns = (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns :=
      rfl
    have hpre' := hpre; rw [hSp, List.map_append, List.nodup_append] at hpre'
    obtain ⟨hSGnd, _, _⟩ := hpre'
    have hL1Ind : Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
        (foldFnEnv ro lkSfBotCodeSpec (mfΓnb ro) lkSfV2SimpleInd_fns) := by
      have hpre2 := hSGnd; rw [List.map_append, List.nodup_append] at hpre2
      intro g a b x m P E h
      exact foldFnEnv_le (foldFnEnv_xFree _ _ _ _) hdomNb hpre2.1
        (fun nm hnm hm => mf_canon_disj.2.2.2.1 nm
          (hSp ▸ List.map_append .. ▸ List.mem_append_left _
            (List.map_append .. ▸ List.mem_append_left _ hnm)) hm)
        g a b x m P E (h1_nb g a b x m P E h)
    have hGdLe := mf_foldFnEnv_le_code (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
      hL1Ind (fun _ _ _ _ _ _ _ h => h) lkSfV2GuardSrc_fns
    have hGdAt := sfV2GuardEnv_has_v2_decl_depth_no_mdata ro sfBotCodeSpec hndRt
    have hxNb : EnvXFree (mfΓnb ro) := foldFnEnv_xFree _ _ _ _
    intro xs m Q X hs
    dsimp only [mfΓpre]
    rw [hSp, foldFnEnv_append ro lkSfBotCodeSpec hxNb,
      foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdCbSrc_fns.map Fn.name),
      foldFnEnv_append ro lkSfBotCodeSpec hxNb]
    exact hGdLe _ _ _ xs m Q X (hGdAt xs m Q X hs)
  exact ⟨h1E_pre, h1_pre, hShort, hGd, hStInit, hStDest, hHkInit⟩

private theorem mf_rodataList_length (img : RoCodeImage) (hle : img.rodataOff ≤ img.text.size) :
    img.rodataList.length = img.text.size - img.rodataOff := by
  change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
  rw [ByteArray.size_extract]; omega

private theorem mf_checkRoDefsInImgAt_bounds (img : RoCodeImage) (roBytes : List UInt8) :
    ∀ (ds : List RodataDef) (cursor : Nat),
      checkRoDefsInImgAt img roBytes cursor ds = true →
      ∀ d ∈ ds, ∃ off, img.roEntry? d.name = some off ∧
        img.rodataOff ≤ off ∧ off - img.rodataOff + d.byteSize ≤ roBytes.length
  | [], _, _, _, hd => nomatch hd
  | d0 :: ds, cursor, hchk, d, hd => by
    unfold checkRoDefsInImgAt at hchk
    cases hoff : img.roEntry? d0.name with
    | none => simp [hoff] at hchk
    | some off =>
      rw [hoff] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨off, hoff, hchk.1.1.2.2.2.1, hchk.1.1.2.2.2.2.2⟩
      · exact mf_checkRoDefsInImgAt_bounds img roBytes ds _ hchk.2 d hd'

private theorem mf_roEntry_ne_zero (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64)
    (d : RodataDef) (hMem : d ∈ lkSfV2KissatRoDefs) (hPos : 0 < d.byteSize) :
    ∃ p : BitVec 64,
      (lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)).addr d.name = some p ∧
      p ≠ 0#64 := by
  have hChk := lkSfV2KissatX64Img_built.2.2.2.1
  unfold checkRoImgConformsAt at hChk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
  have hRoLe : lkSfV2KissatX64Img.rodataOff ≤ lkSfV2KissatX64Img.text.size := hChk.1.1
  have hRoLen := mf_rodataList_length lkSfV2KissatX64Img hRoLe
  obtain ⟨off, hOff, hGeRo, hEnd⟩ :=
    mf_checkRoDefsInImgAt_bounds lkSfV2KissatX64Img lkSfV2KissatX64Img.rodataList
      lkSfV2KissatRoDefs 0 hChk.2 d hMem
  have hRoPos : 0 < lkSfV2KissatX64Img.rodataOff := by
    rw [lkSfV2KissatX64Img_size_eq.2.2]; decide
  have hOffPos : 0 < off := by omega
  have hOffLt : off < lkSfV2KissatX64Img.text.size := by omega
  refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, by simp [RoCodeImage.roStateAtWith, hOff],
    fun h0 => ?_⟩
  have hNat := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  have hBaseEq : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
  rw [hBaseEq] at hNat
  have hSmall : baseAddr.toUInt64.toNat + off < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt hSmall] at hNat
  change baseAddr.toUInt64.toNat + off = 0 at hNat; omega

/-! ## 4. Headline End-to-End X64 Total Memory Safety & Zero-Hypothesis Concrete Witness -/

/-- **Headline X64 Total Memory Safety on Real Compiled `1,345`-fn `lkSfV2KissatX64Img`
(`lkSfV2KissatX64_v2Std3_noMData_totalMemSafe_byteSemRoRel8M`):**
proves complete `Amd64.Native.byteSemRoRel8M` (`8 MiB` stack) total memory safety (`0` leaks,
`XPost := False`, writing an `8`-byte `hits` output buffer) of `lk_sf_v2_check_single_file_std3`
across the ENTIRE `lkSfV2SingleFileStd3NoMDataDom slabLen maxNativeArenaBytes` domain with
**ZERO memory-safety hooks** (`0` `hTc4`, `0` `hInd`, `0` `hCacheWfBridge`, `0` `hJitExec`,
`0` `hDecMvRo`, `0` `hΓ1b` — ONLY `hSlabFit : slabLen < 2 ^ 64`!)! -/
theorem lkSfV2KissatX64_v2Std3_noMData_totalMemSafe_byteSemRoRel8M
    {slabLen : Nat} (hSlabFit : slabLen < 2 ^ 64) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (lkSfV2SingleFileStd3NoMDataDom slabLen maxNativeArenaBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen)
      (fun _ obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8) := by
  have hmemFn :
      (⟨"lk_sf_v2_check_single_file_std3", nativeSig (v2Std3Abi slabLen).args.toList, [i64],
        lk_sf_v2_check_single_file_std3.body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns :=
    lk_sf_v2_check_single_file_std3_mem_adLayer
  let hsp := assembleX64RoCodeImage_spec {} lkSfV2RoExports lkSfV2KissatAllX64Code
    lkSfV2KissatRoDefs lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  have hok := RoImageOk.of_nxValid lkSfV2KissatX64Img_built.2.2.1
  have hdomArena : ∀ ins, lkSfV2SingleFileStd3NoMDataDom slabLen maxNativeArenaBytes ins = true →
      nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true :=
    fun _ hd => (lkSfV2SingleFileStd3Dom_implies_arenaDom
      (lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom hd).1).1
  have hconfEx := fun ins hdom =>
      x64_conformingCallRoRel8M_of_dom (extAddr := fun _ => none) hcr hrt hsz63
        (hok.entry_ok "lk_sf_v2_check_single_file_std3"
          lk_sf_v2_check_single_file_std3_mem_roExports)
        (Nat.le_refl _) ins (hdomArena ins hdom)
  have hcsJit : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
        lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (lkSfV2X64CanonΓPlain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32])
        1024 0 →
      x64Target.CodeSpecOk h ro (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain ro) 4096 0 :=
    fun _ _ _ hca hfn =>
      lkSf_csMv_of_singleton hca (hfn.mono_bound (by omega) (by change 4096 + 8 ≤ 2 ^ 64; omega))
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := 0) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1)
    harch hcr hrt hsz63 (lkSfV2AdX64Cert.bound_le_max "lk_sf_v2_check_single_file_std3")
    (v2Std3Abi_scratchWellFormed slabLen) lkSfV2KissatAllX64Code_noBareRel hdo hconfEx
    fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    baseAddr halign hfit
  let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
  let hP := mf_plain_stage_ok; let h2 := mf_pass2_stage_ok
  have hfnSpec := lkSfV2KissatX64_fnSpecGen_8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
    lkSfV2X64CanonΓPlain mfΓ (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain)
    (fun r g a b x m P X h => foldFnEnv_xFree _ _ _ _ g a b x m P X _ h)
    (fun r g a b x m P X ⟨hd, h⟩ => ⟨hd, foldFnEnv_xFree _ _ _ _ g a b x m P X _ h⟩)
    (fun r _ _ => (hP r).1) (fun r _ _ => (hP r).2.1) (fun r _ _ => (hP r).2.2.1)
    (fun r _ _ => (hP r).2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.1)
    (fun r _ _ => (hP r).2.2.2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.2.2)
    (fun r _ _ => (h2 r).1) (fun r _ _ => (h2 r).2.1) (fun r _ _ => (h2 r).2.2.1)
    (fun r _ _ => (h2 r).2.2.2.1) (fun r _ _ => (h2 r).2.2.2.2.1)
    (fun r _ _ => (h2 r).2.2.2.2.2)
    lkSfV2X64_bvSolve_alignedSlabIndep hcsJit hmemFn baseAddr halign hfit
  refine ⟨hprog, hcodeEnd, hload, _, hfnSpec,
    fun ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisjRo => ?_⟩
  have hdisj0 : m.inter ro.mem = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    have hk : (ro.mem.inter m)[k]? = none := by rw [hdisjRo]; exact ExtHashMap.getElem?_empty
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter] at hk
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hr : k ∈ ro.mem
    · rw [ite_eq_left hr]; cases hmk : m[k]? with
      | none => rfl
      | some _ =>
        rw [ite_eq_left (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hmk]))] at hk
        obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hr)
        rw [hb] at hk; cases hk
    · rw [ite_eq_right hr]
  refine ⟨hdisj0, ?_⟩
  obtain ⟨tblPtr, cntPtr, _, mvPtr, mvLenPtr, Rro, hTblAddr, hCntAddr, _, hMvAddr, hMvLenAddr,
    _, hRoMem⟩ := rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
  obtain ⟨mTbl, mRestRo, huRo, hdRo, hTblMem, _⟩ := sep_iff.mp (by fperm hRoMem :
    (SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ _) ro.mem)
  have hTblPair : SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr mTbl ∧
      ∃ R1, (Eq mTbl ⋆ R1) ro.mem :=
    ⟨hTblMem, Eq mRestRo, sep_iff.mpr ⟨mTbl, mRestRo, huRo, hdRo, rfl, rfl⟩⟩
  have hCntMem : ∃ R1, (cell64 cntPtr 1#64 ⋆ R1) ro.mem := ⟨_, by fperm hRoMem⟩
  have hMvMem : ∃ R1, (bytes mvPtr mv_kissat ⋆ R1) ro.mem := ⟨_, by fperm hRoMem⟩
  have hMvLenMem : ∃ R1, (cell64 mvLenPtr 2018#64 ⋆ R1) ro.mem := ⟨_, by fperm hRoMem⟩
  have hMvNe : mvPtr ≠ 0#64 := by
    let mvDef : RodataDef :=
      { name := "lk_sf_v2_builtin_mv_bytes", align := 8
      , items := [if mv_kissat.isEmpty then .zero 8 else .bytes (ByteArray.mk mv_kissat.toArray)]
      , isGlobal := true }
    obtain ⟨p, hp, hpNe⟩ := mf_roEntry_ne_zero baseAddr hfit mvDef
      (List.mem_append_right _ List.mem_cons_self) (by
        dsimp only [mvDef, RodataDef.byteSize, RodataItem.listByteSize]
        split <;> rename_i hEmp
        · dsimp only [RodataItem.byteSize]; omega
        · simp only [RodataItem.byteSize, ByteArray.size, List.size_toArray]
          have hNe : mv_kissat ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hEmp)
          have hLen : 0 < mv_kissat.length := List.length_pos_iff.mpr hNe; omega)
    rw [hMvAddr] at hp; cases hp; exact hpNe
  have hTblNe : tblPtr ≠ 0#64 := by
    let tblDef := lkSfV2KissatRoDefs[1]'(by decide)
    have hTblNm : tblDef.name = "lk_sf_native_bin_table" := by decide
    obtain ⟨p, hp, hpNe⟩ := mf_roEntry_ne_zero baseAddr hfit tblDef
      (List.getElem_mem (by decide)) (by decide)
    rw [hTblNm, hTblAddr] at hp; cases hp; exact hpNe
  obtain ⟨pCb, hCbAddr, hCb0⟩ := hAddrs.1 "lk_sf_v2_accel_cb" (by decide)
  obtain ⟨pExec, hExAddr, _⟩ := hAddrs.1 "lk_sf_corevm_exec_cb" (by decide)
  obtain ⟨pChk, hChkA, hChk0⟩ := hAddrs.1 "lk_sf_v2_ad_check" (by decide)
  obtain ⟨pES, hESA, hES0⟩ := hAddrs.1 "lk_sf_v2_ad_ensure_sort" (by decide)
  obtain ⟨pIP, hIPA, hIP0⟩ := hAddrs.1 "lk_sf_v2_ad_is_prop" (by decide)
  obtain ⟨pDE, hDEA, hDE0⟩ := hAddrs.1 "lk_sf_v2_ad_is_def_eq" (by decide)
  obtain ⟨pAI, hAIA, hAI0⟩ := hAddrs.1 "lk_sf_v2_ad_add_inductive" (by decide)
  have hAdOps : ∃ p1 p2 p3 p4 p5, lkSfV2AdOpsRoMatch ro p1 p2 p3 p4 p5 :=
    ⟨pChk, pES, pIP, pDE, pAI, hChkA, hESA, hIPA, hDEA, hAIA⟩
  have ⟨h1E, h1Ro, hShort, hGd, hStInit, hStDest, hHkInit⟩ := mf_pre_lifecycle_and_guard ro
  have ⟨hAdTcLe, hIndLe⟩ := mf_adTc_and_ind_le_pre ro
  have hΨ1bM : ∀ p a b, SpecMono (mfΨ1b ro p a b) := fun p a b x m0 Q1 Q2 _ _ h hImp hd => by
    obtain ⟨hca, ha, hb, hpl⟩ := h hd; subst ha; subst hb
    exact ⟨hca, rfl, rfl, mf_canonPlain_postMono ro _ _ _ x m0 Q1 Q2 _ hImp
      (mf_canonPlain_xFree ro _ _ _ _ _ _ _ _ hpl)⟩
  have hL2PlainPm : EnvPostMono (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)) :=
    linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert
      (foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (mf_sfCanonΓL1_postMono ro))
  have hCkM : SpecMono (fun xs m0 Q _ => lkSfV2TcX64PlainSccCert.sem
      (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64] xs m0 Q
      (fun _ _ _ _ => False)) :=
    fun x m0 Q1 Q2 _ _ h hImp => hL2PlainPm _ _ _ x m0 Q1 Q2 _ hImp h
  have hDqM : SpecMono (fun xs m0 Q _ => lkSfV2TcX64PlainSccCert.sem
      (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m0 Q
      (fun _ _ _ _ => False)) :=
    fun x m0 Q1 Q2 _ _ h hImp => hL2PlainPm _ _ _ x m0 Q1 Q2 _ hImp h
  have hAdRo : ∀ {p1 p2 p3 p4 p5 : BitVec 64}, lkSfV2AdOpsRoMatch ro p1 p2 p3 p4 p5 →
      p5 ≠ 0#64 ∧
      (∀ {g as bs p xs m0 Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = p1) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = p2) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = p3) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = p4)) →
        sfV2AdTcEnv ro (mfΨ1b ro) (fun G => lkSfV2TcX64SccCert.sem G)
          (foldFnEnv ro (mfΨ1b ro) (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m0 Q (fun _ _ _ _ => False) →
        mfΨad ro p as bs xs m0 Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro sfBotCodeSpec
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
            (fun G => lkSfV2TcX64SccCert.sem G)
            (foldFnEnv ro (mfΨ1b ro) (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        mfΨad ro p5 [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) := by
    intro p1 p2 p3 p4 p5 hmO
    refine ⟨by have hEq : some p5 = some pAI := hmO.2.2.2.2.symm.trans hAIA
               cases hEq; exact hAI0, ?_, ?_⟩
    · intro g as bs p xs m0 Q X hCase hg
      have hgPre := hAdTcLe g as bs xs m0 Q X hg
      have hxf : ∀ (fn : Fn) (hmem : fn ∈ lkSfV2AdCbSrc_fns) (hnm : g = fn.name)
          (hca : ro.codeAddr fn.name = some p), mfΨad ro p as bs xs m0 Q X := by
        intro fn hmem hnm hca; subst hnm
        have hSigs : fn.as = as ∧ fn.rs = bs := by
          have h1 := hg; dsimp only [sfV2AdTcEnv, UnivV2AccelTcSafeTop.lkSfV2AdTc_fns] at h1
          have hndAd : (lkSfV2AdCbSrc_fns.map Fn.name).Nodup := by decide
          obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
          have hndSp := hsp ▸ hndAd
          rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hndSp
          rw [foldFnEnv_append _ _ (extendSemEnv_xFree _ _ _), hsp,
            foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _), foldFnEnv,
            foldFnEnv_eq_of_not_mem hndSp.2.1.1] at h1
          dsimp only [extendFnEnv] at h1; rw [ite_eq_left rfl] at h1
          exact ⟨h1.1.symm, h1.2.1.symm⟩
        rcases hSigs with ⟨rfl, rfl⟩
        exact Or.inl ⟨fn, hmem, hca, rfl, rfl, hgPre⟩
      rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxf lk_sf_v2_ad_check (by simp [lkSfV2AdCbSrc_fns]) rfl hmO.1
      · exact hxf lk_sf_v2_ad_ensure_sort (by simp [lkSfV2AdCbSrc_fns]) rfl hmO.2.1
      · exact hxf lk_sf_v2_ad_is_prop (by simp [lkSfV2AdCbSrc_fns]) rfl hmO.2.2.1
      · exact hxf lk_sf_v2_ad_is_def_eq (by simp [lkSfV2AdCbSrc_fns]) rfl hmO.2.2.2.1
    · intro xs m0 Q0 X0 hg
      exact Or.inr (Or.inl ⟨hmO.2.2.2.2, rfl, rfl, hIndLe _ _ _ xs m0 Q0 X0 hg⟩)
  exact v2AlignCheckSingleFileStd3_noMData_totalMemSafe
    lkSfV2TcX64BudgetApi lkSfV2TcX64PlainBudgetApi ro
    (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (mfΨ1b ro) sfBotCodeSpec (mfΨ1b ro)
    (mfΨad ro) (Γ0 := mfΓpre ro)
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup (foldFnEnv_xFree _ _ _ _)
    h1E h1Ro hShort hGd hStInit hStDest hHkInit
    (mf_nativeBins_mono ro) hΨ1bM (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    hCkM hDqM hTblPair hTblAddr hCntAddr hCntMem hMvAddr hMvNe hMvMem hMvLenAddr hMvLenMem
    hCbAddr hExAddr (lkSfV2TcX64_budget_fl128_ok (Nat.le_refl 128))
    (lkSfV2TcX64Plain_budget_fl128_ok (Nat.le_refl 128))
    (mf_canonΓ2Plain_roDisj ro) (fun g a b x m0 P Q E h hImp =>
      mf_canonΓ2Plain_postMono ro g a b x m0 P Q E hImp h)
    (mf_nativeBins_roDisj ro) hCb0 hTblNe
    (fun xs m0 Q X h hd => ⟨hCbAddr, rfl, rfl,
      mf_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q X (h hd)⟩)
    hAdRo hAdOps hSlabFit (by unfold maxNativeArenaBytes; decide)
    ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisjRo

/-- **Compile-Time `#eval`-Verified ZERO-Hypothesis (`0` Binders, `raw & Meta.whnf isForall =
false`)
X64 Total Memory Safety Witness (`lkSfV2MemSafeFinalX64_zero_hyp_witness`):**
constructively instantiates total memory safety on real `1,345`-fn `lkSfV2KissatX64Img` under
`Amd64.Native.byteSemRoRel8M` at concrete `slabLen := 1024 * 1024` AND witnesses
`lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs_kissat] = true`! -/
theorem lkSfV2MemSafeFinalX64_zero_hyp_witness :
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs_kissat] = true ∧
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi (1024 * 1024))
      (fun _ obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8) ∧
    (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi (1024 * 1024)) #[bs_kissat] obs →
      obs.outs.size = 1 ∧ obs.outs[0]!.length = 8) := by
  have hDomK :
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs_kissat] = true := by
    have h1 := lkSfV2SingleFileStd3NoMDataDom_bs_kissat
    unfold maxNativeArenaBytes
    unfold lkSfV2SingleFileStd3NoMDataDom lkSfV2SingleFileStd3Dom nativeArenaDom
      NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at h1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨⟨⟨⟨h1.1.1.1.1, by omega⟩, h1.1.1.2⟩, h1.1.2⟩, h1.2⟩
  have hSpec := lkSfV2KissatX64_v2Std3_noMData_totalMemSafe_byteSemRoRel8M
    (slabLen := 1024 * 1024) (by decide)
  exact ⟨hDomK, hSpec, fun obs hret => RoCodeImage.post_of_returns hSpec hDomK hret⟩

-- Compile-time zero-hypothesis (`raw & Meta.whnf isForall = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2MemSafeFinalX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2MemSafeFinalX64_zero_hyp_witness must have 0 binders!"
  IO.println "Lk4fSfV2MemSafeFinalX64Test OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 lkSfV2KissatX64_v2Std3_noMData_totalMemSafe_byteSemRoRel8M
#assert_std3 lkSfV2MemSafeFinalX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2MemSafeFinalX64Test
