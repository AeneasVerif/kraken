/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbe.T.MainLemmas
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.TargetLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon

/-!
# Arch-Free SingleFile `RoCodeImage` Exports & Non-Null Callback Lifter (`Lk4fSingleFileRoSpec`)

100% architecture-free (`0` `Amd64` / `0` `Arm64` / `0` `Kraken.{X64,AArch64}` imports, `<= std3`,
`0` `sorry`, `0` custom axioms) companion to `Lk4fSingleFileCommon` closing Round-2 audit findings:
1. **`P0-R2-1` (`lkSfRoExports`):** exports all `20` public entrypoints (`lkSfPublicSyms`) PLUS all
   `13` `.fnAddr` indirect-call callbacks (`lkSfAllFnAddrSyms`: `6` `lk_sf_ind_*`, `4` `lk_sf_ad_*`,
   `lk_sf_ad_add_inductive`, `lk_sf_corevm_exec_cb`, `lk_sf_mode_v_cb`; `31` distinct symbols total)
   so `img.entry? s = some off` (non-empty `ro.codeAddr s`) for EVERY `.fnAddr` callback!
2. **`P1-R2-1` (`checkSfCbOffsetsPos`, `LkSfCodeAddrsNonNull`):**
   proves `ro.codeAddr s = some p ∧ p ≠ 0#64` for all `13` `.fnAddr` callbacks at every aligned
   non-wrapping `baseAddr` and threads `LkSfCodeAddrsNonNull ro` via
   `lkSf_realize5Stage_spec_of_entries` directly into both `hwp` and `hbodySpec` for zero-impedance
   Wave 4f-final plug-in (`SingleFile/Wp.lean:1681-1685`, `SingleFile/Wp2.lean:358-363,1392-1393`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileRoSpec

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
open LeanQbeTest.T.Lk4fSingleFileCommon

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSingleFileRoSpec leaked ISA imports: {arch.toList}"

public section

/-! ## 1. Complete `RoCodeImage` Export Table (`31` Syms = `20` Public + `13` Callbacks) -/

/-- All 13 `.fnAddr` indirect-call callback symbols across Layer 3a (`6` `lk_sf_ind_*`),
Layer 3b (`4` `lk_sf_ad_*` + `lk_sf_ad_add_inductive`), Layer 1 (`lk_sf_corevm_exec_cb`), and
Layer 3b Mode-V (`lk_sf_mode_v_cb`). -/
@[expose] def lkSfAllFnAddrSyms : List Sym :=
  [ "lk_sf_ind_whnf", "lk_sf_ind_infer", "lk_sf_ind_check"
  , "lk_sf_ind_ensure_sort", "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq"
  , "lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop", "lk_sf_ad_is_def_eq"
  , "lk_sf_ad_add_inductive", "lk_sf_corevm_exec_cb", "lk_sf_mode_v_cb" ]

theorem lkSfAllFnAddrSyms_eq :
    lkSfAllFnAddrSyms =
      (lkSfIndCbFns.map Fn.name) ++ (lkSfAdCbSrc_fns.map Fn.name) ++
        ["lk_sf_ad_add_inductive", "lk_sf_corevm_exec_cb", "lk_sf_mode_v_cb"] := rfl

/-- Complete `RoCodeImage` global export table (`31` distinct symbols): all `20` `lkSfPublicSyms`
plus the `11` internal `.fnAddr` callbacks (`lk_sf_corevm_exec_cb` and `lk_sf_mode_v_cb` are
already in `lkSfPublicSyms`), ensuring `img.entry? s = some off` for every entrypoint and every
`.fnAddr` callback! -/
@[expose] def lkSfRoExports : List Sym :=
  lkSfPublicSyms ++
    [ "lk_sf_ind_whnf", "lk_sf_ind_infer", "lk_sf_ind_check"
    , "lk_sf_ind_ensure_sort", "lk_sf_ind_ensure_type", "lk_sf_ind_is_def_eq"
    , "lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop", "lk_sf_ad_is_def_eq"
    , "lk_sf_ad_add_inductive" ]

theorem lkSfRoExports_eq :
    lkSfRoExports =
      lkSfPublicSyms ++ (lkSfIndCbFns.map Fn.name) ++ (lkSfAdCbSrc_fns.map Fn.name) ++
        ["lk_sf_ad_add_inductive"] := rfl

theorem lkSfPublicSyms_sub_roExports :
    ∀ s ∈ lkSfPublicSyms, s ∈ lkSfRoExports := fun _ hs => by
  dsimp only [lkSfRoExports]
  exact List.mem_append_left _ hs

theorem lkSfAllFnAddrSyms_sub_roExports :
    ∀ s ∈ lkSfAllFnAddrSyms, s ∈ lkSfRoExports := by
  have hchk : lkSfAllFnAddrSyms.all (fun s => lkSfRoExports.contains s) = true := by
    t_kernel_rfl
  intro s hs
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

theorem lkSfRoExports_nodup : lkSfRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfRoExports = true)

/-! ## 2. Computable Non-Null Callback Offset Check & Proof (`<= std3`) -/

/-- Computable check that `img.codeSize ≤ img.text.size` and every one of the 13 `.fnAddr`
callbacks sits at a strictly positive in-bounds code offset (`0 < off ∧ off < img.codeSize`). -/
@[expose] def checkSfCbOffsetsPos (img : RoCodeImage) : Bool :=
  decide (img.codeSize ≤ img.text.size) &&
  lkSfAllFnAddrSyms.all fun s =>
    match img.entry? s with
    | some off => decide (0 < off ∧ off < img.codeSize)
    | none => false

/-- Proposition asserting that all 13 `.fnAddr` callbacks resolve to non-null 64-bit code addresses
in `ro.codeAddr` (`SingleFile/Wp.lean:1681-1685` & `SingleFile/Wp2.lean:358-363,1392-1393`). -/
@[expose] def LkSfCodeAddrsNonNull (ro : RoState) : Prop :=
  ∀ s ∈ lkSfAllFnAddrSyms, ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64

/-- Any `RoCodeImage` passing `checkSfCbOffsetsPos img = true` satisfies `LkSfCodeAddrsNonNull`
at every non-wrapping load address `baseAddr` (`<= std3`, `0` extra hypotheses!). -/
theorem ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos
    {img : RoCodeImage} (hpos : checkSfCbOffsetsPos img = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    LkSfCodeAddrsNonNull (img.roStateAtWith baseAddr (fun _ => none)) := by
  dsimp only [checkSfCbOffsetsPos] at hpos
  obtain ⟨hszB, hallB⟩ := Bool.and_eq_true _ _ |>.mp hpos
  have hcodeLe : img.codeSize ≤ img.text.size := of_decide_eq_true hszB
  intro s hs
  have hall := List.all_eq_true.mp hallB s hs
  cases he : img.entry? s with
  | none => rw [he] at hall; cases hall
  | some off =>
    rw [he] at hall
    obtain ⟨h0, hlt⟩ := of_decide_eq_true hall
    refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, ?_, ?_⟩
    · simp [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, he]
    · intro hz
      have hBaseToNat : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
      have htn := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, hBaseToNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      simp at htn; omega

/-! ## 3. Direct `RoCodeImage.Spec` Lifter Threading `LkSfCodeAddrsNonNull ro` (`<= std3`) -/

/-- Strengthened WP plug-in bundle threading `LkSfCodeAddrsNonNull ro` (all 13 `.fnAddr` callbacks
resolved to non-null code addresses) into every layer WP obligation and `hbody` (`<= std3`). -/
structure LkSf5StageWpHypWithAddrs (L1Mod L2PlainMod L2Mod : Module)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (semL2Plain semL2 : Env → Env) : Prop where
  hnoexPlain : ∀ ro g as bs xs m P E E',
    Γplain ro g as bs xs m P E → Γplain ro g as bs xs m P E'
  hnoex : ∀ ro g as bs xs m P E E', Γ ro g as bs xs m P E → Γ ro g as bs xs m P E'
  hL1Plain : ∀ ro, RoConformsAt L1Mod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ L1Mod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hL1bPlain : ∀ ro, RoConformsAt lkSfAccHookMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hL2PlainRef : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ L2PlainMod.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        semL2Plain (Γplain ro) f.name f.as f.rs xs m P E
  hSyncPlain : ∀ ro, RoConformsAt lkSfSyncMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfSyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hModeV : ∀ ro, RoConformsAt lkSfModeVMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfModeVMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (Ψmv ro) f.body xs m P E
  hL1 : ∀ ro, RoConformsAt L1Mod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ L1Mod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL1b : ∀ ro, RoConformsAt lkSfAccHookMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ1b ro) f.body xs m P E
  hL2Ref : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ L2Mod.fns,
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E → semL2 (Γ ro) f.name f.as f.rs xs m P E
  hL3aPre : ∀ ro, RoConformsAt lkSfIndLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfIndHelperSrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL3aPost : ∀ ro, RoConformsAt lkSfIndLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3a ro) f.body xs m P E
  hL3bPre : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAdCbSrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL3bPost : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
    ∀ f ∈ lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) f.body xs m P E
  hbody : ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
    (⟨fn, as, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns →
    ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      ∀ xs m Q,
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) body xs m Q (fun _ _ _ _ => False) →
        Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)

/-- Any plain `LkSf5StageWpHyp` lifts trivially into `LkSf5StageWpHypWithAddrs`. -/
theorem lkSf5StageWpHyp_toWithAddrs {L1Mod L2PlainMod L2Mod : Module}
    {Γplain Γ : RoState → Env} {Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv}
    {semL2Plain semL2 : Env → Env}
    (h : LkSf5StageWpHyp L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b semL2Plain semL2) :
    LkSf5StageWpHypWithAddrs L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b semL2Plain semL2 where
  hnoexPlain := h.hnoexPlain
  hnoex := h.hnoex
  hL1Plain ro hc _ := h.hL1Plain ro hc
  hL1bPlain ro hc _ := h.hL1bPlain ro hc
  hL2PlainRef ro hc _ := h.hL2PlainRef ro hc
  hSyncPlain ro hc _ := h.hSyncPlain ro hc
  hModeV ro hc _ := h.hModeV ro hc
  hL1 ro hc _ := h.hL1 ro hc
  hL1b ro hc _ := h.hL1b ro hc
  hL2Ref ro hc _ := h.hL2Ref ro hc
  hL3aPre ro hc _ := h.hL3aPre ro hc
  hL3aPost ro hc _ := h.hL3aPost ro hc
  hL3bPre ro hc _ := h.hL3bPre ro hc
  hL3bPost ro hc _ := h.hL3bPost ro hc
  hbody hf ro hc _ := h.hbody hf ro hc

private theorem lkSf_pass1_modeV_fnSpec_withAddrs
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
    (hAddrs : LkSfCodeAddrsNonNull ro)
    (hmemEmpty : ro.mem = ∅)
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
  have hCoreVm : N.abi.T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) indMv 0 :=
    (hL1PlainExact lk_sf_corevm_exec_cb dag.hCoreVmMem).mono_bound dag.hCoreVmBound dag.hindMvFit
  have hL1bPlainExt : ∀ p ∈ ext1b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := dag.hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1PlainSpec f hf).mono_bound hble hfitB)
  have hinf1bPlain : dag.certL1bPlain.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k1b :=
    dag.hCode1bPlain ▸ hinf1b
  have hL1bPlainSpec : ∀ f ∈ lkSfAccHookMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) b1bPlain 0 := fun f hf => by
    have h1bp := (directCertGen_fnSpecGen_of_fnsOk dag.certL1bPlain lkSfAccHookMod_fns_nodup
      (hwp.hL1bPlain ro hconf1b hAddrs) hinf1bPlain hlblUniq
      (dag.hTbl1bPlain ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun _ => codeSpecOk_lkSfBot)
      hL1bPlainExt dag.hExt1bEq dag.hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1bp).mono_bound
      (dag.certL1bPlain.bound_le_max f.name) dag.hb1bPlain
  have hL2PlainExt : ∀ p ∈ ext2Plain,
      (targetNoPostPair N.abi.T).FnSpec h p.1.1
        (legalEnv lt (Env.restrict (Γplain ro) extSigs2) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := dag.hExt2PlainMem p hp
    have hbase : N.abi.T.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    have hfn := fnSpec_of_fnSpecRo_mem_empty hmemEmpty hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (hwp.hnoexPlain ro) huniq has hrs hfn)
  have hinf2Plain : dag.certL2Plain.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) k2 :=
    dag.hCode2Plain ▸ hinf2
  have hL2PlainSpec : ∀ f ∈ L2PlainMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) b2Plain 0 := fun f hf => by
    have h2raw := (dag.certL2Plain.fnSpec h (Γplain ro) _ hinf2Plain hlblUniq dag.hExtSigs2Nodup
      dag.hL2PlainDisjExt dag.hL2PlainWf hL2PlainExt dag.hExt2PlainEq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hf).2
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := dag.hL2PlainLeg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
    have h2Γ : N.abi.T.FnSpec h f.name (Γplain ro f.name f.as f.rs)
        (dag.certL2Plain.bound f.name) 0 :=
      Target.FnSpec.of_spec N.abi.T h2src fun xs m Q X hΓ =>
        hwp.hL2PlainRef ro hconfAd hAddrs f hf xs m Q _ (hwp.hnoexPlain ro _ _ _ _ _ _ _ _ hΓ)
    exact (Target.FnSpecRo.of_fnSpec N.abi.T h2Γ).mono_bound
      (dag.certL2Plain.bound_le_max f.name) dag.hb2Plain
  obtain ⟨preS, sufS, hSyncEq⟩ := dag.hSyncSub
  have hinfSync : dag.certSyncPlain.code.IsInfixAt
      ((targetNoPostPair N.abi.T).mach.prog h) (k3a + preS.length) :=
    list_isInfixAt_of_split hSyncEq hinf3a
  have hSyncExt : ∀ p ∈ extSyncPlain,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := dag.hExtSyncMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2PlainSpec f hf).mono_bound hble hfitB)
  have hSyncSpec : ∀ f ∈ lkSfSyncMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) bSyncPlain 0 := fun f hf => by
    have hsy := (directCertGen_fnSpecGen_of_fnsOk dag.certSyncPlain lkSfSyncMod_fns_nodup
      (hwp.hSyncPlain ro hconfSync hAddrs) hinfSync hlblUniq
      (dag.hTblSyncPlain ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun hci => by rw [dag.hNoIndSync] at hci; cases hci)
      hSyncExt dag.hExtSyncEq dag.hExtSyncDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hsy).mono_bound
      (dag.certSyncPlain.bound_le_max f.name) dag.hbSyncPlain
  obtain ⟨preM, sufM, hMvEq⟩ := dag.hModeVSub
  have hinfMv : dag.certModeV.code.IsInfixAt
      ((targetNoPostPair N.abi.T).mach.prog h) (k3b + preM.length) :=
    list_isInfixAt_of_split hMvEq hinf3b
  have hMvExt : ∀ p ∈ extModeV,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := dag.hExtModeVMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hSyncSpec f hf).mono_bound hble hfitB
  have hcsMv' : (targetNoPostPair N.abi.T).CodeSpecOk h ro (Ψmv ro) ctxModeV.indBudget 0 := by
    rw [dag.hIndMv]
    exact targetNoPostPair_codeSpecOk_iff.mpr (hcsMv hcaOk hCoreVm)
  have hmvRaw := (directCertGen_fnSpecGen_of_fnsOk dag.certModeV lkSfModeVMod_fns_nodup
    (hwp.hModeV ro hconfMv hAddrs) hinfMv hlblUniq
    (dag.hTblModeV ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
    hroOk hcaOk (fun _ => hcsMv')
    hMvExt dag.hExtModeVEq dag.hExtModeVDisj lk_sf_mode_v_cb_mem_modeVMod).2
  exact (targetNoPostPair_fnSpecRo_iff.mp hmvRaw).mono_bound dag.hModeVBound dag.hind1bFit

/-- **Direct 2-Pass `RoCodeImage.Spec` Lifter with Non-Null Callback Addresses (`<= std3`):**
takes `hpos : checkSfCbOffsetsPos img = true` and supplies `LkSfCodeAddrsNonNull ro` (all 13
`.fnAddr` callbacks resolved to non-null 64-bit code addresses) directly into BOTH `hwp` AND
`hbodySpec`, enabling zero-impedance Wave 4f-final plug-in (`SingleFile/Wp.lean:1681-1685` &
`SingleFile/Wp2.lean:358-363,1392-1393`)! -/
theorem lkSf_realize5Stage_spec_of_entries
    {N : NativeMachine} {L : LowInitStateOps N.abi}
    (hBaseEq : L.arenaBase = N.arenaBase) (hL : LowInitStateOk N.addrEq L)
    {semRo semRoRel : RoNativeSem}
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
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (Ψ3b ro) body (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec semRoRel dom fn abi post := by
  letI : PostPairOkGen (targetNoPostPair N.abi.T) := postPairOkGen_noPostPair N.abi.T
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hconfBase := conformingCallRoRel_of_dom_core N hBaseEq hL (extAddr := fun _ => none)
    (abi := abi) (maxBytes := maxNativeArenaBytes) hok.code_le_ro hok.ro_le_size hok.size_lt
    (hok.entry_ok fn hfn) (Nat.le_refl _)
  have hconfEx : HostConfExRoRel N img (fun _ => none) fn abi dom maxNativeStack :=
    fun ins hdom => hconfBase ins (hdomArena ins hdom)
  refine hbuildOk.lift_roRel (bound := dag.certL3b.bound fn) (nX := 0)
    (Nat.le_trans (dag.certL3b.bound_le_max fn) dag.hb3bMax) hsw hconfEx
    fun baseAddr halign hfit => ?_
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
    rw [hprog, hCodeEq]
    change (c1 ++ c1b ++ c2 ++ c3a ++ c3b) ++ tail = _
    simp only [List.append_assoc]
  have hinf1 : dag.certL1.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h) 0 := by
    change c1.IsInfixAt (N.abi.T.mach.prog h) 0
    rw [hprog5]; exact list_isInfixAt_self_prefix _ _
  have hinf1b : dag.certL1b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      dag.certL1.code.length := by
    change c1b.IsInfixAt (N.abi.T.mach.prog h) c1.length
    rw [hprog5]; exact list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)
  have hinf2 : dag.certL2.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + dag.certL1b.code.length) := by
    change c2.IsInfixAt (N.abi.T.mach.prog h) (c1.length + c1b.length)
    rw [hprog5]
    exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_self_prefix _ _))
  have hinf3a : dag.certL3a.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + (dag.certL1b.code.length + dag.certL2.code.length)) := by
    change c3a.IsInfixAt (N.abi.T.mach.prog h) (c1.length + (c1b.length + c2.length))
    rw [hprog5]
    exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)))
  have hinf3b : dag.certL3b.code.IsInfixAt ((targetNoPostPair N.abi.T).mach.prog h)
      (dag.certL1.code.length + (dag.certL1b.code.length +
        (dag.certL2.code.length + dag.certL3a.code.length))) := by
    change c3b.IsInfixAt (N.abi.T.mach.prog h)
      (c1.length + (c1b.length + (c2.length + c3a.length)))
    rw [hprog5]
    exact list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_append_right
        (list_isInfixAt_self_prefix _ _))))
  have hMv : N.abi.T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind1b 0 :=
    lkSf_pass1_modeV_fnSpec_withAddrs dag hwp hAddrs hmemEmpty hlblUniq hroOk hcaOk
      hinf1 hinf1b hinf2 hinf3a hinf3b (hcs.csMv baseAddr halign hfit)
  have hL1Spec : ∀ f ∈ L1Mod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b1 0 := fun f hf => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk dag.certL1 dag.hL1Nodup (hwp.hL1 ro hconf1 hAddrs)
      hinf1 hlblUniq (dag.hTbl1 ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun hci => by rw [dag.hNoInd1] at hci; cases hci)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (dag.certL1.bound_le_max f.name) dag.hb1
  have hL1bExt : ∀ p ∈ ext1b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := dag.hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec f hf).mono_bound hble hfitB)
  have hL1bSpec : ∀ f ∈ lkSfAccHookMod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b1b 0 := fun f hf => by
    have hcs1b' : (targetNoPostPair N.abi.T).CodeSpecOk h ro (Ψ1b ro) ctx1b.indBudget 0 := by
      rw [dag.hInd1b]
      exact targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs1b baseAddr halign hfit hcaOk hMv)
    have h1b := (directCertGen_fnSpecGen_of_fnsOk dag.certL1b lkSfAccHookMod_fns_nodup
      (hwp.hL1b ro hconf1b hAddrs) hinf1b hlblUniq
      (dag.hTbl1b ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
      hroOk hcaOk (fun _ => hcs1b') hL1bExt dag.hExt1bEq dag.hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1b).mono_bound
      (dag.certL1b.bound_le_max f.name) dag.hb1b
  have hL2Ext : ∀ p ∈ ext2,
      (targetNoPostPair N.abi.T).FnSpec h p.1.1
        (legalEnv lt (Env.restrict (Γ ro) extSigs2) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := dag.hExt2Mem p hp
    have hbase : N.abi.T.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    have hfn : N.abi.T.FnSpec h p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
      fnSpec_of_fnSpecRo_mem_empty hmemEmpty hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (hwp.hnoex ro) huniq has hrs hfn)
  have hL2Spec : ∀ f ∈ L2Mod.fns,
      N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b2 0 := fun f hf => by
    have h2raw := (dag.certL2.fnSpec h (Γ ro) _ hinf2 hlblUniq dag.hExtSigs2Nodup
      dag.hL2DisjExt dag.hL2Wf hL2Ext dag.hExt2Eq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hf).2
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := dag.hL2Leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
    have h2Γ : N.abi.T.FnSpec h f.name (Γ ro f.name f.as f.rs) (dag.certL2.bound f.name) 0 :=
      Target.FnSpec.of_spec N.abi.T h2src fun xs m Q X hΓ =>
        hwp.hL2Ref ro hconfAd hAddrs f hf xs m Q _ (hwp.hnoex ro _ _ _ _ _ _ _ _ hΓ)
    exact (Target.FnSpecRo.of_fnSpec N.abi.T h2Γ).mono_bound
      (dag.certL2.bound_le_max f.name) dag.hb2
  have hL3aExt : ∀ p ∈ ext3a,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := dag.hExt3aMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩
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
      (dag.hTbl3a ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOk hcaOk
      (fun hPre _ => by
        rw [dag.hInd3a]
        refine targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs3a baseAddr halign hfit hcaOk
          fun g hg => (targetNoPostPair_fnSpecRo_iff.mp
            (hPre g (lkSfIndCbFns_sub_helpers g hg))).mono_bound
            (dag.hIndCbBounds g hg) dag.hind3aFit))
      hL3aExt dag.hExt3aEq dag.hExt3aDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h3a).mono_bound
      (dag.certL3a.bound_le_max f.name) dag.hb3a
  have hL3bExt : ∀ p ∈ ext3b,
      (targetNoPostPair N.abi.T).FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := dag.hExt3bMem p hp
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
  have hAddInd3b : N.abi.T.FnSpecRo h ro "lk_sf_ad_add_inductive"
      (Γ ro "lk_sf_ad_add_inductive" lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs)
      ind3b 0 :=
    (hL3aSpec lk_sf_ad_add_inductive lk_sf_ad_add_inductive_mem_indLayer).mono_bound
      dag.hb3aLe3b dag.hind3bFit
  have hCoreVm3b : N.abi.T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) ind3b 0 :=
    (hL1Spec lk_sf_corevm_exec_cb dag.hCoreVmMem).mono_bound dag.hb1Le3b dag.hind3bFit
  have hMv3b : N.abi.T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind3b 0 :=
    hMv.mono_bound dag.hind1bLe3b dag.hind3bFit
  have hfnSpecNp := (directCertGen_split_fnSpecGen dag.certL3b hSplit3b dag.hL3bNodup
    (hwp.hL3bPre ro hconfAd hAddrs) (hwp.hL3bPost ro hconfAd hAddrs) hinf3b hlblUniq
    (dag.hTbl3b ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOk hcaOk
    (fun hPre _ => by
      rw [dag.hInd3b]
      refine targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs3b baseAddr halign hfit hcaOk
        (fun g hg => (targetNoPostPair_fnSpecRo_iff.mp (hPre g hg)).mono_bound
          (dag.hAdCbBounds g hg) dag.hind3bFit)
        hAddInd3b hCoreVm3b hMv3b))
    hL3bExt dag.hExt3bEq dag.hExt3bDisj hmemFn).2
  have hfnSpec := targetNoPostPair_fnSpecGen_iff.mp hfnSpecNp
  exact ⟨_, hfnSpec, fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
    hwp.hbody hmemFn ro hconfAd hAddrs _ m _
      (hbodySpec ro hconfAd hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj)⟩

end

#guard lkSfAllFnAddrSyms.length == 13
#guard lkSfRoExports.length == 31
#guard lkSfRoExports.eraseDups.length == 31
#guard lkSfRoExports.all (fun s =>
  lkSfObj1Spec.fnNames.contains s ||
  lkSfObj2Spec.fnNames.contains s ||
  lkSfObj3Spec.fnNames.contains s)

private theorem lkSfRoSpec_std3_bundle : True := by
  let _ := @lkSfPublicSyms_sub_roExports
  let _ := @lkSfAllFnAddrSyms_sub_roExports
  let _ := @lkSfRoExports_nodup
  let _ := @ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos
  let _ := @lkSf5StageWpHyp_toWithAddrs
  let _ := @lkSf_realize5Stage_spec_of_entries
  trivial

#assert_std3 lkSfRoSpec_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileRoSpec
