/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuot
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuotArena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Unconditional `.quotDecl` `hS3Sound`, Decl-Containment, & Plain-Mode Non-Inductive Closure
(`SingleFile/UnivV2QuotAndNonIndSoundTop`)

Top-level barrel & compile-time `#eval`-verified `0`-hypothesis (`isForall = false` raw &
`Meta.whnf`) constructive master witness for all 3 architecture-free V2 soundness deliverables:

1. **Unconditional `.quotDecl` `hS3Sound` Discharge & `hS3QuotSound`-Free Top-Level Closure**
   (`UnivV2QuotAndNonIndSoundQuot`, `UnivV2QuotAndNonIndSoundQuotArena`):
   - `sfV2Leaf_hS3Sound_quot_uncond` & `sfV2Leaf_hS3Sound_all7_uncond` (all `7/7` decl kinds!),
   - `sfV2Leaf_hGdSound_joint_discharged` & `sfV2Leaf_checkFileFromEmpty_joint`,
   - `v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed` (`0` `hS3QuotSound`, ONLY `hAdSound`!).
2. **Strengthened Declaration-Containment Stream Postcondition**
   (`UnivV2QuotAndNonIndSoundDeclContains`, `UnivV2QuotAndNonIndSoundQuotArena`):
   - `SfStreamSoundDeclContainsCastB8`, `SfBytesSoundDeclContainsCastB8`,
     `lkSfV2SingleFileStd3DeclContainsPost`,
   - per-declaration containment across `axDecl`, `defnDecl`, `thmDecl`, `quotDecl`, `inductDecl`,
   - `v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains` (`0` `hS3QuotSound`!).
3. **Concrete Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` Closure**
   (`UnivV2QuotAndNonIndSoundPlainZone`, `UnivV2QuotAndNonIndSoundPlainAddDecl`,
    `UnivV2QuotAndNonIndSoundPlain`):
   - `sfV2Plain_twoZoneExt_to_zoneCore`, `sfV2Plain_align_to_opsDenEnvFramedZone`,
   - `sfV2Plain_accel_plain_sound_bundled`, `sfV2Plain_tcSoundOpsBCast_M0_fl128`
     (using Plain `sfStrict_accel_plain_sound`),
   - `sfV2Plain_align_to_envAddDecl0Spec_axDefnThm`, `sfV2Plain_align_to_envAddDecl0Spec_nonInd`,
     `sfV2Plain_align_to_envAddQuot_v2_uncond`,
   - `sfV2Plain_hAdSound_nonInd_discharged` & `sfV2Plain_hAdSound_nonInd_discharged_std3`.
4. **`0`-Hypothesis Constructive Anti-Vacuity Master Witness**
   (`lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness`, `#eval`-verified raw & `Meta.whnf`
   `isForall = false`, `#assert_std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Core.Spec Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 FullWpCanon FullWpL1Check
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivArenaSnapWpZoneOps
open UnivLeafQuotSafeCore
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2DriverBodyCloseChain (lkSfV2AdPostPreDeclsHooks)
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2IndObsBase UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseGates UnivV2SoundStepLeafCloseAddDeclBase UnivV2SoundStepLeafCloseTop
open UnivV2LoopAlignPostLeavesQuot (v2EnvAddQuotSpec sfCanonΓL1_has_v2_env_add_quot)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundQuot
open UnivV2QuotAndNonIndSoundQuotArena
open UnivV2QuotAndNonIndSoundPlainZone
open UnivV2QuotAndNonIndSoundPlainAddDecl
open UnivV2QuotAndNonIndSoundPlain
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundTop leaked arch imports: {arch.toList}"

private theorem top_sep_cell_range {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {mP : Mem 64} {lo hi : Nat}
    (hP : P mP) (hDomP : ∀ k, k ∈ mP → lo ≤ k.toNat ∧ k.toNat < hi)
    (hFit : lo ≤ hi ∧ hi ≤ a.toNat ∧ a.toNat + t.bytes < 2 ^ 64) :
    ∃ m' : Mem 64, (P ⋆ cell a v) m' ∧
      ∀ k, k ∈ m' → lo ≤ k.toNat ∧ k.toNat < a.toNat + t.bytes := by
  let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
  have hLen : bs.length = t.bytes := Int.toBytes_length _ _
  have hDomC : ∀ k, k ∈ bs.At a → a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + t.bytes := by
    intro k hk; obtain ⟨i, hi', rfl⟩ := (mem_At_iff bs a k).mp hk
    rw [hLen] at hi'
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hDisj : mP.inter (bs.At a) = ∅ := by
    apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h1 := hDomP k hk.1; have h2 := hDomC k hk.2; omega
  refine ⟨mP.union (bs.At a), sep_iff.mpr ⟨mP, bs.At a, rfl, hDisj, hP, rfl⟩, fun k hk => ?_⟩
  rw [union_eq, mem_union_iff] at hk
  rcases hk with h1 | h2
  · have := hDomP k h1; omega
  · have := hDomC k h2; omega

private theorem top_sep_cell64_range {P : Mem 64 → Prop} {a v : BitVec 64}
    {mP : Mem 64} {lo hi : Nat}
    (hP : P mP) (hDomP : ∀ k, k ∈ mP → lo ≤ k.toNat ∧ k.toNat < hi)
    (hFit : lo ≤ hi ∧ hi ≤ a.toNat ∧ a.toNat + 8 < 2 ^ 64) :
    ∃ m' : Mem 64, (P ⋆ cell64 a v) m' ∧
      ∀ k, k ∈ m' → lo ≤ k.toNat ∧ k.toNat < a.toNat + 8 :=
  top_sep_cell_range (t := i64) hP hDomP hFit

private theorem top_concrete_envFullMem_sat :
    ∃ m : Mem 64,
      lkEnvFullMem 0x2000#64 0#64 0#64 0#64 0#64 1#32 0#32 0#64 0#64 0#64 m := by
  have h0 : ∃ m0 : Mem 64, emp m0 ∧ ∀ k, k ∈ m0 → 0x2000 ≤ k.toNat ∧ k.toNat < 0x2000 :=
    ⟨∅, emp_iff.mpr rfl, fun _ hk => absurd hk Std.ExtHashMap.not_mem_empty⟩
  obtain ⟨m0, hm0, hd0⟩ := h0
  obtain ⟨m1, hm1, hd1⟩ := top_sep_cell64_range (a := 0x2000#64) (v := 0#64) hm0 hd0 (by decide)
  obtain ⟨m2, hm2, hd2⟩ := top_sep_cell64_range (a := 0x2000#64 + 8#64) (v := 0#64) hm1 hd1
    (by decide)
  obtain ⟨m3, hm3, hd3⟩ := top_sep_cell64_range (a := 0x2000#64 + 16#64) (v := 0#64) hm2 hd2
    (by decide)
  obtain ⟨m4, hm4, hd4⟩ := top_sep_cell64_range (a := 0x2000#64 + 24#64) (v := 0#64) hm3 hd3
    (by decide)
  obtain ⟨m5, hm5, hd5⟩ := top_sep_cell_range (t := i32) (a := 0x2000#64 + 32#64) (v := 1#32) hm4
    hd4 (by decide)
  obtain ⟨m6, hm6, hd6⟩ := top_sep_cell_range (t := i32) (a := 0x2000#64 + 36#64) (v := 0#32) hm5
    hd5 (by decide)
  obtain ⟨m7, hm7, hd7⟩ := top_sep_cell64_range (a := 0x2000#64 + 40#64) (v := 0#64) hm6 hd6
    (by decide)
  obtain ⟨m8, hm8, hd8⟩ := top_sep_cell64_range (a := 0x2000#64 + 48#64) (v := 0#64) hm7 hd7
    (by decide)
  obtain ⟨m9, hm9, _⟩ := top_sep_cell64_range (a := 0x2000#64 + 56#64) (v := 0#64) hm8 hd8
    (by decide)
  exact ⟨m9, by unfold lkEnvFullMem lkEnvStructMem; fperm hm9⟩

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis Constructive Master Witness
(`lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness`, raw & `Meta.whnf` `isForall = false`):**
simultaneously inhabits all `3` V2 deliverables with ZERO hypotheses:
1. Real compiled `sfCanonΓL1 lkSfRtLiveMod RoState.empty` realizing BOTH `v2EnvAddQuotSpec` AND
   `lkEnvAddQuotSafeSpec`, plus the full `lk_sf_v2_sound_step_leaf_close_zero_hyp_witness`
   (`lk_sf_v2_decl_depth_no_mdata`, `lk_env_add_decl`, all `3/3` `V2IndObs` finishers,
   `lk_sf_v2_check_decl_hooks`),
2. Constructive `SfStreamSoundDeclContainsCastB8 []`, concrete non-empty `axDecl` containment via
   `lkEnvContainsDecl_ax_of_addConst`, and `lkDeclDeclaredNames .quotDecl` exact name list,
3. Real finite-`Mem 64` constructive inhabitation of
   `sfV2Plain_align_to_envAddQuot0Spec_alreadyInit`
   producing `sfEnvAddQuot0Spec (0x1000#64, 0#64, 0x2000#64, ()) m (fun _ _ => True)
   (fun _ _ _ _ => False)` on a concrete 64-byte heap state! -/
theorem lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness :
    -- 1. Real compiled `lk_env_add_quot` (two-zone aligned + total-safe) + leaf-close witness:
    ((sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" v2EnvAddQuotSpec ∧
     (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec) ∧
    -- 2. Deliverable 2: strengthened declaration-containment stream + concrete `axDecl` & `quot`:
    (SfStreamSoundDeclContainsCastB8 [] ∧
     (let av : LkAxiomVal := ⟨⟨lkStrName1 "WitAx", [], .sort .zero⟩, false⟩
      ∃ lkenv', ({} : LkEnv).addConst (.axInfo av) = some lkenv' ∧
        LkEnvContainsDecl lkenv' (.axDecl av)) ∧
     lkDeclDeclaredNames .quotDecl =
       [lkStrName1 "Quot", lkStrName2 "Quot" "mk",
        lkStrName2 "Quot" "lift", lkStrName2 "Quot" "ind"]) ∧
    -- 3. Deliverable 3: concrete finite-`Mem 64` inhabitation of Plain-mode `sfEnvAddQuot0Spec`:
    (let ed : LkDecodeEnvData :=
      { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64, qi := 1#32, tl := 0#32,
        ver := 0#64, upGen := 0#64, slots := [], tokEs := none }
     ∃ m : Mem 64,
       ed.mem (LkHeapMap.empty, AllocMap.empty) 0x2000#64 m ∧
       sfEnvAddQuot0Spec (0x1000#64, 0#64, 0x2000#64, ()) m
         (fun _ _ => True) (fun _ _ _ _ => False)) ∧
    -- 4. Compiled `lk_sf_v2_check_decl_hooks` + `lk_env_add_decl` + `3/3` `V2IndObs` finishers:
    ((foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
        (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
          (sfCanonΓL1 lkSfRtLiveMod RoState.empty)) ∧
     SpecMono (sfV2CapstoneDeclOutSpec RoState.empty sfBotCodeSpec
        (sfCanonΓL1 lkSfRtLiveMod RoState.empty))) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hStreamEmpty : SfStreamSoundDeclContainsCastB8 [] := by
    have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
    have hAl0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun nm h => by
      simp [LkEnv.find?, Spec.VEnv.empty] at h ⊢
    exact ⟨VBudget.empty, VBudget.empty, fun _ _ _ _ _ _ => False, {}, Spec.VEnv.empty,
      hTr0.wf_cast, hTr0, hAl0, Spec.VEnv.le_refl _,
      fun hF => wfStd3CastB_consistent_bounded hTr0.wf_cast hF, fun _ h => by simp at h⟩
  have hAxWit :
      let av : LkAxiomVal := ⟨⟨lkStrName1 "WitAx", [], .sort .zero⟩, false⟩
      ∃ lkenv', ({} : LkEnv).addConst (.axInfo av) = some lkenv' ∧
        LkEnvContainsDecl lkenv' (.axDecl av) := by
    let av : LkAxiomVal := ⟨⟨lkStrName1 "WitAx", [], .sort .zero⟩, false⟩
    have hAdd : ({} : LkEnv).addConst (.axInfo av) =
        some { constants := [(av.toConstantVal.name, .axInfo av)], quotInit := false,
               trustLevel := 0 } := by
      simp [LkEnv.addConst, LkEnv.contains, LkEnv.find?, LkConstInfo.name,
        LkConstInfo.toConstantVal, av]
    exact ⟨_, hAdd, lkEnvContainsDecl_ax_of_addConst hAdd⟩
  have hMemWit :
      let ed : LkDecodeEnvData :=
        { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64, qi := 1#32, tl := 0#32,
          ver := 0#64, upGen := 0#64, slots := [], tokEs := none }
      ∃ m : Mem 64,
        ed.mem (LkHeapMap.empty, AllocMap.empty) 0x2000#64 m ∧
        sfEnvAddQuot0Spec (0x1000#64, 0#64, 0x2000#64, ()) m
          (fun _ _ => True) (fun _ _ _ _ => False) := by
    obtain ⟨m, hm⟩ := top_concrete_envFullMem_sat
    let ed : LkDecodeEnvData :=
      { es := 0#64, cap := 0#64, len := 0#64, tombs := 0#64, qi := 1#32, tl := 0#32,
        ver := 0#64, upGen := 0#64, slots := [], tokEs := none }
    have hed : ed.mem (LkHeapMap.empty, AllocMap.empty) 0x2000#64 m := by
      unfold LkDecodeEnvData.mem; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, hm⟩
    exact ⟨m, hed, sfV2Plain_align_to_envAddQuot0Spec_alreadyInit (ed := ed) (F := emp)
      (by decide) (by decide) (by decide) (by rw [sep_emp]; exact hed)⟩
  exact ⟨⟨sfCanonΓL1_has_v2_env_add_quot RoState.empty hnd,
          sfCanonΓL1_has_env_add_quot_safe RoState.empty hnd⟩,
         ⟨hStreamEmpty, hAxWit, rfl⟩,
         hMemWit,
         lk_sf_v2_sound_step_leaf_close_zero_hyp_witness.2.2.2⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) anti-vacuity guard!
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (raw isForall = false)"
  let wh ← Lean.Meta.whnf info.type
  if wh.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (whnf isForall = false)"
  Lean.logInfo "UnivV2QuotAndNonIndSoundTop OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 lk_sf_v2_quot_and_nonind_sound_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundTop
