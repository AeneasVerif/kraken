/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC Triad Closure — Shard 2b: Zero-`hTcTriad`, Zero-`hChkTr` All-4 Non-Inductive `addDecl`
(`SingleFile/UnivV2TcTriadCloseStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2TcTriad_addDecl_bound8_fullCic_sound`**: discharges
`foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` across ALL `4` non-inductive
declaration kinds (`.quotDecl` BOTH `quotInit = false/true`, `.axDecl`, `.defnDecl`, `.thmDecl`)
plus rejection of `.opaqueDecl` / `.mutualDefnDecl` directly on real-driver LIVE Mode-V
`v2AdAlignRunMem` (`hooks = blk + 400#64 ≠ 0#64`), preserving **`SfBudAll3ArityOk bud' env' ∧
SfQuotUvarsOk env'`** (real `HasTypeCastB` at `tcOkVal3` — NEVER `okVal := False`!) using ONLY
the minimal genuinely inhabitable `v2ModeVTc4EntrySound ro Ψ_tc` (ZERO `hTcTriad`, ZERO `hChkTr`,
ZERO `TcLowerCicInvH`, ZERO `hEnterInv`, ZERO `hExitInv`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkQuotCheckEqTypePure lkEnvAddQuotPure)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivArenaSnapWpZoneOps (sfLeanAddAxiomGenRealSpec sfLeanAddDefnGenRealSpec
  sfLeanAddThmGenRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift v2Drv_foldFnEnv_post_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsCodeSpecAll)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_ax_policy_of_gate_and_type)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2SoundStepLeafCloseAddDeclBase (v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvAddQuotPure_quotInit_true vEnvContainsDecl_quot_of_quotInit vEnvContainsDecl_to_lkEnv)
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_liveCtor_scalarU8)
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2KissatMvNonIndQuotInitCore (sfV2Align_envAddQuot_sound_uncond)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv
  UnivArenaSnapWpBase.sfL1WpEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2TcTriadCloseStep leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers & Per-Kind `addDecl` Walkers -/

private theorem st_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem st_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem st_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem st_preDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := by
  have hSub : lkSfV2AdLayer_fns =
      (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPostPreDeclHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  intro f hf
  exact lkSfV2AdLayer_fns_wf f
    (hSub ▸ List.mem_append_left _ (List.mem_append_right _ hf))

private theorem st_preDeclHooks_roDisj_lift (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {g : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hd : m.inter ro.mem = ∅)
    (h : foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False) :=
  v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
    (fun g a b x mx P Q0 E hp hi => hM0 g a b x mx P Q0 E hi hp)
    g as bs xs m _ Q (fun _ _ _ _ => False)
    (v2Drv_foldFnEnv_roDisj_lift hPresΓ0
      (fun p a b x mx P E hdm hx => hPresΨad p a b x mx P E hdm (hx hdm))
      lkSfV2AdPostPreDeclHooks st_preDeclHooks_wf g as bs xs m Q (fun _ _ _ _ => False) hd h)
    fun _ _ hq => hq.2

private theorem st_wf_km_map {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame K1 K2 : Mem 64 → Prop}
    {pinOn : Bool} {m : Mem 64} {lkenv : LkEnv}
    (hImp : ∀ mx, K1 mx → K2 mx)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K1 pinOn m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K2 pinOn m envPtr lkenv := by
  rcases h with ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hK, hm, hp⟩
  exact ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hImp m hK, hm, hp⟩

private theorem st_kmf_nil (rt : BitVec 64) :
    KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
  fun _ _ _ _ _ _ h => nomatch h

private theorem st_twoZone_liveCore_to_sfEnvLiveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R_bag : Bag}
    {F F_sl : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hInv : v2HeapInv H (bagAdd ed.bag R_bag))
    (hCore : (UnivAddDeclIndWpBase.SfLiveEnvCore (lkConcreteHeapDen rt) H envRaw lkenv ⋆ F_sl) m)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ F) m) :
    ∃ F_s : Mem 64 → Prop, (SfEnvLiveCore rt H envRaw lkenv ⋆ F_s) m := by
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hCore :
    (lkEnvLiveMem H envRaw lkenv ⋆ (LkLiveHeapInvCore rt H ⋆ F_sl)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, hsnd', hcmp', hmEL0⟩
  have hmEL : (lkEnvStructMem envRaw es' cap' len' tm' qi' tl' ⋆
      cell64 (envRaw + 40#64) ver' ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mREL) m :=
    by have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hm :
      (ed.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    have hSlLen : ed.slots.length = ed.cap.toNat := by
      by_cases hes : ed.es = 0#64
      · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
      · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', ← hCap, hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hRF; rw [← hCap, ite_eq_right hc0, ← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m → (lkEnvEntriesMem base s2 ⋆ R2) m →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h2) (by fperm h1)
            have e1 := eq64 (a := base + 8#64) (by fperm h2) (by fperm h1)
            have e2 := eq64 (a := base + 16#64) (by fperm h2) (by fperm h1)
            have e3 := eq64 (a := base + 24#64) (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  exact gfNi_twoZone_to_sfEnvLiveCore hEnv hInv (hQi ▸ hqi') (hTl ▸ htl')
    (fun ent hent hu => hsnd' ⟨ent.name, ent.hash, ent.cinfo, ent.state⟩
      (hSlEq ▸ List.mem_map_of_mem hent) hu)
    (fun nm ci hf => by
      obtain ⟨s', hs', hu, hnm, hh, hci⟩ := hcmp' nm ci hf
      rw [hSlEq] at hs'; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs'
      exact ⟨ent, hent, hu, hnm, hh, hci⟩) hm

private theorem st_preDeclHooks_has_addDecl_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hBotM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hObjTagM : SpecMono lkObjTagSpec := fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi
  have hIndM : SpecMono (lkTcAddInductiveSpec Ψ) := by
    rintro ⟨rt, ops, env, decl, safety, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkTcAddInductiveSpec] at h ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hops] at h ⊢; rcases h with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono hObjTagM h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64
      · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right h9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono (fun ⟨_, rc0, ⟨⟩⟩ _ _ _ _ _ hx hxi => by
          dsimp only [lkExpectOkRcSpec] at hx ⊢
          by_cases hrc : rc0 ≠ 0#32
          · rw [ite_eq_left hrc] at hx ⊢; exact hxi _ _ hx
          · rw [ite_eq_right hrc] at hx ⊢; exact hxi _ _ hx) h2 hi
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32; · rw [ite_eq_left h2k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢; exact hIndM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let pre10 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]
  let mid8 : List Fn :=
    [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
     lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns =
      pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8 ++
      [lean__add_decl] ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let Γ10 := foldFnEnv ro Ψ Γ0 pre10
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  let Γ20 := foldFnEnv ro Ψ Γ12 mid8
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h; dsimp only [Γ11, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _
      (hIndM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ12, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ h⟩
  have hNotMemOf (s : Sym) (fs : List Fn)
      (h : (fs.map Fn.name).contains s = false) : s ∉ fs.map Fn.name := fun hm => by
    have ht : (fs.map Fn.name).contains s = true := List.contains_iff_mem.mpr hm
    rw [h] at ht; cases ht
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h
    have hEq : Γ20 = foldFnEnv ro Ψ Γ11 (lean__expect_ok_rc :: mid8) := rfl
    rw [hEq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ10 lean__add_decl_tc_add_inductive _ _ _ _ _ _ _ _
      (hInd11 xs m Q X h)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ20]
    rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ11 lean__expect_ok_rc _ _ _ _ _ _ _ _ (hOk12 xs m Q X h)
  have hPre20Eq : Γ20 = foldFnEnv ro Ψ Γ0
      (pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8) := by
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]; rfl
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has (sfCanonΓL1_has_decl_kind RoState.empty hndRt) xs m Q X h)
  have hQuot20 : Γ20.Has "lk_env_add_quot" S_quot := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has hQuot xs m Q X h)
  have hLd21 : Γ21.Has "lean__add_decl" (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    intro xs m Q X h; dsimp only [Γ21, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl,
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hBotM hBotM hBotM hBotM hBotM
      hKind20 hOk20 hQuot20 (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) hInd20 xs m Q _ (hLDM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_append ro Ψ hxb, ← hPre20Eq]
    have hEq21 : foldFnEnv ro Ψ Γ20 [lean__add_decl] = Γ21 := rfl
    rw [hEq21]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl"
        (lkLeanAddDeclSpec Ψ S_quot
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
      intro xs m Q X h
      rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
      exact extendFnEnv_xFree ro Ψ Γ20 lean__add_decl _ _ _ _ _ _ _ _ (hLd21 xs m Q X h)
    intro xs m Q X h
    dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ h⟩
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _ (hAdIn xs m Q X h)

private theorem st_addDecl_quot (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {ext : AllocMap}
    {ex hBag rest : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hBudC : SfBudAll3ArityOk budC env) (hQUv : SfQuotUvarsOk env)
    (hal : EnvFreshAligned lkenv env) (hLeEmp : Spec.VEnv.empty.LE env)
    (hGate : LkDeclStd3GateOk H1 ed .quotDecl) (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr .quotDecl)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hqPtr : declPtr = 9#64 := hDecl; subst hqPtr
  have hPol : Std3DeclPolicy env lkenv .quotDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  rcases hRun with ⟨hrtNe, _, _, _, hEnv, hTc, hInv, mH, _, hSp, hm⟩
  let F_ctx : Mem 64 → Prop :=
    td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
  have hSpQ := gfNi_run_envExtSplit (rt := rt) (hooks := blk + 400#64) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := 0#32) (errSlot := 0#32) hTc.1 hSp
  have hV2Full : v2HeapInv H1 (bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv
  obtain ⟨F_c1, hCore1⟩ := gfNi_twoZone_to_sfEnvLiveCore (F := F_ctx) hEnv hV2Full hQi hTl hSnd0
    hCmp0 (by dsimp only [F_ctx]; fperm hm)
  have hLoopH1 : SfDeclLoopInvCastB rt envRaw budSubC budC oc lkenv env H1 m3 :=
    gfa_sfEnvLiveCore_to_loopInv hwfC htrC hal hLeEmp hCore1
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envRaw, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) m'',
      (rc = 0#32 → ∃ (lkenv' : LkEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        lkEnvAddQuotPure lkenv = .ok lkenv' ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m'') →
      Px (rc, ()) m''
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
  have hSqL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_q := by
    rintro _ _ Px Xx ⟨rfl, rfl, hk⟩
    have hCall := sfV2Align_envAddQuot_sound_uncond RoState.empty hnd hrtNe hEnv hRef hV2Full
      hSpQ hLoopH1 (by fperm hm)
      fun rc H4 _ _ m4 _ _ _ _ hEnv4 hInv4 hOk hm4' => hk rc m4 fun hrc0 =>
        let ⟨lkenv', F_sl, hPure, hCore⟩ := hOk hrc0
        let ⟨F4, hCore4⟩ := st_twoZone_liveCore_to_sfEnvLiveCore (F_sl := F_ctx ⋆ F_sl) hEnv4 hInv4
          (by fperm hCore) hm4'
        ⟨lkenv', H4, F4, hPure, hCore4⟩
    have hXFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := by
      unfold sfCanonΓL1
      exact foldFnEnv_xFree RoState.empty sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) _
    exact hXFree _ _ _ _ _ _ _ Xx hCall
  refine st_preDeclHooks_has_addDecl_quot ro Ψ_ad hxb hΨm hL1 hSqM hSqL1 _ m3 _
    (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, by decide⟩⟩)]
  dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide]
  refine ⟨rfl, rfl, fun rc m4 hRes => ?_⟩
  dsimp only [lkExpectOkRcSpec, lkCps]
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
  rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  intro _
  obtain ⟨lkenv', H4, F4, hqOk, hCore4⟩ := hRes rfl
  cases hqi : lkenv.quotInit with
  | true =>
    have hEq : lkenv' = lkenv := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
      exact hqOk.symm
    rw [hEq] at hCore4
    have hVCont : VEnvContainsDecl env .quotDecl := vEnvContainsDecl_quot_of_quotInit htrC hqi
    have hLkCont : LkEnvContainsDecl lkenv .quotDecl := vEnvContainsDecl_to_lkEnv hal hVCont
    exact ⟨budSubC, budC, oc, lkenv, env, H4, F4, hwfC, hBudC, hQUv, htrC, hal,
      Spec.VEnv.le_refl _, hLkCont, hVCont, hCore4⟩
  | false =>
    have hFr : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
        env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
      unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
      cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
      simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
      by_cases hdup : lkenv.contains (lkStrName1 "Quot") ||
          lkenv.contains (lkStrName2 "Quot" "mk") ||
          lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
      · simp [hdup] at hqOk
      have hdupF := Bool.eq_false_iff.mpr hdup
      simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hdupF
      exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
             by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
             by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
             by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩
    obtain ⟨_, hAddQ, _, htr', hle⟩ := lkEnvAddQuotPure_sound_trEnvCastB htrC hqi hPol hFr hqOk
    have hVCont : VEnvContainsDecl env.addQuot .quotDecl :=
      vEnvContainsDecl_quot_of_quotInit htr' (lkEnvAddQuotPure_quotInit_true hqOk)
    have hLkCont : LkEnvContainsDecl lkenv' .quotDecl :=
      vEnvContainsDecl_to_lkEnv (envFreshAligned_addQuot hal hAddQ) hVCont
    exact ⟨_, _, _, lkenv', env.addQuot, H4, F4, htr'.wf_cast,
      tc_budAll3Arity_addQuot hBudC, tc_quotUvarsOk_addQuot env, htr',
      envFreshAligned_addQuot hal hAddQ, hle, hLkCont, hVCont, hCore4⟩

private theorem st_addDecl_ax
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {av : LkAxiomVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hBudC : SfBudAll3ArityOk budC env) (hQUv : SfQuotUvarsOk env)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.axDecl av))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.axDecl av))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.axDecl av) ∧ VEnvContainsDecl env' (.axDecl av) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, hc1, hcv⟩
  dsimp only [lkCWrapVoidSpec]; refine st_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine st_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  refine st_expVoid_enter (v2TcTriad_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd
    hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hRoMatch hΨAd hHkMv hHkM hSafeChk hSafeES hRun.2.2.1
    hOpsAl hAddrs hRootsSub hwfC htrC hBudC hUses hmE hRef hQi hTl hSnd0 hCmp0 hTc4
    (tc_bound8Expr_of_canonStd3Ax hGate) hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd _ htrTy _ hTyUses
      hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hTy0 : HasTypeCastB (fun k => k ≤ 8) budC env oc av.toConstantVal.levelParams.length
      (fun _ => 0) [] ty' (.sort u) := by
    have h := (hHasTy (List.replicate av.toConstantVal.levelParams.length 0) (by simp)
      (fun x hx => by have := List.eq_of_mem_replicate hx; omega)).2
    have hEqFn : (fun i => (List.replicate av.toConstantVal.levelParams.length 0).getD i 0) =
        fun _ => 0 := by funext i; simp [List.getD, List.getElem?_replicate]; split <;> rfl
    rwa [hEqFn] at h
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H1 declPtr (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
  have hci5 : LiveCInfoIn H5 declPtr (.axInfo av) :=
    liveCInfoIn_mono_on hleR5 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
  have hQi5 : ((ed5.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd5.2.2.2.2.2]; exact hQi
  have hTl5 : ed5.tl.toNat = lkenv.trustLevel := by rw [hEd5.2.2.2.1]; exact hTl
  refine st_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) (Roots := Roots)
    (st_kmf_nil rt) hci0 rfl
    (st_wf_km_map (fun _ _ _ h => nomatch h)
      (gfNi_run_to_wf hAddrs hRootsSub hle5 hEd5.2.2.1 hQi5 hTl5 hSnd0 hCmp0 hRun5))
    hFresh (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ _ =>
      v2TcTriad_addConst_fullCic_step (ci := .axInfo av) htrC hBudC hQUv hal hGate hRef hFresh hAdd
        (st_wf_km_map (fun _ _ => trivial) hDen')
        (Or.inl ⟨av, ty', rfl, rfl, hNd, htrTy, hTyUses,
          sfV2Capstone_ax_policy_of_gate_and_type htrC hGate hRef htrTy hTy0⟩))
    (gfNi_storeConst0_true (fun _ h => by cases h) hci5 (TwoZoneReach.root hRootD) hRun5))

private theorem st_addDecl_defn
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {dv : LkDefinitionVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hTyB8 : tcBound8Expr dv.toConstantVal.type = true) (hValB8 : tcBound8Expr dv.value = true)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hBudC : SfBudAll3ArityOk budC env) (hQUv : SfQuotUvarsOk env)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.defnDecl dv))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine st_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, show (1#32 : BitVec 32) ≠ 0#32 by decide,
    hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine st_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1]; dsimp only
  rw [ite_eq_right (by decide :
    ¬ BitVec.setWidth 32 LkDefSafety.safeDef.toU8.toNat.toUInt8.toBitVec = 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  refine st_expVoid_enter (v2TcTriad_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd
    hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM
    hSafeChk hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hwfC htrC hBudC hUses hmE hRef hQi hTl
    hSnd0 hCmp0 hTc4 hTyB8 hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd hLcTy htrTy
      hwfTy huseTy hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
  have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
  have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) cvp hRcv
  have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) valp hRval
  have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5.2.2.2.2.2.2.1.1.1 hEd5
    hle5 hRef hQi hTl hSnd0 hCmp0
  refine st_expVoid_enter (v2TcTriad_checkValHasType_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd
    hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hRoMatch (fun h => hΨAd (h.imp id Or.inr))
    hHkMv hHkM hSafeChk hSafeDE hRun.2.2.1 hwfC htrC hBudC hUses hmE hRef5 hQi5 hTl5 hSnd5 hCmp5
    hTyB8 hValB8 hLcTy htrTy hHasTy hTc4 hcv5 hRcv5 hval5 hRval5 hRun5
    (fun e _ he h0 => absurd h0 he)
    fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal
      hHasVal => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hEd56 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
      ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
     hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
     hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
  have hle06 := gfNi_le_trans hle5 (hEd5.1 ▸ hle6)
  have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
    hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H1 declPtr (.defnInfo dv) :=
    ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
  have hci6 : LiveCInfoIn H6 declPtr (.defnInfo dv) :=
    liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
  have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd56.2.2.2.2.2]; exact hQi
  have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd56.2.2.2.1]; exact hTl
  refine st_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) (Roots := Roots)
    (st_kmf_nil rt) hci0 rfl
    (st_wf_km_map (fun _ _ _ h => nomatch h)
      (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd56.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
    hFresh (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ _ =>
      v2TcTriad_addConst_fullCic_step (ci := .defnInfo dv) htrC hBudC hQUv hal hGate hRef hFresh
        hAdd (st_wf_km_map (fun _ _ => trivial) hDen')
        (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
          huseTy, huseVal, hHasVal⟩)))
    (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD) hRun6))

private theorem st_addDecl_thm
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSubC budC : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {tv : LkTheoremVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hTyB8 : tcBound8Expr tv.toConstantVal.type = true) (hValB8 : tcBound8Expr tv.value = true)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSubC budC env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv)
    (hBudC : SfBudAll3ArityOk budC env) (hQUv : SfQuotUvarsOk env)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.thmDecl tv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.thmDecl tv))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.thmDecl tv) ∧ VEnvContainsDecl env' (.thmDecl tv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have : 26 * 129 ≤ tcMemSafeDagConst 0 * 129 :=
      Nat.mul_le_mul_right 129 (by unfold tcMemSafeDagConst; decide)
    have := Nat.mul_le_mul_right stepCost this; omega
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  obtain ⟨np0, lp0, tp0, hcvC0, _, _, hty0⟩ := hcv
  dsimp only [lkCWrapVoidSpec]; refine st_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, show (2#32 : BitVec 32) ≠ 0#32 by decide,
    show (2#32 : BitVec 32) ≠ 1#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine st_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hRun.2.2.1]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; intro h0; cases h0
  rw [ite_eq_right hip0]
  refine st_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hcvC0 2 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp0 : HeapReach H1 (fun q => 0 < rest q) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hcv0 : tv.toConstantVal.Realizes H1 LkPersistMap.empty cvp :=
    ⟨np0, lp0, tp0, hcvC0, ‹_›, ‹_›, hty0⟩
  refine st_expVoid_enter (v2TcTriad_checkConstantVal_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd
    hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM
    hSafeChk hSafeES hRun.2.2.1 hOpsAl hAddrs hRootsSub hwfC htrC hBudC hUses hmE hRef hQi hTl
    hSnd0 hCmp0 hTc4 hTyB8 hcv0 hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hFresh hNd hLcTy htrTy
      hwfTy huseTy hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
  have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
  obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
  refine st_expBool_enter ⟨pIP, ctxRaw, err5, _,
    by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
  have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
  have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5w.2.2.2.2.2.2.1.1.1 hEd5
    hle5 hRef hQi hTl hSnd0 hCmp0
  intro hDisj5
  refine v2ModeV_adIsProp_cic_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB26 hRoMatch (fun h => hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h) hHkMv
    (fun hCont => hSafeIP hty5 hRtp5 hRun5w hCont) hwfC htrC hmE hRef5 hQi5 hTl5 hSnd5 hCmp5
    hTc4 hDisj5 hty5 hRtp5 hLcTy htrTy
    (fun us hus hok => ⟨trExprCohSub_of_noProj (tc_bound8Expr_noProj hTyB8),
      (hHasTy us hus hok).2⟩) hRun5w
    fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b _ => ?_
  obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
  refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
  by_cases herr5b : err5b ≠ 0#32
  · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
  rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hip : ipRes ≠ 0#32
  · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd05b : ed5b.bag = ed.bag ∧ ed5b.es = ed.es ∧ ed5b.slots = ed.slots ∧
        ed5b.tl = ed.tl ∧ ed5b.ver = ed.ver ∧ (ed5b.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
       hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5b :=
      gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
    have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5b :=
      hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv0
    have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
    have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    have ⟨hRef5b, hQi5b, hTl5b, hSnd5b, hCmp5b⟩ := gfNi_ed_reflect_mono
      hRun5b.2.2.2.2.2.2.1.1.1 hEd05b hle05b hRef hQi hTl hSnd0 hCmp0
    refine st_expVoid_enter (v2TcTriad_checkValHasType_sound deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd
      hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2 hB hRoMatch
      (fun h => hΨAd (h.imp id (fun h2 => Or.inr (Or.inr h2))))
      hHkMv hHkM hSafeChk hSafeDE hRun.2.2.1 hwfC htrC hBudC hUses hmE hRef5b hQi5b hTl5b hSnd5b
      hCmp5b hTyB8 hValB8 hLcTy htrTy hHasTy hTc4 hcv5b hRcv5b hval5b hRval5b hRun5b
      (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal
        hHasVal => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd06 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
        ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
       hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
    have hle06 := gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)
    have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
      hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 declPtr (.thmInfo tv) :=
      ⟨vp, hc0, cvp, valp, ap, hc1, hcv0, hval, hall⟩
    have hci6 : LiveCInfoIn H6 declPtr (.thmInfo tv) :=
      liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
    have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
      rw [hEd06.2.2.2.2.2]; exact hQi
    have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd06.2.2.2.1]; exact hTl
    refine st_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .thmInfo tv) (Roots := Roots)
      (st_kmf_nil rt) hci0 rfl
      (st_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd06.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        v2TcTriad_addConst_fullCic_step (ci := .thmInfo tv) htrC hBudC hQUv hal hGate hRef hFresh
          hAdd (st_wf_km_map (fun _ _ => trivial) hDen')
          (Or.inr (Or.inr ⟨tv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
            huseTy, huseVal, hHasVal⟩)))
      (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD) hRun6))
  · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)

/-! ## 2. Headline All-4 Non-Inductive Full-CIC `lk_env_add_decl` Closure -/

public section

/-- **Zero-`hTcTriad`, Zero-`hChkTr` All-4 Non-Inductive Full-CIC (`tcOkVal3`) `lk_env_add_decl`
Closure (`v2TcTriad_addDecl_bound8_fullCic_sound`):**
discharges `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` across ALL `4`
non-inductive declaration kinds (`.quotDecl` BOTH `quotInit = false/true`, `.axDecl`, `.defnDecl`,
`.thmDecl`) + rejection of `.opaqueDecl` / `.mutualDefnDecl` on real-driver LIVE Mode-V
`v2AdAlignRunMem` (`hooks = blk + 400#64 ≠ 0#64`), preserving **`SfBudAll3ArityOk bud' env' ∧
SfQuotUvarsOk env'`** (REAL `HasTypeCastB` at `tcOkVal3` — NEVER `okVal := False`!) using ONLY
the minimal genuinely inhabitable `v2ModeVTc4EntrySound ro Ψ_tc`! -/
theorem v2TcTriad_addDecl_bound8_fullCic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {d : LkDecl}
    {H1 H_s : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hB8 : tcBound8NonIndDecl d = true) (hSup : SfSupportedDecl d)
    (hGate : LkDeclStd3GateOk H1 ed d) (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr d) (hRootD : 0 < rest declPtr)
    (hDisj : m3.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m3)
    (hBud : SfBudAll3ArityOk bud env) (hQUv : SfQuotUvarsOk env)
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          SfBudAll3ArityOk bud' env' ∧ SfQuotUvarsOk env' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have ⟨hwf, htr, hal, hLeEmp, _⟩ := hLoop
  have hInv1 := gfNi_run_liveHeapInv hRun
  have ⟨hQi, hTl, hSnd0, hCmp0⟩ :=
    let ⟨_, hEdM⟩ := gfNi_run_edMem hRun
    gfNi_init_slots_of_loopInv hRun.2.2.2.2.1 hInv1 hRef hLoop hEdM
  obtain ⟨budSubC, budC, hLeBud, _, _, hwfC, hUses, hPi, hApp, hConst, hSort⟩ :=
    wfStd3CastB_to_cum hwf
  have hBudC : SfBudAll3ArityOk budC env := fun c hne us h3 h1 h2 =>
    hLeBud c us (hBud c hne us h3 h1 h2)
  have htrC : TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv :=
    ⟨hwfC, htr.consts_tr, htr.quot_tr, htr.defns_tr⟩
  have hmE : TcCastMeta (fun k => k ≤ 8) budC env oc lkenv :=
    ⟨inBoundWf_le8, tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hPi hApp hConst,
      hwfC.curIdx_lt, fun h => isDefEqCastB_sort_inv hSort h⟩
  cases d with
  | inductDecl _ _ _ _ => cases hB8
  | opaqueDecl _ => simp [SfSupportedDecl] at hSup
  | mutualDefnDecl _ => simp [SfSupportedDecl] at hSup
  | quotDecl =>
    exact st_addDecl_quot ro Ψ_ad hnd hxb hΨm hL1 hwfC htrC hBudC hQUv hal hLeEmp hGate hRef
      hDecl hQi hTl hSnd0 hCmp0 hRun
  | axDecl av =>
    exact st_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (st_addDecl_ax deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk hSafeES
        hwfC htrC hBudC hQUv hUses hmE hal hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hRun hTc4)
  | defnDecl dv =>
    simp only [tcBound8NonIndDecl, Bool.and_eq_true] at hB8
    exact st_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (st_addDecl_defn deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl hRoMatch
        (fun h => hΨAd (h.imp id (fun h2 => h2.imp id (fun h3 => Or.inr h3))))
        hHkMv hHkM hSafeChk hSafeES hSafeDE hB8.1 hB8.2 hwfC htrC hBudC hQUv hUses hmE hal hGate
        hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hRun hTc4)
  | thmDecl tv =>
    simp only [tcBound8NonIndDecl, Bool.and_eq_true] at hB8
    exact st_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (st_addDecl_thm deps api hL2Sub ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 hΨtcM hΨ1bLe hPresL2
        hMonoL2 hB hOpsAl hRoMatch hΨAd hHkMv hHkM hSafeChk hSafeES hSafeIP hSafeDE hB8.1 hB8.2
        hwfC htrC hBudC hQUv hUses hmE hal hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hRun hTc4)

end

#assert_std3 v2TcTriad_addDecl_bound8_fullCic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseStep
