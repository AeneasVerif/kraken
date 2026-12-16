/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainGen
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.MainLemmas
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.TargetLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

/-!
# Arch-Free SingleFile Realization Bridge, ELF64 Specs & Test Vectors (`Lk4fSingleFileCommon`)

100% architecture-free (`0` `Amd64` / `0` `Arm64` / `0` `Kraken.{X64,AArch64}` imports, `<= std3`,
`0` `sorry`, `0` custom axioms) shared layer for `Lk4fSingleFile{X64,Arm64}*`:
1. SingleFile 3-object ELF64 `ET_REL` descriptors (`lkSfObj1Spec`, `lkSfObj1SwarSpec`,
   `lkSfObj2Spec`, `lkSfObj3Spec`) and Pass-1 sub-modules (`lkSfSyncMod`, `lkSfModeVMod`).
2. `targetNoPostPair`, `ro.mem = ∅`, infix-split, prefix/suffix `DirectCertGen` split, and
   constructive singleton/union `CodeSpecOk` discharge lemmas (`lkSf_codeSpecOk_plain`,
   `lkSf_codeSpecOk_modeV`, `0` extra assumptions!).
3. Arch-free 2-pass non-reentrant dual-budget 5-stage `RealizationRoAt` builder
   (`lkSf_realize5Stage_roAt`) composing Pass 1 (`Plain`, `hooks == NULL`: `L1` -> `L1bPlain` ->
   `L2Plain` -> `SyncPlain` -> `ModeV` -> `hMv ≤ 8192`) and Pass 2 (`Mode-V`: `L1` -> `L1b` ->
   `L2` -> `L3a` -> `L3b`) on the SAME assembled `RoCodeImage` host family onto REAL
   `Amd64.Native.byteSemRoRel` and `Arm64.Native.byteSemRoRel`!
4. Pure-Lean `LKSF` (`ins[0]`) and separate caller-owned `LKMV` (`ins[1]`) byte-stream witnesses
   and negative soundness attacks for live native host x86-64 ELF64 execution.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileCommon

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.AsmV2
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSingleFileCommon leaked ISA imports: {arch.toList}"

public section

/-! ## 1. SingleFile 3-Object ELF64 Descriptors & External-Bound Helpers -/

/-- Object 1 (`lk_sf_rt_core_env.o`, x86-64): Layer 1 (`592` fns) + Layer 1b (`13` fns). -/
@[expose] def lkSfObj1Spec : FullKernelObjSpec :=
  { fileName := "lk_sf_rt_core_env.o"
    fnNames := (lkSfRtLive_fns ++ lkSfAccHook_fns).map Fn.name
    externNames := [] }

/-- Object 1 (`lk_sf_rt_core_env.o`, AArch64 SWAR): Layer 1 SWAR (`593` fns) + Layer 1b (`13`). -/
@[expose] def lkSfObj1SwarSpec : FullKernelObjSpec :=
  { fileName := "lk_sf_rt_core_env.o"
    fnNames := (lkSfRtLiveSwar_fns ++ lkSfAccHook_fns).map Fn.name
    externNames := [] }

/-- Object 2 (`lk_sf_tc_engine.o`): Layer 2 Tarjan SCC (`136` fns). -/
@[expose] def lkSfObj2Spec : FullKernelObjSpec :=
  { fileName := "lk_sf_tc_engine.o"
    fnNames := lkSfTcEngine_fns.map Fn.name
    externNames := lkSfTcEngineExterns.map Extern.name }

/-- Object 3 (`lk_sf_add_decl_ind.o`): Layer 3a (`108` fns) + Layer 3b (`50` fns). -/
@[expose] def lkSfObj3Spec : FullKernelObjSpec :=
  { fileName := "lk_sf_add_decl_ind.o"
    fnNames := (lkSfIndLayer_fns ++ lkSfAdLayer_fns).map Fn.name
    externNames :=
      let indNames := lkSfIndLayer_fns.map Fn.name
      (lkSfIndLayerExterns.map Extern.name ++
        (lkSfAdLayerExterns.map Extern.name).filter (fun s => !indNames.contains s)).eraseDups }

/-- Legalized `(SigEntry × Nat)` extern-bound list using a uniform ceiling `bound`. -/
@[expose] def mkSfExtBounds (lt : LegalTarget) (exts : List Extern) (bound : Nat) :
    List (SigEntry × Nat) :=
  exts.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), bound)

/-- Legalized `(SigEntry × Nat)` extern-bound list using per-symbol ceiling `boundOf`. -/
@[expose] def mkSfExtBoundsBy (lt : LegalTarget) (exts : List Extern) (boundOf : Sym → Nat) :
    List (SigEntry × Nat) :=
  exts.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), boundOf e.name)

/-- Exact external callees of `lkSfSyncMod` (`[lk_sf_sync_ctx_env]`, Pass 1 Plain). -/
@[expose] def lkSfSyncExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns [lk_sf_sync_ctx_env]
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns))

/-- 1-function Pass-1 Plain sub-module (`lk_sf_sync_ctx_env`, index `3` of `lkSfIndLayer_fns`). -/
@[expose] def lkSfSyncMod : LeanQbe.T.Module :=
  { fns := [lk_sf_sync_ctx_env], externs := lkSfSyncExterns, exits := [] }

theorem lkSfSync_fns_wf : ∀ f ∈ lkSfSyncMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfSyncMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  exact lk_sf_sync_ctx_env_wf

theorem lk_sf_sync_ctx_env_mem_syncMod : lk_sf_sync_ctx_env ∈ lkSfSyncMod.fns :=
  List.mem_cons_self

/-- Exact external callees of `lkSfModeVMod` (`lkSfModeVSrc_fns`, Pass 1 Plain + `SyncPlain`). -/
@[expose] def lkSfModeVExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfModeVSrc_fns
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ [lk_sf_sync_ctx_env]))

/-- 7-function Pass-1 Mode-V callback sub-module (`lkSfModeVSrc_fns`, contiguous indices `33..39`
of `lkSfAdLayer_fns`, non-reentrant `hooks == NULL` on Layer 2 + `callInd` to
`lk_sf_corevm_exec_cb` under `indBudget := 1024`). -/
@[expose] def lkSfModeVMod : LeanQbe.T.Module :=
  { fns := lkSfModeVSrc_fns, externs := lkSfModeVExterns, exits := [] }

theorem lkSfModeV_fns_wf : ∀ f ∈ lkSfModeVMod.fns, f.Wf :=
  lkSfModeVSrc_fns_wf

theorem lk_sf_mode_v_cb_mem_modeVMod : lk_sf_mode_v_cb ∈ lkSfModeVMod.fns := by
  dsimp only [lkSfModeVMod, lkSfModeVSrc_fns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-- The 6 `LkIndTcOps` callback functions defined in `lkSfIndHelperSrc_fns` (Layer 3a prefix). -/
@[expose] def lkSfIndCbFns : List Fn :=
  [ lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
  , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq ]

theorem lkSfIndCbFns_sub_helpers : ∀ f ∈ lkSfIndCbFns, f ∈ lkSfIndHelperSrc_fns := by
  intro f hf
  simp only [lkSfIndCbFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [lkSfIndHelperSrc_fns]
     repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

theorem lk_sf_ad_add_inductive_mem_indLayer :
    lk_sf_ad_add_inductive ∈ lkSfIndLayerMod.fns := by
  dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns]
  refine List.mem_append_right _ ?_
  dsimp only [lkSfAddIndSrc_fns]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem lk_sf_corevm_exec_cb_mem_rtLive :
    lk_sf_corevm_exec_cb ∈ lkSfRtLiveMod.fns := by
  dsimp only [lkSfRtLiveMod, lkSfRtLive_fns]
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · dsimp only [lkSfRtCoreEnv_fns]
    refine List.mem_append_right _ ?_
    dsimp only [lkSfDecodeLayer1_fns]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    dsimp only [lkSfGateSrc_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  · change lkSfRtLiveNames.contains "lk_sf_corevm_exec_cb" = true
    t_kernel_rfl

theorem lk_sf_corevm_exec_cb_mem_rtLiveSwar :
    lk_sf_corevm_exec_cb ∈ lkSfRtLiveSwarMod.fns := by
  dsimp only [lkSfRtLiveSwarMod, lkSfRtLiveSwar_fns]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_sf_corevm_exec_cb, ?_, ?_⟩)
  · exact lk_sf_corevm_exec_cb_mem_rtLive
  · rfl

theorem lkSfAccHookMod_fns_nodup : (lkSfAccHookMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfAccHookMod.fns.map Fn.name) = true)

theorem lkSfSyncMod_fns_nodup : (lkSfSyncMod.fns.map Fn.name).Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

theorem lkSfModeVMod_fns_nodup : (lkSfModeVMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfModeVMod.fns.map Fn.name) = true)

/-! ## 2. `targetNoPostPair`, `ro.mem = ∅`, Infix & `legalEnv` Soundness Lemmas (`<= std3`) -/

private theorem isa_noPostPair_assignSig (I : Isa) :
    ∀ (ts : List Ty) (gs : List I.Reg) (vs : List I.VReg),
      ({ I with postPair? := none } : Isa).assignSig ts gs vs = I.assignSig ts gs vs := by
  intro ts gs vs
  induction ts generalizing gs vs with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases gs <;> cases vs <;>
      first | rfl | (dsimp only [Isa.assignSig]; rw [ih])

theorem targetNoPostPair_assignSig (T : Target) :
    ∀ (ts : List Ty) (gs : List T.toIsa.Reg) (vs : List T.toIsa.VReg),
      (targetNoPostPair T).toIsa.assignSig ts gs vs = T.toIsa.assignSig ts gs vs :=
  isa_noPostPair_assignSig T.toIsa

private theorem targetNoPostPair_argsIn_iff {T : Target} {as : List Ty} {args : Tup Val as}
    {s : T.mach.MData} :
    (targetNoPostPair T).ArgsIn args s ↔ T.ArgsIn args s := by
  unfold Target.ArgsIn Isa.assignArgs
  change (∃ locs, (targetNoPostPair T).toIsa.assignSig as T.frame.argRegs T.vec.vecArgRegs =
      some locs ∧ TRel (T.mach.AbiHolds s) locs args) ↔ _
  rw [targetNoPostPair_assignSig T]
  exact Iff.rfl

private theorem targetNoPostPair_retsIn_iff {T : Target} {bs : List Ty} {rets : Tup Val bs}
    {s : T.mach.MData} :
    (targetNoPostPair T).RetsIn rets s ↔ T.RetsIn rets s := by
  unfold Target.RetsIn Isa.assignRets
  change (∃ locs, (targetNoPostPair T).toIsa.assignSig bs T.frame.retRegs T.vec.vecRetRegs =
      some locs ∧ TRel (T.mach.AbiHolds s) locs rets) ↔ _
  rw [targetNoPostPair_assignSig T]
  exact Iff.rfl

private theorem targetNoPostPair_fnSpecAtStep_iff {T : Target} {h : T.mach.Host}
    {addr : T.mach.Addr} {as bs : List Ty} {args : Tup Val as} {m : Mem 64}
    {Q : Post bs} {X : XPost} {n nX : Nat} {s : T.mach.MData} {ra : T.mach.Addr}
    {Fframe : Mem 64 → Prop} :
    (targetNoPostPair T).FnSpecAtStep h addr args m Q X n nX s ra Fframe ↔
      T.FnSpecAtStep h addr args m Q X n nX s ra Fframe := by
  have h1 : ∀ {cs : List Ty} (xs : Tup Val cs) (s' : T.mach.MData),
      (targetNoPostPair T).ArgsIn xs s' ↔ T.ArgsIn xs s' :=
    fun xs s' => @targetNoPostPair_argsIn_iff T _ xs s'
  have h2 : ∀ {cs : List Ty} (ys : Tup Val cs) (s' : T.mach.MData),
      (targetNoPostPair T).RetsIn ys s' ↔ T.RetsIn ys s' :=
    fun ys s' => @targetNoPostPair_retsIn_iff T _ ys s'
  unfold Target.FnSpecAtStep
  constructor <;> intro hf ha hra hsp hm
  · refine eventually_weaken _ _ _ _ ?_ (hf ((h1 args s).mpr ha) hra hsp hm)
    rintro st (⟨hpc, rets, m', hq, hr, hres, hmm⟩ |
      ⟨sym', cs, xs, m', hx, hd, hpc, has, hsp', rest⟩)
    · exact Or.inl ⟨hpc, rets, m', hq, (h2 rets _).mp hr, hres, hmm⟩
    · exact Or.inr ⟨sym', cs, xs, m', hx, hd, hpc, (h1 xs _).mp has, hsp', rest⟩
  · refine eventually_weaken _ _ _ _ ?_ (hf ((h1 args s).mp ha) hra hsp hm)
    rintro st (⟨hpc, rets, m', hq, hr, hres, hmm⟩ |
      ⟨sym', cs, xs, m', hx, hd, hpc, has, hsp', rest⟩)
    · exact Or.inl ⟨hpc, rets, m', hq, (h2 rets _).mpr hr, hres, hmm⟩
    · exact Or.inr ⟨sym', cs, xs, m', hx, hd, hpc, (h1 xs _).mpr has, hsp', rest⟩

theorem targetNoPostPair_fnSpecGen_iff {T : Target} {h : T.mach.Host} {ro? : Option RoState}
    {addr : T.mach.Addr} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    (targetNoPostPair T).FnSpecGen h ro? addr spec n nX ↔ T.FnSpecGen h ro? addr spec n nX := by
  cases ro? <;>
    (unfold Target.FnSpecGen
     constructor <;> intro hf args m Q X hs s ra R
     · exact targetNoPostPair_fnSpecAtStep_iff.mp (hf args m Q X hs s ra R)
     · exact targetNoPostPair_fnSpecAtStep_iff.mpr (hf args m Q X hs s ra R))

theorem targetNoPostPair_fnSpecRo_iff {T : Target} {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    (targetNoPostPair T).FnSpecRo h ro sym spec n nX ↔ T.FnSpecRo h ro sym spec n nX :=
  targetNoPostPair_fnSpecGen_iff

theorem targetNoPostPair_codeSpecOk_iff {T : Target} {h : T.mach.Host} {ro : RoState}
    {Ψ : CodeSpecEnv} {n nX : Nat} :
    (targetNoPostPair T).CodeSpecOk h ro Ψ n nX ↔ T.CodeSpecOk h ro Ψ n nX := by
  unfold Target.CodeSpecOk
  constructor <;> intro hc p as bs
  · exact targetNoPostPair_fnSpecGen_iff.mp (hc p as bs)
  · exact targetNoPostPair_fnSpecGen_iff.mpr (hc p as bs)

theorem fnSpec_of_fnSpecRo_mem_empty {T : Target} {h : T.mach.Host} {ro : RoState}
    (hmem : ro.mem = ∅) {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hf : T.FnSpecRo h ro sym spec n nX) : T.FnSpec h sym spec n nX := by
  have hemp : ∀ (R : Mem 64 → Prop), (Eq (∅ : Mem 64) ⋆ R) = R := fun R => by
    rw [eq_empty_eq_emp]; exact Std.ExtHashMap.emp_sep R
  intro args m Q X hspec s ra R hargs hra hsp hm
  have h1 := hf args m Q X hspec s ra R hargs hra hsp (by simpa [hmem, hemp] using hm)
  simpa [hmem, hemp] using h1

theorem roStateAtWith_mem_empty {img : RoCodeImage} (baseAddr : Int64) (ext : CodeAddrEnv)
    (h : img.rodataOff = img.text.size) : (img.roStateAtWith baseAddr ext).mem = ∅ := by
  have hsz : (img.roListAtWith baseAddr ext).length = 0 := by
    rw [RoCodeImage.roListAtWith_length]
    unfold RoCodeImage.rodataList RoCodeImage.rodataBytes
    rw [h]
    simp
  have hlist : img.roListAtWith baseAddr ext = [] := List.eq_nil_of_length_eq_zero hsz
  dsimp only [RoCodeImage.roStateAtWith, RoCodeImage.roMemAtWith]
  rw [hlist]
  exact list_At_nil_eq_empty _

theorem roConformsAt_of_rodata_nil {M : Module} (h : M.rodata = []) (ro : RoState) :
    RoConformsAt M ro := by
  refine ⟨by simp [Module.roNames, h], Eq ro.mem, ?_⟩
  simp [h, rodataMemAt, Std.ExtHashMap.emp_sep]

theorem roState_conformsAt_of_rodata_nil {M : Module} (h : M.rodata = []) (ro : RoState) :
    RoState.ConformsAt M ro :=
  roConformsAt_of_rodata_nil h ro

theorem list_isInfixAt_append_right {α : Type _} {xs a b : List α} {k : Nat}
    (h : xs.IsInfixAt b k) : xs.IsInfixAt (a ++ b) (a.length + k) := by
  rcases h with ⟨rest, hrest⟩
  exact ⟨rest, by rw [← List.drop_drop, List.drop_left, hrest]⟩

theorem list_isInfixAt_self_prefix {α : Type _} (xs tail : List α) :
    xs.IsInfixAt (xs ++ tail) 0 :=
  ⟨tail, by simp⟩

theorem fnSpec_legalEnv_restrict_of_id {T : Target} {h : T.mach.Host} {lt : LegalTarget}
    {Γ : Env} {extSigs : List SigEntry} {sym : Sym} {as bs : List Ty} {n nX : Nat}
    (hnoex : ∀ g a b xs m P E E', Γ g a b xs m P E → Γ g a b xs m P E')
    (huniq : ∀ e ∈ extSigs, e.1 = sym → e.2.1 = as ∧ e.2.2 = bs)
    (has : lt.legalSig as = as) (hbs : lt.legalSig bs = bs)
    (hf : T.FnSpec h sym (Γ sym as bs) n nX) :
    T.FnSpec h sym (legalEnv lt (Env.restrict Γ extSigs) sym as bs) n nX := by
  intro xs' m' Q' X' ⟨as0, bs0, has0, hbs0, xs0, P0, E0, hxs, hQ, hX, hmem, hΓ⟩ s ra R ha hra hsp hm
  obtain ⟨haEq, hbEq⟩ := huniq (sym, as0, bs0) hmem rfl
  subst haEq; subst hbEq
  have hxsEq : xs0 = xs' := by
    have h1 := encodeTup_eq_cast_of_legalSig_eq has xs0
    have h2 : cast (congrArg (Tup Val) has0) (cast (congrArg (Tup Val) has.symm) xs0) = xs' :=
      h1 ▸ hxs
    simpa [cast_cast] using h2
  subst hxsEq
  have hΓ0 : Γ sym as0 bs0 xs0 m' P0 (fun _ _ _ _ => False) := hnoex _ _ _ _ _ _ _ _ hΓ
  refine eventually_weaken _ _ _ _ ?_ (hf xs0 m' P0 (fun _ _ _ _ => False) hΓ0 s ra R ha hra hsp hm)
  rintro st (⟨hpc, rets, m1, hP0, hrets, hrest, hm1⟩ | ⟨_, _, _, _, hF, _⟩)
  · have hlp : legalPost lt P0 (encodeTup lt bs0 rets) m1 := ⟨rets, rfl, hP0⟩
    have hQ1 := hQ (encodeTup lt bs0 rets) m1 hlp
    have hretsEq : cast (congrArg (Tup Val) hbs0) (encodeTup lt bs0 rets) = rets := by
      rw [encodeTup_eq_cast_of_legalSig_eq hbs rets, cast_cast]; rfl
    rw [hretsEq] at hQ1
    exact Or.inl ⟨hpc, rets, m1, hQ1, hrets, hrest, hm1⟩
  · exact False.elim hF

theorem mem_of_nthOpt_sf {α : Type 1} : ∀ {xs : List α} {n : Nat} {x : α},
    nthOpt xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (mem_of_nthOpt_sf h)

theorem mem_of_mem_flatten_sccOrder_sf {fns : List Fn} {f : Fn}
    (hf : f ∈ (sccOrder fns).flatten) : f ∈ fns := by
  obtain ⟨scc, hscc, hmem⟩ := List.mem_flatten.mp hf
  simp only [sccOrder, List.mem_filterMap] at hscc
  obtain ⟨is, _, his⟩ := hscc
  split at his
  · cases his
  · cases his
    obtain ⟨idx, _, hopt⟩ := List.mem_filterMap.mp hmem
    exact mem_of_nthOpt_sf hopt

/-- Lookup a `Fn` by name inside a `List Fn` (for discharging cross-layer extern membership). -/
@[expose] def findFnByName (fns : List Fn) (nm : Sym) : Option Fn :=
  fns.find? (fun f => f.name == nm)

theorem findFnByName_mem {fns : List Fn} {nm : Sym} {f : Fn}
    (h : findFnByName fns nm = some f) : f ∈ fns ∧ f.name = nm :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun g : Fn => g.name == nm) h)⟩

theorem findFn_of_sig_mem {fns : List Fn} {e : SigEntry}
    (h : fns.any (fun f => SigEntry.beq f.sig e) = true) :
    ∃ f ∈ fns, f.name = e.1 ∧ f.as = e.2.1 ∧ f.rs = e.2.2 := by
  obtain ⟨f, hf, hbeq⟩ := List.any_eq_true.mp h
  have hsig : f.sig = e := SigEntry.beq_iff_eq.mp hbeq
  rcases e with ⟨nm, as, bs⟩
  cases hsig
  exact ⟨f, hf, rfl, rfl, rfl⟩

theorem list_isInfixAt_of_split {α : Type _} {xs ys zs pre suf : List α} {k : Nat}
    (hsplit : ys = pre ++ xs ++ suf) (hinf : ys.IsInfixAt zs k) :
    xs.IsInfixAt zs (k + pre.length) := by
  rcases hinf with ⟨rest, hrest⟩
  refine ⟨suf ++ rest, ?_⟩
  rw [← List.drop_drop, ← hrest, hsplit]
  simp only [List.append_assoc, List.drop_left]

/-! ## 2b. Constructive `CodeSpecEnv` & `DirectCertGen` Split Lifters (`<= std3`) -/

/-- Empty indirect-call code-spec (`⊥`, Plain mode: no indirect call can fire). -/
@[expose] def lkSfBotCodeSpec : CodeSpecEnv :=
  fun _ _ _ _ _ _ _ => False

/-- Singleton code-spec binding `ro.codeAddr sym` at exact signature `(as0, bs0)` to `S`. -/
@[expose] def lkSfSingletonCodeSpec (ro : RoState) (sym : Sym) (as0 bs0 : List Ty)
    (S : Spec as0 bs0) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ (ha : as = as0) (hb : bs = bs0),
      ro.codeAddr sym = some p ∧ S (ha ▸ xs) m (hb ▸ Q) X

/-- Union of two indirect-call code-spec environments. -/
@[expose] def lkSfUnionCodeSpec (Ψ₁ Ψ₂ : CodeSpecEnv) : CodeSpecEnv :=
  fun p as bs xs m Q X => Ψ₁ p as bs xs m Q X ∨ Ψ₂ p as bs xs m Q X

/-- Code-spec binding `ro.codeAddr f.name` for every `f ∈ fns` to `Γ f.name f.as f.rs`. -/
@[expose] def lkSfFnsCodeSpec (ro : RoState) (Γ : Env) (fns : List Fn) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ f ∈ fns, ∃ (ha : as = f.as) (hb : bs = f.rs),
      ro.codeAddr f.name = some p ∧ Γ f.name f.as f.rs (ha ▸ xs) m (hb ▸ Q) X

/-- Canonical Mode-V JIT-exec singleton code-spec (`"lk_sf_corevm_exec_cb"`, `Γplain`). -/
@[expose] def lkSfCoreVmCodeSpec (Γplain : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => lkSfSingletonCodeSpec ro "lk_sf_corevm_exec_cb"
    [i64, i64, i64, i64, i64, i64] [i32]
    (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32])

/-- Canonical Layer-1b Mode-V callback singleton code-spec (`"lk_sf_mode_v_cb"`, `Γplain`). -/
@[expose] def lkSfModeVCodeSpec (Γplain : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => lkSfSingletonCodeSpec ro "lk_sf_mode_v_cb"
    [i64, i64, i64, i64] [i64]
    (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64])

/-- Canonical Layer-3a indirect-call code-spec (all 6 `lk_sf_ind_*` callbacks under `Γ`). -/
@[expose] def lkSfIndCodeSpec (Γ : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => lkSfFnsCodeSpec ro (Γ ro) lkSfIndCbFns

/-- Canonical Layer-3b indirect-call code-spec (4 `lk_sf_ad_*` + `lk_sf_ad_add_inductive` +
`lk_sf_corevm_exec_cb` under `Γ`, plus `lk_sf_mode_v_cb` under `Γplain`). -/
@[expose] def lkSfAdCodeSpec (Γplain Γ : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro =>
    lkSfUnionCodeSpec
      (lkSfFnsCodeSpec ro (Γ ro) lkSfAdCbSrc_fns)
      (lkSfUnionCodeSpec
        (lkSfSingletonCodeSpec ro "lk_sf_ad_add_inductive"
          lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs
          (Γ ro "lk_sf_ad_add_inductive"
            lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs))
        (lkSfUnionCodeSpec
          (lkSfSingletonCodeSpec ro "lk_sf_corevm_exec_cb"
            [i64, i64, i64, i64, i64, i64] [i32]
            (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]))
          (lkSfModeVCodeSpec Γplain ro)))

/-- Unconditional `CodeSpecOk` for `⊥` (`lkSfBotCodeSpec`, Plain mode, `0` assumptions). -/
theorem codeSpecOk_lkSfBot {T : Target} {h : T.mach.Host} {ro : RoState} {bound nX : Nat} :
    T.CodeSpecOk h ro lkSfBotCodeSpec bound nX :=
  fun _ _ _ _ _ _ _ hF => False.elim hF

/-- Constructive `CodeSpecOk` for a singleton symbol contract from `CodeAddrOk` + `FnSpecRo`. -/
theorem codeSpecOk_lkSfSingleton {T : Target} {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as0 bs0 : List Ty} {S : Spec as0 bs0} {bound nX : Nat}
    (hca : T.CodeAddrOk h ro) (hf : T.FnSpecRo h ro sym S bound nX) :
    T.CodeSpecOk h ro (lkSfSingletonCodeSpec ro sym as0 bs0 S) bound nX := by
  intro p as bs xs m Q X ⟨ha, hb, haddr, hS⟩ s ra R
  subst ha; subst hb
  have hpc : T.mach.ofBits p = T.mach.labelAddr h sym := by
    rw [← hca sym p haddr, T.mach.ofBits_addrBits (T.mach.addrValid_labelAddr h sym)]
  rw [hpc]
  exact hf xs m Q X hS s ra R

/-- Constructive `CodeSpecOk` for the union of two code-spec environments. -/
theorem codeSpecOk_lkSfUnion {T : Target} {h : T.mach.Host} {ro : RoState}
    {Ψ₁ Ψ₂ : CodeSpecEnv} {bound nX : Nat}
    (h1 : T.CodeSpecOk h ro Ψ₁ bound nX) (h2 : T.CodeSpecOk h ro Ψ₂ bound nX) :
    T.CodeSpecOk h ro (lkSfUnionCodeSpec Ψ₁ Ψ₂) bound nX := by
  intro p as bs xs m Q X hsp s ra R
  rcases hsp with hsp1 | hsp2
  · exact h1 p as bs xs m Q X hsp1 s ra R
  · exact h2 p as bs xs m Q X hsp2 s ra R

/-- Constructive `CodeSpecOk` for a list of internal callback functions. -/
theorem codeSpecOk_lkSfFns {T : Target} {h : T.mach.Host} {ro : RoState} {Γ : Env}
    {fns : List Fn} {bound nX : Nat}
    (hca : T.CodeAddrOk h ro)
    (hfns : ∀ f ∈ fns, T.FnSpecRo h ro f.name (Γ f.name f.as f.rs) bound nX) :
    T.CodeSpecOk h ro (lkSfFnsCodeSpec ro Γ fns) bound nX := by
  intro p as bs xs m Q X ⟨f, hf, ha, hb, haddr, hΓ⟩ s ra R
  subst ha; subst hb
  have hpc : T.mach.ofBits p = T.mach.labelAddr h f.name := by
    rw [← hca f.name p haddr, T.mach.ofBits_addrBits (T.mach.addrValid_labelAddr h f.name)]
  rw [hpc]
  exact hfns f hf xs m Q X hΓ s ra R

/-- Mechanical discharge of `csMv` (`lkSfCoreVmCodeSpec Γplain`) from `hca` + `hCoreVm`. -/
theorem lkSf_csMv_of_singleton {T : Target} {h : T.mach.Host} {ro : RoState}
    {Γplain : RoState → Env} {indMv : Nat}
    (hca : T.CodeAddrOk h ro)
    (hCoreVm : T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) indMv 0) :
    T.CodeSpecOk h ro (lkSfCoreVmCodeSpec Γplain ro) indMv 0 :=
  codeSpecOk_lkSfSingleton hca hCoreVm

/-- Mechanical discharge of `cs1b` in Plain mode (`⊥`, `0` assumptions). -/
theorem lkSf_cs1b_of_bot {T : Target} {h : T.mach.Host} {ro : RoState} {ind1b : Nat} :
    T.CodeSpecOk h ro lkSfBotCodeSpec ind1b 0 :=
  codeSpecOk_lkSfBot

/-- Mechanical discharge of `cs1b` in Mode-V (`lkSfModeVCodeSpec Γplain`) from `hca` + `hMv`. -/
theorem lkSf_cs1b_of_singleton {T : Target} {h : T.mach.Host} {ro : RoState}
    {Γplain : RoState → Env} {ind1b : Nat}
    (hca : T.CodeAddrOk h ro)
    (hMv : T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind1b 0) :
    T.CodeSpecOk h ro (lkSfModeVCodeSpec Γplain ro) ind1b 0 :=
  codeSpecOk_lkSfSingleton hca hMv

/-- Mechanical discharge of `cs3a` (`lkSfIndCodeSpec Γ`) from `hca` + `hIndCbs`. -/
theorem lkSf_cs3a_of_indCbs {T : Target} {h : T.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {ind3a : Nat}
    (hca : T.CodeAddrOk h ro)
    (hIndCbs : ∀ f ∈ lkSfIndCbFns, T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) ind3a 0) :
    T.CodeSpecOk h ro (lkSfIndCodeSpec Γ ro) ind3a 0 :=
  codeSpecOk_lkSfFns hca hIndCbs

/-- Mechanical discharge of `cs3b` (`lkSfAdCodeSpec Γplain Γ`) from `hca` + Layer-3b callbacks. -/
theorem lkSf_cs3b_of_adCbs {T : Target} {h : T.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {ind3b : Nat}
    (hca : T.CodeAddrOk h ro)
    (hAdCbs : ∀ f ∈ lkSfAdCbSrc_fns, T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) ind3b 0)
    (hAddInd : T.FnSpecRo h ro "lk_sf_ad_add_inductive"
      (Γ ro "lk_sf_ad_add_inductive" lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs) ind3b 0)
    (hCoreVm3b : T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) ind3b 0)
    (hMv3b : T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind3b 0) :
    T.CodeSpecOk h ro (lkSfAdCodeSpec Γplain Γ ro) ind3b 0 :=
  codeSpecOk_lkSfUnion
    (codeSpecOk_lkSfFns hca hAdCbs)
    (codeSpecOk_lkSfUnion
      (codeSpecOk_lkSfSingleton hca hAddInd)
      (codeSpecOk_lkSfUnion
        (codeSpecOk_lkSfSingleton hca hCoreVm3b)
        (codeSpecOk_lkSfSingleton hca hMv3b)))

private theorem sf_bound_mem_of_fn_mem {fs : List Fn} {bs : List (Sym × Nat)}
    (hnames : bs.map Prod.fst = fs.map Fn.name) (hnd : (fs.map Fn.name).Nodup)
    {f : Fn} (hf : f ∈ fs) : (f.name, (lookupFnBound bs f.name).getD 0) ∈ bs := by
  induction fs generalizing bs with
  | nil => cases hf
  | cons g gs ih =>
    cases bs with
    | nil => cases hnames
    | cons b bs' =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      rcases hnames with ⟨hb1, htl⟩
      rcases List.nodup_cons.mp hnd with ⟨hgn, hnd'⟩
      rcases List.mem_cons.mp hf with rfl | hf'
      · cases b; dsimp only at hb1; subst hb1; simp [lookupFnBound]
      · have hne : (b.1 == f.name) = false :=
          beq_false_of_ne (fun heq => hgn (hb1 ▸ heq ▸ List.mem_map_of_mem hf'))
        simp only [lookupFnBound, List.find?_cons, hne]
        exact List.mem_cons_of_mem _ (ih htl hnd' hf')

private theorem sf_fn_eq_of_name_eq :
    ∀ {fs : List Fn}, (fs.map Fn.name).Nodup →
      ∀ {f f' : Fn}, f ∈ fs → f' ∈ fs → f.name = f'.name → f = f'
  | [], _, _, _, hf, _, _ => nomatch hf
  | g :: gs, hnd, f, f', hf, hf', hnm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hfR <;> rcases List.mem_cons.mp hf' with rfl | hf'R
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hf'R) hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hfR) hnd.1
    · exact sf_fn_eq_of_name_eq hnd.2 hfR hf'R hnm

private theorem sf_compileDirect_bounds_names {ctx : CompileCtx} {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {fs : List Fn} {hs : List I.Hints} {ext₀ : List (SigEntry × Nat)}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleGenDirectAux ctx I raBytes ext₀ exits nX fs hs = .ok (code, bounds) →
      bounds.map Prod.fst = fs.map Fn.name
  | [], [], _, _, _, hcm => by dsimp only [compileModuleGenDirectAux] at hcm; cases hcm; rfl
  | [], _ :: _, _, _, _, hcm | _ :: _, [], _, _, _, hcm => by
      dsimp only [compileModuleGenDirectAux] at hcm; cases hcm
  | f :: fs, h :: hs, ext₀, _, _, hcm => by
      dsimp only [compileModuleGenDirectAux] at hcm
      split at hcm; · cases hcm
      split at hcm; · cases hcm
      split at hcm
      · cases hl : Rega.lowerFn I h f.ext f f.tables with
        | error _ => simp [hl] at hcm
        | ok c =>
          cases hchk : checkAndBoundExtGen I raBytes exits nX ctx.indBudget ext₀ h f.ext f.tables
            with
          | none => simp [hl, hchk] at hcm
          | some b =>
            simp only [hl, hchk] at hcm
            cases hrest : compileModuleGenDirectAux ctx I raBytes ((f.sig, b) :: ext₀) exits nX
                fs hs with
            | error _ => simp [hrest] at hcm
            | ok res =>
              rcases res with ⟨cs, bs⟩
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm
              rcases hcm with ⟨rfl, rfl⟩
              simp only [List.map_cons, sf_compileDirect_bounds_names hrest]
      · cases hcm

theorem compileModuleGenDirectAux_append_split {ctx : CompileCtx} {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {xs ys : List Fn} {hs : List I.Hints} {ext₀ : List (SigEntry × Nat)}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleGenDirectAux ctx I raBytes ext₀ exits nX (xs ++ ys) hs = .ok (code, bounds) →
      ∃ (hxs hys : List I.Hints) (cxs cys : List I.Directive)
        (bxs bys : List (Sym × Nat)),
        hs = hxs ++ hys ∧
        code = cxs ++ cys ∧
        bounds = bxs ++ bys ∧
        compileModuleGenDirectAux ctx I raBytes ext₀ exits nX xs hxs = .ok (cxs, bxs) ∧
        compileModuleGenDirectAux ctx I raBytes
          ((xs.zipWith (fun f p => (f.sig, p.2)) bxs).reverse ++ ext₀) exits nX ys hys =
            .ok (cys, bys)
  | [], ys, hs, ext₀, code, bounds, hcm =>
      ⟨[], hs, [], code, [], bounds, rfl, rfl, rfl, rfl, hcm⟩
  | f :: xs', ys, [], _, _, _, hcm => by
      dsimp only [List.cons_append, compileModuleGenDirectAux] at hcm; cases hcm
  | f :: xs', ys, h :: hs', ext₀, code, bounds, hcm => by
      dsimp only [List.cons_append, compileModuleGenDirectAux] at hcm
      split at hcm; · cases hcm
      rename_i hci
      split at hcm; · cases hcm
      rename_i htbl
      cases htin : checkTablesIn f.tables ctx.tables with
      | false => simp [htin] at hcm
      | true =>
        simp only [htin, ↓reduceIte] at hcm
        cases hl : Rega.lowerFn I h f.ext f f.tables with
        | error _ => simp [hl] at hcm
        | ok c =>
          cases hchk : checkAndBoundExtGen I raBytes exits nX ctx.indBudget ext₀ h f.ext f.tables
            with
          | none => simp [hl, hchk] at hcm
          | some b =>
            simp only [hl, hchk] at hcm
            cases hrest : compileModuleGenDirectAux ctx I raBytes ((f.sig, b) :: ext₀) exits nX
                (xs' ++ ys) hs' with
            | error _ => simp [hrest] at hcm
            | ok res =>
              rcases res with ⟨cs, bs⟩
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm
              rcases hcm with ⟨rfl, rfl⟩
              obtain ⟨hxs', hys, cxs', cys, bxs', bys, rfl, rfl, rfl, hpre, hpost⟩ :=
                compileModuleGenDirectAux_append_split hrest
              refine ⟨h :: hxs', hys, I.postPair c ++ cxs', cys, (f.name, b) :: bxs', bys,
                rfl, (List.append_assoc _ _ _).symm, rfl, ?_, ?_⟩
              · dsimp only [compileModuleGenDirectAux]
                simp only [hci, htbl, htin, Bool.false_eq_true, ↓reduceIte, hl, hchk, hpre]
              · simpa [List.zipWith_cons_cons, List.reverse_cons, List.append_assoc] using hpost

/-- Lift `DirectCertGen` from per-function `wpRoInd` obligations without requiring global
`CodeSpec.Conforms` (enabling tight singleton and `⊥` code-spec environments). -/
theorem directCertGen_fnSpecGen_of_fnsOk {T : Target} [PostPairOkGen T]
    {ctx : CompileCtx} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {maxBound : Nat}
    (cert : DirectCertGen T ctx mod ext₀ [] 0 maxBound)
    {host : T.mach.Host} {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {k₀ : Nat}
    (hndFns : (mod.fns.map Fn.name).Nodup)
    (hfnsOk : ∀ g ∈ mod.fns, g.Wf ∧
      ∀ xs m P E, Γ g.name g.as g.rs xs m P E → Func.wpRoInd ro Γ Ψ g.body xs m P E)
    (hc : cert.code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx.caps.allowCallInd = true → T.CodeSpecOk host ro Ψ ctx.indBudget 0)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ f.name f.as f.rs) (cert.bound f.name) 0 := by
  have hfnCode_inf : cert.fnCode.IsInfixAt (T.mach.prog host) k₀ := by
    dsimp only [DirectCertGen.code, CompiledGen.code] at hc
    cases hts : ctx.tables with
    | nil => rw [hts] at hc; exact hc
    | cons _ _ => rw [hts] at hc; exact (List.IsInfixAt.append hc).1
  have hdir : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes ext₀ [] 0 mod.fns
      (cert.chunks.flatMap (·.hints)) = .ok (cert.fnCode, cert.bounds) := by
    rw [cert.fns_eq]; exact cert.compiled.direct_eq
  have hpMem : (f.name, cert.bound f.name) ∈ cert.bounds :=
    sf_bound_mem_of_fn_mem cert.bounds_names hndFns hf
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compileGenDirectAux_sound ctx host ro Γ Ψ [] 0 (fun _ hx => nomatch hx) htables hro hca hcs
      hdir hfnCode_inf hu hndFns hfnsOk hext hext_eq hext_disj (f.name, cert.bound f.name) hpMem
  have hfeq : f' = f := sf_fn_eq_of_name_eq hndFns hf' hf hnm.symm
  subst hfeq
  exact ⟨hdef, hspec⟩

private theorem sf_zipWith_mem {xs : List Fn} {bs : List (Sym × Nat)}
    (hnames : bs.map Prod.fst = xs.map Fn.name) {q : SigEntry × Nat}
    (hq : q ∈ xs.zipWith (fun f p => (f.sig, p.2)) bs) :
    ∃ g ∈ xs, q = (g.sig, q.2) ∧ (g.name, q.2) ∈ bs := by
  induction xs generalizing bs with
  | nil => cases hq
  | cons f fs ih =>
    cases bs with
    | nil => cases hnames
    | cons b bs' =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      simp only [List.zipWith_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨f, List.mem_cons_self, rfl, hnames.1 ▸ List.mem_cons_self⟩
      · obtain ⟨g, hg, heq, hbm⟩ := ih hnames.2 hq'
        exact ⟨g, List.mem_cons_of_mem _ hg, heq, List.mem_cons_of_mem _ hbm⟩

private theorem sf_zipWith_map_name {xs : List Fn} {bs : List (Sym × Nat)}
    (hnames : bs.map Prod.fst = xs.map Fn.name) :
    (xs.zipWith (fun f p => (f.sig, p.2)) bs).map (fun q => q.1.1) = xs.map Fn.name := by
  induction xs generalizing bs with
  | nil => rfl
  | cons f fs ih =>
    cases bs with
    | nil => cases hnames
    | cons b bs' =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      simp only [List.zipWith_cons_cons, List.map_cons, ih hnames.2]; rfl

private theorem sf_bound_eq_of_mem_nodup {bs : List (Sym × Nat)} (hnd : (bs.map Prod.fst).Nodup)
    {nm : Sym} {b : Nat} (hm : (nm, b) ∈ bs) : (lookupFnBound bs nm).getD 0 = b := by
  induction bs with
  | nil => cases hm
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp [lookupFnBound]
    · have hne : (p.1 == nm) = false :=
        beq_false_of_ne (fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hm'))
      simp only [lookupFnBound, List.find?_cons, hne]
      exact ih hnd.2 hm'

/-- Prefix/suffix stratified lifter for `DirectCertGen`: compiles prefix `xs` (callback defs with
`Ψ = ⊥`) first, hands every `g ∈ xs`'s proved `FnSpecRo` to `hcsPost` to discharge `CodeSpecOk`
for `Ψ_post`, then compiles suffix `ys` under `Ψ_post` — ZERO circularity! -/
theorem directCertGen_split_fnSpecGen {T : Target} [PostPairOkGen T]
    {ctx : CompileCtx} {mod : Module} {ext₀ : List (SigEntry × Nat)} {maxBound : Nat}
    (cert : DirectCertGen T ctx mod ext₀ [] 0 maxBound)
    {xs ys : List Fn} (hsplit : mod.fns = xs ++ ys)
    {host : T.mach.Host} {ro : RoState} {Γ : Env} {Ψ_post : CodeSpecEnv} {k₀ : Nat}
    (hndFns : (mod.fns.map Fn.name).Nodup)
    (hfnsPre : ∀ g ∈ xs, g.Wf ∧
      ∀ a m P E, Γ g.name g.as g.rs a m P E →
        Func.wpRoInd ro Γ lkSfBotCodeSpec g.body a m P E)
    (hfnsPost : ∀ g ∈ ys, g.Wf ∧
      ∀ a m P E, Γ g.name g.as g.rs a m P E → Func.wpRoInd ro Γ Ψ_post g.body a m P E)
    (hc : cert.code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcsPost : (∀ g ∈ xs, T.FnSpecRo host ro g.name (Γ g.name g.as g.rs) (cert.bound g.name) 0) →
      ctx.caps.allowCallInd = true → T.CodeSpecOk host ro Ψ_post ctx.indBudget 0)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ f.name f.as f.rs) (cert.bound f.name) 0 := by
  have hfnCode_inf : cert.fnCode.IsInfixAt (T.mach.prog host) k₀ := by
    dsimp only [DirectCertGen.code, CompiledGen.code] at hc
    cases hts : ctx.tables with
    | nil => rw [hts] at hc; exact hc
    | cons _ _ => rw [hts] at hc; exact (List.IsInfixAt.append hc).1
  have hdir : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes ext₀ [] 0 (xs ++ ys)
      (cert.chunks.flatMap (·.hints)) = .ok (cert.fnCode, cert.bounds) := by
    rw [← hsplit, cert.fns_eq]; exact cert.compiled.direct_eq
  obtain ⟨hxs, hys, cxs, cys, bxs, bys, _, hcEq, hbEq, hdirPre, hdirPost⟩ :=
    compileModuleGenDirectAux_append_split hdir
  have hnamesPre : bxs.map Prod.fst = xs.map Fn.name := sf_compileDirect_bounds_names hdirPre
  have hnamesPost : bys.map Prod.fst = ys.map Fn.name := sf_compileDirect_bounds_names hdirPost
  have hndSplit : (xs.map Fn.name ++ ys.map Fn.name).Nodup := by
    simpa [hsplit, List.map_append] using hndFns
  obtain ⟨hndXs, hndYs, hdisjXY⟩ := List.nodup_append.mp hndSplit
  have hndBnds : (cert.bounds.map Prod.fst).Nodup := by
    rw [cert.bounds_names]; exact hndFns
  have hcInfSplit : (cxs ++ cys).IsInfixAt (T.mach.prog host) k₀ := hcEq ▸ hfnCode_inf
  obtain ⟨hcxs_inf, hcys_inf⟩ := List.IsInfixAt.append hcInfSplit
  have hext_disj_xs : ∀ p ∈ ext₀, p.1.1 ∉ xs.map Fn.name := fun p hp hm =>
    hext_disj p hp (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hm)
  have hPreAll := compileGenDirectAux_sound ctx host ro Γ lkSfBotCodeSpec [] 0
    (fun _ hx => nomatch hx) htables hro hca (fun _ => codeSpecOk_lkSfBot)
    hdirPre hcxs_inf hu hndXs hfnsPre hext hext_eq hext_disj_xs
  have hPreOfMem : ∀ {g : Fn} {b : Nat}, g ∈ xs → (g.name, b) ∈ bxs →
      T.Defined host g.name ∧
      T.FnSpecRo host ro g.name (Γ g.name g.as g.rs) b 0 := by
    intro g b hg hbm
    obtain ⟨g', hg', hnm, hdef, hsp⟩ := hPreAll (g.name, b) hbm
    have hge : g' = g := sf_fn_eq_of_name_eq hndXs hg' hg hnm.symm
    subst hge; exact ⟨hdef, hsp⟩
  have hPreCert : ∀ g ∈ xs, T.Defined host g.name ∧
      T.FnSpecRo host ro g.name (Γ g.name g.as g.rs) (cert.bound g.name) 0 := by
    intro g hg
    have hmPre : (g.name, (lookupFnBound bxs g.name).getD 0) ∈ bxs :=
      sf_bound_mem_of_fn_mem hnamesPre hndXs hg
    have hbeq : cert.bound g.name = (lookupFnBound bxs g.name).getD 0 := by
      have hmFull : (g.name, (lookupFnBound bxs g.name).getD 0) ∈ cert.bounds := by
        rw [hbEq]; exact List.mem_append_left _ hmPre
      exact sf_bound_eq_of_mem_nodup hndBnds hmFull
    rw [hbeq]; exact hPreOfMem hg hmPre
  let extMid := (xs.zipWith (fun g p => (g.sig, p.2)) bxs).reverse ++ ext₀
  have hextPost : ∀ p ∈ extMid, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hpZip | hp0
    · obtain ⟨g, hg, hq, hbm⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hpZip)
      have hp1 : p.1 = g.sig := congrArg Prod.fst hq
      have h1 : p.1.1 = g.name := congrArg Prod.fst hp1
      have h2 : p.1.2.1 = g.as := congrArg (fun s => s.2.1) hp1
      have h3 : p.1.2.2 = g.rs := congrArg (fun s => s.2.2) hp1
      rw [h1, h2, h3]; exact (hPreOfMem hg hbm).2
    · exact hext p hp0
  have hextPost_eq : ∀ p ∈ extMid, ∀ q ∈ extMid, p.1.1 = q.1.1 → p.2 = q.2 := by
    intro p hp q hq hnm
    rcases List.mem_append.mp hp with hpZ | hp0 <;> rcases List.mem_append.mp hq with hqZ | hq0
    · obtain ⟨gp, hgp, hqp, hbp⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hpZ)
      obtain ⟨gq, hgq, hqq, hbq⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hqZ)
      have hgnm : gp.name = gq.name := by
        have h1 : p.1.1 = gp.name := congrArg (fun x => x.1.1) hqp
        have h2 : q.1.1 = gq.name := congrArg (fun x => x.1.1) hqq
        exact h1.symm.trans (hnm.trans h2)
      have hndBxs : (bxs.map Prod.fst).Nodup := by rw [hnamesPre]; exact hndXs
      have hp2 := sf_bound_eq_of_mem_nodup hndBxs hbp
      have hq2 := sf_bound_eq_of_mem_nodup hndBxs (hgnm ▸ hbq)
      exact hp2.symm.trans hq2
    · obtain ⟨gp, hgp, hqp, _⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hpZ)
      have h1 : p.1.1 = gp.name := congrArg (fun x => x.1.1) hqp
      exact absurd (hnm ▸ h1 ▸ List.mem_map_of_mem hgp) (hext_disj_xs q hq0)
    · obtain ⟨gq, hgq, hqq, _⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hqZ)
      have h2 : q.1.1 = gq.name := congrArg (fun x => x.1.1) hqq
      exact absurd (hnm.symm ▸ h2 ▸ List.mem_map_of_mem hgq) (hext_disj_xs p hp0)
    · exact hext_eq p hp0 q hq0 hnm
  have hextPost_disj : ∀ p ∈ extMid, p.1.1 ∉ ys.map Fn.name := by
    intro p hp hmem
    rcases List.mem_append.mp hp with hpZ | hp0
    · obtain ⟨gp, hgp, hqp, _⟩ := sf_zipWith_mem hnamesPre (List.mem_reverse.mp hpZ)
      have h1 : p.1.1 = gp.name := congrArg (fun x => x.1.1) hqp
      exact hdisjXY gp.name (List.mem_map_of_mem hgp) p.1.1 hmem h1.symm
    · exact hext_disj p hp0 (by rw [hsplit, List.map_append]; exact List.mem_append_right _ hmem)
  have hPostAll := compileGenDirectAux_sound ctx host ro Γ Ψ_post [] 0
    (fun _ hx => nomatch hx) htables hro hca (hcsPost (fun g hg => (hPreCert g hg).2))
    hdirPost hcys_inf hu hndYs hfnsPost hextPost hextPost_eq hextPost_disj
  have hfSplit : f ∈ xs ++ ys := hsplit ▸ hf
  rcases List.mem_append.mp hfSplit with hfX | hfY
  · exact hPreCert f hfX
  · have hmPost : (f.name, (lookupFnBound bys f.name).getD 0) ∈ bys :=
      sf_bound_mem_of_fn_mem hnamesPost hndYs hfY
    have hbeq : cert.bound f.name = (lookupFnBound bys f.name).getD 0 := by
      have hmFull : (f.name, (lookupFnBound bys f.name).getD 0) ∈ cert.bounds := by
        rw [hbEq]; exact List.mem_append_right _ hmPost
      exact sf_bound_eq_of_mem_nodup hndBnds hmFull
    obtain ⟨f', hf', hnm, hdef, hsp⟩ := hPostAll (f.name, (lookupFnBound bys f.name).getD 0) hmPost
    have hfe : f' = f := sf_fn_eq_of_name_eq hndYs hf' hfY hnm.symm
    subst hfe; rw [hbeq]; exact ⟨hdef, hsp⟩

/-! ## 3. Master Arch-Free 2-Pass Non-Reentrant 5-Stage `RealizationRoAt` Lifter -/

/-- Pure semantic WP plug-in bundle for the 2-pass non-reentrant dual-budget 5-stage `SingleFile`
kernel (`<= std3`):
- **Pass 1 (`Γplain`, `hooks == NULL`)**: L1 (`⊥`) -> L1bPlain (`⊥`) -> L2Plain -> SyncPlain (`⊥`)
  -> ModeV (`Ψmv`, non-reentrant `lk_sf_mode_v_cb ≤ 8192`).
- **Pass 2 (`Γ`, `hooks` may point to `lk_sf_mode_v_cb`)**: L1 (`⊥`) -> L1b (`Ψ1b`) -> L2 ->
  L3a (`lkSfIndHelperSrc_fns` with `⊥`, then rest with `Ψ3a`) -> L3b (`lkSfAdCbSrc_fns` with `⊥`,
  then rest with `Ψ3b`), with ZERO unsatisfiable `CodeSpec.Conforms` and ZERO circularity! -/
structure LkSf5StageWpHyp (L1Mod L2PlainMod L2Mod : Module)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (semL2Plain semL2 : Env → Env) : Prop where
  hnoexPlain : ∀ ro g as bs xs m P E E',
    Γplain ro g as bs xs m P E → Γplain ro g as bs xs m P E'
  hnoex : ∀ ro g as bs xs m P E E', Γ ro g as bs xs m P E → Γ ro g as bs xs m P E'
  hL1Plain : ∀ ro, RoConformsAt L1Mod ro → ∀ f ∈ L1Mod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hL1bPlain : ∀ ro, RoConformsAt lkSfAccHookMod ro → ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hL2PlainRef : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ L2PlainMod.fns,
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      semL2Plain (Γplain ro) f.name f.as f.rs xs m P E
  hSyncPlain : ∀ ro, RoConformsAt lkSfSyncMod ro → ∀ f ∈ lkSfSyncMod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E
  hModeV : ∀ ro, RoConformsAt lkSfModeVMod ro → ∀ f ∈ lkSfModeVMod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) (Ψmv ro) f.body xs m P E
  hL1 : ∀ ro, RoConformsAt L1Mod ro → ∀ f ∈ L1Mod.fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL1b : ∀ ro, RoConformsAt lkSfAccHookMod ro → ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) (Ψ1b ro) f.body xs m P E
  hL2Ref : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ L2Mod.fns,
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E → semL2 (Γ ro) f.name f.as f.rs xs m P E
  hL3aPre : ∀ ro, RoConformsAt lkSfIndLayerMod ro → ∀ f ∈ lkSfIndHelperSrc_fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL3aPost : ∀ ro, RoConformsAt lkSfIndLayerMod ro →
    ∀ f ∈ lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3a ro) f.body xs m P E
  hL3bPre : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ lkSfAdCbSrc_fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E
  hL3bPost : ∀ ro, RoConformsAt lkSfAdLayerMod ro →
    ∀ f ∈ lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) f.body xs m P E
  hbody : ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
    (⟨fn, as, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns →
    ∀ ro, RoConformsAt lkSfAdLayerMod ro →
      ∀ xs m Q,
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) body xs m Q (fun _ _ _ _ => False) →
        Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)

/-- Stratified per-layer indirect-call `CodeSpecOk` plug-in on the assembled host family `hostOf`:
every layer receives the ALREADY-PROVED `FnSpecRo` witnesses of its indirect-call targets from
earlier stages/passes (ZERO circularity, mechanically discharged by `lkSf_codeSpecOk_plain` and
`lkSf_codeSpecOk_modeV` with `0` extra assumptions!). -/
structure LkSf5StageCodeSpecOk (T : Target) (img : RoCodeImage) (hostOf : Int64 → T.mach.Host)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (indMv ind1b ind3a ind3b : Nat) : Prop where
  csMv : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    T.CodeAddrOk h ro →
    T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) indMv 0 →
    T.CodeSpecOk h ro (Ψmv ro) indMv 0
  cs1b : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    T.CodeAddrOk h ro →
    T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind1b 0 →
    T.CodeSpecOk h ro (Ψ1b ro) ind1b 0
  cs3a : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    T.CodeAddrOk h ro →
    (∀ f ∈ lkSfIndCbFns, T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) ind3a 0) →
    T.CodeSpecOk h ro (Ψ3a ro) ind3a 0
  cs3b : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    T.CodeAddrOk h ro →
    (∀ f ∈ lkSfAdCbSrc_fns, T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) ind3b 0) →
    T.FnSpecRo h ro "lk_sf_ad_add_inductive"
      (Γ ro "lk_sf_ad_add_inductive" lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs) ind3b 0 →
    T.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) ind3b 0 →
    T.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) ind3b 0 →
    T.CodeSpecOk h ro (Ψ3b ro) ind3b 0

/-- **Constructive Plain-Mode `LkSf5StageCodeSpecOk` Witness (`<= std3`, `0` extra assumptions!)**:
mechanically discharges `csMv`, `cs1b` (`⊥`), `cs3a`, and `cs3b` directly from `hCoreVm`, `hMv`,
`hIndCbs`, and `hAdCbs`! -/
theorem lkSf_codeSpecOk_plain {T : Target} {img : RoCodeImage} {hostOf : Int64 → T.mach.Host}
    {Γplain Γ : RoState → Env} {indMv ind1b ind3a ind3b : Nat} :
    LkSf5StageCodeSpecOk T img hostOf Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (fun _ => lkSfBotCodeSpec)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      indMv ind1b ind3a ind3b where
  csMv _ _ _ hca hCoreVm := lkSf_csMv_of_singleton hca hCoreVm
  cs1b _ _ _ _ _ := lkSf_cs1b_of_bot
  cs3a _ _ _ hca hIndCbs := lkSf_cs3a_of_indCbs hca hIndCbs
  cs3b _ _ _ hca hAdCbs hAddInd hCoreVm3b hMv3b :=
    lkSf_cs3b_of_adCbs hca hAdCbs hAddInd hCoreVm3b hMv3b

/-- **Constructive Mode-V `LkSf5StageCodeSpecOk` Witness (`<= std3`, `0` extra assumptions!)**:
mechanically discharges `csMv` (`lk_sf_corevm_exec_cb ≤ 1024`), `cs1b` (`lk_sf_mode_v_cb ≤ 8192`),
`cs3a` (6 `lk_sf_ind_* ≤ 19456`), and `cs3b` (all Layer-3b callbacks `≤ 24576`)! -/
theorem lkSf_codeSpecOk_modeV {T : Target} {img : RoCodeImage} {hostOf : Int64 → T.mach.Host}
    {Γplain Γ : RoState → Env} {indMv ind1b ind3a ind3b : Nat} :
    LkSf5StageCodeSpecOk T img hostOf Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (lkSfModeVCodeSpec Γplain)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      indMv ind1b ind3a ind3b where
  csMv _ _ _ hca hCoreVm := lkSf_csMv_of_singleton hca hCoreVm
  cs1b _ _ _ hca hMv := lkSf_cs1b_of_singleton hca hMv
  cs3a _ _ _ hca hIndCbs := lkSf_cs3a_of_indCbs hca hIndCbs
  cs3b _ _ _ hca hAdCbs hAddInd hCoreVm3b hMv3b :=
    lkSf_cs3b_of_adCbs hca hAdCbs hAddInd hCoreVm3b hMv3b

/-- Compiled 2-pass non-reentrant dual-budget 5-stage structural certificate bundle (100%
discharged unconditionally `<= std3` per architecture in `Lk4fSingleFile{X64,Arm64}Emit` on a
SINGLE machine-code stream with ZERO code duplication!). -/
structure LkSf5StageCompiled (N : NativeMachine) (L2Lay : TargetLayout (targetNoPostPair N.abi.T))
    (lt : LegalTarget) (hcl : Rega.LabelClean (targetNoPostPair N.abi.T).toIsa)
    (L1Mod L2PlainMod L2Mod : Module)
    (ctx1 ctx1bPlain ctxSyncPlain ctxModeV ctx1b ctx3a ctx3b : CompileCtx)
    (ext1b ext2Plain extSyncPlain extModeV ext2 ext3a ext3b : List (SigEntry × Nat))
    (extSigs2 : List SigEntry)
    (b1 b1bPlain b2Plain bSyncPlain bModeV b1b b2 b3a b3b : Nat)
    (indMv ind1b ind3a ind3b : Nat) where
  hL1Ro : L1Mod.rodata = []
  hL1Nodup : (L1Mod.fns.map Fn.name).Nodup
  hL3aNodup : (lkSfIndLayerMod.fns.map Fn.name).Nodup
  hL3bNodup : (lkSfAdLayerMod.fns.map Fn.name).Nodup
  hCoreVmMem : lk_sf_corevm_exec_cb ∈ L1Mod.fns
  hTbl1 : ctx1.tables = []
  hTbl1bPlain : ctx1bPlain.tables = []
  hTblSyncPlain : ctxSyncPlain.tables = []
  hTblModeV : ctxModeV.tables = []
  hTbl1b : ctx1b.tables = []
  hTbl3a : ctx3a.tables = []
  hTbl3b : ctx3b.tables = []
  hNoInd1 : ctx1.caps.allowCallInd = false
  hNoIndSync : ctxSyncPlain.caps.allowCallInd = false
  hInd1bPlain : ctx1bPlain.indBudget = 0
  hIndMv : ctxModeV.indBudget = indMv
  hInd1b : ctx1b.indBudget = ind1b
  hInd3a : ctx3a.indBudget = ind3a
  hInd3b : ctx3b.indBudget = ind3b
  hb1 : b1 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb1bPlain : b1bPlain + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb2Plain : b2Plain + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hbSyncPlain : bSyncPlain + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hbModeV : bModeV + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb1b : b1b + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb2 : b2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb3a : b3a + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hindMvFit : indMv + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hind1bFit : ind1b + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hind3aFit : ind3a + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hind3bFit : ind3b + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hb1Le3b : b1 ≤ ind3b
  hind1bLe3b : ind1b ≤ ind3b
  hb3aLe3b : b3a ≤ ind3b
  hb3bMax : b3b ≤ maxNativeStack
  certL1 : DirectCertGen (targetNoPostPair N.abi.T) ctx1 L1Mod [] [] 0 b1
  certL1bPlain : DirectCertGen (targetNoPostPair N.abi.T) ctx1bPlain lkSfAccHookMod ext1b [] 0
    b1bPlain
  certL2Plain : LinkedCertSccTables (targetNoPostPair N.abi.T) L2Lay lt hcl L2PlainMod []
    ext2Plain [] 0 b2Plain extSigs2
  certSyncPlain : DirectCertGen (targetNoPostPair N.abi.T) ctxSyncPlain lkSfSyncMod extSyncPlain
    [] 0 bSyncPlain
  certModeV : DirectCertGen (targetNoPostPair N.abi.T) ctxModeV lkSfModeVMod extModeV [] 0 bModeV
  certL1b : DirectCertGen (targetNoPostPair N.abi.T) ctx1b lkSfAccHookMod ext1b [] 0 b1b
  certL2 : LinkedCertSccTables (targetNoPostPair N.abi.T) L2Lay lt hcl L2Mod [] ext2 [] 0 b2
    extSigs2
  certL3a : DirectCertGen (targetNoPostPair N.abi.T) ctx3a lkSfIndLayerMod ext3a [] 0 b3a
  certL3b : DirectCertGen (targetNoPostPair N.abi.T) ctx3b lkSfAdLayerMod ext3b [] 0 b3b
  hCode1bPlain : certL1bPlain.code = certL1b.code
  hCode2Plain : certL2Plain.code = certL2.code
  hSyncSub : ∃ pre suf, certL3a.code = pre ++ certSyncPlain.code ++ suf
  hModeVSub : ∃ pre suf, certL3b.code = pre ++ certModeV.code ++ suf
  hCoreVmBound : certL1.bound "lk_sf_corevm_exec_cb" ≤ indMv
  hModeVBound : certModeV.bound "lk_sf_mode_v_cb" ≤ ind1b
  hIndCbBounds : ∀ f ∈ lkSfIndCbFns, certL3a.bound f.name ≤ ind3a
  hAdCbBounds : ∀ f ∈ lkSfAdCbSrc_fns, certL3b.bound f.name ≤ ind3b
  hL2PlainWf : ∀ f ∈ L2PlainMod.fns, f.Wf
  hL2PlainLeg : ∀ f ∈ L2PlainMod.fns, lt.legalSig f.as = f.as ∧ lt.legalSig f.rs = f.rs
  hL2PlainDisjExt : ∀ nm ∈ L2PlainMod.fns.map Fn.name, nm ∉ extSigs2.map Prod.fst
  hL2Wf : ∀ f ∈ L2Mod.fns, f.Wf
  hL2Leg : ∀ f ∈ L2Mod.fns, lt.legalSig f.as = f.as ∧ lt.legalSig f.rs = f.rs
  hExtSigs2Nodup : (extSigs2.map Prod.fst).Nodup
  hL2DisjExt : ∀ nm ∈ L2Mod.fns.map Fn.name, nm ∉ extSigs2.map Prod.fst
  hExt1bMem : ∀ p ∈ ext1b, (∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2) ∧
    b1 ≤ p.2 ∧ p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExt1bEq : ∀ p ∈ ext1b, ∀ q ∈ ext1b, p.1.1 = q.1.1 → p.2 = q.2
  hExt1bDisj : ∀ p ∈ ext1b, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name
  hExt2PlainMem : ∀ p ∈ ext2Plain,
    ((∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1bPlain ≤ p.2)) ∧
    lt.legalSig p.1.2.1 = p.1.2.1 ∧ lt.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ extSigs2, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExt2PlainEq : ∀ p ∈ ext2Plain, ∀ q ∈ ext2Plain, p.1.1 = q.1.1 → p.2 = q.2
  hExtSyncMem : ∀ p ∈ extSyncPlain,
    (∃ f ∈ L2PlainMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b2Plain ≤ p.2) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExtSyncEq : ∀ p ∈ extSyncPlain, ∀ q ∈ extSyncPlain, p.1.1 = q.1.1 → p.2 = q.2
  hExtSyncDisj : ∀ p ∈ extSyncPlain, p.1.1 ∉ lkSfSyncMod.fns.map Fn.name
  hExtModeVMem : ∀ p ∈ extModeV,
    ((∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1bPlain ≤ p.2) ∨
     (∃ f ∈ L2PlainMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b2Plain ≤ p.2) ∨
     (∃ f ∈ lkSfSyncMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bSyncPlain ≤ p.2)) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExtModeVEq : ∀ p ∈ extModeV, ∀ q ∈ extModeV, p.1.1 = q.1.1 → p.2 = q.2
  hExtModeVDisj : ∀ p ∈ extModeV, p.1.1 ∉ lkSfModeVMod.fns.map Fn.name
  hExt2Mem : ∀ p ∈ ext2,
    ((∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2)) ∧
    lt.legalSig p.1.2.1 = p.1.2.1 ∧ lt.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ extSigs2, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExt2Eq : ∀ p ∈ ext2, ∀ q ∈ ext2, p.1.1 = q.1.1 → p.2 = q.2
  hExt3aMem : ∀ p ∈ ext3a,
    ((∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2) ∨
     (∃ f ∈ L2Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b2 ≤ p.2)) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExt3aEq : ∀ p ∈ ext3a, ∀ q ∈ ext3a, p.1.1 = q.1.1 → p.2 = q.2
  hExt3aDisj : ∀ p ∈ ext3a, p.1.1 ∉ lkSfIndLayerMod.fns.map Fn.name
  hExt3bMem : ∀ p ∈ ext3b,
    ((∃ f ∈ L1Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2) ∨
     (∃ f ∈ L2Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b2 ≤ p.2) ∨
     (∃ f ∈ lkSfIndLayerMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b3a ≤ p.2)) ∧
    p.2 + N.abi.T.frame.raBytes ≤ 2 ^ 64
  hExt3bEq : ∀ p ∈ ext3b, ∀ q ∈ ext3b, p.1.1 = q.1.1 → p.2 = q.2
  hExt3bDisj : ∀ p ∈ ext3b, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name

/-- Pass 1 (`Plain`, `hooks == NULL`): proves `hMv : FnSpecRo h ro "lk_sf_mode_v_cb" ... ind1b 0`
on the SAME `RoCodeImage` before Pass 2 (`certL1b` -> `certL2` -> `certL3a` -> `certL3b`)! -/
private theorem lkSf_pass1_modeV_fnSpec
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
    (hwp : LkSf5StageWpHyp L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => dag.certL2Plain.sem Γ₀) (fun Γ₀ => dag.certL2.sem Γ₀))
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
      (directCertGen_fnSpecGen_of_fnsOk dag.certL1 dag.hL1Nodup (hwp.hL1Plain ro hconf1)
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
      (hwp.hL1bPlain ro hconf1b) hinf1bPlain hlblUniq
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
        hwp.hL2PlainRef ro hconfAd f hf xs m Q _ (hwp.hnoexPlain ro _ _ _ _ _ _ _ _ hΓ)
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
      (hwp.hSyncPlain ro hconfSync) hinfSync hlblUniq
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
    (hwp.hModeV ro hconfMv) hinfMv hlblUniq
    (dag.hTblModeV ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
    hroOk hcaOk (fun _ => hcsMv')
    hMvExt dag.hExtModeVEq dag.hExtModeVDisj lk_sf_mode_v_cb_mem_modeVMod).2
  exact (targetNoPostPair_fnSpecRo_iff.mp hmvRaw).mono_bound dag.hModeVBound dag.hind1bFit

/-- **Master Arch-Free 2-Pass Non-Reentrant Dual-Budget 5-Stage `RealizationRoAt` Theorem
(`<= std3`):** composes Pass 1 (`Plain`, `hooks == NULL` -> `hMv ≤ 8192`) and Pass 2 (`Mode-V`:
`L1` -> `L1b` -> `L2` Tarjan SCC -> `L3a` -> `L3b`) on the SAME assembled `RoCodeImage` host
family (`x64RoHostOfBuild` / `arm64RoHostOfBuild`) directly onto REAL `Amd64.Native.byteSemRoRel`
or `Arm64.Native.byteSemRoRel` (`0` mock `NativeSem`, `0` duplicated code, `0` circularity!). -/
@[expose] noncomputable def lkSf_realize5Stage_roAt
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
    (hostOf : Int64 → N.abi.T.mach.Host)
    (hbuildOk : RoHostBuildOk N semRo semRoRel exports allCode img hostOf)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHyp L1Mod L2PlainMod L2Mod Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => dag.certL2Plain.sem Γ₀) (fun Γ₀ => dag.certL2.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk N.abi.T img hostOf Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      indMv ind1b ind3a ind3b) :
    RealizationRoAt semRoRel lkSfAdLayerMod Γ Ψ3b where
  image := img
  exports := exports
  lift {fn abi dom post} hfn hspec := by
    letI : PostPairOkGen (targetNoPostPair N.abi.T) := postPairOkGen_noPostPair N.abi.T
    have hok := RoImageOk.of_nxValid hbuildOk.nxValid
    have hconfBase := conformingCallRoRel_of_dom_core N hBaseEq hL (extAddr := fun _ => none)
      (abi := abi) (maxBytes := maxNativeArenaBytes) hok.code_le_ro hok.ro_le_size hok.size_lt
      (hok.entry_ok fn hfn) (Nat.le_refl _)
    have hconfEx : HostConfExRoRel N img (fun _ => none) fn abi dom maxNativeStack :=
      fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
    obtain ⟨body, hmemFn, hsw, _, hbodySpec⟩ := hspec
    refine hbuildOk.lift_roRel (bound := dag.certL3b.bound fn) (nX := 0)
      (Nat.le_trans (dag.certL3b.bound_le_max fn) dag.hb3bMax) hsw hconfEx
      fun baseAddr halign hfit => ?_
    obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
    let h := hostOf baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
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
      lkSf_pass1_modeV_fnSpec dag hwp hmemEmpty hlblUniq hroOk hcaOk
        hinf1 hinf1b hinf2 hinf3a hinf3b (hcs.csMv baseAddr halign hfit)
    have hL1Spec : ∀ f ∈ L1Mod.fns,
        N.abi.T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) b1 0 := fun f hf => by
      have h1 := (directCertGen_fnSpecGen_of_fnsOk dag.certL1 dag.hL1Nodup (hwp.hL1 ro hconf1)
        hinf1 hlblUniq (dag.hTbl1 ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
        hroOk hcaOk (fun hci => by rw [dag.hNoInd1] at hci; cases hci)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
      exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (dag.certL1.bound_le_max f.name)
        dag.hb1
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
        (hwp.hL1b ro hconf1b) hinf1b hlblUniq
        (dag.hTbl1b ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h)
        hroOk hcaOk (fun _ => hcs1b') hL1bExt dag.hExt1bEq dag.hExt1bDisj hf).2
      exact (targetNoPostPair_fnSpecRo_iff.mp h1b).mono_bound (dag.certL1b.bound_le_max f.name)
        dag.hb1b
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
          hwp.hL2Ref ro hconfAd f hf xs m Q _ (hwp.hnoex ro _ _ _ _ _ _ _ _ hΓ)
      exact (Target.FnSpecRo.of_fnSpec N.abi.T h2Γ).mono_bound (dag.certL2.bound_le_max f.name)
        dag.hb2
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
        (hwp.hL3aPre ro hconf3a) (hwp.hL3aPost ro hconf3a) hinf3a hlblUniq
        (dag.hTbl3a ▸ Target.TablesOk_nil (targetNoPostPair N.abi.T) h) hroOk hcaOk
        (fun hPre _ => by
          rw [dag.hInd3a]
          refine targetNoPostPair_codeSpecOk_iff.mpr (hcs.cs3a baseAddr halign hfit hcaOk
            fun g hg => (targetNoPostPair_fnSpecRo_iff.mp
              (hPre g (lkSfIndCbFns_sub_helpers g hg))).mono_bound
              (dag.hIndCbBounds g hg) dag.hind3aFit))
        hL3aExt dag.hExt3aEq dag.hExt3aDisj hf).2
      exact (targetNoPostPair_fnSpecRo_iff.mp h3a).mono_bound (dag.certL3a.bound_le_max f.name)
        dag.hb3a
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
      (hwp.hL3bPre ro hconfAd) (hwp.hL3bPost ro hconfAd) hinf3b hlblUniq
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
      hwp.hbody hmemFn ro hconfAd _ m _
        (hbodySpec ro hconfAd ins hdom inB scrB hin hscr hnwi hnws m hm hdisj)⟩

/-- Lift a `RealizationRoAt sem lkSfAdLayerMod Γ Ψ` to `LkSingleFileNativeCertRoAt sem` for any
`LkSingleFileWpCertBundleRoAt` over `lkSfAdLayerMod` (1-line Wave 4f-final plug-in!). -/
@[expose] noncomputable def lkSf_nativeCertRoAt_of_realize {sem : RoNativeSem}
    (C : LkSingleFileWpCertBundleRoAt)
    (hMod : C.mod = lkSfAdLayerMod)
    (R : RealizationRoAt sem lkSfAdLayerMod C.env C.codeSpec)
    (hexp : C.entry ∈ R.exports) : LkSingleFileNativeCertRoAt sem := by
  rcases C with ⟨mod, env, cs, entry, abi, dom, declsOf, specB8, specStd3⟩
  dsimp only at hMod hexp R
  subst hMod
  exact LkSingleFileNativeCertRoAt.ofRealizationRoAt
    ⟨lkSfAdLayerMod, env, cs, entry, abi, dom, declsOf, specB8, specStd3⟩ R hexp

/-! ## 4. Pure-Lean `LKSF` & `LKMV` Test Vectors for Live Native Host x86-64 Silicon Execution -/

private def pu8 (b : Nat) : List UInt8 := [UInt8.ofNat (b % 256)]

private def pu32 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

private def pu64 (n : Nat) : List UInt8 :=
  pu32 (n % 4294967296) ++ pu32 (n / 4294967296)

private def pstr (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  pu32 bs.length ++ bs

private def pidxList (xs : List Nat) : List UInt8 :=
  pu32 xs.length ++ xs.flatMap pu32

private def natLimbsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else (n % (2 ^ 64)) :: natLimbsAux fuel (n / (2 ^ 64))

private def lksfNoIdx : Nat := 0xFFFFFFFF

private inductive SfNameEnc where
  | anon
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)

private def encName : SfNameEnc → List UInt8
  | .anon => pu8 0
  | .str pre s => pu8 1 ++ pu32 pre ++ pstr s
  | .num pre n => pu8 2 ++ pu32 pre ++ pu64 n

private inductive SfLevelEnc where
  | zero
  | succ (u : Nat)
  | param (ni : Nat)

private def encLevel : SfLevelEnc → List UInt8
  | .zero => pu8 0
  | .succ u => pu8 1 ++ pu32 u
  | .param ni => pu8 4 ++ pu32 ni

private inductive SfExprEnc where
  | bvar (i : Nat)
  | sort (li : Nat)
  | const (ni : Nat) (lvs : List Nat)
  | app (fi ai : Nat)
  | lam (ni ti bi : Nat) (binfo : Nat := 0)
  | forallE (ni ti bi : Nat) (binfo : Nat := 0)
  | litNat (n : Nat)
  | litNatBig (n : Nat)

private def encExpr : SfExprEnc → List UInt8
  | .bvar i => pu8 0 ++ pu64 i
  | .sort li => pu8 3 ++ pu32 li
  | .const ni lvs => pu8 4 ++ pu32 ni ++ pidxList lvs
  | .app fi ai => pu8 5 ++ pu32 fi ++ pu32 ai
  | .lam ni ti bi binfo => pu8 6 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 binfo
  | .forallE ni ti bi binfo => pu8 7 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 binfo
  | .litNat n => pu8 9 ++ pu64 n
  | .litNatBig n =>
    let ls := natLimbsAux 1024 n
    pu8 12 ++ pu32 ls.length ++ ls.flatMap pu64

private inductive SfDeclEnc where
  | axDecl (ni : Nat) (lps : List Nat) (ti : Nat) (isUnsafe : Nat := 0)
  | defnDecl (ni : Nat) (lps : List Nat) (ti vi hk hh safety : Nat)
  | thmDecl (ni : Nat) (lps : List Nat) (ti vi : Nat)
  | inductDecl (lps : List Nat) (nparams isUnsafe : Nat)
      (tys : List (Nat × Nat × List (Nat × Nat)))

private def encCval (ni : Nat) (lps : List Nat) (ti : Nat) : List UInt8 :=
  pu32 ni ++ pidxList lps ++ pu32 ti

private def encDecl : SfDeclEnc → List UInt8
  | .axDecl ni lps ti iu => pu8 0 ++ encCval ni lps ti ++ pu8 iu
  | .defnDecl ni lps ti vi hk hh saf =>
    pu8 1 ++ encCval ni lps ti ++ pu32 vi ++ pu8 hk ++ pu32 hh ++ pu8 saf
  | .thmDecl ni lps ti vi => pu8 2 ++ encCval ni lps ti ++ pu32 vi
  | .inductDecl lps np iu tys =>
    pu8 6 ++ pidxList lps ++ pu64 np ++ pu8 iu ++ pu32 tys.length ++
    tys.flatMap fun (ni, ti, ctors) =>
      pu32 ni ++ pu32 ti ++ pu32 ctors.length ++
      ctors.flatMap fun (cni, cti) => pu32 cni ++ pu32 cti

private structure SfPinDefnEnc where
  ni : Nat
  lps : List Nat
  ti : Nat
  vi : Nat
  hk : Nat
  hh : Nat
  saf : Nat

private def encPinDefn (p : SfPinDefnEnc) : List UInt8 :=
  pu8 1 ++ encCval p.ni p.lps p.ti ++ pu32 p.vi ++ pu8 p.hk ++ pu32 p.hh ++ pu8 p.saf

private structure SfModeVEnc where
  rslWpName : Nat := lksfNoIdx
  evalWpName : Nat := lksfNoIdx
  resOkHead : Nat := lksfNoIdx
  prodMkHead : Nat := lksfNoIdx
  csWithinHead : Nat := lksfNoIdx
  csHead : Nat := lksfNoIdx
  pins : List SfPinDefnEnc := []

private def encLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  pu32 0x46534B4C ++ pu32 names.length ++ pu32 levels.length ++
  pu32 exprs.length ++ pu32 decls.length ++
  names.flatMap encName ++ levels.flatMap encLevel ++
  exprs.flatMap encExpr ++ decls.flatMap encDecl

private def encLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc) : List UInt8 :=
  let payload :=
    pu32 0x564D4B4C ++ pu32 names.length ++ pu32 levels.length ++
    pu32 exprs.length ++ pu32 mv.pins.length ++ pu32 0 ++
    names.flatMap encName ++ levels.flatMap encLevel ++ exprs.flatMap encExpr ++
    pu32 mv.rslWpName ++ pu32 mv.evalWpName ++ pu32 mv.resOkHead ++
    pu32 mv.prodMkHead ++ pu32 mv.csWithinHead ++ pu32 mv.csHead ++
    mv.pins.flatMap encPinDefn
  pu64 (payload.length + 8) ++ payload

/-- Witness 1 stream: valid 7-decl plain `LKSF` stream from empty `LkEnv`. -/
def sfStreamValid7 : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "False", .str 0 "True", .str 2 "intro", .str 0 "Bool", .str 4 "false"
    , .str 4 "true", .str 0 "idBool", .str 0 "b", .str 0 "appIdBool", .str 0 "idProp"
    , .str 0 "P", .str 0 "idProp_true" ]
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 2 [], .const 4 [], .bvar 0, .forallE 8 3 3, .lam 8 3 4
    , .const 7 [], .const 6 [], .app 7 8, .forallE 11 0 0, .lam 11 0 4, .const 10 []
    , .app 12 2, .const 3 [] ]
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 0, [(3, 2)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 3), (6, 3)])], .defnDecl 7 [] 5 6 2 1 1
    , .defnDecl 9 [] 3 9 2 2 1, .defnDecl 10 [] 10 11 2 1 1, .thmDecl 12 [] 13 14 ]
  encLksfStream names levels exprs decls

/-- Negative Attack 1: forged `thm bad_false : False := True.intro`. -/
def sfStreamForgedFalse : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "False", .str 0 "True", .str 2 "intro", .str 0 "bad_false" ]
  let levels : List SfLevelEnc := [.zero]
  let exprs : List SfExprEnc := [.sort 0, .const 2 [], .const 1 [], .const 3 []]
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 0, [])], .inductDecl [] 0 0 [(2, 0, [(3, 1)])], .thmDecl 4 [] 2 3 ]
  encLksfStream names levels exprs decls

/-- Mode-V `evalWpLqb0` `progCopyXor -> (4, sampleOutBuf)` stream variants:
`0` valid Mode-V, `1` `sorryAx`, `2` forged `propext : CallSafe`, `3` forged `propext : False`,
`4` canonical Lean 4.38.0 `propext`. -/
def buildSfModeVEvalStream (mode : Nat) : List UInt8 :=
  let progN := encodeMod0 progCopyXor
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
    , .str 0 "Eq", .str 6 "refl", .str 0 "CallSafe", .str 8 "intro", .str 0 "evalWpLqb0"
    , .str 0 "test_copyxor", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "i", .str 0 "s"
    , .str 0 "h", .str 0 "sorryAx", .str 0 "propext", .str 0 "False", .str 20 "rec"
    , .str 0 "Iff", .str 0 "u", .str 0 "α" ]
  let levels : List SfLevelEnc := [.zero, .succ 0, .param 23]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 1 [], .forallE 12 2 2, .const 4 [], .forallE 13 2 4
    , .forallE 12 2 5, .bvar 0, .bvar 1, .bvar 2, .forallE 13 8 0, .forallE 12 7 10
    , .sort 2, .forallE 24 12 11, .const 6 [2], .app 14 8, .app 15 7, .app 16 7
    , .forallE 12 7 17, .forallE 24 12 18, .forallE 16 2 0, .forallE 15 2 20
    , .forallE 14 2 21, .const 8 [], .app 23 9, .app 24 8, .app 25 7, .forallE 16 2 26
    , .forallE 15 2 27, .forallE 14 2 28, .forallE 17 26 4, .forallE 16 2 30
    , .forallE 15 2 31, .forallE 14 2 32, .const 5 [], .litNat 0, .app 34 35, .app 36 35
    , .lam 17 26 37, .lam 16 2 38, .lam 15 2 39, .lam 14 2 40, .litNatBig progN
    , .litNat sampleInBuf, .litNat 8, .litNat 4, .litNat sampleOutBuf, .const 9 []
    , .app 47 42, .app 48 43, .app 49 44, .const 18 [], .app 51 42, .app 52 43, .app 53 44
    , .const 19 [], .app 55 42, .app 56 43, .app 57 44, .const 20 [], .app 23 42, .app 60 43
    , .app 61 44, .lam 17 59 62, .const 21 [0], .app 64 63, .app 65 55, .forallE 13 0 0
    , .forallE 12 0 67, .const 22 [], .app 69 8, .app 70 7, .const 6 [1], .app 72 0
    , .app 73 9, .app 74 8, .forallE 17 71 75, .forallE 13 0 76 1, .forallE 12 0 77 1
    , .lam 17 78 50, .app 79 55, .const 10 [], .app 81 42, .app 82 43, .app 83 44
    , .app 84 (match mode with | 1 => 54 | 2 => 58 | 3 => 66 | 4 => 80 | _ => 50)
    , .app 34 45, .app 86 46, .app 72 4, .app 88 85, .app 89 87, .const 7 [1]
    , .app 91 4, .app 92 87 ]
  let baseDecls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 6)])]
    , .inductDecl [23] 2 0 [(6, 13, [(7, 19)])]
    , .inductDecl [] 3 0 [(8, 22, [(9, 29)])]
    , .defnDecl 10 [] 33 41 2 1 1 ]
  let extraDecls : List SfDeclEnc := match mode with
    | 1 => [.axDecl 18 [] 29 0]
    | 2 => [.axDecl 19 [] 29 0]
    | 3 => [.inductDecl [] 0 0 [(20, 0, [])], .axDecl 19 [] 59 0]
    | 4 => [.inductDecl [] 2 0 [(22, 68, [])], .axDecl 19 [] 78 0]
    | _ => []
  encLksfStream names levels exprs (baseDecls ++ extraDecls ++ [.thmDecl 11 [] 90 93])

/-- Separate caller-owned trusted `LKMV` (`ins[1]`) Mode-V config/pin buffer. -/
def buildSfTrustedMvEvalBlob (requireRealBody : Bool) : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 0 "Pair", .str 2 "mk", .str 0 "CallSafe"
    , .str 0 "evalWpLqb0", .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "h" ]
  let exprs : List SfExprEnc :=
    [ .const 1 [], .const 2 [], .const 3 [], .const 4 [], .bvar 0, .bvar 1, .bvar 2, .bvar 3
    , .app 3 6, .app 8 5, .app 9 4, .forallE 9 10 1, .forallE 8 0 11, .forallE 7 0 12
    , .forallE 6 0 13, .litNat 0, .app 2 15, .app 16 15, .lam 9 10 17, .lam 8 0 18
    , .lam 7 0 19, .lam 6 0 20, .app 2 7, .app 22 6, .lam 9 10 23, .lam 8 0 24
    , .lam 7 0 25, .lam 6 0 26 ]
  let pin : SfPinDefnEnc :=
    { ni := 5, lps := [], ti := 14, vi := if requireRealBody then 27 else 21
    , hk := 2, hh := 1, saf := 1 }
  encLkmvBlob names [] exprs
    { evalWpName := 5, prodMkHead := 2, csHead := 3, pins := [pin] }

/-- Standalone C11 smoke-test descriptor for live host x86-64 ELF64 execution. -/
structure SfNativeSmokeCase where
  name : String
  stream : List UInt8
  trustedMv? : Option (List UInt8) := none
  expectOk : Bool
  minHits : Nat := 0
  expectZeroHits : Bool := false

/-- Full live native x86-64 ELF64 test matrix (Witness 1 plain, Witness 2 live Mode-V JIT
`progCopyXor -> (4, sampleOutBuf)`, canonical `propext` positive, and all negative soundness
attacks). -/
def sfNativeSmokeCases : List SfNativeSmokeCase :=
  let mvPlumb := buildSfTrustedMvEvalBlob false
  let mvCanon := buildSfTrustedMvEvalBlob true
  [ { name := "w1_plain_valid7", stream := sfStreamValid7,
      expectOk := true, expectZeroHits := true }
  , { name := "w2_modeV_copyXor_live_fire", stream := buildSfModeVEvalStream 0,
      trustedMv? := some mvPlumb, expectOk := true, minHits := 1 }
  , { name := "w2_modeV_canon_propext_ok", stream := buildSfModeVEvalStream 4,
      trustedMv? := some mvPlumb, expectOk := true, minHits := 1 }
  , { name := "neg_modeV_plain_fails", stream := buildSfModeVEvalStream 0,
      expectOk := false, expectZeroHits := true }
  , { name := "neg_forged_false_rejected", stream := sfStreamForgedFalse,
      expectOk := false, expectZeroHits := true }
  , { name := "neg_forged_propext_false_rejected", stream := buildSfModeVEvalStream 3,
      trustedMv? := some mvPlumb, expectOk := false, expectZeroHits := true }
  , { name := "neg_forged_propext_callsafe_rejected", stream := buildSfModeVEvalStream 2,
      trustedMv? := some mvPlumb, expectOk := false, expectZeroHits := true }
  , { name := "neg_fake_evalWp_vs_trusted_pin_rejected", stream := buildSfModeVEvalStream 0,
      trustedMv? := some mvCanon, expectOk := false, expectZeroHits := true }
  , { name := "neg_sorryAx_rejected", stream := buildSfModeVEvalStream 1,
      trustedMv? := some mvPlumb, expectOk := false, expectZeroHits := true } ]

private def cBytesDecl (nm : String) (bs : List UInt8) : String :=
  let elems := String.intercalate "," (bs.map fun b => toString b.toNat)
  s!"static const uint8_t {nm}[{bs.length}] = \{{elems}};\n"

/-- Generate standalone C11 live native x86-64 smoke harness (ZERO `libleanshared.so`, ZERO C++17
shim, ZERO `.olean`) calling compiled `lk_sf_check_arena_native` directly on host x86-64 CPU! -/
def mkSfNativeX64SmokeC : String :=
  let decls := String.join (sfNativeSmokeCases.map fun c =>
    let sArr := cBytesDecl s!"st_{c.name}" c.stream
    let mvArr := match c.trustedMv? with
      | some bs => cBytesDecl s!"mv_{c.name}" bs
      | none => ""
    sArr ++ mvArr)
  let calls := String.join (sfNativeSmokeCases.map fun c =>
    let expOk := if c.expectOk then "1" else "0"
    let expZero := if c.expectZeroHits then "1" else "0"
    let mvExpr := match c.trustedMv? with
      | some _ => s!"(uint64_t)(uintptr_t)mv_{c.name}"
      | none => "0ULL"
    s!"  run_case(\"{c.name}\", st_{c.name}, {c.stream.length}ULL, {mvExpr}, " ++
    s!"{expOk}, {c.minHits}ULL, {expZero});\n")
  "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n\n" ++
  "extern uint64_t lk_sf_check_arena_native(uint64_t slab_ptr, uint64_t slab_len,\n" ++
  "    uint64_t file_ptr, uint64_t file_len, uint64_t trusted_mv_ptr, uint64_t out_hits_ptr);\n" ++
  "static uint64_t g_slab[32768];\n" ++ decls ++ "\n" ++
  "static void run_case(const char *nm, const uint8_t *buf, uint64_t len, uint64_t mv_ptr,\n" ++
  "    int exp_ok, uint64_t min_hits, int exp_zero) {\n" ++
  "  memset(g_slab, 0, sizeof(g_slab));\n" ++
  "  uint64_t hits = 0xDEADBEEFULL;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)g_slab, sizeof(g_slab),\n" ++
  "      (uint64_t)(uintptr_t)buf, len, mv_ptr, (uint64_t)(uintptr_t)&hits);\n" ++
  "  printf(\"CASE %s rc=%llu hits=%llu\\n\", nm, (unsigned long long)rc,\n" ++
  "      (unsigned long long)hits);\n" ++
  "  if (exp_ok && rc != 0ULL) { fprintf(stderr, \"FAIL %s rc=%llu\\n\", nm,\n" ++
  "      (unsigned long long)rc); exit(1); }\n" ++
  "  if (!exp_ok && rc == 0ULL) { fprintf(stderr, \"FAIL %s rc=0\\n\", nm); exit(1); }\n" ++
  "  if (hits < min_hits) { fprintf(stderr, \"FAIL %s hits=%llu\\n\", nm,\n" ++
  "      (unsigned long long)hits); exit(1); }\n" ++
  "  if (exp_zero && hits != 0ULL) { fprintf(stderr, \"FAIL %s hits=%llu!=0\\n\", nm,\n" ++
  "      (unsigned long long)hits); exit(1); }\n" ++
  "}\n\nint main(void) {\n" ++ calls ++
  "  printf(\"LK4F_SF_X64_ELF64_LIVE_SILICON_OK\\n\");\n  return 0;\n}\n"

end

#guard lkSfPublicSyms.all (fun s =>
  lkSfObj1Spec.fnNames.contains s ||
  lkSfObj2Spec.fnNames.contains s ||
  lkSfObj3Spec.fnNames.contains s)
#guard lkSfObj2Spec.externNames.all (fun s => lkSfObj1Spec.fnNames.contains s)
#guard lkSfObj3Spec.externNames.all
  (fun s => lkSfObj1Spec.fnNames.contains s || lkSfObj2Spec.fnNames.contains s)
#guard lkSfObj1Spec.fnNames.length == 605
#guard lkSfObj1SwarSpec.fnNames.length == 606
#guard lkSfObj2Spec.fnNames.length == 136
#guard lkSfObj3Spec.fnNames.length == 158

private theorem lkSfCommon_std3_bundle : True := by
  let _ := @lkSfSync_fns_wf
  let _ := @lkSfModeV_fns_wf
  let _ := @lk_sf_mode_v_cb_mem_modeVMod
  let _ := @lkSfIndCbFns_sub_helpers
  let _ := @lk_sf_ad_add_inductive_mem_indLayer
  let _ := @lk_sf_corevm_exec_cb_mem_rtLive
  let _ := @lk_sf_corevm_exec_cb_mem_rtLiveSwar
  let _ := @lkSfAccHookMod_fns_nodup
  let _ := @lkSfSyncMod_fns_nodup
  let _ := @lkSfModeVMod_fns_nodup
  let _ := @targetNoPostPair_assignSig
  let _ := @targetNoPostPair_fnSpecGen_iff
  let _ := @targetNoPostPair_fnSpecRo_iff
  let _ := @targetNoPostPair_codeSpecOk_iff
  let _ := @fnSpec_of_fnSpecRo_mem_empty
  let _ := @roStateAtWith_mem_empty
  let _ := @roConformsAt_of_rodata_nil
  let _ := @roState_conformsAt_of_rodata_nil
  let _ := @fnSpec_legalEnv_restrict_of_id
  let _ := @mem_of_mem_flatten_sccOrder_sf
  let _ := @list_isInfixAt_of_split.{0}
  let _ := @codeSpecOk_lkSfBot
  let _ := @codeSpecOk_lkSfSingleton
  let _ := @codeSpecOk_lkSfUnion
  let _ := @codeSpecOk_lkSfFns
  let _ := @lkSf_csMv_of_singleton
  let _ := @lkSf_cs1b_of_bot
  let _ := @lkSf_cs1b_of_singleton
  let _ := @lkSf_cs3a_of_indCbs
  let _ := @lkSf_cs3b_of_adCbs
  let _ := @lkSf_codeSpecOk_plain
  let _ := @lkSf_codeSpecOk_modeV
  let _ := @compileModuleGenDirectAux_append_split
  let _ := @directCertGen_fnSpecGen_of_fnsOk
  let _ := @directCertGen_split_fnSpecGen
  let _ := @lkSf_realize5Stage_roAt
  let _ := @lkSf_nativeCertRoAt_of_realize
  trivial

#assert_std3 lkSfCommon_std3_bundle

end LeanQbeTest.T.Lk4fSingleFileCommon
