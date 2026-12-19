/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real Compiled C0 WP & Total No-UB Safety of `lk_sf_ad_add_inductive`
(`SingleFile/UnivAddIndTotalSafeWrap`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Track `hSafe-A2` Deliverable 1:

1. **Real Compiled `sfCanonΓ3a` / `sfCanonΓ3bPre` / `sf3bAdCode` Lifters:**
   - `sfCanonΓ3a_has_ad_add_inductive_run`, `sfCanonΓ3a_has_ad_add_inductive`,
     `sfCanonΓ3bPre_has_ad_add_inductive`, and `sf3bAdCode_has_ad_add_inductive`: lifts REAL
     compiled `lk_sf_ad_add_inductive_run.body` and `lk_sf_ad_add_inductive.body` wired to REAL
     `c0MheapMallocSpec`, `c0MheapFreeSpec`, `lkTcStateInitExtSpec`, `lkTcStateDestroyExtSpec`,
     `lkSfResolveIndErrSpec`, and `S_addInd` uniformly for BOTH X64 (`lkSfRtLiveMod`) & SWAR
     Arm64 (`lkSfRtLiveSwarMod`) and BOTH Plain & Mode-V!
2. **Total No-UB Memory-Safe Termination of `lk_sf_ad_add_inductive`
   (`lkSfAdAddInductiveSpec_total_safe`):**
   - Uses owned-cache + owned-`ngPfx` `LkDecodeTcStateData` (ZERO unconstrained `sfTcStateInitMem`,
     ZERO `ExtraLivePinSafe` on raw buffers, ZERO `Frame` stealing `lkDelStackMem`!).
   - Explicitly supports **populated cache slots (`e.state = 1#32` in `c0..c4`, `s0..s1`)** AND
     **shared `ngPfx ∈ H` (`rc ≥ 1`, including `rc ≥ 2` on Pi-typed recursors!)**, tearing down ANY
     post-`lk_env_add_inductive` cache/namegen state via real freeing `lkTcStateDestroyExtSpec`
     (`lkTcStateDestroyExt_decode_owned`)!
   - Covers EVERY branch: null guard (`13#32`), all 3 `c0_mheap_malloc` OOM rollback paths
     (`stRaw'`, `ctxRaw'`, `opsRaw'`), `lk_tc_state_init` OOM rollback (both `46`-B & `32`-B OOM!),
     both accept (`irc = 0#32 → fin = 0#32`) and reject (`irc ≠ 0#32 → fin ≠ 0#32`), 3×
     `c0_mheap_free`, and optional `outErr` store (`0#64` or non-null)!
3. **End-to-End Compiled Composition & `.inductDecl` Branch of `SfDeclStepTotalSafe`:**
   - `lk_sf_ad_add_inductive_compiled_total_safe`: composes Deliverable 1 + Deliverable 2 directly
     on compiled `Func.wpRoInd ro Γ Ψ lk_sf_ad_add_inductive.body`!
   - `lkSfCheckDeclHooksSpec_induct_total_safe` & `sfDeclStepTotalSafe_induct_only`: discharges
     the `.inductDecl` branch matching `UnivArenaTotalSafetyWpLoop.SfDeclStepTotalSafe` directly! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWrap

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.Inductive Env.InductiveNested Env.InductiveNestedWp
open Env.InductiveNestedWp2 Env.InductiveNestedWp4
open TypeChecker.State TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpBadHdr FullWpCanon FullWpL2Api FullWpL3Plain
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeCb UnivAddIndTotalSafeCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeWrap leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem sf3aPostFns_split_run :
    sf3aPostFns = (lkInd_fns ++ lkIndNested_fns) ++
      lk_sf_ad_add_inductive_run :: [lk_sf_ad_add_inductive] := by
  simp [sf3aPostFns, lkSfAddIndSrc_fns, List.append_assoc]

private theorem sf3aPostFns_split_add :
    sf3aPostFns = (lkInd_fns ++ lkIndNested_fns ++ [lk_sf_ad_add_inductive_run]) ++
      lk_sf_ad_add_inductive :: [] := by
  simp [sf3aPostFns, lkSfAddIndSrc_fns, List.append_assoc]

private theorem lkSfAdAddInductiveRunSpec_mono_w {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0,
    fun m1 hm1 => lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
      ⟨inE, Ri, hm2, lkCps_mono hSd hd2 fun () _ h3 =>
        lkCps_mono hFr h3 fun () _ h4 =>
          lkCps_mono hFr h4 fun () _ h5 =>
            lkCps_mono hFr h5 fun () m6 h6 => by
              dsimp only [sfWriteOptU32] at h6 ⊢
              by_cases ho : oer = 0#64
              · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
              · rw [ite_eq_right ho] at h6 ⊢; rcases h6 with ⟨old, R, hm, hk⟩
                exact ⟨old, R, hm, fun m7 hm7 => hi _ _ (hk m7 hm7)⟩⟩⟩

private theorem tcStateInit_mem_l2_w : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_init, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)

private theorem tcStateDestroy_mem_l2_w : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
    ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)

private theorem not_mem_ind_nested_of_bool_w {nm : Sym}
    (h : !((lkInd_fns ++ lkIndNested_fns).map Fn.name).contains nm = true) :
    nm ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name := fun hm => by
  have hc : ((lkInd_fns ++ lkIndNested_fns).map Fn.name).contains nm = true :=
    List.contains_iff_mem.mpr hm
  rw [hc] at h; cases h

private theorem nin_indNested_mheap_malloc_w :
    "c0_mheap_malloc" ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name :=
  not_mem_ind_nested_of_bool_w (by t_kernel_rfl)

private theorem nin_indNested_mheap_free_w :
    "c0_mheap_free" ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name :=
  not_mem_ind_nested_of_bool_w (by t_kernel_rfl)

private theorem nin_indNested_tc_state_init_w :
    "lk_tc_state_init" ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name :=
  not_mem_ind_nested_of_bool_w (by t_kernel_rfl)

private theorem nin_indNested_tc_state_destroy_w :
    "lk_tc_state_destroy" ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name :=
  not_mem_ind_nested_of_bool_w (by t_kernel_rfl)

private theorem nin_indNested_resolve_ind_err_w :
    "lk_sf_resolve_ind_err" ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name :=
  not_mem_ind_nested_of_bool_w (by t_kernel_rfl)

private theorem lkDecodeEnvData_mem_base_w {d : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {m : Mem 64} (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw 0#64 ⋆ _) m) fun _ => cell64_mem_base
  · rw [ite_eq_right hes] at hm
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
      exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw d.es ⋆ _) m) fun _ => cell64_mem_base

private theorem lkSfCtxMem_mem_base_w {ctx c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {m : Mem 64} (hm : lkSfCtxMem ctx c0 c1 c2 c3 c4 c5 m) : ctx ∈ m := by
  unfold lkSfCtxMem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 ctx c0 ⋆ _) m) fun _ => cell64_mem_base

private theorem lkSfIndTcOpsMem_mem_base_w {ops o0 o1 o2 o3 o4 o5 o6 : BitVec 64}
    {m : Mem 64} (hm : lkSfIndTcOpsMem ops o0 o1 o2 o3 o4 o5 o6 m) : ops ∈ m := by
  unfold lkSfIndTcOpsMem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 ops o0 ⋆ _) m) fun _ => cell64_mem_base

private theorem lkDecodeTcStateData_mem_base_w {d : LkDecodeTcStateData} {st : DecodeSt}
    {stPtr rt pool envPtr : BitVec 64} {m : Mem 64} (hm : d.mem st stPtr rt pool envPtr m) :
    stPtr ∈ m := by
  unfold LkDecodeTcStateData.mem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 stPtr rt ⋆ _) m) fun _ => cell64_mem_base

private theorem lkDecodeEnvData_upEnv_cell_w {d : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (d.mem st envRaw ⋆ R) m) :
    ∃ R1, (cell64 (envRaw + 48#64) 0#64 ⋆ R1) m := by
  obtain ⟨mE, mR, hu, hd, hE, hR⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at hE
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
    have hm1 := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, hR⟩
    exact ⟨_, by fperm hm1⟩
  · rw [ite_eq_right hes] at hE
    cases htk : d.tokEs with
    | none => rw [htk] at hE; exact False.elim hE
    | some _ =>
      rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
      have hm1 := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, hR⟩
      exact ⟨_, by fperm hm1⟩

private theorem sfRegion56_to_lkAddDeclTcOpsMem_w {ops : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (region ops 56 ⋆ R) m) :
    ∃ o0 o1 o2 o3 o4 o5 o6 o7, (lkAddDeclTcOpsMem ops o0 o1 o2 o3 o4 o5 o6 o7 ⋆ R) m := by
  obtain ⟨o0, o1, o2, o3, o4, o5, w6, h7⟩ := sfRegion56_to_lkSfIndTcOpsMem hm
  unfold lkSfIndTcOpsMem at h7
  have h8 : (region (ops + 48#64) 8 ⋆
      (cell64 ops o0 ⋆ cell64 (ops + 8#64) o1 ⋆ cell64 (ops + 16#64) o2 ⋆
       cell64 (ops + 24#64) o3 ⋆ cell64 (ops + 32#64) o4 ⋆ cell64 (ops + 40#64) o5 ⋆ R)) m :=
    sep_mono (P := cell64 (ops + 48#64) w6) (fun _ hc => cell_to_region (b := 8) hc) (by fperm h7)
  have s2 := sf_region_split (a := ops + 48#64) (n₁ := 4) (n₂ := 4) (by decide) h8
  simp only [BitVec.add_assoc, show (48#64 : BitVec 64) + 4#64 = 52#64 by decide] at s2
  obtain ⟨o6, h6⟩ := sep_ex_l.mp (sep_mono (P := region (ops + 48#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm s2))
  obtain ⟨o7, h7'⟩ := sep_ex_l.mp (sep_mono (P := region (ops + 52#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm h6))
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  unfold lkAddDeclTcOpsMem; fperm h7'

private theorem freeRawBlock_pres_env_hook_w
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop}
    {rt envRaw p : BitVec 64} {sz tok : Nat}
    {st0 st1 stX : DecodeSt} {exX hBagX restRoots : Bag} {envX : LkDecodeEnvData}
    {KeepRaw : BitVec 64 → Prop} {Rest : Mem 64 → Prop} {mX : Mem 64} {Q : Post []}
    (hEnvPres : ∀ {stA stB : DecodeSt} {eD : LkDecodeEnvData} {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hHookLocal : SfHookInvLocal restRoots HookInv)
    (hp01 : lkDecodeModel.PreservesRoots st0 st1 restRoots)
    (hFresh : ∀ q szq tk, lkDecodeModel.rawLive st0 q szq tk → q ≠ p)
    (hp1X : LkDecodePreservesOn st1 stX restRoots (fun q => q = p ∨ KeepRaw q))
    (hLive : lkDecodeModel.rawLive stX p sz tok)
    (hEX : EnvInv stX envRaw envX)
    (hmX : (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) ⋆
      region p sz ⋆ lkDecodeModel.rawSlack p sz tok ⋆
      envX.mem stX envRaw ⋆ HookInv stX hBagX ⋆ Rest) mX)
    (hQ : ∀ (stY : DecodeSt) (mY : Mem 64),
      lkDecodeModel.PreservesRootsExcept stX stY
        (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) p →
      LkDecodePreservesOn st0 stY restRoots KeepRaw →
      EnvInv stY envRaw envX →
      (lkDecodeModel.inv rt stY (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) ⋆
        envX.mem stY envRaw ⋆ HookInv stY hBagX ⋆ Rest) mY → Q () mY) :
    lkCps c0MheapFreeSpec (rt, p, ()) Q mX := by
  let rtsAll := bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))
  obtain ⟨mIP, mRP, huP, hdP, hIP, hRP⟩ := sep_iff.mp (by dsimp only [rtsAll]; fperm hmX :
    ((lkDecodeModel.inv rt stX rtsAll ⋆
      region p sz ⋆ lkDecodeModel.rawSlack p sz tok) ⋆
     (envX.mem stX envRaw ⋆ (HookInv stX hBagX ⋆ Rest))) mX)
  have hPIn : p ∈ mIP :=
    sep_mem_of_left (by fperm hIP :
      ((region p sz ⋆ lkDecodeModel.rawSlack p sz tok) ⋆
       lkDecodeModel.inv rt stX rtsAll) mIP)
      (fun _ hr => lkDecodeRawLive_region_mem_base hLive hr)
  have hRPNotP : ∀ q, q ∈ mRP → q ≠ p := fun q hq heq =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdP p)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hPIn, heq ▸ hq⟩)
  have hmXEq : (lkDecodeModel.inv rt stX rtsAll ⋆
      region p sz ⋆ lkDecodeModel.rawSlack p sz tok ⋆ Eq mRP) mX := by
    have t := sep_iff.mpr ⟨mIP, mRP, huP, hdP, hIP, rfl⟩; fperm t
  refine lkDecodeInv_mheap_free ⟨stX, rtsAll, sz, tok, Eq mRP, hLive, hmXEq,
    fun stY mY hpXY hmY => ?_⟩
  have hRPY : (envX.mem stY envRaw ⋆ (HookInv stY hBagX ⋆ Rest)) mRP := by
    obtain ⟨mE, mHR, huE, hdE, hE, hHR⟩ := sep_iff.mp hRP
    have hEY : envX.mem stY envRaw mE :=
      lkDecodeEnvData_preserve_on hE fun q szq tk hq hl =>
        hpXY.2 q szq tk (hRPNotP q (by
          rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq)) hl
    obtain ⟨mH, mR1, huH, hdH, hH, hR1⟩ := sep_iff.mp hHR
    have hHY : HookInv stY hBagX mH :=
      hHookLocal hH
        ⟨fun q v hq hd => hpXY.1 q v (by dsimp only [rtsAll, bagAdd] at hq ⊢; omega) hd,
         fun q szq tk hq hl => hpXY.2 q szq tk (hRPNotP q (by
           rw [← huE, ← huH, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
           exact Or.inr (by rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                            exact Or.inl hq))) hl⟩
    exact sep_iff.mpr ⟨mE, mHR, huE, hdE, hEY, sep_iff.mpr ⟨mH, mR1, huH, hdH, hHY, hR1⟩⟩
  have hEnvNeP : envRaw ≠ p :=
    hRPNotP envRaw (sep_mem_of_left hRP fun _ hE => lkDecodeEnvData_mem_base_w hE)
  have hEY : EnvInv stY envRaw envX :=
    hEnvPres (KR := fun q => q ≠ p) hEX (fun _ hq => by dsimp only [rtsAll, bagAdd]; omega) hEnvNeP
      (LkDecodePreservesOn.of_preservesRootsExcept hpXY (fun h => h rfl))
  have hp0Y : LkDecodePreservesOn st0 stY restRoots KeepRaw :=
    lkDecodePreservesOn_malloc_free hp01 hFresh hp1X
      (hpXY.mono fun _ hq => by dsimp only [rtsAll, bagAdd]; omega)
  have hmY' : (lkDecodeModel.inv rt stY rtsAll ⋆
      envX.mem stY envRaw ⋆ HookInv stY hBagX ⋆ Rest) mY := by
    have t := sep_mono_r (Q := Eq mRP) (fun _ h => h ▸ hRPY) hmY; fperm t
  exact hQ stY mY hpXY hp0Y hEY hmY'

public section

/-! ## 1. Real Compiled `sfCanonΓ3a` / `sfCanonΓ3bPre` / `sfCanonΓ` / `sfAdCodeSpec` Lifters -/

/-- Lift real compiled `lk_sf_ad_add_inductive_run` into `sfCanonΓ3a` wired to REAL freeing
`lkTcStateDestroyExtSpec`, REAL `c0MheapFreeSpec`, REAL `lkSfResolveIndErrSpec`, and any
`SpecMono S_addInd` held by `"lk_env_add_inductive"` in `lkInd_fns ++ lkIndNested_fns`! -/
theorem sfCanonΓ3a_has_ad_add_inductive_run
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd)
    (hAddInd : (foldFnEnv ro
      (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (lkInd_fns ++ lkIndNested_fns)).Has "lk_env_add_inductive" S_addInd) :
    (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd) := by
  let Γ3p := sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hxb3p : EnvXFree Γ3p := by unfold Γ3p sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _
  have hL1To1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) := sfCanonΓ1b_of_L1 deps modeV ro hL1Le
  have hStD2 := sfL2_has_tc_state_destroy_ext api hL1To1b hndRt hfl hsc (Nat.le_refl _)
  have hFree3p : Γ3p.Has "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _ : EnvXFree _) _ _ _ _ _ _ _ _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ _ _ _ _
        (sfCanonΓL1_has_mheap_free ro hndRt xs m Q X hs))
  have hStD3p : Γ3p.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro tcStateDestroy_mem_l2_w
      (hStD2 xs m Q _ hs)
  have hRes3p : Γ3p.Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec :=
    sfCanonΓ3aPre_has_resolve_ind_err modeV ro
  have hLiftPre : ∀ {g : Sym} {a b : List Ty} {S : Spec a b},
      Γ3p.Has g S → g ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name →
      (foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        Γ3p (lkInd_fns ++ lkIndNested_fns)).Has g S :=
    fun hg hni xs m Q X hs => by
      rw [foldFnEnv_eq_of_not_mem hni]; exact hxb3p _ _ _ _ _ _ _ _ (hg xs m Q X hs)
  unfold sfCanonΓ3a; rw [sf3aPostFns_split_run]
  exact foldFnEnv_has_of_wpRoInd_split hxb3p (by decide) (fun xs m Q hs =>
    lk_sf_ad_add_inductive_run_wp ro _ _ lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM
      (hLiftPre hStD3p nin_indNested_tc_state_destroy_w)
      (hLiftPre hFree3p nin_indNested_mheap_free_w)
      hAddInd
      (hLiftPre hRes3p nin_indNested_resolve_ind_err_w) xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Lift real compiled `lk_sf_ad_add_inductive` into `sfCanonΓ3a` wired to REAL
`(c0MheapMallocSpec, c0MheapFreeSpec, lkTcStateInitExtSpec, lkTcStateDestroyExtSpec, S_addInd)`! -/
theorem sfCanonΓ3a_has_ad_add_inductive
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd)
    (hAddInd : (foldFnEnv ro
      (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (lkInd_fns ++ lkIndNested_fns)).Has "lk_env_add_inductive" S_addInd) :
    (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive"
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)) := by
  let Γ3p := sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  let Ψind := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
  have hxb3p : EnvXFree Γ3p := by unfold Γ3p sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _
  have hL1To1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) := sfCanonΓ1b_of_L1 deps modeV ro hL1Le
  have hStI2 := sfL2_has_tc_state_init_ext api hL1To1b hndRt hfl hsc (Nat.le_refl _)
  have hStD2 := sfL2_has_tc_state_destroy_ext api hL1To1b hndRt hfl hsc (Nat.le_refl _)
  have hMal3p : Γ3p.Has "c0_mheap_malloc" c0MheapMallocSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _ : EnvXFree _) _ _ _ _ _ _ _ _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ _ _ _ _
        (sfCanonΓL1_has_mheap_malloc ro hndRt xs m Q X hs))
  have hFree3p : Γ3p.Has "c0_mheap_free" c0MheapFreeSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact (by unfold sfCanonΓ2; exact extendSemEnv_xFree _ _ _ : EnvXFree _) _ _ _ _ _ _ _ _
      (sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ _ _ _ _
        (sfCanonΓL1_has_mheap_free ro hndRt xs m Q X hs))
  have hStI3p : Γ3p.Has "lk_tc_state_init" lkTcStateInitExtSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro tcStateInit_mem_l2_w (hStI2 xs m Q _ hs)
  have hStD3p : Γ3p.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec := fun xs m Q X hs => by
    unfold Γ3p sfCanonΓ3aPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
    exact sfCanonΓ2_of_l2Api api hL2Sub modeV ro tcStateDestroy_mem_l2_w (hStD2 xs m Q _ hs)
  have hRes3p : Γ3p.Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec :=
    sfCanonΓ3aPre_has_resolve_ind_err modeV ro
  have hLiftPre : ∀ {g : Sym} {a b : List Ty} {S : Spec a b},
      Γ3p.Has g S → g ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name →
      g ≠ "lk_sf_ad_add_inductive_run" →
      (foldFnEnv ro Ψind Γ3p
        (lkInd_fns ++ lkIndNested_fns ++ [lk_sf_ad_add_inductive_run])).Has g S :=
    fun {g _ _ _} hg hni hne xs m Q X hs => by
      have hniAll :
          g ∉ (lkInd_fns ++ lkIndNested_fns ++ [lk_sf_ad_add_inductive_run]).map Fn.name := by
        rw [List.map_append]; intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hni h1
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2; exact hne h2
      rw [foldFnEnv_eq_of_not_mem hniAll]; exact hxb3p _ _ _ _ _ _ _ _ (hg xs m Q X hs)
  have hRunPre : (foldFnEnv ro Ψind Γ3p (lkInd_fns ++ lkIndNested_fns ++
      [lk_sf_ad_add_inductive_run])).Has "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd) := by
    have hLiftN : ∀ {g : Sym} {a b : List Ty} {S : Spec a b},
        Γ3p.Has g S → g ∉ (lkInd_fns ++ lkIndNested_fns).map Fn.name →
        (foldFnEnv ro Ψind Γ3p (lkInd_fns ++ lkIndNested_fns)).Has g S :=
      fun hg hni xs m Q X hs => by
        rw [foldFnEnv_eq_of_not_mem hni]; exact hxb3p _ _ _ _ _ _ _ _ (hg xs m Q X hs)
    exact foldFnEnv_has_of_wpRoInd_split hxb3p (by decide) (fun xs m Q hs =>
      lk_sf_ad_add_inductive_run_wp ro _ _ lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM
        (hLiftN hStD3p nin_indNested_tc_state_destroy_w)
        (hLiftN hFree3p nin_indNested_mheap_free_w) hAddInd
        (hLiftN hRes3p nin_indNested_resolve_ind_err_w) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  unfold sfCanonΓ3a; rw [sf3aPostFns_split_add]
  exact foldFnEnv_has_of_wpRoInd_split hxb3p (by decide) (fun xs m Q hs =>
    lk_sf_ad_add_inductive_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono
      (lkSfAdAddInductiveRunSpec_mono_w lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM)
      (hLiftPre hMal3p nin_indNested_mheap_malloc_w (by decide))
      (hLiftPre hFree3p nin_indNested_mheap_free_w (by decide))
      (hLiftPre hStI3p nin_indNested_tc_state_init_w (by decide))
      hRunPre xs m Q _ hs) (fun _ _ _ _ _ h => h)

/-- Lift real compiled `lk_sf_ad_add_inductive` all the way into `sfCanonΓ3bPre` (and therefore
directly into `sfAdCodeSpec` and full `sfCanonΓ`!)! -/
theorem sfCanonΓ3bPre_has_ad_add_inductive
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd)
    (hAddInd : (foldFnEnv ro
      (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (lkInd_fns ++ lkIndNested_fns)).Has "lk_env_add_inductive" S_addInd) :
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_sf_ad_add_inductive"
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)) := by
  have h3a := sfCanonΓ3a_has_ad_add_inductive deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hAiM
    hAddInd
  intro xs m Q X hs
  unfold sfCanonΓ3bPre; rw [foldFnEnv_eq_of_not_mem (by decide)]
  exact (by unfold sfCanonΓ3a; exact foldFnEnv_xFree _ _ _ _ : EnvXFree _) _ _ _ _ _ _ _ _
    (h3a xs m Q X hs)

/-- Lift real compiled `lk_sf_ad_add_inductive` into `sf3bAdCode` (indirect-call `Ψ` used by
`Env/AddDecl`'s `ops->add_inductive_fn`!)! -/
theorem sf3bAdCode_has_ad_add_inductive
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {pInd : BitVec 64} (hRoInd : ro.codeAddr "lk_sf_ad_add_inductive" = some pInd)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd)
    (hAddInd : (foldFnEnv ro
      (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (lkInd_fns ++ lkIndNested_fns)).Has "lk_env_add_inductive" S_addInd)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hs : lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd) xs m Q X) :
    sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro pInd
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q X :=
  Or.inr (Or.inl ⟨rfl, rfl, hRoInd,
    sfCanonΓ3bPre_has_ad_add_inductive deps api hL2Sub modeV ro hL1Le hndRt hfl hsc hAiM hAddInd
      xs m Q X hs⟩)

/-! ## 2. Total No-UB Memory-Safe Termination of `lk_sf_ad_add_inductive` -/

/-- **Total No-UB Memory-Safe Termination of `lk_sf_ad_add_inductive_run`**:
populates `ctxRaw'` and `opsRaw'`, runs `S_addInd`, reads `innerErr`, tears down ANY populated
post-`S_addInd` `indTc' : LkDecodeTcStateData` (supporting occupied cache slots `e.state = 1#32`
and shared `ngPfx` `rc ≥ 1`, including `rc ≥ 2`!) via real freeing
`lkTcStateDestroyExt_decode_owned`, and hands back clean `region opsRaw' 56 ⋆ region ctxRaw' 40 ⋆
region stRaw' 216` to the 3× `c0MheapFreeSpec` continuation! -/
theorem lkSfAdAddInductiveRunSpec_total_safe {ro : RoState}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {IndTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {RcPost : BitVec 32 → Prop}
    {rt pool envRaw parentCtx stRaw' ctxRaw' opsRaw' declPtr outErr : BitVec 64}
    {pH pM pF pSt pW pI pC pS pT pD : BitVec 64} {pLe pPad : BitVec 32}
    {tokS' tokC' tokO' : Nat} {st4 : DecodeSt} {envData : LkDecodeEnvData}
    {indTc0 : LkDecodeTcStateData} {hBag restRoots : Bag}
    {F : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32]}
    (hRo : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hEnvPres : ∀ {stA stB : DecodeSt} {eD : LkDecodeEnvData} {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hHookLocal : SfHookInvLocal restRoots HookInv)
    (hHookBase : ∀ stA hb mH q, HookInv stA hb mH → KeepRawHook q → q ∈ mH)
    (hStLive4 : lkDecodeModel.rawLive st4 stRaw' 216 tokS')
    (hCxLive4 : lkDecodeModel.rawLive st4 ctxRaw' 40 tokC')
    (hOpLive4 : lkDecodeModel.rawLive st4 opsRaw' 56 tokO')
    (hE4 : EnvInv st4 envRaw envData) (hIndTc4 : IndTcInv st4 stRaw' envRaw indTc0)
    (hAddIndCall : ∀ (m5 : Mem 64) (K : Post [i32]),
      let Fcall := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
        lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
      (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
          (bagAdd hBag (bagAdd bagEmpty restRoots)))) ⋆
        envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt pool envRaw ⋆
        lkSfCtxMem ctxRaw' stRaw' pH pM pF 0#32 0#32 ⋆ HookInv st4 hBag ⋆ Fcall) m5 →
      (∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 hBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (innerErr : BitVec 32)
          (m6 : Mem 64),
        RcPost irc →
        LkDecodePreservesOn st4 st5 (bagAdd bagEmpty restRoots)
          (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            KeepRawHook q ∨ ∀ mF, Fcall mF → q ∈ mF) →
        EnvInv st5 envRaw envData' → IndTcInv st5 stRaw' envRaw indTc' →
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd envData'.bag
            (bagAdd indTc'.bag (bagAdd hBag' (bagAdd bagEmpty restRoots))))) ⋆
          envData'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt pool envRaw ⋆
          lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆ HookInv st5 hBag' ⋆ Fcall) m6 →
        K (irc, ()) m6) →
      S_addInd (rt, pool, envRaw, declPtr, opsRaw', ()) m5 K (fun _ _ _ _ => False))
    (hm4 : (lkDecodeModel.inv rt st4
        (bagAdd indTc0.bag (bagAdd envData.bag (bagAdd hBag restRoots))) ⋆
      indTc0.mem st4 stRaw' rt pool envRaw ⋆ envData.mem st4 envRaw ⋆ HookInv st4 hBag ⋆
      region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
      region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
      lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
      lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) m4)
    (hFreeCont : ∀ (irc innerErr : BitVec 32) (st6 : DecodeSt) (ex6 hBag' : Bag)
        (envData' : LkDecodeEnvData) (m7 : Mem 64),
      RcPost irc →
      lkDecodeModel.rawLive st6 stRaw' 216 tokS' →
      lkDecodeModel.rawLive st6 ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive st6 opsRaw' 56 tokO' →
      LkDecodePreservesOn st4 st6 restRoots
        (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨
          q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) →
      EnvInv st6 envRaw envData' →
      (lkDecodeModel.inv rt st6 (bagAdd ex6 (bagAdd envData'.bag (bagAdd hBag' restRoots))) ⋆
        region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
        envData'.mem st6 envRaw ⋆ HookInv st6 hBag' ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) m7 →
      lkCps c0MheapFreeSpec (rt, opsRaw', ()) (fun () mY =>
        lkCps c0MheapFreeSpec (rt, ctxRaw', ()) (fun () mZ =>
          lkCps c0MheapFreeSpec (rt, stRaw', ())
            (fun () mW =>
              let fin := lkSfResolveIndErr irc innerErr
              sfWriteOptU32 outErr fin mW fun mV => Q (fin, ()) mV) mZ) mY) m7) :
    lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd
      (parentCtx, stRaw', ctxRaw', opsRaw', declPtr, outErr, ()) m4 Q (fun _ _ _ _ => False) := by
  let _ := hE4; let _ := hIndTc4
  let rts0 := bagAdd envData.bag (bagAdd hBag restRoots)
  obtain ⟨c0, c1, c2, c3, c4, c5, hm4c⟩ := sfRegion40_to_lkSfCtxMem (ctx := ctxRaw') (m := m4)
    (by fperm hm4)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, hm4co⟩ := sfRegion56_to_lkSfIndTcOpsMem (ops := opsRaw')
    (m := m4) (by fperm hm4c)
  let indTc0Rest : Mem 64 → Prop :=
    TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw' + 24#64) indTc0.ngPfx indTc0.ngIdx ⋆
    indTc0.c0.mem st4 (stRaw' + 40#64) ⋆ indTc0.c1.mem st4 (stRaw' + 64#64) ⋆
    indTc0.c2.mem st4 (stRaw' + 88#64) ⋆ indTc0.c3.mem st4 (stRaw' + 112#64) ⋆
    indTc0.c4.mem st4 (stRaw' + 136#64) ⋆ indTc0.s0.mem st4 (stRaw' + 160#64) ⋆
    indTc0.s1.mem st4 (stRaw' + 184#64) ⋆ cell64 (stRaw' + 208#64) indTc0.envVer
  let parRest : Mem 64 → Prop :=
    cell64 parentCtx pSt ⋆ cell (t := i32) (parentCtx + 32#64) pLe ⋆
    cell (t := i32) (parentCtx + 36#64) pPad
  have hm4Flat : (cell64 stRaw' rt ⋆ cell64 (stRaw' + 8#64) pool ⋆ cell64 (stRaw' + 16#64) envRaw ⋆
      cell64 (parentCtx + 8#64) pH ⋆ cell64 (parentCtx + 16#64) pM ⋆
      cell64 (parentCtx + 24#64) pF ⋆
      lkSfCtxMem ctxRaw' c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw' o0 o1 o2 o3 o4 o5 o6 ⋆
      (indTc0Rest ⋆ parRest ⋆
       lkDecodeModel.inv rt st4 (bagAdd indTc0.bag rts0) ⋆
       envData.mem st4 envRaw ⋆ HookInv st4 hBag ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
       lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
       sfOptErrSlot outErr ⋆ F)) m4 := by
    unfold LkDecodeTcStateData.mem at hm4co; unfold lkSfCtxMem at hm4co ⊢
    dsimp only [rts0, indTc0Rest, parRest]; fperm hm4co
  refine ⟨rt, pool, envRaw, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, _,
    hRo.1, hRo.2.1, hRo.2.2.1, hRo.2.2.2.1, hRo.2.2.2.2.1, hRo.2.2.2.2.2,
    hm4Flat, fun m5 hm5 => ?_⟩
  let Fcall := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
    lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
    lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
    lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
  have hm5Pack : (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
      (bagAdd hBag (bagAdd bagEmpty restRoots)))) ⋆
      envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt pool envRaw ⋆
      lkSfCtxMem ctxRaw' stRaw' pH pM pF 0#32 0#32 ⋆ HookInv st4 hBag ⋆ Fcall) m5 := by
    have hB4 : bagAdd indTc0.bag rts0 =
        bagAdd envData.bag (bagAdd indTc0.bag (bagAdd hBag (bagAdd bagEmpty restRoots))) := by
      funext q; dsimp only [rts0, bagAdd, bagEmpty]; omega
    rw [hB4] at hm5
    unfold LkDecodeTcStateData.mem; dsimp only [Fcall, indTc0Rest, parRest] at hm5 ⊢
    unfold lkSfCtxMem at hm5 ⊢; fperm hm5
  refine hAddIndCall m5 _ hm5Pack
    fun irc st5 ex5 hBag' envData' indTc' innerErr m6 hRc5 hp45 hE5 _ hm6 => ?_
  refine ⟨innerErr, _, by unfold lkSfCtxMem at hm6; fperm hm6, ?_⟩
  have hBag6 : bagAdd ex5 (bagAdd envData'.bag (bagAdd indTc'.bag
      (bagAdd hBag' (bagAdd bagEmpty restRoots)))) =
      bagAdd indTc'.bag (bagAdd ex5 (bagAdd envData'.bag (bagAdd hBag' restRoots))) := by
    funext q; dsimp only [bagAdd, bagEmpty]; omega
  rw [hBag6] at hm6
  let Fdest := envData'.mem st5 envRaw ⋆ (HookInv st5 hBag' ⋆
    (lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆ Fcall))
  obtain ⟨mIT6, mFd6, hu6, hd6, hIT6, hFd6⟩ := sep_iff.mp (by dsimp only [Fdest]; fperm hm6 :
    ((lkDecodeModel.inv rt st5 (bagAdd indTc'.bag (bagAdd ex5 (bagAdd envData'.bag
        (bagAdd hBag' restRoots)))) ⋆ indTc'.mem st5 stRaw' rt pool envRaw) ⋆ Fdest) m6)
  have hm6Eq : (lkDecodeModel.inv rt st5 (bagAdd indTc'.bag (bagAdd ex5 (bagAdd envData'.bag
      (bagAdd hBag' restRoots)))) ⋆ indTc'.mem st5 stRaw' rt pool envRaw ⋆ Eq mFd6) m6 := by
    have t := sep_iff.mpr ⟨mIT6, mFd6, hu6, hd6, hIT6, rfl⟩; fperm t
  refine lkTcStateDestroyExt_decode_owned hm6Eq fun st6 ex6 m7 hp56 hm7 => ?_
  have hInFd : ∀ q, (q = envRaw ∨ q = parentCtx ∨ q = ctxRaw' ∨ q = opsRaw' ∨ KeepRawHook q ∨
      ∀ mF, F mF → q ∈ mF) → q ∈ mFd6 := by
    intro q hq; dsimp only [Fdest, Fcall] at hFd6
    rcases hq with rfl | rfl | rfl | rfl | hHk | hF
    · exact sep_mem_of_left hFd6 fun _ hE => lkDecodeEnvData_mem_base_w hE
    · exact sep_mem_of_left (by fperm hFd6 :
        (lkSfCtxMem q pSt pH pM pF pLe pPad ⋆
         (envData'.mem st5 envRaw ⋆ HookInv st5 hBag' ⋆
          lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆
          lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆ sfOptErrSlot outErr ⋆ F)) mFd6)
        fun _ hC => lkSfCtxMem_mem_base_w hC
    · exact sep_mem_of_left (by fperm hFd6 :
        (lkSfCtxMem q stRaw' pH pM pF innerErr 0#32 ⋆
         (envData'.mem st5 envRaw ⋆ HookInv st5 hBag' ⋆
          lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD q ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack q 40 tokC' ⋆
          lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)) mFd6)
        fun _ hC => lkSfCtxMem_mem_base_w hC
    · exact sep_mem_of_left (by fperm hFd6 :
        (lkSfIndTcOpsMem q pW pI pC pS pT pD ctxRaw' ⋆
         (envData'.mem st5 envRaw ⋆ HookInv st5 hBag' ⋆
          lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          lkDecodeModel.rawSlack q 56 tokO' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)) mFd6)
        fun _ hO => lkSfIndTcOpsMem_mem_base_w hO
    · exact sep_mem_of_left (by fperm hFd6 :
        (HookInv st5 hBag' ⋆
         (envData'.mem st5 envRaw ⋆ lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆
          lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)) mFd6)
        fun _ hH => hHookBase st5 hBag' _ q hH hHk
    · exact sep_mem_of_left (by fperm hFd6 :
        (F ⋆
         (envData'.mem st5 envRaw ⋆ HookInv st5 hBag' ⋆
          lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆
          lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
          lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr)) mFd6) hF
  have hFd6_st6 : (envData'.mem st6 envRaw ⋆ (HookInv st6 hBag' ⋆
      (lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆ Fcall))) mFd6 := by
    obtain ⟨mE, mHR, huE, hdE, hE, hHR⟩ := sep_iff.mp hFd6
    have hE6 : envData'.mem st6 envRaw mE :=
      lkDecodeEnvData_preserve_on hE fun q sz tk hq hl =>
        hp56.2 q sz tk (Or.inr fun _ h => h ▸ by
          rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq) hl
    obtain ⟨mH, mCR, huH, hdH, hH, hCR⟩ := sep_iff.mp hHR
    have hH6 : HookInv st6 hBag' mH :=
      hHookLocal hH
        ⟨fun q v hq hd => hp56.1 q v (by dsimp only [bagAdd] at hq ⊢; omega) hd,
         fun q sz tk hq hl => hp56.2 q sz tk (Or.inr fun _ h => h ▸ by
           rw [← huE, ← huH, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
           exact Or.inr (by rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                            exact Or.inl hq)) hl⟩
    exact sep_iff.mpr ⟨mE, mHR, huE, hdE, hE6, sep_iff.mpr ⟨mH, mCR, huH, hdH, hH6, hCR⟩⟩
  have hE6 : EnvInv st6 envRaw envData' :=
    hEnvPres hE5 (fun _ hq => by dsimp only [bagAdd]; omega)
      (Or.inr fun _ h => h ▸ hInFd envRaw (Or.inl rfl)) hp56
  have hStLive5 : lkDecodeModel.rawLive st5 stRaw' 216 tokS' :=
    hp45.2 stRaw' 216 tokS' (Or.inr (Or.inl rfl)) hStLive4
  have hCxLive5 : lkDecodeModel.rawLive st5 ctxRaw' 40 tokC' :=
    hp45.2 ctxRaw' 40 tokC' (Or.inr (Or.inr (Or.inl rfl))) hCxLive4
  have hOpLive5 : lkDecodeModel.rawLive st5 opsRaw' 56 tokO' :=
    hp45.2 opsRaw' 56 tokO' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hOpLive4
  have hStLive6 : lkDecodeModel.rawLive st6 stRaw' 216 tokS' :=
    hp56.2 stRaw' 216 tokS' (Or.inl rfl) hStLive5
  have hCxLive6 : lkDecodeModel.rawLive st6 ctxRaw' 40 tokC' :=
    hp56.2 ctxRaw' 40 tokC'
      (Or.inr fun _ h => h ▸ hInFd ctxRaw' (Or.inr (Or.inr (Or.inl rfl)))) hCxLive5
  have hOpLive6 : lkDecodeModel.rawLive st6 opsRaw' 56 tokO' :=
    hp56.2 opsRaw' 56 tokO'
      (Or.inr fun _ h => h ▸ hInFd opsRaw' (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hOpLive5
  have hp46 : LkDecodePreservesOn st4 st6 restRoots
      (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨
        q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) := by
    have hp45' : LkDecodePreservesOn st4 st5 restRoots
        (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨
          q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) :=
      hp45.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun q hq => by
        rcases hq with rfl | rfl | rfl | rfl | rfl | hHk | hF
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
            sep_mem_of_left (by fperm hmF :
              (lkSfCtxMem q pSt pH pM pF pLe pPad ⋆
               (lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
                lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
                lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆ sfOptErrSlot outErr ⋆ F)) mF)
              fun _ hc => lkSfCtxMem_mem_base_w hc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hHk))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
            sep_mem_of_left (by fperm hmF :
              (F ⋆ (lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
                lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
                lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
                lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr)) mF) hF))))
    have hp56' : LkDecodePreservesOn st5 st6 restRoots
        (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨
          q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) :=
      hp56.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun q hq => by
        rcases hq with rfl | rfl | rfl | rfl | rfl | hHk | hF
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inl rfl)
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inr (Or.inl rfl))
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hHk)))))
        · exact Or.inr fun _ h => h ▸ hInFd q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF)))))
    exact hp45'.trans hp56'
  have hm7' : (lkDecodeModel.inv rt st6 (bagAdd (bagAdd ex6 ex5)
        (bagAdd envData'.bag (bagAdd hBag' restRoots))) ⋆
      region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
      region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
      region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
      envData'.mem st6 envRaw ⋆ HookInv st6 hBag' ⋆
      lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) m7 := by
    have t0 := sep_mono_r (Q := Eq mFd6) (fun _ h => h ▸ hFd6_st6) hm7
    dsimp only [Fcall] at t0
    have t1 := sep_mono (P := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw')
      (fun _ ho => lkSfIndTcOpsMem_to_region ho) (by fperm t0)
    have t2 := sep_mono (P := lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32)
      (fun _ hc => lkSfCtxMem_to_region hc) (by fperm t1)
    rw [← bagAdd_assoc] at t2
    fperm t2
  exact hFreeCont irc innerErr st6 (bagAdd ex6 ex5) hBag' envData' m7 hRc5
    hStLive6 hCxLive6 hOpLive6 hp46 hE6 hm7'

/-- **Headline Deliverable 1 (`lkSfAdAddInductiveSpec_total_safe`)**:
proves total no-UB memory-safe termination of `lk_sf_ad_add_inductive` +
`lk_sf_ad_add_inductive_run` over REAL `(c0MheapMallocSpec, c0MheapFreeSpec, lkTcStateInitExtSpec,
lkTcStateDestroyExtSpec, S_addInd)` on `lkDecodeModel.inv` + `LkDecodeEnvData` +
`LkDecodeTcStateData` + mutable `HookInv` (Plain `sfPlainHookInv` or Mode-V `lkDecodeModeVBlkInv`,
ZERO unconstrained `sfTcStateInitMem`, ZERO `ExtraLivePinSafe` on raw buffers, ZERO `Frame`
stealing `lkDelStackMem`!).
Explicitly supports **populated cache slots (`e.state = 1#32` in `c0..c4`, `s0..s1`)** AND
**shared `ngPfx ∈ H` (`rc ≥ 1`, including `rc ≥ 2` on Pi-typed recursors!)**, tearing down ANY
post-`S_addInd` `indTc' : LkDecodeTcStateData` via real freeing `lkTcStateDestroyExt_decode_owned`,
and covers EVERY null, OOM, error, and accept branch! -/
theorem lkSfAdAddInductiveSpec_total_safe {ro : RoState}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {IndTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {RcPost : BitVec 32 → Prop}
    {rt pool envRaw parentCtx declPtr outErr pH pM pF pSt pW pI pC pS pT pD : BitVec 64}
    {pLe pPad : BitVec 32}
    {st : DecodeSt} {envData : LkDecodeEnvData} {hBag restRoots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hRo : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hEnv : EnvInv st envRaw envData)
    (hEnvPres : ∀ {stA stB : DecodeSt} {eD : LkDecodeEnvData} {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hIndTcInit : ∀ (stRaw' nm : BitVec 64) (stI : DecodeSt) (ver : BitVec 64),
      lkDecodeModel.denName stI nm lkKernelFreshName →
      IndTcInv stI stRaw' envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ver)))
    (hHookLocal : SfHookInvLocal restRoots HookInv)
    (hHookBase : ∀ stA hb mH q, HookInv stA hb mH → KeepRawHook q → q ∈ mH)
    (hAddIndSafe : ∀ (stRaw' ctxRaw' opsRaw' : BitVec 64) (tokS' tokC' tokO' : Nat)
        (st4 : DecodeSt) (ex4 : Bag) (indTc0 : LkDecodeTcStateData) (m4 : Mem 64) (K : Post [i32]),
      parentCtx ≠ 0#64 → rt ≠ 0#64 → envRaw ≠ 0#64 →
      stRaw' ≠ 0#64 → ctxRaw' ≠ 0#64 → opsRaw' ≠ 0#64 →
      lkDecodeModel.rawLive st4 stRaw' 216 tokS' →
      lkDecodeModel.rawLive st4 ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive st4 opsRaw' 56 tokO' →
      LkDecodePreservesOn st st4 restRoots
        (fun q => q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) →
      EnvInv st4 envRaw envData → IndTcInv st4 stRaw' envRaw indTc0 →
      let Fcall := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
        lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
      (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
          (bagAdd hBag (bagAdd ex4 restRoots)))) ⋆
        envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt pool envRaw ⋆
        lkSfCtxMem ctxRaw' stRaw' pH pM pF 0#32 0#32 ⋆ HookInv st4 hBag ⋆ Fcall) m4 →
      (∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 hBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (innerErr : BitVec 32)
          (m5 : Mem 64),
        RcPost irc →
        LkDecodePreservesOn st4 st5 (bagAdd ex4 restRoots)
          (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            KeepRawHook q ∨ ∀ mF, Fcall mF → q ∈ mF) →
        EnvInv st5 envRaw envData' → IndTcInv st5 stRaw' envRaw indTc' →
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd envData'.bag
            (bagAdd indTc'.bag (bagAdd hBag' (bagAdd ex4 restRoots))))) ⋆
          envData'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt pool envRaw ⋆
          lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆ HookInv st5 hBag' ⋆ Fcall) m5 →
        K (irc, ()) m5) →
      S_addInd (rt, pool, envRaw, declPtr, opsRaw', ()) m4 K (fun _ _ _ _ => False))
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
      envData.mem st envRaw ⋆ HookInv st hBag ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
      sfOptErrSlot outErr ⋆ F) m)
    (hQ : ∀ (fin : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
        (m' : Mem 64),
      (((parentCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64) ∧ fin = 13#32) ∨ fin = 15#32 ∨
        ∃ irc innerErr, RcPost irc ∧ fin = lkSfResolveIndErr irc innerErr) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' restRoots))) ⋆
        envData'.mem st' envRaw ⋆ HookInv st' hBag' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
        sfOptErrVal outErr fin ⋆ F) m' →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        envData'.mem st' envRaw ⋆ HookInv st' hBag' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
        sfOptErrVal outErr fin ⋆ F) m' →
      (∃ regs' live' Rmh, (MultiHeapInv rt regs' live' ⋆ Rmh) m') →
      Q (fin, ()) m') :
    lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)
      (parentCtx, rt, pool, envRaw, declPtr, outErr, ()) m Q (fun _ _ _ _ => False) := by
  let Keep := fun q => q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF
  let FinCond := fun fin =>
    ((parentCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64) ∧ fin = 13#32) ∨ fin = 15#32 ∨
      ∃ irc innerErr, RcPost irc ∧ fin = lkSfResolveIndErr irc innerErr
  have hHookStep : ∀ {stA stB : DecodeSt} {hb : Bag} {P : Mem 64 → Prop} {mx : Mem 64},
      lkDecodeModel.PreservesRoots stA stB (bagAdd envData.bag (bagAdd hb restRoots)) →
      (HookInv stA hb ⋆ P) mx → (HookInv stB hb ⋆ P) mx := fun hp hx =>
    sep_mono (fun _ hH => hHookLocal hH
      (LkDecodePreservesOn.of_preservesRoots
        (hp.mono fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega))) hx
  have hRet : ∀ (fin : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
      (m' : Mem 64),
      FinCond fin → LkDecodePreservesOn st st' restRoots Keep → EnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' restRoots))) ⋆
        envData'.mem st' envRaw ⋆ HookInv st' hBag' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
        sfOptErrSlot outErr ⋆ F) m' →
      sfWriteOptU32 outErr fin m' (fun m'' => Q (fin, ()) m'') :=
    fun fin st' ex' hb' e' m' hfc hp hE hm' =>
      sfWriteOptU32_of_slot (P := lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd e'.bag (bagAdd hb' restRoots))) ⋆
          e'.mem st' envRaw ⋆ HookInv st' hb' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ F)
        (by fperm hm') fun m'' hm'' => by
        have hmR : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd e'.bag (bagAdd hb' restRoots))) ⋆
            (e'.mem st' envRaw ⋆ HookInv st' hb' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
             sfOptErrVal outErr fin ⋆ F)) m'' := by fperm hm''
        have hTz := lkDecodeInv_to_twoZoneExt hmR
        exact hQ fin st' ex' hb' e' m'' hfc hp hE (by fperm hmR) (by fperm hTz)
          (lkDecodeInv_to_multiHeapInv hmR)
  dsimp only [lkSfAdAddInductiveSpec, lkCps]
  by_cases hbad : parentCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left hbad]
    exact hRet 13#32 st bagEmpty hBag envData m (Or.inl ⟨hbad, rfl⟩)
      (LkDecodePreservesOn.refl _ _ _) hEnv (by rw [bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hbad]
  have ⟨hParNe, hRtEnv⟩ := not_or.mp hbad
  have ⟨hRtNe, hEnvNe⟩ := not_or.mp hRtEnv
  let rts0 := bagAdd envData.bag (bagAdd hBag restRoots)
  let F0 := envData.mem st envRaw ⋆ HookInv st hBag ⋆
    lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
  -- Malloc #1 (`stRaw'`, 216 B)
  refine lkDecodeInv_mheap_malloc ⟨by decide, st, rts0, F0,
    by dsimp only [rts0, F0]; fperm hm,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hpO' : LkDecodePreservesOn st stO rts0 Keep :=
        LkDecodePreservesOn.of_preservesRoots hpO
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := Keep) hEnv (fun _ hq => by dsimp only [rts0, bagAdd]; omega)
          (Or.inl rfl) hpO'
      have hmO' : (lkDecodeModel.inv rt stO (bagAdd bagEmpty rts0) ⋆
          envData.mem stO envRaw ⋆ HookInv stO hBag ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mO := by
        rw [bagAdd_empty_left]; dsimp only [F0] at hmO
        have te := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
          (by fperm hmO : (envData.mem st envRaw ⋆ _) mO)
        have th := hHookStep hpO (by fperm te : (HookInv st hBag ⋆ _) mO)
        fperm th
      exact hRet 15#32 stO bagEmpty hBag envData mO (Or.inr (Or.inl rfl))
        (hpO'.mono (fun _ hq => by dsimp only [rts0, bagAdd]; omega) fun _ h => h) hEO hmO',
    fun stRaw' st1 tokS' m1 hstNe hp01 hStLive1 hStFresh1 hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hstNe]
  have h216 : (216#64 : BitVec 64).toNat = 216 := rfl
  rw [h216] at hStLive1 hm1
  have hE1 : EnvInv st1 envRaw envData :=
    hEnvPres (KR := fun _ => True) hEnv (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp01)
  have hm1e : (lkDecodeModel.inv rt st1 rts0 ⋆
      region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
      envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
      lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) m1 := by
    dsimp only [F0] at hm1
    have te := envData.preserve (st' := st1) (fun _ _ _ hl => hp01.2 _ _ _ hl)
      (by fperm hm1 : (envData.mem st envRaw ⋆ _) m1)
    have th := hHookStep hp01 (by fperm te : (HookInv st hBag ⋆ _) m1)
    fperm th
  -- Cleanup helper 1: free `stRaw'` → return `fin`!
  have hFreeSt : ∀ (fin : BitVec 32) (stX : DecodeSt) (exX hBagX : Bag) (envX : LkDecodeEnvData)
      (mX : Mem 64),
      FinCond fin → lkDecodeModel.rawLive stX stRaw' 216 tokS' →
      LkDecodePreservesOn st1 stX restRoots (fun q => q = stRaw' ∨ Keep q) →
      EnvInv stX envRaw envX →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) ⋆
        region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
        envX.mem stX envRaw ⋆ HookInv stX hBagX ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, stRaw', ())
        (fun () mY => sfWriteOptU32 outErr fin mY fun mZ => Q (fin, ()) mZ) mX :=
    fun fin stX exX hbX envX mX hfc hStL hp1X hEX hmX =>
      freeRawBlock_pres_env_hook_w (exX := exX) (hBagX := hbX)
        (Rest := lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)
        hEnvPres hHookLocal (hp01.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
        hStFresh1 hp1X hStL hEX (by fperm hmX) fun stY mY _ hp0Y hEY hmY =>
          hRet fin stY exX hbX envX mY hfc hp0Y hEY (by fperm hmY)
  -- Malloc #2 (`ctxRaw'`, 40 B)
  let F1 := region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
    envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
    lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
  refine lkDecodeInv_mheap_malloc ⟨by decide, st1, rts0, F1,
    by dsimp only [F1]; fperm hm1e,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hpO' : LkDecodePreservesOn st1 stO rts0 (fun q => q = stRaw' ∨ Keep q) :=
        LkDecodePreservesOn.of_preservesRoots hpO
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := fun q => q = stRaw' ∨ Keep q) hE1
          (fun _ hq => by dsimp only [rts0, bagAdd]; omega) (Or.inr (Or.inl rfl)) hpO'
      have hmO' : (lkDecodeModel.inv rt stO (bagAdd bagEmpty rts0) ⋆
          region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
          envData.mem stO envRaw ⋆ HookInv stO hBag ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mO := by
        rw [bagAdd_empty_left]; dsimp only [F1] at hmO
        have te := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
          (by fperm hmO : (envData.mem st1 envRaw ⋆ _) mO)
        have th := hHookStep hpO (by fperm te : (HookInv st1 hBag ⋆ _) mO)
        fperm th
      exact hFreeSt 15#32 stO bagEmpty hBag envData mO (Or.inr (Or.inl rfl))
        (hpO.2 stRaw' 216 tokS' hStLive1)
        (hpO'.mono (fun _ hq => by dsimp only [rts0, bagAdd]; omega) fun _ h => h) hEO hmO',
    fun ctxRaw' st2 tokC' m2 hcxNe hp12 hCxLive2 hCxFresh2 hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hcxNe]
  have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
  rw [h40] at hCxLive2 hm2
  have hStLive2 : lkDecodeModel.rawLive st2 stRaw' 216 tokS' := hp12.2 stRaw' 216 tokS' hStLive1
  have hStNeCx : stRaw' ≠ ctxRaw' := hCxFresh2 stRaw' 216 tokS' hStLive1
  have hE2 : EnvInv st2 envRaw envData :=
    hEnvPres (KR := fun _ => True) hE1 (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp12)
  have hm2e : (lkDecodeModel.inv rt st2 rts0 ⋆
      region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
      region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
      envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆
      lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) m2 := by
    dsimp only [F1] at hm2
    have te := envData.preserve (st' := st2) (fun _ _ _ hl => hp12.2 _ _ _ hl)
      (by fperm hm2 : (envData.mem st1 envRaw ⋆ _) m2)
    have th := hHookStep hp12 (by fperm te : (HookInv st1 hBag ⋆ _) m2)
    fperm th
  -- Cleanup helper 2: free `ctxRaw'` → `stRaw'` → return `fin`!
  have hFreeCtxSt : ∀ (fin : BitVec 32) (stX : DecodeSt) (exX hBagX : Bag)
      (envX : LkDecodeEnvData) (mX : Mem 64),
      FinCond fin → lkDecodeModel.rawLive stX stRaw' 216 tokS' →
      lkDecodeModel.rawLive stX ctxRaw' 40 tokC' →
      LkDecodePreservesOn st2 stX restRoots (fun q => q = ctxRaw' ∨ q = stRaw' ∨ Keep q) →
      EnvInv stX envRaw envX →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) ⋆
        region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
        envX.mem stX envRaw ⋆ HookInv stX hBagX ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, ctxRaw', ()) (fun () mY =>
        lkCps c0MheapFreeSpec (rt, stRaw', ())
          (fun () mZ => sfWriteOptU32 outErr fin mZ fun mW => Q (fin, ()) mW) mY) mX :=
    fun fin stX exX hbX envX mX hfc hStL hCxL hp2X hEX hmX =>
      freeRawBlock_pres_env_hook_w (exX := exX) (hBagX := hbX)
        (Rest := region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)
        hEnvPres hHookLocal (hp12.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
        hCxFresh2 hp2X hCxL hEX (by fperm hmX) fun stY mY hpXY hp1Y hEY hmY =>
          hFreeSt fin stY exX hbX envX mY hfc (hpXY.2 stRaw' 216 tokS' hStNeCx hStL) hp1Y hEY
            (by fperm hmY)
  -- Malloc #3 (`opsRaw'`, 56 B)
  let F2 := region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
    region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
    envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆
    lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F
  refine lkDecodeInv_mheap_malloc ⟨by decide, st2, rts0, F2,
    by dsimp only [F2]; fperm hm2e,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hpO' : LkDecodePreservesOn st2 stO rts0 (fun q => q = ctxRaw' ∨ q = stRaw' ∨ Keep q) :=
        LkDecodePreservesOn.of_preservesRoots hpO
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := fun q => q = ctxRaw' ∨ q = stRaw' ∨ Keep q) hE2
          (fun _ hq => by dsimp only [rts0, bagAdd]; omega)
          (Or.inr (Or.inr (Or.inl rfl))) hpO'
      have hmO' : (lkDecodeModel.inv rt stO (bagAdd bagEmpty rts0) ⋆
          region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
          envData.mem stO envRaw ⋆ HookInv stO hBag ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mO := by
        rw [bagAdd_empty_left]; dsimp only [F2] at hmO
        have te := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
          (by fperm hmO : (envData.mem st2 envRaw ⋆ _) mO)
        have th := hHookStep hpO (by fperm te : (HookInv st2 hBag ⋆ _) mO)
        fperm th
      exact hFreeCtxSt 15#32 stO bagEmpty hBag envData mO (Or.inr (Or.inl rfl))
        (hpO.2 stRaw' 216 tokS' hStLive2) (hpO.2 ctxRaw' 40 tokC' hCxLive2)
        (hpO'.mono (fun _ hq => by dsimp only [rts0, bagAdd]; omega) fun _ h => h) hEO hmO',
    fun opsRaw' st3 tokO' m3 hopsNe hp23 hOpLive3 hOpFresh3 hm3 => ?_⟩
  dsimp only; rw [ite_eq_right hopsNe]
  have h56 : (56#64 : BitVec 64).toNat = 56 := rfl
  rw [h56] at hOpLive3 hm3
  have hStLive3 : lkDecodeModel.rawLive st3 stRaw' 216 tokS' := hp23.2 stRaw' 216 tokS' hStLive2
  have hCxLive3 : lkDecodeModel.rawLive st3 ctxRaw' 40 tokC' := hp23.2 ctxRaw' 40 tokC' hCxLive2
  have hStNeOp : stRaw' ≠ opsRaw' := hOpFresh3 stRaw' 216 tokS' hStLive2
  have hCxNeOp : ctxRaw' ≠ opsRaw' := hOpFresh3 ctxRaw' 40 tokC' hCxLive2
  have hE3 : EnvInv st3 envRaw envData :=
    hEnvPres (KR := fun _ => True) hE2 (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp23)
  have hm3e : (lkDecodeModel.inv rt st3 rts0 ⋆
      region stRaw' 216 ⋆ envData.mem st3 envRaw ⋆
      (HookInv st3 hBag ⋆ region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
       region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
       lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
       lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)) m3 := by
    dsimp only [F2] at hm3
    have te := envData.preserve (st' := st3) (fun _ _ _ hl => hp23.2 _ _ _ hl)
      (by fperm hm3 : (envData.mem st2 envRaw ⋆ _) m3)
    have th := hHookStep hp23 (by fperm te : (HookInv st2 hBag ⋆ _) m3)
    fperm th
  -- Cleanup helper 3: free `opsRaw'` → `ctxRaw'` → `stRaw'` → return `fin`!
  have hFreeOpsCtxSt : ∀ (fin : BitVec 32) (stX : DecodeSt) (exX hBagX : Bag)
      (envX : LkDecodeEnvData) (mX : Mem 64),
      FinCond fin → lkDecodeModel.rawLive stX stRaw' 216 tokS' →
      lkDecodeModel.rawLive stX ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive stX opsRaw' 56 tokO' →
      LkDecodePreservesOn st3 stX restRoots
        (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨ Keep q) →
      EnvInv stX envRaw envX →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd envX.bag (bagAdd hBagX restRoots))) ⋆
        region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
        envX.mem stX envRaw ⋆ HookInv stX hBagX ⋆
        lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, opsRaw', ()) (fun () mY =>
        lkCps c0MheapFreeSpec (rt, ctxRaw', ()) (fun () mZ =>
          lkCps c0MheapFreeSpec (rt, stRaw', ())
            (fun () mW => sfWriteOptU32 outErr fin mW fun mV => Q (fin, ()) mV) mZ) mY) mX :=
    fun fin stX exX hbX envX mX hfc hStL hCxL hOpL hp3X hEX hmX =>
      freeRawBlock_pres_env_hook_w (exX := exX) (hBagX := hbX)
        (Rest := region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)
        hEnvPres hHookLocal (hp23.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
        hOpFresh3 hp3X hOpL hEX (by fperm hmX) fun stY mY hpXY hp2Y hEY hmY =>
          hFreeCtxSt fin stY exX hbX envX mY hfc (hpXY.2 stRaw' 216 tokS' hStNeOp hStL)
            (hpXY.2 ctxRaw' 40 tokC' hCxNeOp hCxL) hp2Y hEY (by fperm hmY)
  -- Real `lk_tc_state_init` (`lkTcStateInitExtSpec` via owned-cache + owned-`ngPfx`
  -- `lkTcStateInitExt_decode_owned`, handling BOTH `46`-B and `32`-B OOM rollback!)
  refine lkTcStateInitExt_decode_owned hm3e
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := fun _ => True) hE3 (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
          (LkDecodePreservesOn.of_preservesRoots hpO)
      have hmO' : (lkDecodeModel.inv rt stO (bagAdd exO rts0) ⋆
          region opsRaw' 56 ⋆ lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
          region ctxRaw' 40 ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
          region stRaw' 216 ⋆ lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
          envData.mem stO envRaw ⋆ HookInv stO hBag ⋆
          lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F) mO := by
        have th := hHookStep hpO (by fperm hmO : (HookInv st3 hBag ⋆ _) mO); fperm th
      exact hFreeOpsCtxSt 15#32 stO exO hBag envData mO (Or.inr (Or.inl rfl))
        (hpO.2 stRaw' 216 tokS' hStLive3) (hpO.2 ctxRaw' 40 tokC' hCxLive3)
        (hpO.2 opsRaw' 56 tokO' hOpLive3)
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega))
        hEO hmO')
    (fun nm st4 m4 hp34 hNm4 hm4 => ?_)
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  -- Enter `lk_sf_ad_add_inductive_run` via `lkSfAdAddInductiveRunSpec_total_safe`!
  let indTc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)
  have hStLive4 : lkDecodeModel.rawLive st4 stRaw' 216 tokS' := hp34.2 stRaw' 216 tokS' hStLive3
  have hCxLive4 : lkDecodeModel.rawLive st4 ctxRaw' 40 tokC' := hp34.2 ctxRaw' 40 tokC' hCxLive3
  have hOpLive4 : lkDecodeModel.rawLive st4 opsRaw' 56 tokO' := hp34.2 opsRaw' 56 tokO' hOpLive3
  have hE4 : EnvInv st4 envRaw envData :=
    hEnvPres (KR := fun _ => True) hE3 (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp34)
  have hIndTc4 : IndTcInv st4 stRaw' envRaw indTc0 := hIndTcInit stRaw' nm st4 envData.ver hNm4
  have hp04 : LkDecodePreservesOn st st4 restRoots Keep :=
    LkDecodePreservesOn.of_preservesRoots
      (((hp01.trans hp12).trans (hp23.trans hp34)).mono
        fun _ hq => by dsimp only [rts0, bagAdd]; omega)
  have hm4h := hHookStep hp34 (by fperm hm4 : (HookInv st3 hBag ⋆ _) m4)
  refine lkSfAdAddInductiveRunSpec_total_safe hRo hEnvPres hHookLocal hHookBase
    hStLive4 hCxLive4 hOpLive4 hE4 hIndTc4
    (fun m5 K hm5 hK => hAddIndSafe stRaw' ctxRaw' opsRaw' tokS' tokC' tokO' st4 bagEmpty indTc0
      m5 K hParNe hRtNe hEnvNe hstNe hcxNe hopsNe hStLive4 hCxLive4 hOpLive4 hp04 hE4 hIndTc4
      hm5 hK)
    (by dsimp only [rts0] at hm4h; fperm hm4h)
    fun irc innerErr st6 ex6 hb' e' m7 hRc hSL6 hCL6 hOL6 hp46 hE6 hm7 => ?_
  have hp34' : LkDecodePreservesOn st3 st4 restRoots
      (fun q => q = opsRaw' ∨ q = ctxRaw' ∨ q = stRaw' ∨ Keep q) :=
    LkDecodePreservesOn.of_preservesRoots
      (hp34.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
  exact hFreeOpsCtxSt (lkSfResolveIndErr irc innerErr) st6 ex6 hb' e' m7
    (Or.inr (Or.inr ⟨irc, innerErr, hRc, rfl⟩)) hSL6 hCL6 hOL6 (hp34'.trans hp46) hE6 hm7

/-! ## 3. End-to-End Compiled Composition & `.inductDecl` Branch of `SfDeclStepTotalSafe` -/

/-- **End-to-End Real Compiled `Func.wpRoInd` Theorem for `lk_sf_ad_add_inductive.body`**
composing Deliverable 1 (`lkSfAdAddInductiveSpec_total_safe` + `lk_sf_ad_add_inductive_wp` +
`lk_sf_ad_add_inductive_run_wp`) AND Deliverable 2 (`lkEnvAddInductiveSpec_total_safe_any`,
parameterized over arbitrary `allowNested : Bool`) directly on compiled C0! -/
theorem lk_sf_ad_add_inductive_compiled_total_safe (ro : RoState) (Γ Γc : Env) (Ψ : CodeSpecEnv)
    {allowNested : Bool}
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hStInit : Γ.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hRun : Γ.Has "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec
        (lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc))))
    (hAiM : SpecMono (lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)))
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {IndTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {rt pool envRaw parentCtx declPtr outErr pH pM pF pSt pW pI pC pS pT pD : BitVec 64}
    {pLe pPad : BitVec 32} {d : LkDecl}
    {st : DecodeSt} {envData : LkDecodeEnvData} {hBag restRoots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hRo : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hEnv : EnvInv st envRaw envData)
    (hEnvPres : ∀ {stA stB : DecodeSt} {eD : LkDecodeEnvData} {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hIndTcInit : ∀ (stRaw' nm : BitVec 64) (stI : DecodeSt) (ver : BitVec 64),
      lkDecodeModel.denName stI nm lkKernelFreshName →
      IndTcInv stI stRaw' envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ver)))
    (hHookLocal : SfHookInvLocal restRoots HookInv)
    (hHookBase : ∀ stA hb mH q, HookInv stA hb mH → KeepRawHook q → q ∈ mH)
    (hDecl : declPtr = 0#64 ∨ (lkDecodeModel.denDecl st declPtr d ∧ 0 < restRoots declPtr))
    (hNestedSafe : ∀ (stRaw' ctxRaw' : BitVec 64), stRaw' ≠ 0#64 → ctxRaw' ≠ 0#64 →
      SfAddIndNestedMemSafe Γc allowNested EnvInv IndTcInv IndStMem NestedStMem rt pool envRaw
        stRaw' ctxRaw' pH pM pF KeepRawHook S_st S_noNest S_unif S_indNew)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
      envData.mem st envRaw ⋆ HookInv st hBag ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
      sfOptErrSlot outErr ⋆ F) m)
    (hQ : ∀ (fin : BitVec 32) (st' : DecodeSt) (ex' hBag' : Bag) (envData' : LkDecodeEnvData)
        (m' : Mem 64),
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = parentCtx ∨ KeepRawHook q ∨ ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag (bagAdd hBag' restRoots))) ⋆
        envData'.mem st' envRaw ⋆ HookInv st' hBag' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
        sfOptErrVal outErr fin ⋆ F) m' →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        envData'.mem st' envRaw ⋆ HookInv st' hBag' ⋆ lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆
        sfOptErrVal outErr fin ⋆ F) m' →
      (∃ regs' live' Rmh, (MultiHeapInv rt regs' live' ⋆ Rmh) m') →
      Q (fin, ()) m') :
    Func.wpRoInd ro Γ Ψ lk_sf_ad_add_inductive.body
      (parentCtx, rt, pool, envRaw, declPtr, outErr, ()) m Q X := by
  refine lk_sf_ad_add_inductive_wp ro Γ Ψ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono
    (lkSfAdAddInductiveRunSpec_mono_w lkTcStateDestroyExtSpec_mono c0MheapFreeSpec_mono_d2 hAiM)
    hMal hFree hStInit hRun (parentCtx, rt, pool, envRaw, declPtr, outErr, ()) m Q X ?_
  refine lkSfAdAddInductiveSpec_total_safe (RcPost := fun _ => True) hRo hEnv hEnvPres hIndTcInit
    hHookLocal hHookBase ?_ hm fun fin st' ex' hb' e' m' _ hp hE hm' hTz hMh =>
      hQ fin st' ex' hb' e' m' hp hE hm' hTz hMh
  intro stRaw' ctxRaw' opsRaw' tokS' tokC' tokO' st4 ex4 indTc0 m4 K _ _ _ hstNe hcxNe _
    _ _ _ hp04 hE4 hIndTc4 Fcall hm4 hK
  have hDecl4 : declPtr = 0#64 ∨
      (lkDecodeModel.denDecl st4 declPtr d ∧ 0 < (bagAdd hBag (bagAdd ex4 restRoots)) declPtr) := by
    rcases hDecl with rfl | ⟨hd, hr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hp04.1 declPtr (.decl d) hr hd, by dsimp only [bagAdd]; omega⟩
  obtain ⟨mL4, mH4, huH, hdH, hL4, hH4⟩ := sep_iff.mp (by fperm hm4 :
    ((lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
        (bagAdd hBag (bagAdd ex4 restRoots)))) ⋆
      envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt pool envRaw ⋆
      lkSfCtxMem ctxRaw' stRaw' pH pM pF 0#32 0#32 ⋆ Fcall) ⋆ HookInv st4 hBag) m4)
  have hm4Eq : (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
        (bagAdd hBag (bagAdd ex4 restRoots)))) ⋆
      envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt pool envRaw ⋆
      lkSfCtxMem ctxRaw' stRaw' pH pM pF 0#32 0#32 ⋆ (Eq mH4 ⋆ Fcall)) m4 := by
    have t := sep_iff.mpr ⟨mL4, mH4, huH, hdH, hL4, rfl⟩; fperm t
  have hOpsInF4 : opsRaw' = 0#64 ∨ ∀ mF, (Eq mH4 ⋆ Fcall) mF →
      ∃ pW' pI' pC' pS' pT' pD' ctxO Ro,
        (lkSfIndTcOpsMem opsRaw' pW' pI' pC' pS' pT' pD' ctxO ⋆ Ro) mF :=
    Or.inr fun mF hmF => by
      obtain ⟨mH', mFc, huF, hdF, _, hFc⟩ := sep_iff.mp hmF
      dsimp only [Fcall] at hFc
      exact ⟨pW, pI, pC, pS, pT, pD, ctxRaw', _,
        by have t := sep_iff.mpr ⟨mH', mFc, huF, hdF, rfl, hFc⟩; fperm t⟩
  refine lkEnvAddInductiveSpec_total_safe_any (hNestedSafe stRaw' ctxRaw' hstNe hcxNe)
    hE4 hIndTc4 hDecl4 hOpsInF4 hm4Eq
    fun irc _ st5 ex5 e' indTc' innerErr m5 _ _ hp45 hE5 hTc5 hm5 _ _ => ?_
  have hH5 : HookInv st5 hBag mH4 :=
    hHookLocal hH4 (hp45.mono
      (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (fun q hq => Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
        sep_mem_of_left hmF fun _ hEq => hEq ▸ hq)))))
  have hp45' : LkDecodePreservesOn st4 st5 (bagAdd ex4 restRoots)
      (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
        KeepRawHook q ∨ ∀ mF, Fcall mF → q ∈ mF) :=
    hp45.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun q hq => by
      rcases hq with rfl | rfl | rfl | rfl | hHk | hFc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by fperm hmF : (Fcall ⋆ Eq mH4) _) fun _ hf =>
            sep_mem_of_left (by dsimp only [Fcall] at hf; fperm hf :
              (lkSfIndTcOpsMem q pW pI pC pS pT pD ctxRaw' ⋆
               (lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆
                lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
                lkDecodeModel.rawSlack q 56 tokO' ⋆
                lkSfCtxMem parentCtx pSt pH pM pF pLe pPad ⋆ sfOptErrSlot outErr ⋆ F)) _)
              fun _ ho => lkSfIndTcOpsMem_mem_base_w ho)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hHk)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by fperm hmF : (Fcall ⋆ Eq mH4) _) hFc)))
  have hm5' : (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd e'.bag
        (bagAdd indTc'.bag (bagAdd hBag (bagAdd ex4 restRoots))))) ⋆
      e'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt pool envRaw ⋆
      lkSfCtxMem ctxRaw' stRaw' pH pM pF innerErr 0#32 ⋆ HookInv st5 hBag ⋆ Fcall) m5 := by
    have t := sep_mono (P := Eq mH4) (fun _ h => h ▸ hH5) (by fperm hm5); fperm t
  exact hK irc st5 ex5 hBag e' indTc' innerErr m5 trivial hp45' hE5 hTc5 hm5'

/-- **Full `.inductDecl` Branch (`lkSfCheckDeclHooksSpec_induct_total_safe`)**:
proves total no-UB memory-safe termination of REAL `lkSfCheckDeclHooksSpec` → `lk_env_add_decl` →
`lean__add_decl` (`tag = 6#32`) → `lean__add_decl_tc_add_inductive` → `Ψ pAI`
(`lk_sf_ad_add_inductive` → `lk_sf_ad_add_inductive_run` → `S_addInd`) for ANY decoded
`.inductDecl`, discharging `UnivArenaTotalSafetyWpLoop.SfDeclStepTotalSafe`'s exact postcondition
across BOTH Plain (`sfPlainHookInv`) and Mode-V (`lkDecodeModeVBlkInv`) hooks! -/
theorem lkSfCheckDeclHooksSpec_induct_total_safe {ro : RoState} {Ψ : CodeSpecEnv}
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv IndTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {rt hooks envRaw stRaw declPtr pChk pES pIP pDE pAI pW pI pC pS pT pD : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isUnsafe : Bool}
    {st : DecodeSt} {restRoots hBag : Bag}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {F_frame : Mem 64 → Prop} {m : Mem 64}
    (hRoAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hRoInd : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hPsiInd : ∀ xs mx Qx Xx,
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)
        xs mx Qx Xx →
      Ψ pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Qx Xx)
    (hEnvPres : ∀ {stA stB : DecodeSt} {eD : LkDecodeEnvData} {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hTcLoc : SfMvTcInvLocal rt stRaw TcInv)
    (hIndTcInit : ∀ (stRaw' nm : BitVec 64) (stI : DecodeSt) (ver : BitVec 64),
      lkDecodeModel.denName stI nm lkKernelFreshName →
      IndTcInv stI stRaw' envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ver)))
    (hHookLocal : SfHookInvLocal restRoots HookInv)
    (hHookBase : ∀ stA hb mH q, HookInv stA hb mH → KeepRawHook q → q ∈ mH)
    (hAddIndSafe : ∀ (ctxOuter opsOuter stRaw' ctxRaw' opsRaw' : BitVec 64)
        (tokS' tokC' tokO' : Nat)
        (st4 : DecodeSt) (ex4 : Bag) (indTc0 : LkDecodeTcStateData) (m4 : Mem 64) (K : Post [i32])
        (Fouter : Mem 64 → Prop),
      ctxOuter ≠ 0#64 → rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 →
      stRaw' ≠ 0#64 → ctxRaw' ≠ 0#64 → opsRaw' ≠ 0#64 →
      TcInv st stRaw envRaw tcData →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isUnsafe) →
      0 < restRoots declPtr →
      lkDecodeModel.rawLive st4 stRaw' 216 tokS' →
      lkDecodeModel.rawLive st4 ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive st4 opsRaw' 56 tokO' →
      LkDecodePreservesOn st st4 (bagAdd tcData.bag restRoots)
        (fun q => q = envRaw ∨ q = ctxOuter ∨ KeepRawHook q ∨ ∀ mF, Fouter mF → q ∈ mF) →
      EnvInv st4 envRaw envData → IndTcInv st4 stRaw' envRaw indTc0 →
      let Fcall := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
        lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32 ⋆
        sfOptErrSlot (opsOuter + 48#64) ⋆ Fouter
      (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
          (bagAdd hBag (bagAdd ex4 (bagAdd tcData.bag restRoots))))) ⋆
        envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw' stRaw' hooks 0#64 0#64 0#32 0#32 ⋆ HookInv st4 hBag ⋆ Fcall) m4 →
      (∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 hBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (innerErr : BitVec 32)
          (m5 : Mem 64),
        LkDecodePreservesOn st4 st5 (bagAdd ex4 (bagAdd tcData.bag restRoots))
          (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            KeepRawHook q ∨ ∀ mF, Fcall mF → q ∈ mF) →
        EnvInv st5 envRaw envData' → IndTcInv st5 stRaw' envRaw indTc' →
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd envData'.bag
            (bagAdd indTc'.bag (bagAdd hBag' (bagAdd ex4 (bagAdd tcData.bag restRoots)))))) ⋆
          envData'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw' stRaw' hooks 0#64 0#64 innerErr 0#32 ⋆ HookInv st5 hBag' ⋆ Fcall) m5 →
        K (irc, ()) m5) →
      S_addInd (rt, 0#64, envRaw, declPtr, opsRaw', ()) m4 K (fun _ _ _ _ => False))
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st stRaw envRaw tcData)
    (hDen : lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isUnsafe))
    (hInR : 0 < restRoots declPtr)
    (hm : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      HookInv st hBag ⋆ F_frame) m) :
    lkCps (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut)))
      (rt, 0#64, stRaw, declPtr, 1#32, hooks, ())
      (fun (_rc, ()) m' =>
        ∃ (st' : DecodeSt) (ex' hBag' : Bag)
          (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          EnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
            HookInv st' hBag' ⋆ F_frame) m') m := by
  let Qstep : Post [i32] := fun (_rc, ()) m' =>
    ∃ (st' : DecodeSt) (ex' hBag' : Bag)
      (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
      EnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
        envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
        HookInv st' hBag' ⋆ F_frame) m'
  let restTc := bagAdd tcData.bag restRoots
  have hHookLocTc : SfHookInvLocal restTc HookInv := fun hH hp =>
    hHookLocal hH (hp.mono (fun _ hq => by dsimp only [restTc, bagAdd] at hq ⊢; omega) fun _ h => h)
  -- Tighten `tcData.mem` to `Eq mTc` so every raw cache buffer in `tcData` is preserved across
  -- `malloc`, `lk_sf_ad_add_inductive`, and `free`!
  obtain ⟨mTc, mOther, huTc, hdTc, hTcM, hOther⟩ := sep_iff.mp (by fperm hm :
    (tcData.mem st stRaw rt 0#64 envRaw ⋆
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
       envData.mem st envRaw ⋆ HookInv st hBag ⋆ F_frame)) m)
  have hStInTc : stRaw ∈ mTc := lkDecodeTcStateData_mem_base_w hTcM
  let KeepTc := fun q => q = envRaw ∨ KeepRawHook q ∨ ∀ mF, (Eq mTc ⋆ F_frame) mF → q ∈ mF
  have hFinish : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' hb' : Bag) (e' : LkDecodeEnvData)
      (m' : Mem 64),
      LkDecodePreservesOn st st' restTc KeepTc → EnvInv st' envRaw e' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd e'.bag (bagAdd hb' restTc))) ⋆
        e'.mem st' envRaw ⋆ HookInv st' hb' ⋆ (Eq mTc ⋆ F_frame)) m' →
      Qstep (rc, ()) m' := fun rc st' ex' hb' e' m' hp hE hm' => by
    have hInTc : ∀ q, q ∈ mTc → KeepTc q := fun q hq =>
      Or.inr (Or.inr fun _ hmF => sep_mem_of_left hmF fun _ hEq => hEq ▸ hq)
    have hTcM' : tcData.mem st' stRaw rt 0#64 envRaw mTc :=
      lkDecodeTcStateData_preserve_on hTcM fun q sz tk hq hl => hp.2 q sz tk (hInTc q hq) hl
    have hTc' : TcInv st' stRaw envRaw tcData :=
      hTcLoc hTcM hTc (hp.mono (fun _ hq => by dsimp only [restTc, bagAdd]; omega) hInTc)
    have hpOut : LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) :=
      hp.mono (fun _ hq => by dsimp only [restTc, bagAdd] at hq ⊢; omega) fun q hq => by
        rcases hq with rfl | rfl | hHk | hFf
        · exact Or.inl rfl
        · exact hInTc q hStInTc
        · exact Or.inr (Or.inl hHk)
        · exact Or.inr (Or.inr fun _ hmF =>
            sep_mem_of_left (by fperm hmF : (F_frame ⋆ Eq mTc) _) hFf)
    have hBagEq : bagAdd ex' (bagAdd e'.bag (bagAdd hb' restTc)) =
        bagAdd ex' (bagAdd e'.bag (bagAdd tcData.bag (bagAdd hb' restRoots))) := by
      funext q; dsimp only [restTc, bagAdd]; omega
    rw [hBagEq] at hm'
    have hmFin := sep_mono (P := Eq mTc) (fun _ h => h ▸ hTcM') (by fperm hm')
    exact ⟨st', ex', hb', e', tcData, hpOut, hE, hTc', by fperm hmFin⟩
  -- Unfold `lkSfCheckDeclHooksSpec`!
  dsimp only [lkSfCheckDeclHooksSpec, lkCps]
  have hNotNull : ¬(rt = 0#64 ∨ stRaw = 0#64) := fun h => h.elim hrtNe hstNe
  rw [ite_eq_right hNotNull]
  -- Expose `cell64 (stRaw + 16#64) envRaw` and `cell64 (envRaw + 48#64) 0#64` (`upstream_env`)!
  have hReadCells : ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆
      (if envRaw = 0#64 then emp else cell64 (envRaw + 48#64) 0#64) ⋆ R0) m := by
    rw [ite_eq_right henvNe]
    obtain ⟨m1, m2, hu1, hd1, hE1, hR1⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
         HookInv st hBag ⋆ F_frame))) m)
    obtain ⟨Re, hUpE⟩ := lkDecodeEnvData_upEnv_cell_w (R := emp) (by rw [sep_emp]; exact hE1)
    obtain ⟨Rs, hStE⟩ : ∃ Rs, (cell64 (stRaw + 16#64) envRaw ⋆ Rs) m2 :=
      ⟨_, by unfold LkDecodeTcStateData.mem at hR1; fperm hR1⟩
    have hComb := sep_iff.mpr ⟨m1, m2, hu1, hd1, hUpE, hStE⟩
    exact ⟨_, by fperm hComb⟩
  obtain ⟨R0, hR0⟩ := hReadCells
  refine ⟨envRaw, 0#64, R0, hR0, ?_⟩
  by_cases hBadDecl : envRaw = 0#64 ∨ declPtr = 0#64 ∨ (0#64 : BitVec 64) ≠ 0#64
  · rw [ite_eq_left hBadDecl]
    exact ⟨st, bagEmpty, hBag, envData, tcData, LkDecodePreservesOn.refl _ _ _, hEnv, hTc,
      by rw [bagAdd_empty_left]; exact hm⟩
  rw [ite_eq_right hBadDecl]
  have hDeclNe : declPtr ≠ 0#64 := fun h => hBadDecl (Or.inr (Or.inl h))
  let rts0 := bagAdd envData.bag (bagAdd hBag restTc)
  have hmEq0 : (lkDecodeModel.inv rt st rts0 ⋆
      (envData.mem st envRaw ⋆ HookInv st hBag ⋆ (Eq mTc ⋆ F_frame))) m := by
    have hB0 : bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots)) = rts0 := by
      funext q; dsimp only [rts0, restTc, bagAdd]; omega
    rw [hB0] at hOther
    have t := sep_iff.mpr ⟨mTc, mOther, huTc, hdTc, rfl, hOther⟩; fperm t
  have hHookStep : ∀ {stA stB : DecodeSt} {P : Mem 64 → Prop} {mx : Mem 64},
      lkDecodeModel.PreservesRoots stA stB rts0 →
      (HookInv stA hBag ⋆ P) mx → (HookInv stB hBag ⋆ P) mx := fun hp hx =>
    sep_mono (fun _ hH => hHookLocTc hH
      (LkDecodePreservesOn.of_preservesRoots
        (hp.mono fun _ hq => by dsimp only [rts0, bagAdd] at hq ⊢; omega))) hx
  -- Malloc #1 (`ctxOuter`, 40 B)
  let Fm0 := envData.mem st envRaw ⋆ HookInv st hBag ⋆ (Eq mTc ⋆ F_frame)
  refine lkDecodeInv_mheap_malloc ⟨by decide, st, rts0, Fm0, by dsimp only [Fm0]; exact hmEq0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hpO' : LkDecodePreservesOn st stO rts0 KeepTc :=
        LkDecodePreservesOn.of_preservesRoots hpO
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := KeepTc) hEnv (fun _ hq => by dsimp only [rts0, bagAdd]; omega)
          (Or.inl rfl) hpO'
      dsimp only [Fm0] at hmO
      have te := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
        (by fperm hmO : (envData.mem st envRaw ⋆ _) mO)
      have th := hHookStep hpO (by fperm te : (HookInv st hBag ⋆ _) mO)
      exact hFinish 15#32 stO bagEmpty hBag envData mO
        (hpO'.mono (fun _ hq => by dsimp only [rts0, bagAdd]; omega) fun _ h => h) hEO
        (by rw [bagAdd_empty_left]; fperm th),
    fun ctxOuter st1 tokCO m1 hcxNe hp01 hCxLive1 hCxFresh1 hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hcxNe]
  have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
  rw [h40] at hCxLive1 hm1
  have hE1 : EnvInv st1 envRaw envData :=
    hEnvPres (KR := fun _ => True) hEnv (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp01)
  have hm1e : (lkDecodeModel.inv rt st1 rts0 ⋆
      region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
      envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆ (Eq mTc ⋆ F_frame)) m1 := by
    dsimp only [Fm0] at hm1
    have te := envData.preserve (st' := st1) (fun _ _ _ hl => hp01.2 _ _ _ hl)
      (by fperm hm1 : (envData.mem st envRaw ⋆ _) m1)
    have th := hHookStep hp01 (by fperm te : (HookInv st hBag ⋆ _) m1)
    fperm th
  have hFreeCtx : ∀ (rc : BitVec 32) (stX : DecodeSt) (exX hbX : Bag) (eX : LkDecodeEnvData)
      (mX : Mem 64),
      lkDecodeModel.rawLive stX ctxOuter 40 tokCO →
      LkDecodePreservesOn st1 stX restTc (fun q => q = ctxOuter ∨ KeepTc q) →
      EnvInv stX envRaw eX →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd eX.bag (bagAdd hbX restTc))) ⋆
        region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
        eX.mem stX envRaw ⋆ HookInv stX hbX ⋆ (Eq mTc ⋆ F_frame)) mX →
      lkCps c0MheapFreeSpec (rt, ctxOuter, ()) (fun () mY => Qstep (rc, ()) mY) mX :=
    fun rc stX exX hbX eX mX hCL hp1X hEX hmX =>
      freeRawBlock_pres_env_hook_w (exX := exX) (hBagX := hbX) (Rest := Eq mTc ⋆ F_frame)
        hEnvPres hHookLocTc (hp01.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
        hCxFresh1 hp1X hCL hEX (by fperm hmX) fun stY mY _ hp0Y hEY hmY =>
          hFinish rc stY exX hbX eX mY hp0Y hEY (by fperm hmY)
  -- Malloc #2 (`opsOuter`, 56 B)
  let Fm1 := region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
    envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆ (Eq mTc ⋆ F_frame)
  refine lkDecodeInv_mheap_malloc ⟨by decide, st1, rts0, Fm1, by dsimp only [Fm1]; fperm hm1e,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hpO' : LkDecodePreservesOn st1 stO rts0 (fun q => q = ctxOuter ∨ KeepTc q) :=
        LkDecodePreservesOn.of_preservesRoots hpO
      have hEO : EnvInv stO envRaw envData :=
        hEnvPres (KR := fun q => q = ctxOuter ∨ KeepTc q) hE1
          (fun _ hq => by dsimp only [rts0, bagAdd]; omega) (Or.inr (Or.inl rfl)) hpO'
      dsimp only [Fm1] at hmO
      have te := envData.preserve (st' := stO) (fun _ _ _ hl => hpO.2 _ _ _ hl)
        (by fperm hmO : (envData.mem st1 envRaw ⋆ _) mO)
      have th := hHookStep hpO (by fperm te : (HookInv st1 hBag ⋆ _) mO)
      exact hFreeCtx 15#32 stO bagEmpty hBag envData mO (hpO.2 ctxOuter 40 tokCO hCxLive1)
        (hpO'.mono (fun _ hq => by dsimp only [rts0, bagAdd]; omega) fun _ h => h) hEO
        (by rw [bagAdd_empty_left]; fperm th),
    fun opsOuter st2 tokOO m2 hopsNe hp12 hOpLive2 hOpFresh2 hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hopsNe]
  have h56 : (56#64 : BitVec 64).toNat = 56 := rfl
  rw [h56] at hOpLive2 hm2
  have hCxLive2 : lkDecodeModel.rawLive st2 ctxOuter 40 tokCO := hp12.2 ctxOuter 40 tokCO hCxLive1
  have hCxNeOp : ctxOuter ≠ opsOuter := hOpFresh2 ctxOuter 40 tokCO hCxLive1
  have hE2 : EnvInv st2 envRaw envData :=
    hEnvPres (KR := fun _ => True) hE1 (fun _ hq => by dsimp only [rts0, bagAdd]; omega) trivial
      (LkDecodePreservesOn.of_preservesRoots hp12)
  have hm2e : (lkDecodeModel.inv rt st2 rts0 ⋆
      region opsOuter 56 ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
      region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
      envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆ (Eq mTc ⋆ F_frame)) m2 := by
    dsimp only [Fm1] at hm2
    have te := envData.preserve (st' := st2) (fun _ _ _ hl => hp12.2 _ _ _ hl)
      (by fperm hm2 : (envData.mem st1 envRaw ⋆ _) m2)
    have th := hHookStep hp12 (by fperm te : (HookInv st1 hBag ⋆ _) m2)
    fperm th
  have hFreeOpsCtx : ∀ (rc : BitVec 32) (stX : DecodeSt) (exX hbX : Bag) (eX : LkDecodeEnvData)
      (mX : Mem 64),
      lkDecodeModel.rawLive stX ctxOuter 40 tokCO →
      lkDecodeModel.rawLive stX opsOuter 56 tokOO →
      LkDecodePreservesOn st2 stX restTc (fun q => q = opsOuter ∨ q = ctxOuter ∨ KeepTc q) →
      EnvInv stX envRaw eX →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd eX.bag (bagAdd hbX restTc))) ⋆
        region opsOuter 56 ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
        region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
        eX.mem stX envRaw ⋆ HookInv stX hbX ⋆ (Eq mTc ⋆ F_frame)) mX →
      lkCps c0MheapFreeSpec (rt, opsOuter, ()) (fun () mY =>
        lkCps c0MheapFreeSpec (rt, ctxOuter, ()) (fun () mZ => Qstep (rc, ()) mZ) mY) mX :=
    fun rc stX exX hbX eX mX hCL hOL hp2X hEX hmX =>
      freeRawBlock_pres_env_hook_w (exX := exX) (hBagX := hbX)
        (Rest := region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆ (Eq mTc ⋆ F_frame))
        hEnvPres hHookLocTc (hp12.mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
        hOpFresh2 hp2X hOL hEX (by fperm hmX) fun stY mY hpXY hp1Y hEY hmY =>
          hFreeCtx rc stY exX hbX eX mY (hpXY.2 ctxOuter 40 tokCO hCxNeOp hCL)
            hp1Y hEY (by fperm hmY)
  -- Populate `ctxOuter` & `opsOuter` and enter `lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ ...)`!
  obtain ⟨c0, c1, c2, c3, c4, c5, hm2c⟩ := sfRegion40_to_lkSfCtxMem (ctx := ctxOuter) (m := m2)
    (by fperm hm2e)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2co⟩ := sfRegion56_to_lkAddDeclTcOpsMem_w
    (ops := opsOuter) (m := m2) (by fperm hm2c)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, _,
    hRoAd.1, hRoAd.2.1, hRoAd.2.2.1, hRoAd.2.2.2.1, hRoAd.2.2.2.2, by fperm hm2co,
    fun m3 hm3 => ?_⟩
  dsimp only [lkCWrapVoidSpec, Env.QuotProofs.lkCps, lkLeanAddDeclSpec,
    lkLeanAddDeclDispatchSpec, lkCps]
  have hNotNull3 : ¬(rt = 0#64 ∨ envRaw = 0#64 ∨ declPtr = 0#64) :=
    fun h => h.elim hrtNe (fun h2 => h2.elim henvNe hDeclNe)
  rw [ite_eq_right hNotNull3]
  -- Read `declPtr` tag = `6#32` (`LK_DECL_INDUCT`) and boxedness (`isTaggedScalar = false`)!
  have hDen2 : lkDecodeModel.denDecl st2 declPtr (.inductDecl lps np tys isUnsafe) :=
    (hp01.trans hp12).1 declPtr (.decl (.inductDecl lps np tys isUnsafe))
      (by dsimp only [rts0, restTc, bagAdd]; omega) hDen
  obtain ⟨_, hScF, ⟨hdr, Rh, hHdr3, hTag6⟩, _⟩ :=
    lkDecodeInv_decl_induct_fields (st := st2) (roots := rts0) (by fperm hm3) hDen2
  -- Discharge `lkObjTagSpec (declPtr, ())` → `k = 6#32` → `lkTcAddInductiveSpec Ψ`!
  dsimp only [lkObjTagSpec]
  rw [ite_eq_right (by rw [hScF]; decide)]
  refine ⟨hdr, _, hHdr3, ?_⟩
  have hTag32 : hdr.tag.setWidth 32 = 6#32 := by rw [hTag6]; decide
  rw [hTag32, ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hScF]; decide),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 3#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 5#32),
      ite_eq_left rfl]
  -- Enter `lkTcAddInductiveSpec Ψ`!
  dsimp only [lkTcAddInductiveSpec]
  rw [ite_eq_right hopsNe]
  refine ⟨pAI, _, by unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  by_cases hpAI0 : pAI = 0#64
  · rw [ite_eq_left hpAI0]
    have hm3r : (lkDecodeModel.inv rt st2 (bagAdd bagEmpty rts0) ⋆
        region opsOuter 56 ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
        region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
        envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆ (Eq mTc ⋆ F_frame)) m3 := by
      rw [bagAdd_empty_left]
      have t1 := sep_mono (P := lkAddDeclTcOpsMem opsOuter pChk pES pIP pDE pAI ctxOuter 0#32 0#32)
        (fun _ ho => lkAddDeclTcOpsMem_to_region ho) (by fperm hm3)
      have t2 := sep_mono (P := lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32)
        (fun _ hc => lkSfCtxMem_to_region hc) (by fperm t1)
      fperm t2
    exact hFreeOpsCtx 13#32 st2 bagEmpty hBag envData m3 hCxLive2 hOpLive2
      (LkDecodePreservesOn.refl _ _ _) hE2 hm3r
  rw [ite_eq_right hpAI0]
  let opsPre : Mem 64 → Prop :=
    cell64 opsOuter pChk ⋆ cell64 (opsOuter + 8#64) pES ⋆
    cell64 (opsOuter + 16#64) pIP ⋆ cell64 (opsOuter + 24#64) pDE ⋆
    cell64 (opsOuter + 32#64) pAI ⋆ cell64 (opsOuter + 40#64) ctxOuter ⋆
    cell (t := i32) (opsOuter + 52#64) 0#32
  have hm3Split : (cell64 (opsOuter + 40#64) ctxOuter ⋆ cell (t := i32) (opsOuter + 48#64) 0#32 ⋆
      (cell64 opsOuter pChk ⋆ cell64 (opsOuter + 8#64) pES ⋆
       cell64 (opsOuter + 16#64) pIP ⋆ cell64 (opsOuter + 24#64) pDE ⋆
       cell64 (opsOuter + 32#64) pAI ⋆ cell (t := i32) (opsOuter + 52#64) 0#32 ⋆
       lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32 ⋆
       lkDecodeModel.inv rt st2 rts0 ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
       lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆ envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆
       (Eq mTc ⋆ F_frame))) m3 := by
    unfold lkAddDeclTcOpsMem at hm3; fperm hm3
  refine ⟨ctxOuter, 0#32, _, hm3Split, fun mw hmw => ?_⟩
  -- Handle `opsOuter + 48#64 = 0#64` vs `≠ 0#64` seamlessly via `sfOptErrSlot`!
  let Fouter : Mem 64 → Prop :=
    (if opsOuter + 48#64 = 0#64 then cell (t := i32) (opsOuter + 48#64) 0#32 else emp) ⋆
    opsPre ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
    lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆ (Eq mTc ⋆ F_frame)
  have hmwPack : (lkDecodeModel.inv rt st2 rts0 ⋆ envData.mem st2 envRaw ⋆ HookInv st2 hBag ⋆
      lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32 ⋆
      sfOptErrSlot (opsOuter + 48#64) ⋆ Fouter) mw := by
    dsimp only [Fouter, opsPre, sfOptErrSlot]
    by_cases h48 : opsOuter + 48#64 = 0#64
    · rw [ite_eq_left h48, ite_eq_left h48]; fperm hmw
    · rw [ite_eq_right h48, ite_eq_right h48]
      have t := sep_mono (P := cell (t := i32) (opsOuter + 48#64) 0#32)
        (P' := fun mx => ∃ old : BitVec 32, cell (t := i32) (opsOuter + 48#64) old mx)
        (fun _ hc => ⟨0#32, hc⟩) (by fperm hmw); fperm t
  have hp02 : LkDecodePreservesOn st st2 restTc
      (fun q => q = envRaw ∨ q = ctxOuter ∨ KeepRawHook q ∨ ∀ mF, Fouter mF → q ∈ mF) :=
    LkDecodePreservesOn.of_preservesRoots
      ((hp01.trans hp12).mono fun _ hq => by dsimp only [rts0, bagAdd]; omega)
  refine hPsiInd _ mw _ _ (lkSfAdAddInductiveSpec_total_safe (RcPost := fun _ => True) hRoInd hE2
    hEnvPres hIndTcInit hHookLocTc hHookBase ?_ hmwPack ?_)
  · intro stRaw' ctxRaw' opsRaw' tokS' tokC' tokO' st4 ex4 indTc0 m4 K hco hrt' henv' hs' hc' ho'
      hSL hCL hOL hp24 hE4 hIT4 Fcall hm4 hK
    have hp04 : LkDecodePreservesOn st st4 restTc
        (fun q => q = envRaw ∨ q = ctxOuter ∨ KeepRawHook q ∨ ∀ mF, Fouter mF → q ∈ mF) :=
      hp02.trans hp24
    exact hAddIndSafe ctxOuter opsOuter stRaw' ctxRaw' opsRaw' tokS' tokC' tokO'
      st4 ex4 indTc0 m4 K Fouter hco hrt' henv' hstNe hs' hc' ho' hTc hDen hInR
      hSL hCL hOL hp04 hE4 hIT4 hm4
      fun irc st5 ex5 hb' e' it' inE m5 hp45 hE5 hIT5 hm5 =>
        hK irc st5 ex5 hb' e' it' inE m5 trivial hp45 hE5 hIT5 hm5
  · intro fin st3 ex3 hb' e' m4 _ hp23 hE3 hm4 _ _
    have hOpsInFo : ∀ mF, Fouter mF → opsOuter ∈ mF := fun mF hmF => by
      dsimp only [Fouter, opsPre] at hmF
      exact sep_mem_of_left (by fperm hmF :
        (cell64 opsOuter pChk ⋆
         ((if opsOuter + 48#64 = 0#64 then cell (t := i32) (opsOuter + 48#64) 0#32 else emp) ⋆
          cell64 (opsOuter + 8#64) pES ⋆ cell64 (opsOuter + 16#64) pIP ⋆
          cell64 (opsOuter + 24#64) pDE ⋆ cell64 (opsOuter + 32#64) pAI ⋆
          cell64 (opsOuter + 40#64) ctxOuter ⋆ cell (t := i32) (opsOuter + 52#64) 0#32 ⋆
          lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
          (Eq mTc ⋆ F_frame))) mF) fun _ => cell64_mem_base
    have hCxLive3 : lkDecodeModel.rawLive st3 ctxOuter 40 tokCO :=
      hp23.2 ctxOuter 40 tokCO (Or.inr (Or.inl rfl)) hCxLive2
    have hOpLive3 : lkDecodeModel.rawLive st3 opsOuter 56 tokOO :=
      hp23.2 opsOuter 56 tokOO (Or.inr (Or.inr (Or.inr hOpsInFo))) hOpLive2
    have hm4Reg : (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd e'.bag (bagAdd hb' restTc))) ⋆
        region opsOuter 56 ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
        region ctxOuter 40 ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
        e'.mem st3 envRaw ⋆ HookInv st3 hb' ⋆ (Eq mTc ⋆ F_frame)) m4 := by
      dsimp only [Fouter, opsPre, sfOptErrVal] at hm4
      let ebVal : BitVec 32 := if opsOuter + 48#64 = 0#64 then 0#32 else fin
      have hOpsM : (lkAddDeclTcOpsMem opsOuter pChk pES pIP pDE pAI ctxOuter ebVal 0#32 ⋆
          lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32 ⋆
          lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd e'.bag (bagAdd hb' restTc))) ⋆
          lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆ lkDecodeModel.rawSlack ctxOuter 40 tokCO ⋆
          e'.mem st3 envRaw ⋆ HookInv st3 hb' ⋆ (Eq mTc ⋆ F_frame)) m4 := by
        unfold lkAddDeclTcOpsMem; dsimp only [ebVal]
        by_cases h48 : opsOuter + 48#64 = 0#64
        · simp only [h48, ↓reduceIte] at hm4 ⊢; fperm hm4
        · simp only [h48, ↓reduceIte] at hm4 ⊢; fperm hm4
      have t1 := sep_mono (P := lkAddDeclTcOpsMem opsOuter pChk pES pIP pDE pAI ctxOuter ebVal 0#32)
        (fun _ ho => lkAddDeclTcOpsMem_to_region ho) (by fperm hOpsM)
      have t2 := sep_mono (P := lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32)
        (fun _ hc => lkSfCtxMem_to_region hc) (by fperm t1)
      fperm t2
    have hp23' : LkDecodePreservesOn st2 st3 restTc
        (fun q => q = opsOuter ∨ q = ctxOuter ∨ KeepTc q) :=
      hp23.mono (fun _ h => h) fun q hq => by
        rcases hq with rfl | rfl | rfl | hHk | hTf
        · exact Or.inr (Or.inr (Or.inr hOpsInFo))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hHk))
        · exact Or.inr (Or.inr (Or.inr fun mF hmF =>
            sep_mem_of_left (by dsimp only [Fouter] at hmF; fperm hmF :
              ((Eq mTc ⋆ F_frame) ⋆
               ((if opsOuter + 48#64 = 0#64 then cell (t := i32) (opsOuter + 48#64) 0#32 else emp) ⋆
                opsPre ⋆ lkDecodeModel.rawSlack opsOuter 56 tokOO ⋆
                lkDecodeModel.rawSlack ctxOuter 40 tokCO)) mF) hTf))
    by_cases hfin : fin ≠ 0#32
    · rw [ite_eq_left hfin]
      exact hFreeOpsCtx fin st3 ex3 hb' e' m4 hCxLive3 hOpLive3 hp23' hE3 hm4Reg
    · rw [ite_eq_right hfin]
      have hEb : ∃ eb R2, (cell (t := i32) (opsOuter + 48#64) eb ⋆ R2) m4 := by
        dsimp only [Fouter, sfOptErrVal] at hm4
        by_cases h48 : opsOuter + 48#64 = 0#64
        · rw [ite_eq_left h48, ite_eq_left h48] at hm4; exact ⟨0#32, _, by fperm hm4⟩
        · rw [ite_eq_right h48, ite_eq_right h48] at hm4; exact ⟨fin, _, by fperm hm4⟩
      obtain ⟨eb, R2, hEbM⟩ := hEb
      refine ⟨eb, R2, hEbM, ?_⟩
      by_cases heb : eb ≠ 0#32
      · rw [ite_eq_left heb]
        exact hFreeOpsCtx eb st3 ex3 hb' e' m4 hCxLive3 hOpLive3 hp23' hE3 hm4Reg
      · rw [ite_eq_right heb]
        exact hFreeOpsCtx 0#32 st3 ex3 hb' e' m4 hCxLive3 hOpLive3 hp23' hE3 hm4Reg

/-- **Direct `SfDeclStepTotalSafe` Constructor for the `.inductDecl` Branch** matching
`UnivArenaTotalSafetyWpLoop.SfDeclStepTotalSafe` verbatim! -/
theorem sfDeclStepTotalSafe_induct_only {ro : RoState} {Ψ : CodeSpecEnv}
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv IndTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt hooks pChk pES pIP pDE pAI pW pI pC pS pT pD : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hRoAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hRoInd : SfIndOpsRoMatch ro pW pI pC pS pT pD)
    (hPsiInd : ∀ xs mx Qx Xx,
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro lkTcStateDestroyExtSpec c0MheapFreeSpec S_addInd)
        xs mx Qx Xx →
      Ψ pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Qx Xx)
    (hEnvPres : ∀ {envRaw : BitVec 64} {stA stB : DecodeSt} {eD : LkDecodeEnvData}
        {rts : Bag} {KR : BitVec 64 → Prop},
      EnvInv stA envRaw eD → (∀ q, 0 < eD.bag q → 0 < rts q) → KR envRaw →
      LkDecodePreservesOn stA stB rts KR → EnvInv stB envRaw eD)
    (hTcLoc : ∀ stRaw, SfMvTcInvLocal rt stRaw TcInv)
    (hIndTcInit : ∀ (envRaw stRaw' nm : BitVec 64) (stI : DecodeSt) (ver : BitVec 64),
      lkDecodeModel.denName stI nm lkKernelFreshName →
      IndTcInv stI stRaw' envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw ver)))
    (hHookLocal : ∀ restRoots, SfHookInvLocal restRoots HookInv)
    (hHookBase : ∀ stA hb mH q, HookInv stA hb mH → KeepRawHook q → q ∈ mH)
    (hAddIndSafe : ∀ (envRaw stRaw declPtr ctxOuter opsOuter stRaw' ctxRaw' opsRaw' : BitVec 64)
        (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isUnsafe : Bool)
        (tokS' tokC' tokO' : Nat)
        (st st4 : DecodeSt) (restRoots hBag ex4 : Bag)
        (envData : LkDecodeEnvData) (tcData indTc0 : LkDecodeTcStateData)
        (m4 : Mem 64) (K : Post [i32]) (Fouter : Mem 64 → Prop),
      ctxOuter ≠ 0#64 → rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 →
      stRaw' ≠ 0#64 → ctxRaw' ≠ 0#64 → opsRaw' ≠ 0#64 →
      TcInv st stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isUnsafe) →
      0 < restRoots declPtr →
      lkDecodeModel.rawLive st4 stRaw' 216 tokS' →
      lkDecodeModel.rawLive st4 ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive st4 opsRaw' 56 tokO' →
      LkDecodePreservesOn st st4 (bagAdd tcData.bag restRoots)
        (fun q => q = envRaw ∨ q = ctxOuter ∨ KeepRawHook q ∨ ∀ mF, Fouter mF → q ∈ mF) →
      EnvInv st4 envRaw envData → IndTcInv st4 stRaw' envRaw indTc0 →
      let Fcall := lkSfIndTcOpsMem opsRaw' pW pI pC pS pT pD ctxRaw' ⋆
        lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        lkSfCtxMem ctxOuter stRaw hooks 0#64 0#64 0#32 0#32 ⋆
        sfOptErrSlot (opsOuter + 48#64) ⋆ Fouter
      (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
          (bagAdd hBag (bagAdd ex4 (bagAdd tcData.bag restRoots))))) ⋆
        envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw' stRaw' hooks 0#64 0#64 0#32 0#32 ⋆ HookInv st4 hBag ⋆ Fcall) m4 →
      (∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 hBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (innerErr : BitVec 32)
          (m5 : Mem 64),
        LkDecodePreservesOn st4 st5 (bagAdd ex4 (bagAdd tcData.bag restRoots))
          (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            KeepRawHook q ∨ ∀ mF, Fcall mF → q ∈ mF) →
        EnvInv st5 envRaw envData' → IndTcInv st5 stRaw' envRaw indTc' →
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd envData'.bag
            (bagAdd indTc'.bag (bagAdd hBag' (bagAdd ex4 (bagAdd tcData.bag restRoots)))))) ⋆
          envData'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw' stRaw' hooks 0#64 0#64 innerErr 0#32 ⋆ HookInv st5 hBag' ⋆ Fcall) m5 →
        K (irc, ()) m5) →
      S_addInd (rt, 0#64, envRaw, declPtr, opsRaw', ()) m4 K (fun _ _ _ _ => False)) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut)))
      (fun d => match d with | .inductDecl _ _ _ _ => True | _ => False)
      EnvInv TcInv needRoots rt hooks HookInv KeepRawHook := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrtNe henvNe hstNe _ hIsInd hEnv hTc hNeed hDen hInR hm
  cases d with
  | inductDecl lps np tys isUnsafe =>
    exact lkSfCheckDeclHooksSpec_induct_total_safe hRoAd hRoInd hPsiInd
      (fun hE hR hK hp => hEnvPres hE hR hK hp) (hTcLoc stRaw) (hIndTcInit envRaw)
      (hHookLocal restRoots) hHookBase
      (fun ctxO opsO s' c' o' tS tC tO st4 ex4 it0 m4 K Fo hco hrt' henv' hst' hs' hc' ho'
          hTc' hDen' hInR' =>
        hAddIndSafe envRaw stRaw declPtr ctxO opsO s' c' o' lps np tys isUnsafe tS tC tO st st4
          restRoots hBag ex4 envData tcData it0 m4 K Fo hco hrt' henv' hst' hs' hc' ho'
          hTc' hNeed hDen' hInR')
      hrtNe henvNe hstNe hEnv hTc hDen hInR hm
  | _ => exact False.elim hIsInd

end

/-! ## 4. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCanonΓ3a_has_ad_add_inductive_run
#assert_std3 sfCanonΓ3a_has_ad_add_inductive
#assert_std3 sfCanonΓ3bPre_has_ad_add_inductive
#assert_std3 sf3bAdCode_has_ad_add_inductive
#assert_std3 lkSfAdAddInductiveRunSpec_total_safe
#assert_std3 lkSfAdAddInductiveSpec_total_safe
#assert_std3 lk_sf_ad_add_inductive_compiled_total_safe
#assert_std3 lkSfCheckDeclHooksSpec_induct_total_safe
#assert_std3 sfDeclStepTotalSafe_induct_only

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWrap
