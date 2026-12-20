/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWrap
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Pre-Convergence Total-Safety Snap Base (`SingleFile/UnivSafeSnapPrepBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 pre-convergence wiring base uniting ALL THREE merged
total-safety stacks (`#64 UnivAddIndTotalSafe*`, `#65 UnivDeclStepTotalSafe*`, `#68
UnivModeVTotalSafe*`) directly onto `sfCheckDeclHooksInSpec ro (sf3bAdCode ...)` for BOTH Plain
(`modeV = false`) and Mode-V (`modeV = true`, CoreVM + Kissat `bvSolve` `NativeBin`):

1. **Canonical `sfCheckDeclHooksInSpec` & `CodeSpec` / `Env.le` / `ro.codeAddr` Wiring:**
   - `sfCheckDeclHooksInSpec ro Ψ S_st S_upd S_quot`, `sfCheckDeclHooksInSpec_mono`,
     `sfCheckDeclHooksInSpec_codeMono`, `sf3b_has_checkDeclHooksInSpec`,
     `sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec`, and `SfSnapRoAddrs ro` (bundling all `5`
     `lk_sf_ad_*`, all `6` `lk_sf_ind_*`, plus Mode-V `lk_sf_mode_v_cb` / `lk_sf_corevm_exec_cb`
     and Kissat `lk_sf_native_bin_cb` code-address witnesses).
   - Direct `CodeSpec` dispatch & monotonicity bridges for `sfCanonΨ1b`, `sf3bAdCode`,
     `sfAdCodeSpec`, and `sfModeVAndNbCodeSpec` (`WithNb`).
2. **Unified `#65 + #68` Concrete Invariants & Complete Initial-State / Locality Discharges:**
   - `sfSnapEnvInv` (unifying `UnivDeclStepTotalSafeBase.sfSafeEnvInv` and
     `UnivModeVTotalSafeBase.sfSafeEnvInv`), `sfSnapEnvInv_empty`, `sfSnapEnvInv_preserve`,
     and `sfSnapEnvInv_of_step_depth` (extracting `rawLive` automatically from `d.mem`).
   - `sfSnapTcInv` (unifying `UnivDeclStepTotalSafeBase.sfSafeTcInv` and
     `UnivModeVTotalSafeBase.sfSafeMvTcInv`), `sfSafeTcInv_to_mvTcInv_of_mem` (zero-assumption
     conversion from `#65`'s `sfSafeTcInv` + `d.mem` to `#68`'s `sfSafeMvTcInv` when `envRaw ≠ 0`!),
     `sfSnapTcInv_init`, `sfSnapTcInv_mvInit`, `sfSnapTcInv_mvLocal : SfMvTcInvLocal`,
     `sfSnapTcInv_sync_env`, and `sfSnapTcInv_preserve`.
   - `sfDeclStepTotalSafe_weaken_spec`, `sfDeclStepTotalSafe_plain_to_snapTc`,
     `sfDeclStepTotalSafe_plain_to_mvTc`.
3. **Wired `#68` Mode-V & Kissat `NativeBin` Accel-Dispatch + `#64` `.inductDecl` Bridges:**
   - `sfModeV_accelCb_on_Ψ1b`, `sfModeV_accelCb_on_sf3bAdCode`, `sfModeV_accelCb_on_withNb`,
     `sfModeV_accelDispatch_on_Ψ1b` (discharging `hBodyLocal`, `hCbSafe`, `hCbCtxNz`, and `hΨ`
     completely — leaving ONLY `SfModeVCheckProofSafe`!).
   - `sfKissat_nativeBinCb_accelCb_on_withNb` & `sfKissat_accelDispatch_on_withNb` (using `#68`'s
     `lkSfNativeBinCb_kissat_total_safe` with `werr0 := 0#32`, leaving ONLY
     `SfNativeBinCheckProofSafe [bvSolveVerifiedBin]`!).
   - `sfInduct_checkDeclHooks_of_addInd_snap`: snaps `#64`'s `sfDeclStepTotalSafe_induct_only` +
     `sf3bAdCode_has_ad_add_inductive` directly onto `sfSnapEnvInv` + `sfSnapTcInv` +
     `SfSnapRoAddrs` (discharging ALL 8 invariant/locality/ro/code-dispatch side conditions!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsDecl Env.ProofsEnvMut Env.QuotProofs Env.Std3CleanCacheWp Env.AddDeclProofs
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkCps lkCps_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp
open Accel.Hook.ProofGateSpec
open Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpBadHdr FullWpPlain FullWpL2Api
open NativeBinCb NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivCanonAxiomsWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeWrap
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeAddDeclBase
open UnivDeclStepTotalSafeAddDeclHelpers UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVTotalSafeCb UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapPrepBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

private theorem snap_liveNameIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem snap_liveCInfoIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hc.1)

private theorem snap_liveExprIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

private theorem snap_env_mem_rawLive {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {m : Mem 64} (hm : d.mem st envRaw m) (hne : d.es ≠ 0#64) :
    ∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz := by
  unfold LkDecodeEnvData.mem at hm
  rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm
    exact ⟨allocSz, rfl, hm.2.1⟩

private theorem snap_exprMap_mem_rawLive {st : DecodeSt} {mp : BitVec 64}
    {d : LkDecodeExprMapData} {m : Mem 64} (hm : d.mem st mp m) (hne : d.es ≠ 0#64) :
    ∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 24) allocSz := by
  unfold LkDecodeExprMapData.mem at hm
  rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm
    exact ⟨allocSz, rfl, hm.2.2.1⟩

private theorem snap_exprPset_mem_rawLive {st : DecodeSt} {sp : BitVec 64}
    {d : LkDecodeExprPsetData} {m : Mem 64} (hm : d.mem st sp m) (hne : d.es ≠ 0#64) :
    ∃ allocSz, d.tokEs = some allocSz ∧
      lkDecodeModel.rawLive st d.es (d.cap.toNat * 32) allocSz := by
  unfold LkDecodeExprPsetData.mem at hm
  rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm
    exact ⟨allocSz, rfl, hm.2.2.1⟩

private theorem snap_subMem_of_sep {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ mP, P mP := by
  obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h
  exact ⟨m1, h1⟩

private theorem snap_stepExprMap_to_mv {st : DecodeSt} {mp : BitVec 64}
    {d : LkDecodeExprMapData} {m : Mem 64}
    (hm : d.mem st mp m) (hS : UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d) :
    UnivModeVTotalSafeBase.sfSafeExprMapInv st d := by
  refine ⟨hS.1, fun hne => ?_⟩
  obtain ⟨hcPos, _, hcapLt, _, _, _, hlen, _, _, _, hocc⟩ := hS.2 hne
  have h24 : d.cap.toNat * 24 < 2 ^ 64 := by
    have h1 : 2 ^ 59 * 24 ≤ 2 ^ 64 := by decide
    omega
  refine ⟨hcPos, hlen, h24, snap_exprMap_mem_rawLive hm hne, fun s hs hst => ?_⟩
  obtain ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hocc s hs hst
  exact ⟨⟨ek, snap_liveExprIn_ne_zero hek, hek⟩, ⟨ev, snap_liveExprIn_ne_zero hev, hev⟩⟩

private theorem snap_stepExprPset_to_mv {st : DecodeSt} {sp : BitVec 64}
    {d : LkDecodeExprPsetData} {m : Mem 64}
    (hm : d.mem st sp m) (hS : UnivDeclStepTotalSafeBase.sfSafeExprPsetInv st d) :
    UnivModeVTotalSafeBase.sfSafeExprPsetInv st d := by
  refine ⟨hS.1, fun hne => ?_⟩
  obtain ⟨hcPos, _, hcapLt, _, _, _, hlen, _, _, _, hocc⟩ := hS.2 hne
  have h32 : d.cap.toNat * 32 < 2 ^ 64 := by
    have h1 : 2 ^ 58 * 32 ≤ 2 ^ 64 := by decide
    omega
  refine ⟨hcPos, hlen, h32, snap_exprPset_mem_rawLive hm hne, fun s hs hst => ?_⟩
  obtain ⟨⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hocc s hs hst
  exact ⟨⟨ea, snap_liveExprIn_ne_zero hea, hea⟩, ⟨eb, snap_liveExprIn_ne_zero heb, heb⟩⟩

private theorem snap_tcState_sub_mem {st : DecodeSt} {stRaw rt pool envRaw : BitVec 64}
    {d : LkDecodeTcStateData} {m : Mem 64} (hm : d.mem st stRaw rt pool envRaw m) :
    (∃ m0, d.c0.mem st (stRaw + 40#64) m0) ∧
    (∃ m1, d.c1.mem st (stRaw + 64#64) m1) ∧
    (∃ m2, d.c2.mem st (stRaw + 88#64) m2) ∧
    (∃ m3, d.c3.mem st (stRaw + 112#64) m3) ∧
    (∃ m4, d.c4.mem st (stRaw + 136#64) m4) ∧
    (∃ ms0, d.s0.mem st (stRaw + 160#64) ms0) ∧
    (∃ ms1, d.s1.mem st (stRaw + 184#64) ms1) := by
  unfold LkDecodeTcStateData.mem at hm
  exact ⟨snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm),
    snap_subMem_of_sep (by fperm hm)⟩

private theorem snap_ctorGet_mono : SpecMono lkCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem snap_listTail_mono : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem snap_scalarU8_mono (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem snap_objTag_mono : SpecMono lkObjTagSpec :=
  fun _ _ _ _ _ _ h hi => Env.QuotProofs.lkCinfoKindSpec_mono _ _ _ _ _ _ h hi

private theorem snap_expectOkRc_mono : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, rc, ⟨⟩⟩ _ _ _ _ _ h hi
  dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases h0 : rc ≠ 0#32
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; exact hi _ _ h

private theorem snap_checkDup_mono : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨_, l, ⟨⟩⟩ _ _ _ _ _ h hi
  dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem snap_noMVar_mono : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ _ _ _ _ _ h hi
  dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht2] at hbr ⊢
      by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hgt] at hbr ⊢
        by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
          exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem snap_noLoose_mono : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ _ _ _ _ _ h hi
  dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht : hdr.tag.setWidth 32 = 0#32 ∨
        (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
        exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem snap_nameEq_mono : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩

private theorem snap_nameListEq_mono : SpecMono lkNameListEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩

private theorem snap_expVoid_weaken {as : List Ty} {S1 S2 : Spec as [.bool, i32]}
    (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X) {xs m errQ okQ}
    (h : lkExpVoidCps S1 xs errQ okQ m) : lkExpVoidCps S2 xs errQ okQ m :=
  hS _ m _ _ h

private theorem snap_expVal_weaken {as : List Ty} {S1 S2 : Spec as [.bool, i64, i32]}
    (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X) {xs m errQ okQ}
    (h : lkExpValCps S1 xs errQ okQ m) : lkExpValCps S2 xs errQ okQ m :=
  hS _ m _ _ h

private theorem snap_expBool_weaken {as : List Ty} {S1 S2 : Spec as [.bool, .bool, i32]}
    (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X) {xs m errQ okQ}
    (h : lkExpBoolCps S1 xs errQ okQ m) : lkExpBoolCps S2 xs errQ okQ m :=
  hS _ m _ _ h

private theorem snap_codeSpec_mono_lkTcExprCall {Ψ1 Ψ2 : CodeSpecEnv} {off : BitVec 64}
    {fb : BitVec 32} (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {xs m Q X} (h : lkTcExprCallExtSpec Ψ1 off fb xs m Q X) :
    lkTcExprCallExtSpec Ψ2 off fb xs m Q X := by
  rcases xs with ⟨rt, ops, env, saf, e, a5, ⟨⟩⟩
  rcases h with ⟨fn, tc, oe, R1, hm1, hk1⟩
  refine ⟨fn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hPsi, hCont⟩
  exact ⟨Q0, hLe _ _ _ _ _ _ _ hPsi, hCont⟩

private theorem snap_codeSpec_mono_lkTcIsProp {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {xs m Q X} (h : lkTcIsPropExtSpec Ψ1 xs m Q X) :
    lkTcIsPropExtSpec Ψ2 xs m Q X := by
  rcases xs with ⟨rt, ops, env, saf, ty, ⟨⟩⟩
  rcases h with ⟨pFn, tc, oe, R1, hm1, hk1⟩
  refine ⟨pFn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hPsi, hCont⟩
  exact ⟨Q0, hLe _ _ _ _ _ _ _ hPsi, hCont⟩

private theorem snap_codeSpec_mono_lkTcIsDefEq {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {xs m Q X} (h : lkTcIsDefEqExtSpec Ψ1 xs m Q X) :
    lkTcIsDefEqExtSpec Ψ2 xs m Q X := by
  rcases xs with ⟨rt, ops, env, saf, t, s, ⟨⟩⟩
  rcases h with ⟨dFn, tc, oe, R1, hm1, hk1⟩
  refine ⟨dFn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hPsi, hCont⟩
  exact ⟨Q0, hLe _ _ _ _ _ _ _ hPsi, hCont⟩

private theorem snap_codeSpec_mono_lkTcAddInd {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {xs m Q X} (h : lkTcAddInductiveExtSpec Ψ1 xs m Q X) :
    lkTcAddInductiveExtSpec Ψ2 xs m Q X := by
  rcases xs with ⟨rt, ops, pool, env, decl, ⟨⟩⟩
  dsimp only [lkTcAddInductiveExtSpec] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact h
  · rw [ite_eq_right ho] at h ⊢
    rcases h with ⟨indFn, Ri, hmi, hbr⟩; refine ⟨indFn, Ri, hmi, ?_⟩
    by_cases hf : indFn = 0#64
    · rw [ite_eq_left hf] at hbr ⊢; exact hbr
    · rw [ite_eq_right hf] at hbr ⊢
      rcases hbr with ⟨tc, oe, R1, hm1, hk1⟩
      refine ⟨tc, oe, R1, hm1, fun mw hmw => ?_⟩
      rcases hk1 mw hmw with ⟨Q0, hPsi, hCont⟩
      exact ⟨Q0, hLe _ _ _ _ _ _ _ hPsi, hCont⟩

private theorem snap_codeSpec_mono_checkCVal {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {xs m Q X} (h : lkLeanCheckConstantValExtSpec Ψ1 S_st xs m Q X) :
    lkLeanCheckConstantValExtSpec Ψ2 S_st xs m Q X := by
  rcases xs with ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩
  dsimp only [lkLeanCheckConstantValExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ eF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameLocalSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono snap_checkDup_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono hStM h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono snap_noMVar_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono snap_noLoose_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    snap_expVal_weaken (fun _ _ _ _ => snap_codeSpec_mono_lkTcExprCall hLe)
      (lkExpValCps_mono (lkTcExprCallExtSpec_mono Ψ1 0#64 13#32) h (fun _ _ hx => hx) fun _ _ h =>
        snap_expVal_weaken (fun _ _ _ _ => snap_codeSpec_mono_lkTcExprCall hLe) h)

private theorem snap_codeSpec_mono_checkValHasType {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {xs m Q X} (h : lkLeanCheckValHasTypeExtSpec Ψ1 S_st xs m Q X) :
    lkLeanCheckValHasTypeExtSpec Ψ2 S_st xs m Q X := by
  rcases xs with ⟨rt, env, cval, val, saf, ops, ⟨⟩⟩
  dsimp only [lkLeanCheckValHasTypeExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩; refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ dF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono hStM hbr fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono snap_noMVar_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono snap_noLoose_mono h fun _ _ h =>
    lkExpVoidCps_mono snap_expectOkRc_mono h (fun _ _ hx => hx) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    snap_expVal_weaken (fun _ _ _ _ => snap_codeSpec_mono_lkTcExprCall hLe)
      (lkExpValCps_mono (lkTcExprCallExtSpec_mono Ψ1 0#64 13#32) h (fun _ _ hx => hx) fun _ _ h =>
        snap_expBool_weaken (fun _ _ _ _ => snap_codeSpec_mono_lkTcIsDefEq hLe) h)

private theorem snap_weaken_dupSeg {pool cur vnm : BitVec 64} :
    ∀ {d : Nat} {prev : BitVec 64} {m : Mem 64} {Q : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualDupSeg pool cur vnm d prev m Q K1 → (∀ m', K1 m' → K2 m') →
      lkMutualDupSeg pool cur vnm d prev m Q K2
  | 0, _, _, _, _, _, ⟨h1, h2⟩, hK => ⟨h1, hK _ h2⟩
  | _ + 1, _, _, _, _, _, ⟨hne, h⟩, hK => by
    refine ⟨hne, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
      lkCps_mono snap_ctorGet_mono h fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 0) h fun ⟨pnm, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hp : pnm = vnm
    · rw [ite_eq_left hp] at h1 ⊢; exact h1
    · rw [ite_eq_right hp] at h1 ⊢
      refine lkCps_mono snap_nameEq_mono h1 fun ⟨eq, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases he : eq ≠ 0#32
      · rw [ite_eq_left he] at h2 ⊢; exact h2
      · rw [ite_eq_right he] at h2 ⊢
        exact lkCps_mono snap_listTail_mono h2 fun _ _ h3 => snap_weaken_dupSeg h3 hK

private theorem snap_weaken_hdrSeg {S1 S2 : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    (hS1M : SpecMono S1) (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X)
    {rt pool env vs lparams ops : BitVec 64} {safety : BitVec 32} :
    ∀ {n : Nat} {cur : BitVec 64} {m : Mem 64} {Q : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualHdrSeg S1 rt pool env vs lparams ops safety n cur m Q K1 → (∀ m', K1 m' → K2 m') →
      lkMutualHdrSeg S2 rt pool env vs lparams ops safety n cur m Q K2
  | 0, _, _, _, _, _, ⟨h1, h2⟩, hK => ⟨h1, hK _ h2⟩
  | _ + 1, _, _, _, _, _, ⟨hne, h⟩, hK => by
    refine ⟨hne, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
      lkCps_mono (snap_scalarU8_mono 32) h fun ⟨vsaf, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hs : vsaf ≠ safety
    · rw [ite_eq_left hs] at h1 ⊢; exact h1
    · rw [ite_eq_right hs] at h1 ⊢
      refine lkCps_mono snap_ctorGet_mono h1 fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
        lkCps_mono snap_nameListEq_mono h fun ⟨leq, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hl : leq = 0#32
      · rw [ite_eq_left hl] at h2 ⊢; exact h2
      · rw [ite_eq_right hl] at h2 ⊢
        refine lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ ⟨d, hdup⟩ => ⟨d, ?_⟩
        exact snap_weaken_dupSeg hdup fun _ h3 =>
          snap_expVoid_weaken hS (lkExpVoidCps_mono hS1M h3 (fun _ _ hx => hx) fun _ h4 =>
            lkCps_mono snap_listTail_mono h4 fun _ _ h5 => snap_weaken_hdrSeg hS1M hS h5 hK)

private theorem snap_weaken_addSeg {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hStM : SpecMono S_store) {rt pool env vs : BitVec 64} {check : BitVec 32} :
    ∀ {n : Nat} {cur : BitVec 64} {m : Mem 64} {Q : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualAddSegExt S_store rt pool env vs check n cur m Q K1 → (∀ m', K1 m' → K2 m') →
      lkMutualAddSegExt S_store rt pool env vs check n cur m Q K2
  | 0, _, _, _, _, _, ⟨h1, h2⟩, hK => ⟨h1, hK _ h2⟩
  | _ + 1, _, _, _, _, _, ⟨hne, h⟩, hK => by
    refine ⟨hne, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
      lkCps_mono lkIncSpec_mono h fun _ _ h =>
      lkCps_mono lkCinfoMkDefnReachSpec_mono h fun ⟨ci, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hc : ci = 0#64
    · rw [ite_eq_left hc] at h1 ⊢; exact h1
    · rw [ite_eq_right hc] at h1 ⊢
      exact lkExpVoidCps_mono hStM h1 (fun _ _ hx => hx) fun _ h2 =>
        lkCps_mono snap_listTail_mono h2 fun _ _ h3 =>
          lkCps_mono lkDecReachSpec_mono h3 fun _ _ h4 => snap_weaken_addSeg hStM h4 hK

private theorem snap_weaken_bodySeg {S1 S2 : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    (hS1M : SpecMono S1) (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X)
    {rt pool env vs ops : BitVec 64} {safety : BitVec 32} :
    ∀ {n : Nat} {cur : BitVec 64} {m : Mem 64} {Q : Post [.bool, i32]},
      lkMutualBodySegExt S1 rt pool env vs ops safety n cur m Q →
      lkMutualBodySegExt S2 rt pool env vs ops safety n cur m Q
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, ⟨hne, h⟩ =>
    ⟨hne, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
      lkCps_mono snap_ctorGet_mono h fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
      snap_expVoid_weaken hS (lkExpVoidCps_mono hS1M h (fun _ _ hx => hx) fun _ h2 =>
        lkCps_mono snap_listTail_mono h2 fun _ _ h3 => snap_weaken_bodySeg hS1M hS h3)⟩

private theorem snap_codeSpec_mono_envAddDecl {Ψ1 Ψ2 : CodeSpecEnv}
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd)
    {xs m Q X} (h : lkEnvAddDeclExtSpec Ψ1 S_st S_upd S_quot xs m Q X) :
    lkEnvAddDeclExtSpec Ψ2 S_st S_upd S_quot xs m Q X := by
  have hCvM := lkLeanCheckConstantValExtSpec_mono Ψ1 hStM
  have hVtM := lkLeanCheckValHasTypeExtSpec_mono Ψ1 hStM
  have hStoreM : SpecMono
      (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd) := by
    rintro ⟨rt, pool, env, ci, chk, ⟨⟩⟩ m0 Q1 Q2 _ _ hs hi
    dsimp only [lkEnvStoreConstSpec] at hs ⊢
    have hfin : ∀ (r : Tup Val [i32]) m',
        (if r.1 ≠ 0#32 then Q1 (false, lkQuotErrOfEnvRc r.1, ()) m'
         else if chk ≠ 0#32 then
           lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q1 (true, 0#32, ()) m'') m'
         else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q1 (true, 0#32, ()) m2) m') →
        (if r.1 ≠ 0#32 then Q2 (false, lkQuotErrOfEnvRc r.1, ()) m'
         else if chk ≠ 0#32 then
           lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q2 (true, 0#32, ()) m'') m'
         else lkCps lkEnvInvalidateCleanSpec (env, ())
           (fun _ m2 => Q2 (true, 0#32, ()) m2) m') := by
      rintro ⟨rc, ⟨⟩⟩ m' hr; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
      · rw [ite_eq_right hrc] at hr ⊢; by_cases hc : chk ≠ 0#32
        · rw [ite_eq_left hc] at hr ⊢; exact lkCps_mono hUpdM hr fun _ _ => hi _ _
        · rw [ite_eq_right hc] at hr ⊢
          exact lkCps_mono lkEnvInvalidateCleanSpec_mono hr fun _ _ => hi _ _
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at hs ⊢
      exact lkCps_mono lkSfEnvAddConstLocalSpec_mono hs fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr
    · rw [ite_eq_right hc] at hs ⊢; exact False.elim hs
  have hCvW : ∀ xs m Q X, lkLeanCheckConstantValExtSpec Ψ1 S_st xs m Q X →
      lkLeanCheckConstantValExtSpec Ψ2 S_st xs m Q X :=
    fun _ _ _ _ hx => snap_codeSpec_mono_checkCVal hLe hStM hx
  have hVtW : ∀ xs m Q X, lkLeanCheckValHasTypeExtSpec Ψ1 S_st xs m Q X →
      lkLeanCheckValHasTypeExtSpec Ψ2 S_st xs m Q X :=
    fun _ _ _ _ hx => snap_codeSpec_mono_checkValHasType hLe hStM hx
  rcases xs with ⟨rt, pool, env, decl, cf, ops, ⟨⟩⟩
  dsimp only [lkEnvAddDeclExtSpec, lkCWrapVoidSpec, lkCps, lkLeanAddDeclExtSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢
  refine lkCps_mono snap_objTag_mono h fun ⟨k, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases h4 : k = 4#32; · rw [ite_eq_left h4] at h2 ⊢; exact h2
  rw [ite_eq_right h4] at h2 ⊢
  by_cases hsc : isTaggedScalar decl = true; · rw [ite_eq_left hsc] at h2 ⊢; exact h2
  rw [ite_eq_right hsc] at h2 ⊢
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h2 ⊢; dsimp only [lkCps, lkLeanAddAxiomGenSpec] at h2 ⊢
    by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
    · rw [ite_eq_left hb] at h2 ⊢; exact h2
    rw [ite_eq_right hb] at h2 ⊢
    refine lkCps_mono snap_objTag_mono h2 fun ⟨t', ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ht : t' ≠ 0#32; · rw [ite_eq_left ht] at h3 ⊢; exact h3
    rw [ite_eq_right ht] at h3 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono 0) h3 fun _ _ h4 => ?_
    by_cases hc : cf ≠ 0#32
    · rw [ite_eq_left hc] at h4 ⊢
      exact lkCps_mono snap_ctorGet_mono h4 fun _ _ h =>
        lkCps_mono (snap_scalarU8_mono 8) h fun _ _ h => snap_expVoid_weaken hCvW h
    · rw [ite_eq_right hc] at h4 ⊢; exact h4
  rw [ite_eq_right hk0] at h2 ⊢
  by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h2 ⊢; dsimp only [lkCps, lkLeanAddDefnGenSpec] at h2 ⊢
    by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
    · rw [ite_eq_left hb] at h2 ⊢; exact h2
    rw [ite_eq_right hb] at h2 ⊢
    refine lkCps_mono snap_objTag_mono h2 fun ⟨t', ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ht : t' ≠ 1#32; · rw [ite_eq_left ht] at h3 ⊢; exact h3
    rw [ite_eq_right ht] at h3 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono 0) h3 fun _ _ h =>
      lkCps_mono snap_ctorGet_mono h fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
      lkCps_mono (snap_scalarU8_mono 32) h fun ⟨saf, ⟨⟩⟩ m4 h4 => ?_
    dsimp only at h4 ⊢
    by_cases hs : saf = 0#32
    · rw [ite_eq_left hs] at h4 ⊢
      by_cases hc : cf ≠ 0#32
      · rw [ite_eq_left hc] at h4 ⊢
        exact snap_expVoid_weaken hCvW (lkExpVoidCps_mono hCvM h4 (fun _ _ hx => hx) fun _ hp =>
          lkExpVoidCps_mono hStoreM hp (fun _ _ hx => hx) fun _ h5 => by
            rw [ite_eq_left hc] at h5 ⊢; exact snap_expVoid_weaken hVtW h5)
      · rw [ite_eq_right hc] at h4 ⊢
        exact lkExpVoidCps_mono hStoreM h4 (fun _ _ hx => hx) fun _ h5 => by
          rw [ite_eq_right hc] at h5 ⊢; exact h5
    · rw [ite_eq_right hs] at h4 ⊢
      by_cases hc : cf ≠ 0#32
      · rw [ite_eq_left hc] at h4 ⊢
        exact snap_expVoid_weaken hCvW
          (lkExpVoidCps_mono hCvM h4 (fun _ _ hx => hx) fun _ h5 => snap_expVoid_weaken hVtW h5)
      · rw [ite_eq_right hc] at h4 ⊢; exact h4
  rw [ite_eq_right hk1] at h2 ⊢
  by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h2 ⊢; dsimp only [lkCps, lkLeanAddThmGenSpec] at h2 ⊢
    by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
    · rw [ite_eq_left hb] at h2 ⊢; exact h2
    rw [ite_eq_right hb] at h2 ⊢
    refine lkCps_mono snap_objTag_mono h2 fun ⟨t', ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ht : t' ≠ 2#32; · rw [ite_eq_left ht] at h3 ⊢; exact h3
    rw [ite_eq_right ht] at h3 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono 0) h3 fun _ _ h4 => ?_
    by_cases hc : cf ≠ 0#32
    · rw [ite_eq_left hc] at h4 ⊢
      by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h4 ⊢; exact h4
      rw [ite_eq_right ho] at h4 ⊢; rcases h4 with ⟨pF, Rp, hmp, hbr⟩; refine ⟨pF, Rp, hmp, ?_⟩
      by_cases hp : pF = 0#64; · rw [ite_eq_left hp] at hbr ⊢; exact hbr
      rw [ite_eq_right hp] at hbr ⊢
      refine lkCps_mono snap_ctorGet_mono hbr fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
        snap_expVoid_weaken hCvW (lkExpVoidCps_mono hCvM h (fun _ _ hx => hx) fun _ h5 =>
          snap_expBool_weaken (fun _ _ _ _ => snap_codeSpec_mono_lkTcIsProp hLe)
            (lkExpBoolCps_mono (lkTcIsPropExtSpec_mono Ψ1) h5 (fun _ _ hx => hx) fun isP _ h6 => by
              cases isP
              · simpa using h6
              · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                exact snap_expVoid_weaken hVtW h6))
    · rw [ite_eq_right hc] at h4 ⊢; exact h4
  rw [ite_eq_right hk2] at h2 ⊢
  by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h2 ⊢; dsimp only [lkCps, lkLeanAddOpaqueGenSpec] at h2 ⊢
    by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
    · rw [ite_eq_left hb] at h2 ⊢; exact h2
    rw [ite_eq_right hb] at h2 ⊢
    refine lkCps_mono snap_objTag_mono h2 fun ⟨t', ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ht : t' ≠ 3#32; · rw [ite_eq_left ht] at h3 ⊢; exact h3
    rw [ite_eq_right ht] at h3 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono 0) h3 fun _ _ h4 => ?_
    by_cases hc : cf ≠ 0#32
    · rw [ite_eq_left hc] at h4 ⊢
      exact lkCps_mono snap_ctorGet_mono h4 fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
        snap_expVoid_weaken hCvW
          (lkExpVoidCps_mono hCvM h (fun _ _ hx => hx) fun _ h5 => snap_expVoid_weaken hVtW h5)
    · rw [ite_eq_right hc] at h4 ⊢; exact h4
  rw [ite_eq_right hk3] at h2 ⊢
  by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h2 ⊢; dsimp only [lkCps, lkLeanAddMutualExtSpec] at h2 ⊢
    by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
    · rw [ite_eq_left hb] at h2 ⊢; exact h2
    rw [ite_eq_right hb] at h2 ⊢
    refine lkCps_mono snap_objTag_mono h2 fun ⟨t', ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ht : t' ≠ 5#32; · rw [ite_eq_left ht] at h3 ⊢; exact h3
    rw [ite_eq_right ht] at h3 ⊢
    refine lkCps_mono (lkFieldGetSpec_mono 0) h3 fun ⟨vs, ⟨⟩⟩ m4 h4 => ?_
    dsimp only at h4 ⊢
    by_cases hvs : vs = 0#64 ∨ isTaggedScalar vs = true
    · rw [ite_eq_left hvs] at h4 ⊢; exact h4
    rw [ite_eq_right hvs] at h4 ⊢
    refine lkCps_mono lkListHeadSpec_mono h4 fun _ _ h =>
      lkCps_mono (snap_scalarU8_mono 32) h fun ⟨saf, ⟨⟩⟩ m5 h5 => ?_
    dsimp only at h5 ⊢
    by_cases hs : saf = 1#32; · rw [ite_eq_left hs] at h5 ⊢; exact h5
    rw [ite_eq_right hs] at h5 ⊢
    refine lkCps_mono snap_ctorGet_mono h5 fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h6 => ?_
    by_cases hc : cf ≠ 0#32
    · rw [ite_eq_left hc] at h6 ⊢; rcases h6 with ⟨nh, hh⟩
      exact ⟨nh, snap_weaken_hdrSeg hCvM hCvW hh fun _ ⟨na, ha⟩ =>
        ⟨na, snap_weaken_addSeg hStoreM ha fun _ hb => by
          rw [ite_eq_left hc] at hb ⊢; rcases hb with ⟨nb, hbd⟩
          exact ⟨nb, snap_weaken_bodySeg hVtM hVtW hbd⟩⟩⟩
    · rw [ite_eq_right hc] at h6 ⊢; rcases h6 with ⟨na, ha⟩
      exact ⟨na, snap_weaken_addSeg hStoreM ha fun _ hb => by
        rw [ite_eq_right hc] at hb ⊢; exact hb⟩
  rw [ite_eq_right hk5] at h2 ⊢
  by_cases hk6 : k = 6#32
  · rw [ite_eq_left hk6] at h2 ⊢; exact snap_codeSpec_mono_lkTcAddInd hLe h2
  · rw [ite_eq_right hk6] at h2 ⊢; exact h2

public section

/-! ## 1. Canonical `sfCheckDeclHooksInSpec`, `SfSnapRoAddrs`, & `CodeSpec` Monotonicity -/

/-- Canonical compiled `lk_sf_check_decl_hooks` input specification parameterized over any
indirect-call dispatch environment `Ψ` (in particular `sf3bAdCode ... ro`) and Layer-1 leaf specs
`S_st`, `S_upd`, `S_quot`. Definitionally equal (`rfl`) to `lkSfCheckDeclHooksTotalSafeSpec` when
`Ψ = sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro`! -/
abbrev sfCheckDeclHooksInSpec (ro : RoState) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_upd : Spec [i64, i64, i64, i64] [i32])
    (S_quot : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
    (lkEnvAddDeclExtSpec Ψ S_st S_upd S_quot)

theorem sfCheckDeclHooksInSpec_eq_totalSafeSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState)
    (S_st : Spec [i64, i64] [i32]) (S_upd : Spec [i64, i64, i64, i64] [i32])
    (S_quot : Spec [i64, i64, i64] [i32]) :
    sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        S_st S_upd S_quot =
      lkSfCheckDeclHooksTotalSafeSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
        S_st S_upd S_quot :=
  rfl

theorem sfCheckDeclHooksInSpec_mono {ro : RoState} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot) :
    SpecMono (sfCheckDeclHooksInSpec ro Ψ S_st S_upd S_quot) :=
  lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkEnvAddDeclExtSpec_mono Ψ hStM hUpdM hQM)

/-- `CodeSpec` monotonicity of `sfCheckDeclHooksInSpec` (bridges `sf3bAdCode` directly to
`sfAdCodeSpec` or any stronger indirect-call `CodeSpecEnv`!). -/
theorem sfCheckDeclHooksInSpec_codeMono {ro : RoState} {Ψ1 Ψ2 : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (_hQM : SpecMono S_quot)
    (hLe : ∀ p a b xs m P E, Ψ1 p a b xs m P E → Ψ2 p a b xs m P E)
    {xs m Q X} (h : sfCheckDeclHooksInSpec ro Ψ1 S_st S_upd S_quot xs m Q X) :
    sfCheckDeclHooksInSpec ro Ψ2 S_st S_upd S_quot xs m Q X := by
  rcases xs with ⟨rt, pool, st, decl, cf, hooks, ⟨⟩⟩
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    refine ⟨env, upEnv, R0, hm0, ?_⟩
    by_cases he : env = 0#64 ∨ decl = 0#64 ∨ upEnv ≠ 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact hbr
    · rw [ite_eq_right he] at hbr ⊢
      refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hbr fun ⟨ctxRaw, ⟨⟩⟩ m1 h1 => ?_
      by_cases hc : ctxRaw = 0#64
      · rw [ite_eq_left hc] at h1 ⊢; exact h1
      · rw [ite_eq_right hc] at h1 ⊢
        refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ h1 fun ⟨opsRaw, ⟨⟩⟩ m2 h2 => ?_
        by_cases ho : opsRaw = 0#64
        · rw [ite_eq_left ho] at h2 ⊢; exact h2
        · rw [ite_eq_right ho] at h2 ⊢
          rcases h2 with ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk⟩
          exact ⟨a, b, c, d, e, c0, c1, c2, c3, c4, c5,
            o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2,
            fun m3 hm3 => snap_codeSpec_mono_envAddDecl hLe hStM hUpdM (hk m3 hm3)⟩

/-- Lift `sfCheckDeclHooksInSpec ro (sf3bAdCode ...)` into `sf3bEnvAt ... sf3bPreDeclsHooks`
via `#65`'s `sf3b_has_check_decl_hooks_total_safe`! -/
theorem sf3b_has_checkDeclHooksInSpec {L1Mod L2PlainMod L2Mod : Module}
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
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        S_st S_upd S_quot) :=
  sf3b_has_check_decl_hooks_total_safe deps modeV ro hL1Le hndRt hStM hUpdM hQM hSt hUpd hQuot

/-- Weakening `sfCheckDeclHooksInSpec` from `sf3bAdCode` to full `sfAdCodeSpec Γplain Γ`. -/
theorem sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    {xs m Q X}
    (h : sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      S_st S_upd S_quot xs m Q X) :
    sfCheckDeclHooksInSpec ro
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      S_st S_upd S_quot xs m Q X :=
  sfCheckDeclHooksInSpec_codeMono hStM hUpdM hQM
    (fun _ _ _ _ _ _ _ hp => sf3bAdCode_le_sfAdCodeSpec deps modeV ro hp) h

/-- Bundled `ro.codeAddr` witness record for Plain + Mode-V (`lk_sf_ad_*`, `lk_sf_ind_*`,
`lk_sf_mode_v_cb`, `lk_sf_corevm_exec_cb`), plus optional Kissat `lk_sf_native_bin_cb`. -/
structure SfSnapRoAddrs (ro : RoState) where
  ad : SfAdCbAddrs ro
  ind : SfIndCbAddrs ro
  pCb : BitVec 64
  pExec : BitVec 64
  hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb
  hExec : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec

theorem SfSnapRoAddrs.toAdOpsRoMatch {ro : RoState} (ra : SfSnapRoAddrs ro) :
    SfAdOpsRoMatch ro ra.ad.pChk ra.ad.pES ra.ad.pIP ra.ad.pDE ra.ad.pAI :=
  ⟨ra.ad.hChk, ra.ad.hES, ra.ad.hIP, ra.ad.hDE, ra.ad.hAI⟩

theorem SfSnapRoAddrs.toIndOpsRoMatch {ro : RoState} (ra : SfSnapRoAddrs ro) :
    SfIndOpsRoMatch ro ra.ind.pWhnf ra.ind.pInf ra.ind.pChk ra.ind.pEs ra.ind.pEt ra.ind.pDeq :=
  ⟨ra.ind.hWhnf, ra.ind.hInf, ra.ind.hChk, ra.ind.hEs, ra.ind.hEt, ra.ind.hDeq⟩

/-- Dispatch `lk_sf_mode_v_cb` in `sfCanonΓplain` directly into `sfCanonΨ1b ... true ro`. -/
theorem sfCanonΨ1b_true_has_modeVCb {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {pCb : BitVec 64} (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    {xs m Q X}
    (h : sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] xs m Q X) :
    sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro pCb [i64, i64, i64, i64] [i64] xs m Q X :=
  ⟨rfl, rfl, hCb, h⟩

/-- Dispatch `lk_sf_mode_v_cb` in `sfCanonΓplain` directly into `sf3bAdCode ... modeV ro`. -/
theorem sf3bAdCode_has_modeVCb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) {ro : RoState} {pCb : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb) {xs m Q X}
    (h : sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] xs m Q X) :
    sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro pCb
      [i64, i64, i64, i64] [i64] xs m Q X :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hCb, h⟩))

/-- `CodeSpec` monotonicity from `sfCanonΨ1b ... true ro` into `sfModeVAndNbCodeSpec ... ro`. -/
theorem sfCanonΨ1b_le_modeVAndNb {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (ro : RoState) (bins : List VerifiedNativeBin) {p : BitVec 64} {a b : List Ty}
    {xs : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (h : sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro p a b xs m P E) :
    sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro p a b xs m P E :=
  Or.inl h

/-- Dispatch `lk_sf_native_bin_cb` in `sfNativeBinPlainΓ ... bins` into `sfModeVAndNbCodeSpec`. -/
theorem sfModeVAndNbCodeSpec_has_nativeBinCb {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {bins : List VerifiedNativeBin} {pNbCb : BitVec 64}
    (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb) {xs m Q X}
    (h : sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain ro bins "lk_sf_native_bin_cb"
      [i64, i64, i64, i64] [i64] xs m Q X) :
    sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro pNbCb
      [i64, i64, i64, i64] [i64] xs m Q X :=
  Or.inr ⟨hNbCb, rfl, rfl, h⟩

/-! ## 2. Unified `#65 + #68` Concrete Invariants & Complete Initial-State / Locality Discharges -/

/-- Name-depth hygiene (`depth ≤ 64`) for every occupied `LkConstInfo` slot in `d`. -/
@[expose] def sfEnvDepthOk (st : DecodeSt) (d : LkDecodeEnvData) : Prop :=
  d.es ≠ 0#64 →
    ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
      ∀ ci : LkConstInfo, LiveCInfoIn st.1 s.cinfo ci → lkConstInfoNamesDepthOk ci

/-- Unified loop-carried `LkEnv` invariant simultaneously satisfying BOTH `#65`
(`UnivDeclStepTotalSafeBase.sfSafeEnvInv`) AND `#68` (`UnivModeVTotalSafeBase.sfSafeEnvInv`)! -/
@[expose] def sfSnapEnvInv (st : DecodeSt) (envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw d ∧
  UnivModeVTotalSafeBase.sfSafeEnvInv st envRaw d

theorem sfSnapEnvInv_empty (st : DecodeSt) (envRaw : BitVec 64) (hne : envRaw ≠ 0#64) :
    sfSnapEnvInv st envRaw LkDecodeEnvData.empty :=
  ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_empty st envRaw hne,
   UnivModeVTotalSafeBase.sfSafeEnvInv_empty st envRaw hne⟩

theorem sfSnapEnvInv_to_step {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    (h : sfSnapEnvInv st envRaw d) : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw d :=
  h.1

theorem sfSnapEnvInv_to_mv {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    (h : sfSnapEnvInv st envRaw d) : UnivModeVTotalSafeBase.sfSafeEnvInv st envRaw d :=
  h.2

/-- Construct `sfSnapEnvInv` (and hence `#68`'s `sfSafeEnvInv`) directly from `#65`'s
`sfSafeEnvInv`, `d.mem st envRaw`, and `sfEnvDepthOk` — extracting `lkDecodeModel.rawLive`
automatically from `d.mem`! -/
theorem sfSnapEnvInv_of_step_depth {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {m : Mem 64} (hm : d.mem st envRaw m)
    (hStep : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw d)
    (hDep : sfEnvDepthOk st d) : sfSnapEnvInv st envRaw d := by
  refine ⟨hStep, hStep.1, hStep.2.1, fun hne => ?_⟩
  obtain ⟨hcPos, hpow, hcapLt, _, _, _, hlen, _, _, _, hocc, _, _⟩ := hStep.2.2 hne
  refine ⟨hcPos, hpow, hcapLt, hlen, snap_env_mem_rawLive hm hne, fun s hs hst => ?_⟩
  obtain ⟨nm, ci, hnm, _, hci, _⟩ := hocc s hs hst
  exact ⟨⟨nm, snap_liveNameIn_ne_zero hnm, hnm⟩,
    ⟨ci, ⟨snap_liveCInfoIn_ne_zero hci, hci⟩, hDep hne s hs hst ci hci⟩⟩

/-- Direct preservation of `#68`'s `sfSafeEnvInv` when `KeepRaw d.es` holds on non-empty tables. -/
theorem mvSafeEnvInv_preserve_of_pres {stA stB : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {KeepRaw : BitVec 64 → Prop}
    (hE : UnivModeVTotalSafeBase.sfSafeEnvInv stA envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw)
    (hEs : d.es ≠ 0#64 → KeepRaw d.es) :
    UnivModeVTotalSafeBase.sfSafeEnvInv stB envRaw d := by
  refine ⟨hE.1, hE.2.1, fun hne => ?_⟩
  obtain ⟨hcPos, hpow, hcapLt, hlen, ⟨allocSz, htok, hlive⟩, hslots⟩ := hE.2.2 hne
  refine ⟨hcPos, hpow, hcapLt, hlen,
    ⟨allocSz, htok, hp.2 d.es (d.cap.toNat * 32) allocSz (hEs hne) hlive⟩, fun s hs hst => ?_⟩
  obtain ⟨⟨nm, hn⟩, ⟨ci, hc, hdep⟩⟩ := hslots s hs hst
  have hPos : ∀ {ss : List LkEnvSlot}, s ∈ ss →
      0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
    intro ss hm
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst]
        exact ⟨bagAdd_pos_left (bagSingle_pos _),
          bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
      · have ⟨h1, h2⟩ := ih htl
        by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]
          exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
        · rw [ite_eq_right hx]; exact ⟨h1, h2⟩
  have ⟨hN, hC⟩ := hPos hs
  exact ⟨⟨nm, hp.1 s.name (.name nm) hN hn⟩, ⟨ci, hp.1 s.cinfo (.cinfo ci) hC hc, hdep⟩⟩

/-- Frame preservation for `sfSnapEnvInv` across any `LkDecodePreservesOn` preserving `d.bag` and
`d.es` (when `d.es ≠ 0#64`) into a well-formed heap `LkHeapWf stB.1`. -/
theorem sfSnapEnvInv_preserve {stA stB : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {KeepRaw : BitVec 64 → Prop} (hE : sfSnapEnvInv stA envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw)
    (hwf : LkHeapWf stB.1) (hEs : d.es ≠ 0#64 → KeepRaw d.es) : sfSnapEnvInv stB envRaw d :=
  ⟨sfSafeEnvInv_preserve hE.1 hp hwf, mvSafeEnvInv_preserve_of_pres hE.2 hp hEs⟩

/-- Unified `LkTcState` invariant simultaneously satisfying BOTH `#65`'s `sfSafeTcInv` AND `#68`'s
`sfSafeMvTcInv`! Works uniformly for outer loop `TcInv` (`envRaw ≠ 0#64`) AND Mode-V embedded
`MvTcInv` (`mvEnv = 0#64` initially, then synced to `envRaw ≠ 0#64`). -/
@[expose] def sfSnapTcInv (st : DecodeSt) (stRaw envRaw : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  sfSafeTcInv st stRaw envRaw d ∧ sfSafeMvTcInv st stRaw envRaw d

/-- **Zero-Assumption Conversion `#65.sfSafeTcInv` → `#68.sfSafeMvTcInv` (given `d.mem`)**:
for any outer loop state (`envRaw ≠ 0#64`, or `d.envVer = 0#64`), `#65`'s `sfSafeTcInv` together
with `d.mem st stRaw rt 0#64 envRaw` AUTOMATICALLY implies `#68`'s `sfSafeMvTcInv`! -/
theorem sfSafeTcInv_to_mvTcInv_of_mem {st : DecodeSt} {stRaw rt pool envRaw : BitVec 64}
    {d : LkDecodeTcStateData} {m : Mem 64}
    (hm : d.mem st stRaw rt pool envRaw m)
    (hVer0 : envRaw = 0#64 → d.envVer = 0#64)
    (hTc : sfSafeTcInv st stRaw envRaw d) :
    sfSafeMvTcInv st stRaw envRaw d := by
  rcases hTc with ⟨hstNe, hngNe, hnm, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  obtain ⟨⟨m0, hm0⟩, ⟨m1, hm1⟩, ⟨m2, hm2⟩, ⟨m3, hm3⟩, ⟨m4, hm4⟩, ⟨ms0, hms0⟩, ⟨ms1, hms1⟩⟩ :=
    snap_tcState_sub_mem hm
  exact ⟨hstNe, hngNe, hnm, hVer0,
    snap_stepExprMap_to_mv hm0 hc0, snap_stepExprMap_to_mv hm1 hc1,
    snap_stepExprMap_to_mv hm2 hc2, snap_stepExprMap_to_mv hm3 hc3,
    snap_stepExprMap_to_mv hm4 hc4, snap_stepExprPset_to_mv hms0 hs0,
    snap_stepExprPset_to_mv hms1 hs1⟩

theorem sfSnapTcInv_of_step_mem {st : DecodeSt} {stRaw rt pool envRaw : BitVec 64}
    {d : LkDecodeTcStateData} {m : Mem 64}
    (hm : d.mem st stRaw rt pool envRaw m) (henv : envRaw ≠ 0#64)
    (hTc : sfSafeTcInv st stRaw envRaw d) :
    sfSnapTcInv st stRaw envRaw d :=
  ⟨hTc, sfSafeTcInv_to_mvTcInv_of_mem hm (fun h0 => absurd h0 henv) hTc⟩

theorem sfSnapTcInv_init (st : DecodeSt) (stRaw envRaw nm : BitVec 64)
    (hst : stRaw ≠ 0#64) (henv : envRaw ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSnapTcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)) :=
  ⟨UnivDeclStepTotalSafeBase.sfSafeTcInv_init st stRaw envRaw nm hst henv hNm,
   UnivModeVTotalSafeBase.sfSafeTcInv_init st stRaw envRaw nm hst henv hNm⟩

theorem sfSnapTcInv_mvInit (st : DecodeSt) (blk nm : BitVec 64)
    (hblk : blk ≠ 0#64) (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSnapTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64) :=
  ⟨sfSafeTcInv_mvInit st blk nm hblk hNm, sfSafeMvTcInv_init st blk nm hblk hNm⟩

theorem sfSnapTcInv_mvLocal (slabPtr blk : BitVec 64) (_hblk : blk ≠ 0#64) :
    SfMvTcInvLocal slabPtr blk sfSnapTcInv := by
  intro stA stB mvEnv d mTc hMem hTc hp
  have hblk : blk ≠ 0#64 := hTc.1.1
  exact ⟨sfSafeTcInv_mvLocal slabPtr blk hMem hTc.1 hp,
    sfSafeMvTcInv_mvLocal slabPtr blk hblk hMem hTc.2 hp⟩

theorem sfSnapTcInv_mvLocal_any (slabPtr blk : BitVec 64) :
    SfMvTcInvLocal slabPtr blk sfSnapTcInv := fun hMem hTc hp =>
  sfSnapTcInv_mvLocal slabPtr blk hTc.1.1 hMem hTc hp

theorem sfSnapTcInv_sync_env {st : DecodeSt} {blk mvEnv envRaw envVer' : BitVec 64}
    {d : LkDecodeTcStateData} (henv : envRaw ≠ 0#64) (h : sfSnapTcInv st blk mvEnv d) :
    sfSnapTcInv st blk envRaw { d with envVer := envVer' } :=
  ⟨h.1, sfSafeMvTcInv_sync_env henv h.2⟩

theorem sfSnapTcInv_to_step {st : DecodeSt} {stRaw envRaw : BitVec 64} {d : LkDecodeTcStateData}
    (h : sfSnapTcInv st stRaw envRaw d) : sfSafeTcInv st stRaw envRaw d :=
  h.1

theorem sfSnapTcInv_to_mv {st : DecodeSt} {stRaw envRaw : BitVec 64} {d : LkDecodeTcStateData}
    (h : sfSnapTcInv st stRaw envRaw d) : sfSafeMvTcInv st stRaw envRaw d :=
  h.2

/-- Transfer `SfDeclStepTotalSafe` along any `Spec` implication `S1 ≤ S2` and `DeclPre2 → DeclPre1`.
-/
theorem sfDeclStepTotalSafe_weaken_spec
    {S1 S2 : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {DeclPre1 DeclPre2 : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hS : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X)
    (hPre : ∀ d, DeclPre2 d → DeclPre1 d)
    (h : SfDeclStepTotalSafe S1 DeclPre1 EnvInv TcInv needRoots rt hooks HookInv KeepRawHook) :
    SfDeclStepTotalSafe S2 DeclPre2 EnvInv TcInv needRoots rt hooks HookInv KeepRawHook :=
  fun envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
      hrt0 henv0 hst0 hSup hP2 hE hT hNeed hDen hRoot hm =>
    hS _ m _ _ (h envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
      hrt0 henv0 hst0 hSup (hPre d hP2) hE hT hNeed hDen hRoot hm)

/-- **Zero-Assumption Plain `TcInv` Upgrade (`sfSafeTcInv` → `sfSnapTcInv`):**
upgrades any Plain `SfDeclStepTotalSafe` over `#65`'s `sfSafeTcInv` directly to `sfSnapTcInv`
(simultaneously carrying `#65`'s `sfSafeTcInv` AND `#68`'s `sfSafeMvTcInv`!) using
`sfSafeTcInv_to_mvTcInv_of_mem` on `tcData'.mem` in the postcondition! -/
theorem sfDeclStepTotalSafe_plain_to_snapTc
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {rt : BitVec 64} (hM : SpecMono S_decl)
    (hPlain : SfDeclStepTotalSafe S_decl DeclPre EnvInv sfSafeTcInv bagEmpty rt 0#64
      sfPlainHookInv (fun _ => False)) :
    SfDeclStepTotalSafe S_decl DeclPre EnvInv sfSnapTcInv bagEmpty rt 0#64
      sfPlainHookInv (fun _ => False) := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrt0 henv0 hst0 hSup hPre hE hT hNeed hDen hRoot hm
  refine lkCps_mono hM
    (hPlain envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
      hrt0 henv0 hst0 hSup hPre hE hT.1 hNeed hDen hRoot hm)
    fun ⟨_, ⟨⟩⟩ m' hPost => ?_
  rcases hPost with ⟨st', ex', hb', envData', tcData', hp', hE', hT', hm'⟩
  obtain ⟨mTc', hmTc'⟩ := snap_subMem_of_sep
    (by fperm hm' : (tcData'.mem st' stRaw rt 0#64 envRaw ⋆ _) m')
  exact ⟨st', ex', hb', envData', tcData', hp', hE',
    sfSnapTcInv_of_step_mem hmTc' henv0 hT', hm'⟩

/-! ## 3. Wired `#68` Mode-V & Kissat `NativeBin` Accel-Dispatch + `#64` `.inductDecl` Bridges -/

/-- Wire `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe` directly onto `sfCanonΨ1b ... true ro`
(discharging `hΨ` from `ra.hCb` and `hExecAddr` from `ra.hExec`!). -/
theorem sfModeV_accelCb_on_Ψ1b {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt blk rsl ev roH pm cw cs pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np
      ra.pExec pes mvM) :
    SfModeVAccelCbTotalSafe (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro)
      rt ra.pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) :=
  lkSfModeVCb_satisfies_accelCbTotalSafe deps ro hL1Le hndRt hCpM hChkPrf ra.hExec hMvMeta
    (fun _ _ _ _ h => sfCanonΨ1b_true_has_modeVCb ra.hCb h) hPrfSafe

/-- Wire `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe` onto `sf3bAdCode ... modeV ro`! -/
theorem sfModeV_accelCb_on_sf3bAdCode {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt blk rsl ev roH pm cw cs pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np
      ra.pExec pes mvM) :
    SfModeVAccelCbTotalSafe (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      rt ra.pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) :=
  lkSfModeVCb_satisfies_accelCbTotalSafe deps ro hL1Le hndRt hCpM hChkPrf ra.hExec hMvMeta
    (fun _ _ _ _ h => sf3bAdCode_has_modeVCb modeV ra.hCb h) hPrfSafe

/-- Wire `#68`'s `lkSfModeVCb_satisfies_accelCbTotalSafe` directly onto Pass-2 `WithNb` Layer-1b
`sfModeVAndNbCodeSpec ... bins ro`! -/
theorem sfModeV_accelCb_on_withNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt blk rsl ev roH pm cw cs pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np
      ra.pExec pes mvM) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r bins) ro)
      rt ra.pCb (blk + 296#64)
      (lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM)
      (SfModeVRootsIn rsl ev roH pm cw cs pes) :=
  lkSfModeVCb_satisfies_accelCbTotalSafe deps ro hL1Le hndRt hCpM hChkPrf ra.hExec hMvMeta
    (fun _ _ _ _ h => sfCanonΨ1b_le_modeVAndNb ro bins (sfCanonΨ1b_true_has_modeVCb ra.hCb h))
    hPrfSafe

/-- **Wired `#68` `lkTcAccelDispatch_modeV_total_safe` on `sfCanonΨ1b ... true ro`:**
discharges `hBodyLocal`, `hCbSafe`, `hCbCtxNz`, and `hΨ` completely — leaving ONLY
`SfModeVCheckProofSafe`! -/
theorem sfModeV_accelDispatch_on_Ψ1b {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (ra : SfSnapRoAddrs ro)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {tc e stPtr rt envP fuel0 blk rsl ev roH pm cw cs pins np hits misses rej curE1 curE2 curNm :
      BitVec 64}
    {inHook wpMode curErr curPad : BitVec 32}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hrt0 : rt ≠ 0#64) (hblk0 : blk ≠ 0#64) (hCtxNz : blk + 296#64 ≠ 0#64)
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hEnvSafe : envP ≠ 0#64 → UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData)
    (hE : e ≠ 0#64 → isTaggedScalar e = false →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE) ∧
        0 < roots e)
    (hPrfSafe : SfModeVCheckProofSafe S_chkPrf rt blk rsl ev roH pm cw cs pins np ra.pExec pes mvM)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
           cell64 (tc + 104#64) (blk + 400#64) ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           (if blk + 400#64 = 0#64 then emp
            else lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) inHook wpMode
                   hits misses rej ⋆
                 lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec
                   pes mvM st hBag) ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (hits' misses' rej' : BitVec 64) (curErr' : BitVec 32)
       (envData' : LkDecodeEnvData) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (envP ≠ 0#64 → UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) (blk + 400#64) ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (if blk + 400#64 = 0#64 then emp
         else lkAccelHooksMem (blk + 400#64) ra.pCb (blk + 296#64) inHook wpMode
                hits' misses' rej' ⋆
              lkDecodeModeVBlkBodyInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np ra.pExec
                pes mvM st' hBag') ⋆ F) m' →
      Q (res, ()) m') :
    lkCps (lkTcAccelDispatchSpec (sfCanonΨ1b L1Mod L2PlainMod semL2Plain true ro))
      (tc, e, ()) Q m :=
  lkTcAccelDispatch_modeV_total_safe hrt0 hMvRoots hEnvSafe hE
    (lkDecodeModeVBlkBodyInv_safe_local hblk0 hMvRoots)
    (fun _ _ _ _ _ => sfModeV_accelCb_on_Ψ1b deps ro hL1Le hndRt ra hCpM hChkPrf hMvMeta hPrfSafe)
    (fun _ _ _ _ => hCtxNz) hm hOut

/-- **Wired `#68` Kissat `lkSfNativeBinCb_kissat_total_safe` → `SfModeVAccelCbTotalSafe` on
`sfModeVAndNbCodeSpec ... [bvSolveVerifiedBin] ro`** (`werr0 := 0#32`, ZERO `hpoly` hyps)! -/
theorem sfKissat_nativeBinCb_accelCb_on_withNb {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {pNbCb : BitVec 64} (hNbCb : ro.codeAddr "lk_sf_native_bin_cb" = some pNbCb)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro) nbPreCbGates).Has
      "lk_sf_nb_check_proof" S_chkPrf)
    {rt cbCtx blk pins np tbl trBuf singH sbaH zbaH u64H : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rsl ev roH pm cw cs : BitVec 64}
    (hPrfSafe : SfNativeBinCheckProofSafe [bvSolveVerifiedBin] S_chkPrf rt cbCtx blk pins np tbl
      trBuf singH sbaH zbaH u64H pes mvM rsl ev roH pm cw cs) :
    SfModeVAccelCbTotalSafe
      (sfModeVAndNbCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (fun r => sfNativeBinPlainΓ L1Mod L2PlainMod semL2Plain r [bvSolveVerifiedBin]) ro)
      rt pNbCb cbCtx
      (SfNativeBinCtxInv ro [bvSolveVerifiedBin] rt cbCtx blk pins np tbl trBuf singH sbaH zbaH
        u64H pes mvM rsl ev roH pm cw cs)
      (fun roots => SfModeVRootsIn rsl ev roH pm cw cs pes roots ∧ 0 < roots u64H) := by
  intro wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver uc pi cpi envData
    st roots hBag F_cb m Q _ _ _ _ ⟨hMvRoots, hu64⟩ hE _ hEnvSafe hm hOut
  refine sfModeVAndNbCodeSpec_has_nativeBinCb hNbCb
    (lkSfNativeBinCb_kissat_total_safe deps ro hL1Le hndRt hCpM hChkPrf hMvRoots hu64
      (fun _ _ _ _ _ => hE) hEnvSafe hm hPrfSafe fun rawR werr' envData' st' ex' hBag' m'
        hp' hEnv' hRes' hWerr' hm' => ?_)
  refine hOut rawR werr' envData' st' ex' hBag' m' hp' hEnv' ?_ hWerr' hm'
  rcases hRes' with rfl | ⟨outE, _, _, _, _, _, _, _, hden, hns, hgnd⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨outE, hden, hns, hgnd⟩

/-- Inner `IndTcInv` matching `#65`'s `sfSafeTcInv` modulo `stRaw' ≠ 0#64` (so `hIndTcInit` holds
unconditionally for ANY `stRaw'` and recovers full `sfSafeTcInv` whenever `stRaw' ≠ 0#64`!). -/
@[expose] def sfSnapIndTcInv (st : DecodeSt) (_stRaw _envRaw : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  d.ngPfx ≠ 0#64 ∧
  (∃ nmVal : LkName, lkDecodeModel.denName st d.ngPfx nmVal) ∧
  UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d.c0 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d.c1 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d.c2 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d.c3 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprMapInv st d.c4 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprPsetInv st d.s0 ∧
  UnivDeclStepTotalSafeBase.sfSafeExprPsetInv st d.s1

/-- Inductive-branch `EnvInv` preserving ALL structural, count, probe, and denotation invariants of
`#65`'s `sfSafeEnvInv` across ANY `LkDecodePreservesOn` (no `LkHeapWf` needed for `hEnvPres`!). -/
@[expose] def sfSnapIndEnvInv (st : DecodeSt) (envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  envRaw ≠ 0#64 ∧
  (d.es = 0#64 →
    d.cap = 0#64 ∧ d.len = 0#64 ∧ d.tombs = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧
    d.cap.toNat < 2 ^ 59 ∧
    d.cap.toNat * 32 ≤ allocCap (d.cap.toNat * 32) ∧
    allocCap (d.cap.toNat * 32) ≤ 2 ^ 64 ∧
    d.tokEs = some (allocCap (d.cap.toNat * 32)) ∧
    d.slots.length = d.cap.toNat ∧
    lkEnvCountUsed d.slots = d.len.toNat ∧
    lkEnvCountTombs d.slots = d.tombs.toNat ∧
    LkEnvProbeWf d.slots ∧
    (∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
        LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) ∧
    (∀ s ∈ d.slots, (s.state &&& 3#64) ≠ 1#64 → s.name = 0#64))

theorem sfSnapIndEnvInv_of_step {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    (h : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envRaw d) : sfSnapIndEnvInv st envRaw d :=
  ⟨h.1, h.2.1, fun hes => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ := h.2.2 hes
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

theorem sfSnapIndEnvInv_preserve {stA stB : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {KeepRaw : BitVec 64 → Prop} (hE : sfSnapIndEnvInv stA envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) : sfSnapIndEnvInv stB envRaw d := by
  refine ⟨hE.1, hE.2.1, fun hes => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hocc, hunu⟩ := hE.2.2 hes
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun s hs hu => ?_, hunu⟩
  obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := hocc s hs hu
  have hPos : ∀ {ss : List LkEnvSlot}, s ∈ ss →
      0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
    intro ss hm
    induction ss with
    | nil => cases hm
    | cons x xs ih =>
      dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hu]
        exact ⟨bagAdd_pos_left (bagSingle_pos _),
          bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
      · have ⟨ha, hb⟩ := ih htl
        by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]
          exact ⟨bagAdd_pos_right (bagAdd_pos_right ha), bagAdd_pos_right (bagAdd_pos_right hb)⟩
        · rw [ite_eq_right hx]; exact ⟨ha, hb⟩
  have ⟨hnB, hcB⟩ := hPos hs
  exact ⟨nm, ci, (hp.1 s.name (.name nm) hnB ⟨snap_liveNameIn_ne_zero hnm, hnm⟩).2, hh,
    (hp.1 s.cinfo (.cinfo ci) hcB ⟨snap_liveCInfoIn_ne_zero hci, hci⟩).2, hcn⟩

/-- **Wired `#64` `.inductDecl` Snap into `sfSnapIndEnvInv` + `sfSnapTcInv` + `SfSnapRoAddrs`:**
discharges ALL `8` side conditions (`hRoAd`, `hRoInd`, `hPsiInd`, `hEnvPres`, `hTcLoc`,
`hIndTcInit`, `hHookLocal`, `hHookBase`) in Plain mode via `#64`'s `sfDeclStepTotalSafe_induct_only`
and `sf3bAdCode_has_ad_add_inductive`! -/
theorem sfInduct_checkDeclHooks_plain_of_addInd {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (ra : SfSnapRoAddrs ro) {rt : BitVec 64}
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hAddIndM : SpecMono S_addInd)
    (hAddIndHas : (sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_env_add_inductive" S_addInd)
    (hAddIndSafe : ∀ (envRaw stRaw declPtr ctxOuter opsOuter stRaw' ctxRaw' opsRaw' : BitVec 64)
        (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (isUnsafe : Bool)
        (tokS' tokC' tokO' : Nat)
        (st st4 : DecodeSt) (restRoots hBag ex4 : Bag)
        (envData : LkDecodeEnvData) (tcData indTc0 : LkDecodeTcStateData)
        (m4 : Mem 64) (K : Post [i32]) (Fouter : Mem 64 → Prop),
      ctxOuter ≠ 0#64 → rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 →
      stRaw' ≠ 0#64 → ctxRaw' ≠ 0#64 → opsRaw' ≠ 0#64 →
      sfSnapTcInv st stRaw envRaw tcData →
      (∀ q, 0 < bagEmpty q → 0 < restRoots q) →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isUnsafe) →
      0 < restRoots declPtr →
      lkDecodeModel.rawLive st4 stRaw' 216 tokS' →
      lkDecodeModel.rawLive st4 ctxRaw' 40 tokC' →
      lkDecodeModel.rawLive st4 opsRaw' 56 tokO' →
      LkDecodePreservesOn st st4 (bagAdd tcData.bag restRoots)
        (fun q => q = envRaw ∨ q = ctxOuter ∨ False ∨ ∀ mF, Fouter mF → q ∈ mF) →
      sfSnapIndEnvInv st4 envRaw envData →
      sfSafeTcInv st4 stRaw' envRaw indTc0 →
      let Fcall := lkSfIndTcOpsMem opsRaw' ra.ind.pWhnf ra.ind.pInf ra.ind.pChk ra.ind.pEs
          ra.ind.pEt ra.ind.pDeq ctxRaw' ⋆
        lkDecodeModel.rawSlack stRaw' 216 tokS' ⋆ lkDecodeModel.rawSlack ctxRaw' 40 tokC' ⋆
        lkDecodeModel.rawSlack opsRaw' 56 tokO' ⋆
        lkSfCtxMem ctxOuter stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
        sfOptErrSlot (opsOuter + 48#64) ⋆ Fouter
      (lkDecodeModel.inv rt st4 (bagAdd envData.bag (bagAdd indTc0.bag
          (bagAdd hBag (bagAdd ex4 (bagAdd tcData.bag restRoots))))) ⋆
        envData.mem st4 envRaw ⋆ indTc0.mem st4 stRaw' rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw' stRaw' 0#64 0#64 0#64 0#32 0#32 ⋆ sfPlainHookInv st4 hBag ⋆ Fcall) m4 →
      (∀ (irc : BitVec 32) (st5 : DecodeSt) (ex5 hBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (innerErr : BitVec 32)
          (m5 : Mem 64),
        LkDecodePreservesOn st4 st5 (bagAdd ex4 (bagAdd tcData.bag restRoots))
          (fun q => q = envRaw ∨ q = stRaw' ∨ q = ctxRaw' ∨ q = opsRaw' ∨
            False ∨ ∀ mF, Fcall mF → q ∈ mF) →
        sfSnapIndEnvInv st5 envRaw envData' →
        sfSafeTcInv st5 stRaw' envRaw indTc' →
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd envData'.bag
            (bagAdd indTc'.bag (bagAdd hBag' (bagAdd ex4 (bagAdd tcData.bag restRoots)))))) ⋆
          envData'.mem st5 envRaw ⋆ indTc'.mem st5 stRaw' rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw' stRaw' 0#64 0#64 0#64 innerErr 0#32 ⋆ sfPlainHookInv st5 hBag' ⋆
          Fcall) m5 →
        K (irc, ()) m5) →
      S_addInd (rt, 0#64, envRaw, declPtr, opsRaw', ()) m4 K (fun _ _ _ _ => False)) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkCWrapVoidSpec (lkLeanAddDeclSpec
          (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
          S_quot S_ax S_def S_thm S_opq S_mut)))
      (fun d => match d with | .inductDecl _ _ _ _ => True | _ => False)
      sfSnapIndEnvInv sfSnapTcInv bagEmpty rt 0#64
      sfPlainHookInv (fun _ => False) :=
  sfDeclStepTotalSafe_induct_only (IndTcInv := sfSnapIndTcInv)
    ra.toAdOpsRoMatch ra.toIndOpsRoMatch
    (fun _ _ _ _ hs => sf3bAdCode_has_ad_add_inductive deps api hL2Sub modeV ro hL1Le hndRt
      hfl hsc ra.ad.hAI hAddIndM hAddIndHas hs)
    (fun hE hR _ hp => sfSnapIndEnvInv_preserve hE (hp.mono hR (fun _ h => h)))
    (fun stRaw => sfSnapTcInv_mvLocal_any rt stRaw)
    (fun _ _ _ stI _ hNm =>
      ⟨lkDecodeModel.den_ne_zero stI _ _ hNm, ⟨lkKernelFreshName, hNm⟩,
       UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprMapInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty stI,
       UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_empty stI⟩)
    (fun _ => fun {_ _ _ _} ⟨heq, hemp⟩ _ => ⟨heq, hemp⟩)
    (fun _ _ _ _ _ h => False.elim h)
    fun envRaw stRaw declPtr ctxO opsO stRaw' ctxRaw' opsRaw' lps np tys isU tS tC tO st st4
        restRoots hBag ex4 envData tcData indTc0 m4 K Fouter hco hrt henv hst hs' hc' ho'
        hTc hNeed hDen hRoot hlS hlC hlO hp04 hE4 hI4 hm4 hK =>
      hAddIndSafe envRaw stRaw declPtr ctxO opsO stRaw' ctxRaw' opsRaw' lps np tys isU tS tC tO
        st st4 restRoots hBag ex4 envData tcData indTc0 m4 K Fouter hco hrt henv hst hs' hc' ho'
        hTc hNeed hDen hRoot hlS hlC hlO hp04 hE4 ⟨hs', hI4⟩ hm4
        fun irc st5 ex5 hb' ed' indTc' ie' m5 hp45 hE5 hI5 hm5 =>
          hK irc st5 ex5 hb' ed' indTc' ie' m5 hp45 hE5 hI5.2 hm5

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfCheckDeclHooksInSpec
#assert_std3 sfCheckDeclHooksInSpec_eq_totalSafeSpec
#assert_std3 sfCheckDeclHooksInSpec_mono
#assert_std3 sfCheckDeclHooksInSpec_codeMono
#assert_std3 sf3b_has_checkDeclHooksInSpec
#assert_std3 sfCheckDeclHooksInSpec_sf3b_to_sfAdCodeSpec
#assert_std3 SfSnapRoAddrs
#assert_std3 SfSnapRoAddrs.toAdOpsRoMatch
#assert_std3 SfSnapRoAddrs.toIndOpsRoMatch
#assert_std3 sfCanonΨ1b_true_has_modeVCb
#assert_std3 sf3bAdCode_has_modeVCb
#assert_std3 sfCanonΨ1b_le_modeVAndNb
#assert_std3 sfModeVAndNbCodeSpec_has_nativeBinCb
#assert_std3 sfEnvDepthOk
#assert_std3 sfSnapEnvInv
#assert_std3 sfSnapEnvInv_empty
#assert_std3 sfSnapEnvInv_to_step
#assert_std3 sfSnapEnvInv_to_mv
#assert_std3 sfSnapEnvInv_of_step_depth
#assert_std3 mvSafeEnvInv_preserve_of_pres
#assert_std3 sfSnapEnvInv_preserve
#assert_std3 sfSnapTcInv
#assert_std3 sfSafeTcInv_to_mvTcInv_of_mem
#assert_std3 sfSnapTcInv_of_step_mem
#assert_std3 sfSnapTcInv_init
#assert_std3 sfSnapTcInv_mvInit
#assert_std3 sfSnapTcInv_mvLocal
#assert_std3 sfSnapTcInv_mvLocal_any
#assert_std3 sfSnapTcInv_sync_env
#assert_std3 sfSnapTcInv_to_step
#assert_std3 sfSnapTcInv_to_mv
#assert_std3 sfDeclStepTotalSafe_weaken_spec
#assert_std3 sfDeclStepTotalSafe_plain_to_snapTc
#assert_std3 sfModeV_accelCb_on_Ψ1b
#assert_std3 sfModeV_accelCb_on_sf3bAdCode
#assert_std3 sfModeV_accelCb_on_withNb
#assert_std3 sfModeV_accelDispatch_on_Ψ1b
#assert_std3 sfKissat_nativeBinCb_accelCb_on_withNb
#assert_std3 sfSnapIndTcInv
#assert_std3 sfSnapIndEnvInv
#assert_std3 sfSnapIndEnvInv_of_step
#assert_std3 sfSnapIndEnvInv_preserve
#assert_std3 sfInduct_checkDeclHooks_plain_of_addInd

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
