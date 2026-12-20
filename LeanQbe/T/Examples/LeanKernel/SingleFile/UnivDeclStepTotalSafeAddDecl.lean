/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Discharge of `lk_env_add_decl` Across All 7 Declaration Kinds
(`SingleFile/UnivDeclStepTotalSafeAddDecl`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` discharge of `SfAddDeclStepTotalSafe` for real compiled `lk_env_add_decl`
(`lkEnvAddDeclExtSpec`) over `lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`, covering ALL 7
declaration kinds (`.axDecl`, `.defnDecl` [safe + unsafe rollback], `.thmDecl`, `.opaqueDecl`,
`.quotDecl` [`decl = 9#64`], `.mutualDefnDecl` [hdr + add + body + rollback], and `.inductDecl`). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDecl

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.ExprMap Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.QuotProofs Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open Env.AddDecl Env.AddDeclProofs
open Kernel Wp Wp2 FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeAddDecl leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain lkSfAllocTcSpec lkSfFreeTcSpec lkSfSyncCtxEnvSpec
  lkTcStateClearCachesExtSpec lkTcDestroyExtSpec lkSfAdAddInductiveSpec lkSfAdAddInductiveRunSpec

private theorem lkDecode_listHead_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: vs) sc)
    (hQ : Q (v0, ()) m) :
    lkListHeadSpec (p, ()) m Q (fun _ _ _ _ => False) :=
  lkDecode_fieldGet0_ctor_ad hm hc hQ

private theorem lkDecode_listTail_ctor_ad {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {tag : Nat} {v0 v1 : BitVec 64} {vs : List (BitVec 64)}
    {sc : List UInt8} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hc : LkTwoZoneCtor st.1 LkPersistMap.empty p tag (v0 :: v1 :: vs) sc)
    (hQ : Q (v1, ()) m) :
    lkListTailSpec (p, ()) m Q (fun _ _ _ _ => False) :=
  lkDecode_fieldGet1_ctor_ad hm hc hQ

private theorem sfAd_rollbackMutual_step {ro : RoState}
    {rt envRaw stRaw ctxRaw opsRaw stop : BitVec 64}
    {le errSlot : BitVec 32} {addrs : SfAdCbAddrs ro} {rest : Bag} {F_out : Mem 64 → Prop}
    {vs : List LkDefinitionVal} {cur : BitVec 64} {st : DecodeSt} {ex : Bag}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {m : Mem 64} {Q : Post []}
    (hvs : LkListRealizes st.1 LkPersistMap.empty
      (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) vs cur)
    (hcurR : HeapReach st.1 (fun q => 0 < rest q) cur)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hCont : ∀ (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st' ex' envData' tcData
        le errSlot m' → Q () m') :
    lkEnvRollbackMutualExtSpec (rt, 0#64, envRaw, cur, stop, ()) m Q (fun _ _ _ _ => False) := by
  have hdEx : ∀ (L : List LkDefinitionVal) (p0 : BitVec 64),
      LkListRealizes st.1 LkPersistMap.empty
        (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) L p0 →
      ∃ d : Nat, ∀ (stX : DecodeSt) (exX : Bag) (edX : LkDecodeEnvData) (mX : Mem 64),
        LkDecodePreservesReach st stX rest (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
        HeapReach st.1 (fun q => 0 < rest q) p0 →
        SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out stX exX edX tcData
          le errSlot mX →
        lkRollbackListSegExt rt 0#64 envRaw stop d p0 mX Q := by
    intro L; induction L with
    | nil =>
      intro p0 hL
      exact ⟨0, fun stX exX edX mX hpX _ hRunX =>
        ⟨Or.inr (by rw [hL]; decide), hCont stX exX edX mX hpX hRunX⟩⟩
    | cons x0 xs0 ihL =>
      intro p0 hL
      by_cases hp0 : p0 = stop
      · exact ⟨0, fun stX exX edX mX hpX _ hRunX =>
          ⟨Or.inl hp0, hCont stX exX edX mX hpX hRunX⟩⟩
      rcases hL with ⟨xvp, xnxt, xhc, xhdv, xhtl⟩
      obtain ⟨dn, hdn⟩ := ihL xnxt xhtl
      refine ⟨dn + 1, fun stX exX edX mX hpX hp0R hRunX => ?_⟩
      rcases x0 with ⟨⟨xnm, xlps, xty⟩, xval, xhints, xsaf, xall⟩
      rcases xhdv with ⟨xcvp, xvalp, xhp, xap, xhvC, ⟨xnp, xlp, xtp, xhcvC, xhnm, _, _⟩, _⟩
      have hxvpR := reach_ctor_child_ad hp0R xhc List.mem_cons_self
      have hxnxtR := reach_ctor_child_ad hp0R xhc (List.mem_cons_of_mem _ List.mem_cons_self)
      have hxcvpR := reach_ctor_child_ad hxvpR xhvC List.mem_cons_self
      have hxnpR := reach_ctor_child_ad hxcvpR xhcvC List.mem_cons_self
      have xhcX := lkTwoZoneCtor_monoOn hpX.2.to_lkHeapMonoOn hp0R xhc
      have xhvCX := lkTwoZoneCtor_monoOn hpX.2.to_lkHeapMonoOn hxvpR xhvC
      have xhcvCX := lkTwoZoneCtor_monoOn hpX.2.to_lkHeapMonoOn hxcvpR xhcvC
      have xhnmX := liveNameIn_mono_on hpX.2 (heapClosed_reach st.1 _) hxnpR xhnm
      refine ⟨hp0, xhcX.2.1, ?_⟩
      refine lkDecode_listHead_ctor_ad (by fperm hRunX.2.2) xhcX ?_
      refine lkDecode_ctorGet0_ctor_ad (by fperm hRunX.2.2) xhvCX ?_
      refine lkDecode_fieldGet0_ctor_ad (by fperm hRunX.2.2) xhcvCX ?_
      refine sfAd_envErase_step xhnmX hRunX fun _ stY exY edY mY hpY hRunY => ?_
      have hpXY := hpX.trans hpY
      have xhcY := lkTwoZoneCtor_monoOn hpXY.2.to_lkHeapMonoOn hp0R xhc
      refine lkDecode_listTail_ctor_ad (by fperm hRunY.2.2) xhcY ?_
      exact hdn stY exY edY mY hpXY hxnxtR hRunY
  obtain ⟨d, hd⟩ := hdEx vs cur hvs
  exact ⟨d, hd st ex envData m (LkDecodePreservesReach.refl _ _ _) hcurR hRun⟩

/-- Segment predicate: `prev` walks through `pre` list nodes in `H` to reach `cur`. -/
private def LkDefnListSeg (H : LkHeapMap) : List LkDefinitionVal → BitVec 64 → BitVec 64 → Prop
  | [], prev, cur => prev = cur
  | dv :: rest, prev, cur =>
    ∃ vp nxt, LkTwoZoneCtor H LkPersistMap.empty prev 1 [vp, nxt] [] ∧
      dv.Realizes H LkPersistMap.empty vp ∧ LkDefnListSeg H rest nxt cur

private theorem lkDefnListSeg_snoc {H : LkHeapMap} :
    ∀ {pre : List LkDefinitionVal} {dv : LkDefinitionVal} {vs cur nxt vp : BitVec 64},
      LkDefnListSeg H pre vs cur →
      LkTwoZoneCtor H LkPersistMap.empty cur 1 [vp, nxt] [] →
      dv.Realizes H LkPersistMap.empty vp →
      LkDefnListSeg H (pre ++ [dv]) vs nxt
  | [], _, _, _, _, _, rfl, hc, hdv => ⟨_, _, hc, hdv, rfl⟩
  | _ :: _, _, _, _, _, _, ⟨vp0, nxt0, hc0, hdv0, hseg⟩, hc, hdv =>
    ⟨vp0, nxt0, hc0, hdv0, lkDefnListSeg_snoc hseg hc hdv⟩

private theorem lkDefnListSeg_mono_on {S : BitVec 64 → Prop} {H1 H2 : LkHeapMap}
    (hle : LkHeapLeOn S H1 H2) (hcl : HeapClosed H1 S) :
    ∀ {pre : List LkDefinitionVal} {prev cur : BitVec 64}, S prev →
      LkDefnListSeg H1 pre prev cur → LkDefnListSeg H2 pre prev cur
  | [], _, _, _, rfl => rfl
  | _ :: _, _, _, hS, ⟨vp, nxt, hc, hdv, hseg⟩ =>
    ⟨vp, nxt, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc,
     liveDefnVal_mono_on_ad hle hcl (hcl _ _ hS (Or.inl ⟨_, _, _, hc, List.mem_cons_self⟩)) hdv,
     lkDefnListSeg_mono_on hle hcl
       (hcl _ _ hS (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)) hseg⟩

private theorem sfAd_mutualDup_seg {ro : RoState}
    {rt envRaw stRaw ctxRaw opsRaw cur vnm : BitVec 64}
    {vnmV : LkName} {le errSlot : BitVec 32} {addrs : SfAdCbAddrs ro} {rest ex : Bag}
    {F_out : Mem 64 → Prop} {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {st : DecodeSt} {m : Mem 64} {Q : Post [.bool, i32]} {K : Mem 64 → Prop}
    (hvnm : LiveNameIn st.1 vnm vnmV)
    (hRun : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs rest F_out st ex envData tcData
      le errSlot m)
    (hErr : Q (false, 13#32, ()) m) (hK : K m) :
    ∀ {pre : List LkDefinitionVal} {prev : BitVec 64},
      LkDefnListSeg st.1 pre prev cur →
      ∃ d : Nat, lkMutualDupSeg 0#64 cur vnm d prev m Q K
  | [], prev, hseg => ⟨0, hseg, hK⟩
  | dv :: pre', prev, ⟨vp, nxt, hc, hdv, hseg⟩ => by
    by_cases hpc : prev = cur
    · exact ⟨0, hpc, hK⟩
    obtain ⟨dn, hdn⟩ := sfAd_mutualDup_seg hvnm hRun hErr hK hseg
    rcases dv with ⟨⟨pnm, _, _⟩, _, _, _, _⟩
    rcases hdv with ⟨pcv, _, _, _, hvC, ⟨pnp, _, _, hcvC, hpnm, _, _⟩, _⟩
    refine ⟨dn + 1, hpc, ?_⟩
    refine lkDecode_listHead_ctor_ad (by fperm hRun.2.2) hc ?_
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun.2.2) hvC ?_
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun.2.2) hcvC ?_
    dsimp only; by_cases hpq : pnp = vnm
    · rw [ite_eq_left hpq]; exact hErr
    · rw [ite_eq_right hpq]
      dsimp only [lkCps, Env.ProofsUpstreamBase.lkNameEqSpec]
      refine ⟨pnm, vnmV, lkDecodeInv_liveName_to_upNameAt (by fperm hRun.2.2) hpnm,
        lkDecodeInv_liveName_to_upNameAt (by fperm hRun.2.2) hvnm, ?_⟩
      by_cases heq : (if pnm = vnmV then (1#32 : BitVec 32) else 0#32) ≠ 0#32
      · rw [ite_eq_left heq]; exact hErr
      · rw [ite_eq_right heq]
        exact lkDecode_listTail_ctor_ad (by fperm hRun.2.2) hc hdn

/-- Factored `.mutualDefnDecl` handler (`lkLeanAddMutualExtSpec`) covering empty/safe rejection,
header loop, provisional add loop with `lk_cinfo_mk_defn` + rollback, and body-check loop! -/
private theorem sfAd_mutualDefn_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw declPtr : BitVec 64}
    {addrs : SfAdCbAddrs ro} {restRoots : Bag} {F_out : Mem 64 → Prop}
    {vs : List LkDefinitionVal} {st : DecodeSt} {envData : LkDecodeEnvData}
    {tcData : LkDecodeTcStateData} {m : Mem 64} {Q : Post [.bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB) (hsc : 2 * stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    {Γ1 : Env} (leaf : SfAddDeclLeafTotalSafe Γ1 rt)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64)
    (hOpsNe : opsRaw ≠ 0#64) (hOutNe : opsRaw + 48#64 ≠ 0#64) (hdeclNe : declPtr ≠ 0#64)
    (hMut : (LkDecl.mutualDefnDecl vs).Realizes st.1 LkPersistMap.empty declPtr)
    (hDeclR : HeapReach st.1 (fun q => 0 < restRoots q) declPtr)
    (hRun0 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out st bagEmpty
      envData tcData 0#32 0#32 m)
    (hFin : ∀ {ok : Bool} {err : BitVec 32} {st' : DecodeSt} {ex' : Bag}
        {ed' : LkDecodeEnvData} {td' : LkDecodeTcStateData} {es' : BitVec 32} {m' : Mem 64},
      LkDecodePreservesReach st st' restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out st' ex' ed' td'
        0#32 es' m' → Q (ok, err, ()) m') :
    let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    lkLeanAddMutualExtSpec (lkLeanCheckConstantValExtSpec Ψ3b leaf.S_st)
      (lkLeanCheckValHasTypeExtSpec Ψ3b leaf.S_st)
      (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) leaf.S_upd)
      (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  rcases hMut with ⟨vsP, hdeclC, hvsL⟩
  have hvsR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
  dsimp only [lkLeanAddMutualExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
  refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
  dsimp only; rw [ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
  refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
  cases vs with
  | nil =>
    have hsc : isTaggedScalar vsP = true := by rw [hvsL]; decide
    dsimp only; rw [ite_eq_left (Or.inr hsc)]
    exact hFin (LkDecodePreservesReach.refl _ _ _) hRun0
  | cons dv0 vsTail =>
    rcases hvsL with ⟨vp0, nxt0, hvsC, hdv0, htl0⟩
    rw [ite_eq_right (not_or.mpr ⟨hvsC.1, by rw [hvsC.2.1]; decide⟩)]
    refine lkDecode_listHead_ctor_ad (by fperm hRun0.2.2) hvsC ?_
    rcases dv0 with ⟨cv0, val0, hints0, saf0, all0⟩
    rcases hdv0 with ⟨cvp0, valp0, hp0v, ap0, hvC0, hcv0, hval0, hhi0, hall0⟩
    refine lkDecode_scalarU8_ctor_ad (by fperm hRun0.2.2) hvC0 ?_
    let safW := saf0.toU8.toNat.toUInt8.toBitVec.setWidth 32
    dsimp only; by_cases hsaf1 : safW = 1#32
    · rw [ite_eq_left hsaf1]; exact hFin (LkDecodePreservesReach.refl _ _ _) hRun0
    rw [ite_eq_right hsaf1]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC0 ?_
    rcases cv0 with ⟨nm0, lps0, ty0⟩
    rcases hcv0 with ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩
    have hvp0R := reach_ctor_child_ad hvsR hvsC List.mem_cons_self
    have hcvp0R := reach_ctor_child_ad hvp0R hvC0 List.mem_cons_self
    have hlp0R := reach_ctor_child_ad hcvp0R hcvC0 (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hcvC0 ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    let vsAll := ⟨⟨nm0, lps0, ty0⟩, val0, hints0, saf0, all0⟩ :: vsTail
    have hvsAllL : LkListRealizes st.1 LkPersistMap.empty
        (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) vsAll vsP :=
      ⟨vp0, nxt0, hvsC, ⟨cvp0, valp0, hp0v, ap0, hvC0,
        ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩, hval0, hhi0, hall0⟩, htl0⟩
    have hBody : ∀ (L : List LkDefinitionVal) (curB : BitVec 64),
        LkListRealizes st.1 LkPersistMap.empty
          (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) L curB →
        HeapReach st.1 (fun q => 0 < restRoots q) curB →
        ∀ (stB : DecodeSt) (exB : Bag) (edB : LkDecodeEnvData) (tdB : LkDecodeTcStateData)
          (esB : BitVec 32) (mB : Mem 64),
          LkDecodePreservesReach st stB restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
          SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out stB exB edB tdB
            0#32 esB mB →
          lkMutualBodySegExt (lkLeanCheckValHasTypeExtSpec Ψ3b leaf.S_st)
            rt 0#64 envRaw vsP opsRaw safW L.length curB mB Q := by
      intro L; induction L with
      | nil =>
        intro curB hL _ stB exB edB tdB esB mB hpB hRunB
        exact ⟨by rw [hL]; decide, hFin hpB hRunB⟩
      | cons x0 xs0 ihB =>
        intro curB hL hcurBR stB exB edB tdB esB mB hpB hRunB
        rcases hL with ⟨xvp, xnxt, xhc, xhdv, xhtl⟩
        rcases x0 with ⟨xcv, xval, xhi, xsaf, xall⟩
        rcases xhdv with ⟨xcvp, xvalp, xhp, xap, xhvC, xhcv, xhval, _, _⟩
        have hxvpR := reach_ctor_child_ad hcurBR xhc List.mem_cons_self
        have hxnxtR := reach_ctor_child_ad hcurBR xhc (List.mem_cons_of_mem _ List.mem_cons_self)
        have hxcvR := reach_ctor_child_ad hxvpR xhvC List.mem_cons_self
        have hxvalR := reach_ctor_child_ad hxvpR xhvC (List.mem_cons_of_mem _ List.mem_cons_self)
        have xhcB := lkTwoZoneCtor_monoOn hpB.2.to_lkHeapMonoOn hcurBR xhc
        have xhvCB := lkTwoZoneCtor_monoOn hpB.2.to_lkHeapMonoOn hxvpR xhvC
        refine ⟨xhcB.2.1, ?_⟩
        refine lkDecode_listHead_ctor_ad (by fperm hRunB.2.2) xhcB ?_
        refine lkDecode_ctorGet0_ctor_ad (by fperm hRunB.2.2) xhvCB ?_
        refine lkDecode_fieldGet1_ctor_ad (by fperm hRunB.2.2) xhvCB ?_
        dsimp only [lkCps, lkExpVoidCps]
        refine sfAd_checkValHasType_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
          hrtNe hCtxNe hOpsNe hOutNe
          (liveCValIn_mono_on hpB.2 (heapClosed_reach st.1 _) hxcvR xhcv)
          (lkHeapLeOn_reach_mono hpB.2 hxcvR)
          (liveExprIn_mono_on hpB.2 (heapClosed_reach st.1 _) hxvalR xhval)
          (lkHeapLeOn_reach_mono hpB.2 hxvalR) hRunB
          fun ok _ stC exC tdC esC mC hpC hRunC => ?_
        have hpBC := hpB.trans hpC
        dsimp only; cases ok
        · simp only [↓reduceIte]
          refine sfAd_rollbackMutual_step
            (liveDefnList_mono_on_ad hpBC.2 (heapClosed_reach st.1 _) hvsR hvsAllL)
            (lkHeapLeOn_reach_mono hpBC.2 hvsR) hRunC
            fun stD exD edD mD hpD hRunD => hFin (hpBC.trans hpD) hRunD
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have xhcC := lkTwoZoneCtor_monoOn hpBC.2.to_lkHeapMonoOn hcurBR xhc
          refine lkDecode_listTail_ctor_ad (by fperm hRunC.2.2) xhcC ?_
          exact ihB xnxt xhtl hxnxtR stC exC edB tdC esC mC hpBC hRunC
    have hAdd : ∀ (L : List LkDefinitionVal) (curA : BitVec 64),
        LkListRealizes st.1 LkPersistMap.empty
          (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) L curA →
        HeapReach st.1 (fun q => 0 < restRoots q) curA →
        ∀ (stA : DecodeSt) (exA : Bag) (edA : LkDecodeEnvData) (tdA : LkDecodeTcStateData)
          (esA : BitVec 32) (mA : Mem 64),
          LkDecodePreservesReach st stA restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
          SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out stA exA edA tdA
            0#32 esA mA →
          lkMutualAddSegExt
            (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) leaf.S_upd)
            rt 0#64 envRaw vsP 1#32 L.length curA mA Q fun m6 =>
              ∃ nb, lkMutualBodySegExt (lkLeanCheckValHasTypeExtSpec Ψ3b leaf.S_st)
                rt 0#64 envRaw vsP opsRaw safW nb vsP m6 Q := by
      intro L; induction L with
      | nil =>
        intro curA hL _ stA exA edA tdA esA mA hpA hRunA
        exact ⟨by rw [hL]; decide, vsAll.length,
          hBody vsAll vsP hvsAllL hvsR stA exA edA tdA esA mA hpA hRunA⟩
      | cons x0 xs0 ihA =>
        intro curA hL hcurAR stA exA edA tdA esA mA hpA hRunA
        rcases hL with ⟨xvp, xnxt, xhc, xhdv, xhtl⟩
        have hxvpR := reach_ctor_child_ad hcurAR xhc List.mem_cons_self
        have hxnxtR := reach_ctor_child_ad hcurAR xhc (List.mem_cons_of_mem _ List.mem_cons_self)
        have xhcA := lkTwoZoneCtor_monoOn hpA.2.to_lkHeapMonoOn hcurAR xhc
        have xhdvA := liveDefnVal_mono_on_ad hpA.2 (heapClosed_reach st.1 _) hxvpR xhdv
        refine ⟨xhcA.2.1, ?_⟩
        refine lkDecode_listHead_ctor_ad (by fperm hRunA.2.2) xhcA ?_
        have hLiveV : LkDecodeLiveAt stA.1 xvp := lkDecodeDen_liveAt (v := .defnVal x0) xhdvA
        refine lkDecodeInv_inc_live (rt := rt) (st := stA)
          (roots := bagAdd exA (bagAdd edA.bag (bagAdd tdA.bag restRoots)))
          hLiveV (by fperm hRunA.2.2) fun stB mB hpB _ hleB hmB => ?_
        have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmB)).2.2.1
        have hEnvB : sfSafeEnvInv stB envRaw edA :=
          sfSafeEnvInv_preserve hRunA.1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hpB.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwfB
        have hTcB : sfSafeTcInv stB stRaw envRaw tdA :=
          sfSafeTcInv_preserve hRunA.2.1
            (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
              (hpB.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
        have hpAB : LkDecodePreservesReach stA stB restRoots
            (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
          ⟨LkDecodePreservesOn.of_preservesRoots
            (hpB.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
           fun p o _ ho => hleB p o trivial ho⟩
        have hp0B := hpA.trans hpAB
        have xhdvB := liveDefnVal_mono_on_ad hp0B.2 (heapClosed_reach st.1 _) hxvpR xhdv
        have hxvpNe : xvp ≠ 0#64 := by
          rcases x0 with ⟨_, _, _, _, _⟩; rcases xhdvB with ⟨_, _, _, _, hc0, _⟩; exact hc0.1
        have hmB1 := sep_mono (fun _ => tcMem_mono_ad (d := tdA) (stRaw := stRaw) (rt := rt)
          (pool := 0#64) (envRaw := envRaw) hpB.2) (by fperm hmB)
        have hmB2 := sep_mono (fun _ => envMem_mono_ad (d := edA) (envRaw := envRaw) hpB.2)
          (by fperm hmB1)
        refine ⟨stB, bagAdd exA (bagAdd edA.bag (bagAdd tdA.bag restRoots)), x0, _,
          ⟨hxvpNe, xhdvB⟩, by fperm hmB2, ?_, ?_⟩
        · intro stC exC mC hpC hleC hmC
          dsimp only; rw [ite_eq_left rfl]
          have hwfC : LkHeapWf stC.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmC)).2.2.1
          have hEnvC : sfSafeEnvInv stC envRaw edA :=
            sfSafeEnvInv_preserve hEnvB
              (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
                (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwfC
          have hTcC : sfSafeTcInv stC stRaw envRaw tdA :=
            sfSafeTcInv_preserve hTcB
              (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
                (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
          have h1 := sep_mono (fun _ => tcMem_mono_ad (d := tdA) (stRaw := stRaw) (rt := rt)
            (pool := 0#64) (envRaw := envRaw) hpC.2) (by fperm hmC)
          have h2 := sep_mono (fun _ => envMem_mono_ad (d := edA) (envRaw := envRaw) hpC.2)
            (by fperm h1)
          have hbC : bagAdd exC (bagAdd exA (bagAdd edA.bag (bagAdd tdA.bag restRoots))) =
              bagAdd (bagAdd exC exA) (bagAdd edA.bag (bagAdd tdA.bag restRoots)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbC] at h2
          have hpBC : LkDecodePreservesReach stB stC restRoots
              (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
            ⟨LkDecodePreservesOn.of_preservesRoots
              (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
             fun p o hp ho => hleC p o (heapReach_mono_roots
              (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho⟩
          have hp0C := hp0B.trans hpBC
          refine sfAd_rollbackMutual_step
            (liveDefnList_mono_on_ad hp0C.2 (heapClosed_reach st.1 _) hvsR hvsAllL)
            (lkHeapLeOn_reach_mono hp0C.2 hvsR) ⟨hEnvC, hTcC, by fperm h2⟩
            fun stD exD edD mD hpD hRunD => hFin (hp0C.trans hpD) hRunD
        · intro ci stC mC hciNe hpC hleC hciDen hmC
          dsimp only; rw [ite_eq_right hciNe]
          have hwfC : LkHeapWf stC.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmC)).2.2.1
          have hEnvC : sfSafeEnvInv stC envRaw edA :=
            sfSafeEnvInv_preserve hEnvB
              (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
                (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwfC
          have hTcC : sfSafeTcInv stC stRaw envRaw tdA :=
            sfSafeTcInv_preserve hTcB
              (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
                (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))
          have h1 := sep_mono (fun _ => tcMem_mono_ad (d := tdA) (stRaw := stRaw) (rt := rt)
            (pool := 0#64) (envRaw := envRaw) hpC.2) (by fperm hmC)
          have h2 := sep_mono (fun _ => envMem_mono_ad (d := edA) (envRaw := envRaw) hpC.2)
            (by fperm h1)
          have hbC : bagAdd (bagSingle ci)
                (bagAdd exA (bagAdd edA.bag (bagAdd tdA.bag restRoots))) =
              bagAdd exA (bagAdd edA.bag (bagAdd tdA.bag (bagAdd (bagSingle ci) restRoots))) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbC] at h2
          have hpBC : LkDecodePreservesReach stB stC restRoots
              (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) :=
            ⟨LkDecodePreservesOn.of_preservesRoots
              (hpC.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))),
             fun p o _ ho => hleC p o trivial ho⟩
          have hp0C := hp0B.trans hpBC
          have hRunC : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs
              (bagAdd (bagSingle ci) restRoots) F_out stC exA edA tdA 0#32 esA mC :=
            ⟨hEnvC, hTcC, by fperm h2⟩
          have hciR : HeapReach stC.1 (fun q => 0 < bagAdd (bagSingle ci) restRoots q) ci :=
            TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)
          dsimp only [lkCps, lkExpVoidCps]
          refine sfAd_envStoreConst_step leaf hrtNe hciDen.2 hciR hRunC
            fun okS _ stD exD edD mD hpD hRunD => ?_
          have hp0D := hp0C.trans (hpD.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h))
          dsimp only; cases okS
          · simp only [↓reduceIte]
            refine sfAd_rollbackMutual_step
              (liveDefnList_mono_on_ad hp0D.2 (heapClosed_reach st.1 _) hvsR hvsAllL)
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq)
                (lkHeapLeOn_reach_mono hp0D.2 hvsR)) hRunD
              fun stE exE edE mE hpE hRunE => ?_
            have hp0E := hp0D.trans (hpE.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h))
            exact sfAd_decPtr_step hRunE fun _ stF exF mF hpF hRunF =>
              hFin (hp0E.trans hpF) hRunF
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have xhcD := lkTwoZoneCtor_monoOn hp0D.2.to_lkHeapMonoOn hcurAR xhc
            refine lkDecode_listTail_ctor_ad (by fperm hRunD.2.2) xhcD ?_
            refine sfAd_decPtr_step hRunD fun _ stE exE mE hpE hRunE => ?_
            exact ihA xnxt xhtl hxnxtR stE exE edD tdA esA mE (hp0D.trans hpE) hRunE
    have hHdr : ∀ (L : List LkDefinitionVal) (pre : List LkDefinitionVal) (curH : BitVec 64),
        LkListRealizes st.1 LkPersistMap.empty
          (LkDefinitionVal.Realizes st.1 LkPersistMap.empty) L curH →
        HeapReach st.1 (fun q => 0 < restRoots q) curH →
        LkDefnListSeg st.1 pre vsP curH →
        ∀ (stH : DecodeSt) (exH : Bag) (tdH : LkDecodeTcStateData) (esH : BitVec 32) (mH : Mem 64),
          LkDecodePreservesReach st stH restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
          SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out stH exH envData tdH
            0#32 esH mH →
          lkMutualHdrSeg (lkLeanCheckConstantValExtSpec Ψ3b leaf.S_st)
            rt 0#64 envRaw vsP lp0 opsRaw safW L.length curH mH Q fun m5 =>
              ∃ na, lkMutualAddSegExt
                (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) leaf.S_upd)
                rt 0#64 envRaw vsP 1#32 na vsP m5 Q fun m6 =>
                  ∃ nb, lkMutualBodySegExt (lkLeanCheckValHasTypeExtSpec Ψ3b leaf.S_st)
                    rt 0#64 envRaw vsP opsRaw safW nb vsP m6 Q := by
      intro L; induction L with
      | nil =>
        intro pre curH hL _ _ stH exH tdH esH mH hpH hRunH
        exact ⟨by rw [hL]; decide, vsAll.length,
          hAdd vsAll vsP hvsAllL hvsR stH exH envData tdH esH mH hpH hRunH⟩
      | cons x0 xs0 ihH =>
        intro pre curH hL hcurHR hseg stH exH tdH esH mH hpH hRunH
        rcases hL with ⟨xvp, xnxt, xhc, xhdv, xhtl⟩
        rcases x0 with ⟨⟨xnm, xlps, xty⟩, xval, xhi, xsaf, xall⟩
        rcases xhdv with ⟨xcvp, xvalp, xhp, xap, xhvC,
          ⟨xnp, xlp, xtp, xhcvC, xhnm, xhlps, xhty⟩, xhval, xhhi, xhall⟩
        have hxvpR := reach_ctor_child_ad hcurHR xhc List.mem_cons_self
        have hxnxtR := reach_ctor_child_ad hcurHR xhc (List.mem_cons_of_mem _ List.mem_cons_self)
        have hxcvR := reach_ctor_child_ad hxvpR xhvC List.mem_cons_self
        have hxnpR := reach_ctor_child_ad hxcvR xhcvC List.mem_cons_self
        have hxlpR := reach_ctor_child_ad hxcvR xhcvC (List.mem_cons_of_mem _ List.mem_cons_self)
        have xhcH := lkTwoZoneCtor_monoOn hpH.2.to_lkHeapMonoOn hcurHR xhc
        have xhvCH := lkTwoZoneCtor_monoOn hpH.2.to_lkHeapMonoOn hxvpR xhvC
        have xhcvCH := lkTwoZoneCtor_monoOn hpH.2.to_lkHeapMonoOn hxcvR xhcvC
        refine ⟨xhcH.2.1, ?_⟩
        refine lkDecode_listHead_ctor_ad (by fperm hRunH.2.2) xhcH ?_
        refine lkDecode_scalarU8_ctor_ad (by fperm hRunH.2.2) xhvCH ?_
        dsimp only; by_cases hsf : xsaf.toU8.toNat.toUInt8.toBitVec.setWidth 32 ≠ safW
        · rw [ite_eq_left hsf]; exact hFin hpH hRunH
        rw [ite_eq_right hsf]
        refine lkDecode_ctorGet0_ctor_ad (by fperm hRunH.2.2) xhvCH ?_
        refine lkDecode_fieldGet1_ctor_ad (by fperm hRunH.2.2) xhcvCH ?_
        have xhlpsH : LiveLpsIn stH.1 xlp xlps :=
          (lkDecodeDenNz_mono_on (st := st) (st' := stH) hpH.2 (heapClosed_reach st.1 _) hxlpR
            (v := .nameList xlps) ⟨liveLpsIn_ne_zero_ad xhlps, xhlps⟩).2
        have hlps0H : LiveLpsIn stH.1 lp0 lps0 :=
          (lkDecodeDenNz_mono_on (st := st) (st' := stH) hpH.2 (heapClosed_reach st.1 _) hlp0R
            (v := .nameList lps0) ⟨liveLpsIn_ne_zero_ad hlps0, hlps0⟩).2
        dsimp only [lkCps, lkNameListEqSpec]
        refine ⟨xlps, lps0, lkDecodeInv_liveLps_to_upNameListAt_ad (by fperm hRunH.2.2) xhlpsH,
          lkDecodeInv_liveLps_to_upNameListAt_ad (by fperm hRunH.2.2) hlps0H, ?_⟩
        by_cases hleq : (if xlps = lps0 then (1#32 : BitVec 32) else 0#32) = 0#32
        · rw [ite_eq_left hleq]; exact hFin hpH hRunH
        rw [ite_eq_right hleq]
        refine lkDecode_fieldGet0_ctor_ad (by fperm hRunH.2.2) xhcvCH ?_
        have xhnmH := liveNameIn_mono_on hpH.2 (heapClosed_reach st.1 _) hxnpR xhnm
        have hsegH := lkDefnListSeg_mono_on hpH.2 (heapClosed_reach st.1 _) hvsR hseg
        refine sfAd_mutualDup_seg xhnmH hRunH (hFin hpH hRunH) ?_ hsegH
        dsimp only [lkCps, lkExpVoidCps]
        refine sfAd_checkConstantVal_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
          hrtNe hCtxNe hOpsNe hOutNe
          (liveCValIn_mono_on (cv := ⟨xnm, xlps, xty⟩) hpH.2 (heapClosed_reach st.1 _) hxcvR
            ⟨xnp, xlp, xtp, xhcvC, xhnm, xhlps, xhty⟩)
          (lkHeapLeOn_reach_mono hpH.2 hxcvR) hRunH
          fun ok _ stI exI tdI esI mI hpI hRunI => ?_
        have hpHI := hpH.trans hpI
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hFin hpHI hRunI
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have xhcI := lkTwoZoneCtor_monoOn hpHI.2.to_lkHeapMonoOn hcurHR xhc
          refine lkDecode_listTail_ctor_ad (by fperm hRunI.2.2) xhcI ?_
          exact ihH (pre ++ [⟨⟨xnm, xlps, xty⟩, xval, xhi, xsaf, xall⟩]) xnxt xhtl hxnxtR
            (lkDefnListSeg_snoc hseg xhc ⟨xcvp, xvalp, xhp, xap, xhvC,
              ⟨xnp, xlp, xtp, xhcvC, xhnm, xhlps, xhty⟩, xhval, xhhi, xhall⟩)
            stI exI tdI esI mI hpHI hRunI
    exact ⟨vsAll.length, hHdr vsAll [] vsP hvsAllL hvsR rfl st bagEmpty tcData 0#32 m
      (LkDecodePreservesReach.refl _ _ _) hRun0⟩

/-- Factored `.inductDecl` handler (`lkTcAddInductiveExtSpec`) via
`sfSafeTc_adAddInductive_step`. -/
private theorem sfAd_induct_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    {modeV : Bool} {ro : RoState} {rt envRaw stRaw ctxRaw opsRaw declPtr : BitVec 64}
    {cCap oCap : Nat} {addrs : SfAdCbAddrs ro} {iAddrs : SfIndCbAddrs ro}
    {restRoots : Bag} {F_frame : Mem 64 → Prop}
    {lps : List LkName} {nP : Nat} {tys : List LkInductiveType} {isU : Bool}
    {st : DecodeSt} {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor + stepCost ≤ maxB)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hrtNe : rt ≠ 0#64) (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hOutNe : opsRaw + 48#64 ≠ 0#64) (hdeclNe : declPtr ≠ 0#64)
    (hInd : (LkDecl.inductDecl lps nP tys isU).Realizes st.1 LkPersistMap.empty declPtr)
    (hrootD : 0 < restRoots declPtr)
    (hRun0 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots
      (lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)
      st bagEmpty envData tcData 0#32 0#32 m)
    (hOut : ∀ (ok : Bool) (err : BitVec 32) (st1 : DecodeSt) (ex1 : Bag)
        (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
        (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
        (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32) (m1 : Mem 64),
      LkDecodePreservesOn st st1 restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨ ∀ mF, F_frame mF → q ∈ mF) →
      sfSafeEnvInv st1 envRaw envData1 → sfSafeTcInv st1 stRaw envRaw tcData1 →
      (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag restRoots))) ⋆
        envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m1 → Q (ok, err, ()) m1) :
    lkTcAddInductiveExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (rt, opsRaw, 0#64, envRaw, declPtr, ()) m Q (fun _ _ _ _ => False) := by
  let F_out :=
    lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame
  rcases hRun0 with ⟨hEnv, hTc, hm0⟩
  dsimp only [lkTcAddInductiveExtSpec]; rw [ite_eq_right hOpsNe]
  refine ⟨addrs.pAI, _, by unfold lkAddDeclTcOpsMem at hm0; fperm hm0, ?_⟩
  by_cases hai : addrs.pAI = 0#64
  · rw [ite_eq_left hai]
    exact hOut false 13#32 st bagEmpty envData tcData stRaw 0#64 0#64 0#64 0#32 0#32
      addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw 0#32 0#32 m
      (LkDecodePreservesOn.refl _ _ _) hEnv hTc (by fperm hm0)
  rw [ite_eq_right hai]
  let Rops := cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
    cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
    cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let R1 :=
    lkDecodeModel.inv rt st (bagAdd bagEmpty (bagAdd envData.bag (bagAdd tcData.bag restRoots))) ⋆
    envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
    lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆ Rops
  refine ⟨ctxRaw, 0#32, R1,
    by unfold lkAddDeclTcOpsMem at hm0; dsimp only [R1, Rops]; fperm hm0, fun mw hmw => ?_⟩
  have hmw' : (lkDecodeModel.inv rt st (bagAdd tcData.bag (bagAdd envData.bag restRoots)) ⋆
      sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
      tcData.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
      (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
       cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
       cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
       cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mw := by
    have hb : bagAdd bagEmpty (bagAdd envData.bag (bagAdd tcData.bag restRoots)) =
        bagAdd tcData.bag (bagAdd envData.bag restRoots) := by
      funext q; dsimp only [bagAdd, bagEmpty]; omega
    dsimp only [R1, Rops] at hmw; rw [hb, lkSfCtxMem_eq_sfCtxMem_ad] at hmw; fperm hmw
  have hHasInd := sfCanonΓ3bPre_has_ad_add_inductive_ext deps api hL2Sub modeV ro hL1Le hndRt
    (by omega) (by omega) core.hAddIndM core.hAddIndHas
  let Q0 : Post [i32] := fun (rc, ()) m1 =>
    ∃ (st1 : DecodeSt) (ex1 : Bag) (envData1 : LkDecodeEnvData),
      LkDecodePreservesOn st st1 restRoots
        (fun q => q = ctxRaw ∨ q = stRaw ∨ q = envRaw ∨
          ∀ mF, (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
            cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
            cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
            cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF → q ∈ mF) ∧
      sfSafeEnvInv st1 envRaw envData1 ∧ sfSafeTcInv st1 stRaw envRaw tcData ∧
      (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd tcData.bag (bagAdd envData1.bag restRoots))) ⋆
       sfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
       tcData.mem st1 stRaw rt 0#64 envRaw ⋆ envData1.mem st1 envRaw ⋆
       cell (t := i32) (opsRaw + 48#64) rc ⋆
       (cell64 opsRaw addrs.pChk ⋆ cell64 (opsRaw + 8#64) addrs.pES ⋆
        cell64 (opsRaw + 16#64) addrs.pIP ⋆ cell64 (opsRaw + 24#64) addrs.pDE ⋆
        cell64 (opsRaw + 32#64) addrs.pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1
  refine ⟨Q0, sf3bAdCode_of_add_inductive modeV ro addrs.hAI hHasInd ?_,
    fun rc m1 ⟨st1, ex1, envData1, hp1, hEnv1, hTc1, hm1⟩ => ?_⟩
  · exact sfSafeTc_adAddInductive_step core iAddrs hrtNe hCtxNe hOutNe hEnv hTc
      (fun st' hp' => (hp'.1 declPtr (.decl (.inductDecl lps nP tys isU)) hrootD ⟨hdeclNe, hInd⟩).2)
      hrootD hmw' fun rc st1 ex1 envData1 m1 hp1 hEnv1 hTc1 hm1 =>
        ⟨st1, ex1, envData1, hp1, hEnv1, hTc1, hm1⟩
  · have hDone : ∀ ok err, Q (ok, err, ()) m1 := fun ok err => by
      have hb1 : bagAdd ex1 (bagAdd tcData.bag (bagAdd envData1.bag restRoots)) =
          bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData.bag restRoots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb1] at hm1
      exact hOut ok err st1 ex1 envData1 tcData stRaw 0#64 0#64 0#64 0#32 0#32
        addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw rc 0#32 m1
        (hp1.mono (fun _ hq => hq) fun q hq =>
          sfAdKeep_of_ctx_ops_F q (by
            rcases hq with rfl | rfl | rfl | rfl | hF
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r_ad hM hF)))))
        hEnv1 hTc1
        (by
          rw [← lkSfCtxMem_eq_sfCtxMem_ad] at hm1; unfold lkAddDeclTcOpsMem
          dsimp only [F_out] at hm1; fperm hm1)
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; exact hDone false rc
    · rw [ite_eq_right hrc]; refine ⟨rc, _, by fperm hm1, ?_⟩
      by_cases hrc2 : rc ≠ 0#32
      · rw [ite_eq_left hrc2]; exact hDone false rc
      · rw [ite_eq_right hrc2]; exact hDone true 0#32

public section

/-- **Stage B Master Theorem (`sfAddDeclStepTotalSafe_of_core_leaf`):**
discharges `SfAddDeclStepTotalSafe (lkEnvAddDeclExtSpec ...)` for real compiled `lk_env_add_decl`
across ALL 7 declaration kinds (`.axDecl`, `.defnDecl` [safe & unsafe rollback], `.thmDecl`,
`.opaqueDecl`, `.quotDecl` [`decl = 9#64`], `.mutualDefnDecl` [hdr + add + body + rollback],
`.inductDecl`), parameterized ONLY by `SfTcCoreTotalSafe`, `SfAddDeclLeafTotalSafe`, and
`SfIndCbAddrs`! -/
theorem sfAddDeclStepTotalSafe_of_core_leaf {L1Mod L2PlainMod L2Mod : Module}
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
    {Γ1 : Env} (leaf : SfAddDeclLeafTotalSafe Γ1 rt) :
    SfAddDeclStepTotalSafe
      (lkEnvAddDeclExtSpec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
        leaf.S_st leaf.S_upd leaf.S_quot) ro addrs rt := by
  intro envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st restRoots envData tcData F_frame m
    hrtNe henvNe hstNe _ hEnv hTc hden hrootD hctxLive hopsLive _ hm
  let F_out :=
    lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame
  have hCtxNe : ctxRaw ≠ 0#64 := hctxLive.2.1
  have hOpsNe : opsRaw ≠ 0#64 := hopsLive.2.1
  have hOutNe : opsRaw + 48#64 ≠ 0#64 := ops_add48_ne_zero_ad hopsLive
  have hRun0 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out st bagEmpty
      envData tcData 0#32 0#32 m :=
    ⟨hEnv, hTc, by rw [bagAdd_empty_left]; dsimp only [F_out]; fperm hm⟩
  have hDeclR : HeapReach st.1 (fun q => 0 < restRoots q) declPtr := TwoZoneReach.root hrootD
  have hFinish : ∀ {st' : DecodeSt} {ex' : Bag} {envData' : LkDecodeEnvData}
      {tcData' : LkDecodeTcStateData} {le' errSlot' : BitVec 32} {m' : Mem 64},
      LkDecodePreservesReach st st' restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out st' ex' envData' tcData'
        le' errSlot' m' →
      ∃ (st1 : DecodeSt) (ex1 : Bag) (envData1 : LkDecodeEnvData) (tcData1 : LkDecodeTcStateData)
        (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
        (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
        LkDecodePreservesOn st st1 restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
        sfSafeEnvInv st1 envRaw envData1 ∧ sfSafeTcInv st1 stRaw envRaw tcData1 ∧
        (lkDecodeModel.inv rt st1
            (bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag restRoots))) ⋆
          envData1.mem st1 envRaw ⋆ tcData1.mem st1 stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m' := by
    intro st' ex' envData' tcData' le' errSlot' m' hp' ⟨hE', hT', hm'⟩
    refine ⟨st', ex', envData', tcData', stRaw, 0#64, 0#64, 0#64, le', 0#32,
      addrs.pChk, addrs.pES, addrs.pIP, addrs.pDE, addrs.pAI, ctxRaw, errSlot', 0#32,
      hp'.1.mono (fun _ hq => hq) fun q hq => ?_, hE', hT', by dsimp only [F_out] at hm'; fperm hm'⟩
    rcases hq with rfl | rfl | rfl | rfl | hF
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hM => mem_of_sep_r_ad hM hF)))
  dsimp only [TypeChecker.EngineWpState.lkCps, lkCps, lkEnvAddDeclExtSpec, lkCWrapVoidSpec,
    lkLeanAddDeclExtSpec]
  have hdeclNe : declPtr ≠ 0#64 := hden.1
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hdeclNe⟩⟩)]
  cases d with
  | axDecl av =>
    rcases av with ⟨cv, isU⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, hvC, hcv⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide), ite_eq_left rfl]
    dsimp only [lkLeanAddAxiomGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_scalarU8_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only [lkCps, lkExpVoidCps]
    refine sfAd_checkConstantVal_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
      hrtNe hCtxNe hOpsNe hOutNe hcv hcvR hRun0
      fun ok _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hFinish hp1 hRun1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hCi1 : LiveCInfoIn st1.1 declPtr (.axInfo ⟨cv, isU⟩) :=
        ⟨vp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hDeclR hdeclC,
         cvp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hvpR hvC,
         liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv⟩
      refine sfAd_envStoreConst_step leaf hrtNe hCi1 (lkHeapLeOn_reach_mono hp1.2 hDeclR) hRun1
        fun _ _ st2 ex2 envData2 m2 hp2 hRun2 => hFinish (hp1.trans hp2) hRun2
  | defnDecl dv =>
    rcases dv with ⟨cv, val, hints, safety, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_left rfl]
    dsimp only [lkLeanAddDefnGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_scalarU8_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only; by_cases hsaf0 : (safety.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 0#32
    · rw [ite_eq_left hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkCps, lkExpVoidCps]
      refine sfAd_checkConstantVal_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
        hrtNe hCtxNe hOpsNe hOutNe hcv hcvR hRun0
        fun ok1 _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact hFinish hp1 hRun1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hCi1 : LiveCInfoIn st1.1 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
          ⟨vp, lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hDeclR hdeclC,
           liveDefnVal_mono_on_ad hp1.2 (heapClosed_reach st.1 _) hvpR
             ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
        refine sfAd_envStoreConst_step leaf hrtNe hCi1 (lkHeapLeOn_reach_mono hp1.2 hDeclR) hRun1
          fun ok2 _ st2 ex2 envData2 m2 hp2 hRun2 => ?_
        have hp02 := hp1.trans hp2
        dsimp only; cases ok2
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte,
            ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          have hcv2 := liveCValIn_mono_on hp02.2 (heapClosed_reach st.1 _) hcvR hcv
          have hval2 := liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) hvalR hval
          refine sfAd_checkValHasType_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
            hrtNe hCtxNe hOpsNe hOutNe hcv2 (lkHeapLeOn_reach_mono hp02.2 hcvR)
            hval2 (lkHeapLeOn_reach_mono hp02.2 hvalR) hRun2
            fun ok3 _ st3 ex3 td3 es3 m3 hp3 hRun3 => ?_
          have hp03 := hp02.trans hp3
          dsimp only; cases ok3
          · simp only [↓reduceIte]
            rcases cv with ⟨nm, lps, ty⟩
            rcases hcv with ⟨np, lp, tp, hcvC, hnm, _, _⟩
            have hnpR := reach_ctor_child_ad hcvR hcvC List.mem_cons_self
            have hcvC3 := lkTwoZoneCtor_monoOn hp03.2.to_lkHeapMonoOn hcvR hcvC
            have hnm3 := liveNameIn_mono_on hp03.2 (heapClosed_reach st.1 _) hnpR hnm
            refine lkDecode_fieldGet0_ctor_ad (by fperm hRun3.2.2) hcvC3 ?_
            refine sfAd_envErase_step hnm3 hRun3 fun _ st4 ex4 envData4 m4 hp4 hRun4 =>
              hFinish (hp03.trans hp4) hRun4
          · simp only [Bool.true_eq_false, ↓reduceIte]; exact hFinish hp03 hRun3
    · rw [ite_eq_right hsaf0, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      dsimp only [lkCps, lkExpVoidCps]
      refine sfAd_checkConstantVal_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
        hrtNe hCtxNe hOpsNe hOutNe hcv hcvR hRun0
        fun ok1 _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
      dsimp only; cases ok1
      · simp only [↓reduceIte]; exact hFinish hp1 hRun1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hcv1 := liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv
        have hval1 := liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) hvalR hval
        refine sfAd_checkValHasType_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
          hrtNe hCtxNe hOpsNe hOutNe hcv1 (lkHeapLeOn_reach_mono hp1.2 hcvR)
          hval1 (lkHeapLeOn_reach_mono hp1.2 hvalR) hRun1
          fun ok2 _ st2 ex2 td2 es2 m2 hp2 hRun2 => ?_
        have hp02 := hp1.trans hp2
        dsimp only; cases ok2
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hCi2 : LiveCInfoIn st2.1 declPtr (.defnInfo ⟨cv, val, hints, safety, all⟩) :=
            ⟨vp, lkTwoZoneCtor_monoOn hp02.2.to_lkHeapMonoOn hDeclR hdeclC,
             liveDefnVal_mono_on_ad hp02.2 (heapClosed_reach st.1 _) hvpR
               ⟨cvp, valp, hp, ap, hvC, hcv, hval, hhi, hall⟩⟩
          refine sfAd_envStoreConst_step leaf hrtNe hCi2 (lkHeapLeOn_reach_mono hp02.2 hDeclR) hRun2
            fun _ _ st3 ex3 envData3 m3 hp3 hRun3 => hFinish (hp02.trans hp3) hRun3
  | thmDecl tv =>
    rcases tv with ⟨cv, val, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (2#32 : BitVec 32) ≠ 1#32), ite_eq_left rfl]
    dsimp only [lkLeanAddThmGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hOpsNe]
    refine ⟨addrs.pIP, _, by have hm := hRun0.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
    by_cases hip : addrs.pIP = 0#64
    · rw [ite_eq_left hip]; exact hFinish (LkDecodePreservesReach.refl _ _ _) hRun0
    rw [ite_eq_right hip]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
    have htpR := reach_ctor_child_ad hcvR hcvC
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine lkDecode_fieldGet2_ctor_ad (by fperm hRun0.2.2) hcvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only [lkCps, lkExpVoidCps]
    refine sfAd_checkConstantVal_step (cv := ⟨nm, lps, ty⟩) deps api hL2Sub hL1Le hndRt hfl hsc
      core leaf hrtNe hCtxNe hOpsNe hOutNe ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hcvR hRun0
      fun ok1 _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
    dsimp only; cases ok1
    · simp only [↓reduceIte]; exact hFinish hp1 hRun1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      dsimp only [lkCps, lkExpBoolCps]
      have hty1 := liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) htpR hty
      refine sfAd_tcIsProp_step deps api hL2Sub hL1Le hndRt hfl hsc core hrtNe hCtxNe hOutNe
        hty1 (lkHeapLeOn_reach_mono hp1.2 htpR) hRun1
        fun ok2 b _ st2 ex2 td2 es2 m2 hp2 hRun2 => ?_
      have hp02 := hp1.trans hp2
      dsimp only; cases ok2
      · simp only [↓reduceIte]; exact hFinish hp02 hRun2
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases b
        · simp only [↓reduceIte]; exact hFinish hp02 hRun2
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hcv2 :=
            liveCValIn_mono_on (cv := ⟨nm, lps, ty⟩) hp02.2 (heapClosed_reach st.1 _) hcvR
            ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
          have hval2 := liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) hvalR hval
          refine sfAd_checkValHasType_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
            hrtNe hCtxNe hOpsNe hOutNe hcv2 (lkHeapLeOn_reach_mono hp02.2 hcvR)
            hval2 (lkHeapLeOn_reach_mono hp02.2 hvalR) hRun2
            fun ok3 _ st3 ex3 td3 es3 m3 hp3 hRun3 => ?_
          have hp03 := hp02.trans hp3
          dsimp only; cases ok3
          · simp only [↓reduceIte]; exact hFinish hp03 hRun3
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hCi3 : LiveCInfoIn st3.1 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
              (lkDecodeDenNz_mono_on (st := st) (st' := st3) hp03.2 (heapClosed_reach st.1 _)
                hDeclR (v := .cinfo (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩))
                ⟨hdeclNe, vp, hdeclC, cvp, valp, ap, hvC,
                 ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩, hval, hall⟩).2
            refine sfAd_envStoreConst_step leaf hrtNe hCi3
              (lkHeapLeOn_reach_mono hp03.2 hDeclR) hRun3
              fun _ _ st4 ex4 envData4 m4 hp4 hRun4 => hFinish (hp03.trans hp4) hRun4
  | opaqueDecl ov =>
    rcases ov with ⟨cv, val, isU, all⟩
    rcases hden.2 with ⟨vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩
    have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
    have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
    have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 2#32), ite_eq_left rfl]
    dsimp only [lkLeanAddOpaqueGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
      not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (3#32 : BitVec 32) ≠ 3#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hRun0.2.2) hvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hRun0.2.2) hvC ?_
    dsimp only [lkCps, lkExpVoidCps]
    refine sfAd_checkConstantVal_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
      hrtNe hCtxNe hOpsNe hOutNe hcv hcvR hRun0
      fun ok1 _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
    dsimp only; cases ok1
    · simp only [↓reduceIte]; exact hFinish hp1 hRun1
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hcv1 := liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv
      have hval1 := liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) hvalR hval
      refine sfAd_checkValHasType_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
        hrtNe hCtxNe hOpsNe hOutNe hcv1 (lkHeapLeOn_reach_mono hp1.2 hcvR)
        hval1 (lkHeapLeOn_reach_mono hp1.2 hvalR) hRun1
        fun ok2 _ st2 ex2 td2 es2 m2 hp2 hRun2 => ?_
      have hp02 := hp1.trans hp2
      dsimp only; cases ok2
      · simp only [↓reduceIte]; exact hFinish hp02 hRun2
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hCi2 : LiveCInfoIn st2.1 declPtr (.opaqueInfo ⟨cv, val, isU, all⟩) :=
          (lkDecodeDenNz_mono_on (st := st) (st' := st2) hp02.2 (heapClosed_reach st.1 _)
            hDeclR (v := .cinfo (.opaqueInfo ⟨cv, val, isU, all⟩))
            ⟨hdeclNe, vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩).2
        refine sfAd_envStoreConst_step leaf hrtNe hCi2 (lkHeapLeOn_reach_mono hp02.2 hDeclR) hRun2
          fun _ _ st3 ex3 envData3 m3 hp3 hRun3 => hFinish (hp02.trans hp3) hRun3
  | quotDecl =>
    have hq9 : declPtr = 9#64 := hden.2
    subst hq9
    dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
    rw [ite_eq_left (by decide : BitVec.setWidth 32 (lkUnbox 9#64) = 4#32),
      ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)]
    have hb0 : bagAdd bagEmpty (bagAdd envData.bag (bagAdd tcData.bag restRoots)) =
        bagAdd envData.bag (bagAdd tcData.bag restRoots) := by rw [bagAdd_empty_left]
    refine leaf.hQuotSafe hRun0.1 (by
        have hm0 := hRun0.2.2; rw [hb0] at hm0
        exact (by fperm hm0 :
          (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag restRoots)) ⋆
           envData.mem st envRaw ⋆
           (tcData.mem st stRaw rt 0#64 envRaw ⋆ lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
              0#32 0#32 ⋆ F_out)) m))
      fun rc st1 ex1 envData1 m1 hp1 hEnv1 hm1 => ?_
    have hTc1 : sfSafeTcInv st1 stRaw envRaw tcData :=
      sfSafeTcInv_preserve hRun0.2.1
        (hp1.1.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h))
    have hTdM1 := sfAd_lift_td_mem_ad (ro := ro) (addrs := addrs) (tcData := tcData)
      (le := 0#32) (errSlot := 0#32) (F_out := F_out) hp1.1
    have h1 := sep_mono hTdM1 (by fperm hm1)
    have hRun1 : SfAdRunMem rt envRaw stRaw ctxRaw opsRaw addrs restRoots F_out st1 ex1
        envData1 tcData 0#32 0#32 m1 := ⟨hEnv1, hTc1, by fperm h1⟩
    have hp1R := hp1.mono (fun _ hq => bagAdd_pos_right hq) (fun q hq => sfAdKeep_of_env_F q hq)
    dsimp only [lkCps, lkExpectOkRcSpec]; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; exact hFinish hp1R hRun1
    · rw [ite_eq_right hrc]; exact hFinish hp1R hRun1
  | mutualDefnDecl vs =>
    obtain ⟨vsP, hdeclC, _⟩ := hden.2
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 3#32), ite_eq_left rfl]
    exact sfAd_mutualDefn_step deps api hL2Sub hL1Le hndRt hfl hsc core leaf
      hrtNe henvNe hCtxNe hOpsNe hOutNe hdeclNe hden.2 hDeclR hRun0
      fun hp' hRun' => hFinish hp' hRun'
  | inductDecl lps nP tys isU =>
    obtain ⟨lp, npp, tp, hdeclC, _⟩ := hden.2
    refine lkDecode_objTag_ctor_ad (by simp) (by fperm hRun0.2.2) hdeclC ?_
    dsimp only; rw [ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hdeclC.2.1]; decide),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 3#32),
      ite_eq_right (by decide : (6#32 : BitVec 32) ≠ 5#32), ite_eq_left rfl]
    exact sfAd_induct_step (iAddrs := iAddrs) deps api hL2Sub hL1Le hndRt hfl core
      hrtNe hCtxNe hOpsNe hOutNe hdeclNe hden.2 hrootD hRun0
      fun _ _ st1 ex1 ed1 td1 c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 m1 hp1 hE1 hT1 hm1 =>
        ⟨st1, ex1, ed1, td1, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
         hp1, hE1, hT1, hm1⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfAddDeclStepTotalSafe_of_core_leaf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDecl
