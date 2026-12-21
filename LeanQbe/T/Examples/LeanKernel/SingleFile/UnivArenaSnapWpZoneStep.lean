/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotInstall
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpTcOwned
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpReconcile
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Round-3 Zero-`ExtraLivePinSafe` `7/7`-Decl Soundness & Joint Decode↔Zone Step
(`SingleFile/UnivArenaSnapWpZoneStep`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 single-declaration soundness assembly closing `[P0-R2-1]`, `[P0-R2-2]`,
and `[P0-R2-3]`:

1. **`sfKeepMetaOnFrame_ctxSt` on `SfTcStateOwnedZoneMem` (`[P0-R2-1]`):**
   Owns all 7 `LkTcState` cache buffers (`c0..c4`/`s0..s1`) inside `mSt` with arbitrarily
   populated caches — ZERO `sfTcStateInitMem`!
2. **`addDeclStep_castB_sound_sf_zone` (`7/7` Decls, `0` `ExtraLivePinSafe`):**
   Wires `sf3bEnvAt_add20_real_bundle` (`ZoneLift`),
   `sfLeanCheckConstantValRealSpec_castB_sound_zone`
   / `sfLeanCheckValHasTypeRealSpec_castB_sound_zone` / `sfEnvStoreConst0_walk_zone` (`ZoneWalk`),
   `sfEnvAddQuot0_castB_sound_zone` (`ZoneQuotInstall`), and populated-cache
   `addDeclPayloadB_induct_phase1_zonePop` (`TcOwned`) directly into compiled
   `sfEnvAddDeclRealSpec`.
3. **`SfSnapTcIndHyp` & `sfDeclStep_joint_castB_zone`:**
   Reconciles `SF-E2b`'s `SfDeclStepTotalSafe (sfCheckDeclHooksInSpec ro Ψ)` with our semantic
   `SfEnvLiveCore` via `sfJointDecodeSem_reconcile` (`Reconcile`) +
   `lkDecodeTcStateData_to_ownedZoneMem`
   (`TcOwned`) + `sfEnvLiveCore_across_two_frees` (`multiHeapInv_live_disjoint`) — ZERO
   `SfDeclStepWfAt`, ZERO `ExtraLivePinSafe`, ZERO `c0MheapFreeCap64Spec`, ZERO universal `Frame`,
   and ZERO `sfTcStateInitMem`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneStep

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp
open Kernel Wp Wp2 ByteSemBridge FullWpBadHdr FullWpPlain FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWp
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWpBase UnivAddDeclCoreWpEnv UnivAddDeclCoreWpDet
open UnivAddDeclCoreWpQuotBase UnivAddDeclCoreWpQuotCheck UnivAddDeclCoreWp
open UnivSingleFileDeclLoop
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivArenaSnapWpBase UnivArenaSnapWpLift UnivArenaSnapWpCleanCore UnivArenaSnapWpInd
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpZoneLift UnivArenaSnapWpZoneWalk
open UnivArenaSnapWpZoneQuotInstall UnivArenaSnapWpTcOwned UnivArenaSnapWpReconcile
open Runtime.ProofsLeanObj Env.ProofsEnv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneStep leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfQuotWpEnv sfL1WpEnv sfDecRealSpec

/-! ## 1. Populated-Cache `sfKeepMetaOnFrame_ctxSt` (`[P0-R2-1]`) & Small Spec Helpers -/

private theorem zs_lkCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : lkCps S xs P m) : S xs m P (fun _ _ _ _ => False) := h

private theorem zs_spec_to_lkCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : S xs m P (fun _ _ _ _ => False)) : lkCps S xs P m := h

private theorem zs_tCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : TypeChecker.EngineWpState.lkCps S xs P m) :
    S xs m P (fun _ _ _ _ => False) := h

private theorem zs_spec_to_tCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : S xs m P (fun _ _ _ _ => False)) :
    TypeChecker.EngineWpState.lkCps S xs P m := h

private theorem zs_expVoid_to_spec {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {m : Mem 64} {E : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    (h : lkExpVoidCps S xs E K m) :
    S xs m (fun (ok, err, ()) m' => if ok = false then E err m' else K m')
      (fun _ _ _ _ => False) := h

private theorem zs_spec_to_expVoid {a : List Ty} {S : Spec a [.bool, i32]} {xs : Tup Val a}
    {m : Mem 64} {E : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then E err m' else K m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs E K m := h

private theorem zs_sep_mem_of_left {A B : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ B) m) (hA : ∀ m1, A m1 → p ∈ m1) : p ∈ m := by
  obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl (hA m1 hm1)

private theorem zs_region_mem_base {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (hr : region p n m) : p ∈ m :=
  (region_mem_iff hr p).mpr ⟨0, hn, by simp⟩

public section

theorem sfDeclStepExtFrame_kept_mem_zone {rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64}
    {RoFrame : Mem 64 → Prop} :
    ∀ bp ∈ ([(40#64, ctxRaw), (216#64, st)] : List (BitVec 64 × BitVec 64)),
      ∀ mF, SfDeclStepExtFrame SfTcStateOwnedZoneMem sfScratchPad rt pool envPtr st hooks
        ctxRaw opsRaw RoFrame mF → bp.2 ∈ mF := by
  intro bp hbp mF hmF
  rcases List.mem_cons.mp hbp with rfl | hbp1
  · have h1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
        (SfTcStateOwnedZoneMem st rt pool envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆
          sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact zs_sep_mem_of_left h1 fun _ ⟨_, _, _, _, hc⟩ =>
      zs_region_mem_base (by decide) (lkSfCtxMem_to_region hc)
  · rcases List.mem_singleton.mp hbp1 with rfl
    have h1 : (SfTcStateOwnedZoneMem st rt pool envPtr ⋆
        ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact zs_sep_mem_of_left h1 fun _ hs => sfTcStateOwnedZoneMem_base hs

/-- Unconditional `KeepMetaOnFrame` for `SfDeclStepExtFrame SfTcStateOwnedZoneMem` keeping
`[(40, ctxRaw), (216, st)]`: both `ctxRaw` (via `lkSfCtxMem`) and `st` (via
`sfTcStateOwnedZoneMem_base`, owning all 7 populated cache buffers!) reside directly inside
`SfDeclStepExtFrame` (`0` extra hypotheses, ZERO `sfTcStateInitMem`!). -/
theorem sfKeepMetaOnFrame_ctxSt {rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64}
    {RoFrame : Mem 64 → Prop} :
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame SfTcStateOwnedZoneMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) :=
  sfScratchOwn_keepMetaOnFrame sfDeclStepExtFrame_kept_mem_zone

end

/-! ## 2. Zone `7/7`-Decl Real-C0 Soundness (`addDeclStep_castB_sound_sf_zone`) -/

private theorem zs_checkName_to_local {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q X) :
    sfCheckNameLocalSpec (pool, env, nm, ()) m Q X := by
  dsimp only [lkCheckNameSpec, sfCheckNameLocalSpec, lkEnvContainsSpec, lkSfEnvContainsLocalSpec,
    lkCps, TypeChecker.EngineWpState.lkCps] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left hb] at h ⊢; exact h
  rw [ite_eq_right hb] at h ⊢
  have hne : env ≠ 0#64 := fun hx => hb (Or.inl hx)
  dsimp only [lkEnvFindRawSpec, lkSfEnvFindLocalSpec] at h ⊢
  rw [ite_eq_right hb] at h ⊢
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  have hEq : up = 0#64 := upCell64_det
    ⟨cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1, by fperm hm1⟩ (hup hne)
  subst hEq; refine ⟨es, cap, cell64 (env + 48#64) 0#64 ⋆ R1, by fperm hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, hR⟩
    refine ⟨sl, kns, qnm, Rs, hp, hlt, hl, hms, hQ, hM, ?_⟩
    cases hpr : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
    · rw [hpr, ite_eq_left rfl] at hR; exact hR
    · rw [hpr] at hR; exact hR
  · rw [ite_eq_right hloc] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr

private theorem zs_checkConstantVal_to_local {Ψ : CodeSpecEnv}
    {rt pool env cval ops : BitVec 64} {saf : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    {X : XPost} (hup : env ≠ 0#64 → ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : sfLeanCheckConstantValRealSpec Ψ lkCheckNameSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X) :
    sfLeanCheckConstantValRealSpec Ψ sfCheckNameLocalSpec
      (rt, pool, env, cval, saf, ops, ()) m Q X := by
  dsimp only [sfLeanCheckConstantValRealSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left h0] at h ⊢; exact h
  rw [ite_eq_right h0] at h ⊢; by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h ⊢; exact h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩; refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ eF = 0#64; · rw [ite_eq_left hf] at hbr ⊢; exact hbr
  rw [ite_eq_right hf] at hbr ⊢
  rcases hbr with ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, hChkNm⟩
  exact ⟨nm, R1, hm1, lps, R2, hm2, ty, R3, hm3, zs_checkName_to_local hup hChkNm⟩

private theorem zs_zone_liveHeapInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    ∃ H, LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ LkLiveHeapInv rt H m := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, _, hm⟩
  obtain ⟨mZ, mR, huZ, hdZ, hZ, _⟩ := sep_iff.mp (by fperm hm :
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ _) m)
  have hsep : (SfZoneCore rt H raw ⋆
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mR)) m := by
    have t : ((SfZoneCore rt H raw ⋆
        lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mZ, mR, huZ, hdZ, hZ.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
    fperm t
  exact ⟨H, hLe, sfZoneCore_to_liveHeapInv hsep⟩

private theorem zs_zone_cvalHeap {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    ∃ H, LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H := by
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, hLe, _, hHeapOf, _, _⟩ :=
    sfOpsDenEnvFramedWf_to_core (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false h)
  exact ⟨H, hLe, hHeapOf⟩

private theorem zs_zone_denExpr {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr p : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {e : LkExpr} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hRp : HeapReach H0 Roots p) (he0 : LiveExprIn H0 p e) :
    ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p e := by
  obtain ⟨H, hLe, hOf⟩ := zs_zone_cvalHeap h
  exact ⟨H, hOf, liveExprIn_mono_on hLe (heapClosed_reach H0 Roots) hRp he0⟩

private theorem zs_reach_ctor_child {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {p q : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hRp : HeapReach H0 Roots p) (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc)
    (hq : q ∈ objs) : HeapReach H0 Roots q :=
  TwoZoneReach.step hRp (Or.inl ⟨tag, objs, sc, hc, hq⟩)

private theorem zs_liftCtor_on {H0 H : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hLe : LkHeapLeOn S H0 H) (hSp : S p)
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨hp0, hpns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', ht', hot', _⟩ := hLe p o hSp ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hpay' ▸ hpay⟩⟩
  · cases hp

private theorem zs_ctor_hdr_tag_det {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    {m : Mem 64} (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) :
    hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [sep_assoc] at hSep
    have hEq := upHdrAt_det ⟨R, hm⟩ ⟨_, hSep⟩
    subst hEq
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht]
  · cases hp

private theorem zs_cell8_eq_bytes (p : BitVec 64) (b : BitVec 8) :
    cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
  unfold cell bytes; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h b]

private theorem zs_cell8_det {a : BitVec 64} {v1 v2 : BitVec 8}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) :
    v1 = v2 := by
  have hLoad : ∀ {v : BitVec 8} {R : Mem 64 → Prop}, (cell (t := i8) a v ⋆ R) m →
      m.loadInt a 1 = some (Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 v).toInt)) :=
    fun hm => Mem.loadInt_sep _ a 1 _ m hm (Int.toBytes_length _ _) (by decide)
  have hEq := Option.some.inj ((hLoad h1).symm.trans (hLoad h2))
  have hInj : ∀ x y : BitVec 8,
      Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 x).toInt) =
      Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 y).toInt) → x = y := by decide
  exact hInj v1 v2 hEq

private theorem zs_ctor_scalarU8_det {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b : UInt8} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs [b])
    (hm : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m) :
    v.setWidth 32 = BitVec.ofNat 32 b.toNat := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    have hBytes : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
           (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) m := by fperm hSep
    have hCell : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b.toBitVec ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
           (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) m := by
      rw [zs_cell8_eq_bytes]
      simpa [UInt8.toBitVec] using hBytes
    have hv : v = b.toBitVec := zs_cell8_det hm hCell
    subst hv
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  · cases hp

private theorem zs_zone_ops_slot {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    (∀ f R, (cell64 (opsPtr + 16#64) f ⋆ R) m → f = addrs.isPropFn) ∧
    (∀ tc R, (cell64 (opsPtr + 40#64) tc ⋆ R) m → tc = addrs.tcCtx) := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, _, hm⟩
  unfold lkAddDeclTcOpsMem at hm
  have hIp : (cell64 (opsPtr + 16#64) addrs.isPropFn ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆ cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
       cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) eb ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by fperm hm
  have hTc : (cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell (t := i32) (opsPtr + 48#64) eb ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by fperm hm
  exact ⟨fun f R hf => upCell64_det ⟨R, hf⟩ ⟨_, hIp⟩,
    fun tc R htc => upCell64_det ⟨R, htc⟩ ⟨_, hTc⟩⟩

private theorem zs_zone_err_zero_stable {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {m mR mw : Mem 64} {oldE : BitVec 32}
    (h : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hmR : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw) :
    sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept mw envPtr lkenv := by
  rcases h with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK, hm⟩
  have hm1 : (cell (t := i32) (opsPtr + 48#64) eb ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by
    unfold lkAddDeclTcOpsMem at hm; fperm hm
  obtain ⟨mRest, hm1T, hRest⟩ := sep_tighten_r hm1
  have hEqR : mRest = mR := sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) eb)
    (hasFixedDom_cell (t := i32) (opsPtr + 48#64) oldE) hm1T hmR
  subst hEqR
  have hmw1 : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
       cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
       cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
       cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) mw :=
    sep_mono_r (fun _ h => h ▸ hRest) hmw
  exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hK,
    by unfold lkAddDeclTcOpsMem; fperm hmw1⟩

private theorem zs_addDeclCastB_defn8 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hSubLE : budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hFreshV : env.constants nm = none) (hHooks : RespectsStdHooks (.defn nm uv ty' val'))
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = uv → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val' ty') :
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.defn nm uv ty' val')
      (budDefn8Sub budSub nm uv ty' val' okVal) (budDefn8 bud nm uv ty' val' okVal)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) :=
  .defn hFreshV hHooks hTyWf hValWf hTyUses hValUses
    (by funext c us; simp only [budDefn8Sub, budDefn8, hSubLE.1])
    (fun d us ⟨hne, hok⟩ => by simp only [budDefn8, ite_eq_right hne]; exact hSubLE.2 d us hok)
    (fun c us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun d us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ _ ⟨_, hok⟩ => hok)
    (fun us hlen hok => hValB us hlen (hok.elim
      (fun hc => by dsimp only [budDefn8] at hc; rwa [ite_eq_left rfl] at hc)
      (fun hd => by dsimp only [budDefn8] at hd; rwa [ite_eq_left rfl] at hd)))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))

private theorem zs_liveCtor_scalar0_det {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {b : UInt8} {v : BitVec 8} {R : Mem 64 → Prop} {m : Mem 64}
    (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs [b])
    (hm : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m) :
    v = b.toBitVec := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    have hBytes : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
           (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) m := by fperm hSep
    have hCell : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b.toBitVec ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
           (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) m := by
      rw [zs_cell8_eq_bytes]; simpa [UInt8.toBitVec] using hBytes
    exact zs_cell8_det hm hCell
  · cases hp

private theorem addDeclStep_thmDecl_castB_zone
    {Ψ : CodeSpecEnv} (hΨm : CodeSpecMono Ψ) (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 Hcur : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {env : Spec.VEnv} {lkenv : LkEnv}
    {tv : LkTheoremVal} {m : Mem 64} {Q1 Q2' : Post [.bool, i32]}
    {okVal : List Nat → Prop}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl0 : LiveDeclIn H0 declPtr (.thmDecl tv)) (hRootDecl : Roots declPtr)
    (hLeCur : LkHeapLeOn (HeapReach H0 Roots) H0 Hcur) (hInvCur : LkLiveHeapInv rt Hcur m)
    (h0 : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64))
    (hup : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv (.thmDecl tv))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv
        (lkDeclLevelParams (.thmDecl tv)))
      addrs Ψ lkenv envPtr)
    (hDen : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m',
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.thmDecl tv) budSub' bud' lkenv' env' oc' →
      Q1 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hbr : sfLeanAddThmGenRealSpec Ψ lkCheckNameSpec sfEnvStoreConst0Spec
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q1 (fun _ _ _ _ => False)) :
    sfLeanAddThmGenRealSpec Ψ sfCheckNameLocalSpec sfEnvStoreConstLocalSpec
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  have hSubLE := htr.wf_cast.sub_le
  have hReachDecl : HeapReach H0 Roots declPtr := TwoZoneReach.root hRootDecl
  obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl0
  obtain ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ := hcv0
  have hRvp : HeapReach H0 Roots vp0 := zs_reach_ctor_child hReachDecl hc0 List.mem_cons_self
  have hRcv : HeapReach H0 Roots cv0 := zs_reach_ctor_child hRvp hc1 List.mem_cons_self
  have hRval : HeapReach H0 Roots val0 :=
    zs_reach_ctor_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hRty : HeapReach H0 Roots ty0 :=
    zs_reach_ctor_child hRcv hcCv
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc0H := zs_liftCtor_on hLeCur hReachDecl hc0
  have hc1H := zs_liftCtor_on hLeCur hRvp hc1
  have hcCvH := zs_liftCtor_on hLeCur hRcv hcCv
  dsimp only [sfLeanAddThmGenRealSpec] at hbr ⊢
  have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
    rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
    exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
  rw [ite_eq_right h0'] at hbr ⊢
  replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
  dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
  replace hbr2 := zs_lkCps_to_spec hbr2; refine zs_spec_to_lkCps ?_
  dsimp only [lkFieldGetSpec] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
  rw [ite_eq_left (by decide)] at hbr3 ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr3 ⊢; exact hErr 13#32 m (by decide) hbr3
  rw [ite_eq_right hops] at hbr3 ⊢
  rcases hbr3 with ⟨ipFn, Rip, hmip, hbr4⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip0 : ipFn = 0#64
  · rw [ite_eq_left hip0] at hbr4 ⊢; exact hErr 13#32 m (by decide) hbr4
  rw [ite_eq_right hip0] at hbr4 ⊢
  replace hbr4 := zs_lkCps_to_spec hbr4; refine zs_spec_to_lkCps ?_
  dsimp only [lkCtorGetSpec] at hbr4 ⊢
  rcases hbr4 with ⟨cv, Rcv, hmcv, hbr5⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
  have hcv : cv = cv0 :=
    liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
  subst cv
  replace hbr5 := zs_lkCps_to_spec hbr5; refine zs_spec_to_lkCps ?_
  dsimp only [lkFieldGetSpec] at hbr5 ⊢
  rcases hbr5 with ⟨ty, Rty, hmty, hbr6⟩; refine ⟨ty, Rty, hmty, ?_⟩
  have hty : ty = ty0 := liveCtor_field_det hInvCur hcCvH (idx := 2) (by simp) hmty; subst ty
  replace hbr6 := zs_lkCps_to_spec hbr6; refine zs_spec_to_lkCps ?_
  dsimp only [lkFieldGetSpec] at hbr6 ⊢
  rcases hbr6 with ⟨val, Rval, hmval, hCv⟩; refine ⟨val, Rval, hmval, ?_⟩
  have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
  replace hCv := zs_expVoid_to_spec hCv; refine zs_spec_to_expVoid ?_
  have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl
    ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc (fun us hl hok => (hLvlB us hl hok).1)
    hDen hCv
  refine zs_checkConstantVal_to_local hup
    (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
  rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
  cases ok1
  · simp only [↓reduceIte] at h1 ⊢; exact hErr e1 m1 (he1 rfl) h1
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  dsimp only [lkExpBoolCps, lkCps, lkTcIsPropSpec] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  have hSlots1 := zs_zone_ops_slot hEnv1
  have rflPFn : pFn = addrs.isPropFn := hSlots1.1 pFn _ (by fperm hmP); subst rflPFn
  have rflTcP : tcP = addrs.tcCtx := hSlots1.2 tcP _ (by fperm hmP); subst rflTcP
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame
    (P := cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx)
    (fun a b ha hb => by
      obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
      obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
      rw [← hua, ← hub, ha1.symm.trans hb1, ha2.symm.trans hb2])
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  have hEnvW := zs_zone_err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_cast hEnvW (zs_zone_denExpr hEnvW hRty hty0) hLcTy htrTy hHasTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine hΨm _ _ _ _ _ _ _ hCallP fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP'⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32; · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢; have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, _⟩ := hSP' ⟨ReP, hmeP⟩ hrP
  replace hbrP := zs_expVoid_to_spec hbrP; refine zs_spec_to_expVoid ?_
  have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := pool) (u := .zero) hndRt
    okVal hKmF hOpsAl ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩ hRcv htc hnd htrTy
    (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
    (fun us hl hok => (hLvlB us hl hok).2) hEnv2 (zs_zone_denExpr hEnv2 hRval hval0) hbrP
  refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine sfEnvStoreConst0_walk_zone hKmF (ci := .thmInfo tv)
    ⟨vp0, hc0, cv0, val0, ap0, hc1, ⟨nm0, lps0, ty0, hcCv, hnm0, hlps0, hty0⟩, hval0, hall0⟩
    hRootDecl hEnv3 hFresh (fun e m' he hq => hErr e m' he hq)
    (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName tv.toConstantVal.name
  let uv := tv.toConstantVal.levelParams.length
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
      (budThm8 budSub nm okVal) (budThm8 bud nm okVal) (env.addConstRaw nm ⟨uv, ty'⟩) :=
    .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
      (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us hlen hok => by
        dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  exact hOk _ _ lkenv' _ _ m4 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
    hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq4

/-- **Round-3 Zero-`ExtraLivePinSafe` `7/7`-Decl Real-C0 Soundness
(`addDeclStep_castB_sound_sf_zone`):**
discharges `sfEnvAddDecl0Spec (Ψ ro)` into compiled `sfEnvAddDeclRealSpec` for all `SfSupportedDecl`
using `ZoneLift`, `ZoneWalk`, `ZoneQuotInstall`, and populated-cache `TcOwned`. -/
private theorem addDeclStep_castB_sound_sf_zone {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {env : Spec.VEnv} {lkenv : LkEnv}
    {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hKeptIn : ∀ bp ∈ kept, ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hSup : SfSupportedDecl decl)
    (hDecl0 : LiveDeclIn H0 declPtr decl) (hRootDecl : Roots declPtr)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hPolOn : SfDeclPolicyOn CanonAxOk env lkenv decl)
    (hTc : ∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv
          (lkDeclLevelParams decl))
        addrs (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) lkenv envPtr)
    (hInd : ∀ lpsI np tys isU, decl = .inductDecl lpsI np tys isU →
      ∃ S_addInd : Spec [i64, i64, i64, i64, i64] [i32],
        LkIndHeapZoneFaithful rt
          (fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r) ro addrs
          S_addInd pool envPtr declPtr opsPtr ∧
        ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
          SfIndOpsRoMatch ro pW pI pC pS pT pD →
          AddIndFaithfulB budSub S_addInd
            (sfOpsLkHeapDenFramedZoneIndPop rt pool addrs opsPtr stRaw' ctxRaw' opsRaw'
              pW pI pC pS pT pD H0 Roots ExtFrame
              ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept)
              env lkenv lpsI)
            (SfIndDeclAt rt lpsI np tys) env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys)
    (hDen : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hInv0 : LkLiveHeapInv rt H0 m)
    (hPre : sfEnvAddDecl0Spec (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  have hΨm : CodeSpecMono (Ψ ro) := sf3bAdCode_codeSpecMono hSP hS modeV ro
  obtain ⟨hAx20, hDef20, hThm20, _, _, hQuot20⟩ :=
    sf3bEnvAt_add20_real_bundle deps hSP hS modeV ro hL1Le hndRt
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨okVal, hLvlB, htc⟩ := hTc
  have hPol1 := sfDeclPolicyOn_to_phase1 hPolOn
  have hpol : Std3DeclPolicy env lkenv decl := hPol1.1
  rcases hPre with ⟨hup, hDecl⟩
  refine sf3bEnvAt_has_add_decl_real_dispatch deps hSP hS modeV ro hL1Le hndRt
    _ m _ (fun _ _ _ _ => False) ?_
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      ∃ budSub' bud' lkenv' env' oc',
        sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
          (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' ∧
        DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ e m', e ≠ 0#32 → Q (e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hq, fun h => absurd h he⟩
  have hOk : ∀ budSub' bud' lkenv' env' oc' m',
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc' →
      Q (0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun a b c d e m' hD' ho hq => ⟨hq, fun _ => ⟨a, b, c, d, e, hD', ho⟩⟩
  obtain ⟨Hcur, hLeCur, hInvCur⟩ := zs_zone_liveHeapInv hDen
  have hReachDecl : HeapReach H0 Roots declPtr := TwoZoneReach.root hRootDecl
  dsimp only [lkCWrapVoidSpec] at hDecl ⊢
  replace hDecl := zs_lkCps_to_spec hDecl; refine zs_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  replace hDecl := zs_lkCps_to_spec hDecl; refine zs_spec_to_lkCps ?_
  dsimp only [lkObjTagSpec] at hDecl ⊢
  cases decl with
  | opaqueDecl _ => exact False.elim hSup
  | mutualDefnDecl _ => exact False.elim hSup
  | quotDecl =>
    have hqPtr : declPtr = 9#64 := hDecl0
    subst hqPtr
    simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
      show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false] at hDecl ⊢
    replace hDecl := zs_lkCps_to_spec hDecl; refine zs_spec_to_lkCps ?_
    let Qq : Post [i32] := fun (rc, ()) m' =>
      lkCps lkExpectOkRcSpec (rt, rc, ())
        (fun x m3 => Q (if x.fst = true then 0#32 else x.2.fst, ()) m3) m'
    have hQWp := sfEnvAddQuot0_castB_sound_zone hndRt hKmF hDen hDecl
    refine hQuot20 (S := fun xs m' P' _ => xs = (rt, pool, envPtr, ()) ∧ m' = m ∧
        ∀ (rc : BitVec 32) m'', Qq (rc, ()) m'' ∧
          (rc = 0#32 → ∃ lkenv',
            sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) false m'' envPtr lkenv' ∧
            lkEnvAddQuotPure lkenv = .ok lkenv') →
          P' (rc, ()) m'')
      (fun xs' m' P' X' ⟨hxs, hm', hi⟩ => hxs ▸ hm' ▸
        sfL1WpEnv_xFree "lk_env_add_quot" [i64, i64, i64] [i32]
          (rt, pool, envPtr, ()) m P' (fun _ _ _ _ => False) X'
          (sfL1WpEnv_postMono "lk_env_add_quot" [i64, i64, i64] [i32]
            (rt, pool, envPtr, ()) m _ P' (fun _ _ _ _ => False)
            (fun ⟨rc, ⟨⟩⟩ m'' hr => hi rc m'' hr) hQWp)) _ m _ (fun _ _ _ _ => False)
      ⟨rfl, rfl, fun rc m'' ⟨hq, hres⟩ => ?_⟩
    dsimp only [Qq] at hq
    replace hq := zs_lkCps_to_spec hq; refine zs_spec_to_lkCps ?_
    dsimp only [lkExpectOkRcSpec] at hq ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hq ⊢; exact hErr rc m'' hrc hq
    rw [ite_eq_right hrc] at hq ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      have hEq : lkenv' = lkenv := by
        unfold lkEnvAddQuotPure at hqOk; simp only [hqi, ↓reduceIte, Except.ok.injEq] at hqOk
        exact hqOk.symm
      rw [hEq] at hDen'
      exact hOk budSub bud lkenv env oc m'' hDen'
        ⟨htr.wf_cast, htr, hal, Spec.VEnv.le_refl _, Or.inl ⟨hqi, rfl, rfl⟩⟩ hq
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
      obtain ⟨_, hAddQ, hstepCast, htr', hle⟩ :=
        lkEnvAddQuotPure_sound_trEnvCastB htr hqi hpol hFr hqOk
      exact hOk _ _ lkenv' env.addQuot _ m'' hDen'
        ⟨htr'.wf_cast, htr', envFreshAligned_addQuot hal hAddQ, hle,
          Or.inr ⟨hqi, hAddQ, hstepCast⟩⟩ hq
  | inductDecl lps np tys isU =>
    obtain ⟨S_addInd, hHeap, hIndF⟩ := hInd lps np tys isU rfl
    have hisU : isU = false := hPol1.1
    have hPayB := addDeclPayloadB_induct_phase1_zonePop (Γext := sfRealC0AddDeclCoreExtEnvGen) hndRt
      (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame) (kept := kept)
      hInv0 hDen hDecl0 (fun _ => hisU ▸ hDecl0) hRootDecl hPol1.2.1 hPol1.2.2 hKeptIn
      hHeap hIndF
    obtain ⟨hns, htag, hSlot, hCtx, hErrZ, hIndStage⟩ :=
      addDeclPayloadCastB_of_induct_phase1 (fun r => sf3bAdCode_codeSpecMono hSP hS modeV r) hPayB
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    simp only [show (6#8 : BitVec 8).setWidth 32 = 6#32 by decide, ↓reduceIte,
      show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
      show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
      show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    dsimp only [lkTcAddInductiveSpec] at hbr ⊢
    by_cases hops : opsPtr = 0#64
    · rw [ite_eq_left hops] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
    rw [ite_eq_right hops] at hbr ⊢
    rcases hbr with ⟨indFn, Ri, hmi, hbr1⟩; refine ⟨indFn, Ri, hmi, ?_⟩
    by_cases hi0 : indFn = 0#64
    · rw [ite_eq_left hi0] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
    rw [ite_eq_right hi0] at hbr1 ⊢
    have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
    rcases hbr1 with ⟨tcCtx, oldE, R1, hm1, hk1⟩
    have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
      (fun _ _ h1 h2 => h1.symm.trans h2) hm1
    refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
    obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
    refine hΨm _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
    rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
    rw [ite_eq_right hrc] at h1 ⊢; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
    rw [ite_eq_right heb] at hbr2 ⊢; have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
    obtain ⟨lkenv', vd, okInd, hDen', hadd, hdom, hwfb, hsh⟩ := hres rfl ⟨R2, hm2⟩
    obtain ⟨hstepCast, htr', hle⟩ := trEnvCastB_addInduct_pres htr hadd hdom rfl hwfb hsh
    exact hOk _ _ lkenv' (vd.addInduct env) _ m1
      (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hDen')
      ⟨htr'.wf_cast, htr', envFreshAligned_addInduct hal hadd, hle, vd, hadd, hstepCast⟩ hbr2
  | axDecl av =>
    obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol
    obtain ⟨vp0, hc0, cv0, hc1, hcv0⟩ := hDecl0
    have hRvp : HeapReach H0 Roots vp0 := zs_reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := zs_reach_ctor_child hRvp hc1 List.mem_cons_self
    have hc0H := zs_liftCtor_on hLeCur hReachDecl hc0
    have hc1H := zs_liftCtor_on hLeCur hRvp hc1
    rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    refine hAx20 _ _ _ _ ?_
    dsimp only [sfLeanAddAxiomGenRealSpec] at hbr ⊢
    have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
      rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
      exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
    rw [ite_eq_right h0'] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
    replace hbr2 := zs_lkCps_to_spec hbr2; refine zs_spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr2 ⊢
    rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
    have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
    rw [ite_eq_left (by decide)] at hbr3 ⊢
    replace hbr3 := zs_lkCps_to_spec hbr3; refine zs_spec_to_lkCps ?_
    dsimp only [lkCtorGetSpec] at hbr3 ⊢
    rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
    have hcv : cv = cv0 :=
      liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
    subst cv
    replace hbr4 := zs_lkCps_to_spec hbr4; refine zs_spec_to_lkCps ?_
    dsimp only [lkScalarU8GetSpec] at hbr4 ⊢
    rcases hbr4 with ⟨iu, Riu, hmiu, hCv⟩; refine ⟨iu, Riu, hmiu, ?_⟩
    have hiu : iu = (if av.isUnsafe then 1 else 0 : UInt8).toBitVec :=
      zs_liveCtor_scalar0_det hInvCur hc1H (by simpa using hmiu)
    rw [hiu, hsafeFlag] at hCv ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by
      decide] at hCv ⊢
    replace hCv := zs_expVoid_to_spec hCv; refine zs_spec_to_expVoid ?_
    have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0 hRcv
      htc hLvlB hDen hCv
    refine zs_checkConstantVal_to_local hup
      (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
    rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨hq1, he1, hres1⟩
    cases ok1
    · simp only [↓reduceIte] at hq1 ⊢; exact hErr e1 m1 (he1 rfl) hq1
    simp only [Bool.true_eq_false, ↓reduceIte] at hq1 ⊢
    obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, _, hTyUses, _⟩ := hres1 rfl
    replace hq1 := zs_lkCps_to_spec hq1; refine zs_spec_to_lkCps ?_
    refine sfEnvStoreConst0_walk_zone hKmF (ci := .axInfo av)
      ⟨vp0, hc0, cv0, hc1, hcv0⟩ hRootDecl hEnv1 hFresh hErr
      (fun lkenv' m2 hDen' hadd hq2 => ?_) hq1
    have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
    have hSafe3 := hStd3Ax ty' htrTy
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (budAx8 budSub (lkNameToVName av.toConstantVal.name))
        (budAx8 bud (lkNameToVName av.toConstantVal.name))
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    exact hOk _ _ lkenv' _ _ m2 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
      hsafeFlag, hnd, hadd, ty', htrTy, hstepCast⟩ hq2
  | defnDecl dv =>
    obtain ⟨hsafeFlag, hHooksDf⟩ := hpol
    obtain ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ := hDecl0
    have hRvp : HeapReach H0 Roots vp0 := zs_reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := zs_reach_ctor_child hRvp hc1 List.mem_cons_self
    have hRval : HeapReach H0 Roots val0 :=
      zs_reach_ctor_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc0H := zs_liftCtor_on hLeCur hReachDecl hc0
    have hc1H := zs_liftCtor_on hLeCur hRvp hc1
    rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    refine hDef20 _ _ _ _ ?_
    dsimp only [sfLeanAddDefnGenRealSpec] at hbr ⊢
    have h0' : ¬ (rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true) := by
      rintro (rfl | rfl | rfl | hs); exact h0 (.inl rfl); exact h0 (.inr (.inl rfl))
      exact h0 (.inr (.inr rfl)); rw [hc0.2.1] at hs; cases hs
    rw [ite_eq_right h0'] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    dsimp only [lkObjTagSpec] at hbr ⊢; rw [hc0.2.1] at hbr ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
    rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH2, ite_eq_right (by decide)] at hbr2 ⊢
    replace hbr2 := zs_lkCps_to_spec hbr2; refine zs_spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr2 ⊢
    rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
    have hv : v = vp0 := liveCtor_field_det hInvCur hc0H (idx := 0) (by simp) hmv; subst v
    replace hbr3 := zs_lkCps_to_spec hbr3; refine zs_spec_to_lkCps ?_
    dsimp only [lkCtorGetSpec] at hbr3 ⊢
    rcases hbr3 with ⟨cv, Rcv, hmcv, hbr4⟩; refine ⟨cv, Rcv, hmcv, ?_⟩
    have hcv : cv = cv0 :=
      liveCtor_field_det hInvCur hc1H (idx := 0) (by simp) (by simpa using hmcv)
    subst cv
    replace hbr4 := zs_lkCps_to_spec hbr4; refine zs_spec_to_lkCps ?_
    dsimp only [lkFieldGetSpec] at hbr4 ⊢
    rcases hbr4 with ⟨val, Rval, hmval, hbr5⟩; refine ⟨val, Rval, hmval, ?_⟩
    have hval : val = val0 := liveCtor_field_det hInvCur hc1H (idx := 1) (by simp) hmval; subst val
    replace hbr5 := zs_lkCps_to_spec hbr5; refine zs_spec_to_lkCps ?_
    dsimp only [lkScalarU8GetSpec] at hbr5 ⊢
    rcases hbr5 with ⟨saf, Rsaf, hmsaf, hCv⟩; refine ⟨saf, Rsaf, hmsaf, ?_⟩
    have hsaf : saf = dv.safety.toU8.toNat.toUInt8.toBitVec :=
      zs_liveCtor_scalar0_det hInvCur hc1H
        (show (cell (t := i8) (vp0 + BitVec.ofNat 64 (8 + [cv0, val0, hp0, ap0].length * 8)) saf ⋆
          Rsaf) m by simpa using hmsaf)
    rw [hsaf, hsafeFlag] at hCv ⊢
    simp only [LkDefSafety.toU8,
      show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
    replace hCv := zs_expVoid_to_spec hCv; refine zs_spec_to_expVoid ?_
    have hCv' := sfLeanCheckConstantValRealSpec_castB_sound_zone hndRt okVal hKmF hOpsAl hcv0 hRcv
      htc (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
    refine zs_checkConstantVal_to_local hup
      (sfLeanCheckConstantValRealSpec_mono hΨm lkCheckNameSpec_mono_cic _ _ _ _ _ _ hCv' ?_)
    rintro ⟨ok1, e1, ⟨⟩⟩ m1 ⟨h1, he1, hres1⟩
    cases ok1
    · simp only [↓reduceIte] at h1 ⊢; exact hErr e1 m1 (he1 rfl) h1
    simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
    replace h1 := zs_expVoid_to_spec h1; refine zs_spec_to_expVoid ?_
    have hVal' := sfLeanCheckValHasTypeRealSpec_castB_sound_zone (pool := pool) hndRt okVal hKmF
      hOpsAl hcv0 hRcv htc hnd htrTy hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1
      (zs_zone_denExpr hEnv1 hRval hval0) h1
    refine sfLeanCheckValHasTypeRealSpec_mono hΨm _ _ _ _ _ _ hVal' ?_
    rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
    cases ok2
    · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
    simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
    obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
    replace hq2 := zs_lkCps_to_spec hq2; refine zs_spec_to_lkCps ?_
    refine sfEnvStoreConst0_walk_zone hKmF (ci := .defnInfo dv)
      ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ hRootDecl hEnv2 hFresh hErr
      (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
    have hstepCast := zs_addDeclCastB_defn8 hSubLE (hal _ hFresh) (hHooksDf ty' val')
      hTyWf hValWf hTyUses hValUses hValB
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
      (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    exact hOk _ _ lkenv' _ _ m3 hDen' ⟨hwf', htr', envFreshAligned_addDefn hal hadd, hle,
      hsafeFlag, hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq3
  | thmDecl tv =>
    have ⟨vp0, hc0, _⟩ := hDecl0
    have hc0H := zs_liftCtor_on hLeCur hReachDecl hc0
    rw [hc0.2.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [zs_ctor_hdr_tag_det hInvCur hc0H hmH, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    replace hbr := zs_lkCps_to_spec hbr; refine zs_spec_to_lkCps ?_
    exact hThm20 _ _ _ _ (addDeclStep_thmDecl_castB_zone
      (Q1 := fun x m' => Q (if x.fst = true then 0#32 else x.2.fst, ()) m')
      hΨm hndRt hKmF hOpsAl hDecl0 hRootDecl hLeCur hInvCur h0 hup htr hal hpol hLvlB htc hDen
      (fun e m' he hq => hErr e m' he (by simpa using hq))
      (fun a b c d e m' hD' ho hq => hOk a b c d e m' hD' ho (by simpa using hq)) hbr)

public section

/-! ## 3. Clean Round-3 `SF-E1` TypeChecker & Inductive Contract (`SfSnapTcIndHyp`) -/

/-- **Round-3 `SF-E1` TypeChecker + Inductive Soundness Contract (`SfSnapTcIndHyp`):**
purely the compiled TypeChecker (`TcSoundOpsBCast`) & populated-cache Inductive
(`LkIndHeapZoneFaithful` + `AddIndFaithfulB`) callback soundness directly on `sf3bAdCode ... ro`,
over `SfTcStateOwnedZoneMem` and `sfOpsLkHeapDenFramedZone` — **ZERO `sfTcStateInitMem`**,
**ZERO `ExtraLivePinSafe`**, **ZERO `SfDeclStepWfAt`**, **ZERO `c0MheapFreeCap64Spec`**! -/
@[expose] def SfSnapTcIndHyp (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Prop :=
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  ∀ (rt pool envPtr st hooks ctxRaw opsRaw declPtr : BitVec 64)
    (pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
        (RoFrame : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
        TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
        EnvFreshAligned lkenv env →
        let ExtFrame := SfDeclStepExtFrame SfTcStateOwnedZoneMem sfScratchPad rt pool envPtr st
          hooks ctxRaw opsRaw RoFrame
        let kept : List (BitVec 64 × BitVec 64) := [(40#64, ctxRaw), (216#64, st)]
        (∃ okVal, LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
          TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
            (sfOpsLkHeapDenFramedZone rt addrs opsRaw H0 Roots ExtFrame kept env lkenv
              (lkDeclLevelParams decl))
            addrs (Ψ ro) lkenv envPtr) ∧
        (∀ lpsI np tys isU, decl = .inductDecl lpsI np tys isU →
          ∃ (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]),
            LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsRaw ∧
            ∀ (stRaw' ctxRaw' opsRaw' pW pI pC pS pT pD : BitVec 64),
              SfIndOpsRoMatch ro pW pI pC pS pT pD →
              AddIndFaithfulB budSub S_addInd
                (sfOpsLkHeapDenFramedZoneIndPop rt pool addrs opsRaw stRaw' ctxRaw' opsRaw'
                  pW pI pC pS pT pD H0 Roots ExtFrame
                  ((56#64, opsRaw') :: (40#64, ctxRaw') :: (216#64, stRaw') :: kept)
                  env lkenv lpsI)
                (SfIndDeclAt rt lpsI np tys) env lkenv rt pool envPtr declPtr opsRaw' lpsI np tys)

end

/-! ## 4. Zero-`c0MheapFreeCap64Spec` Teardown & Joint Decode↔Zone Step -/

private theorem zs_region_disj_of_disjInterval {p q : BitVec 64} {cp cq : Nat} {mP mQ : Mem 64}
    (hd : DisjointInterval p cp q cq) (hnp : p.toNat + cp < 2 ^ 64) (hnq : q.toNat + cq < 2 ^ 64)
    (hmP : region p cp mP) (hmQ : region q cq mQ) :
    ∀ k, k ∈ mP → k ∉ mQ := by
  intro k hkP hkQ
  obtain ⟨i, hi, rfl⟩ := (region_mem_iff hmP k).mp hkP
  obtain ⟨j, hj, hEq⟩ := (region_mem_iff hmQ _).mp hkQ
  have hNat : (p + BitVec.ofNat 64 i).toNat = (q + BitVec.ofNat 64 j).toNat :=
    congrArg BitVec.toNat hEq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
  rcases hd with h1 | h2 <;> omega

private theorem zs_live_region_disj {rt p q : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {cp cq : Nat} {mMh mP mQ : Mem 64}
    (hMh : MultiHeapInv rt regs live mMh)
    (hp : live p = some cp) (hq : live q = some cq) (hne : p ≠ q)
    (hmP : region p cp mP) (hmQ : region q cq mQ) :
    ∀ k, k ∈ mP → k ∉ mQ := by
  obtain ⟨hd, hnp, hnq, _, _⟩ := multiHeapInv_live_disjoint hMh hp hq hne
  exact zs_region_disj_of_disjInterval hd hnp hnq hmP hmQ

private theorem zs_inter_disj {a b : Mem 64} (h : a.inter b = ∅) :
    ∀ k, k ∈ a → k ∉ b := fun k ha hb => by
  have hm : k ∈ a.inter b := by
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha, hb⟩
  rw [h] at hm; exact Std.ExtHashMap.not_mem_empty hm

private theorem zs_inter_empty_of_disj {a b : Mem 64} (h : ∀ k, k ∈ a → k ∉ b) :
    a.inter b = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  rw [Std.ExtHashMap.getElem?_empty]
  apply Std.ExtHashMap.getElem?_eq_none
  intro hm
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hm
  exact h k hm.1 hm.2

private theorem zs_union_assoc (a b c : Mem 64) : (a.union b).union c = a.union (b.union c) := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  cases a[k]? <;> cases b[k]? <;> cases c[k]? <;> rfl

private theorem zs_hdr_to_region {p : BitVec 64} {hdr : LeanObjHdr} {m : Mem 64}
    (h : LeanObjHdr.bytesRep.atPtr p hdr m) : region p 8 m :=
  cell64_to_region8 (a := p) (v := hdr.toWord) h

private theorem zs_heapObj_disj_live {rt q p : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {o : LkHeapObj} {capP : Nat} {mMh mO mP : Mem 64}
    (hMh : MultiHeapInv rt regs live mMh)
    (hlvQ : live q = some o.cap) (hwfO : o.pay.Wf o.hdr o.cap)
    (hMpz : ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)
    (hlvP : live p = some capP)
    (hmO : o.atPtr q mO) (hmP : region p capP mP) (hpNotO : p ∉ mO) :
    (∀ k, k ∈ mO → k ∉ mP) ∧ q ≠ p ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ p) := by
  have hqCap : 8 ≤ o.cap ∧ o.cap ≤ 2 ^ 64 := by
    cases hp : o.pay with
    | ctor objs sc =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, _, _, hle, hfit⟩; exact ⟨by omega, hfit⟩
    | closure _ _ _ _ objs =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, _, _, hle, hfit⟩; exact ⟨by omega, hfit⟩
    | array _ elems =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, _, hle, hfit⟩; exact ⟨by omega, hfit⟩
    | sarray _ _ data =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, _, _, _, hle, hfit⟩; exact ⟨by omega, hfit⟩
    | string _ _ _ data =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, _, _, _, hle, hfit⟩; exact ⟨by omega, hfit⟩
    | mpz _ _ _ _ _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit, _, _⟩; exact ⟨by omega, hfit⟩
    | thunk _ _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit⟩; exact ⟨by omega, hfit⟩
    | task _ _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit⟩; exact ⟨by omega, hfit⟩
    | ref _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit⟩; exact ⟨by omega, hfit⟩
    | external _ _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit⟩; exact ⟨by omega, hfit⟩
    | promise _ =>
      rw [hp] at hwfO; rcases hwfO with ⟨_, hge, hfit⟩; exact ⟨by omega, hfit⟩
  have hqInO : q ∈ mO := by
    dsimp only [LkHeapObj.atPtr] at hmO
    exact zs_sep_mem_of_left hmO fun _ hH => zs_region_mem_base (by decide) (zs_hdr_to_region hH)
  have hqNeP : q ≠ p := fun hEq => hpNotO (hEq ▸ hqInO)
  cases hmpz? : o.pay.mpzBuf? with
  | none =>
    have hRegO : region q o.cap mO := by
      dsimp only [LkHeapObj.atPtr] at hmO
      have h1 : (region q 8 ⋆ region (q + 8#64) (o.cap - 8)) mO :=
        sep_mono2 (fun _ hH => zs_hdr_to_region hH)
          (fun _ hP => lkObjPayload_to_region hwfO hmpz? hP) mO hmO
      have hMg := region_merge_eq (a := q) (n1 := 8) (n2 := o.cap - 8)
        (by omega : 8 + (o.cap - 8) = o.cap) hqCap.2
      exact hMg ▸ h1
    exact ⟨zs_live_region_disj hMh hlvQ hlvP hqNeP hRegO hmP, hqNeP,
      fun _ _ h => by cases h⟩
  | some pair =>
    rcases pair with ⟨mpD, lcap⟩
    obtain ⟨hmpNe, hmpNeQ, hlvMp⟩ := hMpz mpD lcap hmpz?
    cases hp : o.pay with
    | mpz mpAlloc mpSize mpD' limbs limbCap =>
      dsimp only [LkHeapObj.atPtr] at hmO
      rw [hp] at hmpz? hwfO hmO
      simp only [LkObjPayload.mpzBuf?] at hmpz?
      by_cases h0 : mpD' = 0#64
      · rw [ite_eq_left h0] at hmpz?; cases hmpz?
      rw [ite_eq_right h0] at hmpz?
      have hPair := Option.some.inj hmpz?
      rcases Prod.mk.inj hPair with ⟨hEqMp, hEqLc⟩
      subst mpD'; subst limbCap
      rcases hwfO with ⟨_, hge, hfit, _, hnz⟩
      obtain ⟨_, _, hlmLe, hlmFit⟩ := hnz h0
      dsimp only [LkObjPayload.atPtr] at hmO
      rw [ite_eq_right h0] at hmO
      have hSplit : (region q o.cap ⋆ region mpD lcap) mO := by
        have hBody : (region q 8 ⋆ region (q + 8#64) (o.cap - 8)) = region q o.cap :=
          region_merge_eq (a := q) (n := o.cap) (by omega) hfit
        have hLimbs : (region mpD (limbs.length * 8) ⋆
            region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8)) =
            region mpD lcap :=
          region_merge_eq (a := mpD) (n := lcap) (by omega) hlmFit
        have h1 : ((LeanObjHdr.bytesRep.atPtr q o.hdr ⋆
            (cell (t := i32) (q + 8#64) mpAlloc ⋆ cell (t := i32) (q + 12#64) mpSize ⋆
             cell64 (q + 16#64) mpD ⋆ region (q + 24#64) (o.cap - 24))) ⋆
            (array64 mpD limbs ⋆
             region (mpD + BitVec.ofNat 64 (limbs.length * 8))
               (lcap - limbs.length * 8))) mO := by fperm hmO
        exact sep_mono2
          (fun m1 hm1 => hBody ▸ sep_mono2 (fun _ hH => zs_hdr_to_region hH)
            (fun _ hB => mpz_body_to_region hge hfit hB) m1 hm1)
          (fun m2 hm2 => hLimbs ▸ sep_mono2
            (fun _ hA => by rw [Nat.mul_comm]; exact array64_to_region (by omega) hA)
            (fun _ hR => hR) m2 hm2) mO h1
      obtain ⟨m1, m2, hu12, _, hm1, hm2⟩ := sep_iff.mp hSplit
      have hMpPos : 0 < lcap := by
        obtain ⟨_, _, _, _, h16⟩ := multiHeapInv_live_disjoint hMh hlvQ hlvMp hmpNeQ.symm
        omega
      have hmpInO : mpD ∈ mO := by
        rw [← hu12, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inr (zs_region_mem_base hMpPos hm2)
      have hmpNeP : mpD ≠ p := fun hEq => hpNotO (hEq ▸ hmpInO)
      refine ⟨fun k hkO => ?_, hqNeP, fun mpD2 lc2 hEq => ?_⟩
      · rw [← hu12, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkO
        rcases hkO with hk1 | hk2
        · exact zs_live_region_disj hMh hlvQ hlvP hqNeP hm1 hmP k hk1
        · exact zs_live_region_disj hMh hlvMp hlvP hmpNeP hm2 hmP k hk2
      · exact (Prod.mk.inj (Option.some.inj hEq)).1 ▸ hmpNeP
    | _ => rw [hp] at hmpz?; simp [LkObjPayload.mpzBuf?] at hmpz?

private theorem zs_heapObjs_disj_live {rt p : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {H : LkHeapMap} {capP : Nat} {mMh mP : Mem 64}
    (hMh : MultiHeapInv rt regs live mMh) (hlvP : live p = some capP) (hmP : region p capP mP)
    (hwf : ∀ q o, H q = some o →
      live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap) :
    ∀ (addrs : List (BitVec 64)) (mO : Mem 64),
      lkHeapObjsMem H addrs mO → p ∉ mO →
      (∀ k, k ∈ mO → k ∉ mP) ∧
      (∀ q ∈ addrs, ∀ o, H q = some o →
        q ≠ p ∧ ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ p) := by
  intro addrs
  induction addrs with
  | nil =>
    intro mO hmO _
    have hEmp : mO = ∅ := emp_iff.mp hmO
    subst hEmp
    exact ⟨fun k hk => absurd hk Std.ExtHashMap.not_mem_empty, fun _ h => by cases h⟩
  | cons q rest ih =>
    intro mO hmO hpNotO
    dsimp only [lkHeapObjsMem] at hmO
    cases hHq : H q with
    | none =>
      rw [hHq] at hmO
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp hmO
      exact False.elim hF
    | some o =>
      rw [hHq] at hmO
      obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hmO
      have hpNot1 : p ∉ m1 := fun h => hpNotO
        (by rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h)
      have hpNot2 : p ∉ m2 := fun h => hpNotO
        (by rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr h)
      obtain ⟨hlvQ, hwfO, hMpz⟩ := hwf q o hHq
      obtain ⟨hd1, hqNe, hmpNe⟩ := zs_heapObj_disj_live hMh hlvQ hwfO hMpz hlvP hm1 hmP hpNot1
      obtain ⟨hd2, hrest⟩ := ih m2 hm2 hpNot2
      refine ⟨fun k hk => ?_, fun q' hq' o' hHq' => ?_⟩
      · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
        rcases hk with hk1 | hk2
        · exact hd1 k hk1
        · exact hd2 k hk2
      · rcases List.mem_cons.mp hq' with rfl | hIn
        · rw [hHq] at hHq'; injection hHq' with hEq; subst hEq; exact ⟨hqNe, hmpNe⟩
        · exact hrest q' hIn o' hHq'

private theorem zs_sep_split_of_disj {M m1 m2 mF mR : Mem 64}
    (hu1 : m1.union m2 = M) (hd1 : m1.inter m2 = ∅) (hu2 : mF.union mR = M)
    (hDisj : ∀ k, k ∈ m1 → k ∉ mF) :
    ∃ mRem : Mem 64, m1.union mRem = mR ∧ m1.inter mRem = ∅ := by
  let mRem : Mem 64 := mR.filter (fun k _ => !(k ∈ m1))
  have hdRem : m1.inter mRem = ∅ := zs_inter_empty_of_disj fun k hk1 hkR => by
    have hfl := (Std.ExtHashMap.mem_filter (m := mR) (k := k)).mp hkR
    simp [hk1] at hfl
  refine ⟨mRem, ?_, hdRem⟩
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  by_cases hk1 : k ∈ m1
  · have h2none : m2[k]? = none := Std.ExtHashMap.getElem?_eq_none (zs_inter_disj hd1 k hk1)
    have hRemNone : mRem[k]? = none := Std.ExtHashMap.getElem?_eq_none (zs_inter_disj hdRem k hk1)
    have hFnone : mF[k]? = none := Std.ExtHashMap.getElem?_eq_none (hDisj k hk1)
    have hget1 : m1[k]? = M[k]? := by
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, h2none]; rfl
    have hgetR : mR[k]? = M[k]? := by
      rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hFnone]
      cases mR[k]? <;> rfl
    rw [hRemNone]; change m1[k]? = mR[k]?; rw [hget1, hgetR]
  · have h1none : m1[k]? = none := Std.ExtHashMap.getElem?_eq_none hk1
    rw [h1none]
    have hRemEq : mRem[k]? = mR[k]? := by
      by_cases hkr : k ∈ mR
      · have hkrRem : k ∈ mRem :=
          (Std.ExtHashMap.mem_filter (m := mR) (k := k)).mpr ⟨hkr, by simp [hk1]⟩
        rw [Std.ExtHashMap.getElem?_eq_some_getElem hkrRem,
            Std.ExtHashMap.getElem?_eq_some_getElem hkr,
            Std.ExtHashMap.getElem_filter]
      · rw [Std.ExtHashMap.getElem?_eq_none hkr,
            Std.ExtHashMap.getElem?_eq_none (fun hm =>
              hkr ((Std.ExtHashMap.mem_filter (m := mR) (k := k)).mp hm).1)]
    rw [hRemEq]; cases mR[k]? <;> rfl

/-- **Zero-`c0MheapFreeCap64Spec` Teardown (`sfEnvLiveCore_across_two_frees`):**
preserves `SfEnvLiveCore rt H4 envRaw lkenv'` verbatim across two standard `c0MheapFreeSpec`
calls (`opsRaw`, `ctxRaw`) using `multiHeapInv_live_disjoint` + `hasFixedDom_lkRtMetaMem` +
`hasFixedDom_lkEnvFullMem` — ZERO `c0MheapFreeCap64Spec`, ZERO `cap = 64` assumption! -/
private theorem sfEnvLiveCore_across_two_frees {rt envRaw opsRaw ctxRaw : BitVec 64}
    {H4 : LkHeapMap} {lkenv' : LkEnv} {F_other : Mem 64 → Prop} {m4 : Mem 64}
    {Q_dec : Mem 64 → Prop}
    (hOpNe : opsRaw ≠ 0#64) (hCxNe : ctxRaw ≠ 0#64)
    (hAll4 : (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ region opsRaw 56 ⋆ region ctxRaw 40 ⋆ F_other) m4)
    (hDecOut : ∀ m6, Q_dec m6 →
      ∃ (regs6 : List RegionEntry) (live6 : AllocMap) (rm6 : LkRtMeta)
        (es6 c6 l6 t6 v6 u6 ug6 : BitVec 64) (qi6 tl6 : BitVec 32) (R6 : Mem 64 → Prop),
        (MultiHeapInv rt regs6 live6 ⋆ lkRtMetaMem rt rm6 ⋆
         lkEnvFullMem envRaw es6 c6 l6 t6 qi6 tl6 v6 u6 ug6 ⋆ R6) m6)
    (hFree : c0MheapFreeSpec (rt, opsRaw, ()) m4
      (fun () m5 => c0MheapFreeSpec (rt, ctxRaw, ()) m5 (fun () m6 => Q_dec m6)
        (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    c0MheapFreeSpec (rt, opsRaw, ()) m4
      (fun () m5 => c0MheapFreeSpec (rt, ctxRaw, ()) m5
        (fun () m6 => Q_dec m6 ∧ ∃ F6 : Mem 64 → Prop, (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F6) m6)
        (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  obtain ⟨mSemAll, mRestSem, huSem, hdSem,
    ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
     regs4, live4, rm4, addrs4, hnd4, hdom4, hwf4, henvNe, hqi, htl, hsl, hc0, hcne,
     hcnt, hpwf, hsnd, hcmp, hunu, hmSem⟩, hRestSem⟩ := sep_iff.mp (by fperm hAll4 :
      (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ (region opsRaw 56 ⋆ (region ctxRaw 40 ⋆ F_other))) m4)
  have hOpInRest : opsRaw ∈ mRestSem :=
    zs_sep_mem_of_left hRestSem fun _ hr => zs_region_mem_base (by decide) hr
  have hCxInRest : ctxRaw ∈ mRestSem :=
    zs_sep_mem_of_left
      (by fperm hRestSem : (region ctxRaw 40 ⋆ (region opsRaw 56 ⋆ F_other)) mRestSem)
      fun _ hr => zs_region_mem_base (by decide) hr
  have hmSemSplit : (MultiHeapInv rt regs4 live4 ⋆
      (lkRtMetaMem rt rm4 ⋆ (lkHeapObjsMem H4 addrs4 ⋆ (LkDelStackIdleMem rm4 live4 ⋆
       (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))))))) mSemAll := by fperm hmSem
  obtain ⟨mMh4, mSemBody, huBody, hdBody, hMh4, hBody⟩ := sep_iff.mp hmSemSplit
  have hm4Mh : (MultiHeapInv rt regs4 live4 ⋆ (Eq mSemBody ⋆ Eq mRestSem)) m4 :=
    sep_iff.mpr ⟨mMh4, mSemBody.union mRestSem,
      by rw [← huSem, ← huBody, zs_union_assoc],
      zs_inter_empty_of_disj fun k hk1 hk2 => by
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk2
        rcases hk2 with hkb | hkr
        · exact zs_inter_disj hdBody k hk1 hkb
        · exact zs_inter_disj hdSem k (by rw [← huBody, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]; exact Or.inl hk1) hkr,
      hMh4, sep_iff.mpr ⟨mSemBody, mRestSem, rfl,
        zs_inter_empty_of_disj fun k hkb hkr => zs_inter_disj hdSem k
          (by rw [← huBody, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
              exact Or.inr hkb) hkr, rfl, rfl⟩⟩
  have hOpNotBody : opsRaw ∉ mSemBody := fun h =>
    zs_inter_disj hdSem opsRaw (by rw [← huBody, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff]; exact Or.inr h) hOpInRest
  have hCxNotBody : ctxRaw ∉ mSemBody := fun h =>
    zs_inter_disj hdSem ctxRaw (by rw [← huBody, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff]; exact Or.inr h) hCxInRest
  -- Unpack first free (`opsRaw`)
  rcases hFree with ⟨regsF1, liveF1, RF1, hbr1⟩
  rw [ite_eq_right hOpNe] at hbr1
  rcases hbr1 with ⟨capO, hlvO, hmF1, hk1⟩
  obtain ⟨mA0, hMh0, hA0⟩ := sep_tighten_r hm4Mh
  obtain ⟨mA1, hMh1, hA1⟩ := sep_tighten_r (by fperm hmF1 :
    (MultiHeapInv rt regsF1 liveF1 ⋆ (region opsRaw capO ⋆ RF1)) m4)
  obtain ⟨hRg1, hLv1, hAEq1⟩ := multiHeapInv_det_split hMh0 hMh1
  subst hRg1; subst hLv1; subst hAEq1
  obtain ⟨mOp, mR1, huOp, hdOp, hmOp, hR1⟩ := sep_iff.mp hA1
  obtain ⟨_, _, huA0, hdA0, rfl, rfl⟩ := sep_iff.mp hA0
  refine ⟨regs4, live4, Eq mR1, ?_⟩
  rw [ite_eq_right hOpNe]
  refine ⟨capO, hlvO, by
    have t : (MultiHeapInv rt regs4 live4 ⋆ (region opsRaw capO ⋆ Eq mR1)) m4 :=
      sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mOp, mR1, huOp, hdOp, hmOp, rfl⟩) hMh0
    fperm t, fun regs5 m5 hGeom5 hm5 => ?_⟩
  have hFree2 := hk1 regs5 m5 hGeom5 (sep_mono_r (fun _ h => h ▸ hR1) hm5)
  -- Unpack second free (`ctxRaw`)
  rcases hFree2 with ⟨regsF2, liveF2, RF2, hbr2⟩
  rw [ite_eq_right hCxNe] at hbr2
  rcases hbr2 with ⟨capC, hlvC, hmF2, hk2⟩
  obtain ⟨mB1, hMhB1, hB1⟩ := sep_tighten_r (by fperm hmF2 :
    (MultiHeapInv rt regsF2 liveF2 ⋆ (region ctxRaw capC ⋆ RF2)) m5)
  obtain ⟨hRg2, hLv2, hBEq⟩ := multiHeapInv_det_split hm5 hMhB1
  subst hRg2; subst hLv2; subst hBEq
  obtain ⟨mCx, mR2, huCx, hdCx, hmCx, hR2⟩ := sep_iff.mp hB1
  have hCxNeOp : ctxRaw ≠ opsRaw := fun h => by
    rw [h, AllocMap.erase_self] at hlvC; cases hlvC
  have hlvC4 : live4 ctxRaw = some capC := by
    rw [AllocMap.erase_ne _ hCxNeOp] at hlvC; exact hlvC
  refine ⟨regs5, live4.erase opsRaw, Eq mR2, ?_⟩
  rw [ite_eq_right hCxNe]
  refine ⟨capC, hlvC, by
    have t : (MultiHeapInv rt regs5 (live4.erase opsRaw) ⋆ (region ctxRaw capC ⋆ Eq mR2)) m5 :=
      sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mCx, mR2, huCx, hdCx, hmCx, rfl⟩) hm5
    fperm t, fun regs6 m6 hGeom6 hm6 => ?_⟩
  have hQ6 := hk2 regs6 m6 hGeom6 (sep_mono_r (fun _ h => h ▸ hR2) hm6)
  refine ⟨hQ6, ?_⟩
  -- Extract `lkRtMetaMem` and `lkEnvFullMem` inside `mR2` from `hDecOut m6 hQ6`
  obtain ⟨regs6d, live6d, rm6, es6, c6, l6, t6, v6, u6, ug6, qi6, tl6, R6, hm6d⟩ := hDecOut m6 hQ6
  obtain ⟨mR2d, hMh6d, hR2d⟩ := sep_tighten_r (by fperm hm6d :
    (MultiHeapInv rt regs6d live6d ⋆
      (lkRtMetaMem rt rm6 ⋆ (lkEnvFullMem envRaw es6 c6 l6 t6 qi6 tl6 v6 u6 ug6 ⋆ R6))) m6)
  obtain ⟨_, _, hR2Eq⟩ := multiHeapInv_det_split hm6 hMh6d
  subst hR2Eq
  -- Split `mSemBody` into its 5 pieces
  obtain ⟨mRt, mB1a, huRt, hdRt, hmRt, hB1a⟩ := sep_iff.mp hBody
  obtain ⟨mObjs, mB2a, huObjs, hdObjs, hmObjs, hB2a⟩ := sep_iff.mp hB1a
  obtain ⟨mDs, mB3a, huDs, hdDs, hmDs, hB3a⟩ := sep_iff.mp hB2a
  obtain ⟨mEnvF, mSlots, huEnvF, hdEnvF, hmEnvF, hmSlots⟩ := sep_iff.mp hB3a
  -- Helper: `mOp ∪ mCx` is disjoint from `mR2`
  have hOpCxDisjR2 : ∀ k, k ∈ mR2 → k ∉ mOp ∧ k ∉ mCx := fun k hk =>
    ⟨fun hkO => zs_inter_disj hdOp k hkO (by
        rw [← huCx, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hk),
     fun hkC => zs_inter_disj hdCx k hkC hk⟩
  -- (a) `mRt` disjoint from `mOp` and `mCx`
  have hdRtOC : ∀ k, k ∈ mRt → k ∉ mOp ∧ k ∉ mCx := fun k hk => by
    have hkR2 : k ∈ mR2 := zs_sep_mem_of_left hR2d fun mRt6 hmRt6 =>
      (hasFixedDom_lkRtMetaMem rt rm6 mRt6 hmRt6 k).mpr
        ((hasFixedDom_lkRtMetaMem rt rm4 mRt hmRt k).mp hk)
    exact hOpCxDisjR2 k hkR2
  -- (d) `mEnvF` disjoint from `mOp` and `mCx`
  have hdEnvOC : ∀ k, k ∈ mEnvF → k ∉ mOp ∧ k ∉ mCx := fun k hk => by
    have hkR2 : k ∈ mR2 := zs_sep_mem_of_left (by fperm hR2d :
      (lkEnvFullMem envRaw es6 c6 l6 t6 qi6 tl6 v6 u6 ug6 ⋆ (lkRtMetaMem rt rm6 ⋆ R6)) mR2)
      fun mEF6 hmEF6 =>
        (hasFixedDom_lkEnvFullMem envRaw es6 c6 l6 t6 qi6 tl6 v6 u6 ug6 mEF6 hmEF6 k).mpr
          ((hasFixedDom_lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen
            mEnvF hmEnvF k).mp hk)
    exact hOpCxDisjR2 k hkR2
  -- (b) `mObjs` disjoint from `mOp` and `mCx`, and live keys preserved
  have hNotInObjs : opsRaw ∉ mObjs ∧ ctxRaw ∉ mObjs :=
    ⟨fun h => hOpNotBody (by
        rw [← huRt, ← huObjs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inl h)),
     fun h => hCxNotBody (by
        rw [← huRt, ← huObjs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inl h))⟩
  have hwfSub : ∀ q o, H4 q = some o → live4 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ q ∧ live4 mpD = some lcap :=
    fun q o ho => let w := hwf4 q o ho; ⟨w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩
  obtain ⟨hdObjsO, hObjsNeO⟩ := zs_heapObjs_disj_live hMh4 hlvO hmOp hwfSub addrs4 mObjs hmObjs
    hNotInObjs.1
  obtain ⟨hdObjsC, hObjsNeC⟩ := zs_heapObjs_disj_live hMh4 hlvC4 hmCx hwfSub addrs4 mObjs hmObjs
    hNotInObjs.2
  -- (c) `mDs` disjoint from `mOp` and `mCx`, and `LkDelStackIdleMem` preserved
  have hNotInDs : opsRaw ∉ mDs ∧ ctxRaw ∉ mDs :=
    ⟨fun h => hOpNotBody (by
        rw [← huRt, ← huObjs, ← huDs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr (Or.inl h))),
     fun h => hCxNotBody (by
        rw [← huRt, ← huObjs, ← huDs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr (Or.inl h)))⟩
  have hDsAll : (∀ k, k ∈ mDs → k ∉ mOp ∧ k ∉ mCx) ∧
      LkDelStackIdleMem rm4 ((live4.erase opsRaw).erase ctxRaw) mDs := by
    rcases hmDs with ⟨hDel0, hCap0, hCapPos⟩
    by_cases hcz : rm4.delCap = 0
    · obtain ⟨hDs0, hEmp⟩ := hCap0 hcz
      have hEm : mDs = ∅ := emp_iff.mp hEmp
      refine ⟨fun k hk => by rw [hEm] at hk; exact absurd hk Std.ExtHashMap.not_mem_empty,
        hDel0, fun _ => ⟨hDs0, hEmp⟩, fun hpos => absurd hcz (by omega)⟩
    · obtain ⟨dsRest, dsCap, hDsNe, hlvDs, hleDs, hfitDs, hlenDs, hSpDs⟩ := hCapPos (by omega)
      have hRegDs : region rm4.delStack dsCap mDs := by
        have h1 : (region rm4.delStack (rm4.delCap * 8) ⋆
            region (rm4.delStack + BitVec.ofNat 64 (rm4.delCap * 8))
              (dsCap - rm4.delCap * 8)) mDs :=
          sep_mono (fun _ hA => by
            rw [Nat.mul_comm, ← hlenDs]; exact array64_to_region (by omega) hA)
            hSpDs
        exact (region_merge_eq (a := rm4.delStack) (n1 := rm4.delCap * 8)
          (n2 := dsCap - rm4.delCap * 8) (n := dsCap) (by omega) hfitDs) ▸ h1
      have hDsIn : rm4.delStack ∈ mDs := zs_region_mem_base (by omega) hRegDs
      have hDsNeO : rm4.delStack ≠ opsRaw := fun h => hNotInDs.1 (h ▸ hDsIn)
      have hDsNeC : rm4.delStack ≠ ctxRaw := fun h => hNotInDs.2 (h ▸ hDsIn)
      refine ⟨fun k hk => ⟨zs_live_region_disj hMh4 hlvDs hlvO hDsNeO hRegDs hmOp k hk,
          zs_live_region_disj hMh4 hlvDs hlvC4 hDsNeC hRegDs hmCx k hk⟩,
        hDel0, fun h => absurd h hcz, fun _ =>
          ⟨dsRest, dsCap, hDsNe,
           by rw [AllocMap.erase_ne _ hDsNeC, AllocMap.erase_ne _ hDsNeO]; exact hlvDs,
           hleDs, hfitDs, hlenDs, hSpDs⟩⟩
  -- (e) `mSlots` disjoint from `mOp` and `mCx`, and `es` live preserved
  have hNotInSlots : opsRaw ∉ mSlots ∧ ctxRaw ∉ mSlots :=
    ⟨fun h => hOpNotBody (by
        rw [← huRt, ← huObjs, ← huDs, ← huEnvF, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr h)))),
     fun h => hCxNotBody (by
        rw [← huRt, ← huObjs, ← huDs, ← huEnvF, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
            Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  have hSlotsAll : (∀ k, k ∈ mSlots → k ∉ mOp ∧ k ∉ mCx) ∧
      (cap ≠ 0#64 → ((live4.erase opsRaw).erase ctxRaw) es = some (allocCap (cap.toNat * 32))) := by
    by_cases hcz : cap = 0#64
    · rw [ite_eq_left hcz] at hmSlots
      have hEm : mSlots = ∅ := emp_iff.mp hmSlots
      exact ⟨fun k hk => by rw [hEm] at hk; exact absurd hk Std.ExtHashMap.not_mem_empty,
        fun h => absurd hcz h⟩
    · rw [ite_eq_right hcz] at hmSlots
      obtain ⟨_, _, hlt59, hleCap, hfitCap, hlvEs⟩ := hcne hcz
      have hCapPos : 0 < cap.toNat := by
        have hne0 : cap.toNat ≠ 0 := fun h => hcz (BitVec.eq_of_toNat_eq h)
        omega
      have hRegEs : region es (allocCap (cap.toNat * 32)) mSlots := by
        have h1 : (region es (cap.toNat * 32) ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)) mSlots :=
          sep_mono (fun _ hS => by rw [← hsl]; exact lkEnvSlots_to_region es slots (by omega) hS)
            hmSlots
        exact (region_merge_eq (a := es) (n1 := cap.toNat * 32)
          (n2 := allocCap (cap.toNat * 32) - cap.toNat * 32) (n := allocCap (cap.toNat * 32))
          (by omega) hfitCap) ▸ h1
      have hEsIn : es ∈ mSlots := zs_region_mem_base (by omega) hRegEs
      have hEsNeO : es ≠ opsRaw := fun h => hNotInSlots.1 (h ▸ hEsIn)
      have hEsNeC : es ≠ ctxRaw := fun h => hNotInSlots.2 (h ▸ hEsIn)
      exact ⟨fun k hk => ⟨zs_live_region_disj hMh4 hlvEs hlvO hEsNeO hRegEs hmOp k hk,
          zs_live_region_disj hMh4 hlvEs hlvC4 hEsNeC hRegEs hmCx k hk⟩,
        fun _ => by rw [AllocMap.erase_ne _ hEsNeC, AllocMap.erase_ne _ hEsNeO]; exact hlvEs⟩
  -- Combine all 5 disjointness facts into `∀ k ∈ mSemBody, k ∉ mOp.union mCx`
  have hBodyDisjOC : ∀ k, k ∈ mSemBody → k ∉ mOp.union mCx := fun k hk hOC => by
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hOC
    rw [← huRt, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkRt | hk1
    · rcases hOC with hO | hC; exact (hdRtOC k hkRt).1 hO; exact (hdRtOC k hkRt).2 hC
    rw [← huObjs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk1
    rcases hk1 with hkOb | hk2
    · rcases hOC with hO | hC; exact hdObjsO k hkOb hO; exact hdObjsC k hkOb hC
    rw [← huDs, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk2
    rcases hk2 with hkDs | hk3
    · rcases hOC with hO | hC; exact (hDsAll.1 k hkDs).1 hO; exact (hDsAll.1 k hkDs).2 hC
    rw [← huEnvF, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk3
    rcases hk3 with hkEF | hkSl
    · rcases hOC with hO | hC; exact (hdEnvOC k hkEF).1 hO; exact (hdEnvOC k hkEF).2 hC
    · rcases hOC with hO | hC; exact (hSlotsAll.1 k hkSl).1 hO; exact (hSlotsAll.1 k hkSl).2 hC
  have huOC : (mOp.union mCx).union mR2 = mA0 := by
    rw [← huOp, ← huCx, zs_union_assoc]
  obtain ⟨mRem, huRem, hdRem⟩ := zs_sep_split_of_disj huA0 hdA0 huOC hBodyDisjOC
  have hBody6 : (lkRtMetaMem rt rm4 ⋆ (lkHeapObjsMem H4 addrs4 ⋆
      (LkDelStackIdleMem rm4 ((live4.erase opsRaw).erase ctxRaw) ⋆
      (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))))) mSemBody := by
    refine sep_iff.mpr ⟨mRt, mB1a, huRt, hdRt, hmRt,
      sep_iff.mpr ⟨mObjs, mB2a, huObjs, hdObjs, hmObjs,
        sep_iff.mpr ⟨mDs, mB3a, huDs, hdDs, hDsAll.2,
          sep_iff.mpr ⟨mEnvF, mSlots, huEnvF, hdEnvF, hmEnvF, hmSlots⟩⟩⟩⟩
  have hCore6 : (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ Eq mRem) m6 := by
    obtain ⟨mMh6, _, hu6, hd6, hMh6, rfl⟩ := sep_iff.mp hm6
    have hmSem6 : (MultiHeapInv rt regs6 ((live4.erase opsRaw).erase ctxRaw) ⋆
        (lkRtMetaMem rt rm4 ⋆ (lkHeapObjsMem H4 addrs4 ⋆
         (LkDelStackIdleMem rm4 ((live4.erase opsRaw).erase ctxRaw) ⋆
         (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))))) (mMh6.union mSemBody) :=
      sep_iff.mpr ⟨mMh6, mSemBody, rfl,
        zs_inter_empty_of_disj fun k hk1 hk2 => zs_inter_disj hd6 k hk1
          (by rw [← huRem, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
              exact Or.inl hk2), hMh6, hBody6⟩
    have hCoreAt6 : SfEnvLiveCoreAt rt H4 envRaw lkenv' es cap len tomb ver upGen qi tl slots
        (mMh6.union mSemBody) :=
      ⟨regs6, (live4.erase opsRaw).erase ctxRaw, rm4, addrs4, hnd4, hdom4,
       fun q o ho => by
         have w := hwf4 q o ho
         have hIn : q ∈ addrs4 := (hdom4 q).mp ⟨o, ho⟩
         have hNeO := hObjsNeO q hIn o ho
         have hNeC := hObjsNeC q hIn o ho
         exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
           by rw [AllocMap.erase_ne _ hNeC.1, AllocMap.erase_ne _ hNeO.1]; exact w.2.2.2.2.1,
           w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
           fun mpD lc hmp =>
             let wm := w.2.2.2.2.2.2.2 mpD lc hmp
             ⟨wm.1, wm.2.1, by
               rw [AllocMap.erase_ne _ (hNeC.2 mpD lc hmp), AllocMap.erase_ne _ (hNeO.2 mpD lc hmp)]
               exact wm.2.2⟩⟩,
       henvNe, hqi, htl, hsl, hc0,
       fun hcn => let c := hcne hcn; ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hSlotsAll.2 hcn⟩,
       hcnt, hpwf, hsnd, hcmp, hunu, by fperm hmSem6⟩
    exact sep_iff.mpr ⟨mMh6.union mSemBody, mRem,
      by rw [← hu6, ← huRem, zs_union_assoc],
      zs_inter_empty_of_disj fun k hk1 hk2 => by
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk1
        rcases hk1 with h1 | h2
        · exact zs_inter_disj hd6 k h1 (by rw [← huRem, Std.ExtHashMap.union_eq,
            Std.ExtHashMap.mem_union_iff]; exact Or.inr hk2)
        · exact zs_inter_disj hdRem k h2 hk2,
      ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hCoreAt6⟩, rfl⟩
  exact ⟨Eq mRem, hCore6⟩

private theorem zs_declsLiveIn_mono_on {ps : List (BitVec 64)} {ds : List LkDecl}
    {H0 H1 : LkHeapMap} (hLive : SfDeclsLiveIn ps ds H0)
    (hLe : LkHeapLeOn (HeapReach H0 (fun q => q ∈ ps)) H0 H1) :
    SfDeclsLiveIn ps ds H1 :=
  ⟨hLive.1, fun j p d hp hd =>
    liveDeclIn_mono_on hLe (heapClosed_reach _ _)
      (TwoZoneReach.root (List.mem_of_getElem? hp)) (hLive.2 j p d hp hd)⟩

public section

/-- **Round-3 Joint Decode↔Zone Single-Declaration Step (`sfDeclStep_joint_castB_zone`):**
reconciles `SF-E2b`'s `SfDeclStepTotalSafe (sfCheckDeclHooksInSpec ro Ψ)` with semantic
`SfEnvLiveCore` via `sfJointDecodeSem_reconcile` + populated-cache
`lkDecodeTcStateData_to_ownedZoneMem`
+ `addDeclStep_castB_sound_sf_zone` + `sfEnvLiveCore_across_two_frees` — **ZERO `SfDeclStepWfAt`**,
**ZERO `ExtraLivePinSafe`**, **ZERO `c0MheapFreeCap64Spec`**, **ZERO `sfTcStateInitMem`**! -/
theorem sfDeclStep_joint_castB_zone {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt envRaw stRaw hooks p : BitVec 64} {ps : List (BitVec 64)}
    {d : LkDecl} {ds : List LkDecl}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {st : DecodeSt} {restRoots hBag : Bag}
    {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData}
    {F_frame P_sem : Mem 64 → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H_sem : LkHeapMap} {m : Mem 64}
    (hSafeIn : SfDeclStepTotalSafe
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      DeclPre EnvInv TcInv needRoots rt hooks HookInv KeepRawHook)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (hStRaw : st.2 stRaw = some (allocCap 216))
    (hSup : SfSupportedDecl d) (hPreD : DeclPre d)
    (hEnvI : EnvInv st envRaw envData) (hTcI : TcInv st stRaw envRaw tcData)
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hDenP : lkDecodeModel.denDecl st p d)
    (hRoots : ∀ q ∈ p :: ps, 0 < restRoots q)
    (hLiveArr : SfDeclsLiveIn (p :: ps) (d :: ds) H_sem)
    (hWf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hAl : EnvFreshAligned lkenv env)
    (hPolOn : SfDeclPolicyOn CanonAxOk env lkenv d)
    (hDec : (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      HookInv st hBag ⋆ F_frame) m)
    (hSem : (SfEnvLiveCore rt H_sem envRaw lkenv ⋆ P_sem) m) :
    TypeChecker.EngineWpState.lkCps
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (rt, 0#64, stRaw, p, 1#32, hooks, ())
      (fun (rc, ()) m6 =>
        (∃ (st' : DecodeSt) (ex' hBag' : Bag)
           (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          EnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
            HookInv st' hBag' ⋆ F_frame) m6) ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F6 : Mem 64 → Prop),
            DeclAddOutcomeCastB budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
            SfDeclsLiveIn ps ds H4 ∧
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F6) m6)) m := by
  let Ψ := fun r => sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV r
  let S_adReal := sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hAdRealM : SpecMono S_adReal := sfEnvAddDeclRealSpec_mono hS modeV ro
  let Q_dec : Mem 64 → Prop := fun m6 =>
    ∃ (st' : DecodeSt) (ex' hBag' : Bag)
      (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
      EnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
        envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
        HookInv st' hBag' ⋆ F_frame) m6
  have hPre := hSafeIn envRaw stRaw p d st restRoots hBag envData tcData F_frame m
    hrtNe henvNe hstNe hSup hPreD hEnvI hTcI hNeed hDenP (hRoots p List.mem_cons_self) hDec
  -- Reconcile decode & semantic states at `m`
  let RoFrame : Mem 64 → Prop := HookInv st hBag ⋆ F_frame
  have hDecRec : (lkDecodeModel.inv rt st
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆
      (tcData.mem st stRaw rt 0#64 envRaw ⋆ RoFrame)) m := by fperm hDec
  obtain ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hLeRep, hZoneM⟩ :=
    sfJointDecodeSem_reconcile (Roots := fun q => q ∈ p :: ps) hDecRec hSem
      (fun q hq => by
        have hpos := hRoots q hq
        dsimp only [bagAdd]; omega)
  let H_rep := sfReconcileHeap st.1 H_sem
  have hLiveRep : SfDeclsLiveIn (p :: ps) (d :: ds) H_rep :=
    zs_declsLiveIn_mono_on hLiveArr hLeRep
  have hDeclP : LiveDeclIn H_rep p d := sfDeclsLiveIn_head hLiveRep
  have hZoneOwned : (SfZoneEnvCoreAt rt H_rep st.2 envRaw lkenv es cap len tomb ver upGen qi tl
      slots ⋆ (SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ RoFrame)) m :=
    sep_mono_r (fun _ h => sep_mono (fun _ ht => lkDecodeTcStateData_to_ownedZoneMem ht) h) hZoneM
  have hErr : ∀ rc m6, rc ≠ 0#32 → Q_dec m6 →
      Q_dec m6 ∧ (rc = 0#32 →
        ∃ budSub' bud' oc' lkenv' env' H4 F6,
          DeclAddOutcomeCastB budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H4 ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F6) m6) :=
    fun _ _ hrc hq => ⟨hq, fun h0 => absurd h0 hrc⟩
  -- Unpack `sfCheckDeclHooksInSpec`
  replace hPre := zs_tCps_to_spec hPre; refine zs_spec_to_tCps ?_
  dsimp only [sfCheckDeclHooksInSpec, lkSfCheckDeclHooksSpec] at hPre ⊢
  have hNotNull0 : ¬ (rt = 0#64 ∨ stRaw = 0#64) := by
    rintro (rfl | rfl); exact hrtNe rfl; exact hstNe rfl
  rw [ite_eq_right hNotNull0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  have hEqEnv : envP = envRaw := by
    obtain ⟨mZ, mRest, hu, hd, _, hRest⟩ := sep_iff.mp hZoneOwned
    obtain ⟨mSt, mRo, huS, hdS, hSt, _⟩ := sep_iff.mp hRest
    obtain ⟨Rs, hRs⟩ := sfTcStateOwnedZoneMem_header hSt
    have h1 := loadVal_cell64 (by fperm hm0 : (cell64 (stRaw + 16#64) envP ⋆ _) m)
    have h2 := loadVal_cell64 (by
      have t : (Eq mZ ⋆ ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
          cell64 (stRaw + 16#64) envRaw ⋆ Rs) ⋆ Eq mRo)) m :=
        sep_iff.mpr ⟨mZ, mRest, hu, hd, rfl, sep_iff.mpr ⟨mSt, mRo, huS, hdS, hRs, rfl⟩⟩
      exact (by fperm t : (cell64 (stRaw + 16#64) envRaw ⋆ _) m))
    rw [h1] at h2; exact Option.some.inj h2
  subst envP
  refine ⟨envRaw, upEnv, R0, hm0, ?_⟩
  by_cases hbad : envRaw = 0#64 ∨ p = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  -- Unpack `SfZoneEnvCoreAt` to expose `SfZoneCore rt H_rep st.2` for the 2 mallocs
  obtain ⟨mZ0, mR0, huZ0, hdZ0, hZ0, hR0⟩ := sep_iff.mp hZoneOwned
  let EnvFoot : Mem 64 → Prop :=
    lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32))
  have hCore0 : (SfZoneCore rt H_rep st.2 ⋆
      (EnvFoot ⋆ SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ RoFrame)) m := by
    have t : ((SfZoneCore rt H_rep st.2 ⋆ EnvFoot) ⋆
        (SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ RoFrame)) m :=
      sep_iff.mpr ⟨mZ0, mR0, huZ0, hdZ0, by dsimp only [EnvFoot]; fperm hZ0.2.2.2.2.2.2.2.2.2.2.2,
        hR0⟩
    fperm t
  -- First malloc: `ctxRaw` (40B)
  replace hbr := zs_tCps_to_spec hbr; refine zs_spec_to_tCps ?_
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (by decide) hCore0 hbr)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨_, hCxNone, hCore1⟩ := hCx1 hcx
  let raw1 := AllocMap.insert st.2 ctxRaw (allocCap 40)
  have hCore1' : (SfZoneCore rt H_rep raw1 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       EnvFoot ⋆ SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ RoFrame)) m1 := by fperm hCore1
  -- Second malloc: `opsRaw` (56B)
  replace h1 := zs_tCps_to_spec h1; refine zs_spec_to_tCps ?_
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (by decide) hCore1' h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hOpsAl16, hOpNone1, hCore2⟩ := hOp2 hop
  have hOpsAl : opsRaw.toNat % 8 = 0 := by omega
  let raw2 := AllocMap.insert raw1 opsRaw (allocCap 56)
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hA, hB, hC, hD, hE, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hA, hB, hC, hD, hE, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw stRaw hooks 0#64 0#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  -- Replace `region ctxRaw 40 ⋆ region opsRaw 56` inside `hCore2` by initialized ctx & ops!
  have hP3 : ((SfZoneCore rt H_rep raw2 ⋆ EnvFoot ⋆ SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame) ⋆
      (lkSfCtxMem ctxRaw stRaw hooks 0#64 0#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)) m3 := by
    have hD1 : HasFixedDom (region ctxRaw 40 ⋆ region opsRaw 56)
        (fun k => (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
          (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i)) :=
      fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h
    have hD2 : HasFixedDom
        (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
         lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7)
        (fun k => (∃ i < 40, k = ctxRaw + BitVec.ofNat 64 i) ∨
          (∃ i < 56, k = opsRaw + BitVec.ofNat 64 i)) :=
      fun _ h => sep_dom_iff (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
        (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h
    obtain ⟨mRestP, h1P, hRestP⟩ := sep_tighten_r (by fperm hCore2 :
      ((region ctxRaw 40 ⋆ region opsRaw 56) ⋆
       (SfZoneCore rt H_rep raw2 ⋆ EnvFoot ⋆ SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) m2)
    have hEqP : mRestP = mRm2 := sep_fixedDom_cancel hD1 hD2 h1P (by fperm hm2Eq)
    subst hEqP
    have t3 : ((lkSfCtxMem ctxRaw stRaw hooks 0#64 0#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆
        (SfZoneCore rt H_rep raw2 ⋆ EnvFoot ⋆ SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) m3 :=
      sep_mono_r (fun mx (h : mRestP = mx) => h ▸ hRestP) (by fperm hm3)
    fperm t3
  let ExtFrame := SfDeclStepExtFrame SfTcStateOwnedZoneMem sfScratchPad rt 0#64 envRaw stRaw hooks
    ctxRaw opsRaw RoFrame
  let kept : List (BitVec 64 × BitVec 64) := [(40#64, ctxRaw), (216#64, stRaw)]
  -- Prove `ctxRaw` and `stRaw` live in `raw2`
  have hCxNeSt : ctxRaw ≠ stRaw := fun h => by rw [h, hStRaw] at hCxNone; cases hCxNone
  have hOpNeCx : opsRaw ≠ ctxRaw := fun h => by
    dsimp only [raw1] at hOpNone1
    rw [h, AllocMap.insert_self] at hOpNone1; cases hOpNone1
  have hOpNeSt : opsRaw ≠ stRaw := fun h => by
    dsimp only [raw1] at hOpNone1
    rw [h, AllocMap.insert_ne _ hCxNeSt.symm, hStRaw] at hOpNone1; cases hOpNone1
  have hKeptRaw : ∀ bp ∈ kept, raw2 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | h1
    · dsimp only [raw2, raw1]
      rw [AllocMap.insert_ne _ hOpNeCx.symm, AllocMap.insert_self]; rfl
    · rcases List.mem_singleton.mp h1 with rfl
      dsimp only [raw2, raw1]
      rw [AllocMap.insert_ne _ hOpNeSt.symm, AllocMap.insert_ne _ hCxNeSt.symm, hStRaw]; rfl
  -- Rebuild `SfZoneEnvCoreAt rt H_rep raw2 ...` at `m3`
  have hEsRaw2 : cap ≠ 0#64 → raw2 es = some (allocCap (cap.toNat * 32)) := fun hcn => by
    have hEs0 := (hZ0.2.2.2.2.2.1 hcn).2.2.2.2.2
    have hEsNeCx : es ≠ ctxRaw := fun h => by rw [← h, hEs0] at hCxNone; cases hCxNone
    have hEsNeOp : es ≠ opsRaw := fun h => by
      dsimp only [raw1] at hOpNone1
      rw [← h, AllocMap.insert_ne _ hEsNeCx, hEs0] at hOpNone1; cases hOpNone1
    dsimp only [raw2, raw1]
    rw [AllocMap.insert_ne _ hEsNeOp, AllocMap.insert_ne _ hEsNeCx]; exact hEs0
  have hRoM : SfAdOpsRoMatch ro pChk pES pIP pDE pAI := ⟨hA, hB, hC, hD, hE⟩
  obtain ⟨addrs, ha0, ha1, ha2, ha3, ha4, ha5, hTcRest⟩ :=
    hTc rt 0#64 envRaw stRaw hooks ctxRaw opsRaw p pChk pES pIP pDE pAI d hRoM
  obtain ⟨hTcD, hIndD⟩ := hTcRest budSub bud oc lkenv env H_rep (fun q => q ∈ p :: ps) RoFrame
    hWf hTr hAl
  have hDen3 : sfOpsDenEnvFramedZone rt addrs opsRaw H_rep (fun q => q ∈ p :: ps) ExtFrame kept
      m3 envRaw lkenv := by
    have h1 : ((SfZoneCore rt H_rep raw2 ⋆ EnvFoot) ⋆
        (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ emp)) m3 := by
      rw [ha0, ha1, ha2, ha3, ha4, ha5]
      have t1 : (lkSfCtxMem ctxRaw stRaw hooks 0#64 0#64 0#32 0#32 ⋆
          ((SfZoneCore rt H_rep raw2 ⋆ EnvFoot) ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) m3 := by fperm hP3
      have t2 := sep_mono (P' := fun mx => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw stRaw hooks mR fu lE pC mx)
        (fun _ hc => ⟨0#64, 0#64, 0#32, 0#32, hc⟩) t1
      dsimp only [ExtFrame, SfDeclStepExtFrame]; rw [sep_emp]; fperm t2
    have h2 : (SfZoneEnvCoreAt rt H_rep raw2 envRaw lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ emp) m3 := by
      have h1' : ((SfZoneCore rt H_rep raw2 ⋆ EnvFoot) ⋆
          (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆
            ExtFrame ⋆ emp)) m3 := by fperm h1
      have h2' := sep_mono
        (P' := SfZoneEnvCoreAt rt H_rep raw2 envRaw lkenv es cap len tomb ver upGen qi tl slots)
        (fun _ hz =>
          ⟨hZ0.1, hZ0.2.1, hZ0.2.2.1, hZ0.2.2.2.1, hZ0.2.2.2.2.1,
           fun hcn => let c := hZ0.2.2.2.2.2.1 hcn
             ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hEsRaw2 hcn⟩,
           hZ0.2.2.2.2.2.2.1, hZ0.2.2.2.2.2.2.2.1, hZ0.2.2.2.2.2.2.2.2.1,
           hZ0.2.2.2.2.2.2.2.2.2.1, hZ0.2.2.2.2.2.2.2.2.2.2.1,
           by dsimp only [EnvFoot] at hz; fperm hz⟩) h1'
      fperm h2'
    exact ⟨H_rep, raw2, 0#32, 0#32, emp, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      LkHeapLeOn.refl _ H_rep, hKeptRaw, h2⟩
  have hInv3 : LkLiveHeapInv rt H_rep m3 :=
    sfZoneCore_to_liveHeapInv (by fperm hP3 : (SfZoneCore rt H_rep raw2 ⋆ _) m3)
  -- Run `addDeclStep_castB_sound_sf_zone`!
  have hAdPre3 := hk3 m3 hm3Rm
  replace hAdPre3 := zs_tCps_to_spec hAdPre3; refine zs_spec_to_tCps ?_
  have hAdOut := addDeclStep_castB_sound_sf_zone deps hSP hS modeV ro hL1Le hndRt
    sfKeepMetaOnFrame_ctxSt sfDeclStepExtFrame_kept_mem_zone hOpsAl hSup hDeclP List.mem_cons_self
    hTr hAl hPolOn hTcD hIndD hDen3 hInv3 hAdPre3
  refine hAdRealM _ _ _ _ _ _ hAdOut fun ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', lkenv', env', oc', hDen4, hOutC⟩ := hOut4 rfl
    obtain ⟨H4, F4, _, hLe4, _, _, _, hCore4, _⟩ := sfOpsDenEnvFramedWf_to_liveEnvCore hDen4
    have hAll4 : (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ region opsRaw 56 ⋆ region ctxRaw 40 ⋆
        (SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
         sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun mx => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw stRaw hooks mR fu lE pC mx) ⋆
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ region opsRaw 56 ⋆
           SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
           sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F4)) m4 := by
        have hCore4' : ((SfEnvLiveCore rt H4 envRaw lkenv' ⋆ region opsRaw 56 ⋆
            ((fun mx => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
                lkSfCtxMem ctxRaw stRaw hooks mR fu lE pC mx) ⋆
             SfTcStateOwnedZoneMem stRaw rt 0#64 envRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
             sfScratchPad 56#64 opsRaw ⋆ RoFrame)) ⋆ F4) m4 := hCore4
        fperm hCore4'
      fperm (sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1)
    have hDecOut : ∀ m6, Q_dec m6 →
        ∃ (regs6 : List RegionEntry) (live6 : AllocMap) (rm6 : LkRtMeta)
          (es6 c6 l6 t6 v6 u6 ug6 : BitVec 64) (qi6 tl6 : BitVec 32) (R6 : Mem 64 → Prop),
          (MultiHeapInv rt regs6 live6 ⋆ lkRtMetaMem rt rm6 ⋆
           lkEnvFullMem envRaw es6 c6 l6 t6 qi6 tl6 v6 u6 ug6 ⋆ R6) m6 := by
      intro m6 ⟨st', ex', hBag', envData', tcData', _, _, _, hm6⟩
      obtain ⟨mI, mR, huI, hdI, ⟨w', _, _, _, hw'⟩, hR⟩ := sep_iff.mp (by fperm hm6 :
        (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
          (envData'.mem st' envRaw ⋆ (tcData'.mem st' stRaw rt 0#64 envRaw ⋆
           (HookInv st' hBag' ⋆ F_frame)))) m6)
      obtain ⟨mE, mRest6, huE, hdE, hE6, _⟩ := sep_iff.mp hR
      dsimp only [LkDecodeZoneData.mem] at hw'
      unfold LkDecodeEnvData.mem at hE6
      by_cases hes6 : envData'.es = 0#64
      · rw [ite_eq_left hes6] at hE6
        have hComb : ((MultiHeapInv rt w'.regs w'.live ⋆ lkRtMetaMem rt w'.rm ⋆
            (lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
             lkHeapObjsMem st'.1 w'.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) ⋆
            (lkEnvFullMem envRaw 0#64 envData'.cap envData'.len envData'.tombs envData'.qi
              envData'.tl envData'.ver 0#64 envData'.upGen ⋆ Eq mRest6)) m6 :=
          sep_iff.mpr ⟨mI, mR, huI, hdI, by fperm hw',
            sep_iff.mpr ⟨mE, mRest6, huE, hdE, hE6.2.2, rfl⟩⟩
        exact ⟨w'.regs, w'.live, w'.rm, 0#64, envData'.cap, envData'.len, envData'.tombs,
          envData'.ver, 0#64, envData'.upGen, envData'.qi, envData'.tl, _, by fperm hComb⟩
      · rw [ite_eq_right hes6] at hE6
        cases htok : envData'.tokEs with
        | none => rw [htok] at hE6; exact False.elim hE6
        | some allocSz =>
          rw [htok] at hE6
          have hComb : ((MultiHeapInv rt w'.regs w'.live ⋆ lkRtMetaMem rt w'.rm ⋆
              (lkDelStackMem w'.rm [] w'.dsRest w'.dsCapBytes ⋆
               lkHeapObjsMem st'.1 w'.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) ⋆
              ((lkEnvFullMem envRaw envData'.es envData'.cap envData'.len envData'.tombs envData'.qi
                envData'.tl envData'.ver 0#64 envData'.upGen ⋆
                lkEnvSlots envData'.es envData'.slots ⋆
                lkDecodeModel.rawSlack envData'.es (envData'.cap.toNat * 32) allocSz) ⋆
               Eq mRest6)) m6 :=
            sep_iff.mpr ⟨mI, mR, huI, hdI, by fperm hw',
              sep_iff.mpr ⟨mE, mRest6, huE, hdE, hE6.2.2, rfl⟩⟩
          exact ⟨w'.regs, w'.live, w'.rm, envData'.es, envData'.cap, envData'.len, envData'.tombs,
            envData'.ver, 0#64, envData'.upGen, envData'.qi, envData'.tl, _, by fperm hComb⟩
    replace h4 := zs_tCps_to_spec h4; refine zs_spec_to_tCps ?_
    have h4' : c0MheapFreeSpec (rt, opsRaw, ()) m4
        (fun () m5 => c0MheapFreeSpec (rt, ctxRaw, ()) m5 (fun () m6 => Q_dec m6)
          (fun _ _ _ _ => False)) (fun _ _ _ _ => False) :=
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 => zs_tCps_to_spec h5
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfEnvLiveCore_across_two_frees hop hcx hAll4 hDecOut h4')
      fun () m5 h5 => zs_spec_to_tCps
        (c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () m6 ⟨hq6, F6, hSem6⟩ =>
        ⟨hq6, fun _ => ⟨budSub', bud', oc', lkenv', env', H4, F6, hOutC,
          sfDeclsLiveIn_tail_mono_on hLiveRep hLe4, hSem6⟩⟩)
  · replace h4 := zs_tCps_to_spec h4; refine zs_spec_to_tCps ?_
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 =>
      zs_spec_to_tCps (c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ (zs_tCps_to_spec h5) fun () m6 hq6 =>
        hErr rc m6 hrc hq6)

end

#assert_std3 sfDeclStepExtFrame_kept_mem_zone
#assert_std3 sfKeepMetaOnFrame_ctxSt
#assert_std3 SfSnapTcIndHyp
#assert_std3 sfDeclStep_joint_castB_zone

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneStep
