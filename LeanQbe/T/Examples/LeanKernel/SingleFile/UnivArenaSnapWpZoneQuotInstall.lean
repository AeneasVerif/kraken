/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuot
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`ExtraLivePinSafe` `sfEnvAddQuot0Spec` & `sfL1WpEnv` `.quotDecl` Soundness
(`SingleFile/UnivArenaSnapWpZoneQuotInstall`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 closure of `lk_env_add_quot` (`sfEnvAddQuot0Spec` → `sfL1WpEnv`) on
`sfOpsDenEnvFramedZone` with **ZERO `ExtraLivePinSafe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotInstall

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgCommon Core.ProofsCoreAlgExprEq2
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsDeclCtors Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge
open Env.DeclCicBridge Env.InductiveWp5
open Kernel Wp FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclCoreWpBase UnivAddDeclCoreWpDet
open UnivAddDeclCoreWpQuotBase UnivAddDeclCoreWpQuotWl UnivAddDeclCoreWpQuotBuild
open UnivAddDeclCoreWpQuotAst UnivAddDeclCoreWpQuotCheck UnivAddDeclCoreWpQuotMut
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZoneQuotConj UnivArenaSnapWpZoneQuot
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneQuotInstall leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfDecRealSpec

private theorem zi_lkCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : lkCps S xs P m) : S xs m P (fun _ _ _ _ => False) := h

private theorem zi_spec_to_lkCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : S xs m P (fun _ _ _ _ => False)) : lkCps S xs P m := h

private theorem zi_envRehash_mono : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ mx Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  · rw [ite_eq_right hbad] at hbr ⊢
    rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
    exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
      fun m1 hoom hm1 => hi _ _ (hOom m1 hoom hm1),
      fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
        hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩

private theorem zi_insertSlotWrap_mono {env ci nm h : BitVec 64} {ow : BitVec 32}
    {es cap len tm : BitVec 64} {qi tl : BitVec 32} {ver up ug : BitVec 64}
    {sl : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64} {Q1 Q2 : Post [i32]}
    (hw : lkEnvInsertSlotWrap env ci nm h ow es cap len tm qi tl ver up ug sl R m Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvInsertSlotWrap env ci nm h ow es cap len tm qi tl ver up ug sl R m Q2 := by
  have hPh2 : ∀ {qi' : BitVec 32} {m2 : Mem 64},
      lkEnvInsertPhase2Spec env ci nm h es cap len tm qi' tl ver up ug sl R m2 Q1 →
      lkEnvInsertPhase2Spec env ci nm h es cap len tm qi' tl ver up ug sl R m2 Q2 := by
    intro qi' m2 hp2
    rcases hp2 with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    cases hs : lkEnvFindInsertSlot sl (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat with
    | none => rw [hs] at h6; exact hi _ _ h6
    | some p =>
      rcases p with ⟨dst, reusedTomb⟩
      rw [hs] at h6
      intro m0 hm0
      exact lkCps_mono lkIncSpec_mono (h6 m0 hm0) fun () m1 h1a =>
        lkCps_mono lkIncSpec_mono h1a fun () m2 ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => hi _ _ (hk2 m3 hm3)⟩
  dsimp only [lkEnvInsertSlotWrap] at hw ⊢
  by_cases h0 : ow = 0#32
  · rw [ite_eq_left h0] at hw ⊢; exact hPh2 hw
  · rw [ite_eq_right h0] at hw ⊢; exact ⟨hw.1, fun m2 hm2 => hPh2 (hw.2 m2 hm2)⟩

private theorem zi_envInsertCore0_mono {rt pool env ci : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q1 X1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q2 X2 := by
  have hAfter : ∀ {es cap len tm : BitVec 64} {qi tl : BitVec 32} {ver up ug : BitVec 64}
      {sl : List LkEnvSlot} {R : Mem 64 → Prop} {nm h0 : BitVec 64} {mx : Mem 64},
      lkEnvInsertAfterUpSpec rt env ci nm h0 0#32 es cap len tm qi tl ver up ug sl R mx Q1 →
      lkEnvInsertAfterUpSpec rt env ci nm h0 0#32 es cap len tm qi tl ver up ug sl R mx Q2 := by
    intro es cap len tm qi tl ver up ug sl R nm h0 mx ha
    dsimp only [lkEnvInsertAfterUpSpec] at ha ⊢
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc] at ha ⊢
      refine zi_envRehash_mono _ _ _ _ _ _ ha fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢; by_cases ho : ok = 0#64
      · rw [ite_eq_left ho] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right ho] at h1 ⊢
        rcases h1 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, zi_insertSlotWrap_mono hw hi⟩
    · rw [ite_eq_right hc] at ha ⊢
      by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at ha ⊢
        refine zi_envRehash_mono _ _ _ _ _ _ ha fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_
        dsimp only at h1 ⊢; by_cases ho : ok = 0#64
        · rw [ite_eq_left ho] at h1 ⊢; exact hi _ _ h1
        · rw [ite_eq_right ho] at h1 ⊢
          rcases h1 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
          exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, zi_insertSlotWrap_mono hw hi⟩
      · rw [ite_eq_right hg] at ha ⊢; exact zi_insertSlotWrap_mono ha hi
  have hLoc : ∀ {es cap len tm : BitVec 64} {qi tl : BitVec 32} {ver up ug : BitVec 64}
      {sl : List LkEnvSlot} {R : Mem 64 → Prop} {nm h0 : BitVec 64} {mx : Mem 64},
      lkEnvInsertAfterLocalSpec rt env ci nm h0 0#32 es cap len tm qi tl ver up ug sl R mx Q1 →
      lkEnvInsertAfterLocalSpec rt env ci nm h0 0#32 es cap len tm qi tl ver up ug sl R mx Q2 := by
    intro es cap len tm qi tl ver up ug sl R nm h0 mx ha
    dsimp only [lkEnvInsertAfterLocalSpec] at ha ⊢
    by_cases hu : (0#32 : BitVec 32) = 0#32 ∧ up ≠ 0#64
    · rw [ite_eq_left hu] at ha ⊢
      exact lkUpEnvFindSpec_mono _ _ _ _ _ _ ha fun ⟨ur, ⟨⟩⟩ m1 h1 => by
        dsimp only at h1 ⊢; by_cases hne : ur ≠ 0#64
        · rw [ite_eq_left hne] at h1 ⊢; exact hi _ _ h1
        · rw [ite_eq_right hne] at h1 ⊢; exact hAfter h1
    · rw [ite_eq_right hu] at ha ⊢; exact hAfter ha
  dsimp only [lkEnvInsertCoreSpec] at h ⊢
  by_cases hci : ci = 0#64 ∨ isTaggedScalar ci = true
  · rw [ite_eq_left hci] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hci] at h ⊢
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at h ⊢
  have hns : ¬ isTaggedScalar ci = true := fun hs => hci (Or.inr hs)
  rw [ite_eq_right hns] at h ⊢
  rcases h with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk7] at hbr0 ⊢; exact hi _ _ hbr0
  rw [ite_eq_right hk7] at hbr0 ⊢
  rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
  refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hnm : nm = 0#64
  · rw [ite_eq_left hnm] at hbr1 ⊢; exact hi _ _ hbr1
  rw [ite_eq_right hnm] at hbr1 ⊢
  rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hqnm, hm, hbr2⟩
  refine ⟨qnm, es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hqnm, hm, ?_⟩
  by_cases hce : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hce] at hbr2 ⊢
    rcases hbr2 with ⟨kns, h1, h2, h3, h4, hpr⟩
    refine ⟨kns, h1, h2, h3, h4, ?_⟩
    cases hfs : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | none => rw [hfs] at hpr; exact hLoc hpr
    | some j =>
      rw [hfs] at hpr; dsimp only at hpr ⊢; rw [ite_eq_left rfl] at hpr ⊢; exact hi _ _ hpr
  · rw [ite_eq_right hce] at hbr2 ⊢; exact hLoc hbr2

private theorem zi_envAddConst0_mono : SpecMono sfEnvAddConst0Spec := by
  rintro ⟨rt, pool, env, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨h1, h2, h3, h4⟩ hi
  exact ⟨h1, h2, h3, zi_envInsertCore0_mono h4 hi⟩

private theorem zi_quotCheckFresh0_mono : SpecMono sfQuotCheckFresh0Spec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [sfQuotCheckFresh0Spec, sfEnvContains0Spec, sfEnvFindRaw0Spec, lkCps] at h ⊢
  rcases h with ⟨hup, hF⟩
  refine ⟨hup, lkEnvFindRawSpec_mono hF fun ⟨ci, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hc : (if ci ≠ 0#64 then (1#32 : BitVec 32) else 0#32) ≠ 0#32
  · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

private theorem zi_quotAddConstExp0_step {rt pool envPtr ciPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {ci : LkConstInfo} {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hCi : LiveCInfoIn H ciPtr ci) (hFresh : lkenv.find? ci.name = none)
    (hSpec : lkQuotAddConstExpSpec sfEnvAddConst0Spec (rt, pool, envPtr, ciPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkQuotAddConstExpSpec sfEnvAddConst0Spec (rt, pool, envPtr, ciPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → ∃ H' lkenv', LkHeapLeInc H H' ∧
          (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv' false H' m' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotAddConstExpSpec, lkCps, sfEnvAddConst0Spec, sfEnvInsertCore0Spec] at hSpec ⊢
  rcases hSpec with ⟨hrt, henv, hup, hIns⟩
  let Γ0 := lkFullLayer3Base sfRealC0AddDeclCoreExtEnvGen
    (fun _ => fun _ _ _ _ _ _ _ => False) RoState.empty
  have hEnt : lkQuotAddConstExpSpec (cSpec Γ0 "lk_env_add_const" t4 [i32])
      (rt, pool, envPtr, ciPtr, ()) m Q (fun _ _ _ _ => False) :=
    ⟨_, lkFullLayer3Base_enter_add_const hIns, fun _ _ hx => hx⟩
  have hStep := univEnvAt_quotAddConstExp_step hEnv hCi hFresh hEnt
  rcases hStep with ⟨Q0, hCore0, hQ0⟩
  obtain ⟨Q1, hIns1, hQ1⟩ := lkFullLayer3Base_unwrap_add_const hCore0
  exact ⟨hrt, henv, hup, zi_envInsertCore0_mono hIns1 fun r m' hr => hQ0 r m' (hQ1 r m' hr)⟩

private theorem zi_quotCheckFresh0_step {rt pool envPtr nmPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {nmVal : LkName} {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hNm : LiveNameIn H nmPtr nmVal)
    (hSpec : sfQuotCheckFresh0Spec (rt, pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfQuotCheckFresh0Spec (rt, pool, envPtr, nmPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true → m' = m ∧ lkenv.contains nmVal = false))
      (fun _ _ _ _ => False) := by
  dsimp only [sfQuotCheckFresh0Spec, sfEnvContains0Spec, sfEnvFindRaw0Spec, lkCps] at hSpec ⊢
  rcases hSpec with ⟨hup, hF⟩
  have hStep := univEnvAt_quotCheckFresh_step hEnv hNm
    (lkQuotCheckFreshSpec_err_ne0 (rt := rt) (pool := pool) (env := envPtr) (nm := nmPtr) hF)
  dsimp only [lkQuotCheckFreshSpec, lkEnvContainsSpec, lkCps] at hStep
  refine ⟨hup, lkEnvFindRawSpec_mono hStep fun ⟨ci, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hc : (if ci ≠ 0#64 then (1#32 : BitVec 32) else 0#32) ≠ 0#32
  · rw [ite_eq_left hc] at h1 ⊢; exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · rw [ite_eq_right hc] at h1 ⊢; exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem zi_decList_real_nonLast (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} :
    ∀ {os : List (BitVec 64)} {H : LkHeapMap} {m : Mem 64} {Q : Post []},
      os.Nodup →
      (∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) →
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m →
      sfDecListReal rt os Q m →
      sfDecListReal rt os
        (fun () m' => Q () m' ∧ ∃ H', (H ⊆_heap H') ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m') m
  | [], H, m, Q, _, _, hEnv, hDec => ⟨hDec, H, LkHeapLeOn.refl _ H, hEnv⟩
  | x :: xs, H, m, Q, hndO, hall, hEnv, hDec => by
    have hnd' := List.nodup_cons.mp hndO
    obtain ⟨eo, heo, hnl⟩ := hall x List.mem_cons_self
    have hCoreTriv : lkDecCoreSpec (rt, x, ()) m (fun _ _ => True) (fun _ _ _ _ => False) := by
      have hInv := univEnvAt_to_liveHeapInv hEnv
      obtain ⟨F0, hSep0⟩ := lkLiveHeapInv_obj_sep hInv heo
      have hwf := lkLiveHeapInv_wf hInv x eo heo
      refine Or.inr ?_
      dsimp only [lkDecNonFreeSpec]
      rw [ite_eq_right (by rintro (rfl | hsc); exact hwf.1 rfl; rw [hwf.2] at hsc; cases hsc)]
      exact ⟨eo.hdr, _, hnl, by dsimp only [LkHeapObj.atPtr] at hSep0; fperm hSep0,
        fun _ _ => trivial⟩
    have hStepCore := univEnvAt_dec_nonLastRef_step heo hnl hEnv hCoreTriv
    have hReal1 := lkDecCoreSpec_le_sfDecReal hnd _ _ _ _ hStepCore
    have hReal0 : sfDecRealSpec (rt, x, ()) m (fun _ m' => sfDecListReal rt xs Q m')
        (fun _ _ _ _ => False) := zi_lkCps_to_spec hDec
    have hConj := sfDecRealSpec_conj hReal0 hReal1
    refine zi_spec_to_lkCps (sfDecRealSpec_mono _ _ _ _ (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) hConj fun _ m1 ⟨h1, _, hLe1, hEnv1⟩ => ?_)
    have hall1 : ∀ y ∈ xs,
        ∃ ey, (H.decSharedAt x) y = some ey ∧ lkRcIsLastRef ey.hdr.rc = false := by
      intro y hy
      have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
      obtain ⟨ey, hey, hnly⟩ := hall y (List.mem_cons_of_mem _ hy)
      exact ⟨ey, by unfold LkHeapMap.decSharedAt; rw [heo]; simp [LkHeapMap.insert, hne, hey], hnly⟩
    exact sfDecListReal_mono rt xs (zi_decList_real_nonLast hnd hnd'.2 hall1 hEnv1 h1)
      fun _ ⟨hq, H', hLe2, hEnv'⟩ => ⟨hq, H', hLe1.trans hLe2, hEnv'⟩

private theorem zi_quotRbUnwind0_real_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {os : List (BitVec 64)} {H : LkHeapMap}
    {m : Mem 64} {Q : Post []}
    (hndO : os.Nodup)
    (hall : ∀ x ∈ os, ∃ eo, H x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m)
    (hRb : sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 os Q m) :
    sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 os
      (fun () m' => Q () m' ∧ ∃ H', (H ⊆_heap H') ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m') m := by
  dsimp only [sfQuotRbUnwindReal, lkCps, lkEnvEraseSpec] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  rw [ite_eq_left (Or.inr rfl)] at hRb ⊢
  exact zi_decList_real_nonLast hnd hndO hall hEnv hRb

private theorem lkQuotMkNameExpSpec_mono_q : SpecMono lkQuotMkNameExpSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hz : nm = 0#64
    · rw [ite_eq_left hz] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hz] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotCheckFreshSpec_mono_q : SpecMono lkQuotCheckFreshSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotMkLpsUVSpec_mono_q : SpecMono lkQuotMkLpsUVSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
    lkCps_mono lkListConsSpec_mono_q h1 fun ⟨tl, ⟨⟩⟩ m' h2 => by
      dsimp only at h2 ⊢; by_cases ht : tl = 0#64
      · rw [ite_eq_left ht] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right ht] at h2 ⊢
        exact lkCps_mono lkIncSpec_mono h2 fun _ _ h3 => lkCps_mono lkListConsSpec_mono_q h3 hi

private theorem lkQuotMkTypeSpec_mono_q : SpecMono lkQuotMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkLevelMkOneSpec_mono_q h fun ⟨one, ⟨⟩⟩ _ h1 => by
    dsimp only at h1 ⊢; by_cases h0 : one = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      refine lkCps_mono lkIncSpec_mono h1 fun _ _ h2 =>
        lkCps_mono lkLevelMkMaxRawSpec_mono_q h2 fun ⟨mx, ⟨⟩⟩ _ h3 => ?_
      dsimp only at h3 ⊢; by_cases hm : mx = 0#64
      · rw [ite_eq_left hm] at h3 ⊢; exact hi _ _ h3
      · rw [ite_eq_right hm] at h3 ⊢
        exact lkCps_mono lkExprMkSortSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkQuotMkRelTySpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkIncSpec_mono h6 fun _ _ h7 =>
                lkCps_mono lkExprMkSortSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkForallSpec_mono_q h8 hi

private theorem lkQuotMkMkTypeSpec_mono_q : SpecMono lkQuotMkMkTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkRelTySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkIncSpec_mono h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkSortSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 hi

private theorem lkQuotMkLiftTypeSpec_mono_q : SpecMono lkQuotMkLiftTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkQuotMkConst1Spec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkApp2Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkLiftSanitySpec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkQuotMkForallSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkIncSpec_mono h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkSortSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkForallSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkQuotMkRelTySpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkIncSpec_mono h17 fun _ _ h18 =>
                                      lkCps_mono lkExprMkSortSpec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkQuotMkForallSpec_mono_q h19 hi

private theorem lkQuotMkIndTypeSpec_mono_q : SpecMono lkQuotMkIndTypeSpec :=
  fun _ _ _ _ _ _ h hi => lkCps_mono lkExprMkBVarSpec_mono_q h fun _ _ h1 =>
    lkCps_mono lkExprMkBVarSpec_mono_q h1 fun _ _ h2 =>
      lkCps_mono lkQuotMkAppSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkConst1Spec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
            lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 =>
              lkCps_mono lkQuotMkApp2Spec_mono_q h6 fun _ _ h7 =>
                lkCps_mono lkQuotMkForallSpec_mono_q h7 fun _ _ h8 =>
                  lkCps_mono lkQuotMkConst1Spec_mono_q h8 fun _ _ h9 =>
                    lkCps_mono lkExprMkBVarSpec_mono_q h9 fun _ _ h10 =>
                      lkCps_mono lkExprMkBVarSpec_mono_q h10 fun _ _ h11 =>
                        lkCps_mono lkExprMkBVarSpec_mono_q h11 fun _ _ h12 =>
                          lkCps_mono lkQuotMkApp3Spec_mono_q h12 fun _ _ h13 =>
                            lkCps_mono lkExprMkBVarSpec_mono_q h13 fun _ _ h14 =>
                              lkCps_mono lkQuotMkAppSpec_mono_q h14 fun _ _ h15 =>
                                lkCps_mono lkExprMkBVarSpec_mono_q h15 fun _ _ h16 =>
                                  lkCps_mono lkQuotMkForallSpec_mono_q h16 fun _ _ h17 =>
                                    lkCps_mono lkQuotMkForallSpec_mono_q h17 fun _ _ h18 =>
                                      lkCps_mono lkQuotMkConst1Spec_mono_q h18 fun _ _ h19 =>
                                        lkCps_mono lkExprMkBVarSpec_mono_q h19 fun _ _ h20 =>
                                          lkCps_mono lkExprMkBVarSpec_mono_q h20 fun _ _ h21 =>
                                            lkCps_mono lkQuotMkApp2Spec_mono_q h21 fun _ _ h22 =>
                                              lkCps_mono lkExprMkSortSpec_mono_q h22 fun _ _ h23 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h23 fun _ _ h24 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h24 fun _ _ h25 =>
    lkCps_mono lkQuotMkRelTySpec_mono_q h25 fun _ _ h26 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h26 fun _ _ h27 =>
    lkCps_mono lkIncSpec_mono h27 fun _ _ h28 =>
    lkCps_mono lkExprMkSortSpec_mono_q h28 fun _ _ h29 =>
    lkCps_mono lkQuotMkForallSpec_mono_q h29 hi

private theorem lkQuotMkCinfoExpSpec_mono_q : SpecMono lkQuotMkCinfoExpSpec := by
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCvalMkSpec, lkQuotValMkSpec,
    lkWrap1Spec, lkCps] at h ⊢
  by_cases ht : ty = 0#64
  · rw [ite_eq_left ht] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right ht] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
      lkCps_mono lkIncSpec_mono h1 fun _ _ h2 => by
        dsimp only [lkCps, lkCvalMkSpec] at h2 ⊢
        refine lkMkCtorSpecCore_mono h2 fun ⟨cv, ⟨⟩⟩ _ h3 => ?_
        dsimp only at h3 ⊢; by_cases hcv : cv = 0#64
        · rw [ite_eq_left hcv] at h3 ⊢; exact hi _ _ h3
        · rw [ite_eq_right hcv] at h3 ⊢
          refine lkMkCtorSpecCore_mono h3 fun ⟨qv, ⟨⟩⟩ _ h4 => ?_
          dsimp only at h4 ⊢; by_cases hqv : qv = 0#64
          · rw [ite_eq_left hqv] at h4 ⊢; exact hi _ _ h4
          · rw [ite_eq_right hqv] at h4 ⊢
            exact lkMkCtorSpecCore_mono h4 fun ⟨ci, ⟨⟩⟩ _ h5 => by
              dsimp only at h5 ⊢; by_cases hci : ci = 0#64
              · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
              · rw [ite_eq_right hci] at h5 ⊢; exact hi _ _ h5

private theorem lkQuotAddConstExpSpec_mono_q {S_add : Spec [i64, i64, i64, i64] [i32]}
    (hM : SpecMono S_add) : SpecMono (lkQuotAddConstExpSpec S_add) :=
  fun _ _ _ _ _ _ h hi => lkCps_mono hM h fun ⟨rc, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; exact hi _ _ h1

private theorem lkEnvMarkQuotInitSpec_mono_q : SpecMono lkEnvMarkQuotInitSpec :=
  fun _ _ _ _ _ _ ⟨o, v, R, hm, hk⟩ hi => ⟨o, v, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩


private theorem quot_str_name_eqs :
    LkName.str .anonymous (lkQuotPackedBytes (0x00040004746F7551#64 >>> 48).toNat
      (0x00040004746F7551#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Quot" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
      (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "mk" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
      (0x000400047466696C#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "lift" ∧
    LkName.str (lkStrName1 "Quot") (lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
      (0x0003000300646E69#64 &&& 0xFFFFFFFF#64)) = lkStrName2 "Quot" "ind" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0002000200007145#64 >>> 48).toNat
      (0x0002000200007145#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Eq" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000075#64 >>> 48).toNat
      (0x0001000100000075#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "u" ∧
    LkName.str .anonymous (lkQuotPackedBytes (0x0001000100000076#64 >>> 48).toNat
      (0x0001000100000076#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "v" := by
  unfold lkStrName2 lkStrName1
  exact ⟨congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl), congrArg _ (packed_bytes_toUTF8 _ _ rfl),
    congrArg _ (packed_bytes_toUTF8 _ _ rfl)⟩

private theorem quot_names_ne :
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "mk" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName1 "Quot" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "lift" ∧
    lkStrName2 "Quot" "mk" ≠ lkStrName2 "Quot" "ind" ∧
    lkStrName2 "Quot" "lift" ≠ lkStrName2 "Quot" "ind" := by
  have h1 : ∀ a b c : String, lkStrName1 c ≠ lkStrName2 a b := fun a b c he => by
    unfold lkStrName1 lkStrName2 at he; injection he with hp _; cases hp
  have hmk : "mk".toUTF8.toList =
      lkQuotPackedBytes (0x0002000200006B6D#64 >>> 48).toNat
        (0x0002000200006B6D#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0002000200006B6D#64 "mk" rfl).symm
  have hlift : "lift".toUTF8.toList =
      lkQuotPackedBytes (0x000400047466696C#64 >>> 48).toNat
        (0x000400047466696C#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x000400047466696C#64 "lift" rfl).symm
  have hind : "ind".toUTF8.toList =
      lkQuotPackedBytes (0x0003000300646E69#64 >>> 48).toNat
        (0x0003000300646E69#64 &&& 0xFFFFFFFF#64) :=
    (packed_bytes_toUTF8 0x0003000300646E69#64 "ind" rfl).symm
  refine ⟨h1 _ _ _, h1 _ _ _, h1 _ _ _, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hlift] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hmk, hind] at hs
    exact absurd hs (by decide)
  · unfold lkStrName2 at he; injection he with _ hs; rw [hlift, hind] at hs
    exact absurd hs (by decide)


private theorem zi_envAddQuot_phase2 (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI nmEq nmU nmV lvlU lvlV lpsU lpsUV : BitVec 64}
    {H14 : LkHeapMap} {m14 : Mem 64} {Q : Post [.bool, i32]} {Qpost : Post [.bool, i32]}
    (hLeB_14 : LkHeapLeOn (HeapReach HBase Roots) HBase H14)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd14 : ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)).Nodup)
    (hIn14 : ∀ x ∈ ([lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ] :
      List (BitVec 64)), ∃ o, H14 x = some o)
    (hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hLvU14 : LiveLevelIn H14 lvlU (.param (lkStrName1 "u")))
    (hLvV14 : LiveLevelIn H14 lvlV (.param (lkStrName1 "v")))
    (hLpsU14 : LiveLpsIn H14 lpsU [lkStrName1 "u"])
    (hLpsUV14 : LiveLpsIn H14 lpsUV [lkStrName1 "u", lkStrName1 "v"])
    (hNmQ14 : LiveNameIn H14 nmQ (lkStrName1 "Quot"))
    (hNmMk14 : LiveNameIn H14 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL14 : LiveNameIn H14 nmL (lkStrName2 "Quot" "lift"))
    (hNmI14 : LiveNameIn H14 nmI (lkStrName2 "Quot" "ind"))
    (hNmEq14 : LiveNameIn H14 nmEq (lkStrName1 "Eq"))
    (hE14 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H14 m14)
    (hErrQ : ∀ e mx, e ≠ 0#32 → Q (false, e, ()) mx → Qpost (false, e, ()) mx)
    (hOkQ : ∀ lkenv' mx,
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta false mx envPtr lkenv' →
      lkEnvAddQuotPure lkenv = .ok lkenv' →
      Q (true, 0#32, ()) mx → Qpost (true, 0#32, ()) mx)
    (h18 :
      let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        sfDecListReal rt os (fun () m'' => Q (false, e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (sfEnvAddConst0Spec)
      lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (true, 0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m14) :
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      sfDecListReal rt os (fun () m'' => Qpost (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (false, e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (sfEnvAddConst0Spec)
    lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m14 := by
  dsimp only

  let pre11 : List (BitVec 64) := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  have hDecErr : ∀ os e mx, e ≠ 0#32 → sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun _ _ _ he h =>
    sfDecListReal_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hRbErr : ∀ n2 n1 n0 os e mx, e ≠ 0#32 →
      sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m' => Q (false, e, ()) m') mx →
      sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m' => Qpost (false, e, ()) m') mx :=
    fun _ _ _ _ _ _ he h => sfQuotRbUnwindReal_mono h fun _ hq => hErrQ _ _ he hq
  have hStepCinfo : ∀ {H : LkHeapMap} {nm lps ty : BitVec 64} {kind : BitVec 32}
      {nmVal : LkName} {lpsVal : List LkName} {tyVal : LkExpr} {kindVal : LkQuotKind}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      kind.toNat ≤ 3 →
      (kind.setWidth 8).toNat.toUInt8 = kindVal.toU8.toNat.toUInt8 →
      (ty ≠ 0#64 → ∃ H1, LkHeapLeInc H H1 ∧ LiveNameIn H1 nm nmVal ∧
        LiveLpsIn H1 lps lpsVal ∧ LiveExprIn H1 ty tyVal ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H1 mx) →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ ci m' H', ci ≠ 0#64 → H ci = none → LkHeapLeInc H H' →
        (∀ eo, H' nm = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        (∀ eo, H' lps = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        LiveCInfoIn H' ci (.quotInfo ⟨⟨nmVal, lpsVal, tyVal⟩, kindVal⟩) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk ci m' →
          kOk' ci m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) kErr' kOk' mx := by
    intro H nm lps ty kind nmVal lpsVal tyVal kindVal mx kErr kOk kErr' kOk'
      hkLe hkEq hTyPre hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono lkQuotMkCinfoExpSpec_mono_q
      (univEnvAt_quotMkCinfoExp_step hkLe hkEq hTyPre (lkQuotMkCinfoExpSpec_err_ne0 hS)) ?_
    rintro ⟨ok, ci, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', hNone, hLe, hNLn, hNLl, hCi, hE'⟩ := hres rfl
      exact hFK ci m' H' h0 hNone hLe hNLn hNLl hCi hE' hbr
  have hStepAdd : ∀ {lke : LkEnv} {H : LkHeapMap} {ciPtr : BitVec 64} {ci : LkConstInfo}
      {mx : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lke false H mx → LiveCInfoIn H ciPtr ci →
      lke.find? ci.name = none →
      lkExpVoidCps (lkQuotAddConstExpSpec sfEnvAddConst0Spec)
        (rt, pool, envPtr, ciPtr, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ m' H' lke', LkHeapLeInc H H' →
        (∀ eo, H' ciPtr = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lke' false H' m' →
          lke.addConst ci = some lke' →
        kOk m' → kOk' m') →
      lkExpVoidCps (lkQuotAddConstExpSpec sfEnvAddConst0Spec)
        (rt, pool, envPtr, ciPtr, ()) kErr' kOk' mx := by
    intro lke H ciPtr ci mx kErr kOk kErr' kOk' hE hCi hFr hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono (lkQuotAddConstExpSpec_mono_q zi_envAddConst0_mono)
      (zi_quotAddConstExp0_step hE hCi hFr
        (lkQuotAddConstExpSpec_err_ne0 zi_envAddConst0_mono hS)) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨⟨hbr, hne⟩, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨H', lke', hLe, hNL, hE', hAdd⟩ := hres rfl
      exact hFK m' H' lke' hLe hNL hE' hAdd hbr
  have hCinfoOnZero : ∀ {nm lps : BitVec 64} {kind : BitVec 32} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nm, lps, 0#64, kind, ()) kErr' kOk' mx := by
    intro nm lps kind mx kErr kOk kErr' kOk' hS hFE
    dsimp only [lkExpValCps, lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCps] at hS ⊢
    rw [ite_eq_left rfl, ite_eq_left rfl] at hS ⊢
    rw [ite_eq_left rfl] at hS ⊢; exact hFE 15#32 mx (by decide) hS
  refine lkCps_mono lkQuotMkTypeSpec_mono_q (univEnvAt_quotMkType_step hE14 hLvU14 h18) ?_
  rintro ⟨tQ, ⟨⟩⟩ m15a ⟨h19a, hResQ⟩
  by_cases htQ0 : tQ = 0#64
  · subst htQ0; exact hCinfoOnZero h19a (hDecErr _)
  obtain ⟨H15a, hLe14_15a, hNL_lvU_15a, hLtQ, hE15a⟩ := hResQ htQ0
  refine hStepCinfo (H := H15a) (kindVal := .type) (by decide) (by decide)
    (fun _ => ⟨H15a, LkHeapLeInc.refl H15a, liveNameIn_mono hLe14_15a.1 hNmQ14,
      liveLpsIn_mono hLe14_15a.1 hLpsU14, hLtQ, hE15a⟩)
    h19a (hDecErr _) fun ciQ m15 H15 _ hN_ciQ_a hLe15a _ hNL_lpsU hCiQ15 hE15 h19 => ?_
  have hLe15 : LkHeapLeInc H14 H15 := hLe14_15a.trans hLe15a
  have hN_ciQ : H14 ciQ = none := h0_none_of_fresh hLe14_15a.1 hN_ciQ_a
  have hNd15 : (ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn14 ciQ hm; (by rw [hN_ciQ] at ho; cases ho), hNd14⟩
  have hIn15 : ∀ x ∈ (ciQ :: pre11), ∃ o, H15 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiQ15 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn14 x hx; obtain ⟨o', ho', _⟩ := hLe15.1 x o trivial ho
      exact ⟨o', ho'⟩
  refine lkCps_mono lkQuotMkMkTypeSpec_mono_q
    (univEnvAt_quotMkMkType_step hE15 (liveNameIn_mono hLe15.1 hNmQ14)
      (liveLevelIn_mono hLe15.1 hLvU14) h19) ?_
  rintro ⟨tMk, ⟨⟩⟩ m16a ⟨h20a, hResMk⟩
  by_cases htMk0 : tMk = 0#64
  · subst htMk0; exact hCinfoOnZero h20a (hDecErr _)
  obtain ⟨H16a, hLe15_16a, hLtMk, hE16a⟩ := hResMk htMk0
  refine hStepCinfo (H := H15) (kindVal := .ctor) (by decide) (by decide)
    (fun _ => ⟨H16a, hLe15_16a, liveNameIn_mono (hLe15.1.trans hLe15_16a.1) hNmMk14,
      liveLpsIn_mono (hLe15.1.trans hLe15_16a.1) hLpsU14, hLtMk, hE16a⟩)
    h20a (hDecErr _) fun ciMk m16 H16 _ hN_ciMk hLe16 hNL_nmMk _ hCiMk16 hE16 h20 => ?_
  have hNd16 : (ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn15 ciMk hm; (by rw [hN_ciMk] at ho; cases ho), hNd15⟩
  have hIn16 : ∀ x ∈ (ciMk :: ciQ :: pre11), ∃ o, H16 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiMk16 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn15 x hx; obtain ⟨o', ho', _⟩ := hLe16.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_16 : LkHeapLeInc H14 H16 := hLe15.trans hLe16
  refine lkCps_mono lkQuotMkLiftTypeSpec_mono_q
    (univEnvAt_quotMkLiftType_step hE16 (liveNameIn_mono hLe14_16.1 hNmEq14)
      (liveNameIn_mono hLe14_16.1 hNmQ14) (liveLevelIn_mono hLe14_16.1 hLvU14)
      (liveLevelIn_mono hLe14_16.1 hLvV14) h20) ?_
  rintro ⟨tL, ⟨⟩⟩ m17a ⟨h21a, hResL⟩
  by_cases htL0 : tL = 0#64
  · subst htL0; exact hCinfoOnZero h21a (hDecErr _)
  obtain ⟨H17a, hLe16_17a, hNL_eq_17a, hNL_lvV_17a, hLtL, hE17a⟩ := hResL htL0
  refine hStepCinfo (H := H17a) (kindVal := .lift) (by decide) (by decide)
    (fun _ => ⟨H17a, LkHeapLeInc.refl H17a,
      liveNameIn_mono (hLe14_16.1.trans hLe16_17a.1) hNmL14,
      liveLpsIn_mono (hLe14_16.1.trans hLe16_17a.1) hLpsUV14, hLtL, hE17a⟩)
    h21a (hDecErr _) fun ciL m17 H17 _ hN_ciL_a hLe17a hNL_nmL hNL_lpsUV hCiL17 hE17 h21 => ?_
  have hLe17 : LkHeapLeInc H16 H17 := hLe16_17a.trans hLe17a
  have hN_ciL : H16 ciL = none := h0_none_of_fresh hLe16_17a.1 hN_ciL_a
  have hNd17 : (ciL :: ciMk :: ciQ :: pre11).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn16 ciL hm; (by rw [hN_ciL] at ho; cases ho), hNd16⟩
  have hIn17 : ∀ x ∈ (ciL :: ciMk :: ciQ :: pre11), ∃ o, H17 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiL17 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn16 x hx; obtain ⟨o', ho', _⟩ := hLe17.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe14_17 : LkHeapLeInc H14 H17 := hLe14_16.trans hLe17
  refine lkCps_mono lkQuotMkIndTypeSpec_mono_q
    (univEnvAt_quotMkIndType_step hE17 (liveNameIn_mono hLe14_17.1 hNmQ14)
      (liveNameIn_mono hLe14_17.1 hNmMk14) (liveLevelIn_mono hLe14_17.1 hLvU14) h21) ?_
  rintro ⟨tI, ⟨⟩⟩ m18a ⟨h22a, hResI⟩
  by_cases htI0 : tI = 0#64
  · subst htI0; exact hCinfoOnZero h22a (hDecErr _)
  obtain ⟨H18a, hLe17_18a, hLtI, hE18a⟩ := hResI htI0
  refine hStepCinfo (H := H17) (kindVal := .ind) (by decide) (by decide)
    (fun _ => ⟨H18a, hLe17_18a, liveNameIn_mono (hLe14_17.1.trans hLe17_18a.1) hNmI14,
      liveLpsIn_mono (hLe14_17.1.trans hLe17_18a.1) hLpsU14, hLtI, hE18a⟩)
    h22a (hDecErr _) fun ciI m18 H18 _ hN_ciI hLe18 hNL_nmI _ hCiI18 hE18 h22 => ?_
  let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
  have hNd18 : all15.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn17 ciI hm; (by rw [hN_ciI] at ho; cases ho), hNd17⟩
  have hIn18 : ∀ x ∈ all15, ∃ o, H18 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hCiI18 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn17 x hx; obtain ⟨o', ho', _⟩ := hLe18.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hFindNone : ∀ nm, lkenv.contains nm = false → lkenv.find? nm = none := fun nm hc => by
    unfold LkEnv.contains at hc; cases hf : lkenv.find? nm with
    | none => rfl | some _ => rw [hf] at hc; cases hc
  have hCiQ18 := liveCInfoIn_mono (hLe16.1.trans (hLe17.1.trans hLe18.1)) hCiQ15
  have hCiMk18 := liveCInfoIn_mono (hLe17.1.trans hLe18.1) hCiMk16
  have hCiL18 := liveCInfoIn_mono hLe18.1 hCiL17
  refine hStepAdd hE18 hCiQ18 (hFindNone _ hFrQ) h22 (hRbErr _ _ _ _)
    fun m19 H19 lke1 hLe19 hNL_ciQ hE19 hAdd1 h23 => ?_
  have hLke1Eq : lke1 = { lkenv with
      constants := (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd1
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd1
    simp only [hFrQ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd1
    exact hAdd1.symm
  have hFrMk1 : lke1.find? (lkStrName2 "Quot" "mk") = none := by
    rw [hLke1Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.1]
    exact hFindNone _ hFrMk
  refine hStepAdd hE19 (liveCInfoIn_mono hLe19.1 hCiMk18) hFrMk1 h23 (hRbErr _ _ _ _)
    fun m20 H20 lke2 hLe20 hNL_ciMk hE20 hAdd2 h24 => ?_
  have hLke2Eq : lke2 = { lkenv with
      constants := (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd2
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd2
    have hcMk1 : lke1.contains (lkStrName2 "Quot" "mk") = false := by
      unfold LkEnv.contains; rw [hFrMk1]; rfl
    simp only [hcMk1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd2
    rw [← hAdd2, hLke1Eq]; rfl
  have hFrL2 : lke2.find? (lkStrName2 "Quot" "lift") = none := by
    rw [hLke2Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.1,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.1]
    exact hFindNone _ hFrL
  refine hStepAdd hE20 (liveCInfoIn_mono (hLe19.1.trans hLe20.1) hCiL18) hFrL2 h24
    (hRbErr _ _ _ _) fun m21 H21 lke3 hLe21 hNL_ciL hE21 hAdd3 h25 => ?_
  have hLke3Eq : lke3 = { lkenv with
      constants := (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd3
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd3
    have hcL2 : lke2.contains (lkStrName2 "Quot" "lift") = false := by
      unfold LkEnv.contains; rw [hFrL2]; rfl
    simp only [hcL2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd3
    rw [← hAdd3, hLke2Eq]; rfl
  have hFrI3 : lke3.find? (lkStrName2 "Quot" "ind") = none := by
    rw [hLke3Eq]; unfold LkEnv.find?
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.2,
      beq_eq_false_iff_ne.mpr quot_names_ne.2.2.2.2.1, beq_eq_false_iff_ne.mpr quot_names_ne.2.2.1]
    exact hFindNone _ hFrI
  refine hStepAdd hE21 (liveCInfoIn_mono (hLe19.1.trans (hLe20.1.trans hLe21.1)) hCiI18)
    hFrI3 h25 (hRbErr _ _ _ _) fun m22 H22 lke4 hLe22 hNL_ciI hE22 hAdd4 h26 => ?_
  have hLke4Eq : lke4 = { lkenv with
      constants := (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
        (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
        (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
        (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants } := by
    unfold LkEnv.addConst at hAdd4
    dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hAdd4
    have hcI3 : lke3.contains (lkStrName2 "Quot" "ind") = false := by
      unfold LkEnv.contains; rw [hFrI3]; rfl
    simp only [hcI3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAdd4
    rw [← hAdd4, hLke3Eq]; rfl
  refine lkCps_mono lkEnvMarkQuotInitSpec_mono_q (univEnvAt_markQuotInit_step hE22 h26) ?_
  rintro ⟨⟩ m23 ⟨h27, hE23⟩
  let lkenvFinal := { lke4 with quotInit := true }
  have hPureOk : lkEnvAddQuotPure lkenv = .ok lkenvFinal := by
    unfold lkEnvAddQuotPure; simp [hqif, hChkPure, hFrQ, hFrMk, hFrL, hFrI, lkenvFinal, hLke4Eq]
  have hLe18_22 : LkHeapLeInc H18 H22 := hLe19.trans (hLe20.trans (hLe21.trans hLe22))
  have hLe17_22 : LkHeapLeInc H17 H22 := hLe18.trans hLe18_22
  have hLe16_22 : LkHeapLeInc H16 H22 := hLe17.trans hLe17_22
  have hLe15_22 : LkHeapLeInc H15 H22 := hLe16.trans hLe16_22
  have hLe14_22 : LkHeapLeInc H14 H22 := hLe15.trans hLe15_22
  have hLeB_22 : LkHeapLeOn (HeapReach HBase Roots) HBase H22 := hLeB_14.trans hLe14_22.1.to_on
  have hAll22 : ∀ x ∈ all15, ∃ eo, H22 x = some eo ∧ lkRcIsLastRef eo.hdr.rc = false := by
    have ofNL : ∀ {Ha : LkHeapMap} {p : BitVec 64}, LkHeapLeInc Ha H22 →
        (∃ o, Ha p = some o) → (∀ eo, Ha p = some eo → lkRcIsLastRef eo.hdr.rc = false) →
        ∃ eo, H22 p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false :=
      fun {Ha p} hle ⟨o, ho⟩ hnl => hle.2 p o ho (hnl o ho)
    intro x hx
    have hIn22 : ∀ y ∈ all15, ∃ o, H22 y = some o := fun y hy =>
      let ⟨o, ho⟩ := hIn18 y hy
      let ⟨o', ho', _⟩ := hLe18_22.1 y o trivial ho; ⟨o', ho'⟩
    simp only [all15, pre11, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · subst x; exact ofNL (LkHeapLeInc.refl H22) (hIn22 ciI (by simp [all15])) hNL_ciI
    · subst x; exact ofNL hLe22 (let ⟨o, ho⟩ := hIn18 ciL (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans (hLe20.trans hLe21)).1 ciL o trivial ho
        ⟨o', ho'⟩) hNL_ciL
    · subst x; exact ofNL (hLe21.trans hLe22) (let ⟨o, ho⟩ := hIn18 ciMk (by simp [all15])
        let ⟨o', ho', _⟩ := (hLe19.trans hLe20).1 ciMk o trivial ho; ⟨o', ho'⟩) hNL_ciMk
    · subst x; exact ofNL (hLe20.trans (hLe21.trans hLe22))
        (let ⟨o, ho⟩ := hIn18 ciQ (by simp [all15])
         let ⟨o', ho', _⟩ := hLe19.1 ciQ o trivial ho; ⟨o', ho'⟩) hNL_ciQ
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 lpsUV (by simp [pre11]); ⟨o, ho⟩)
        hNL_lpsUV
    · subst x; exact ofNL hLe15_22 (let ⟨o, ho⟩ := hIn15 lpsU (by simp [pre11]); ⟨o, ho⟩) hNL_lpsU
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 lvlV (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1 lvlV o trivial ho; ⟨o', ho'⟩) hNL_lvV_17a
    · subst x; exact ofNL (hLe15a.trans hLe15_22)
        (let ⟨o, ho⟩ := hIn14 lvlU (by simp)
         let ⟨o', ho', _⟩ := hLe14_15a.1 lvlU o trivial ho; ⟨o', ho'⟩) hNL_lvU_15a
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_V14; hLe14_22.2 nmV o ho hnl
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_U14; hLe14_22.2 nmU o ho hnl
    · subst x; exact ofNL (hLe17a.trans hLe17_22)
        (let ⟨o, ho⟩ := hIn16 nmEq (by simp [pre11])
         let ⟨o', ho', _⟩ := hLe16_17a.1 nmEq o trivial ho; ⟨o', ho'⟩) hNL_eq_17a
    · subst x; exact ofNL hLe18_22 (let ⟨o, ho⟩ := hIn18 nmI (by simp [all15, pre11]); ⟨o, ho⟩)
        hNL_nmI
    · subst x; exact ofNL hLe17_22 (let ⟨o, ho⟩ := hIn17 nmL (by simp [pre11]); ⟨o, ho⟩) hNL_nmL
    · subst x; exact ofNL hLe16_22 (let ⟨o, ho⟩ := hIn16 nmMk (by simp [pre11]); ⟨o, ho⟩) hNL_nmMk
    · subst x; exact let ⟨o, ho, hnl⟩ := hNL_Q14; hLe14_22.2 nmQ o ho hnl
  have hFinish : ∀ mx, UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenvFinal false H22 mx →
      sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
        (fun () m' => Q (true, 0#32, ()) m') mx →
      sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
        (fun () m' => Qpost (true, 0#32, ()) m') mx := by
    intro mx hEmx hRb
    refine sfQuotRbUnwindReal_mono (zi_quotRbUnwind0_real_step hnd hNd18 hAll22 hEmx hRb)
      fun m' ⟨hq, H_end, hLeEnd, hE_end⟩ =>
        let ⟨_, eb, pd, F', es, cap, len, tm, ver, ug, qi, tl, sl, hOwn, hSep, _⟩ := hE_end
        hOkQ lkenvFinal m' ⟨H_end, eb, pd, F', es, cap, len, tm, ver, ug, qi, tl, sl,
          hLeB_22.trans hLeEnd.to_on, hOwn, hSep, fun h => Bool.noConfusion h⟩ hPureOk hq
  refine lkEnvIsEntryCleanSpec_mono _ _ _ _ _ _ (univEnvAt_isEntryClean_step h27) ?_
  rintro ⟨ec, ⟨⟩⟩ m24 ⟨h28, rfl⟩; dsimp only at h28 ⊢
  by_cases hec : ec ≠ 0#32
  · rw [ite_eq_left hec] at h28 ⊢
    refine lkEnvMarkQuotClean4Spec_mono _ _ _ _ _ _ (univEnvAt_markQuotClean4_step hE23 h28) ?_
    rintro ⟨⟩ m25 ⟨h29, hE25⟩; exact hFinish m25 hE25 h29
  · rw [ite_eq_right hec] at h28 ⊢; exact hFinish m24 hE23 h28


private theorem zi_envAddQuot_phase1b (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 →
      Prop} {lkenv : LkEnv}
    {nmQ nmMk nmL nmI : BitVec 64} {H4 : LkHeapMap} {m4 : Mem 64}
    {Q Qpost : Post [.bool, i32]}
    (hLeB_4 : LkHeapLeOn (HeapReach HBase Roots) HBase H4)
    (hqif : lkenv.quotInit = false) (hChkPure : lkQuotCheckEqTypePure lkenv = true)
    (hFrQ : lkenv.contains (lkStrName1 "Quot") = false)
    (hFrMk : lkenv.contains (lkStrName2 "Quot" "mk") = false)
    (hFrL : lkenv.contains (lkStrName2 "Quot" "lift") = false)
    (hFrI : lkenv.contains (lkStrName2 "Quot" "ind") = false)
    (hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup)
    (hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o)
    (hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false)
    (hNmQ4 : LiveNameIn H4 nmQ (lkStrName1 "Quot"))
    (hNmMk4 : LiveNameIn H4 nmMk (lkStrName2 "Quot" "mk"))
    (hNmL4 : LiveNameIn H4 nmL (lkStrName2 "Quot" "lift"))
    (hNmI4 : LiveNameIn H4 nmI (lkStrName2 "Quot" "ind"))
    (hE4 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H4 m4)
    (hErrQ : ∀ e mx, e ≠ 0#32 → Q (false, e, ()) mx → Qpost (false, e, ()) mx)
    (hOkQ : ∀ lkenv' mx,
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame KeepMeta false mx envPtr lkenv' →
      lkEnvAddQuotPure lkenv = .ok lkenv' →
      Q (true, 0#32, ()) mx → Qpost (true, 0#32, ()) mx)
    (h8 :
      let nms4 := [nmI, nmL, nmMk, nmQ]
      let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
        sfDecListReal rt os (fun () m'' => Q (false, e, ()) m'') m'
      let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
          (m' : Mem 64) : Prop :=
        sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
      let addS := lkQuotAddConstExpSpec
        (sfEnvAddConst0Spec)
      (lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0002000200007145#64, ())
        (decErr nms4) fun nmEq =>
      lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000075#64, ())
        (decErr (nmEq :: nms4)) fun nmU =>
      lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000076#64, ())
        (decErr (nmU :: nmEq :: nms4)) fun nmV =>
      let nms7 := nmV :: nmU :: nmEq :: nms4
      lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
      if lvlU = 0#64 then decErr nms7 15#32 m14
      else lkCps lkIncSpec (nmV, ()) (fun () =>
      lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
      if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
      else lkCps lkIncSpec (nmU, ()) (fun () =>
      lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
      if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
      else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
      let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
      if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
      else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
      lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
        (decErr (ciQ :: pre11)) fun ciMk =>
      lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
        (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
      lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
      lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
        (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
      let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
      lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
      (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
      (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
        lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
          let kEnd := sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
            (fun () m' => Q (true, 0#32, ()) m')
          if ec ≠ 0#32 then
            lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
              (fun () => kEnd) mC
          else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4) :
    let nms4 := [nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      sfDecListReal rt os (fun () m'' => Qpost (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32)
        (m' : Mem 64) : Prop :=
      sfQuotRbUnwindReal rt pool envPtr n2 n1 n0 os (fun () m'' => Qpost (false, e, ()) m'') m'
    let addS := lkQuotAddConstExpSpec
      (sfEnvAddConst0Spec)
    (lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0002000200007145#64, ()) (decErr nms4)
      fun nmEq =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps sfQuotMkNameExpRealSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkLevelMkParamSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkListConsSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps addS (rt, pool, envPtr, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps addS (rt, pool, envPtr, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envPtr, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envPtr, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := sfQuotRbUnwindReal rt pool envPtr 0#64 0#64 0#64 all15
          (fun () m' => Qpost (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envPtr, nmQ, nmMk, nmL, nmI, ())
            (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))) m4 := by
  dsimp only
  have hDecErr : ∀ os e mx, e ≠ 0#32 → sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun _ _ _ he h =>
    sfDecListReal_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps sfQuotMkNameExpRealSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk nm m' →
          kOk' nm m') →
      lkExpValCps sfQuotMkNameExpRealSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono sfQuotMkNameExpRealSpec_mono
      (univEnvAt_quotMkNameExp_real_step hbl hE hP hS) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨hbr, hne, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE'⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  refine hStepNm (by decide) hE4 (preNm := .anonymous) rfl h8 (hDecErr _)
    fun nmEq m5 H5 _ hN_Eq hLe5 _ hNmEq5 hE5 h9 => ?_
  rw [quot_str_name_eqs.2.2.2.2.1] at hNmEq5
  have hNd5 : (nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn4 nmEq hm; (by rw [hN_Eq] at ho; cases ho), hNd4⟩
  have hIn5 : ∀ x ∈ (nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H5 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmEq5
        (by rcases hNmEq5 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn4 x hx; obtain ⟨o', ho', _⟩ := hLe5.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE5 (preNm := .anonymous) rfl h9 (hDecErr _)
    fun nmU m6 H6 _ hN_U hLe6 _ hNmU6 hE6 h10 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.1] at hNmU6
  have hNd6 : (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]).Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn5 nmU hm; (by rw [hN_U] at ho; cases ho), hNd5⟩
  have hIn6 : ∀ x ∈ (nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]), ∃ o, H6 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmU6
        (by rcases hNmU6 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn5 x hx; obtain ⟨o', ho', _⟩ := hLe6.1 x o trivial ho; exact ⟨o', ho'⟩
  refine hStepNm (by decide) hE6 (preNm := .anonymous) rfl h10 (hDecErr _)
    fun nmV m7 H7 _ hN_V hLe7 _ hNmV7 hE7 h11 => ?_
  rw [quot_str_name_eqs.2.2.2.2.2.2] at hNmV7
  let nms7 := nmV :: nmU :: nmEq :: [nmI, nmL, nmMk, nmQ]
  have hNd7 : nms7.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn6 nmV hm; (by rw [hN_V] at ho; cases ho), hNd6⟩
  have hIn7 : ∀ x ∈ nms7, ∃ o, H7 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact (liveNameIn_heap_of_nonSc_q hNmV7
        (by rcases hNmV7 with ⟨_, _, ⟨_, h, _⟩, _, _⟩; exact h)).2
    · obtain ⟨o, ho⟩ := hIn6 x hx; obtain ⟨o', ho', _⟩ := hLe7.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmU7 := liveNameIn_mono hLe7.1 hNmU6
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE7 (liveNameIn_in_heap_or_scalar_q hNmU7) h11) ?_
  rintro ⟨⟩ m8 ⟨h12, hLog8, hNL_U, hE8, _⟩
  let H8 := H7.incAtN nmU 1
  have hNmU8 := liveNameIn_mono hLog8.1.1 hNmU7
  have hU_nl8 : ∃ o, H8 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn7 nmU (by simp [nms7]); hNL_U o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE8 hNmU8 h12) ?_
  rintro ⟨lvlU, ⟨⟩⟩ m9 ⟨h13, hRes9⟩; dsimp only at h13 ⊢
  by_cases hlu0 : lvlU = 0#64
  · rw [ite_eq_left hlu0] at h13 ⊢; exact hDecErr _ _ _ (by decide) h13
  rw [ite_eq_right hlu0] at h13 ⊢
  obtain ⟨o_lu, hN_lu, _, hLog9, hLvU9, hE9, _⟩ := hRes9 hlu0
  let H9 := H8.insert lvlU o_lu
  have hLe79 : LkHeapLeInc H7 H9 := hLog8.1.trans hLog9.1
  have hNd9 : (lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn7 lvlU hm; obtain ⟨_, h8, _⟩ := hLog8.1.1 lvlU o trivial ho
    rw [hN_lu] at h8; cases h8), hNd7⟩
  have hIn9 : ∀ x ∈ (lvlU :: nms7), ∃ o, H9 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lu, by dsimp only [H9]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn7 x hx; obtain ⟨o', ho', _⟩ := hLe79.1 x o trivial ho; exact ⟨o', ho'⟩
  have hNmV9 := liveNameIn_mono hLe79.1 hNmV7
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE9 (liveNameIn_in_heap_or_scalar_q hNmV9) h13) ?_
  rintro ⟨⟩ m10 ⟨h14, hLog10, hNL_V, hE10, _⟩
  let H10 := H9.incAtN nmV 1
  have hNmV10 := liveNameIn_mono hLog10.1.1 hNmV9
  have hV_nl10 : ∃ o, H10 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho⟩ := hIn9 nmV (by simp [nms7]); hNL_V o ho
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi =>
      ⟨nh, r, l, rm, R, hA, hm_, fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
        fun _ _ hq => hi _ _ hq, fun _ _ hp => hi _ _ (hK _ _ hp)⟩)
    (univEnvAt_levelMkParam_step hE10 hNmV10 h14) ?_
  rintro ⟨lvlV, ⟨⟩⟩ m11 ⟨h15, hRes11⟩; dsimp only at h15 ⊢
  by_cases hlv0 : lvlV = 0#64
  · rw [ite_eq_left hlv0] at h15 ⊢; exact hDecErr _ _ _ (by decide) h15
  rw [ite_eq_right hlv0] at h15 ⊢
  obtain ⟨o_lv, hN_lv, _, hLog11, hLvV11, hE11, _⟩ := hRes11 hlv0
  let H11 := H10.insert lvlV o_lv
  have hLe9_11 : LkHeapLeInc H9 H11 := hLog10.1.trans hLog11.1
  have hNd11 : (lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn9 lvlV hm; obtain ⟨_, h10_, _⟩ := hLog10.1.1 lvlV o trivial ho
    rw [hN_lv] at h10_; cases h10_), hNd9⟩
  have hIn11 : ∀ x ∈ (lvlV :: lvlU :: nms7), ∃ o, H11 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lv, by dsimp only [H11]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn9 x hx; obtain ⟨o', ho', _⟩ := hLe9_11.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU11 := liveNameIn_mono (hLog9.1.1.trans hLe9_11.1) hNmU8
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hE11 (liveNameIn_in_heap_or_scalar_q hNmU11) h15) ?_
  rintro ⟨⟩ m12 ⟨h16, hLog12, _, hE12, _⟩
  let H12 := H11.incAtN nmU 1
  have hNmU12 := liveNameIn_mono hLog12.1.1 hNmU11
  refine lkCps_mono lkListConsSpec_mono_q
    (univEnvAt_listCons_step (R_el := fun H' x p => LiveNameIn H' p x)
      (fun hle h => liveNameIn_mono hle h) hE12 hNmU12 (as := []) rfl h16) ?_
  rintro ⟨lpsU, ⟨⟩⟩ m13 ⟨h17, hRes13⟩; dsimp only at h17 ⊢
  by_cases hlpu0 : lpsU = 0#64
  · rw [ite_eq_left hlpu0] at h17 ⊢; exact hDecErr _ _ _ (by decide) h17
  rw [ite_eq_right hlpu0] at h17 ⊢
  obtain ⟨o_lpu, hN_lpu, _, hLog13, hLpsU13, hE13, _⟩ := hRes13 hlpu0
  let H13 := H12.insert lpsU o_lpu
  have hLe11_13 : LkHeapLeInc H11 H13 := hLog12.1.trans hLog13.1
  have hNd13 : (lpsU :: lvlV :: lvlU :: nms7).Nodup := List.nodup_cons.mpr ⟨fun hm => (by
    obtain ⟨o, ho⟩ := hIn11 lpsU hm; obtain ⟨_, h12_, _⟩ := hLog12.1.1 lpsU o trivial ho
    rw [hN_lpu] at h12_; cases h12_), hNd11⟩
  have hIn13 : ∀ x ∈ (lpsU :: lvlV :: lvlU :: nms7), ∃ o, H13 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o_lpu, by dsimp only [H13]; simp [LkHeapMap.insert]⟩
    · obtain ⟨o, ho⟩ := hIn11 x hx; obtain ⟨o', ho', _⟩ := hLe11_13.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hNmU13 := liveNameIn_mono hLog13.1.1 hNmU12
  have hNmV13 := liveNameIn_mono (hLog11.1.1.trans hLe11_13.1) hNmV10
  refine lkCps_mono lkQuotMkLpsUVSpec_mono_q (univEnvAt_quotMkLpsUV_step hE13 hNmU13 hNmV13 h17) ?_
  rintro ⟨lpsUV, ⟨⟩⟩ m14 ⟨h18, hRes14⟩; dsimp only at h18 ⊢
  let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
  by_cases hlpuv0 : lpsUV = 0#64
  · rw [ite_eq_left hlpuv0] at h18 ⊢; exact hDecErr _ _ _ (by decide) h18
  rw [ite_eq_right hlpuv0] at h18 ⊢
  obtain ⟨H14, hN_lpuv, hLe13_14, hLpsUV14, hE14⟩ := hRes14 hlpuv0
  have hN_lpuv' : H13 lpsUV = none := hN_lpuv
  have hNd14 : pre11.Nodup := List.nodup_cons.mpr
    ⟨fun hm => let ⟨o, ho⟩ := hIn13 lpsUV hm; (by rw [hN_lpuv'] at ho; cases ho), hNd13⟩
  have hIn14 : ∀ x ∈ pre11, ∃ o, H14 x = some o := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · rcases hLpsUV14 with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
      · exact ⟨o, ho⟩
      · cases hp
    · obtain ⟨o, ho⟩ := hIn13 x hx; obtain ⟨o', ho', _⟩ := hLe13_14.1 x o trivial ho
      exact ⟨o', ho'⟩
  have hLe4_14 : LkHeapLeInc H4 H14 :=
    hLe5.trans (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14)))))
  have hLe9_14 : LkHeapLeInc H9 H14 := hLe9_11.trans (hLe11_13.trans hLe13_14)
  have hLe11_14 : LkHeapLeInc H11 H14 := hLe11_13.trans hLe13_14
  have hLvU14 := liveLevelIn_mono hLe9_14.1 hLvU9
  have hLvV14 := liveLevelIn_mono hLe11_14.1 hLvV11
  have hLpsU14 := liveLpsIn_mono hLe13_14.1 hLpsU13
  have hNmQ14 := liveNameIn_mono hLe4_14.1 hNmQ4
  have hNmMk14 := liveNameIn_mono hLe4_14.1 hNmMk4
  have hNmL14 := liveNameIn_mono hLe4_14.1 hNmL4
  have hNmI14 := liveNameIn_mono hLe4_14.1 hNmI4
  have hNmEq14 := liveNameIn_mono
    (hLe6.trans (hLe7.trans (hLe79.trans (hLe9_11.trans (hLe11_13.trans hLe13_14))))).1 hNmEq5
  have hLeB_14 : LkHeapLeOn (HeapReach HBase Roots) HBase H14 := hLeB_4.trans hLe4_14.1.to_on
  have hNL_V14 : ∃ o, H14 nmV = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hV_nl10; (hLog11.1.trans hLe11_14).2 nmV o ho hnl
  have hNL_U14 : ∃ o, H14 nmU = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hU_nl8; (hLog9.1.trans hLe9_14).2 nmU o ho hnl
  have hNL_Q14 : ∃ o, H14 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
    let ⟨o, ho, hnl⟩ := hNL_Q4; hLe4_14.2 nmQ o ho hnl
  exact zi_envAddQuot_phase2 hnd hLeB_14 hqif hChkPure hFrQ hFrMk hFrL hFrI
    hNd14 hIn14 hNL_V14 hNL_U14 hNL_Q14 hLvU14 hLvV14 hLpsU14 hLpsUV14
    hNmQ14 hNmMk14 hNmL14 hNmI14 hNmEq14 hE14 hErrQ hOkQ h18



private theorem zi_envAddQuot0_gen (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    {Q Qpost : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hDen : sfOpsDenEnvFramedZone rt addrs opsPtr HBase Roots ExtFrame kept m envPtr lkenv)
    (hErrQ : ∀ e mx, e ≠ 0#32 → Q (false, e, ()) mx → Qpost (false, e, ()) mx)
    (hOkQ : ∀ lkenv' mx,
      sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) false mx envPtr lkenv' →
      lkEnvAddQuotPure lkenv = .ok lkenv' →
      Q (true, 0#32, ()) mx → Qpost (true, 0#32, ()) mx)
    (hSpec : sfLeanEnvAddQuotRealSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec
      lkExprEqvSpec sfEnvFindRtLocalSpec (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfLeanEnvAddQuotRealSpec sfEnvIsQuotInit0Spec sfQuotCheckFresh0Spec sfEnvAddConst0Spec
      lkExprEqvSpec sfEnvFindRtLocalSpec (rt, pool, envPtr, ()) m Qpost
      (fun _ _ _ _ => False) := by
  let KeepMeta := SfScratchOwned (sfScratchOwn rt) kept
  have hDecErr : ∀ os e mx, e ≠ 0#32 → sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun _ _ _ he h =>
    sfDecListReal_mono rt _ h fun _ hq => hErrQ _ _ he hq
  have hStepNm : ∀ {H : LkHeapMap} {pre spec : BitVec 64} {preNm : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : BitVec 64 → Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : BitVec 64 → Mem 64 → Prop},
      (spec >>> 48).toNat ≤ 4 →
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx →
      LiveNameIn H pre preNm →
      lkExpValCps sfQuotMkNameExpRealSpec (rt, pre, spec, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (∀ nm m' H', nm ≠ 0#64 → H nm = none → LkHeapLeInc H H' →
        (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) →
        LiveNameIn H' nm (.str preNm (lkQuotPackedBytes (spec >>> 48).toNat
          (spec &&& 0xFFFFFFFF#64))) →
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H' m' → kOk nm m' →
          kOk' nm m') →
      lkExpValCps sfQuotMkNameExpRealSpec (rt, pre, spec, ()) kErr' kOk' mx := by
    intro H pre spec preNm mx kErr kOk kErr' kOk' hbl hE hP hS hFE hFK
    dsimp only [lkExpValCps] at hS ⊢
    refine lkCps_mono sfQuotMkNameExpRealSpec_mono
      (univEnvAt_quotMkNameExp_real_step hbl hE hP hS) ?_
    rintro ⟨ok, nm, e, ⟨⟩⟩ m' ⟨hbr, hne, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨h0, H', _, _, _, _, hNone, _, _, _, _, _, hLog, hNL, hLive, hE'⟩ := hres rfl
      exact hFK nm m' H' h0 hNone hLog.1 hNL hLive hE' hbr
  have hStepFresh : ∀ {H : LkHeapMap} {nm : BitVec 64} {nmVal : LkName} {mx : Mem 64}
      {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
      {kErr' : BitVec 32 → Mem 64 → Prop} {kOk' : Mem 64 → Prop},
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H mx → LiveNameIn H nm nmVal →
      lkExpVoidCps sfQuotCheckFresh0Spec (rt, pool, envPtr, nm, ()) kErr kOk mx →
      (∀ e m', e ≠ 0#32 → kErr e m' → kErr' e m') →
      (lkenv.contains nmVal = false → kOk mx → kOk' mx) →
      lkExpVoidCps sfQuotCheckFresh0Spec (rt, pool, envPtr, nm, ()) kErr' kOk' mx := by
    intro H nm nmVal mx kErr kOk kErr' kOk' hE hNm hS hFE hFK
    dsimp only [lkExpVoidCps] at hS ⊢
    refine lkCps_mono zi_quotCheckFresh0_mono (zi_quotCheckFresh0_step hE hNm hS) ?_
    rintro ⟨ok, e, ⟨⟩⟩ m' ⟨hbr, hne, hres⟩
    dsimp only at hbr ⊢; cases ok
    · rw [ite_eq_left rfl] at hbr ⊢; exact hFE e m' (hne rfl) hbr
    · rw [ite_eq_right (by decide : ¬ true = false)] at hbr ⊢
      obtain ⟨rfl, hcf⟩ := hres rfl; exact hFK hcf hbr
  unfold sfLeanEnvAddQuotRealSpec at hSpec ⊢; dsimp only [lkCps] at hSpec ⊢
  by_cases hbad : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErrQ _ _ (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hSpec with ⟨henvNe, hup0, ⟨q, up, Rq, hmq, hbrQ⟩⟩
  refine ⟨henvNe, hup0, q, up, Rq, hmq, ?_⟩
  rcases hDen with ⟨H0, raw0, eb0, pd0, F0, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    hLeB_0, hK0, hSep0⟩
  have hQDet : q = qi0 ∧ up = 0#64 ∧ ((qi0 &&& 1#32) != 0#32) = lkenv.quotInit := by
    obtain ⟨mZ, mR, huZ, hdZ, hZ, _⟩ := sep_iff.mp (by fperm hSep0 :
      (SfZoneEnvCoreAt rt H0 raw0 envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        _) m)
    have hqi0 := hZ.2.1
    have hFm : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      have t : ((SfZoneCore rt H0 raw0 ⋆
          lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
          (if cap0 = 0#64 then emp
           else lkEnvSlots es0 slots0 ⋆
                region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                  (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆ Eq mR) m :=
        sep_iff.mpr ⟨mZ, mR, huZ, hdZ, hZ.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
      exact ⟨_, by fperm t⟩
    obtain ⟨F2, hf2⟩ := hFm; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf2
    have hqEq : q = qi0 := by
      have l1 := loadVal_cell (t := i32) (by decide)
        (by fperm hmq : (cell (t := i32) (envPtr + 32#64) q ⋆ _) m)
      have l2 := loadVal_cell (t := i32) (by decide)
        (by fperm hf2 : (cell (t := i32) (envPtr + 32#64) qi0 ⋆ _) m)
      rw [l1] at l2; exact Option.some.inj l2
    have huEq : up = 0#64 := upCell64_det ⟨_, by fperm hmq⟩ ⟨_, by fperm hf2⟩
    exact ⟨hqEq, huEq, hqi0⟩
  obtain ⟨rfl, rfl, hqi0⟩ := hQDet
  by_cases hqi : (q &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hqi] at hbrQ ⊢
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbrQ ⊢
    have hqt : lkenv.quotInit = true := by rw [← hqi0]; simp [hqi]
    have hId : lkEnvAddQuotPure lkenv = .ok lkenv := by unfold lkEnvAddQuotPure; simp [hqt]
    exact hOkQ lkenv m (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false
      ⟨H0, raw0, eb0, pd0, F0, es0, cap0, len0, tomb0, ver0, upGen0, q, tl0, slots0,
        hLeB_0, hK0, hSep0⟩) hId hbrQ
  · rw [ite_eq_right hqi, ite_eq_left rfl] at hbrQ ⊢
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hbrQ ⊢
    have hqif : lkenv.quotInit = false := by
      rw [← hqi0]; simp [Classical.not_not.mp hqi]
    dsimp only [lkExpVoidCps] at hbrQ ⊢
    have hChkM : SpecMono (sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec) := by
      have hFdM : SpecMono sfEnvFindRtLocalSpec :=
        fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ hf hfi => by
          dsimp only [sfEnvFindRtLocalSpec] at hf ⊢
          exact lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ hf hfi
      rintro ⟨r0, p0, e0, ⟨⟩⟩ mx P1 P2 _ _ h hi
      unfold sfLeanCheckEqTypeRealSpec at h ⊢; dsimp only at h ⊢
      by_cases hb : r0 = 0#64 ∨ e0 = 0#64; · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
      rw [ite_eq_right hb] at h ⊢
      refine lkCps_mono sfQuotMkNameExpRealSpec_mono h fun ⟨ok, nmEq, err, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢; cases ok
      · rw [ite_eq_left (by decide : (!false) = true)] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right (by decide : ¬ (!true) = true)] at h1 ⊢
      refine lkCps_mono hFdM h1 fun ⟨eqInfo, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢; by_cases h2z : eqInfo = 0#64
      · rw [ite_eq_left h2z] at h2 ⊢; exact sfDecListReal_mono _ _ h2 fun _ => hi _ _
      rw [ite_eq_right h2z] at h2 ⊢
      refine lkCps_mono (fun ⟨x0, ⟨⟩⟩ _ _ _ _ _ hf hfi => by
        dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec] at hf ⊢
        by_cases hsc : isTaggedScalar x0 = true
        · rw [ite_eq_left hsc] at hf ⊢; exact hfi _ _ hf
        · rw [ite_eq_right hsc] at hf ⊢; rcases hf with ⟨hd, R, hm, hk⟩
          exact ⟨hd, R, hm, hfi _ _ hk⟩)
        h2 fun ⟨isInd, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢; by_cases h3z : isInd = 0#32
      · rw [ite_eq_left h3z] at h3 ⊢; exact sfDecListReal_mono _ _ h3 fun _ => hi _ _
      rw [ite_eq_right h3z] at h3 ⊢
      rcases h3 with ⟨vp, cv, lps, R1, R2, R3, hm1, hm2, hm3, nLps, hCh1, h4⟩
      refine ⟨vp, cv, lps, R1, R2, R3, hm1, hm2, hm3, nLps, hCh1, ?_⟩
      by_cases h4z : BitVec.ofNat 64 nLps ≠ 1#64
      · rw [ite_eq_left h4z] at h4 ⊢; exact sfDecListReal_mono _ _ h4 fun _ => hi _ _
      rw [ite_eq_right h4z] at h4 ⊢
      rcases h4 with ⟨ev, Rv, hmv, ct, Rct, hmct, nCt, hCh2, h5⟩
      refine ⟨ev, Rv, hmv, ct, Rct, hmct, nCt, hCh2, ?_⟩
      by_cases h5z : BitVec.ofNat 64 nCt ≠ 1#64
      · rw [ite_eq_left h5z] at h5 ⊢; exact sfDecListReal_mono _ _ h5 fun _ => hi _ _
      rw [ite_eq_right h5z] at h5 ⊢
      rcases h5 with ⟨uEq, Ru, hmu, h6⟩; refine ⟨uEq, Ru, hmu, ?_⟩
      refine lkCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ hf hfi =>
        lkCps_mono lkIncSpec_mono hf fun _ _ hf1 =>
        lkCps_mono zq_levelMkParam_mono hf1 fun ⟨u, ⟨⟩⟩ _ hf2 => by
          dsimp only at hf2 ⊢; by_cases hu : u = 0#64
          · rw [ite_eq_left hu] at hf2 ⊢; exact hfi _ _ hf2
          · rw [ite_eq_right hu] at hf2 ⊢
            exact lkCps_mono lkExprMkSortSpec_mono_q hf2 fun _ _ hf3 =>
              lkCps_mono lkQuotMkRelTySpec_mono_q hf3 fun _ _ hf4 =>
                lkCps_mono lkQuotMkForallSpec_mono_q hf4 hfi) h6 fun ⟨expEq, ⟨⟩⟩ m6 h6b => ?_
      dsimp only at h6b ⊢; by_cases h6z : expEq = 0#64
      · rw [ite_eq_left h6z] at h6b ⊢; exact sfDecListReal_mono _ _ h6b fun _ => hi _ _
      rw [ite_eq_right h6z] at h6b ⊢
      rcases h6b with ⟨v2, c2, t2, Ra, Rb, Rc, hma, hmb, hmc, h7⟩
      refine ⟨v2, c2, t2, Ra, Rb, Rc, hma, hmb, hmc, ?_⟩
      refine lkCps_mono lkExprEqvSpec_mono_s h7 fun ⟨eq1, ⟨⟩⟩ m7 h7b => ?_
      dsimp only at h7b ⊢; by_cases h7a : eq1 = 2#32
      · rw [ite_eq_left h7a] at h7b ⊢; exact sfDecListReal_mono _ _ h7b fun _ => hi _ _
      rw [ite_eq_right h7a] at h7b ⊢; by_cases h7c : eq1 ≠ 1#32
      · rw [ite_eq_left h7c] at h7b ⊢; exact sfDecListReal_mono _ _ h7b fun _ => hi _ _
      rw [ite_eq_right h7c] at h7b ⊢
      refine sfDecListReal_mono _ _ h7b fun m8 h8 => ?_
      rcases h8 with ⟨rf, Rr, hmr, h9⟩; refine ⟨rf, Rr, hmr, ?_⟩
      refine lkCps_mono hFdM h9 fun ⟨rInfo, ⟨⟩⟩ m9 h9b => ?_
      dsimp only at h9b ⊢; by_cases h9z : rInfo = 0#64
      · rw [ite_eq_left h9z] at h9b ⊢; exact sfDecListReal_mono _ _ h9b fun _ => hi _ _
      rw [ite_eq_right h9z] at h9b ⊢
      rcases h9b with ⟨v3, c3, rl, Ra3, Rb3, Rc3, hma3, hmb3, hmc3, nrl, hCh3, h10⟩
      refine ⟨v3, c3, rl, Ra3, Rb3, Rc3, hma3, hmb3, hmc3, nrl, hCh3, ?_⟩
      by_cases h10z : BitVec.ofNat 64 nrl ≠ 1#64
      · rw [ite_eq_left h10z] at h10 ⊢; exact sfDecListReal_mono _ _ h10 fun _ => hi _ _
      rw [ite_eq_right h10z] at h10 ⊢
      rcases h10 with ⟨ur, Rur, hmur, h11⟩; refine ⟨ur, Rur, hmur, ?_⟩
      refine lkCps_mono (fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ hf hfi =>
        lkCps_mono lkIncSpec_mono hf fun _ _ hf1 =>
        lkCps_mono zq_levelMkParam_mono hf1 fun ⟨u, ⟨⟩⟩ _ hf2 => by
          dsimp only at hf2 ⊢; by_cases hu : u = 0#64
          · rw [ite_eq_left hu] at hf2 ⊢; exact hfi _ _ hf2
          · rw [ite_eq_right hu] at hf2 ⊢
            exact lkCps_mono lkQuotMkConst1Spec_mono_q hf2 fun _ _ hf3 =>
              lkCps_mono lkExprMkBVarSpec_mono_q hf3 fun _ _ hf4 =>
              lkCps_mono lkExprMkBVarSpec_mono_q hf4 fun _ _ hf5 =>
              lkCps_mono lkExprMkBVarSpec_mono_q hf5 fun _ _ hf6 =>
              lkCps_mono lkQuotMkApp3Spec_mono_q hf6 fun _ _ hf7 =>
              lkCps_mono lkExprMkBVarSpec_mono_q hf7 fun _ _ hf8 =>
              lkCps_mono lkQuotMkForallSpec_mono_q hf8 fun _ _ hf9 =>
              lkCps_mono lkExprMkSortSpec_mono_q hf9 fun _ _ hf10 =>
              lkCps_mono lkQuotMkForallSpec_mono_q hf10 hfi) h11 fun ⟨expR, ⟨⟩⟩ m11 h11b => ?_
      dsimp only at h11b ⊢; by_cases h11z : expR = 0#64
      · rw [ite_eq_left h11z] at h11b ⊢; exact sfDecListReal_mono _ _ h11b fun _ => hi _ _
      rw [ite_eq_right h11z] at h11b ⊢
      rcases h11b with ⟨v4, c4, rt4, Ra4, Rb4, Rc4, hma4, hmb4, hmc4, h12⟩
      refine ⟨v4, c4, rt4, Ra4, Rb4, Rc4, hma4, hmb4, hmc4, ?_⟩
      refine lkCps_mono lkExprEqvSpec_mono_s h12 fun ⟨eq2, ⟨⟩⟩ m12 h12b => ?_
      dsimp only at h12b ⊢; by_cases h12a : eq2 = 2#32
      · rw [ite_eq_left h12a] at h12b ⊢; exact sfDecListReal_mono _ _ h12b fun _ => hi _ _
      rw [ite_eq_right h12a] at h12b ⊢; by_cases h12c : eq2 ≠ 1#32
      · rw [ite_eq_left h12c] at h12b ⊢; exact sfDecListReal_mono _ _ h12b fun _ => hi _ _
      rw [ite_eq_right h12c] at h12b ⊢
      exact sfDecListReal_mono _ _ h12b fun _ => hi _ _
    refine lkCps_mono hChkM (sfZoneEnv_leanCheckEqType_step hnd hKmF hK0 hSep0 hbrQ) ?_
    rintro ⟨okChk, errChk, ⟨⟩⟩ mChk ⟨hChk, hErrChk, hResChk⟩; dsimp only at hChk ⊢
    cases okChk
    · rw [ite_eq_left rfl] at hChk ⊢; exact hErrQ _ _ (hErrChk rfl) hChk
    rw [ite_eq_right (by decide : ¬ true = false)] at hChk ⊢
    obtain ⟨Hc, hLe0c, hSepC, hChkPure⟩ := hResChk rfl
    have hDenC := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false
      ⟨Hc, raw0, eb0, pd0, F0, es0, cap0, len0, tomb0, ver0, upGen0, q, tl0, slots0,
        hLeB_0.trans hLe0c.to_on, hK0, hSepC⟩
    rcases hDenC with ⟨Hc', ebC, pdC, FC, esC, capC, lenC, tombC, verC, upGenC, qiC, tlC, slotsC,
      hLeBC, hOwnC, hSepWfC, _⟩
    have hEnvC : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false Hc' mChk :=
      ⟨hKmF, ebC, pdC, FC, esC, capC, lenC, tombC, verC, upGenC, qiC, tlC, slotsC,
        hOwnC, hSepWfC, fun h => Bool.noConfusion h⟩
    refine hStepNm (by decide) hEnvC (preNm := .anonymous) rfl hChk hErrQ
      fun nmQ m1 H1 _ hN_Q hLe1 _ hNmQ1 hE1 h1 => ?_
    rw [quot_str_name_eqs.1] at hNmQ1
    have hQ_in1 : ∃ o, H1 nmQ = some o := (liveNameIn_heap_of_nonSc_q hNmQ1 (by
      rcases hNmQ1 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
    refine hStepNm (by decide) hE1 hNmQ1 h1 (hDecErr _)
      fun nmMk m2 H2 _ hN_Mk hLe2 hNL_Q hNmMk2 hE2 h2 => ?_
    rw [quot_str_name_eqs.2.1] at hNmMk2
    have hQ_nl2 : ∃ o, H2 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
      let ⟨o, ho⟩ := hQ_in1; hNL_Q o ho
    have hMk_in2 : ∃ o, H2 nmMk = some o := (liveNameIn_heap_of_nonSc_q hNmMk2 (by
      rcases hNmMk2 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
    have hNd2 : ([nmMk, nmQ] : List (BitVec 64)).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
      have := List.mem_singleton.mp hm; obtain ⟨o, ho⟩ := hQ_in1; rw [← this, hN_Mk] at ho; cases ho
    have hNmQ2 := liveNameIn_mono hLe2.1 hNmQ1
    refine hStepNm (by decide) hE2 hNmQ2 h2 (hDecErr _)
      fun nmL m3 H3 _ hN_L hLe3 _ hNmL3 hE3 h3 => ?_
    rw [quot_str_name_eqs.2.2.1] at hNmL3
    have hL_in3 : ∃ o, H3 nmL = some o := (liveNameIn_heap_of_nonSc_q hNmL3 (by
      rcases hNmL3 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
    have hIn2_3 : ∀ x ∈ ([nmMk, nmQ] : List (BitVec 64)), ∃ o, H2 x = some o := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hMk_in2
      · exact (List.mem_singleton.mp hx) ▸ let ⟨o, ho, _⟩ := hQ_nl2; ⟨o, ho⟩
    have hNd3 : ([nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
      ⟨fun hm => let ⟨o, ho⟩ := hIn2_3 nmL hm; (by rw [hN_L] at ho; cases ho), hNd2⟩
    have hNmQ3 := liveNameIn_mono hLe3.1 hNmQ2
    refine hStepNm (by decide) hE3 hNmQ3 h3 (hDecErr _)
      fun nmI m4 H4 _ hN_I hLe4 _ hNmI4 hE4 h4 => ?_
    rw [quot_str_name_eqs.2.2.2.1] at hNmI4
    have hI_in4 : ∃ o, H4 nmI = some o := (liveNameIn_heap_of_nonSc_q hNmI4 (by
      rcases hNmI4 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; exact hns)).2
    have hIn3 : ∀ x ∈ ([nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H3 x = some o := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hL_in3
      · obtain ⟨o, ho⟩ := hIn2_3 x hx; obtain ⟨o', ho', _⟩ := hLe3.1 x o trivial ho
        exact ⟨o', ho'⟩
    have hNd4 : ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)).Nodup := List.nodup_cons.mpr
      ⟨fun hm => let ⟨o, ho⟩ := hIn3 nmI hm; (by rw [hN_I] at ho; cases ho), hNd3⟩
    have hIn4 : ∀ x ∈ ([nmI, nmL, nmMk, nmQ] : List (BitVec 64)), ∃ o, H4 x = some o := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hI_in4
      · obtain ⟨o, ho⟩ := hIn3 x hx; obtain ⟨o', ho', _⟩ := hLe4.1 x o trivial ho
        exact ⟨o', ho'⟩
    have hNmQ4 := liveNameIn_mono hLe4.1 hNmQ3
    have hNmMk4 := liveNameIn_mono (hLe3.1.trans hLe4.1) hNmMk2
    have hNmL4 := liveNameIn_mono hLe4.1 hNmL3
    have hLeB_4 : LkHeapLeOn (HeapReach HBase Roots) HBase H4 :=
      hLeBC.trans (hLe1.1.trans (hLe2.1.trans (hLe3.1.trans hLe4.1))).to_on
    have hNL_Q4 : ∃ o, H4 nmQ = some o ∧ lkRcIsLastRef o.hdr.rc = false :=
      let ⟨o, ho, hnl⟩ := hQ_nl2; (hLe3.trans hLe4).2 nmQ o ho hnl
    refine hStepFresh hE4 hNmQ4 h4 (hDecErr _) fun hFrQ h5 =>
      hStepFresh hE4 hNmMk4 h5 (hDecErr _) fun hFrMk h6 =>
      hStepFresh hE4 hNmL4 h6 (hDecErr _) fun hFrL h7 =>
      hStepFresh hE4 hNmI4 h7 (hDecErr _) fun hFrI h8 =>
        zi_envAddQuot_phase1b hnd hLeB_4 hqif hChkPure hFrQ hFrMk hFrL hFrI
          hNd4 hIn4 hNL_Q4 hNmQ4 hNmMk4 hNmL4 hNmI4 hE4 hErrQ hOkQ h8

public section

/-- **Zero-`ExtraLivePinSafe` `sfEnvAddQuot0Spec` Soundness in `sfL1WpEnv`
(`sfEnvAddQuot0_castB_sound_zone`):** lifts real-`sfDecRealSpec` `sfEnvAddQuot0Spec` on
`sfOpsDenEnvFramedZone` directly into `sfL1WpEnv "lk_env_add_quot"`, returning
`sfOpsDenEnvFramedWf ... false` (`0` `ExtraLivePinSafe`!) and
`lkEnvAddQuotPure lkenv = .ok lkenv'`! -/
theorem sfEnvAddQuot0_castB_sound_zone (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {HBase : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hDen : sfOpsDenEnvFramedZone rt addrs opsPtr HBase Roots ExtFrame kept m envPtr lkenv)
    (hPre0 : sfEnvAddQuot0Spec (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfL1WpEnv "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, envPtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv',
          sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' ∧
          lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ _ _ => False) :=
  sfL1WpEnv_has_env_add_quot0 hnd (rt, pool, envPtr, ()) m _ (fun _ _ _ _ => False)
    (zi_envAddQuot0_gen hnd hKmF hDen
      (Q := fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m')
      (Qpost := fun (ok, err, ()) m' =>
        Q (if ok then 0#32 else err, ()) m' ∧
        ((if ok then 0#32 else err) = 0#32 → ∃ lkenv',
          sfOpsDenEnvFramedWf rt addrs opsPtr HBase Roots ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' ∧
          lkEnvAddQuotPure lkenv = .ok lkenv'))
      (fun _ _ he hq => ⟨hq, fun h0 => absurd h0 he⟩)
      (fun lkenv' _ hD hP hq => ⟨hq, fun _ => ⟨lkenv', hD, hP⟩⟩)
      hPre0)

end

#assert_std3 sfEnvAddQuot0_castB_sound_zone

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotInstall
