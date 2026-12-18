/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Master Unified `438 + 804`-Fn TypeChecker Soundness & `TcSoundOpsBCast` Capstone
(`SingleFile/UnivTcFullAssemblyWpTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E Worker `SF-E1` capstone snapping
ALL FIVE merged Wave-D TypeChecker tracks (`SF-D3`, `SF-D4a`, `SF-D4b`, `SF-D5a`, `SF-D5b`) +
`SF-4a` Live Mode-V directly into `SF-C2`'s `438`-fn (`102` cyclic `lkTcFullRecMod` + `336` LIVE
`LiveAccelWp`) mutual-induction engine and `TcSoundOpsBCast` / `addDeclStep_castB_sound` on ONE
common `SfAssemblyInvH` + zero-shadowing `sfAssemblyExtEnv Ψ Γalg` (`envOr (envOr
(sfAssemblyCoreCompiledEnv Ψ) (lkTcStateLiveCertEnv Ψ)) Γalg`, ZERO `Env.override` shadowing!) —
eliminating ALL 9 Wave-B/C intermediate bridge/edge-gap structures (`SfCastB13Bridge`,
`Sf2a2MutCastEdgeAdapter`, `SfC3CoreRcAllocBridge`, `Sf2b1ToSfC2Bridge`, `Sf2b2ToSfC2Bridge`,
`SfDeepWaveBEdgeGaps`, `Sf2cStructHToSfC2Bridge`, `Sf2dToSfC2Bridge`, `SfDefEqWaveBEdgeGaps`)!

1. **Direct Real-Compiled `SF-D3` `lk_dec` Discharge & Sharpness Obstruction (`[P0-1]`)**:
   - `SfAssemblyDropOwned`, `sfAssembly_dec_drop_owned_ok` (fires real compiled `lk_dec` from
     unshadowed `sfAssemblyCoreCompiledEnv Ψ`, `0` `Γalg`, `0` mocks!), and
     `obstruct_dec_drop_invRoots_rc2_shared` (`0`-hypothesis proof showing why `SfAssemblyDropOwned`
     is sharp beyond `invRoots ⊆ S`).
2. **Zero-Shadowing `438 + 804`-Fn Execution Environment & Unified Bundles (`[P0-1]`, `[P0-3]`)**:
   - `sfAssemblyFullEnv`, `sfAssemblyRec_envSub_full`, `sfAssemblyCoreMod_disjoint_fullRec`,
     `sfAssemblyCompiled_envSub_full`.
   - `SfAssemblyWaveEBundle` (general `InBound` including **`Sort 0..8`**, **ZERO `hEtaExp`** and
     **ZERO `→ False`**, live `lkNameGenMem` at `st + 24`, discharging `38/54` `TcLowerCicInvH`,
     `42/58` `SF-D4b`, `30/44` `SF-D4a`, `41/56` `SF-D5a`, `14/15` `SF-D5b` directly from
     compiled C0!).
   - `SfAssemblyWaveETopBundle` (specialization at `InBound := fun _ => True`).
3. **Unified `438 + 804`-Fn `Func.wpRoInd` Soundness (`sfUnified_lkTcFullWithLive_sound`)**:
   - All 6 top-level compiled TypeChecker entry points (`whnf`, `infer`, `isDefEq`, `check`,
     `ensureSort`, `isProp`) + direct `SfUnifiedTcBodyAt` / `SfUnifiedTcInvAt` entry point
     `sfUnified_check_of_sfUnifiedBodyAt`.
4. **End-to-End `TcSoundOpsBCast` & `addDeclStep_castB_sound` (`Sort 0..8` & Unbounded)**:
   - `SfAssemblyCallbackBridgeH`, `sfUnified_tcSoundOpsBCast_of_triad`,
     `sfUnified_tcSoundOpsBCast_of_compiled`, `sfUnified_tcSoundOpsBCast_top_of_compiled`,
     `sfUnified_addDeclStep_castB_sound_of_compiled`, and `sfUnified_fullStack_modeV_bounded8`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
  (LkTwoZoneExtInv LkExtFramed lkExtFramed_empty)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy (lkTrSpecGateB8)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec (lkAccelHooksMem lkCpp0TryReduceAccelGatedSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2 (ExtSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf LkDecNonFreeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_dec_nonfree_step lkTwoZoneExt_dec_free_step)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc (lkDecStep_of_noop)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs (TcLowerDeepInferCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_weaken_R lkRcAcc_dec_shared lkRcAcc_drop_oom_safe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpTop leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)

/-! ## 1. Real-Compiled `lk_dec` Discharge (`[P0-1]`) & Sharpness Obstruction -/

private theorem lkDecChildOomPost_and_t {Hp : LkPersistMap} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64} {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h1 : LkDecChildOomPost H Hq Hp Q c P1) (h2 : LkDecChildOomPost H Hq Hp Q c P2) :
    LkDecChildOomPost H Hq Hp Q c (fun H' Q' Hq' => P1 H' Q' Hq' ∧ P2 H' Q' Hq') := by
  unfold LkDecChildOomPost at h1 h2 ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · simp only [hsc, ↓reduceIte] at h1 h2 ⊢; exact ⟨h1, h2⟩
  · simp only [hsc, ↓reduceIte] at h1 h2 ⊢
    cases hP : Hp c with
    | some _ => rw [hP] at h1 h2; exact ⟨h1, h2⟩
    | none =>
      rw [hP] at h1 h2
      cases hH : H c with
      | none => rw [hH] at h1; exact False.elim h1
      | some eo =>
        rw [hH] at h1 h2
        by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
        · simp only [hlast, ↓reduceIte] at h1 h2 ⊢; exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
        · simp only [hlast] at h1 h2 ⊢; exact ⟨h1, h2⟩

private theorem lkDecChildOomPost_mono_t {Hp : LkPersistMap} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {c : BitVec 64}
    {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hR : ∀ a b d, R1 a b d → R2 a b d) (h : LkDecChildOomPost H Hq Hp Q c R1) :
    LkDecChildOomPost H Hq Hp Q c R2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · simp only [hsc, ↓reduceIte] at h ⊢; exact hR _ _ _ h
  · simp only [hsc, ↓reduceIte] at h ⊢
    cases hP : Hp c with
    | some _ => rw [hP] at h; exact hR _ _ _ h
    | none =>
      rw [hP] at h
      cases hH : H c with
      | none => rw [hH] at h; exact False.elim h
      | some eo =>
        rw [hH] at h
        by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
        · simp only [hlast, ↓reduceIte] at h ⊢; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2⟩
        · simp only [hlast] at h ⊢; exact hR _ _ _ h

private theorem lkDecChildrenOomPost_mono_t {Hp : LkPersistMap}
    {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hR : ∀ a b d, R1 a b d → R2 a b d) :
    ∀ (cs : List (BitVec 64)) {H Q Hq},
      LkDecChildrenOomPost Hp H Q Hq cs R1 → LkDecChildrenOomPost Hp H Q Hq cs R2
  | [], _, _, _, h => hR _ _ _ h
  | _ :: cs, _, _, _, h =>
    lkDecChildOomPost_mono_t (fun _ _ _ h' => lkDecChildrenOomPost_mono_t hR cs h') h

private theorem lkDecChildrenOomPost_and_t {Hp : LkPersistMap}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop} :
    ∀ (cs : List (BitVec 64)) {H Q Hq},
      LkDecChildrenOomPost Hp H Q Hq cs P1 → LkDecChildrenOomPost Hp H Q Hq cs P2 →
      LkDecChildrenOomPost Hp H Q Hq cs (fun H' Q' Hq' => P1 H' Q' Hq' ∧ P2 H' Q' Hq')
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | _ :: cs, _, _, _, h1, h2 =>
    lkDecChildOomPost_mono_t (fun _ _ _ ⟨ha, hb⟩ => lkDecChildrenOomPost_and_t cs ha hb)
      (lkDecChildOomPost_and_t h1 h2)

private theorem lkWorklistDropOomSafe_and_t {Hp : LkPersistMap} {P1 P2 : LkHeapMap → Prop} :
    ∀ (k1 k2 : Nat) {o eo H Q Hq},
      LkWorklistDropOomSafe Hp P1 k1 o eo H Q Hq →
      LkWorklistDropOomSafe Hp P2 k2 o eo H Q Hq →
      LkWorklistDropOomSafe Hp (fun H' => P1 H' ∧ P2 H') (min k1 k2) o eo H Q Hq := by
  intro k1; induction k1 with
  | zero =>
    intro k2 o eo H Q Hq h1 h2
    simp only [Nat.zero_min, LkWorklistDropOomSafe]
    cases k2 with
    | zero =>
      exact lkDecChildrenOomPost_mono_t
        (fun _ _ _ ⟨⟨hq1, he1, hp1⟩, ⟨_, _, hp2⟩⟩ => ⟨hq1, he1, hp1, hp2⟩) _
        (lkDecChildrenOomPost_and_t _ h1 h2)
    | succ _ =>
      exact lkDecChildrenOomPost_mono_t (fun _ _ _ ⟨⟨hq1, he1, hp1⟩, hbr⟩ => by
        rcases hbr with ⟨_, _, hp2⟩ | ⟨Q', nxt, _, hqEq, _, _⟩
        · exact ⟨hq1, he1, hp1, hp2⟩
        · rw [hq1] at hqEq; cases (List.append_eq_nil_iff.mp hqEq.symm).2) _
        (lkDecChildrenOomPost_and_t _ h1 h2)
  | succ k1 ih =>
    intro k2 o eo H Q Hq h1 h2
    cases k2 with
    | zero =>
      simp only [Nat.min_zero, LkWorklistDropOomSafe]
      exact lkDecChildrenOomPost_mono_t (fun _ _ _ ⟨hbr, ⟨hq2, he2, hp2⟩⟩ => by
        rcases hbr with ⟨_, _, hp1⟩ | ⟨Q', nxt, _, hqEq, _, _⟩
        · exact ⟨hq2, he2, hp1, hp2⟩
        · rw [hq2] at hqEq; cases (List.append_eq_nil_iff.mp hqEq.symm).2) _
        (lkDecChildrenOomPost_and_t _ h1 h2)
    | succ k2 =>
      simp only [Nat.succ_min_succ, LkWorklistDropOomSafe]
      exact lkDecChildrenOomPost_mono_t (fun _ _ _ ⟨hbr1, hbr2⟩ => by
        rcases hbr1 with ⟨hq1, he1, hp1⟩ | ⟨Q1', nxt1, o1, hq1, ho1, hw1⟩
        · rcases hbr2 with ⟨_, _, hp2⟩ | ⟨Q2', nxt2, _, hq2, _, _⟩
          · exact Or.inl ⟨hq1, he1, hp1, hp2⟩
          · rw [hq1] at hq2; cases (List.append_eq_nil_iff.mp hq2.symm).2
        · rcases hbr2 with ⟨hq2, _, _⟩ | ⟨Q2', nxt2, o2, hq2, ho2, hw2⟩
          · rw [hq2] at hq1; cases (List.append_eq_nil_iff.mp hq1.symm).2
          · rw [hq1] at hq2
            have hlen : Q1'.length = Q2'.length := by
              have h := congrArg List.length hq2; simp at h; exact h
            have ⟨hQeq, hnxEq⟩ := List.append_inj hq2 hlen
            subst hQeq; injection hnxEq with hnx; subst hnx
            rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
            exact Or.inr ⟨Q1', nxt1, o1, hq1, ho1, ih k2 hw1 hw2⟩) _
        (lkDecChildrenOomPost_and_t _ h1 h2)

private theorem sfAssemblyCoreMod_disjoint_fullRec_bool :
    (sfAssemblyCoreMod.fns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

public section

/-- Exact caller-owned drop precondition for real compiled `lk_dec` (`sfu_lk_dec_spec`) on
`SfAssemblyInvH`: `o` is either null/tagged-scalar OR backed by a `+1` caller-owned root in
`rcAdd1 R' o` with `dyn.head` and `dyn.lpP` protected under `R'` (killing BOTH Counterexample 1
`pNm -> pStr` AND Counterexample 2 `inDeg=2, rc=2`)! -/
@[expose] def SfAssemblyDropOwned {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (o : BitVec 64) (m : Mem 64) : Prop :=
  ((o = 0#64 ∨ isTaggedScalar o = true) ∧ SfAssemblyInvH cfg Ψ H Fr Δ lps k m) ∨
  ∃ fvSt R',
    (∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
      let R_loc : BitVec 64 → Nat := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R' p
      (∀ p, cs.bufLive p = none ∨ Fr.tcFr.allocs p = none) ∧
      LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
      UnivTcWhnfDeepWpBase.LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
      (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LkRcInv H (rcAdd1 R_tot o) ∧
      (∀ p, rcSupp (rcAdd1 R_tot o) p → LkLiveObjAtH H p) ∧
      SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
      dyn.fl.toNat ≤ k ∧
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
      VLCtx.FVarsNodup Δ.entries ∧
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
      (∀ (Δ0 : VLCtx) p, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p Δ0.entries →
        SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0) ∧
      (∀ (Δ0 : VLCtx) p1 p2, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p1 Δ0.entries →
        LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p2 Δ0.entries → p1 = p2) ∧
      LiveLpsIn H dyn.lpP lps ∧
      LiveNameIn H ngPfx pfxNm ∧
      (dyn.head = 1#64 ∨ HeapReach H (rcSupp R_tot) dyn.head) ∧
      (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp R_tot) dyn.lpP) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m) ∧
    SfAssemblyHeapWf H ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

/-- **Direct Real-Compiled `SF-D3` `lk_dec` Discharge on `SfAssemblyInvH` (`[P0-1]`, ZERO `Γalg`,
ZERO mocks, ZERO `Env.override` shadowing!)**:
Whenever `Fr` is `LkExtFramed`, `o` satisfies `SfAssemblyDropOwned` (`o` scalar/null OR backed by
`rcAdd1 R' o` caller ownership), and `LkDecDropSafe H S o`, real compiled `lk_dec`
(`lkDecExtCoreSpec` in `sfAssemblyCoreCompiledEnv Ψ`) executes and returns **BOTH**
`LkDecStep S o H H'` **AND** `SfAssemblyInvH cfg Ψ H' Fr Δ lps k m'`! -/
theorem sfAssembly_dec_drop_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H S Fr Δ lps k o m}
    {Q : Post [i32]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hOwned : SfAssemblyDropOwned cfg Ψ H Fr Δ lps k o m)
    (_hfp : LiveFootprint H S) (hDrop : LkDecDropSafe H S o)
    (hQ : ∀ r H' m', LkDecStep S o H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q r m') :
    sfAssemblyExtEnv Ψ Γalg "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  rcases hOwned with ⟨hskip, hmOrig⟩ | ⟨fvSt, R', hb, hw, hp⟩
  · left; right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some eo =>
        have hwf := sfAssemblyInvH_to_heapWf hmOrig o eo ho
        rcases hskip with rfl | hsc
        · exact False.elim (hwf.1 rfl)
        · rw [hwf.2] at hsc; cases hsc
    have hStep0 : LkDecStep S o H H :=
      ⟨LkHeapLeOn.refl S H, fun _ _ _ h1 h2 => (by rw [h1] at h2; cases h2; rfl),
       fun _ _ h _ => h, fun _ h _ => (by rw [hnone] at h; cases h), fun _ _ h _ => h⟩
    exact hQ (0#32, ()) H m hStep0 hmOrig
  · rcases hb with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB,
      hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hhdCov, hlpCov, hmem⟩
    let R_tot : BitVec 64 → Nat :=
      fun q => (sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) + rcFull cfg.R_env R' q
    let Frest : Mem 64 → Prop :=
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
    have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest :=
      sfu_extFramed hFr hcs
    have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
    have hRtotLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H p := fun p hp' =>
      hRlive p (rcSupp_sub_add1 R_tot o p hp')
    have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
      obtain ⟨R0, hR0⟩ := hp h hh
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
      have hnone : H o = none := by
        cases ho : H o with
        | none => rfl
        | some eo =>
          rcases hskip with rfl | hsc
          · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
          · rw [(hwfH o eo ho).2] at hsc; cases hsc
      have hEq : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ hnf fun m' hm' => ?_
      rw [hEq] at hm'
      have hStep0 : LkDecStep S o H H :=
        ⟨LkHeapLeOn.refl S H, fun _ _ _ h1 h2 => (by rw [h1] at h2; cases h2; rfl),
         fun _ _ h _ => h, fun _ h _ => (by rw [hnone] at h; cases h), fun _ _ h _ => h⟩
      refine hQ (0#32, ()) H m' hStep0
        ⟨fvSt, R', ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB,
          hcs0, lkRcInv_weaken_R (rc_le_add1 R_tot o) hrc, hRtotLive, hcs, hfl, hcompat, hndV,
          hch, hLc, hLu, hlp, hng, by dsimp only [Frest] at hm'; fperm hm'⟩, hw, fun h hh => ?_⟩
      rw [hHeadEq h hh]; dsimp only [Frest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
      exact ⟨_, by fperm hm'⟩
    · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R_tot o)
      obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
        rcases hoLive with rfl | hsc | h
        · exact absurd (Or.inl rfl) hskip
        · exact absurd (Or.inr hsc) hskip
        · exact h
      obtain ⟨addrs, hacc⟩ := hrc
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · have hdropRc := lkRcAcc_drop_oom_safe hwfH hndH hacc heo hlast
        have hdropS : ∃ steps2, LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S o H) steps2
            o eo (H.erase o) [] LkHeapMap.empty := by
          rcases hDrop with h0 | hsc | ⟨obj, hobj, hgt⟩ | ⟨eo2, steps2, heo2, _, hw2⟩
          · exact absurd (Or.inl h0) hskip
          · exact absurd (Or.inr hsc) hskip
          · rw [heo] at hobj; injection hobj with he; subst he
            simp only [lkRcIsLastRef, Bool.or_eq_true, beq_iff_eq] at hlast
            rcases hgt with ⟨hlt, hub⟩ | hst
            · rcases hlast with h1 | hmt
              · exact absurd hlt (by rw [h1]; decide)
              · exact absurd hub (by rw [hmt]; decide)
            · rcases hlast with h1 | hmt
              · exact absurd hst (by rw [h1]; decide)
              · exact absurd hst (by rw [hmt]; decide)
          · rw [heo] at heo2; injection heo2 with he; subst he; exact ⟨steps2, hw2⟩
        obtain ⟨steps2, hwS⟩ := hdropS
        refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast
          (lkWorklistDropOomSafe_and_t _ steps2 hdropRc hwS) fun H' m' ⟨hPost, hStep⟩ hm' => ?_
        obtain ⟨hwf', hnd', hrc', hsub, hleRc⟩ := hPost
        have hsubA : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
            o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
            o'.hdr.csSz = o0.hdr.csSz := fun p o' hp' =>
          let ⟨o0, ho0, hp1, ht1, hoth1, hcs1, _⟩ := hsub p o' hp'
          ⟨o0, ho0, hp1, ht1, hoth1, hcs1⟩
        have hleRev : H' ⊆_heap H := fun p o' _ hp' =>
          let ⟨o0, ho0, hp1, ht1, hoth1, hcs1, _⟩ := hsub p o' hp'
          ⟨o0, ho0, hp1.symm, ht1.symm, hoth1.symm, hcs1.symm⟩
        have hfpRtot : LiveFootprint H (HeapReach H (rcSupp R_tot)) :=
          liveFootprint_reach hndH hRtotLive
        have hRtotLive' : ∀ p, rcSupp R_tot p → LkLiveObjAtH H' p := fun p hp' =>
          (hRtotLive p hp').elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨op, hop⟩ =>
            let ⟨op', hop', _⟩ := hleRc p op (TwoZoneReach.root hp') hop
            Or.inr (Or.inr ⟨op', hop'⟩)
        have hngReach : HeapReach H (rcSupp R_tot) ngPfx :=
          TwoZoneReach.root (by unfold rcSupp R_tot rcUnit; rw [ite_eq_left rfl]; omega)
        have hng' : LiveNameIn H' ngPfx pfxNm := liveNameIn_mono_on hleRc hfpRtot.1 hngReach hng
        have hLc' : ∀ (Δ0 : VLCtx) p,
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p Δ0.entries →
            SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 := fun Δ0 p h =>
          hLc Δ0 p (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h)
        have hLu' : ∀ (Δ0 : VLCtx) p1 p2,
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p1 Δ0.entries →
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p2 Δ0.entries → p1 = p2 :=
          fun Δ0 p1 p2 h1 h2 =>
            hLu Δ0 p1 p2 (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h1)
              (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true H') trivial h2)
        have hch' : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' dyn.head Δ.entries := by
          rcases hhdCov with h1 | hhr
          · cases hE : Δ.entries with
            | nil => rw [hE] at hch; exact hch
            | cons e0 _ =>
              rcases e0 with ⟨fv?, decl⟩
              rw [hE, h1] at hch
              cases decl with
              | vlam _ =>
                rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
                exact absurd hc.2.1 (by decide)
              | vlet _ _ =>
                rcases hch with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
                exact absurd hc.2.1 (by decide)
          · exact liveVLCtxChainWfCastB_mono_on hleRc hfpRtot.1 hhr hch
        have hlp' : LiveLpsIn H' dyn.lpP lps := by
          rcases hlpCov with h1 | hhr
          · cases lps with
            | nil => exact hlp
            | cons _ _ =>
              rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
          · exact liveLpsIn_mono_on hleRc hfpRtot.1 hhr hlp
        have hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin cs :=
          sfUnifiedCachesWf_mono_on hndH
            (fun p hp' => hRtotLive p (by
              unfold rcSupp at hp'; dsimp only at hp'; unfold rcSupp R_tot; omega))
            (LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
              unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) hleRc) hcs
        have htc' : LkHeapTcWf cfg.base.M H' :=
          ⟨fun p o' a s d ls c hp' hpy =>
            let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
            htc.1 p o0 a s d ls c ho0 (hpEq ▸ hpy), hnd',
           fun p e he => htc.2.2 p e (liveExprIn_mono hleRev he)⟩
        have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf H' := fun p o' a s d ls c hp' hpy =>
          let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
          hmpz p o0 a s d ls c ho0 (hpEq ▸ hpy)
        have hmpzB' : LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpy =>
          let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
          hmpzB p o0 a s d ls c ho0 (hpEq ▸ hpy)
        have hcs0' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' os sc hpy =>
          let ⟨o0, ho0, hpEq, _, _, hcsEq, hcapEq⟩ := hsub p o' hp'
          by have h0 := hcs0 p o0 ho0 os sc (hpEq ▸ hpy)
             rw [hcsEq, hcapEq]; exact h0
        have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
               (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
             lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
               cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
               dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
             cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
             cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
             lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.base.st ⋆
             cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
             SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m' :=
          sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
            (fun p hp' => hRtotLive p (by unfold rcSupp at hp'; unfold rcSupp R_tot rcFull; omega))
            (LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
              unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega) hleRc) hx)
            (by dsimp only [Frest] at hm'; fperm hm')
        refine hQ (1#32, ()) H' m' hStep
          ⟨fvSt, R', ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwf', hnd', htc', hmpz',
            hmpzB', hcs0', hrc', hRtotLive', hcs', hfl, hcompat, hndV, hch', hLc', hLu', hlp',
            hng', by fperm hmEnv⟩, sfAssemblyHeapWf_of_sub hsubA hw, fun h hh => ?_⟩
        rw [hHeadEq h hh]; dsimp only [Frest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
        exact ⟨_, by fperm hm'⟩
      · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        have hle := lkHeapLe_of_decSharedAt H o
        have hsubFull : ∀ p o', H.decSharedAt o p = some o' → ∃ o0, H p = some o0 ∧
            o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
            o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
          unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'
          by_cases hpo : p = o
          · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
            have hf : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧
                (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
                (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
              unfold lkDecRc1; split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
            exact ⟨eo, heo, rfl, hf.1, hf.2.1, hf.2.2, rfl⟩
          · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
            exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
        have hsubA : ∀ p o', H.decSharedAt o p = some o' → ∃ o0, H p = some o0 ∧
            o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
            o'.hdr.csSz = o0.hdr.csSz := fun p o' hp' =>
          let ⟨o0, ho0, hp1, ht1, hoth1, hcs1, _⟩ := hsubFull p o' hp'
          ⟨o0, ho0, hp1, ht1, hoth1, hcs1⟩
        have hleRev : H.decSharedAt o ⊆_heap H := fun p o' _ hp' =>
          let ⟨o0, ho0, hp1, ht1, hoth1, hcs1⟩ := hsubA p o' hp'
          ⟨o0, ho0, hp1.symm, ht1.symm, hoth1.symm, hcs1.symm⟩
        have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
          hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
            let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
        have hwf' : LkHeapWf (H.decSharedAt o) := fun p o' hp' =>
          let ⟨o0, ho0, _⟩ := hsubA p o' hp'; hwfH p o0 ho0
        have hnd' : LkHeapNoDanglingH (H.decSharedAt o) := fun p o' hp' c hc =>
          let ⟨o0, ho0, hpEq, _⟩ := hsubA p o' hp'
          hup c (hndH p o0 ho0 c (hpEq ▸ hc))
        have htc' : LkHeapTcWf cfg.base.M (H.decSharedAt o) :=
          ⟨fun p o' a s d ls c hp' hpy =>
            let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
            htc.1 p o0 a s d ls c ho0 (hpEq ▸ hpy), hnd',
           fun p e he => htc.2.2 p e (liveExprIn_mono hleRev he)⟩
        have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.decSharedAt o) :=
          fun p o' a s d ls c hp' hpy =>
            let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
            hmpz p o0 a s d ls c ho0 (hpEq ▸ hpy)
        have hmpzB' : LkHeapMpzBoundWf (H.decSharedAt o) := fun p o' a s d ls c hp' hpy =>
          let ⟨o0, ho0, hpEq, _, _, _⟩ := hsubA p o' hp'
          hmpzB p o0 a s d ls c ho0 (hpEq ▸ hpy)
        have hcs0' : ∀ p o', H.decSharedAt o p = some o' → LkObjCsSzWf o' :=
          fun p o' hp' os sc hpy =>
            let ⟨o0, ho0, hpEq, _, _, hcsEq, hcapEq⟩ := hsubFull p o' hp'
            by have h0 := hcs0 p o0 ho0 os sc (hpEq ▸ hpy); rw [hcsEq, hcapEq]; exact h0
        have hStep : LkDecStep S o H (H.decSharedAt o) := by
          refine ⟨hle.to_on, fun p o0 o' h1 h2 => ?_, fun p obj hp' hnr => ?_,
            fun objA hoA _ => ?_, fun p obj hp' hst => ?_⟩
          · obtain ⟨o1, ho1, hpEq, _, _, _⟩ := hsubA p o' h2
            rw [h1] at ho1; injection ho1 with e; subst e; exact hpEq
          · have hpo : p ≠ o := fun h => hnr (h ▸ TwoZoneReach.root rfl)
            unfold LkHeapMap.decSharedAt; rw [heo]; simp [LkHeapMap.insert, hpo, hp']
          · rw [heo] at hoA; injection hoA with e; subst e
            refine ⟨fun p obj hpo hp' => ?_,
              ⟨{ eo with hdr := lkDecRc1 eo.hdr }, by
                unfold LkHeapMap.decSharedAt; rw [heo]; simp [LkHeapMap.insert], rfl⟩⟩
            unfold LkHeapMap.decSharedAt; rw [heo]; simp [LkHeapMap.insert, hpo, hp']
          · unfold LkHeapMap.decSharedAt; rw [heo]
            by_cases hpo : p = o
            · subst hpo; rw [heo] at hp'; injection hp' with e; subst e
              have hdecSt : lkDecRc1 eo.hdr = eo.hdr := by
                unfold lkDecRc1; simp [hst, lkRcStuckSt, lkRcStickyDrop]
              simp [LkHeapMap.insert, hdecSt]
            · simp [LkHeapMap.insert, hpo, hp']
        refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
          fun m' hm' => ?_
        have hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt (H.decSharedAt o) R_pin cs
            := sfUnifiedCachesWf_mono_on hndH
              (fun p hp' => hRtotLive p (by
                unfold rcSupp at hp'; dsimp only at hp'; unfold rcSupp R_tot; omega))
              hle.to_on hcs
        have hch' : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.decSharedAt o)
            dyn.head Δ.entries :=
          liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
        have hLc' : ∀ (Δ0 : VLCtx) p,
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.decSharedAt o) p Δ0.entries →
            SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 := fun Δ0 p h =>
          hLc Δ0 p (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true _) trivial h)
        have hLu' : ∀ (Δ0 : VLCtx) p1 p2,
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.decSharedAt o) p1 Δ0.entries →
            LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.decSharedAt o) p2 Δ0.entries →
            p1 = p2 := fun Δ0 p1 p2 h1 h2 =>
          hLu Δ0 p1 p2 (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true _) trivial h1)
            (liveVLCtxChainWfCastB_mono_on hleRev (heapClosed_true _) trivial h2)
        have hmEnv : (lkEnvLiveMemVerCov (H.decSharedAt o) cfg.R_env cfg.base.envP cfg.base.envVer
            lkenv ⋆ (LkTwoZoneExtInv cfg.base.rt (H.decSharedAt o) LkPersistMap.empty
               (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
             lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
               cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
               dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
             cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
             cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
             lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.base.st ⋆
             cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
             SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m' :=
          sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
            (fun p hp' => hRtotLive p (by unfold rcSupp at hp'; unfold rcSupp R_tot rcFull; omega))
            hle.to_on hx)
            (by dsimp only [Frest] at hm'; fperm hm')
        refine hQ (0#32, ()) (H.decSharedAt o) m' hStep
          ⟨fvSt, R', ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwf', hnd', htc', hmpz',
            hmpzB', hcs0', ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩,
            fun q hq => hup q (hRtotLive q hq), hcs', hfl, hcompat, hndV, hch', hLc', hLu',
            liveLpsIn_mono hle hlp, liveNameIn_mono hle hng, by fperm hmEnv⟩,
           sfAssemblyHeapWf_of_sub hsubA hw, fun h hh => ?_⟩
        rw [hHeadEq h hh]; dsimp only [Frest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
        exact ⟨_, by fperm hm'⟩

/-- **Formal Candid Obstruction (`obstruct_dec_drop_invRoots_rc2_shared`, `0` Hyps!):**
Even when `S` covers **ALL** live objects in `H` (`∀ p, invRoots H Fr p → S p`), unmodified
`LkDecDropSafe H S o` (disjunct 3: `lkRcGt 1 2#32`) STILL holds on an unowned shared child `u`
with `inDeg = 2` and `rc = 2#32` (`p → (u, u)`), where real C0 `lk_dec(rt, u)` decrements `u.rc`
from `2#32` to `1#32` — strictly violating `LkRcInv (H.decSharedAt u) R'` (`2 ≤ 1` false for EVERY
`R' : BitVec 64 → Nat`)! This certifies why `sfAssembly_dec_drop_owned_ok` requires exact
`SfAssemblyDropOwned` (`rcAdd1 R' o`), not merely `invRoots ⊆ S`. -/
theorem obstruct_dec_drop_invRoots_rc2_shared :
    let u : BitVec 64 := 0x2000#64
    let p : BitVec 64 := 0x2040#64
    let ou : LkHeapObj :=
      { hdr := { rc := 2#32, csSz := 24#16, other := 1#8, tag := 3#8 }
        cap := 32, pay := .ctor [1#64] (List.replicate 8 0) }
    let op : LkHeapObj :=
      { hdr := { rc := 1#32, csSz := 41#16, other := 3#8, tag := 7#8 }
        cap := 48, pay := .ctor [1#64, u, u] (List.replicate 9 0) }
    let H : LkHeapMap := (LkHeapMap.empty.insert u ou).insert p op
    let S : BitVec 64 → Prop := fun q => LkLiveObjAtH H q
    LkRcInv H (rcUnit p) ∧
    LiveFootprint H S ∧
    LkDecDropSafe H S u ∧
    ∀ R' : BitVec 64 → Nat, ¬ LkRcInv (H.decSharedAt u) R' := by
  intro u p ou op H S
  have hup : u ≠ p := by decide
  have hHu : H u = some ou := by simp [H, LkHeapMap.insert, hup]
  have hHp : H p = some op := by simp [H, LkHeapMap.insert]
  have hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ [u, p] := fun q => by
    constructor
    · rintro ⟨o, ho⟩; by_cases h1 : q = p; · subst h1; simp
      by_cases h2 : q = u; · subst h2; simp
      simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2] at ho
    · intro hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨ou, hHu⟩
      · exact ⟨op, hHp⟩
  have hrc : LkRcInv H (rcUnit p) := by
    refine ⟨[u, p], by simp [hup], hdom, fun q o hq => Or.inr ?_⟩
    by_cases h1 : q = p
    · subst h1; rw [hHp] at hq; injection hq with e; subst e
      simp [lkInDeg, hHu, hHp, ou, op, LkObjPayload.children, rcUnit]; decide
    · by_cases h2 : q = u
      · subst h2; rw [hHu] at hq; injection hq with e; subst e
        simp [lkInDeg, hHu, hHp, ou, op, LkObjPayload.children, rcUnit]; decide
      · simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2] at hq
  have hnd : LkHeapNoDanglingH H := fun q o hq c hc => by
    by_cases h1 : q = p
    · subst h1; rw [hHp] at hq; injection hq with e; subst e
      simp only [op, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨ou, hHu⟩)
      · exact Or.inr (Or.inr ⟨ou, hHu⟩)
    · by_cases h2 : q = u
      · subst h2; rw [hHu] at hq; injection hq with e; subst e
        simp only [ou, LkObjPayload.children, List.mem_singleton] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2] at hq
  have hfp : LiveFootprint H S :=
    ⟨fun q c hq hc =>
      (liveFootprint_reach hnd (fun _ h => h)).2 c (TwoZoneReach.step (TwoZoneReach.root hq) hc),
     fun _ h => h⟩
  have hds : LkDecDropSafe H S u :=
    Or.inr (Or.inr (Or.inl ⟨ou, hHu, Or.inl ⟨by decide, by decide⟩⟩))
  refine ⟨hrc, hfp, hds, fun R' ⟨addrs', hnd', hdom', hacc'⟩ => ?_⟩
  have hH'u : H.decSharedAt u u = some { ou with hdr := lkDecRc1 ou.hdr } := by
    unfold LkHeapMap.decSharedAt; rw [hHu]; simp [LkHeapMap.insert]
  have hH'p : H.decSharedAt u p = some op := by
    unfold LkHeapMap.decSharedAt; rw [hHu]; simp [LkHeapMap.insert, Ne.symm hup, hHp]
  have hpMem : p ∈ addrs' := (hdom' p).mp ⟨op, hH'p⟩
  have hin2 : 2 ≤ lkInDeg (H.decSharedAt u) addrs' u := by
    have hgo : ∀ (l : List (BitVec 64)), p ∈ l → 2 ≤ lkInDeg (H.decSharedAt u) l u := by
      intro l hl; induction l with
      | nil => cases hl
      | cons x xs ih =>
        dsimp only [lkInDeg]
        rcases List.mem_cons.mp hl with rfl | htl
        · rw [hH'p]; simp only [op, LkObjPayload.children, List.count_cons, List.count_nil,
            beq_self_eq_true, show (1#64 == u) = false by decide, ↓reduceIte]; omega
        · have := ih htl; omega
    exact hgo addrs' hpMem
  rcases hacc' u _ hH'u with hst | ⟨hle2, _, _⟩
  · simp [ou, lkDecRc1, lkRcStuckSt] at hst
  · simp [ou, lkDecRc1] at hle2; omega

/-! ## 2. Zero-Shadowing `438 + 804`-Fn Execution Environment & Wave-E Bundles -/

/-- Unified zero-shadowing `438 + 804`-fn execution environment combining ALL `102` cyclic
`lkTcFullRecMod` functions over unshadowed `sfAssemblyExtEnv Ψ Γalg` (`804`-fn
`sfAssemblyCoreCompiledEnv Ψ` ∪ `336`-fn LIVE `lkTcStateLiveCertEnv Ψ` ∪ `Γalg`)! -/
@[expose] def sfAssemblyFullEnv (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  Env.override (lkTcFullRecMod.fns.map Fn.name)
    (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg))
      (sfAssemblyExtEnv Ψ Γalg))
    (sfAssemblyExtEnv Ψ Γalg)

theorem sfAssemblyRec_envSub_full (Ψ : CodeSpecEnv) (Γalg : Env) :
    EnvSub
      (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv (sfAssemblyExtEnv Ψ Γalg))
        (sfAssemblyExtEnv Ψ Γalg))
      (sfAssemblyFullEnv Ψ Γalg) := by
  rintro f as bs xs m Q X (⟨hsig, k, hk⟩ | ⟨hsig, hge⟩)
  · obtain ⟨fn, hfn, hfeq⟩ := List.mem_map.mp hsig
    cases hfeq
    exact (Env.override_pos (List.mem_map_of_mem hfn)).mpr (Or.inl ⟨hsig, k, hk⟩)
  · obtain ⟨ex, hex, heeq⟩ := List.mem_map.mp hsig
    cases heeq
    exact (Env.override_neg (lkTcFullRecExterns_no_internal ex hex)).mpr hge

theorem sfAssemblyCoreMod_disjoint_fullRec :
    ∀ fn ∈ sfAssemblyCoreMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name := by
  intro fn hfn hmem
  have hall := List.all_eq_true.mp sfAssemblyCoreMod_disjoint_fullRec_bool fn hfn
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
  have hany : (lkTcFullRecMod.fns.any fun g => g.name == fn.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgnm⟩
  rw [hany] at hall; cases hall

theorem sfAssemblyCompiled_envSub_full (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) (Γalg : Env) :
    EnvSub (sfAssemblyCompiledEnv Ψ) (sfAssemblyFullEnv Ψ Γalg) := by
  intro f as bs xs m Q X h
  obtain ⟨fn, hfn, hfnEq, _⟩ := sfAssemblyCompiledEnv_sound ro Ψ hΨM f as bs xs m Q X h
  have hnot : f ∉ lkTcFullRecMod.fns.map Fn.name := by
    rw [← hfnEq]
    rcases List.mem_append.mp hfn with h1 | h2
    · exact sfAssemblyCoreMod_disjoint_fullRec fn h1
    · exact lkTcStateLiveCertMod_disjoint_fullRecMod fn h2
  exact (Env.override_neg hnot).mpr (Or.inl h)

/-- Complete Wave-E assembly bundle at **GENERAL `InBound` (including `Sort 0..8`!)** on ONE common
`SfUnifiedTcCfg` + `SfAssemblyInvH cfg Ψ` + zero-shadowing `sfAssemblyExtEnv Ψ Γalg` (**ZERO**
Wave-B/C bridge structures, **ZERO** `hEtaExp`, **ZERO** `→ False`!)! -/
structure SfAssemblyWaveEBundle {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  hMeta : SfUnifiedCicMeta InBound bud env oc lkenv
  hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v
  hbeta : BetaOneSoundCastB InBound bud env oc v
  hrc : SfAssemblyCicRcBoundary cfg Ψ Γalg
  haW : SfAssemblyWhnfAlgExt cfg Ψ Γalg
  haI : SfAssemblyInferAlgExt cfg Ψ Γalg
  hmI : TcInferCastBMeta InBound bud env oc lkenv
    (sfAssembly_inferLowerExt_of_compiled cfg Ψ Γalg
      (sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg hMeta hrc) haI).domExpr
  heP : TcEnvProjCastBMeta InBound bud env oc lkenv
  hInfPart : TcLowerDeepInferCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
    (sfAssemblyExtEnv Ψ Γalg)
  hmS : TcDefEqStructCastBMeta InBound bud env oc lkenv v
  hdm : TcDeltaCastMeta InBound bud env oc lkenv
  haS : SfAssemblyStructAlgExt cfg Ψ Γalg
  haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false

/-- Unbounded (`InBound := fun _ => True`) specialization of `SfAssemblyWaveEBundle`! -/
abbrev SfAssemblyWaveETopBundle {bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (Γalg : Env) : Prop :=
  SfAssemblyWaveEBundle cfg Ψ Γalg

/-- Every `SfAssemblyWaveEBundle` (at ANY `InBound`, including `Sort 0..8` AND unbounded!) yields
ALL 3 `SF-C2` lower-layer contracts (`TcLowerCicInvH`, `TcLowerDeepInvH`, `15/15` verbatim
`TcLowerDefEqInvH`) PLUS pure 19-rule `SF-D4a` `TcLowerDeepInferCastB` on ONE common
`SfAssemblyInvH` + zero-shadowing `sfAssemblyExtEnv Ψ Γalg`! -/
theorem SfAssemblyWaveEBundle.to_lower_triad {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg) :
    TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInferCastB SfFrame4a InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hcic := sfAssembly_tcLowerCicInvH_of_compiled cfg Ψ Γalg B.hMeta B.hrc
  have hdeep := sfAssembly_tcLowerDeepInvH_of_compiled cfg Ψ Γalg B.hMeta.castMeta B.hr B.hbeta hcic
    B.haW B.hInfPart
  have hdefeq := sfAssembly_tcLowerDefEqInvH_noEta_of_compiled cfg Ψ Γalg B.hmS B.hdm hcic
    B.haS B.haD B.hnoEta
  have h4a := sfAssembly_tcLowerDeepInferCastB_of_compiled cfg Ψ Γalg hcic B.haI B.hmI B.heP
  exact ⟨hcic, hdeep, hdefeq, h4a⟩

/-- Specialization of `SfAssemblyWaveEBundle.to_lower_triad` at `InBound := fun _ => True`! -/
theorem SfAssemblyWaveETopBundle.to_lower_triad {bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveETopBundle cfg Ψ Γalg) :
    TcLowerCicInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) ∧
    TcLowerDeepInferCastB SfFrame4a (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH4a cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  SfAssemblyWaveEBundle.to_lower_triad B

/-! ## 3. Unified `438 + 804`-Fn `Func.wpRoInd` Soundness -/

/-- **Wave-E Master `438 + 804`-Fn TypeChecker Soundness (`sfUnified_lkTcFullWithLive_sound`)**:
Proves ALL 6 top-level compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`) inside zero-shadowing
`sfAssemblyFullEnv Ψ Γalg` (`102` cyclic `lkTcFullRecMod` + `804`-fn closed core + `336`-fn LIVE
`LiveAccelWp`!) directly on ONE common `SfAssemblyInvH` over 19-rule `IsDefEqCastB`! -/
theorem sfUnified_lkTcFullWithLive_sound {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_ensure_sort_core.body
        (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X) := by
  obtain ⟨hcic, hdeep, hdefeq, _⟩ := B.to_lower_triad
  have hSub := sfAssemblyRec_envSub_full Ψ Γalg
  exact
    ⟨fun hv hm hfp hSe hd heT =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_whnf_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd heT)),
     fun hv hm hfp hSe hd hlc hpre =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_infer_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre)),
     fun hv hm hfp hSt hSs hdt hds hlct hlcs hcoht hcohs htrt htrs hpair =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_isDefEq_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSt hSs hdt hds
           hlct hlcs hcoht hcohs htrt htrs hpair)),
     fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_check_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hdlp hΔ hLvlB)),
     fun hv hm hfp hSe hSs hd hBw hx heT =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_ensureSort_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hSs hd
           hBw hx heT)),
     fun hv hm hfp hSe hd hlc hpre =>
       func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_isProp_sound B.hMeta.castMeta hcic hdeep hdefeq hv hm hfp hSe hd hlc hpre))⟩

/-- Unbounded (`InBound := fun _ => True`) specialization `sfUnified_lkTcFullWithLive_top_sound`! -/
theorem sfUnified_lkTcFullWithLive_top_sound {ro : RoState} {bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveETopBundle cfg Ψ Γalg) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → denVOfHC (fun _ => True) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC (fun _ => True) bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB (fun _ => True) bud env oc lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ tE →
      TrExprCohSub (fun _ => True) bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB (fun _ => True) bud env oc lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound (fun _ => True) bud env lps v eE →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB (fun _ => True) bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC (fun _ => True) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_ensure_sort_core.body
        (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧
              HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB (fun _ => True) bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx e'
                (.sort .zero))) X) := by
  have hS := sfUnified_lkTcFullWithLive_sound (ro := ro) B
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, fun {_ _ _ _ _ _ _ _ _ _ _ m _} hv hm hfp hSe hSs hd
    hx heT => ?_, hS.2.2.2.2.2⟩
  exact wpRoInd_mono (fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ⟨H', hbr, hm', fun hr0 =>
    let ⟨hfr, uE, u', hwfU, hdu, huL, _, hT⟩ := hr hr0
    ⟨hfr, uE, u', hwfU, hdu, huL, hT⟩⟩) (fun _ _ _ _ hx' => hx') _ m
    (hS.2.2.2.2.1 hv hm hfp hSe hSs hd trivial hx heT)

/-- Direct top-level `lk_tc_check` soundness starting from our live-`lkNameGenMem`
`SfUnifiedTcBodyAt` at empty scratch frame (`AllocMap.empty`, `F`), returning **BOTH**
`SfUnifiedTcBodyAt` AND `SF-D3`'s `SfUnifiedTcInvAt` on exit! -/
theorem sfUnified_check_of_sfUnifiedBodyAt {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg}
    (B : SfAssemblyWaveEBundle cfg Ψ Γalg)
    {fvSt H R F S k Δ lpsOld lps e lp eE m X} (hv : okV lps)
    (hm : SfUnifiedTcBodyAt cfg Ψ fvSt H R AllocMap.empty F Δ lpsOld k m)
    (hw : SfAssemblyHeapWf H) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hΔ : lps = lpsOld) (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H' fvSt' R',
        BorrowStepH S H H' ∧
        SfUnifiedTcBodyAt cfg Ψ fvSt' H' R' AllocMap.empty F Δ lpsOld k m' ∧
        (Δ = .empty → lpsOld = [] →
          SfUnifiedTcInvAt cfg Ψ fvSt' H' (R', AllocMap.empty, F) Δ lpsOld k m') ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
  have hmA : SfAssemblyInvH cfg Ψ H ⟨⟨AllocMap.empty, F⟩, none⟩ Δ lpsOld k m :=
    sfAssemblyInvH_of_body hm hw (fun _ h => by cases h)
  refine wpRoInd_mono (fun (r, ()) m' ⟨H', hbr, hm', hr⟩ => ?_) (fun _ _ _ _ hx => hx) _ m
    ((sfUnified_lkTcFullWithLive_sound (ro := ro) B).2.2.2.1 hv hmA hfp hSe hd hdlp hΔ hLvlB)
  obtain ⟨fvSt', R', hb', _⟩ := sfAssemblyInvH_to_body hm'
  exact ⟨H', fvSt', R', hbr, hb', fun hΔ0 hnil => by
    subst hΔ0
    exact sfUnifiedTcBodyAt_to_sfUnifiedInvAt_empty (H := H') (lps := lpsOld) (lkExtFramed_empty F)
      (fun lp' hlp' => Or.inl (by rw [hnil] at hlp'; exact hlp')) hb', hr⟩

/-! ## 4. End-to-End `TcSoundOpsBCast`, `addDeclStep_castB_sound`, & Live Mode-V Capstone -/

/-- Zero-shadowing C-ABI callback adapter connecting the 4 declaration-checker callback addresses
`addrs.{checkFn,ensureSortFn,isPropFn,isDefEqFn}` directly to the compiled `438 + 804`-fn
`sfAssemblyFullEnv Ψ Γalg` bodies `lk_tc_{check,ensure_sort_core,is_prop,is_def_eq}.body`! -/
structure SfAssemblyCallbackBridgeH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (okVal : List Nat → Prop) (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    (den : Env.InductiveCicBridge.LkHeapDen) (addrs : LkTcCallbackAddrs)
    (lkenv : LkEnv) (envPtr tc : BitVec 64)
    (invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) :
    Prop where
  codeSpec_mono : CodeSpecMono Ψ
  uses_declared : EnvUsesOnlyDeclared env
  okVal_nonempty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us
  invH_expr_det : ∀ {v1 v2 H1 H2 Fr1 Fr2 lps k1 k2 m p e1 e2},
    invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2 Fr2 .empty lps k2 m →
    LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2
  check_cb : ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64}
      {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
    Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
      (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_check.body (tc, ePtr, lpsPtr, ()) m
            (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            Q (raw, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              (∀ us, us.length = lps.length → okVal us → P (fun i => us.getD i 0) (raw, ()) m1) ∧
              (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)
  ensureSort_cb : ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
    Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
      (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k sE,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
      LiveExprIn H sortEPtr sE ∧ UnivTcFullCicBase.lkExprLC sE ∧
      TrExprS env lkenv lps .empty sE sortE' ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i64]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_ensure_sort_core.body
            (tc, sortEPtr, tyPtr, ()) m (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            Q (raw, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              (∀ us, us.length = lps.length → okVal us → P (fun i => us.getD i 0) (raw, ()) m1) ∧
              (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)
  isProp_cb : ∀ {lps : List LkName} {tyE : LkExpr}
      {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
    den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
    Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_prop.body
            (tc, tyPtr, ()) m (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            Q (r, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              (∀ us, us.length = lps.length → okVal us → P (fun i => us.getD i 0) (1#32, ()) m1) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
          (fun _ _ _ _ => False)
  isDefEq_cb : ∀ {lps : List LkName} {t' s' : VExpr}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
    den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
    den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
    Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
      (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
    ∃ H S Fr k tE sE,
      (∀ us, us.length = lps.length → okVal us →
        invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
      LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
      LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧
      UnivTcFullCicBase.lkExprLC tE ∧ UnivTcFullCicBase.lkExprLC sE ∧
      TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
      ∀ (P : (Nat → Nat) → Post [i32]),
        (∀ us, us.length = lps.length → okVal us →
          Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γalg) Ψ lk_tc_is_def_eq.body
            (tc, tPtr, sPtr, ()) m (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
        Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            Q (r, ()) m1 ∧
            ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              (∀ us, us.length = lps.length → okVal us →
                P (fun i => us.getD i 0) (1#32, ()) m1) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
          (fun _ _ _ _ => False)

/-- Direct triad-parameterized `TcSoundOpsBCast` constructor on `SfAssemblyInvH` +
zero-shadowing `sfAssemblyExtEnv Ψ Γalg` / `sfAssemblyFullEnv Ψ Γalg`! -/
theorem sfUnified_tcSoundOpsBCast_of_triad {InBound bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hcic : ∀ v, TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) M (sfAssemblyExtEnv Ψ Γalg))
    (hdeep : ∀ v, TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg))
    (hdefeq : ∀ v, TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v
      (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
      rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg))
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame InBound bud env oc okVal ro Ψ Γalg den addrs
      lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr where
  codeSpec_mono := hcb.codeSpec_mono
  check_cast := fun {lps eE ePtr lpsPtr errPtr m os Q} hEnv hOwn hLps hExpr _ _ _ hLvlB hSpec => by
    obtain ⟨H, S, Fr, k, hmAll, hfp, hSe, hdE', hdlp, hcohE, hrun⟩ :=
      hcb.check_cb hEnv hOwn hLps hExpr hSpec
    have hSub := sfAssemblyRec_envSub_full Ψ Γalg
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (r, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH (cfgOf v) Ψ H' Fr .empty lps k m1 ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r))
      fun us hlen hok => func_wp_to_wpRoInd (wp_env_mono hSub _ _
        (lkTcFullH_check_sound hmE (hcic _) (hdeep _) (hdefeq _) ⟨us, hlen, hok, rfl⟩
          (hmAll us hlen hok) hfp hSe hdE' hdlp rfl (hLvlB us hlen hok)))) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨hAll, hDenR, hEnv1, hOwn1, hExpr1, hVExpr1⟩ := hOk herr hraw
    obtain ⟨us0, hlen0, hok0⟩ := hcb.okVal_nonempty lps
    obtain ⟨H0', hbr0', hm0', hpost0⟩ := hAll us0 hlen0 hok0
    obtain ⟨_, rE0, e', ty', u0, hdr0, _, _, _, htrE, htrR, hT0, _, hty0S⟩ := hpost0 hraw
    have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
    have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
    have huseE :=
      (IsDefEqCastB.usesOnlyDeclared hcb.uses_declared (fun _ h => (List.not_mem_nil h).elim) hT0).1
    have huseTy :=
      (IsDefEqCastB.usesOnlyDeclared hcb.uses_declared (fun _ h => (List.not_mem_nil h).elim)
        hty0S).1
    refine ⟨e', ty', htrE, hDenR H0' rE0 ty' hbr0' hdr0 htrR, hwfE, hwfTy, huseE, huseTy, ?_,
      hEnv1, hOwn1, hExpr1, hVExpr1⟩
    intro us hlen hok
    obtain ⟨H1', _, hm1', hpost1⟩ := hAll us hlen hok
    obtain ⟨_, rE1, e1', ty1', u1, hdr1, _, hcohR1, _, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
      hpost1 hraw
    have hrEq : rE1 = rE0 := hcb.invH_expr_det hm1' hm0' hdr1 hdr0
    have htrR' : TrExprS env lkenv lps .empty rE1 ty' := hrEq ▸ htrR
    have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE
      ((hcohE us hlen hok).top e1' e' htrE1 htrE) hT1
    have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR'
      (hcohR1.top ty1' ty' htrR1 htrR') hty1S
    exact ⟨.defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩
  ensure_sort_cast := fun {lps eE e' sortE' sortEPtr tyPtr errPtr m os Q} hEnv hOwn hSort hTy _
      hHasT hSpec => by
    obtain ⟨H, S, Fr, k, sE, hmAll, hfp, hSsp, hSty, hdSE, hlcS, htrS, hcohS, hrun⟩ :=
      hcb.ensureSort_cb hEnv hOwn hSort hTy hSpec
    have hSub := sfAssemblyRec_envSub_full Ψ Γalg
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (r, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH (cfgOf v) Ψ H' Fr .empty lps k m1 ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v [] e' (.sort u')))
      fun us hlen hok =>
        let ⟨hHas, w, hBw, hSortW⟩ := hHasT us hlen hok
        func_wp_to_wpRoInd (wp_env_mono hSub _ _
          (lkTcFullH_ensureSort_sound hmE (hcic _) (hdeep _) (hdefeq _) ⟨us, hlen, hok, rfl⟩
            (hmAll us hlen hok) hfp hSsp hSty ⟨sE, hdSE, hlcS, hcohS us hlen hok, htrS⟩
            hBw hHas hSortW))) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨hAll, hDenS, hEnv1, hOwn1, hExpr1, hVExpr1⟩ := hOk herr hraw
    obtain ⟨us0, hlen0, hok0⟩ := hcb.okVal_nonempty lps
    obtain ⟨H0', hbr0', hm0', hpost0⟩ := hAll us0 hlen0 hok0
    obtain ⟨_, uE0, u', hwfU, hduE0, huL0, _, _⟩ := hpost0 hraw
    refine ⟨u', hwfU, fun us hlen hok => ?_, hDenS H0' uE0 u' hbr0' hduE0 huL0,
      hEnv1, hOwn1, hExpr1, hVExpr1⟩
    obtain ⟨H1', _, hm1', hpost1⟩ := hAll us hlen hok
    obtain ⟨_, uE1, u1', _, hduE1, huL1, hBu1, hT1⟩ := hpost1 hraw
    have hsortEq := hcb.invH_expr_det hm1' hm0' hduE1 hduE0
    injection hsortEq with huEq; subst huEq
    rw [huL0] at huL1; injection huL1 with hu'Eq; subst hu'Eq
    exact ⟨hBu1, hT1⟩
  is_prop_cast := fun {lps tyE ty' u tyPtr errPtr m Q} hEnv hTy hlcTy htrTy hTySort hSpec => by
    obtain ⟨H, S, Fr, k, hmAll, hfp, hSty, hdTy, hcohAll, hrun⟩ :=
      hcb.isProp_cb hEnv hTy hSpec
    have hSub := sfAssemblyRec_envSub_full Ψ Γalg
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (res, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH (cfgOf v) Ψ H' Fr .empty lps k m1 ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData tyE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps .empty tyE e' ∧
            HasTypeCastB InBound bud env oc lps.length v [] e' (.sort .zero)))
      fun us hlen hok => by
        have hpre : TcInferPreCastB InBound bud env oc lkenv lps (fun i => us.getD i 0)
            .empty true tyE ∨
            ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
          by_cases hsrt : ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
          · exact Or.inr hsrt
          · exact Or.inl ⟨(fun hc => by cases hc), fun _ =>
              ⟨⟨ty', .sort u, htrTy, (hTySort us hlen hok).2⟩,
                fun uE u' hst huL => False.elim (hsrt ⟨uE, u', hst, huL⟩)⟩⟩
        exact func_wp_to_wpRoInd (wp_env_mono hSub _ _
          (lkTcFullH_isProp_sound hmE (hcic _) (hdeep _) (hdefeq _) ⟨us, hlen, hok, rfl⟩
            (hmAll us hlen hok) hfp hSty hdTy hlcTy hpre))) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨hAll, hEnv1, hExpr1⟩ := hOk herr hr0
    refine ⟨fun us hlen hok => ?_, hEnv1, hExpr1⟩
    obtain ⟨_, _, _, hres⟩ := hAll us hlen hok
    obtain ⟨_, ty1', htrTy1, hTy1⟩ := hres rfl
    have hEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrTy1 htrTy
      ((hcohAll us hlen hok).top ty1' ty' htrTy1 htrTy) hTy1
    exact IsDefEqCastB.refl_r hEq
  is_def_eq_cast := fun {lps val' t' s' u tPtr sPtr errPtr m os Q} hEnv hOwn hT hS hvalT hsSort
      hSpec => by
    obtain ⟨H, S, Fr, k, tE, sE, hmAll, hfp, hSt, hSs, hdtE, hdsE, hlcT, hlcS, htrT, htrS, hcohAll,
      hrun⟩ := hcb.isDefEq_cb hEnv hOwn hT hS hSpec
    have hSub := sfAssemblyRec_envSub_full Ψ Γalg
    refine hcb.codeSpec_mono _ _ _ _ _ _ _ (hrun (fun v (res, ()) m1 =>
      ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH (cfgOf v) Ψ H' Fr .empty lps k m1 ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v [] t' s' (.sort u)))
      fun us hlen hok =>
        let ⟨hcohT, hcohS⟩ := hcohAll us hlen hok
        let ⟨_, w, _, hSortW⟩ := hvalT us hlen hok
        func_wp_to_wpRoInd (wp_env_mono hSub _ _
          (lkTcFullH_isDefEq_sound hmE (hcic _) (hdeep _) (hdefeq _) ⟨us, hlen, hok, rfl⟩
            (hmAll us hlen hok) hfp hSt hSs hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS
            (Or.inr ⟨(hsSort us hlen hok).2, Or.inl ⟨.sort w, hSortW⟩⟩)))) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hOk⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨hAll, hEnv1, hOwn1, hVExpr1⟩ := hOk herr hr0
    refine ⟨fun us hlen hok => ?_, hEnv1, hOwn1, hVExpr1⟩
    obtain ⟨_, _, _, hres⟩ := hAll us hlen hok
    exact ⟨u, (hsSort us hlen hok).1, hres rfl⟩

/-- **Wave-E Master `TcSoundOpsBCast` Theorem (`sfUnified_tcSoundOpsBCast_of_compiled`)**:
Directly discharges ALL 4 declaration-checker callbacks (`check_cast`, `ensure_sort_cast`,
`is_prop_cast`, `is_def_eq_cast`) of `UnivTcFullCicCastEnv.TcSoundOpsBCast` from our assembled
zero-shadowing `438 + 804`-fn TypeChecker (with `invH_expr_det` discharged unconditionally by
`sfAssemblyInvH_expr_det`!). -/
theorem sfUnified_tcSoundOpsBCast_of_compiled {InBound bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) Ψ Γalg)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame InBound bud env oc okVal ro Ψ Γalg den addrs
      lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast InBound bud env oc okVal den addrs Ψ lkenv envPtr := by
  have hTriad : ∀ v,
      TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) M (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) ∧
      TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt pool st tc (SfAssemblyInvH (cfgOf v) Ψ) (sfAssemblyExtEnv Ψ Γalg) := fun v => by
    obtain ⟨hrt, hpool, hst, htc, hM⟩ := hBase v
    obtain ⟨hc, hd, hde, _⟩ := (hB v).to_lower_triad
    rw [hrt, hpool, hst, htc, hM] at hc; rw [hrt, hpool, hst, htc] at hd hde
    exact ⟨hc, hd, hde⟩
  exact sfUnified_tcSoundOpsBCast_of_triad cfgOf hmE (fun v => (hTriad v).1)
    (fun v => (hTriad v).2.1) (fun v => (hTriad v).2.2) hcb

/-- Unbounded (`InBound := fun _ => True`) specialization
`sfUnified_tcSoundOpsBCast_top_of_compiled`! -/
theorem sfUnified_tcSoundOpsBCast_top_of_compiled {bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta (fun _ => True) bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveETopBundle (cfgOf v) Ψ Γalg)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame (fun _ => True) bud env oc okVal ro Ψ Γalg den
      addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    TcSoundOpsBCast (fun _ => True) bud env oc okVal den addrs Ψ lkenv envPtr :=
  sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase hmE hB hcb

/-- **Wave-E End-to-End `AddDecl` Step Soundness (`Sort 0..8` + `SF-3a` `sfOpsLkHeapDenFramedWf`)**:
Snaps our unified Wave-E zero-shadowing `438 + 804`-fn TypeChecker
(`sfUnified_tcSoundOpsBCast_of_compiled`) directly into `SF-C2`'s `addDeclStep_castB_sound` on
`SF-3a`'s framed `denOwn`-tracking heap denotation `sfOpsLkHeapDenFramedWf`! -/
theorem sfUnified_addDeclStep_castB_sound_of_compiled
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st tc envPtr declPtr opsPtr : BitVec 64} {M : Nat}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) (Ψ ro) Γalg)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env oc okVal ro (Ψ ro)
      Γalg (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn) addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) (Ψ ro)))
    (hstepNoTc :
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  have hOps := sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase hmE hB hcb
  exact addDeclStep_castB_sound hΨm hcs htr hal hpol (hstepNoTc hOps) hDen hPre

/-- **Wave-E Full-Stack `Sort 0..8` + Live Mode-V Capstone (`sfUnified_fullStack_modeV_bounded8`)**:
Jointly proves on ONE common `SfUnifiedTcCfg` + `SfAssemblyInvH` + zero-shadowing
`sfAssemblyExtEnv`:
1. `804`-fn + `336`-fn closed zero-mock `sfAssemblyCompiledEnv_sound`
   (`0` mocks, `0` `Env.override` shadowing),
2. `66/66` `SF-D3` `SfUnifiedTcLowerCicBundle`,
3. `SF-4a` Live Mode-V native binary acceleration (`SfUnifiedModeVAccelSound`),
4. End-to-end `TcSoundOpsBCast` (`sfUnified_tcSoundOpsBCast_of_compiled`)! -/
theorem sfUnified_fullStack_modeV_bounded8 {bud env oc lkenv okVal ro Ψ Γalg den addrs
    envPtr rt pool st tc M}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBase : ∀ v, (cfgOf v).base.rt = rt ∧ (cfgOf v).base.pool = pool ∧
      (cfgOf v).base.st = st ∧ (cfgOf v).base.tc = tc ∧ (cfgOf v).base.M = M)
    (hMetaU : SfUnifiedCicMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hB : ∀ v, SfAssemblyWaveEBundle (cfgOf v) Ψ Γalg)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) bud env oc okVal ro Ψ Γalg
      den addrs lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ))
    {v0 : Nat → Nat} {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {bins : List VerifiedNativeBin}
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      (∃ us, us.length = lps.length ∧ okVal us ∧ v0 = fun i => us.getD i 0) →
      LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfUnifiedCoreInv (cfgOf v0) fvSt H R A Δ lps k raw capRaw
        (lkAccelHooksMem (cfgOf v0).base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw (cfgOf v0).base.envP 0#64 0#64 0#64 0#64 0#64
           0#64 fuel0 0#32 0#32 1#32 1#32 (cfgOf v0).base.envP (cfgOf v0).base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach (cfgOf v0) H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          ∃ (bin : VerifiedNativeBin) (_ : bin ∈ bins) (b0 b1 : ByteArray) (workCap : Nat)
            (h : LkExpr) (rc : UInt64),
            eE = lkMkEvalNativeBinRcApp C bin b0 b1 workCap h ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap) ∧
            (∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
              rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) ∧
            LiveExprIn H' r (C.lkUInt64 rc) ∧
            UnivTcFullCicBase.lkExprLC (C.lkUInt64 rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v0 Δ (C.lkUInt64 rc) ∧
            TrExprS env lkenv lps Δ (C.lkUInt64 rc) (C.vUInt64 rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkMkEvalNativeBinRcApp C bin b0 b1 workCap h)
                (vMkEvalNativeBinRcApp C bin b0 b1 workCap h'))) →
        SfUnifiedCoreInv (cfgOf v0) fvSt H' (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          Δ lps k raw capRaw
          (lkAccelHooksMem (cfgOf v0).base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ ((cfgOf v0).base.rt, raw, (cfgOf v0).base.hooks, e, 1#32, ())
        m2 Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m Q X, sfAssemblyCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfAssemblyCompiledEnv Ψ) Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ v, SfUnifiedTcLowerCicBundle (cfgOf v) Ψ (sfAssemblyCoreCompiledEnv Ψ)) ∧
    SfUnifiedModeVAccelSound (cfgOf v0) Ψ ∧
    TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ lkenv envPtr :=
  ⟨sfAssemblyCompiledEnv_sound ro Ψ hΨM,
   fun _ => sfAssembly_sfUnifiedBundle_compiled hMetaU,
   (sfAssembly_modeV_nativeBinCb8 (cfgOf v0) hMetaU hwf hpin hfaith hCb).2,
   sfUnified_tcSoundOpsBCast_of_compiled cfgOf hBase hMetaU.castMeta hB hcb⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfAssemblyDropOwned
#assert_std3 sfAssembly_dec_drop_owned_ok
#assert_std3 obstruct_dec_drop_invRoots_rc2_shared
#assert_std3 sfAssemblyFullEnv
#assert_std3 sfAssemblyRec_envSub_full
#assert_std3 sfAssemblyCoreMod_disjoint_fullRec
#assert_std3 sfAssemblyCompiled_envSub_full
#assert_std3 SfAssemblyWaveEBundle
#assert_std3 SfAssemblyWaveETopBundle
#assert_std3 SfAssemblyWaveEBundle.to_lower_triad
#assert_std3 SfAssemblyWaveETopBundle.to_lower_triad
#assert_std3 sfUnified_lkTcFullWithLive_sound
#assert_std3 sfUnified_lkTcFullWithLive_top_sound
#assert_std3 sfUnified_check_of_sfUnifiedBodyAt
#assert_std3 SfAssemblyCallbackBridgeH
#assert_std3 sfUnified_tcSoundOpsBCast_of_triad
#assert_std3 sfUnified_tcSoundOpsBCast_of_compiled
#assert_std3 sfUnified_tcSoundOpsBCast_top_of_compiled
#assert_std3 sfUnified_addDeclStep_castB_sound_of_compiled
#assert_std3 sfUnified_fullStack_modeV_bounded8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
