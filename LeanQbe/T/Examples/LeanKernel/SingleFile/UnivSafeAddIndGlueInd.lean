/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWrap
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
# Bridge 1: Snap `#64 AddIndTotalSafe` into `#65 StepSafe.SfTcCoreTotalSafe.hAddIndSafe`
(`SingleFile/UnivSafeAddIndGlueInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 Bridge 1
connecting `#64` (`UnivAddIndTotalSafe*`) directly to `#65` (`UnivDeclStepTotalSafeTc` /
`UnivDeclStepTotalSafeAll`):

1. **Unconditional `SpecMono` & `sfCanonΓ3aIndPre` Lifter (`hAddIndM` + `hAddIndHas`):**
   - `lkEnvAddInductiveMonoSpec Γc`: monotonicity-closed wrapper around `lkEnvAddInductiveSpec
     (lkLeanEnvAddInductiveSpec Γc)` with UNCONDITIONAL `SpecMono` (ZERO `hNoCore`!).
   - `sfCanonΓ3aIndPre_has_env_add_inductive_glue`: lifts real compiled `lk_env_add_inductive`
     (backed by real compiled `lean__env_add_inductive_wp`!) directly into
     `sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro`.
2. **Direct `#64` Adapter (`sfAddIndSafe_of_addIndTotalSafe_direct`):**
   - Plugs `#64`'s `lkEnvAddInductiveSpec_total_safe_any` directly into `#65`'s exact postcondition
     over `sfSafeEnvInv` + `sfSafeTcInv` (populated caches `s.st ∈ {0, 1}`, `countUsed ≤ len`,
     `rm.delCap ≥ 0`, arbitrary `allowNested : Bool`) whenever `0 < rest decl`.
3. **Full `HeapReach` Generalization & Complete `SfTcCoreTotalSafe` Snap-In:**
   - `SfAddIndReachMemSafe`: `HeapReach`-guarded lift of `#64`'s `SfAddIndNestedMemSafe` (reusing
     `#64`'s `SfAddIndCoreMemSafe` & `lkAddInductiveCoreSpec_total_safe` verbatim!).
   - `lkEnvAddInductiveSpec_total_safe_reach` & `sfTcCoreTotalSafe_of_tc4_and_addInd`: discharges
     `#65`'s EXACT `SfTcCoreTotalSafe` (`hAddIndM`, `hAddIndHas`, `hAddIndSafe`) and snaps straight
     into `#65`'s `sfDeclStepTotalSafe_plain_checkDeclHooks` and
     `lkSfPlainArenaSpec_univ_total_safe_of_core_leaf`!
4. **Reverse Invariant & TC-Lifecycle Glue (`#65` → `#64`'s `SfTcCoreMemSafe`):**
   - Discharges `#64`'s `SfTcCoreMemSafe` invariant & lifecycle fields (`envInv_pres`, `tcInv_pres`,
     `tcInv_setEnvVer`, `clr_safe`, `tcInit_safe`, `tcObjMem_fields`, `tcDest_safe`) directly from
     `#65`'s `sfSafeEnvInv`, `sfSafeTcInv`, `sfSafeTc_clearCaches_step`, `sfSafeTc_freeTc_step`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueInd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.Inductive Env.InductiveNested Env.InductiveProofs
open Env.InductiveWp3 Env.InductiveWp4
open Env.InductiveWp6 (lkAddIndRunSpec)
open Env.InductiveNestedWp Env.InductiveNestedWp2 Env.InductiveNestedWp4
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpBadHdr FullWpCanon FullWpL1Env FullWpL2Api FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeCb UnivAddIndTotalSafeCore
open UnivAddIndTotalSafeWrap
open UnivSafeAddIndGlueBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeAddIndGlueInd leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem sfCanonΓ3aPre_xFree_gi {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} (modeV : Bool) (ro : RoState) :
    EnvXFree (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
  unfold sfCanonΓ3aPre; exact foldFnEnv_xFree _ _ _ _

private theorem lkHeapObjsMem_obj_sep_gi {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64},
      p ∈ addrs → H p = some o → (lkHeapObjsMem H addrs ⋆ F) m → ∃ Fobj, (o.atPtr p ⋆ Fobj) m
  | [], _, _, _, _, hm, _, _ => by cases hm
  | a :: as, p, o, F, m, hm, ho, h => by
    dsimp only [lkHeapObjsMem] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ho] at h; exact ⟨_, by fperm h⟩
    · exact lkHeapObjsMem_obj_sep_gi htl ho (by fperm h : (lkHeapObjsMem H as ⋆ (_ ⋆ F)) m)

private theorem list_cons_fields_gi {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {α : Type} {R : α → BitVec 64 → Prop}
    {x : α} {xs : List α}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hl : LkListRealizes st.1 LkPersistMap.empty R (x :: xs) p) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hd tl : BitVec 64),
      LkTwoZoneCtor st.1 LkPersistMap.empty p 1 [hd, tl] [] ∧
      (∃ R0, (cell64 (p + 8#64) hd ⋆ R0) m) ∧
      (∃ R1, (cell64 (p + 16#64) tl ⋆ R1) m) ∧
      R x hd ∧ LkListRealizes st.1 LkPersistMap.empty R xs tl := by
  rcases hl with ⟨hd, tl, hc, hR, htl⟩
  rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, hno, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨m1, m2, hu, hdS, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
    have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hF⟩
      dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
    obtain ⟨Fobj, hmObj⟩ := lkHeapObjsMem_obj_sep_gi ((w.domH p).mp ⟨o, ho⟩) ho hObjs
    dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
    dsimp only [LkObjPayload.atPtr] at hmObj
    simp only [array64, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hmObj
    exact ⟨hpNe, hpNs, hd, tl, ⟨hpNe, hpNs, Or.inl ⟨o, ho, ht, hno, hpay⟩⟩,
      ⟨_, by fperm hmObj⟩, ⟨_, by fperm hmObj⟩, hR, htl⟩
  · cases hp

private theorem indType_fields_gi {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {it : LkInductiveType}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hi : LkInductiveType.Realizes st.1 LkPersistMap.empty it p) :
    ∃ (nmP tyP csP : BitVec 64) (sc : List UInt8),
      LkTwoZoneCtor st.1 LkPersistMap.empty p 0 [nmP, tyP, csP] sc ∧
      (∃ R1, (cell64 (p + 16#64) tyP ⋆ R1) m) ∧
      (∃ R2, (cell64 (p + 24#64) csP ⋆ R2) m) ∧
      LiveExprIn st.1 tyP it.type ∧
      LkListRealizes st.1 LkPersistMap.empty
        (LkConstructor.Realizes st.1 LkPersistMap.empty) it.ctors csP := by
  rcases hi with ⟨nmP, tyP, csP, hc, _, hty, hcs⟩
  rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, hno, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨m1, m2, hu, hdS, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
    have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hF⟩
      dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
    obtain ⟨Fobj, hmObj⟩ := lkHeapObjsMem_obj_sep_gi ((w.domH p).mp ⟨o, ho⟩) ho hObjs
    dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
    dsimp only [LkObjPayload.atPtr] at hmObj
    simp only [array64, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
      show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hmObj
    exact ⟨nmP, tyP, csP, _, ⟨hpNe, hpNs, Or.inl ⟨o, ho, ht, hno, hpay⟩⟩,
      ⟨_, by fperm hmObj⟩, ⟨_, by fperm hmObj⟩, hty, hcs⟩
  · cases hp

private theorem ctorDecl_type_field_gi {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {cd : LkConstructor}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hc0 : LkConstructor.Realizes st.1 LkPersistMap.empty cd p) :
    ∃ (nmP tyP : BitVec 64),
      LkTwoZoneCtor st.1 LkPersistMap.empty p 0 [nmP, tyP] [] ∧
      (∃ R1, (cell64 (p + 16#64) tyP ⋆ R1) m) ∧
      LiveExprIn st.1 tyP cd.type := by
  rcases hc0 with ⟨nmP, tyP, hc, _, hty⟩
  rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, hno, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨m1, m2, hu, hdS, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
    have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
        (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hF⟩
      dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
    obtain ⟨Fobj, hmObj⟩ := lkHeapObjsMem_obj_sep_gi ((w.domH p).mp ⟨o, ho⟩) ho hObjs
    dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
    dsimp only [LkObjPayload.atPtr] at hmObj
    simp only [array64, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hmObj
    exact ⟨nmP, tyP, ⟨hpNe, hpNs, Or.inl ⟨o, ho, ht, hno, hpay⟩⟩, ⟨_, by fperm hmObj⟩, hty⟩
  · cases hp

private theorem heapClosed_reach_gi (H : LkHeapMap) (R : BitVec 64 → Prop) :
    HeapClosed H (HeapReach H R) := fun _ _ hp hstep => TwoZoneReach.step hp hstep

private theorem ctor_mono_on_gi {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hp : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc :=
  lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc

private theorem list_mono_on_gi {α : Type} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hC : HeapClosed H S)
    {R1 R2 : α → BitVec 64 → Prop} (hR : ∀ a q, S q → R1 a q → R2 a q) :
    ∀ {xs : List α} {p : BitVec 64}, S p →
      LkListRealizes H LkPersistMap.empty R1 xs p → LkListRealizes H' LkPersistMap.empty R2 xs p
  | [], _, _, h => h
  | _ :: _, _, hp, ⟨hd, tl, hc, h1, h2⟩ =>
    ⟨hd, tl, ctor_mono_on_gi hle hp hc,
      hR _ hd (hC _ _ hp (Or.inl ⟨1, [hd, tl], [], hc, by simp⟩)) h1,
      list_mono_on_gi hle hC hR (hC _ _ hp (Or.inl ⟨1, [hd, tl], [], hc, by simp⟩)) h2⟩

private theorem ctorDecl_mono_on_gi {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hC : HeapClosed H S) {cd : LkConstructor} {p : BitVec 64}
    (hp : S p) (hc0 : LkConstructor.Realizes H LkPersistMap.empty cd p) :
    LkConstructor.Realizes H' LkPersistMap.empty cd p := by
  rcases hc0 with ⟨np, tp, hc, hnm, hty⟩
  exact ⟨np, tp, ctor_mono_on_gi hle hp hc,
    liveNameIn_mono_on hle hC (hC _ _ hp (Or.inl ⟨0, [np, tp], [], hc, by simp⟩)) hnm,
    liveExprIn_mono_on hle hC (hC _ _ hp (Or.inl ⟨0, [np, tp], [], hc, by simp⟩)) hty⟩

private theorem indType_mono_on_gi {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hC : HeapClosed H S) {it : LkInductiveType} {p : BitVec 64}
    (hp : S p) (hi : LkInductiveType.Realizes H LkPersistMap.empty it p) :
    LkInductiveType.Realizes H' LkPersistMap.empty it p := by
  rcases hi with ⟨np, tp, cp, hc, hnm, hty, hcs⟩
  exact ⟨np, tp, cp, ctor_mono_on_gi hle hp hc,
    liveNameIn_mono_on hle hC (hC _ _ hp (Or.inl ⟨0, [np, tp, cp], _, hc, by simp⟩)) hnm,
    liveExprIn_mono_on hle hC (hC _ _ hp (Or.inl ⟨0, [np, tp, cp], _, hc, by simp⟩)) hty,
    list_mono_on_gi hle hC (fun _ _ hq => ctorDecl_mono_on_gi hle hC hq)
      (hC _ _ hp (Or.inl ⟨0, [np, tp, cp], _, hc, by simp⟩)) hcs⟩

private theorem liveDeclInd_mono_on_gi {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hC : HeapClosed H S)
    {lps : List LkName} {nP : Nat} {tys : List LkInductiveType} {isU : Bool} {p : BitVec 64}
    (hp : S p) (hd : LiveDeclIn H p (.inductDecl lps nP tys isU)) :
    LiveDeclIn H' p (.inductDecl lps nP tys isU) := by
  rcases hd with ⟨lpP, npP, tsP, hc, hlps, hnp, hts⟩
  exact ⟨lpP, npP, tsP, ctor_mono_on_gi hle hp hc,
    list_mono_on_gi hle hC (fun _ _ hq => liveNameIn_mono_on hle hC hq)
      (hC _ _ hp (Or.inl ⟨6, [lpP, npP, tsP], [if isU then 1 else 0], hc, by simp⟩)) hlps,
    liveNatIn_mono_on hle
      (hC _ _ hp (Or.inl ⟨6, [lpP, npP, tsP], [if isU then 1 else 0], hc, by simp⟩)) hnp,
    list_mono_on_gi hle hC (fun _ _ hq => indType_mono_on_gi hle hC hq)
      (hC _ _ hp (Or.inl ⟨6, [lpP, npP, tsP], [if isU then 1 else 0], hc, by simp⟩)) hts⟩

public section

/-! ## 1. Unconditional `SpecMono` & Real Compiled `sfCanonΓ3aIndPre` Lifter (`hAddIndHas`) -/

/-- Unconditionally monotonic closure of `lkLeanEnvAddInductiveSpec Γc` (ZERO `hNoCore`!). -/
@[expose] def lkLeanEnvAddInductiveMonoSpec (Γc : Env) : Spec [i64, i64, i64, i64, i64] tExpV :=
  fun xs m Q _ =>
    ∃ Q', lkLeanEnvAddInductiveSpec Γc xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m'

theorem lkLeanEnvAddInductiveMonoSpec_mono (Γc : Env) :
    SpecMono (lkLeanEnvAddInductiveMonoSpec Γc) := by
  rintro xs m Q1 Q2 _ _ ⟨Q', h1, h2⟩ hi
  exact ⟨Q', h1, fun r m' h => hi r m' (h2 r m' h)⟩

/-- Unconditionally monotonic `lk_env_add_inductive` specification over arbitrary `Γc : Env`! -/
@[expose] def lkEnvAddInductiveMonoSpec (Γc : Env) : Spec [i64, i64, i64, i64, i64] [i32] :=
  lkEnvAddInductiveSpec (lkLeanEnvAddInductiveMonoSpec Γc)

theorem lkEnvAddInductiveMonoSpec_mono (Γc : Env) :
    SpecMono (lkEnvAddInductiveMonoSpec Γc) := by
  rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvAddInductiveMonoSpec, lkEnvAddInductiveSpec, Env.QuotProofs.lkCps, lkCps] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hrt] at h ⊢
  refine lkLeanEnvAddInductiveMonoSpec_mono Γc _ m _ _ _ _ h fun ⟨ok, err, ⟨⟩⟩ m' h' => ?_
  cases ok <;> (simp only [↓reduceIte] at h' ⊢; exact hi _ _ h')

theorem lkEnvAddInductiveMonoSpec_of_raw {Γc : Env} {xs : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc) xs m Q X) :
    lkEnvAddInductiveMonoSpec Γc xs m Q X := by
  rcases xs with ⟨rt, pool, env, decl, ops, ⟨⟩⟩
  dsimp only [lkEnvAddInductiveMonoSpec, lkEnvAddInductiveSpec, lkLeanEnvAddInductiveMonoSpec,
    Env.QuotProofs.lkCps, lkCps] at h ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at h ⊢; exact h
  rw [ite_eq_right hrt] at h ⊢
  exact ⟨_, h, fun _ _ hr => hr⟩

/-- Prefix of `lkInd_fns ++ lkIndNested_fns` strictly before `[lean__env_add_inductive,
lk_env_add_inductive]` (the exact callee environment inside `sfCanonΓ3aIndPre`!). -/
@[expose] def sfIndPreAddIndFns : List Fn :=
  lkInd_fns ++ lkIndNestedStateSrc_fns ++ lkIndNestedElimSrc_fns ++
  lkIndNestedRestoreSrc_fns ++ lkIndNestedEntrySrc_fns.dropLast.dropLast

/-- Real compiled `sfCanonΓ3aIndPre` lifter discharging `#65`'s `SfTcCoreTotalSafe.hAddIndHas`
directly from compiled `lean__env_add_inductive_wp` + `lk_env_add_inductive_wp`! -/
theorem sfCanonΓ3aIndPre_has_env_add_inductive_glue
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (modeV : Bool) (ro : RoState) {Γc : Env}
    (hSub : EnvSub Γc
      (foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sfIndPreAddIndFns)) :
    (sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_env_add_inductive" (lkEnvAddInductiveMonoSpec Γc) := by
  let Γ0 := sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  let Ψ := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
  have hSplit : lkInd_fns ++ lkIndNested_fns =
      sfIndPreAddIndFns ++ [lean__env_add_inductive, lk_env_add_inductive] := by
    have hTail : lkIndNestedEntrySrc_fns =
        lkIndNestedEntrySrc_fns.dropLast.dropLast ++
        [lean__env_add_inductive, lk_env_add_inductive] := by t_kernel_rfl
    dsimp only [sfIndPreAddIndFns, lkIndNested_fns]
    rw [hTail]; simp [List.append_assoc]
  have hLeanHas : (foldFnEnv ro Ψ Γ0 (sfIndPreAddIndFns ++ [lean__env_add_inductive])).Has
      "lean__env_add_inductive" (lkLeanEnvAddInductiveMonoSpec Γc) := by
    refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3aPre_xFree_gi modeV ro) (by decide) ?_
      (fun _ _ _ _ _ h => h)
    rintro xs m Q ⟨Q', hQ', hImp⟩
    exact wp_mono hImp (fun _ _ _ _ h => h) _ m
      (lean__env_add_inductive_wp _ Γc hSub xs m Q' (fun _ _ _ _ => False) hQ')
  have hIndEq : sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro =
      foldFnEnv ro Ψ Γ0 ((sfIndPreAddIndFns ++ [lean__env_add_inductive]) ++
        [lk_env_add_inductive]) := by
    unfold sfCanonΓ3aIndPre
    change foldFnEnv ro Ψ Γ0 (lkInd_fns ++ lkIndNested_fns) = _
    rw [hSplit]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hIndEq]
  refine foldFnEnv_has_of_funcWp_split (sfCanonΓ3aPre_xFree_gi modeV ro) (by decide) ?_
    (fun _ _ _ _ _ h => h)
  exact fun xs m Q hs =>
    lk_env_add_inductive_wp _ (lkLeanEnvAddInductiveMonoSpec Γc)
      (lkLeanEnvAddInductiveMonoSpec_mono Γc) hLeanHas xs m Q _ hs

/-! ## 2. Direct `#64` Adapter (`0 < rest decl` → `#65`'s Exact Postcondition) -/

/-- **Direct `#64` → `#65` Adapter (`sfAddIndSafe_of_addIndTotalSafe_direct`):**
directly invokes `#64`'s `lkEnvAddInductiveSpec_total_safe_any` with `EnvInv := sfSafeEnvInv` and
`TcInv := sfSafeTcInv` (populated caches `s.st ∈ {0, 1}`, `countUsed ≤ len`, `rm.delCap ≥ 0`,
arbitrary `allowNested : Bool`) to discharge `#65`'s exact `hAddIndSafe` postcondition whenever
`0 < rest decl`! -/
theorem sfAddIndSafe_of_addIndTotalSafe_direct {Γc : Env} {allowNested : Bool}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt envRaw indSt indCtx indOps decl pM pF : BitVec 64} {ro : RoState}
    {iAddrs : SfIndCbAddrs ro}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hN : SfAddIndNestedMemSafe Γc allowNested sfSafeEnvInv sfSafeTcInv IndStMem NestedStMem
      rt 0#64 envRaw indSt indCtx 0#64 pM pF (fun _ => False) S_st S_noNest S_unif S_indNew)
    {lps : List LkName} {nP : Nat} {tys : List LkInductiveType} {isU : Bool}
    {envData : LkDecodeEnvData} {indTd : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw envData) (hTd : sfSafeTcInv st indSt envRaw indTd)
    (hDecl : LiveDeclIn st.1 decl (.inductDecl lps nP tys isU))
    (hRoot : 0 < rest decl)
    (hm : (lkDecodeModel.inv rt st (bagAdd indTd.bag (bagAdd envData.bag rest)) ⋆
       indTd.mem st indSt rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m)
    (hQ : ∀ (irc innerErr : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTd' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesOn st st' rest
        (fun q => q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTd'.bag (bagAdd envData'.bag rest))) ⋆
       indTd'.mem st' indSt rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF innerErr 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m' →
      Q (irc, ()) m') :
    lkEnvAddInductiveMonoSpec Γc (rt, 0#64, envRaw, decl, indOps, ()) m Q
      (fun _ _ _ _ => False) := by
  apply lkEnvAddInductiveMonoSpec_of_raw
  have hdNe : decl ≠ 0#64 := by rcases hDecl with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  have hBagEq : bagAdd indTd.bag (bagAdd envData.bag rest) =
      bagAdd envData.bag (bagAdd indTd.bag rest) := by funext q; dsimp only [bagAdd]; omega
  let F64 := lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
    iAddrs.pDeq indCtx ⋆ F
  have hm64 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTd.bag rest)) ⋆
      envData.mem st envRaw ⋆ indTd.mem st indSt rt 0#64 envRaw ⋆
      lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64) m := by
    rw [← hBagEq]; dsimp only [F64]; fperm hm
  have hOpsInF : indOps = 0#64 ∨ ∀ mF, F64 mF →
      ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) mF :=
    Or.inr fun mF hmF => ⟨iAddrs.pWhnf, iAddrs.pInf, iAddrs.pChk, iAddrs.pEs, iAddrs.pEt,
      iAddrs.pDeq, indCtx, F, hmF⟩
  refine lkEnvAddInductiveSpec_total_safe_any hN hEnv hTd
    (Or.inr ⟨⟨hdNe, hDecl⟩, hRoot⟩) hOpsInF hm64
    fun irc _ st' ex' envData' indTd' innerErr m' _ _ hp hEnv' _ hm' _ _ => ?_
  have hBagEq' : bagAdd ex' (bagAdd envData'.bag (bagAdd indTd'.bag rest)) =
      bagAdd ex' (bagAdd indTd'.bag (bagAdd envData'.bag rest)) := by
    funext q; dsimp only [bagAdd]; omega
  have hp' : LkDecodePreservesOn st st' rest
      (fun q => q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
    hp.mono (fun _ h => h) fun q hq => by
      rcases hq with rfl | rfl | rfl | rfl | hF
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left hmF fun _ ho => lkSfIndTcOpsMem_mem_base_gl ho)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
          sep_mem_of_left (by fperm hmF : (F ⋆ _) _) hF)))
  exact hQ irc innerErr st' ex' envData' indTd' m' hp' hEnv' (by rw [← hBagEq']; fperm hm')

/-! ## 3. Full `HeapReach` Generalization Discharging `#65`'s `SfTcCoreTotalSafe.hAddIndSafe` -/

/-- `HeapReach`-generalized inductive safety contract over `#64`'s `SfAddIndCoreMemSafe`:
identical to `#64`'s `SfAddIndNestedMemSafe` except `0 < restRoots declPtr` is relaxed to `#65`'s
`HeapReach st.1 (fun q => 0 < restRoots q) declPtr` and `LkDecodePreservesOn` is upgraded to
`LkDecodePreservesReach` so borrowed reachable `.inductDecl`s remain live across precheck and
nested-inductive elimination! Reuses `#64`'s `SfAddIndCoreMemSafe` &
`lkAddInductiveCoreSpec_total_safe` verbatim! -/
structure SfAddIndReachMemSafe (Γc : Env) (allowNested : Bool)
    (IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop)
    (rt envRaw indSt indCtx pM pF : BitVec 64)
    (S_st : Spec [i64, i64] [i32]) (S_noNest : Spec [i64, i64, i64] [i32])
    (S_unif : Spec [i64, i64, i64] [.bool, i32])
    (S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]) : Prop where
  has_is_scalar : Γc.Has "lk_is_scalar" lkIsScalarSpec
  has_decl_kind : Γc.Has "lk_decl_kind" lkObjTagSpec
  has_decl_nparams : Γc.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1)
  has_precheck : Γc.Has "lean__precheck_decl" (lkPrecheckDeclSpec S_st S_noNest S_unif)
  has_add_core : Γc.Has "lean__add_inductive_core"
    (lkAddInductiveCoreSpec S_indNew (lkAddIndRunSpec Γc))
  has_dec : Γc.Has "lk_dec" lkDecReachSpec
  st_safe :
    ∀ {st : DecodeSt} {roots : Bag} {e : BitVec 64} {expr : LkExpr} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
      LiveExprIn st.1 e expr → (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesReach st st' roots (fun q => ∀ mF, F mF → q ∈ mF) →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (rc, ()) m') →
      S_st (rt, e, ()) m Q (fun _ _ _ _ => False)
  noNest_safe :
    ∀ {st : DecodeSt} {roots : Bag} {e : BitVec 64} {expr : LkExpr} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
      LiveExprIn st.1 e expr → (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesReach st st' roots (fun q => ∀ mF, F mF → q ∈ mF) →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (rc, ()) m') →
      S_noNest (rt, 0#64, e, ()) m Q (fun _ _ _ _ => False)
  unif_reach_safe :
    ∀ {st : DecodeSt} {roots : Bag} {declPtr : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [.bool, i32]},
      LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU) →
      HeapReach st.1 (fun q => 0 < roots q) declPtr →
      (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        (ok = false → err ≠ 0#32) →
        LkDecodePreservesReach st st' roots (fun q => ∀ mF, F mF → q ∈ mF) →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (ok, err, ()) m') →
      S_unif (rt, 0#64, declPtr, ()) m Q (fun _ _ _ _ => False)
  core_safe : SfAddIndCoreMemSafe Γc sfSafeEnvInv sfSafeTcInv IndStMem rt 0#64 envRaw indSt indCtx
    0#64 pM pF (fun _ => False) S_indNew
  nested_nnested_cell :
    ∀ {st : DecodeSt} {stN : BitVec 64} {nBag : Bag} {m : Mem 64},
      NestedStMem st stN nBag m →
      ∃ (nn : BitVec 64) (Rn : Mem 64 → Prop), (cell64 (stN + 184#64) nn ⋆ Rn) m
  nestedSt_pres :
    ∀ {st st' : DecodeSt} {stN : BitVec 64} {nBag rts : Bag} {KR : BitVec 64 → Prop} {mN : Mem 64},
      NestedStMem st stN nBag mN →
      (∀ q, 0 < nBag q → 0 < rts q) → (∀ q, q ∈ mN → KR q) →
      LkDecodePreservesOn st st' rts KR → NestedStMem st' stN nBag mN
  nested_state_new_reach_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {declPtr indOps : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTc →
      LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU) →
      HeapReach st.1 (fun q => 0 < restRoots q) declPtr →
      indOps ≠ 0#64 →
      (∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m) →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆ F) m →
      (∀ (stN : BitVec 64) (st' : DecodeSt) (ex' nBag : Bag) (m' : Mem 64),
        LkDecodePreservesReach st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd nBag (bagAdd ex' (bagAdd envData.bag
            (bagAdd indTc.bag restRoots)))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt 0#64 envRaw ⋆
          lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆
          (if stN = 0#64 then emp else NestedStMem st' stN nBag) ⋆ F) m' →
        K stN m') →
      cCall1 Γc "lk_nested_state_new" t5 i64 (rt, 0#64, envRaw, declPtr, indOps, ()) K m
  elim_run_reach_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stN : BitVec 64} {lastErr pad : BitVec 32} {nBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post tExpE},
      stN ≠ 0#64 → sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (okR : Bool) (decl' : BitVec 64) (errR : BitVec 32) (st' : DecodeSt) (ex' nBag' : Bag)
          (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32) (m' : Mem 64),
        (okR = false → errR ≠ 0#32) →
        (okR = true → decl' = 0#64 ∨ ∃ d' : LkDecl, lkDecodeModel.denDecl st' decl' d') →
        LkDecodePreservesReach st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (if okR then bagSingle decl' else bagEmpty)
            (bagAdd nBag' (bagAdd ex' (bagAdd envData.bag (bagAdd indTc'.bag restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt 0#64 envRaw ⋆
          lkSfCtxMem indCtx indSt 0#64 pM pF lastErr' pad ⋆ NestedStMem st' stN nBag' ⋆ F) m' →
        K (okR, decl', errR, ()) m') →
      cCall Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (rt, stN, ()) K m
  nested_state_destroy_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stN : BitVec 64} {lastErr pad : BitVec 32} {nBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop},
      stN ≠ 0#64 → sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt 0#64 envRaw ⋆
          lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆ F) m' → K m') →
      cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ()) K m
  nested_branch_reach_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {declPtr stN decl' nnested indOps : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {lastErr pad : BitVec 32}
      {nBag restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpV},
      stN ≠ 0#64 → nnested ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTc →
      LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU) →
      HeapReach st.1 (fun q => 0 < restRoots q) declPtr →
      (decl' = 0#64 ∨ ∃ d' : LkDecl, lkDecodeModel.denDecl st decl' d') →
      indOps ≠ 0#64 →
      (∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m) →
      (lkDecodeModel.inv rt st (bagAdd (bagSingle decl')
          (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots)))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
          (m' : Mem 64),
        (allowNested = false → ok = false) →
        (ok = false → err ≠ 0#32) → (ok = true → err = 0#32) →
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData' → sfSafeTcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc'.bag restRoots))) ⋆
          envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt 0#64 envRaw ⋆
          lkSfCtxMem indCtx indSt 0#64 pM pF lastErr' pad ⋆ F) m' →
        Q (ok, err, ()) m') →
      cCall1 Γc "lk_env_clone_for_nested" t3 i64 (rt, 0#64, envRaw, ()) (fun auxEnv m8 =>
        if auxEnv = 0#64 then
          cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ())
            (fun m9 => Q (false, 1#32, ()) m9)) m8
        else
          cCall Γc "lean__add_inductive_core" t6 tExpV
            (rt, 0#64, auxEnv, decl', nnested, indOps, ()) (fun (okC, errC, ()) m9 =>
              if okC = false then
                cCall0 Γc "lk_nested_env_delete" t2 (rt, auxEnv, ())
                  (cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ())
                    (fun m10 => Q (false, errC, ()) m10))) m9
              else
                cCall Γc "lean__elim_nested_inductive_result__mk_aux_rec_name_map"
                  t4 tExpV (rt, stN, auxEnv, declPtr, ()) (fun (okM, errM, ()) m10 =>
                    if okM = false then
                      mEnvRollback Γc rt 0#64 envRaw stN auxEnv decl' true (false, errM, ()) Q m10
                    else
                      cCall Γc "lean__orig_all_names_list" t2 tExpE (rt, declPtr, ())
                        (fun (okA, allNms, errA, ()) m11 =>
                          if okA = false then
                            mEnvRollback Γc rt 0#64 envRaw stN auxEnv decl' true (false, errA, ()) Q
                              m11
                          else
                            cCall1 Γc "lk_decl_induct_types" t1 i64 (declPtr, ()) (fun ts0 m12 =>
                              ∃ fuel1 : Nat,
                                lkEnvAddIndPass1Loop Γc rt 0#64 envRaw declPtr stN auxEnv
                                  decl' allNms Q fuel1 ts0 m12) m11) m10) m9) m8) m

private theorem precheck_reach_total_safe {Γc : Env} {allowNested : Bool}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt envRaw indSt indCtx pM pF declPtr : BitVec 64}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hR : SfAddIndReachMemSafe Γc allowNested IndStMem NestedStMem rt envRaw indSt indCtx pM pF
      S_st S_noNest S_unif S_indNew)
    {st : DecodeSt} {roots : Bag} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hDecl : LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU))
    (hReach : HeapReach st.1 (fun q => 0 < roots q) declPtr)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      (ok = false → err ≠ 0#32) →
      LkDecodePreservesReach st st' roots (fun q => ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (ok, err, ()) m') :
    lkPrecheckDeclSpec S_st S_noNest S_unif (rt, 0#64, declPtr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Keep := fun q => ∀ mF, F mF → q ∈ mF
  let Rset : BitVec 64 → Prop := fun q => 0 < roots q
  have hLeLift : ∀ {st1 st2 : DecodeSt} {ex1 : Bag},
      LkHeapLeOn (HeapReach st1.1 (fun q => 0 < bagAdd ex1 roots q)) st1.1 st2.1 →
      LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := fun hLe p o hp ho =>
    hLe p o (heapReach_mono_roots (fun _ hq => by dsimp only [Rset, bagAdd] at *; omega) hp) ho
  have hCtorLoop : ∀ (csList : List LkConstructor) (cs : BitVec 64)
      (st0 : DecodeSt) (ex0 : Bag) (m0 : Mem 64) (Knext : Mem 64 → Prop),
      LkDecodePreservesReach st st0 roots Keep →
      (lkDecodeModel.inv rt st0 (bagAdd ex0 roots) ⋆ F) m0 →
      HeapReach st0.1 Rset cs →
      LkListRealizes st0.1 LkPersistMap.empty
        (LkConstructor.Realizes st0.1 LkPersistMap.empty) csList cs →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesReach st st' roots Keep →
        LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Knext m') →
      lkPrecheckCtorLoop S_st S_noNest rt 0#64 csList.length cs m0 Q Knext := by
    intro csList; induction csList with
    | nil =>
      intro cs st0 ex0 m0 Knext hp0 hm0 _ hcs hKn
      exact ⟨Or.inr (by rw [hcs]; decide), hKn st0 ex0 m0 hp0 (LkHeapLeOn.refl _ _) hm0⟩
    | cons cd rest ih =>
      intro cs st0 ex0 m0 Knext hp0 hm0 hRcs hcs hKn
      obtain ⟨hcsNe, hcsNs, cdP, nxtC, hcList, ⟨Rhd, hmHd⟩, ⟨Rtl, hmTl⟩, hCdR, hNxtR⟩ :=
        list_cons_fields_gi hm0 hcs
      have hRcd : HeapReach st0.1 Rset cdP :=
        TwoZoneReach.step hRcs (Or.inl ⟨1, [cdP, nxtC], [], hcList, by simp⟩)
      have hRnxt : HeapReach st0.1 Rset nxtC :=
        TwoZoneReach.step hRcs (Or.inl ⟨1, [cdP, nxtC], [], hcList, by simp⟩)
      obtain ⟨nmP, cty, hcCd, ⟨Rty, hmTy⟩, hCtyR⟩ := ctorDecl_type_field_gi hm0 hCdR
      have hRcty : HeapReach st0.1 Rset cty :=
        TwoZoneReach.step hRcd (Or.inl ⟨0, [nmP, cty], [], hcCd, by simp⟩)
      refine ⟨hcsNe, hcsNs, cdP, Rhd, hmHd, cty, Rty, hmTy, ?_⟩
      refine hR.st_safe hCtyR hm0 fun rs st1 ex1 m1 hp1 hm1 => ?_
      dsimp only
      have hp01 : LkDecodePreservesReach st st1 roots Keep :=
        hp0.trans (hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe01 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st1.1 := hLeLift hp1.2
      have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd ex1 ex0) roots) ⋆ F) m1 := by
        rwa [← bagAdd_assoc] at hm1
      by_cases hrs : rs ≠ 0#32
      · rw [ite_eq_left hrs]
        exact hQ false (lkIndMapStructRc rs) st1 (bagAdd ex1 ex0) m1
          (fun _ => lkIndMapStructRc_ne_zero hrs) hp01 hm1'
      rw [ite_eq_right hrs]
      have hCtyR1 : LiveExprIn st1.1 cty cd.type :=
        liveExprIn_mono_on hLe01 (heapClosed_reach_gi st0.1 Rset) hRcty hCtyR
      refine lkDecodeInv_indCheckNoMVarFVar_safe hm1' hCtyR1 fun rc3 => ?_
      dsimp only
      by_cases hrc3 : rc3 ≠ 0#32
      · rw [ite_eq_left hrc3]
        exact hQ false rc3 st1 (bagAdd ex1 ex0) m1 (fun _ => hrc3) hp01 hm1'
      rw [ite_eq_right hrc3]
      refine lkDecodeInv_exprHasLooseBVars_safe hm1' hCtyR1 fun lb3 => ?_
      dsimp only
      by_cases hlb3 : lb3 ≠ 0#32
      · rw [ite_eq_left hlb3]
        exact hQ false 19#32 st1 (bagAdd ex1 ex0) m1 (fun _ => by decide) hp01 hm1'
      rw [ite_eq_right hlb3]
      refine hR.noNest_safe hCtyR1 hm1' fun rc4 st2 ex2 m2 hp2 hm2 => ?_
      dsimp only
      have hp02 : LkDecodePreservesReach st st2 roots Keep :=
        hp01.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe12 : LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := hLeLift hp2.2
      have hLe02 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st2.1 :=
        lkHeapLeOn_reach_trans hLe01 hLe12
      have hm2' : (lkDecodeModel.inv rt st2 (bagAdd (bagAdd ex2 (bagAdd ex1 ex0)) roots) ⋆ F) m2 :=
        by rwa [← bagAdd_assoc] at hm2
      by_cases hrc4 : rc4 ≠ 0#32
      · rw [ite_eq_left hrc4]
        exact hQ false rc4 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 (fun _ => hrc4) hp02 hm2'
      rw [ite_eq_right hrc4]
      have hcs2 : LkListRealizes st2.1 LkPersistMap.empty
          (LkConstructor.Realizes st2.1 LkPersistMap.empty) (cd :: rest) cs :=
        list_mono_on_gi hLe02 (heapClosed_reach_gi st0.1 Rset)
          (fun _ _ hq => ctorDecl_mono_on_gi hLe02 (heapClosed_reach_gi st0.1 Rset) hq) hRcs hcs
      obtain ⟨_, _, _, nxtC2, hcList2, _, ⟨Rtl2, hmTl2⟩, _, hNxtR2⟩ :=
        list_cons_fields_gi hm2' hcs2
      have hRnxt2 : HeapReach st2.1 Rset nxtC2 :=
        TwoZoneReach.step (lkHeapLeOn_reach_mono hLe02 hRcs)
          (Or.inl ⟨1, [_, nxtC2], [], hcList2, by simp⟩)
      refine ⟨nxtC2, Rtl2, hmTl2, ?_⟩
      exact ih nxtC2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 Knext hp02 hm2' hRnxt2 hNxtR2
        fun st3 ex3 m3 hp03 hLe23 hm3 =>
          hKn st3 ex3 m3 hp03 (lkHeapLeOn_reach_trans hLe02 hLe23) hm3
  have hTypeLoop : ∀ (tsList : List LkInductiveType) (ts : BitVec 64)
      (st0 : DecodeSt) (ex0 : Bag) (m0 : Mem 64) (Knext : Mem 64 → Prop),
      LkDecodePreservesReach st st0 roots Keep →
      (lkDecodeModel.inv rt st0 (bagAdd ex0 roots) ⋆ F) m0 →
      HeapReach st0.1 Rset ts →
      LkListRealizes st0.1 LkPersistMap.empty
        (LkInductiveType.Realizes st0.1 LkPersistMap.empty) tsList ts →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesReach st st' roots Keep →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Knext m') →
      lkPrecheckTypesLoop S_st S_noNest rt 0#64 tsList.length ts m0 Q Knext := by
    intro tsList; induction tsList with
    | nil =>
      intro ts st0 ex0 m0 Knext hp0 hm0 _ hts hKn
      exact ⟨Or.inr (by rw [hts]; decide), hKn st0 ex0 m0 hp0 hm0⟩
    | cons it rest ih =>
      intro ts st0 ex0 m0 Knext hp0 hm0 hRts hts hKn
      obtain ⟨htsNe, htsNs, itP, nxtT, hcList, ⟨Rhd, hmHd⟩, _, hItR, _⟩ :=
        list_cons_fields_gi hm0 hts
      have hRit : HeapReach st0.1 Rset itP :=
        TwoZoneReach.step hRts (Or.inl ⟨1, [itP, nxtT], [], hcList, by simp⟩)
      obtain ⟨nmP, ity, cs0, scIt, hcIt, ⟨Rty, hmTy⟩, _, hItyR, hCsR⟩ := indType_fields_gi hm0 hItR
      have hRity : HeapReach st0.1 Rset ity :=
        TwoZoneReach.step hRit (Or.inl ⟨0, [nmP, ity, cs0], scIt, hcIt, by simp⟩)
      refine ⟨htsNe, htsNs, itP, Rhd, hmHd, ity, Rty, hmTy, ?_⟩
      refine hR.st_safe hItyR hm0 fun rs st1 ex1 m1 hp1 hm1 => ?_
      dsimp only
      have hp01 : LkDecodePreservesReach st st1 roots Keep :=
        hp0.trans (hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe01 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st1.1 := hLeLift hp1.2
      have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd ex1 ex0) roots) ⋆ F) m1 := by
        rwa [← bagAdd_assoc] at hm1
      by_cases hrs : rs ≠ 0#32
      · rw [ite_eq_left hrs]
        exact hQ false (lkIndMapStructRc rs) st1 (bagAdd ex1 ex0) m1
          (fun _ => lkIndMapStructRc_ne_zero hrs) hp01 hm1'
      rw [ite_eq_right hrs]
      have hItyR1 : LiveExprIn st1.1 ity it.type :=
        liveExprIn_mono_on hLe01 (heapClosed_reach_gi st0.1 Rset) hRity hItyR
      refine lkDecodeInv_indCheckNoMVarFVar_safe hm1' hItyR1 fun rc1 => ?_
      dsimp only
      by_cases hrc1 : rc1 ≠ 0#32
      · rw [ite_eq_left hrc1]
        exact hQ false rc1 st1 (bagAdd ex1 ex0) m1 (fun _ => hrc1) hp01 hm1'
      rw [ite_eq_right hrc1]
      refine lkDecodeInv_exprHasLooseBVars_safe hm1' hItyR1 fun lb1 => ?_
      dsimp only
      by_cases hlb1 : lb1 ≠ 0#32
      · rw [ite_eq_left hlb1]
        exact hQ false 19#32 st1 (bagAdd ex1 ex0) m1 (fun _ => by decide) hp01 hm1'
      rw [ite_eq_right hlb1]
      refine hR.noNest_safe hItyR1 hm1' fun rc2 st2 ex2 m2 hp2 hm2 => ?_
      dsimp only
      have hp02 : LkDecodePreservesReach st st2 roots Keep :=
        hp01.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe12 : LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := hLeLift hp2.2
      have hLe02 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st2.1 :=
        lkHeapLeOn_reach_trans hLe01 hLe12
      have hm2' : (lkDecodeModel.inv rt st2 (bagAdd (bagAdd ex2 (bagAdd ex1 ex0)) roots) ⋆ F) m2 :=
        by rwa [← bagAdd_assoc] at hm2
      by_cases hrc2 : rc2 ≠ 0#32
      · rw [ite_eq_left hrc2]
        exact hQ false rc2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 (fun _ => hrc2) hp02 hm2'
      rw [ite_eq_right hrc2]
      have hItR2 : LkInductiveType.Realizes st2.1 LkPersistMap.empty it itP :=
        indType_mono_on_gi hLe02 (heapClosed_reach_gi st0.1 Rset) hRit hItR
      obtain ⟨nm2, ty2, cs2, scIt2, hcIt2, _, ⟨Rcs2, hmCs2⟩, _, hCsR2⟩ :=
        indType_fields_gi hm2' hItR2
      have hRcs2 : HeapReach st2.1 Rset cs2 :=
        TwoZoneReach.step (lkHeapLeOn_reach_mono hLe02 hRit)
          (Or.inl ⟨0, [nm2, ty2, cs2], scIt2, hcIt2, by simp⟩)
      refine ⟨cs2, Rcs2, hmCs2, it.ctors.length, ?_⟩
      refine hCtorLoop it.ctors cs2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 _ hp02 hm2' hRcs2 hCsR2
        fun st3 ex3 m3 hp03 hLe23 hm3 => ?_
      have hLe03 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st3.1 :=
        lkHeapLeOn_reach_trans hLe02 hLe23
      have hts3 : LkListRealizes st3.1 LkPersistMap.empty
          (LkInductiveType.Realizes st3.1 LkPersistMap.empty) (it :: rest) ts :=
        list_mono_on_gi hLe03 (heapClosed_reach_gi st0.1 Rset)
          (fun _ _ hq => indType_mono_on_gi hLe03 (heapClosed_reach_gi st0.1 Rset) hq) hRts hts
      obtain ⟨_, _, _, nxtT3, hcList3, _, ⟨Rtl3, hmTl3⟩, _, hNxtR3⟩ :=
        list_cons_fields_gi hm3 hts3
      have hRnxt3 : HeapReach st3.1 Rset nxtT3 :=
        TwoZoneReach.step (lkHeapLeOn_reach_mono hLe03 hRts)
          (Or.inl ⟨1, [_, nxtT3], [], hcList3, by simp⟩)
      exact ⟨nxtT3, Rtl3, hmTl3, ih nxtT3 st3 ex3 m3 Knext hp03 hm3 hRnxt3 hNxtR3 hKn⟩
  -- Top-level entry of `lkPrecheckDeclSpec`: check tag = 6, read `types`, run loop + unif!
  have hdNe : declPtr ≠ 0#64 := by rcases hDecl with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  obtain ⟨_, hns, ⟨hdr, Rh, hmHdr, htag6⟩,
    ⟨_, _, tp, _, _, ⟨Rtp, hmTp⟩, _, _, htys, _⟩⟩ :=
    lkDecodeInv_decl_induct_fields hm ⟨hdNe, hDecl⟩
  have hRtp : HeapReach st.1 Rset tp := by
    rcases hDecl with ⟨lp0, npp0, tp0, hc, _, _, _⟩
    have htpEq : tp0 = tp := by
      rcases hc with ⟨_, _, ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hp1, _⟩⟩
      · obtain ⟨m1, m2, hu, hdS, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
        have hObjs : (lkHeapObjsMem st.1 w.addrs ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
          have h0 : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hF⟩
          dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
        obtain ⟨Fobj, hmObj⟩ := lkHeapObjsMem_obj_sep_gi ((w.domH declPtr).mp ⟨o1, ho1⟩) ho1 hObjs
        dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay1] at hmObj
        dsimp only [LkObjPayload.atPtr] at hmObj
        simp only [array64, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
          show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hmObj
        obtain ⟨R0, hC0⟩ : ∃ R0, (cell64 (declPtr + 24#64) tp0 ⋆ R0) m := ⟨_, by fperm hmObj⟩
        exact Option.some.inj ((loadVal_cell64 hC0).symm.trans (loadVal_cell64 hmTp))
      · cases hp1
    subst htpEq
    exact TwoZoneReach.step hReach
      (Or.inl ⟨6, [lp0, npp0, tp0], [if isU then 1 else 0], hc, by simp⟩)
  dsimp only [lkPrecheckDeclSpec, Env.QuotProofs.lkCps, lkCps, lkObjTagSpec, lkFieldGetSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, Rh, hmHdr, ?_⟩
  rw [ite_eq_right (by rw [htag6]; decide)]
  refine ⟨tp, Rtp, hmTp, tys.length, ?_⟩
  refine hTypeLoop tys tp st bagEmpty m _ (LkDecodePreservesReach.refl _ _ _)
    (by rw [bagAdd_empty_left]; exact hm) hRtp htys fun st1 ex1 m1 hp1 hm1 => ?_
  have hDecl1 : LiveDeclIn st1.1 declPtr (.inductDecl lps np tys isU) :=
    liveDeclInd_mono_on_gi hp1.2 (heapClosed_reach_gi st.1 Rset) hReach hDecl
  have hReach1 : HeapReach st1.1 (fun q => 0 < bagAdd ex1 roots q) declPtr :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp1.2 hReach)
  refine hR.unif_reach_safe hDecl1 hReach1 hm1 fun ok err st2 ex2 m2 hErr hp2 hm2 => ?_
  exact hQ ok err st2 (bagAdd ex2 ex1) m2 hErr
    (hp1.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
    (by rwa [← bagAdd_assoc] at hm2)

/-- **Full `HeapReach` Discharge of `#65`'s Exact `SfTcCoreTotalSafe.hAddIndSafe`**
(`lkEnvAddInductiveSpec_total_safe_reach`): works on ANY `HeapReach st.1 (fun q => 0 < rest q)
decl`, populated caches, `rm.delCap ≥ 0`, and arbitrary `allowNested : Bool`, reusing `#64`'s
`lkAddInductiveCoreSpec_total_safe` verbatim on the non-nested path! -/
theorem lkEnvAddInductiveSpec_total_safe_reach {Γc : Env} {allowNested : Bool}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt envRaw indSt indCtx indOps decl pM pF : BitVec 64} {ro : RoState}
    {iAddrs : SfIndCbAddrs ro}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hR : SfAddIndReachMemSafe Γc allowNested IndStMem NestedStMem rt envRaw indSt indCtx pM pF
      S_st S_noNest S_unif S_indNew)
    {lps : List LkName} {nP : Nat} {tys : List LkInductiveType} {isU : Bool}
    {envData : LkDecodeEnvData} {indTd : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hctxNe : indCtx ≠ 0#64) (hopsNe : indOps ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTd : sfSafeTcInv st indSt envRaw indTd)
    (hDecl : LiveDeclIn st.1 decl (.inductDecl lps nP tys isU))
    (hReach : HeapReach st.1 (fun q => 0 < rest q) decl)
    (hm : (lkDecodeModel.inv rt st (bagAdd indTd.bag (bagAdd envData.bag rest)) ⋆
       indTd.mem st indSt rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m)
    (hQ : ∀ (irc innerErr : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTd' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesOn st st' rest
        (fun q => q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTd'.bag (bagAdd envData'.bag rest))) ⋆
       indTd'.mem st' indSt rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF innerErr 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m' →
      Q (irc, ()) m') :
    lkEnvAddInductiveMonoSpec Γc (rt, 0#64, envRaw, decl, indOps, ()) m Q
      (fun _ _ _ _ => False) := by
  apply lkEnvAddInductiveMonoSpec_of_raw
  let F64 := lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
    iAddrs.pDeq indCtx ⋆ F
  let Keep64 := fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ ∀ mF, F64 mF → q ∈ mF
  have hSubK : ∀ q,
      (q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → Keep64 q := by
    intro q hq; rcases hq with rfl | rfl | rfl | rfl | hF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr fun _ hmF =>
        sep_mem_of_left hmF fun _ ho => lkSfIndTcOpsMem_mem_base_gl ho))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr fun _ hmF => sep_mem_of_left (by fperm hmF : (F ⋆ _) _) hF))
  have hBag0 : bagAdd indTd.bag (bagAdd envData.bag rest) =
      bagAdd envData.bag (bagAdd indTd.bag rest) := by funext q; dsimp only [bagAdd]; omega
  have hm64 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTd.bag rest)) ⋆
      envData.mem st envRaw ⋆ indTd.mem st indSt rt 0#64 envRaw ⋆
      lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64) m := by
    rw [← hBag0]; dsimp only [F64]; fperm hm
  have hRet : ∀ (rc innerErr : BitVec 32) (st' : DecodeSt) (ex' : Bag)
      (e' : LkDecodeEnvData) (t' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesOn st st' rest Keep64 → sfSafeEnvInv st' envRaw e' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd e'.bag (bagAdd t'.bag rest))) ⋆
        e'.mem st' envRaw ⋆ t'.mem st' indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF innerErr 0#32 ⋆ F64) m' →
      Q (rc, ()) m' := fun rc ie st' ex' e' t' m' hp hE' hm' => by
    have hB : bagAdd ex' (bagAdd e'.bag (bagAdd t'.bag rest)) =
        bagAdd ex' (bagAdd t'.bag (bagAdd e'.bag rest)) := by funext q; dsimp only [bagAdd]; omega
    exact hQ rc ie st' ex' e' t' m' (hp.mono (fun _ h => h) hSubK) hE'
      (by rw [← hB]; dsimp only [F64] at hm'; fperm hm')
  dsimp only [lkEnvAddInductiveSpec, Env.QuotProofs.lkCps, lkCps]
  rw [ite_eq_right hrtNe]
  dsimp only [lkLeanEnvAddInductiveSpec]
  have hdNe : decl ≠ 0#64 := by rcases hDecl with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  rw [ite_eq_right (by
    intro h; rcases h with h | h | h; exact hEnv.1 h; exact hopsNe h; exact hdNe h)]
  obtain ⟨_, hns, ⟨hdr, Rh, hmHdr, htag6⟩, ⟨_, npp, _, _, ⟨Rnp, hmNp⟩, _, _, _, _, hScIff⟩⟩ :=
    lkDecodeInv_decl_induct_fields
      (F := envData.mem st envRaw ⋆ indTd.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64) (by fperm hm64) ⟨hdNe, hDecl⟩
  refine ⟨_, hR.has_is_scalar (decl, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [lkIsScalarSpec]; rw [hns]
  simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
  refine ⟨_, hR.has_decl_kind (decl, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, Rh, hmHdr, ?_⟩
  rw [ite_eq_right (by rw [htag6]; decide)]
  refine ⟨_, hR.has_decl_nparams (decl, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [lkFieldGetSpec]; refine ⟨npp, Rnp, hmNp, ?_⟩
  refine ⟨_, hR.has_is_scalar (npp, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [lkIsScalarSpec]
  by_cases hSmall : nP < 2 ^ 63
  · have hScT : isTaggedScalar npp = true := by rw [hScIff]; simp [hSmall]
    rw [hScT]; simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    -- Stage 1: `lean__precheck_decl` via `precheck_reach_total_safe`
    obtain ⟨mI0, mFpre, hu0, hd0, hI0, hFpre⟩ := sep_iff.mp (by fperm hm64 :
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTd.bag rest)) ⋆
       (envData.mem st envRaw ⋆ indTd.mem st indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64)) m)
    have hmEq0 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTd.bag rest)) ⋆
        Eq mFpre) m := sep_iff.mpr ⟨mI0, mFpre, hu0, hd0, hI0, rfl⟩
    have hReach0 :
        HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd indTd.bag rest) q) decl :=
      heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd]; omega) hReach
    refine ⟨_, hR.has_precheck (rt, 0#64, decl, ()) m _ _
      (precheck_reach_total_safe hR hDecl hReach0 hmEq0
        fun okPre errPre st1 ex1 m1 _ hp1 hm1 => ?_), fun _ _ h => h⟩
    have hSubK1 : ∀ q, Keep64 q → (∀ mF, Eq mFpre mF → q ∈ mF) := fun q hK _ hEq => by
      subst hEq; rcases hK with hq | hq | hq | hF
      · exact hq ▸ sep_mem_of_left (by fperm hFpre : (envData.mem st envRaw ⋆ _) mFpre)
          fun _ hE => lkDecodeEnvData_mem_base_gl hE
      · exact hq ▸ sep_mem_of_left (by fperm hFpre : (indTd.mem st indSt rt 0#64 envRaw ⋆ _) mFpre)
          fun _ hT => LkDecodeTcStateData.mem_base hT
      · exact hq ▸ sep_mem_of_left (by fperm hFpre :
          (lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ _) mFpre)
          fun _ hC => lkSfCtxMem_mem_base_gl hC
      · exact sep_mem_of_left (by fperm hFpre : (F64 ⋆ _) mFpre) hF
    have hp1K : LkDecodePreservesReach st st1 rest Keep64 :=
      hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) hSubK1
    have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc hm1).2.2.1
    have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
      sfSafeEnvInv_preserve hEnv (hp1.1.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
    have hTc1 : sfSafeTcInv st1 indSt envRaw indTd :=
      sfSafeTcInv_preserve hTd (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        fun _ h => h)
    have hFpre1 : (envData.mem st1 envRaw ⋆ indTd.mem st1 indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64) mFpre := by
      obtain ⟨mE, mR1, huE, hdE, hE, hR1⟩ := sep_iff.mp (by fperm hFpre :
        (envData.mem st envRaw ⋆ (indTd.mem st indSt rt 0#64 envRaw ⋆
          (lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64))) mFpre)
      obtain ⟨mT, mR2, huT, hdT, hT, hR2⟩ := sep_iff.mp hR1
      have hE1 : envData.mem st1 envRaw mE :=
        lkDecodeEnvData_preserve_on hE fun q sz tk hq hl =>
          hp1.1.2 q sz tk (fun _ h => h ▸ by
            rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq) hl
      have hT1 : indTd.mem st1 indSt rt 0#64 envRaw mT :=
        lkDecodeTcStateData_preserve_on hT fun q sz tk hq hl =>
          hp1.1.2 q sz tk (fun _ h => h ▸ by
            rw [← huE, ← huT, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
              Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
            exact Or.inr (Or.inl hq)) hl
      have hC := sep_iff.mpr ⟨mE, mR1, huE, hdE, hE1, sep_iff.mpr ⟨mT, mR2, huT, hdT, hT1, hR2⟩⟩
      fperm hC
    have hm1' : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag
        (bagAdd indTd.bag rest))) ⋆ envData.mem st1 envRaw ⋆ indTd.mem st1 indSt rt 0#64 envRaw ⋆
        lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆ F64) m1 := by
      have t := sep_mono_r (Q := Eq mFpre) (fun _ h => h ▸ hFpre1) hm1; fperm t
    cases okPre with
    | false =>
      simp only [↓reduceIte]
      exact hRet errPre 0#32 st1 ex1 envData indTd m1 hp1K.1 hEnv1 hm1'
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hBag1 : bagAdd ex1 (bagAdd envData.bag (bagAdd indTd.bag rest)) =
          bagAdd envData.bag (bagAdd indTd.bag (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag1] at hm1'
      have hDecl1 : LiveDeclIn st1.1 decl (.inductDecl lps nP tys isU) :=
        liveDeclInd_mono_on_gi hp1K.2 (heapClosed_reach_gi st.1 (fun q => 0 < rest q)) hReach hDecl
      have hReach1 : HeapReach st1.1 (fun q => 0 < bagAdd ex1 rest q) decl :=
        heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq)
          (lkHeapLeOn_reach_mono hp1K.2 hReach)
      have hOps1 : ∃ pW pI pC pS pT pD ctxO Ro,
          (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m1 :=
        ⟨iAddrs.pWhnf, iAddrs.pInf, iAddrs.pChk, iAddrs.pEs, iAddrs.pEt, iAddrs.pDeq, indCtx, _,
          by dsimp only [F64] at hm1'; fperm hm1'⟩
      -- Stage 2: `lk_nested_state_new`
      refine hR.nested_state_new_reach_safe hEnv1 hTc1 hDecl1 hReach1 hopsNe hOps1 hm1'
        fun stN st2 ex2 nBag2 m2 hp2 hE2 hT2 hm2 => ?_
      have hp02 : LkDecodePreservesReach st st2 rest Keep64 :=
        hp1K.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      by_cases hstN : stN = 0#64
      · rw [ite_eq_left hstN] at hm2 ⊢; rw [sep_emp] at hm2
        have hB2 : bagAdd nBag2 (bagAdd ex2 (bagAdd envData.bag (bagAdd indTd.bag
            (bagAdd ex1 rest)))) =
            bagAdd (bagAdd nBag2 (bagAdd ex2 ex1))
              (bagAdd envData.bag (bagAdd indTd.bag rest)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hB2] at hm2
        exact hRet 1#32 0#32 st2 (bagAdd nBag2 (bagAdd ex2 ex1)) envData indTd m2 hp02.1 hE2
          (by fperm hm2)
      rw [ite_eq_right hstN] at hm2 ⊢
      have hB2 : bagAdd nBag2 (bagAdd ex2 (bagAdd envData.bag (bagAdd indTd.bag
          (bagAdd ex1 rest)))) =
          bagAdd nBag2 (bagAdd envData.bag (bagAdd indTd.bag (bagAdd (bagAdd ex2 ex1) rest))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hB2] at hm2
      -- Stage 3: `lean__elim_nested_inductive_fn__run`
      refine hR.elim_run_reach_safe hstN hE2 hT2 hm2
        fun okR decl' errR st3 ex3 nBag3 tc3 le3 m3 _ hDecl' hp3 hE3 hT3 hm3 => ?_
      have hp03 : LkDecodePreservesReach st st3 rest Keep64 :=
        hp02.trans (hp3.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      cases okR with
      | false =>
        simp only [↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hm3
        rw [bagAdd_empty_left] at hm3
        have hB3 : bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag (bagAdd tc3.bag
            (bagAdd (bagAdd ex2 ex1) rest)))) =
            bagAdd nBag3 (bagAdd envData.bag (bagAdd tc3.bag
              (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest))) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hB3] at hm3
        refine hR.nested_state_destroy_safe hstN hE3 hT3 hm3 fun st4 ex4 m4 hp4 hE4 _ hm4 => ?_
        have hB4 : bagAdd ex4 (bagAdd envData.bag (bagAdd tc3.bag
            (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest))) =
            bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
              (bagAdd envData.bag (bagAdd tc3.bag rest)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hB4] at hm4
        exact hRet errR le3 st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) envData tc3 m4
          (hp03.1.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
          hE4 hm4
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte] at hm3 ⊢
        obtain ⟨mN3, mRest3, huN, hdN, hN3, hRest3⟩ := sep_iff.mp (by fperm hm3 :
          (NestedStMem st3 stN nBag3 ⋆ _) m3)
        obtain ⟨nnested, Rn3, hmNn3⟩ := hR.nested_nnested_cell hN3
        refine ⟨nnested, Rn3 ⋆ Eq mRest3,
          by have t := sep_iff.mpr ⟨mN3, mRest3, huN, hdN, hmNn3, rfl⟩; fperm t, ?_⟩
        dsimp only
        have hOps3 : ∃ pW pI pC pS pT pD ctxO Ro,
            (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m3 :=
          ⟨iAddrs.pWhnf, iAddrs.pInf, iAddrs.pChk, iAddrs.pEs, iAddrs.pEt, iAddrs.pDeq, indCtx, _,
            by dsimp only [F64] at hm3; fperm hm3⟩
        by_cases hnn : nnested = 0#64
        · -- Stage 4a (Non-Nested): REUSE `#64`'s `lkAddInductiveCoreSpec_total_safe` VERBATIM!
          rw [ite_eq_left hnn]
          let rest3 := bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd ex2 ex1)))
          have hB3 : bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag
              (bagAdd tc3.bag (bagAdd (bagAdd ex2 ex1) rest))))) =
              bagAdd envData.bag (bagAdd tc3.bag (bagAdd rest3 rest)) := by
            funext q; dsimp only [rest3, bagAdd]; omega
          have hm3Eq' : ∃ mN0 : Mem 64, NestedStMem st3 stN nBag3 mN0 ∧
              (lkDecodeModel.inv rt st3 (bagAdd envData.bag (bagAdd tc3.bag (bagAdd rest3 rest))) ⋆
                envData.mem st3 envRaw ⋆ tc3.mem st3 indSt rt 0#64 envRaw ⋆
                lkSfCtxMem indCtx indSt 0#64 pM pF le3 0#32 ⋆ (Eq mN0 ⋆ F64)) m3 := by
            have h0 : (NestedStMem st3 stN nBag3 ⋆
                (lkDecodeModel.inv rt st3
                   (bagAdd envData.bag (bagAdd tc3.bag (bagAdd rest3 rest))) ⋆
                 envData.mem st3 envRaw ⋆ tc3.mem st3 indSt rt 0#64 envRaw ⋆
                 lkSfCtxMem indCtx indSt 0#64 pM pF le3 0#32 ⋆ F64)) m3 := by
              rw [← hB3]; fperm hm3
            obtain ⟨mN0, mR0, hu0, hd0, hN0, hR0⟩ := sep_iff.mp h0
            exact ⟨mN0, hN0, by have t := sep_iff.mpr ⟨mN0, mR0, hu0, hd0, rfl, hR0⟩; fperm t⟩
          obtain ⟨mN0, hN0, hm3C⟩ := hm3Eq'
          obtain ⟨d', hD'⟩ : ∃ d' : LkDecl, decl' = 0#64 ∨
              (lkDecodeModel.denDecl st3 decl' d' ∧ 0 < bagAdd rest3 rest decl') := by
            rcases hDecl' rfl with rfl | ⟨d', hd'⟩
            · exact ⟨.quotDecl, Or.inl rfl⟩
            · exact ⟨d', Or.inr ⟨hd', by dsimp only [rest3, bagAdd, bagSingle]; simp; omega⟩⟩
          refine ⟨_, hR.has_add_core (rt, 0#64, envRaw, decl', 0#64, indOps, ()) m3 _ _
            (lkAddInductiveCoreSpec_total_safe hR.core_safe hE3 hT3 hD' (Or.inr hOps3) hm3C
              fun okC errC st4 ex4 env4 tc4 le4 m4 _ _ hp4 hE4 hT4 hm4 => ?_),
            fun _ _ h => h⟩
          have hp04 : LkDecodePreservesOn st st4 rest Keep64 :=
            hp03.1.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun q hq => by
              rcases hq with rfl | rfl | rfl | hF
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
                  sep_mem_of_left (by fperm hmF : (F64 ⋆ Eq mN0) _) hF))))
          have hN4 : NestedStMem st4 stN nBag3 mN0 :=
            hR.nestedSt_pres hN0 (fun _ hq => by dsimp only [rest3, bagAdd]; omega)
              (fun q hq => Or.inr (Or.inr (Or.inr (Or.inr fun _ hmF =>
                sep_mem_of_left hmF fun _ hEq => hEq ▸ hq)))) hp4
          let ex4All := bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))
          have hB4 : bagAdd ex4 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd rest3 rest))) =
              bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd env4.bag
                (bagAdd tc4.bag (bagAdd ex4All rest)))) := by
            funext q; dsimp only [rest3, ex4All, bagAdd]; omega
          rw [hB4] at hm4
          refine ⟨_, hR.has_dec (rt, decl', ()) m4 _ _ ⟨st4,
            bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd ex4All rest))),
            env4.mem st4 envRaw ⋆ tc4.mem st4 indSt rt 0#64 envRaw ⋆
              lkSfCtxMem indCtx indSt 0#64 pM pF le4 0#32 ⋆ Eq mN0 ⋆ F64,
            by fperm hm4, fun _ st5 ex5 m5 hp5 _ hm5 => ?_⟩, fun _ _ h => h⟩
          have hp5On : LkDecodePreservesOn st4 st5
              (bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd ex4All rest))))
              (fun _ => True) := LkDecodePreservesOn.of_preservesRoots hp5
          have hwf5 : LkHeapWf st5.1 := (lkDecodeInv_to_twoZoneExt_rc hm5).2.2.1
          have hE5 : sfSafeEnvInv st5 envRaw env4 :=
            sfSafeEnvInv_preserve hE4
              (hp5On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h) hwf5
          have hT5 : sfSafeTcInv st5 indSt envRaw tc4 :=
            sfSafeTcInv_preserve hT4
              (hp5On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
          have hN5 : NestedStMem st5 stN nBag3 mN0 :=
            hR.nestedSt_pres hN4 (fun _ hq => by dsimp only [bagAdd]; omega)
              (fun _ _ => trivial) hp5On
          have hm5' : (lkDecodeModel.inv rt st5 (bagAdd nBag3 (bagAdd env4.bag
              (bagAdd tc4.bag (bagAdd (bagAdd ex5 ex4All) rest)))) ⋆
              env4.mem st5 envRaw ⋆ tc4.mem st5 indSt rt 0#64 envRaw ⋆
              lkSfCtxMem indCtx indSt 0#64 pM pF le4 0#32 ⋆
              NestedStMem st5 stN nBag3 ⋆ F64) m5 := by
            have hB5 : bagAdd ex5 (bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag
                (bagAdd ex4All rest)))) =
                bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag
                  (bagAdd (bagAdd ex5 ex4All) rest))) := by
              funext q; dsimp only [bagAdd]; omega
            rw [hB5] at hm5
            have t1 := env4.preserve (st' := st5) (fun _ _ _ hl => hp5.2 _ _ _ hl)
              (by fperm hm5 : (env4.mem st4 envRaw ⋆ _) m5)
            have t2 := sep_mono (P := tc4.mem st4 indSt rt 0#64 envRaw)
              (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hp5.2 _ _ _ hl))
              (by fperm t1)
            have t3 := sep_mono (P := Eq mN0) (P' := NestedStMem st5 stN nBag3)
              (fun _ h => h ▸ hN5) (by fperm t2)
            fperm t3
          refine hR.nested_state_destroy_safe hstN hE5 hT5 hm5'
            fun st6 ex6 m6 hp6 hE6 _ hm6 => ?_
          have hp06 : LkDecodePreservesOn st st6 rest Keep64 :=
            hp04.trans ((hp5On.mono (fun _ hq => by dsimp only [bagAdd]; omega)
              (fun _ _ => trivial)).trans
              (hp6.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
          have hB6 : bagAdd ex6 (bagAdd env4.bag (bagAdd tc4.bag
              (bagAdd (bagAdd ex5 ex4All) rest))) =
              bagAdd (bagAdd ex6 (bagAdd ex5 ex4All))
                (bagAdd env4.bag (bagAdd tc4.bag rest)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hB6] at hm6
          cases okC with
          | false =>
            simp only [↓reduceIte]
            exact hRet errC le4 st6 (bagAdd ex6 (bagAdd ex5 ex4All)) env4 tc4 m6 hp06 hE6 hm6
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            exact hRet 0#32 le4 st6 (bagAdd ex6 (bagAdd ex5 ex4All)) env4 tc4 m6 hp06 hE6 hm6
        · -- Stage 4b (Nested `nnested ≠ 0#64`): delegate to `hR.nested_branch_reach_safe`!
          rw [ite_eq_right hnn]
          have hB3 : bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag
              (bagAdd tc3.bag (bagAdd (bagAdd ex2 ex1) rest))))) =
              bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd envData.bag
                (bagAdd tc3.bag (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest)))) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hB3] at hm3
          have hDecl3 : LiveDeclIn st3.1 decl (.inductDecl lps nP tys isU) :=
            liveDeclInd_mono_on_gi hp03.2
              (heapClosed_reach_gi st.1 (fun q => 0 < rest q)) hReach hDecl
          have hReach3 : HeapReach st3.1
              (fun q => 0 < bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest q) decl :=
            heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq)
              (lkHeapLeOn_reach_mono hp03.2 hReach)
          refine hR.nested_branch_reach_safe hstN hnn hE3 hT3 hDecl3 hReach3 (hDecl' rfl)
            hopsNe hOps3 hm3 fun ok err st4 ex4 env4 tc4 le4 m4 _ _ _ hp4 hE4 _ hm4 => ?_
          have hB4 : bagAdd ex4 (bagAdd env4.bag (bagAdd tc4.bag
              (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest))) =
              bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
                (bagAdd env4.bag (bagAdd tc4.bag rest)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hB4] at hm4
          have hp04 : LkDecodePreservesOn st st4 rest Keep64 :=
            hp03.1.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hRet err le4 st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
              env4 tc4 m4 hp04 hE4 hm4
          | true =>
            simp only [↓reduceIte]
            exact hRet 0#32 le4 st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
              env4 tc4 m4 hp04 hE4 hm4
  · have hScF : isTaggedScalar npp = false := by rw [hScIff]; simp [hSmall]
    rw [hScF]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact hRet 2#32 0#32 st bagEmpty envData indTd m (LkDecodePreservesOn.refl _ _ _) hEnv
      (by rw [bagAdd_empty_left]; exact hm64)

/-- **Complete `SfTcCoreTotalSafe` Snap-In Constructor (`sfTcCoreTotalSafe_of_tc4_and_addInd`):**
combines the 4 cyclic Layer-2 TC entrypoints (`lk_tc_{check,ensure_sort,is_prop,is_def_eq}`) with
`#64`'s `lk_env_add_inductive` engine (`SfAddIndReachMemSafe`), directly constructing `#65`'s
`SfTcCoreTotalSafe` ready to snap into `sfDeclStepTotalSafe_plain_checkDeclHooks` and
`lkSfPlainArenaSpec_univ_total_safe_of_core_leaf`! -/
def sfTcCoreTotalSafe_of_tc4_and_addInd
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    {S_tcCheck S_tcEnsureSort : Spec [i64, i64, i64] [i64]}
    {S_tcIsProp : Spec [i64, i64] [i32]} {S_tcIsDefEq : Spec [i64, i64, i64] [i32]}
    (hChkM : SpecMono S_tcCheck) (hEsM : SpecMono S_tcEnsureSort)
    (hIpM : SpecMono S_tcIsProp) (hDeqM : SpecMono S_tcIsDefEq)
    (hChkHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_check" S_tcCheck)
    (hEsHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_ensure_sort" S_tcEnsureSort)
    (hIpHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_prop" S_tcIsProp)
    (hDeqHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
      "lk_tc_is_def_eq" S_tcIsDefEq)
    (hChkSafe : ∀ {envRaw stRaw tcRaw mrd fuel e lps : BitVec 64} {safety : BitVec 32}
      {eV : LkExpr} {lpsV : List LkName} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 e eV → LiveLpsIn st.1 lps lpsV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) e →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) lps →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 64) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (err' = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcCheck (tcRaw, e, lps, ()) m Q (fun _ _ _ _ => False))
    (hEsSafe : ∀ {envRaw stRaw tcRaw mrd fuel se oe : BitVec 64} {safety : BitVec 32}
      {seV oeV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 se seV → LiveExprIn st.1 oe oeV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) se →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) oe →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 64) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (err' = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcEnsureSort (tcRaw, se, oe, ()) m Q (fun _ _ _ _ => False))
    (hIpSafe : ∀ {envRaw stRaw tcRaw mrd fuel ty : BitVec 64} {safety : BitVec 32}
      {tyV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 ty tyV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) ty →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 32) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcIsProp (tcRaw, ty, ()) m Q (fun _ _ _ _ => False))
    (hDeqSafe : ∀ {envRaw stRaw tcRaw mrd fuel t s : BitVec 64} {safety : BitVec 32}
      {tV sV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 t tV → LiveExprIn st.1 s sV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) t →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) s →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 32) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcIsDefEq (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False))
    {Γc : Env} {allowNested : Bool}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hSub : EnvSub Γc
      (foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
        (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sfIndPreAddIndFns))
    (hAddIndReach : ∀ (envRaw indSt indCtx pM pF : BitVec 64),
      envRaw ≠ 0#64 → indSt ≠ 0#64 → indCtx ≠ 0#64 →
      SfAddIndReachMemSafe Γc allowNested IndStMem NestedStMem rt envRaw indSt indCtx pM pF
        S_st S_noNest S_unif S_indNew) :
    SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt where
  S_tcCheck := S_tcCheck
  S_tcEnsureSort := S_tcEnsureSort
  S_tcIsProp := S_tcIsProp
  S_tcIsDefEq := S_tcIsDefEq
  S_envAddInd := lkEnvAddInductiveMonoSpec Γc
  hChkM := hChkM
  hEsM := hEsM
  hIpM := hIpM
  hDeqM := hDeqM
  hAddIndM := lkEnvAddInductiveMonoSpec_mono Γc
  hChkHas := hChkHas
  hEsHas := hEsHas
  hIpHas := hIpHas
  hDeqHas := hDeqHas
  hAddIndHas := sfCanonΓ3aIndPre_has_env_add_inductive_glue modeV ro hSub
  hChkSafe := hChkSafe
  hEsSafe := hEsSafe
  hIpSafe := hIpSafe
  hDeqSafe := hDeqSafe
  hAddIndSafe := fun hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ =>
    lkEnvAddInductiveSpec_total_safe_reach
      (hAddIndReach _ _ _ _ _ hEnv.1 hTd.1 hctxNe)
      hrtNe hctxNe hopsNe hEnv hTd hDecl hReach hm hQ

/-! ## 4. Reverse Invariant & Lifecycle Bridge (`#65` → `#64`'s `SfTcCoreMemSafe` Fields) -/

/-- Concrete `LkTypeChecker` object footprint for instantiating `#64`'s `SfTcCoreMemSafe.tcObjMem`
using `#65`'s `sfTcMem` and `bagOfTcTmp`! -/
@[expose] def sfGlueTcObjMem (indSt _pool : BitVec 64) (_st : DecodeSt) (tc : BitVec 64)
    (tcBag : Bag) (m : Mem 64) : Prop :=
  ∃ (lh ln lp : BitVec 64) (ds er : BitVec 32) (lps rd mrd fuel : BitVec 64)
    (err pad : BitVec 32) (de1 de2 dnm hooks nms : BitVec 64),
    tcBag = bagOfTcTmp lh de1 de2 dnm ∧
    sfTcMem tc indSt lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms m

theorem sfGlueTcObjMem_fields {indSt pool : BitVec 64} {st : DecodeSt} {tc : BitVec 64}
    {tcBag : Bag} {m : Mem 64} (hm : sfGlueTcObjMem indSt pool st tc tcBag m) :
    ∃ (te : BitVec 32) (R1 R2 : Mem 64 → Prop),
      (cell64 tc indSt ⋆ R1) m ∧ (cell (t := i32) (tc + 72#64) te ⋆ R2) m := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, err, _, _, _, _, _, _, _, hsf⟩
  unfold sfTcMem sfKernelDiagMem at hsf
  exact ⟨err, _, _, by fperm hsf, by fperm hsf⟩

theorem sfGlue_clr_safe {rt pool envRaw indSt indCtx : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (_hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st indSt envRaw indTc)
    (hm : (lkDecodeModel.inv rt st (bagAdd indTc.bag roots) ⋆
      indTc.mem st indSt rt pool envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (indTc' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeTcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTc'.bag roots)) ⋆
        indTc'.mem st' indSt rt pool envRaw ⋆ F) m' → Q () m') :
    lkTcStateClearCachesExtSpec (indSt, ()) m Q (fun _ _ _ _ => False) :=
  sfSafeTc_clearCaches_step hTc hm fun st' ex' indTc' m' hp _ _ hTc' hm' =>
    hQ st' ex' indTc' m' (LkDecodePreservesOn.of_preservesRoots hp) hTc' hm'

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkLeanEnvAddInductiveMonoSpec
#assert_std3 lkLeanEnvAddInductiveMonoSpec_mono
#assert_std3 lkEnvAddInductiveMonoSpec
#assert_std3 lkEnvAddInductiveMonoSpec_mono
#assert_std3 lkEnvAddInductiveMonoSpec_of_raw
#assert_std3 sfIndPreAddIndFns
#assert_std3 sfCanonΓ3aIndPre_has_env_add_inductive_glue
#assert_std3 sfAddIndSafe_of_addIndTotalSafe_direct
#assert_std3 SfAddIndReachMemSafe
#assert_std3 lkEnvAddInductiveSpec_total_safe_reach
#assert_std3 sfTcCoreTotalSafe_of_tc4_and_addInd
#assert_std3 sfGlueTcObjMem
#assert_std3 sfGlueTcObjMem_fields
#assert_std3 sfGlue_clr_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueInd
