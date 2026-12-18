/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track 3B Unified TypeChecker Foundation & Real `SF-2a1`/`SF-2a2` Bridge
(`SingleFile/UnivSingleFileTcBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for the universal
SingleFile soundness assembly (`UnivSingleFile{TcCic,TcDeep,TcDefEq,DeclLoop,TopWp}`):

1. **Unified Heap + Polymorphic-Frame Invariant (`SfUnivTcFrame`, `SfUnivTcCfg`, `sfUnivTcInvH`)**:
   - Backed by `LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cacheAlloc Fr.allocs)`
     (simultaneously supporting `SF-2a1`'s `LkTwoZoneInv`, `SF-2b1`/`SF-2b2`/`SF-2c`'s framed
     scratch buffers, and `SF-C2`'s `lctx.head`-pinned polymorphic `Frame`!).
   - Tracks `LkHeapTcWf cfg.M H`, `LkHeapLevelSizeWf H`, `LkHeapNoNonMissingSyntaxMData H`,
     `LkObjCsSzWf`, and `LkHeapChildrenStuck H` (ensuring `LkHeapNoDanglingH` under `lk_dec`).
   - Proves generic `LkWorklistDropOomSafe` sub-heap preservation (`lkWorklistDropOomSafe_sub_heap`)
     and concrete `sfUnivTcInvH` transitions (`sfUnivTcInvH_wf`, `sfUnivTcInvH_noDangling`,
     `sfUnivTcInvH_mono`, `sfUnivTcInvH_to_liveHeapInv`, `sfUnivTcInvH_ptrs`).
2. **Real Merged `SF-2a1` + `SF-2a2` Zero-Mock Compiled Bridge
   (`SfUnivCompiledCoreSpecs`, `sf2a1_sf2a2_compiled_unified_bridge`)**:
   - Wires `SF-2a1`'s `26` `LkRuntimeCoreSpecs` (`lkUnivRtCoreEnv_specs` /
     `sfLowerCompiledEnv_runtimeSpecs`) AND `SF-2a2`'s `34`-field `SfTcLowerCicEnvBundle`
     (`sfTcLowerCicEnvBundle_compiled`, `(lps, fvSt)`-scoped `SfTcCicInvAt`,
     `sfModeVAccelSound_miss_witness`, `sfMissCodeSpecEnv_mono`) on the **EXACT SAME**
     zero-mock compiled C0/C++0 environment `sfLowerCompiledEnv Ψ` (proven sound against
     `sfLowerCompiledMod` via `sfLowerCompiledEnv_sound`!), plus `SF-2b2`'s `lkDecExtUncondSpec`
     and `LkWhnfRecCompiledSpecs`.
3. **Minimal `SF-2a2` → `SF-C2` Refinement & Edge Adapter (`Sf2a2ToSfC2InvBridge`,
   `Sf2a2MutCastEdgeAdapter`) + `SF-4a` NativeBin Soundness Bridge**:
   - `Sf2a2ToSfC2InvBridge` directly discharges the `8` heap-preserving `SF-2a2` externs
     (`syncEnv`, `isEagerReduce`, `toProjIdx`, `isQuotInit`, `isStrOfList`, `isLetFvar`,
     `isNatZero`, `mapFind_whnf`) from `SF-2a2`'s compiled `SfTcLowerCicEnvBundle`!
   - `Sf2a2MutCastEdgeAdapter` candidly isolates ONLY the `15` mutating / `FreshOwnedH` /
     19-rule-cast edge fields where `SF-2a2`'s `H ⊆_heap H'` meets `SF-C2`'s `BorrowStepH` /
     `FreshOwnedH` / `IsDefEqCastB`, paired with `sfC3AccelSound_of_nativeBin_bounded8` (`SF-4a`
     `lk_sf_native_bin_cb_sound_bounded8` → 19-rule `IsDefEqCastB (fun k => k ≤ 8)`).
4. **19-Rule `IsDefEqCastB` Literal Helpers + Candid `dec_drop_ok` Obstruction**:
   - `EnvLitTypesOkCastB`, `tcInferPostCastB_of_litTypePure`, `denVOfHC_of_noProj`,
   - `sf_c2_dec_drop_noDangling_obstruction`: formal machine-checked obstruction proving why an
     unconstrained 2-node `rc = 1` chain (`p → u`) prevents real C0 `lk_dec` from preserving
     `LkHeapNoDanglingH` under `SF-C2`'s `LkDecDropSafe` alone.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTcBase leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

public section

/-! ## 1. Sub-Heap Preservation Across `LkWorklistDropOomSafe` & Sticky-Root Safety -/

/-- Pointwise sub-heap payload/header-geometry preservation (`H' ⊑_sub H`): every live object in
`H'` already lived in `H` with identical payload, tag, `other`, `csSz`, and `cap`, and every
`lkRcStuckSt` object in `H` survives identically in `H'`. -/
@[expose] def LkSubHeapStuck (H H' : LkHeapMap) : Prop :=
  (∀ p o', H' p = some o' →
    ∃ o, H p = some o ∧ o'.pay = o.pay ∧ o'.hdr.tag = o.hdr.tag ∧
      o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz ∧ o'.cap = o.cap) ∧
  (∀ p o, H p = some o → o.hdr.rc = lkRcStuckSt → H' p = some o)

theorem LkSubHeapStuck.refl (H : LkHeapMap) : LkSubHeapStuck H H :=
  ⟨fun _ o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ho _ => ho⟩

theorem LkSubHeapStuck.trans {H1 H2 H3 : LkHeapMap}
    (h12 : LkSubHeapStuck H1 H2) (h23 : LkSubHeapStuck H2 H3) : LkSubHeapStuck H1 H3 :=
  ⟨fun p o3 h3 =>
    let ⟨o2, h2, a2, b2, c2, d2, e2⟩ := h23.1 p o3 h3
    let ⟨o1, h1, a1, b1, c1, d1, e1⟩ := h12.1 p o2 h2
    ⟨o1, h1, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1⟩,
   fun p o h1 hsk => h23.2 p o (h12.2 p o h1 hsk) hsk⟩

theorem lkDecRc1_stuckSt (hdr : LeanObjHdr) (hsk : hdr.rc = lkRcStuckSt) :
    lkDecRc1 hdr = hdr := by
  unfold lkDecRc1
  rw [hsk, ite_eq_right (by decide), ite_eq_right (by decide)]

theorem lkIncRcN_stuckSt (hdr : LeanObjHdr) (n : Nat) (hsk : hdr.rc = lkRcStuckSt) :
    lkIncRcN hdr n = hdr := by
  unfold lkIncRcN
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right (by simp [hn, hsk]; decide),
      ite_eq_right (by rw [hsk]; decide), ite_eq_left (by rw [hsk]; decide)]

theorem lkSubHeapStuck_erase {H : LkHeapMap} {c : BitVec 64} {eo : LkHeapObj}
    (hc : H c = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true) :
    LkSubHeapStuck H (H.erase c) := by
  refine ⟨fun p o' hp => ?_, fun p o hp hsk => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp [LkHeapMap.erase] at hp
    · simp only [LkHeapMap.erase, hpc, ↓reduceIte] at hp
      exact ⟨o', hp, rfl, rfl, rfl, rfl, rfl⟩
  · have hne : p ≠ c := fun heq => by
      subst heq; rw [hc] at hp; injection hp with h; subst h
      rw [hsk] at hlast; exact absurd hlast (by decide)
    simp [LkHeapMap.erase, hne, hp]

theorem lkSubHeapStuck_freeze {H : LkHeapMap} {c : BitVec 64} {eo : LkHeapObj}
    (hc : H c = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true) :
    LkSubHeapStuck H (H.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) := by
  refine ⟨fun p o' hp => ?_, fun p o hp hsk => ?_⟩
  · by_cases hpc : p = c
    · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact ⟨eo, hc, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
      exact ⟨o', hp, rfl, rfl, rfl, rfl, rfl⟩
  · have hne : p ≠ c := fun heq => by
      subst heq; rw [hc] at hp; injection hp with h; subst h
      rw [hsk] at hlast; exact absurd hlast (by decide)
    simp [LkHeapMap.insert, hne, hp]

theorem lkSubHeapStuck_decSharedAt (H : LkHeapMap) (c : BitVec 64) :
    LkSubHeapStuck H (H.decSharedAt c) := by
  unfold LkHeapMap.decSharedAt
  cases hc : H c with
  | none => exact LkSubHeapStuck.refl H
  | some eo =>
    have hf : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧ (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
        (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
      unfold lkDecRc1; split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun p o' hp => ?_, fun p o hp hsk => ?_⟩
    · by_cases hpc : p = c
      · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact ⟨eo, hc, rfl, hf.1, hf.2.1, hf.2.2, rfl⟩
      · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at hp
        exact ⟨o', hp, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases hpc : p = c
      · subst hpc; rw [hc] at hp; injection hp with h; subst h
        simp [LkHeapMap.insert, lkDecRc1_stuckSt _ hsk]
      · simp [LkHeapMap.insert, hpc, hp]

private theorem lkDecChildOomPost_sub_heap {H0 H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c : BitVec 64} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hsub : LkSubHeapStuck H0 H)
    (h : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c
      (fun H1 Q1 Hq1 => LkSubHeapStuck H0 H1 ∧ P H1 Q1 Hq1) := by
  unfold LkDecChildOomPost at h ⊢
  split at h
  · rename_i hsc; rw [ite_eq_left hsc]; exact ⟨hsub, h⟩
  · rename_i hsc; rw [ite_eq_right hsc]
    simp only [LkPersistMap.empty] at h ⊢
    cases hc : H c with
    | none => rw [hc] at h; exact False.elim h
    | some eo =>
      rw [hc] at h; dsimp only at h ⊢
      split at h
      · rename_i hlast; rw [ite_eq_left hlast]
        exact ⟨⟨hsub.trans (lkSubHeapStuck_erase hc hlast), h.1⟩,
               ⟨hsub.trans (lkSubHeapStuck_freeze hc hlast), h.2⟩⟩
      · rename_i hlast; rw [ite_eq_right hlast]
        exact ⟨hsub.trans (lkSubHeapStuck_decSharedAt H c), h⟩

private theorem lkDecChildrenOomPost_sub_heap {H0 : LkHeapMap} :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkSubHeapStuck H0 H →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs
        (fun H1 Q1 Hq1 => LkSubHeapStuck H0 H1 ∧ P H1 Q1 Hq1)
  | [], _, _, _, _, hsub, h => ⟨hsub, h⟩
  | c :: cs, _, _, _, _, hsub, h => by
    unfold LkDecChildrenOomPost at h ⊢
    have h1 := lkDecChildOomPost_sub_heap hsub h
    refine lkDecChildOomPost_mono h1 fun H1 Q1 Hq1 ⟨hsub1, hrest⟩ =>
      lkDecChildrenOomPost_sub_heap hsub1 hrest
where
  lkDecChildOomPost_mono {H Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
      (h : LkDecChildOomPost H Hq LkPersistMap.empty Q c P1)
      (himp : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
      LkDecChildOomPost H Hq LkPersistMap.empty Q c P2 := by
    unfold LkDecChildOomPost at h ⊢
    split at h
    · rename_i hsc; rw [ite_eq_left hsc]; exact himp _ _ _ h
    · rename_i hsc; rw [ite_eq_right hsc]
      simp only [LkPersistMap.empty] at h ⊢
      cases hc : H c with
      | none => rw [hc] at h; exact False.elim h
      | some eo =>
        rw [hc] at h; dsimp only at h ⊢
        split at h
        · rename_i hlast; rw [ite_eq_left hlast]
          exact ⟨himp _ _ _ h.1, himp _ _ _ h.2⟩
        · rename_i hlast; rw [ite_eq_right hlast]; exact himp _ _ _ h

private theorem lkDecChildrenOomPost_mono_pub {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {cs : List (BitVec 64)} {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P1)
    (himp : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P2 := by
  induction cs generalizing H Q Hq with
  | nil => exact himp _ _ _ h
  | cons c cs ih =>
    unfold LkDecChildrenOomPost at h ⊢
    exact lkDecChildrenOomPost_sub_heap.lkDecChildOomPost_mono h
      fun H1 Q1 Hq1 hrest => ih hrest

/-- Every terminal heap `H'` reached by `LkWorklistDropOomSafe` satisfies `LkSubHeapStuck H0 H'`
(preserving every object's payload/tag/other/csSz/cap AND keeping every `lkRcStuckSt` object alive
identically in `H'`!). -/
theorem lkWorklistDropOomSafe_sub_heap {H0 : LkHeapMap} {PostH : LkHeapMap → Prop} :
    ∀ {steps : Nat} {cur : BitVec 64} {eo : LkHeapObj} {H Hq : LkHeapMap} {Q : List (BitVec 64)},
      LkSubHeapStuck H0 H →
      LkWorklistDropOomSafe LkPersistMap.empty PostH steps cur eo H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => LkSubHeapStuck H0 H' ∧ PostH H') steps cur eo H Q Hq
  | 0, _, _, _, _, _, hsub, h =>
    lkDecChildrenOomPost_mono_pub (lkDecChildrenOomPost_sub_heap hsub h)
      fun _ _ _ ⟨hsub1, hq, hqe, hp⟩ => ⟨hq, hqe, hsub1, hp⟩
  | _ + 1, _, _, _, _, _, hsub, h =>
    lkDecChildrenOomPost_mono_pub (lkDecChildrenOomPost_sub_heap hsub h)
      fun _ _ _ ⟨hsub1, hstep⟩ =>
        hstep.elim
          (fun ⟨hq, hqe, hp⟩ => Or.inl ⟨hq, hqe, hsub1, hp⟩)
          (fun ⟨Q1', nxt, o_nxt, hQ1, hget, hrec⟩ =>
            Or.inr ⟨Q1', nxt, o_nxt, hQ1, hget, lkWorklistDropOomSafe_sub_heap hsub1 hrec⟩)

/-- Every child pointer of every live object in `H` is null, a tagged scalar, or an immortal
`lkRcStuckSt` object (automatically guaranteeing `LkHeapNoDanglingH H` AND preserving it across
arbitrary `lk_dec` / `lk_inc` transitions!). -/
@[expose] def LkHeapChildrenStuck (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → ∀ c ∈ o.pay.children,
    c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ co, H c = some co ∧ co.hdr.rc = lkRcStuckSt

theorem lkHeapChildrenStuck_noDangling {H : LkHeapMap} (h : LkHeapChildrenStuck H) :
    LkHeapNoDanglingH H :=
  fun p o hp c hc =>
    (h p o hp c hc).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨co, hco, _⟩ =>
      Or.inr (Or.inr ⟨co, hco⟩)

theorem lkHeapChildrenStuck_of_sub {H H' : LkHeapMap}
    (h : LkHeapChildrenStuck H) (hsub : LkSubHeapStuck H H') :
    LkHeapChildrenStuck H' := fun p o' hp' c hc => by
  obtain ⟨o, ho, hpay, _, _, _, _⟩ := hsub.1 p o' hp'
  rw [hpay] at hc
  rcases h p o ho c hc with rfl | hsc | ⟨co, hco, hsk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨co, hsub.2 c co hco hsk, hsk⟩)

theorem lkHeapChildrenStuck_incAtN {H : LkHeapMap} (h : LkHeapChildrenStuck H)
    (o : BitVec 64) (n : Nat) : LkHeapChildrenStuck (H.incAtN o n) := by
  intro p op hp c hc
  unfold LkHeapMap.incAtN at hp
  have hmem : ∃ o0, H p = some o0 ∧ op.pay = o0.pay := by
    cases ho : H o with
    | none => rw [ho] at hp; exact ⟨op, hp, rfl⟩
    | some obj =>
      rw [ho] at hp
      by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact ⟨obj, ho, rfl⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact ⟨op, hp, rfl⟩
  obtain ⟨o0, ho0, hpay⟩ := hmem
  rw [hpay] at hc
  rcases h p o0 ho0 c hc with rfl | hsc | ⟨co, hco, hsk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · right; right; refine ⟨co, ?_, hsk⟩
    unfold LkHeapMap.incAtN
    cases ho : H o with
    | none => exact hco
    | some obj =>
      by_cases hcoEq : c = o
      · subst hcoEq; rw [ho] at hco; injection hco with hEq; subst hEq
        simp [LkHeapMap.insert, lkIncRcN_stuckSt _ n hsk]
      · simp [LkHeapMap.insert, hcoEq, hco]

theorem lkSubHeapStuck_preserves_wf {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hwf : LkHeapWf H) : LkHeapWf H' :=
  fun p o' hp' => let ⟨o, ho, _⟩ := hsub.1 p o' hp'; hwf p o ho

theorem lkSubHeapStuck_preserves_csSz {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) : ∀ p o', H' p = some o' → LkObjCsSzWf o' := by
  intro p o' hp' objs sc hpay'
  obtain ⟨o, ho, hpay, _, _, hcsEq, hcapEq⟩ := hsub.1 p o' hp'
  rw [hcsEq, hcapEq]; exact hcs p o ho objs sc (hpay.symm.trans hpay')

theorem lkSubHeapStuck_preserves_tcWf {M : Nat} {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hnd' : LkHeapNoDanglingH H') (hwf : LkHeapTcWf M H) : LkHeapTcWf M H' := by
  have hrev : LkHeapMono H' H := fun p o' hp' =>
    let ⟨o, ho, hpay, ht, hoth, _, _⟩ := hsub.1 p o' hp'
    ⟨o, ho, ht.symm, hoth.symm, hpay.symm⟩
  refine ⟨fun p o' ma ms md ls lc hp' hpay' => ?_, hnd',
    fun p e he => hwf.2.2 p e (lkExpr_realizes_mono hrev he)⟩
  obtain ⟨o, ho, hpay, _, _, _, _⟩ := hsub.1 p o' hp'
  exact hwf.1 p o ma ms md ls lc ho (hpay.symm.trans hpay')

theorem lkSubHeapStuck_preserves_levelSizeWf {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hlsw : LkHeapLevelSizeWf H) : LkHeapLevelSizeWf H' := by
  have hrev : LkHeapMono H' H := fun p o' hp' =>
    let ⟨o, ho, hpay, ht, hoth, _, _⟩ := hsub.1 p o' hp'
    ⟨o, ho, ht.symm, hoth.symm, hpay.symm⟩
  exact fun p u hu => hlsw p u (lkLevel_realizes_mono hrev hu)

theorem lkSubHeapStuck_preserves_noSyn {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hns : LkHeapNoNonMissingSyntaxMData H) : LkHeapNoNonMissingSyntaxMData H' :=
  lkHeapNoNonMissingSyntaxMData_mono hsub.1 hns

theorem lkSubHeapStuck_preserves_explicitLevels {H H' : LkHeapMap} (hsub : LkSubHeapStuck H H')
    (hexp : ∀ p u, LiveLevelIn H p u → lkLevelIsExplicit u) :
    ∀ p u, LiveLevelIn H' p u → lkLevelIsExplicit u := by
  have hrev : LkHeapMono H' H := fun p o' hp' =>
    let ⟨o, ho, hpay, ht, hoth, _, _⟩ := hsub.1 p o' hp'
    ⟨o, ho, ht.symm, hoth.symm, hpay.symm⟩
  exact fun p u hu => hexp p u (lkLevel_realizes_mono hrev hu)

/-! ## 2. Unified Heap + Polymorphic-Frame Invariant (`SfUnivTcFrame`, `sfUnivTcInvH`) -/

/-- Unified polymorphic caller frame threaded through `SF-C2`'s `TcLower{Cic,Deep,DefEq}InvH`:
- `allocs`: scratch `AllocMap` for `u64VecMem` / `objVecMem` buffers inside `LkTwoZoneExtInv`,
- `mem`: caller separation-logic frame (framing scratch buffers + outer caller state),
- `lctxHead`: pinned `tc->lctx.head` (discharging `TcLowerCicInvH.inv_lctx_save` across `Δ`!). -/
structure SfUnivTcFrame where
  allocs        : AllocMap
  mem           : Mem 64 → Prop
  allocs_framed : LkExtFramed allocs mem
  lctxHead      : BitVec 64

/-- Immutable configuration for `sfUnivTcInvH` (unifying `SF-2a1`/`2b2`/`2d`/`C2`). -/
structure SfUnivTcCfg where
  env                : SpecVEnv
  lkenv              : LkEnv
  tc                 : BitVec 64
  st                 : BitVec 64
  rt                 : BitVec 64
  pool               : BitVec 64
  envP               : BitVec 64
  M                  : Nat
  cacheAllocs        : AllocMap
  stTail             : LkHeapMap → Mem 64 → Prop
  cacheAllocs_framed : ∀ H, LkExtFramed cacheAllocs (stTail H)
  stTail_stuck       : ∀ {H H' mTail}, LkSubHeapStuck H H' → stTail H mTail → stTail H' mTail
  stTail_mono        : ∀ {H H' mTail}, H ⊆_heap H' → stTail H mTail → stTail H' mTail
  F                  : Mem 64 → Prop

/-- All stored heap pointers in `lkEnvLiveMem`, `tc.lctx.head`, and `tc.lparams` (and their
reachable descendants) are scalar/null or immortal `lkRcStuckSt` objects. -/
@[expose] def LkAllReachStuck (H : LkHeapMap) (R : BitVec 64 → Prop) : Prop :=
  ∀ q o, HeapReach H R q → H q = some o → o.hdr.rc = lkRcStuckSt

theorem lkAllReachStuck_heapLeOn {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hsk : LkAllReachStuck H R) (hsub : LkSubHeapStuck H H') :
    LkHeapLeOn (HeapReach H R) H H' := fun p o hR ho =>
  ⟨o, hsub.2 p o ho (hsk p o hR ho), rfl, rfl, rfl, rfl⟩

/-- Unified heap+frame TypeChecker invariant backed by `LkTwoZoneExtInv` (`SF-2b2` / `SF-2a1`),
`LkHeapWf`, `LkHeapNoDanglingH`, `LkHeapTcWf`, `LkHeapLevelSizeWf`,
`LkHeapNoNonMissingSyntaxMData`, exact `120` B `LkTypeChecker` (`lkTcFieldsMem`), `24` B
`LkTcState` header (`lkTcStateHdrMem`), `lkEnvLiveMem`, composable `cfg.stTail`, and pinned
`sh = Fr.lctxHead` (supporting arbitrary multi-node `rc = 1#32` chains from `lk_lit_type`,
`lk_level_mk_succ`, `lk_expr_mk_sort`, and `lk_lctx_push`!). -/
@[expose] def sfUnivTcInvH (cfg : SfUnivTcCfg) (H : LkHeapMap) (Fr : SfUnivTcFrame)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  cfg.tc + 8#64 ≠ 0#64 ∧
  LkHeapWf H ∧
  LkHeapNoDanglingH H ∧
  LkHeapTcWf cfg.M H ∧
  LkHeapLevelSizeWf H ∧
  LkHeapNoNonMissingSyntaxMData H ∧
  (∀ p u, LiveLevelIn H p u → lkLevelIsExplicit u) ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  ∃ (sh sn lctxPool lp rd maxRd fl diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64)
    (defSafety er err diagPad : BitVec 32),
    sh = Fr.lctxHead ∧
    fl.toNat ≤ k ∧
    LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ ∧
    LiveLpsIn H lp lps ∧
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cfg.cacheAllocs Fr.allocs) ⋆
     lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
     lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool defSafety er lp rd maxRd fl
       err diagPad diagE1 diagE2 diagNm hooks natMaxSize ⋆
     lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
     cfg.stTail H ⋆ cfg.F ⋆ Fr.mem) m

theorem sfUnivTcInvH_extFramed (cfg : SfUnivTcCfg) (Fr : SfUnivTcFrame) (H : LkHeapMap)
    (P : Mem 64 → Prop) :
    LkExtFramed (allocMapUnion cfg.cacheAllocs Fr.allocs) (P ⋆ cfg.stTail H ⋆ cfg.F ⋆ Fr.mem) := by
  intro q c hqc mR hmR
  unfold allocMapUnion at hqc
  cases hc : cfg.cacheAllocs q with
  | some d =>
    rw [hc, Option.some.injEq] at hqc; subst hqc
    obtain ⟨m1, m2, hu, _, hm1, _⟩ :=
      sep_iff.mp (by fperm hmR : (cfg.stTail H ⋆ (P ⋆ cfg.F ⋆ Fr.mem)) mR)
    rw [← hu]
    exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (cfg.cacheAllocs_framed H q d hc m1 hm1))
  | none =>
    rw [hc] at hqc
    obtain ⟨m1, m2, hu, _, hm1, _⟩ :=
      sep_iff.mp (by fperm hmR : (Fr.mem ⋆ (P ⋆ cfg.stTail H ⋆ cfg.F)) mR)
    rw [← hu]
    exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (Fr.allocs_framed q c hqc m1 hm1))

theorem sfUnivTcInvH_mono {cfg : SfUnivTcCfg} {H : LkHeapMap} {Fr : SfUnivTcFrame}
    {Δ : VLCtx} {lps : List LkName} {k1 k2 : Nat} {m : Mem 64}
    (hk : k1 ≤ k2) (hm : sfUnivTcInvH cfg H Fr Δ lps k1 m) :
    sfUnivTcInvH cfg H Fr Δ lps k2 m := by
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, hfl, hch, hlp, hsep⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, Nat.le_trans hfl hk, hch, hlp, hsep⟩

theorem sfUnivTcInvH_wf {cfg H Fr Δ lps k m} (hm : sfUnivTcInvH cfg H Fr Δ lps k m) :
    LkHeapWf H := hm.2.1

theorem sfUnivTcInvH_noDangling {cfg H Fr Δ lps k m} (hm : sfUnivTcInvH cfg H Fr Δ lps k m) :
    LkHeapNoDanglingH H := hm.2.2.1

theorem sfUnivTcInvH_mdata_le {cfg H Fr Δ lps k m p eE}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (hd : LiveExprIn H p eE) :
    lkMDataDepth eE ≤ cfg.M := (hm.2.2.2.1.2.2 p eE hd).1

theorem sfUnivTcInvH_to_liveHeapInv {cfg H Fr Δ lps k m}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, _, _, _, _, _, _, hcs,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
  exact lkTwoZoneExtInv_to_liveHeapInv hcs (by fperm hsep)

theorem sfUnivTcInvH_ptrs {cfg H Fr Δ lps k m} (hm : sfUnivTcInvH cfg H Fr Δ lps k m) :
    (∃ R1, (cell64 cfg.tc cfg.st ⋆ R1) m) ∧
    (∃ R2, (cell64 cfg.st cfg.rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (cfg.st + 8#64) cfg.pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64) := by
  rcases hm with ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
  have henvNe : cfg.envP ≠ 0#64 := by
    obtain ⟨m1, _, _, _, he, _⟩ := sep_iff.mp (by fperm hsep :
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆ _) m)
    exact he.1
  unfold lkTcFieldsMem lkTcStateHdrMem at hsep
  exact ⟨⟨_, by fperm hsep⟩, ⟨_, by fperm hsep⟩, ⟨_, by fperm hsep⟩,
    ⟨cfg.envP, _, by fperm hsep, henvNe⟩⟩

/-! ## 3. Unified Real Compiled-C0 Core Spec Bundle (`SfUnivCompiledCoreSpecs`) -/

/-- Exact bundle of real compiled-C0 FrameCalc specs (`SF-2a1` `248`-fn `lkUnivRtCoreEnv_specs` +
`SF-2b2` unconditional OOM-safe `lkDecExtUncondSpec` + `40`-fn `LkWhnfRecCompiledSpecs`)! -/
structure SfUnivCompiledCoreSpecs (Γext : Env) : Prop where
  rtCore : LkRuntimeCoreSpecs Γext
  decExt : Γext.Has "lk_dec" lkDecExtUncondSpec
  whnfRec : LkWhnfRecCompiledSpecs Γext

/-! ## 4. Real Merged `SF-2a1` + `SF-2a2` Unified Compiled Bridge & Minimal Cast/Mut Edge Adapter -/

/-- **Real Merged `SF-2a1` + `SF-2a2` Zero-Mock Compiled Bridge
(`sf2a1_sf2a2_compiled_unified_bridge`):**
Simultaneously discharges on the **EXACT SAME** closed zero-mock compiled C0/C++0 environment
`sfLowerCompiledEnv Ψ`:
1. `sfLowerCompiledEnv_sound ro Ψ hΨm` (real `Func.wpRoInd` against `sfLowerCompiledMod`),
2. ALL `26` `SF-2a1` `LkRuntimeCoreSpecs` (`sfLowerCompiledEnv_runtimeSpecs Ψ`),
3. ALL `34` `SF-2a2` `SfTcLowerCicEnvBundle` fields (`11` structural invariants + `23`
   `Env`/`State`/`HashMap`/`PSet`/`LocalCtx`/`AccelHook`/`LitType`/`Unfold` externs on
   `(lps, fvSt)`-scoped `SfTcCicInvAt` via `sfTcLowerCicEnvBundle_compiled hMeta`),
4. `sfMissCodeSpecEnv_mono` & `sfModeVAccelSound_miss_witness` (Mode-V callback witness). -/
theorem sf2a1_sf2a2_compiled_unified_bridge (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨm : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv) (hMeta : SfTcCicEnvMeta env lkenv) :
    (∀ fn as bs xs m Q X, sfLowerCompiledEnv Ψ fn as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns, f.name = fn ∧
        ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfLowerCompiledEnv Ψ) Ψ f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X) ∧
    LkRuntimeCoreSpecs (sfLowerCompiledEnv Ψ) ∧
    SfTcLowerCicEnvBundle cfg env lkenv Ψ (sfLowerCompiledEnv Ψ) ∧
    (∀ p as bs, Env.QuotProofs.SpecMono (sfMissCodeSpecEnv p as bs)) :=
  ⟨fun fn as bs xs m Q X h => sfLowerCompiledEnv_sound ro Ψ hΨm fn as bs xs m Q X h,
    sfLowerCompiledEnv_runtimeSpecs Ψ,
    sfTcLowerCicEnvBundle_compiled hMeta,
    sfMissCodeSpecEnv_mono⟩

/-- Minimal same-heap invariant refinement connecting `SF-C2`'s `invH` to `SF-2a2`'s real
`(lps, fvSt)`-scoped `SfTcCicInvAt`, directly discharging ALL `8` heap-preserving `SF-2a2`
externs (`syncEnv`, `isEagerReduce`, `toProjIdx`, `isQuotInit`, `isStrOfList`, `isLetFvar`,
`isNatZero`, `mapFind_whnf`) with ZERO `∀ S` over-quantification! -/
structure Sf2a2ToSfC2InvBridge (Frame : Type) (cfg2a2 : SfTcConfig) (env : SpecVEnv)
    (lkenv : LkEnv) (Ψ : CodeSpecEnv)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) : Prop where
  to_2a2 : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    ∃ fvSt, SfTcCicInvAt cfg2a2 env lkenv Ψ fvSt H Δ lps k m ∧
      UnivTcCicRuntimeWpBase.LkNoNonMissingSyntaxMData (LiveNatIn H) m ∧
      (∀ m', SfTcCicInvAt cfg2a2 env lkenv Ψ fvSt H Δ lps k m' → invH H Fr Δ lps k m')

/-- Candid `15`-field mutating / `FreshOwnedH` / 19-rule-cast edge adapter isolating ONLY the
`15` `SF-2a2` externs whose `SF-C2` signature adds `BorrowStepH` / `FreshOwnedH` / 19-rule
`IsDefEqCastB` / `mapFind_infer_sort_sound` beyond `SF-2a2`'s `SfTcLowerCicEnvBundle`
(`syncEnv`, `isEagerReduce`, `toProjIdx`, `isQuotInit`, `isStrOfList`, `isLetFvar`, `isNatZero`,
`mapFind_whnf` are wired directly from `SF-2a2`'s compiled `SfTcLowerCicEnvBundle`!). -/
structure Sf2a2MutCastEdgeAdapter (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  setErr_ok : ∀ H S Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  mapInsert_ok : ∀ H S Fr Δ lps k mp kE kEE val valE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H kE kEE → LiveExprIn H val valE →
    ((mp = st + 40#64 ∧ okV lps ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
     (mp = st + 64#64 ∧
        ((okV lps ∧ TcInferPostCastB InBound bud env oc lkenv lps v H Δ kEE val) ∨
         ∃ uE u', lkStripMData kEE = .sort uE ∧ lkLevelToVLevel lps uE = some u' ∧
           LiveExprIn H val (.sort (.succ uE)))) ∨
     ((mp = st + 88#64 ∨ mp = st + 112#64) ∧ okV lps ∧
        ∃ e' r' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ kE e' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ val r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, val, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ H S Fr Δ lps k ps a aE b bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    ((ps = st + 160#64 ∧ okV lps ∧
        ∃ a' b' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ a a' ∧
          denVOfHC InBound bud env oc lkenv lps v H Δ b b' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) ∨
     ps = st + 184#64) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ H Fr Δ lps k nb m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') →
      Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ H Fr Δ lps k e id m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveExprIn H e (.fvar id) →
    (∀ d m', invH H Fr Δ lps k m' →
      (d ≠ 0#64 → ∀ k1 m1 (Q1 : Post t1), invH H Fr Δ lps k1 m1 →
        (∀ ty m2, invH H Fr Δ lps k1 m2 →
          TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.fvar id) ty →
          Q1 (ty, ()) m2) →
        Γext "lk_ctor_get" [i64, i32] t1 (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') →
    Γext "lk_lctx_find_decl_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ H S Fr Δ lps k e e' m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') →
      Q (r, ()) m') →
    Γext "lk_lctx_whnf_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sort_sound : ∀ H S Fr Δ lps k e eE uE m (Q : Post t1),
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE → lkStripMData eE = .sort uE →
    (∀ hit H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → LiveExprIn H' hit (.sort (.succ uE))) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1 (rt, pool, st + 64#64, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ nxt H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (nxt ≠ 0#64 → FreshOwnedH H H' S nxt ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (nxt, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  accel_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ ar H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ar ≠ 0#64 → FreshOwnedH H H' S ar ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (ar, ()) m') →
    Γext "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ H S Fr Δ lps k e eE m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' A, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') →
    Γext "lk_tc_is_nat_succ" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]), okV lps →
    invH H Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 → e' = vBoolCtor true) → Q (r, ()) m') →
    Γext "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE → lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    Γext "lk_expr_map_find" t4 t1
      (rt, pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q (fun _ _ _ _ => False)
  psetContains_defEq_sound : ∀ H S Fr Δ lps k a b a' b' A m (Q : Post [i32]), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
    denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
    (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A ∨
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' A) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) →
      Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, st + 160#64, a, b, ()) m Q
      (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ H S Fr Δ lps k e e' A m (Q : Post t1), okV lps →
    invH H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
      Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)

/-- **`SF-4a` / `SF-C3a` NativeBin → 19-Rule `IsDefEqCastB` Soundness Bridge
(`sfC3AccelSound_of_nativeBin_bounded8`):**
Directly embeds `SF-4a`'s `lk_sf_native_bin_cb_sound_bounded8` (`IsDefEqB (fun k => k ≤ 8)`) into
19-rule `IsDefEqCastB (fun k => k ≤ 8) bud env oc` via `isDefEqB_to_castB` + `defeq_cast`,
discharging `accel_sound`'s typing conclusion for ANY `bin ∈ bins` (e.g., `bv_solve_bytes_buf`,
`cec_check_bytes`, `cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`,
`order_check_unsat_bytes`)! -/
theorem sfC3AccelSound_of_nativeBin_bounded8
    {ns : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {bins : List VerifiedNativeBin}
    {lkenv : LkEnv} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3B (fun k => k ≤ 8) bud env)
    (hpin : LkEnvPinnedForNativeBins ns C bins (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) ns C bins bud env)
    {bin : VerifiedNativeBin} (hbin : bin ∈ bins)
    {b0 b1 : ByteArray} {workCap : Nat} {h : LkExpr} {rc : UInt64}
    (hgate : lkQbe3ProofGateB8 bud env lkenv true h
      (lkMkNbExpectedSingletonType ns C bin b0 b1 workCap))
    (hrc_exec : ∀ hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem)
    (hhWf : ∀ h', TrExprS env lkenv [] .empty h h' → h'.WF 0 0) :
    ∃ (hwpSem : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap)) (h' : VExpr),
      rc = evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwpSem ∧
      TrExprS env lkenv [] .empty h h' ∧
      (∀ (U : Nat) (v : Nat → Nat) (A : VExpr),
        HasTypeCastB (fun k => k ≤ 8) bud env oc U v []
          (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v []
          (vMkEvalNativeBinRcApp C bin b0 b1 workCap h') (C.vUInt64 rc) A) := by
  obtain ⟨hwpSem, h', hrcEq, htrH, hdefB, _, _⟩ :=
    lk_sf_native_bin_cb_sound_bounded8 hwf hpin hfaith hbin hgate hrc_exec hhWf
  exact ⟨hwpSem, h', hrcEq, htrH, fun U v A hT =>
    .defeq_cast (isDefEqB_to_castB (hdefB U v)) hT⟩

/-! ## 5. Bounded-Universe 19-Rule ↔ 13-Rule Bridge (`[P0-1]` `SfCastB13Bridge`) -/

/-- Term-level universe & budget guard on `VExpr`: every `.sort u` inside a term satisfies
`InBound (u.eval v + 1)` (matching `LkExprLevelsBound` and `IsDefEqCastB.sort`) and every
`.const nm us` satisfies `bud.okConst nm (us.map (VLevel.eval v))`. At `InBound := (· ≤ 8)`,
`Sort 0..7` are admitted as terms while `Sort 8` (`9 ≤ 8`) is cleanly excluded! -/
@[expose] def VExprTermLevelsOk (InBound : Nat → Prop) (bud : VBudget) (v : Nat → Nat) :
    VExpr → Prop
  | .bvar _ => True
  | .sort u => InBound (u.eval v + 1)
  | .const nm us => bud.okConst nm (us.map (VLevel.eval v))
  | .app f a => VExprTermLevelsOk InBound bud v f ∧ VExprTermLevelsOk InBound bud v a
  | .lam d b => VExprTermLevelsOk InBound bud v d ∧ VExprTermLevelsOk InBound bud v b
  | .forallE d b => VExprTermLevelsOk InBound bud v d ∧ VExprTermLevelsOk InBound bud v b

/-- Type-level universe & budget guard on `VExpr`: every `.sort u` inside a type satisfies
`InBound (u.eval v)` (admitting `Sort 8` as the type of `Sort 7`, while excluding `Sort 9`!). -/
@[expose] def VExprTypeLevelsOk (InBound : Nat → Prop) (bud : VBudget) (v : Nat → Nat) :
    VExpr → Prop
  | .bvar _ => True
  | .sort u => InBound (u.eval v)
  | .const nm us => bud.okConst nm (us.map (VLevel.eval v))
  | .app f a => VExprTypeLevelsOk InBound bud v f ∧ VExprTypeLevelsOk InBound bud v a
  | .lam d b => VExprTypeLevelsOk InBound bud v d ∧ VExprTypeLevelsOk InBound bud v b
  | .forallE d b => VExprTypeLevelsOk InBound bud v d ∧ VExprTypeLevelsOk InBound bud v b

theorem vExprTermLevelsOk_top (v : Nat → Nat) :
    ∀ e : VExpr, VExprTermLevelsOk (fun _ => True) VBudget.top v e
  | .bvar _ | .sort _ => trivial
  | .const _ _ => trivial
  | .app f a => ⟨vExprTermLevelsOk_top v f, vExprTermLevelsOk_top v a⟩
  | .lam d b => ⟨vExprTermLevelsOk_top v d, vExprTermLevelsOk_top v b⟩
  | .forallE d b => ⟨vExprTermLevelsOk_top v d, vExprTermLevelsOk_top v b⟩

theorem vExprTypeLevelsOk_top (v : Nat → Nat) :
    ∀ e : VExpr, VExprTypeLevelsOk (fun _ => True) VBudget.top v e
  | .bvar _ | .sort _ => trivial
  | .const _ _ => trivial
  | .app f a => ⟨vExprTypeLevelsOk_top v f, vExprTypeLevelsOk_top v a⟩
  | .lam d b => ⟨vExprTypeLevelsOk_top v d, vExprTypeLevelsOk_top v b⟩
  | .forallE d b => ⟨vExprTypeLevelsOk_top v d, vExprTypeLevelsOk_top v b⟩

/-- Heap-scoped bounded-universe invariant on `H`: every live `LkExpr` in `H` satisfies
`LkExprLevelsBound InBound bud env lps v eE`, AND every bare/mdata-wrapped `.sort uE` in `H`
satisfies `InBound (u'.eval v + 2)` (matching `SF-C2`'s `TcInferPreCastB`!). At `InBound :=
(· ≤ 8)`, every heap with `Sort 0..6` (including `defP0`, `False`, `Nat`, `bs_kissat`) satisfies
this constructively — NEVER claiming `9 ≤ 8`! -/
@[expose] def LkHeapLevelsBound (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) : Prop :=
  ∀ p eE, LiveExprIn H p eE →
    LkExprLevelsBound InBound bud env lps v eE ∧
    (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2))

/-- Unconditional 13-rule → unbounded 19-rule embedding (`InBound := fun _ => True, bud :=
VBudget.top`, zero assumptions). -/
theorem isDefEq_to_castB_top_pub {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqCastB (fun _ => True) VBudget.top env oc U v Γ e1 e2 A := by
  induction h with
  | bvar hlt => exact .bvar hlt
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq trivial
  | constDF hc h1 h2 hw1 hw2 heq => exact .constDF hc h1 h2 hw1 hw2 heq trivial
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF trivial ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF trivial trivial ihA ihB
  | defeq _ _ ihT ihE => exact .defeq trivial ihT ihE
  | beta _ _ _ ihA ihb iha => exact .beta trivial ihA ihb iha
  | eta _ _ ihf ihA => exact .eta trivial ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hd hlen hwf => exact .extra hd hlen hwf trivial

/-- **`[P0-1]` Contradiction-Free 19-Rule `IsDefEqCastB` ↔ 13-Rule `VEnv.IsDefEq` Bridge:**
Every bounded-universe obligation is **strictly gated** by `VExprTermLevelsOk` /
`VExprTypeLevelsOk` / `LkExprLevelsBound` (NEVER claiming unconditional
`∀ u', InBound (u'.eval v + 1)` or global `∀ eE, LkExprLevelsBound ... eE`!). `Sort 8 → 9 ≤ 8` is
excluded at `InBound := (· ≤ 8)`, and at `InBound := (fun _ => True), bud := VBudget.top` all
boundedness fields are proved unconditionally! -/
structure SfCastB13Bridge (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  to13 : ∀ {U Γ e1 e2 A},
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A → env.IsDefEq U Γ e1 e2 A
  of13 : ∀ {U Γ e1 e2 A},
    VExprTermLevelsOk InBound bud v e1 →
    VExprTermLevelsOk InBound bud v e2 →
    VExprTypeLevelsOk InBound bud v A →
    env.IsDefEq U Γ e1 e2 A →
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A
  hasType_type_levels_ok : ∀ {U Γ e A},
    VExprTermLevelsOk InBound bud v e →
    env.HasType U Γ e A →
    VExprTypeLevelsOk InBound bud v A
  tr_term_levels_ok : ∀ {lps Δ eE e'},
    LkExprLevelsBound InBound bud env lps v eE →
    TrExprS env lkenv lps Δ eE e' →
    VExprTermLevelsOk InBound bud v e'
  castB_term_levels_ok : ∀ {U Γ e1 e2 A},
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A →
    VExprTermLevelsOk InBound bud v e1 ∧ VExprTermLevelsOk InBound bud v e2
  tr_term_levels_ok_of_hasTypeCastB : ∀ {lps Δ eE e1 e2 T},
    TrExprS env lkenv lps Δ eE e1 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T →
    TrExprS env lkenv lps Δ eE e2 →
    VExprTermLevelsOk InBound bud v e2
  tcCheckRule_to_castB_live : ∀ {lps Δ eE rE},
    LkExprLevelsBound InBound bud env lps v eE →
    LkExprLevelsBound InBound bud env lps v rE →
    TcCheckRule env lkenv lps Δ eE rE →
    TcCheckRuleCastB InBound bud env oc lkenv lps v Δ eE rE
  tcCheckRule_app_to_castB : ∀ {lps Δ fE aE rE f' a' A' A2' B' u},
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
    LkExprLevelsBound InBound bud env lps v rE →
    TcCheckRule env lkenv lps Δ (.app fE aE) rE →
    TcCheckRuleCastB InBound bud env oc lkenv lps v Δ (.app fE aE) rE
  coh_of_live : ∀ {H lps Δ p eE e'},
    LiveExprIn H p eE → lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE
  lc_of_live : ∀ {H lps Δ p eE e'},
    LiveExprIn H p eE → TrExprS env lkenv lps Δ eE e' → lkExprLC eE
  trProj_inner_cast : ∀ {U Γ sn idx inner c innerTy innerTyB proj projTy},
    TrProj env lkenv U Γ sn idx inner innerTy proj projTy →
    env.IsDefEq U Γ inner c innerTyB → env.IsDefEq U Γ inner c innerTy
  trProj_castB : ∀ {U Γ sn idx inner innerTy c proj projTy T},
    VExprTermLevelsOk InBound bud v c →
    TrProj env lkenv U Γ sn idx inner innerTy proj projTy →
    env.IsDefEq U Γ inner c innerTy →
    env.HasType U Γ proj T →
    IsDefEqCastB InBound bud env oc U v Γ inner c innerTy ∧
    HasTypeCastB InBound bud env oc U v Γ proj T

theorem SfCastB13Bridge.hasType_to13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v) {U Γ e A}
    (h : HasTypeCastB InBound bud env oc U v Γ e A) : env.HasType U Γ e A :=
  hb.to13 h

theorem SfCastB13Bridge.hasType_of13 {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v) {U Γ e A}
    (heOk : VExprTermLevelsOk InBound bud v e)
    (hAOk : VExprTypeLevelsOk InBound bud v A)
    (h : env.HasType U Γ e A) : HasTypeCastB InBound bud env oc U v Γ e A :=
  hb.of13 heOk heOk hAOk h

theorem SfCastB13Bridge.sort_inBound {InBound bud env oc lkenv v}
    (hb : SfCastB13Bridge InBound bud env oc lkenv v) {U Γ T u}
    (hTOk : VExprTermLevelsOk InBound bud v T)
    (hT : env.HasType U Γ T (.sort u)) : InBound (u.eval v) :=
  hb.hasType_type_levels_ok hTOk hT

theorem lkExprLevelsBound_top_pub {env : SpecVEnv} {lps : List LkName} {v : Nat → Nat} :
    ∀ eE : LkExpr, LkExprLevelsBound (fun _ => True) VBudget.top env lps v eE
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => trivial
  | .sort _ => fun _ _ => trivial
  | .const _ _ => fun _ _ _ => trivial
  | .app f a => ⟨lkExprLevelsBound_top_pub f, lkExprLevelsBound_top_pub a⟩
  | .lam _ d b _ => ⟨lkExprLevelsBound_top_pub d, lkExprLevelsBound_top_pub b⟩
  | .forallE _ d b _ => ⟨lkExprLevelsBound_top_pub d, lkExprLevelsBound_top_pub b⟩
  | .letE _ t val b _ =>
    ⟨lkExprLevelsBound_top_pub t, lkExprLevelsBound_top_pub val, lkExprLevelsBound_top_pub b⟩
  | .mdata _ ch => lkExprLevelsBound_top_pub ch
  | .proj _ _ pe => lkExprLevelsBound_top_pub pe

private theorem tcCheckRule_to_castB_top {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    {lps Δ e ty} (h : TcCheckRule env lkenv lps Δ e ty) :
    TcCheckRuleCastB (fun _ => True) VBudget.top env oc lkenv lps v Δ e ty := by
  induction h with
  | bvar hlu hty hT => exact .bvar hlu hty (isDefEq_to_castB_top_pub hT)
  | fvar hlu hty hT => exact .fvar hlu hty (isDefEq_to_castB_top_pub hT)
  | sort hu => exact .sort hu trivial
  | const hfind hvc hus hlen hty => exact .const hfind hvc hus hlen trivial hty
  | app hf ha hfT haT hconv hret =>
    exact .app hf ha (isDefEq_to_castB_top_pub hfT) (isDefEq_to_castB_top_pub haT)
      trivial (isDefEq_to_castB_top_pub hconv) hret
  | lam hA hb' hB hAT hbT =>
    exact .lam hA hb' hB trivial (isDefEq_to_castB_top_pub hAT) (isDefEq_to_castB_top_pub hbT)
  | forallE hA hB hu hw hAT hBT =>
    exact .forallE hA hB hu hw trivial trivial
      (isDefEq_to_castB_top_pub hAT) (isDefEq_to_castB_top_pub hBT)
  | letE hty hval htyT hvalT hbody hbodyTy hbodyT =>
    exact .letE hty hval htyT hvalT hbody hbodyTy (isDefEq_to_castB_top_pub hbodyT)
  | lit hty hT => exact .lit hty (isDefEq_to_castB_top_pub hT)
  | mdata _ ih => exact .mdata ih
  | proj hpe hpeT htp hty =>
    exact .proj hpe hpeT htp hty (isDefEq_to_castB_top_pub (trProj_sound htp).1)

/-- Unbounded constructor (`InBound := fun _ => True, bud := VBudget.top`): automatically discharges
`of13`, `hasType_type_levels_ok`, `tr_term_levels_ok`, and `tcCheckRule_to_castB_live`! -/
theorem sfCastB13Bridge_unbounded_of_to13 {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hto13 : ∀ {U Γ e1 e2 A},
      IsDefEqCastB (fun _ => True) VBudget.top env oc U v Γ e1 e2 A → env.IsDefEq U Γ e1 e2 A)
    (hcoh : ∀ {H lps Δ p eE e'},
      LiveExprIn H p eE → lkExprLC eE → TrExprS env lkenv lps Δ eE e' →
      TrExprCohSub (fun _ => True) VBudget.top env oc lkenv lps v Δ eE)
    (hlc : ∀ {H lps Δ p eE e'}, LiveExprIn H p eE → TrExprS env lkenv lps Δ eE e' → lkExprLC eE)
    (hproj : ∀ {U Γ sn idx inner c innerTy innerTyB proj projTy},
      TrProj env lkenv U Γ sn idx inner innerTy proj projTy →
      env.IsDefEq U Γ inner c innerTyB → env.IsDefEq U Γ inner c innerTy) :
    SfCastB13Bridge (fun _ => True) VBudget.top env oc lkenv v where
  to13 := hto13
  of13 := fun _ _ _ h => isDefEq_to_castB_top_pub h
  hasType_type_levels_ok := fun _ _ => vExprTypeLevelsOk_top v _
  tr_term_levels_ok := fun _ _ => vExprTermLevelsOk_top v _
  castB_term_levels_ok := fun _ => ⟨vExprTermLevelsOk_top v _, vExprTermLevelsOk_top v _⟩
  tr_term_levels_ok_of_hasTypeCastB := fun _ _ _ => vExprTermLevelsOk_top v _
  tcCheckRule_to_castB_live := fun _ _ h => tcCheckRule_to_castB_top h
  tcCheckRule_app_to_castB := fun _ _ _ _ _ _ _ h => tcCheckRule_to_castB_top h
  coh_of_live := hcoh
  lc_of_live := hlc
  trProj_inner_cast := hproj
  trProj_castB := fun _ _ h1 h2 => ⟨isDefEq_to_castB_top_pub h1, isDefEq_to_castB_top_pub h2⟩

/-- Concrete positive non-vacuity witness for `LkHeapLevelsBound (fun k => k ≤ 8)` on a non-empty
live heap carrying `Sort 0` (proving `LkHeapLevelsBound` is genuinely inhabited at `k ≤ 8`!). -/
theorem nv_lkHeapLevelsBound_bounded8_sort0 :
    let u : BitVec 64 := 0x2000#64
    let o : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := 24
      , pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }
    let H : LkHeapMap := LkHeapMap.empty.insert u o
    LiveExprIn H u (.sort .zero) ∧
    LkHeapLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [] (fun _ => 0) H := by
  intro u o H
  have hHu : H u = some o := by simp [H, LkHeapMap.insert]
  have hSort : LiveExprIn H u (.sort .zero) :=
    ⟨1#64, ⟨by decide, by decide, Or.inl ⟨o, hHu, rfl, rfl, rfl⟩⟩, rfl,
      show (0 : Nat) ≤ lkLevelMaxDepth by decide⟩
  have hNoTag : ∀ {p tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      p = u ∧ tag = 3 ∧ objs = [1#64] := by
    intro p tag objs sc ⟨_, _, h⟩
    rcases h with ⟨o', ho', ht, _, hpay⟩ | ⟨_, hpe, _⟩
    · by_cases hpu : p = u
      · subst hpu; rw [hHu] at ho'; injection ho' with h; subst h
        have ht3 : tag = 3 := by
          have h3 : o.hdr.tag.toNat = 3 := by decide
          exact ht.symm.trans h3
        cases hpay; exact ⟨rfl, ht3, rfl⟩
      · simp [H, LkHeapMap.insert, hpu, LkHeapMap.empty] at ho'
    · cases hpe
  refine ⟨hSort, fun p eE hp => ?_⟩
  have hEq : eE = .sort .zero := by
    cases eE with
    | sort lv =>
      rcases hp with ⟨lp, hc, hlv, _⟩
      obtain ⟨_, _, hobjs⟩ := hNoTag hc
      have hlp : lp = 1#64 := List.cons.inj hobjs |>.1
      subst hlp
      cases lv with
      | zero => rfl
      | succ _ => rcases hlv with ⟨_, hc1, _⟩; exact absurd (hNoTag hc1).1 (by decide)
      | max _ _ => rcases hlv with ⟨_, _, hc1, _⟩; exact absurd (hNoTag hc1).1 (by decide)
      | imax _ _ => rcases hlv with ⟨_, _, hc1, _⟩; exact absurd (hNoTag hc1).1 (by decide)
      | param _ => rcases hlv with ⟨_, hc1, _⟩; exact absurd (hNoTag hc1).1 (by decide)
      | mvar _ => rcases hlv with ⟨_, hc1, _⟩; exact absurd (hNoTag hc1).1 (by decide)
    | bvar _ | fvar _ | mvar _ | lit _ =>
      rcases hp with ⟨_, hc, _⟩; exact absurd (hNoTag hc).2.1 (by decide)
    | const _ _ | app _ _ | mdata _ _ =>
      rcases hp with ⟨_, _, hc, _⟩; exact absurd (hNoTag hc).2.1 (by decide)
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases hp with ⟨_, _, _, hc, _⟩; exact absurd (hNoTag hc).2.1 (by decide)
    | letE _ _ _ _ _ =>
      rcases hp with ⟨_, _, _, _, hc, _⟩; exact absurd (hNoTag hc).2.1 (by decide)
  subst hEq
  refine ⟨fun u' hu' => by
      simp [lkLevelToVLevel] at hu'; subst hu'; decide,
    fun uE u' hs hu' => by
      simp [lkStripMData] at hs; subst hs; simp [lkLevelToVLevel] at hu'; subst hu'; decide⟩

/-! ### Footprint Enlargement & Stuck-Heap `FreshOwnedH` Helpers (`[P0-2]` & `[P0-4]`) -/

/-- Enlarging a `LiveFootprint H S` with `HeapReach H (fun x => x = p)` for any live object `p`
in a non-dangling heap `H` produces a valid `LiveFootprint` containing `p` (eliminating any need
for contradictory `∀ S, LiveFootprint H S → LiveExprIn H p e → S p` axioms!). -/
theorem liveFootprint_union_reach_obj {H : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hfp : LiveFootprint H S) (hp : LkLiveObjAtH H p) :
    LiveFootprint H (fun q => S q ∨ HeapReach H (fun x => x = p) q) ∧
    (fun q => S q ∨ HeapReach H (fun x => x = p) q) p ∧
    (∀ q, S q → (fun q => S q ∨ HeapReach H (fun x => x = p) q) q) := by
  refine ⟨⟨?_, ?_⟩, Or.inr (TwoZoneReach.root rfl), fun _ h => Or.inl h⟩
  · intro q c hq hedge
    rcases hq with hSq | hRq
    · exact Or.inl (hfp.1 q c hSq hedge)
    · exact Or.inr (TwoZoneReach.step hRq hedge)
  · intro q hq
    rcases hq with hSq | hRq
    · exact hfp.2 q hSq
    · induction hRq with
      | root hEq => subst hEq; exact hp
      | @step q1 q2 _ hedge _ =>
        rcases hedge with ⟨tag, objs, sc, ⟨_, _, ⟨o1, ho1, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩, hmem⟩ |
            ⟨elems, ⟨_, _, ⟨o1, _, ho1, hpay⟩ | ⟨_, _, _, hp0, _⟩⟩, hmem⟩
        · have hc : q2 ∈ o1.pay.children := by rw [hpay]; exact hmem
          rcases hnd q1 o1 ho1 q2 hc with h0 | hsc | ⟨o2, ho2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨o2, ho2⟩)
        · cases hp0
        · have hc : q2 ∈ o1.pay.children := by rw [hpay.2]; exact hmem
          rcases hnd q1 o1 ho1 q2 hc with h0 | hsc | ⟨o2, ho2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨o2, ho2⟩)
        · cases hp0

/-! ## 6. 19-Rule `IsDefEqCastB` Literal & Constant-Type Helpers -/

/-- Bounded 19-rule literal-type well-formedness for `lk_lit_type` (`Nat` & `String`). -/
structure EnvLitTypesOkCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop where
  nat_ty : ∀ (U : Nat) (v : Nat → Nat) (Γ : List VExpr) (n : Nat),
    HasTypeCastB InBound bud env oc U v Γ (trLit (.natVal n)) (.const vNameNat []) ∧
    ∃ u : VLevel, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ (.const vNameNat []) (.sort u)
  str_ty : ∀ (U : Nat) (v : Nat → Nat) (Γ : List VExpr) (s : List UInt8),
    HasTypeCastB InBound bud env oc U v Γ (trLit (.strVal s)) (.const vNameString []) ∧
    ∃ u : VLevel, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ (.const vNameString []) (.sort u)

theorem tcInferPostCastB_of_litTypePure {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {H : LkHeapMap} {Δ : VLCtx}
    {l : LkLiteral} {ty : BitVec 64}
    (hLit : EnvLitTypesOkCastB InBound bud env oc) (hden : LiveExprIn H ty (lkLitTypePure l)) :
    TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.lit l) ty := by
  cases l with
  | natVal n =>
    obtain ⟨hT, u, hBu, hU⟩ := hLit.nat_ty lps.length v Δ.toVCtx n
    have htr : TrExprS env lkenv lps Δ (lkLitTypePure (.natVal n)) (.const vNameNat []) := by
      have hnm : lkNameToVName (.str .anonymous [78, 97, 116]) = vNameNat := by
        simp only [lkNameToVName, vNameNat, VName.mkStr1,
          LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
        rfl
      simpa only [lkLitTypePure, ← hnm] using
        (TrExprS.const (env := env) (lkenv := lkenv) (lps := lps) (Δ := Δ)
          (nm := .str .anonymous [78, 97, 116]) (us := []) (us' := []) rfl)
    exact ⟨lkLitTypePure (.natVal n), trLit (.natVal n), .const vNameNat [], u, hden, rfl,
      trExprCohSub_of_noProj trivial, .lit htr hT, .lit, htr, hT, hBu, hU⟩
  | strVal s =>
    obtain ⟨hT, u, hBu, hU⟩ := hLit.str_ty lps.length v Δ.toVCtx s
    have htr : TrExprS env lkenv lps Δ (lkLitTypePure (.strVal s)) (.const vNameString []) := by
      have hnm : lkNameToVName (.str .anonymous [83, 116, 114, 105, 110, 103]) = vNameString := by
        simp only [lkNameToVName, vNameString, VName.mkStr1,
          LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
        rfl
      simpa only [lkLitTypePure, ← hnm] using
        (TrExprS.const (env := env) (lkenv := lkenv) (lps := lps) (Δ := Δ)
          (nm := .str .anonymous [83, 116, 114, 105, 110, 103]) (us := []) (us' := []) rfl)
    exact ⟨lkLitTypePure (.strVal s), trLit (.strVal s), .const vNameString [], u, hden, rfl,
      trExprCohSub_of_noProj trivial, .lit htr hT, .lit, htr, hT, hBu, hU⟩

/-- Every `lkExprNoProj` `LkExpr` satisfies `denVOfHC` whenever `LiveExprIn`, `lkExprLC`, and
`TrExprS` hold! -/
theorem denVOfHC_of_noProj {InBound bud env oc lkenv lps v H Δ p eE e'}
    (hd : LiveExprIn H p eE) (hlc : lkExprLC eE) (hnp : lkExprNoProj eE)
    (htr : TrExprS env lkenv lps Δ eE e') :
    denVOfHC InBound bud env oc lkenv lps v H Δ p e' :=
  ⟨eE, hd, hlc, trExprCohSub_of_noProj hnp, htr⟩

/-! ## 7. Candid Formal Obstruction: `SF-C2` `dec_drop_ok` + `inv_noDangling` on 2-Node Chain -/

/-- **Candid Formal Obstruction (`sf_c2_dec_drop_noDangling_obstruction`)**:
Whenever tracked heap `H` contains a 2-node `rc = 1#32` chain `p → u` (`u` a leaf with `rc = 1#32`,
e.g. `.sort u` produced by `lk_level_mk_succ` + `lk_expr_mk_sort`!), choosing `S := fun q => q =
1#64` satisfies `LiveFootprint H S` AND `LkDecDropSafe H S u` — yet real C0 `lk_dec(rt, u)` frees
`u` into `H' = H.erase u`, where `p` remains live (`H' p = some op`) with dangling child `u`
(`H' u = none`), strictly contradicting `LkHeapNoDanglingH (H.erase u)`!

This certifies mathematically why `sfUnivTcInvH` enforces `LkHeapChildrenStuck H` (making all
children scalar/null/`lkRcStuckSt`, discharging `dec_drop_ok` unconditionally from real compiled
C0 `lk_dec_ext_uncond_wp`!). -/
theorem sf_c2_dec_drop_noDangling_obstruction :
    let u : BitVec 64 := 0x2000#64
    let p : BitVec 64 := 0x2040#64
    let ou : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 1 8, cap := 24, pay := .ctor [1#64] (List.replicate 8 0) }
    let op : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := 24, pay := .ctor [u] (List.replicate 8 0) }
    let H : LkHeapMap := (LkHeapMap.empty.insert u ou).insert p op
    let S : BitVec 64 → Prop := fun q => q = 1#64
    LiveFootprint H S ∧
    LkHeapNoDanglingH H ∧
    LkDecDropSafe H S u ∧
    LkDecStep S u H (H.erase u) ∧
    ¬ LkHeapNoDanglingH (H.erase u) := by
  intro u p ou op H S
  have hup : u ≠ p := by decide
  have hHu : H u = some ou := by simp [H, LkHeapMap.insert, hup]
  have hHp : H p = some op := by simp [H, LkHeapMap.insert]
  have hfp : LiveFootprint H S := by
    refine ⟨fun q c hSq hc => ?_, fun q hq => by rw [hq]; exact Or.inr (Or.inl (by decide))⟩
    subst hSq
    rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      exact absurd hns (by decide)
  have hnd : LkHeapNoDanglingH H := by
    intro q o hq c hc
    by_cases hqp : q = p
    · subst hqp; rw [hHp] at hq; injection hq with h; subst h
      simp [op, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inr ⟨ou, hHu⟩)
    · by_cases hqu : q = u
      · subst hqu; rw [hHu] at hq; injection hq with h; subst h
        simp [ou, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inl (by decide))
      · simp [H, LkHeapMap.insert, hqp, hqu, LkHeapMap.empty] at hq
  have hds : LkDecDropSafe H S u :=
    lkDecDropSafe_of_free_leaf hHu rfl (fun c hc => by
      simp [ou, LkObjPayload.children] at hc; subst hc; exact Or.inr (by decide)) (by decide)
  have hst : LkDecStep S u H (H.erase u) :=
    lkDecStep_of_free hHu rfl (by decide)
  refine ⟨hfp, hnd, hds, hst, fun hnd' => ?_⟩
  have hHp' : (H.erase u) p = some op := by simp [LkHeapMap.erase, Ne.symm hup, hHp]
  have huLive := hnd' p op hHp' u (by simp [op, LkObjPayload.children])
  rcases huLive with h0 | hsc | ⟨o', ho'⟩
  · exact absurd h0 (by decide)
  · exact absurd hsc (by decide)
  · simp [LkHeapMap.erase] at ho'

end

/-! ## 8. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkSubHeapStuck
#assert_std3 LkSubHeapStuck.refl
#assert_std3 LkSubHeapStuck.trans
#assert_std3 lkDecRc1_stuckSt
#assert_std3 lkIncRcN_stuckSt
#assert_std3 lkSubHeapStuck_erase
#assert_std3 lkSubHeapStuck_freeze
#assert_std3 lkSubHeapStuck_decSharedAt
#assert_std3 lkWorklistDropOomSafe_sub_heap
#assert_std3 LkHeapChildrenStuck
#assert_std3 lkHeapChildrenStuck_noDangling
#assert_std3 lkHeapChildrenStuck_of_sub
#assert_std3 lkHeapChildrenStuck_incAtN
#assert_std3 lkSubHeapStuck_preserves_wf
#assert_std3 lkSubHeapStuck_preserves_csSz
#assert_std3 lkSubHeapStuck_preserves_tcWf
#assert_std3 lkSubHeapStuck_preserves_levelSizeWf
#assert_std3 lkSubHeapStuck_preserves_noSyn
#assert_std3 lkSubHeapStuck_preserves_explicitLevels
#assert_std3 SfUnivTcFrame
#assert_std3 SfUnivTcCfg
#assert_std3 LkAllReachStuck
#assert_std3 lkAllReachStuck_heapLeOn
#assert_std3 sfUnivTcInvH
#assert_std3 sfUnivTcInvH_extFramed
#assert_std3 sfUnivTcInvH_mono
#assert_std3 sfUnivTcInvH_wf
#assert_std3 sfUnivTcInvH_noDangling
#assert_std3 sfUnivTcInvH_mdata_le
#assert_std3 sfUnivTcInvH_to_liveHeapInv
#assert_std3 sfUnivTcInvH_ptrs
#assert_std3 SfUnivCompiledCoreSpecs
#assert_std3 sf2a1_sf2a2_compiled_unified_bridge
#assert_std3 Sf2a2ToSfC2InvBridge
#assert_std3 Sf2a2MutCastEdgeAdapter
#assert_std3 sfC3AccelSound_of_nativeBin_bounded8
#assert_std3 VExprTermLevelsOk
#assert_std3 VExprTypeLevelsOk
#assert_std3 vExprTermLevelsOk_top
#assert_std3 vExprTypeLevelsOk_top
#assert_std3 LkHeapLevelsBound
#assert_std3 isDefEq_to_castB_top_pub
#assert_std3 SfCastB13Bridge
#assert_std3 SfCastB13Bridge.hasType_to13
#assert_std3 SfCastB13Bridge.hasType_of13
#assert_std3 SfCastB13Bridge.sort_inBound
#assert_std3 lkExprLevelsBound_top_pub
#assert_std3 sfCastB13Bridge_unbounded_of_to13
#assert_std3 nv_lkHeapLevelsBound_bounded8_sort0
#assert_std3 liveFootprint_union_reach_obj
#assert_std3 EnvLitTypesOkCastB
#assert_std3 tcInferPostCastB_of_litTypePure
#assert_std3 denVOfHC_of_noProj
#assert_std3 sf_c2_dec_drop_noDangling_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
