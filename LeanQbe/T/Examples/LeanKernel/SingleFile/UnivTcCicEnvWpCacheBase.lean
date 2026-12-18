/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mock `LkTwoZoneExtInv`-Backed HashMap & PSet Externs (`14`–`18`, `UnivTcCicEnvWpCacheBase`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) companion module discharging ALL `5`
HashMap and PSet extern fields of `TcLowerCicInv` (`sf_mapInsert_ok`, `sf_mapFind_whnf_sound`,
`sf_mapFind_infer_sound`, `sf_psetInsert_ok`, `sf_psetContains_defEq_sound`) over unified
`LkTwoZoneExtInv` (`[P0-5]`):

- **`[P1-2]` Binder-name obstruction removed**: `SfMapInferBindCompat` is completely eliminated;
  `sf_mapFind_infer_sound` returns alpha-equiv-invariant `SfTcInferPost`.
- **`[P0-3]` Scoped cache entries**: all 5 cache ops respect `(lps, fvSt)`-scoped `SfCtxCompat`.
- **`[P0-4]` Honest eviction & OOM RC safety**: `SfMapEvictSafe` adds `ent.val ≠ vNew` and uses
  real `LkDecOomSafeOnExt` + `lkWorklistDropOomSafe_incAtN` (also reused by `sf_applyRevArgs_spec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpCacheBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Slot Accessors, `SfMapEvictSafe` (`[P0-4]`), & Pure Helpers -/

@[expose] def sfGetMap (cs : SfTcCaches) : SfCacheSlot → SfMapState
  | .infer => cs.mInfer | .inferOnly => cs.mInferOnly | .whnf => cs.mWhnf
  | .whnfCore => cs.mWhnfCore | .unfold => cs.mUnfold

@[expose] def sfSetMap (cs : SfTcCaches) (slot : SfCacheSlot) (ms : SfMapState) :
    SfTcCaches :=
  match slot with
  | .infer => { cs with mInfer := ms } | .inferOnly => { cs with mInferOnly := ms }
  | .whnf => { cs with mWhnf := ms } | .whnfCore => { cs with mWhnfCore := ms }
  | .unfold => { cs with mUnfold := ms }

@[expose] def sfRestMapMem (cs : SfTcCaches) (slot : SfCacheSlot) (st : BitVec 64) :
    Mem 64 → Prop :=
  match slot with
  | .infer => cs.mInferOnly.mem (st + 64#64) ⋆ cs.mWhnf.mem (st + 88#64) ⋆
      cs.mWhnfCore.mem (st + 112#64) ⋆ cs.mUnfold.mem (st + 136#64) ⋆
      cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)
  | .inferOnly => cs.mInfer.mem (st + 40#64) ⋆ cs.mWhnf.mem (st + 88#64) ⋆
      cs.mWhnfCore.mem (st + 112#64) ⋆ cs.mUnfold.mem (st + 136#64) ⋆
      cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)
  | .whnf => cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
      cs.mWhnfCore.mem (st + 112#64) ⋆ cs.mUnfold.mem (st + 136#64) ⋆
      cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)
  | .whnfCore => cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
      cs.mWhnf.mem (st + 88#64) ⋆ cs.mUnfold.mem (st + 136#64) ⋆
      cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)
  | .unfold => cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
      cs.mWhnf.mem (st + 88#64) ⋆ cs.mWhnfCore.mem (st + 112#64) ⋆
      cs.pDefEq.mem (st + 160#64) ⋆ cs.pFail.mem (st + 184#64)

@[expose] def sfGetPset (cs : SfTcCaches) : SfPsetSlot → SfPsetState
  | .defEq => cs.pDefEq | .fail => cs.pFail

@[expose] def sfSetPset (cs : SfTcCaches) (slot : SfPsetSlot) (ps : SfPsetState) :
    SfTcCaches :=
  match slot with
  | .defEq => { cs with pDefEq := ps } | .fail => { cs with pFail := ps }

@[expose] def sfRestPsetMem (cs : SfTcCaches) (slot : SfPsetSlot) (st : BitVec 64) :
    Mem 64 → Prop :=
  match slot with
  | .defEq => cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
      cs.mWhnf.mem (st + 88#64) ⋆ cs.mWhnfCore.mem (st + 112#64) ⋆
      cs.mUnfold.mem (st + 136#64) ⋆ cs.pFail.mem (st + 184#64)
  | .fail => cs.mInfer.mem (st + 40#64) ⋆ cs.mInferOnly.mem (st + 64#64) ⋆
      cs.mWhnf.mem (st + 88#64) ⋆ cs.mWhnfCore.mem (st + 112#64) ⋆
      cs.mUnfold.mem (st + 136#64) ⋆ cs.pDefEq.mem (st + 160#64)

/-- Honest OOM-safe RC eviction side-condition (`[P0-4]`) for `lk_expr_map_insert` overwriting an
existing slot: guards `ent.val ≠ vNew` (when `ent.val = vNew`, the preceding `lk_inc(vNew)`
automatically guarantees `lkRcIsLastRef = false`!) and requires `LkDecOomSafeOnExt` on `ent.val`. -/
@[expose] def SfMapEvictSafe (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (fvSt : SfFVarStore) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (slot : SfCacheSlot) (vNew : BitVec 64) (E : BitVec 64 → Prop) (m : Mem 64) : Prop :=
  ∀ (R : Mem 64 → Prop) (dyn : SfTcDyn) (cs : SfTcCaches),
    LkHeapTcWf cfg.M H → (∀ p o, H p = some o → LkObjCsSzWf o) →
    cs.Wf env lkenv lps fvSt H → dyn.fl.toNat ≤ k →
    SfCtxCompat env lkenv lps fvSt Δ →
    VLCtx.WF env lps.length Δ.entries → VLCtx.FVarsNodup Δ.entries →
    LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries → LiveLpsIn H dyn.lpP lps →
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty cs.bufLive ⋆
     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
       dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
     region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
     lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m →
    ∀ (msA : SfMapState) (dst : Nat) (hdst : dst < msA.es.length),
      (∀ e ∈ msA.es, e.state ≠ 0#32 →
        ∃ e0 ∈ (sfGetMap cs slot).es, e0.state ≠ 0#32 ∧ e0.val = e.val) →
      (msA.es[dst]'hdst).state ≠ 0#32 →
      let ent := msA.es[dst]'hdst
      ent.val ≠ vNew →
      let csPost := sfSetMap cs slot { msA with es := msA.es.set dst { ent with val := vNew } }
      LkDecOomSafeOnExt cfg.M H (SfTcRootSet lkenv H dyn csPost E) ent.val

private theorem lkSyntax_beq_symm_aux :
    (∀ s1 s2 : LkSyntax, s1.beq s2 = true → s2.beq s1 = true) ∧
    (∀ xs ys : List LkSyntax, LkSyntax.beqList xs ys = true → LkSyntax.beqList ys xs = true) := by
  have hsub : ∀ r1 r2 : LkSubstringRaw, r1.beq r2 = true → r2.beq r1 = true := by
    intro r1 r2 h; unfold LkSubstringRaw.beq at h ⊢; simp only [beq_iff_eq] at h ⊢; exact h.symm
  suffices ∀ n : Nat,
      (∀ s1 s2 : LkSyntax, sizeOf s1 ≤ n → s1.beq s2 = true → s2.beq s1 = true) ∧
      (∀ xs ys : List LkSyntax, sizeOf xs ≤ n → LkSyntax.beqList xs ys = true →
        LkSyntax.beqList ys xs = true) from
    ⟨fun s1 s2 => (this (sizeOf s1)).1 s1 s2 (Nat.le_refl _),
     fun xs ys => (this (sizeOf xs)).2 xs ys (Nat.le_refl _)⟩
  intro n; induction n with
  | zero =>
    exact ⟨fun s1 _ h => by cases s1 <;> simp at h, fun xs _ h => by cases xs <;> simp at h⟩
  | succ k ih =>
    refine ⟨fun s1 s2 hsz heq => ?_, fun xs ys hsz heq => ?_⟩
    · cases s1 with
      | missing => cases s2 <;> exact heq
      | node _ k1 as1 =>
        cases s2 <;> try cases heq
        simp only [LkSyntax.beq, Bool.and_eq_true, beq_iff_eq] at heq ⊢
        exact ⟨heq.1.symm, ih.2 as1 _ (by simp at hsz; omega) heq.2⟩
      | atom _ v1 =>
        cases s2 <;> try cases heq
        simp only [LkSyntax.beq, beq_iff_eq] at heq ⊢; exact heq.symm
      | ident _ r1 v1 p1 =>
        cases s2 <;> try cases heq
        simp only [LkSyntax.beq, Bool.and_eq_true, beq_iff_eq] at heq ⊢
        exact ⟨⟨hsub _ _ heq.1.1, heq.1.2.symm⟩, heq.2.symm⟩
    · cases xs with
      | nil => cases ys <;> exact heq
      | cons x xs' =>
        cases ys with
        | nil => cases heq
        | cons y ys' =>
          simp only [LkSyntax.beqList, Bool.and_eq_true] at heq ⊢
          exact ⟨ih.1 x y (by simp at hsz; omega) heq.1, ih.2 xs' ys' (by simp at hsz; omega) heq.2⟩

private theorem lkMDataBeq_symm : ∀ m1 m2 : LkMData, lkMDataBeq m1 m2 = true →
    lkMDataBeq m2 m1 = true
  | [], [], _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, h => by
    simp only [lkMDataBeq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    have hv : v2.beq v1 = true := by
      cases v1 <;> cases v2 <;> try cases h.1.2
      all_goals try (simp only [LkDataValue.beq, beq_iff_eq] at h ⊢; exact h.1.2.symm)
      exact lkSyntax_beq_symm_aux.1 _ _ h.1.2
    exact ⟨⟨h.1.1.symm, hv⟩, lkMDataBeq_symm xs ys h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem lkExpr_eqv_symm : ∀ a b : LkExpr, a.eqv b = true → b.eqv a = true := by
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h ⊢; exact h.symm
  | const _ _ =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  | app f a ihf iha =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h ⊢
    exact ⟨ihf _ h.1, iha _ h.2⟩
  | lam _ t bd _ ihT ihB | forallE _ t bd _ ihT ihB =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at h ⊢
    exact ⟨ihT _ h.1, ihB _ h.2⟩
  | letE _ t v bd _ ihT ihV ihB =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨⟨h.1.1.1.symm, ihT _ h.1.1.2⟩, ihV _ h.1.2⟩, ihB _ h.2⟩
  | mdata md e ih =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h ⊢
    exact ⟨lkMDataBeq_symm _ _ h.1, ih _ h.2⟩
  | proj _ _ e ih =>
    intro b h; cases b <;> try cases h
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, ih _ h.2⟩

theorem twoZoneEdge_mono {H H' : LkHeapMap} {p q : BitVec 64}
    (hle : H ⊆_heap H') (he : TwoZoneEdge H LkPersistMap.empty p q) :
    TwoZoneEdge H' LkPersistMap.empty p q := by
  rcases he with ⟨t, ob, sc, hc, hm⟩ | ⟨el, ha, hm⟩
  · exact Or.inl ⟨t, ob, sc, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, hm⟩
  · refine Or.inr ⟨el, ?_, hm⟩
    rcases ha with ⟨hp0, hpNs, ⟨o, ac, ho, htag, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
    · obtain ⟨o', ho', hp', ht', _, _⟩ := hle p o trivial ho
      exact ⟨hp0, hpNs, Or.inl ⟨o', ac, ho', by rw [ht', htag], by rw [hp', hpay]⟩⟩
    · cases hp

private theorem twoZoneEdge_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p q : BitVec 64}
    (hle : LkHeapLeOn S H H') (hSp : S p) (he : TwoZoneEdge H LkPersistMap.empty p q) :
    TwoZoneEdge H' LkPersistMap.empty p q := by
  rcases he with ⟨t, ob, sc, hc, hm⟩ | ⟨el, ha, hm⟩
  · exact Or.inl ⟨t, ob, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSp hc, hm⟩
  · refine Or.inr ⟨el, ?_, hm⟩
    rcases ha with ⟨hp0, hpNs, ⟨o, ac, ho, htag, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
    · obtain ⟨o', ho', hp', ht', _, _⟩ := hle p o hSp ho
      exact ⟨hp0, hpNs, Or.inl ⟨o', ac, ho', by rw [ht', htag], by rw [hp', hpay]⟩⟩
    · cases hp

theorem heapReach_mono_on {H H' : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H R1) H H') (hsub : ∀ p, R1 p → R2 p) :
    ∀ p, HeapReach H R1 p → HeapReach H' R2 p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | step hreach hedge ih => exact .step ih (twoZoneEdge_mono_on hle hreach hedge)

/-! ## 2. Refcount-Bump Preservation of `LkWorklistDropOomSafe` & `LkDecOomSafeOnExt` (`[P0-4]`) -/

/-- `rc2` has at least `+1` extra reference over `rc1` (or is sticky-frozen / persistent),
ensuring `lkRcIsLastRef rc2 = false` and lockstep preservation under non-freeing `lkDecRc1`. -/
@[expose] def RcAtLeast1More (rc1 rc2 : BitVec 32) : Prop :=
  rc2 = 0#32 ∨ (2 ^ 31 ≤ rc2.toNat ∧ rc2.toNat ≤ lkRcStickyDrop.toNat) ∨
  (rc1.toNat < 2 ^ 31 ∧ rc2.toNat = rc1.toNat + 1 ∧ rc2.toNat < 2 ^ 31) ∨
  (lkRcStickyDrop.toNat < rc2.toNat ∧ rc2.toNat + 1 = rc1.toNat ∧ rc1.toNat ≤ 0xFFFFFFFF)

/-- `H_hi` agrees with `H_base` everywhere except at `v`, where `H_hi v` carries the same object
metadata/payload/cap with `RcAtLeast1More` refcount! -/
@[expose] def HeapIncAt (v : BitVec 64) (H_base H_hi : LkHeapMap) : Prop :=
  (∀ q, q ≠ v → H_hi q = H_base q) ∧
  match H_base v with
  | none => H_hi v = none
  | some ob => ∃ oh, H_hi v = some oh ∧ ob.hdr.rc ≠ 0#32 ∧ oh.hdr.rc ≠ 0#32 ∧
      oh.cap = ob.cap ∧ oh.pay = ob.pay ∧ oh.hdr.tag = ob.hdr.tag ∧
      oh.hdr.other = ob.hdr.other ∧ oh.hdr.csSz = ob.hdr.csSz ∧
      RcAtLeast1More ob.hdr.rc oh.hdr.rc

theorem rcAtLeast1More_inc1 (h : LeanObjHdr) (hrc0 : h.rc ≠ 0#32) :
    RcAtLeast1More h.rc (lkIncRcN h 1).rc := by
  have hstLe : lkRcSticky.toNat ≤ lkRcStickyDrop.toNat := by decide
  have hstLo : 2 ^ 31 ≤ lkRcSticky.toNat := by decide
  have hskLo : 2 ^ 31 ≤ lkRcStuckSt.toNat := by decide
  have hskLe : lkRcStuckSt.toNat ≤ lkRcStickyDrop.toNat := by decide
  have hcond : ¬ ((1 : Nat) = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) hrc0
  unfold lkIncRcN; rw [ite_eq_right hcond]
  by_cases hlt : h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left hlt]
    by_cases hlt1 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hlt1]
      refine Or.inr (Or.inr (Or.inl ⟨hlt, ?_, ?_⟩))
      · dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt1
    · rw [ite_eq_right hlt1]; exact Or.inr (Or.inl ⟨hskLo, hskLe⟩)
  · rw [ite_eq_right hlt]
    by_cases hleS : h.rc.toNat ≤ lkRcSticky.toNat
    · rw [ite_eq_left hleS]; exact Or.inr (Or.inl ⟨by omega, Nat.le_trans hleS hstLe⟩)
    · rw [ite_eq_right hleS]
      by_cases h1 : 1 < h.rc.toNat - lkRcSticky.toNat
      · rw [ite_eq_left h1]
        have hsubN : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
          have := h.rc.isLt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsd : h.rc.toNat - 1 ≤ lkRcStickyDrop.toNat
        · exact Or.inr (Or.inl ⟨by dsimp only; rw [hsubN]; omega,
            by dsimp only; rw [hsubN]; exact hsd⟩)
        · refine Or.inr (Or.inr (Or.inr ⟨by dsimp only; rw [hsubN]; omega, ?_, ?_⟩))
          · dsimp only; rw [hsubN]; omega
          · have := h.rc.isLt; omega
      · rw [ite_eq_right h1]; exact Or.inr (Or.inl ⟨hstLo, hstLe⟩)

theorem rcAtLeast1More_not_lastRef {rc1 rc2 : BitVec 32} (h : RcAtLeast1More rc1 rc2)
    (h1 : rc1 ≠ 0#32) : lkRcIsLastRef rc2 = false := by
  have h1Pos : 1 ≤ rc1.toNat := Nat.pos_of_ne_zero fun h0 => h1 (BitVec.eq_of_toNat_eq h0)
  have hchk : ∀ x : BitVec 32, x.toNat ≠ 1 → x.toNat ≠ 0xFFFFFFFF → lkRcIsLastRef x = false := by
    intro x hx1 hxF; unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun he => hx1 (congrArg BitVec.toNat he), fun he => hxF (congrArg BitVec.toNat he)⟩
  have hsdLt : lkRcStickyDrop.toNat < 0xFFFFFFFF := by decide
  have hsdLo : 2 ^ 31 ≤ lkRcStickyDrop.toNat := by decide
  rcases h with rfl | ⟨hlo, hhi⟩ | ⟨_, heq, hlt⟩ | ⟨hlo, heq, hle⟩
  · decide
  · apply hchk <;> omega
  · apply hchk <;> omega
  · apply hchk <;> omega

theorem rcAtLeast1More_dec1 {h1 h2 : LeanObjHdr} (hr : RcAtLeast1More h1.rc h2.rc)
    (h1ne0 : h1.rc ≠ 0#32) (h1nl : lkRcIsLastRef h1.rc = false) :
    RcAtLeast1More (lkDecRc1 h1).rc (lkDecRc1 h2).rc := by
  have h1Pos : 1 ≤ h1.rc.toNat := Nat.pos_of_ne_zero fun h0 => h1ne0 (BitVec.eq_of_toNat_eq h0)
  have h1Ne1 : h1.rc.toNat ≠ 1 := fun h => by
    have : h1.rc = 1#32 := BitVec.eq_of_toNat_eq h
    rw [this] at h1nl; cases h1nl
  have h1NeF : h1.rc.toNat ≠ 0xFFFFFFFF := fun h => by
    have : h1.rc = lkRcLastMt := BitVec.eq_of_toNat_eq h
    rw [this] at h1nl; cases h1nl
  have hsdLo : 2 ^ 31 ≤ lkRcStickyDrop.toNat := by decide
  rcases hr with h20 | ⟨hlo, hhi⟩ | ⟨hlt1, heq, hlt2⟩ | ⟨hlo, heq, hle⟩
  · left; unfold lkDecRc1; rw [h20]
    have h0a : ¬ (1 < (0#32 : BitVec 32).toNat ∧ (0#32 : BitVec 32).toNat < 2 ^ 31) := by decide
    have h0b : ¬ (lkRcStickyDrop.toNat < (0#32 : BitVec 32).toNat ∧
        (0#32 : BitVec 32).toNat < 0xFFFFFFFF) := by decide
    rw [ite_eq_right h0a, ite_eq_right h0b]; exact h20
  · right; left; unfold lkDecRc1
    have hc1 : ¬ (1 < h2.rc.toNat ∧ h2.rc.toNat < 2 ^ 31) := by omega
    have hc2 : ¬ (lkRcStickyDrop.toNat < h2.rc.toNat ∧ h2.rc.toNat < 0xFFFFFFFF) := by omega
    rw [ite_eq_right hc1, ite_eq_right hc2]; exact ⟨hlo, hhi⟩
  · right; right; left
    have hc1 : 1 < h1.rc.toNat ∧ h1.rc.toNat < 2 ^ 31 := ⟨by omega, hlt1⟩
    have hc2 : 1 < h2.rc.toNat ∧ h2.rc.toNat < 2 ^ 31 := ⟨by omega, hlt2⟩
    unfold lkDecRc1; rw [ite_eq_left hc1, ite_eq_left hc2]; dsimp only
    have hs1 : (h1.rc - 1#32).toNat = h1.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl]
    have hs2 : (h2.rc - 1#32).toNat = h2.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl]
    rw [hs1, hs2]; omega
  · right; right; right
    have hc1a : ¬ (1 < h1.rc.toNat ∧ h1.rc.toNat < 2 ^ 31) := by omega
    have hc1b : lkRcStickyDrop.toNat < h1.rc.toNat ∧ h1.rc.toNat < 0xFFFFFFFF :=
      ⟨by omega, by omega⟩
    have hc2a : ¬ (1 < h2.rc.toNat ∧ h2.rc.toNat < 2 ^ 31) := by omega
    have hc2b : lkRcStickyDrop.toNat < h2.rc.toNat ∧ h2.rc.toNat < 0xFFFFFFFF := ⟨hlo, by omega⟩
    unfold lkDecRc1
    rw [ite_eq_right hc1a, ite_eq_left hc1b, ite_eq_right hc2a, ite_eq_left hc2b]; dsimp only
    have ha1 : (h1.rc + 1#32).toNat = h1.rc.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have ha2 : (h2.rc + 1#32).toNat = h2.rc.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [ha1, ha2]; omega

theorem heapIncAt_of_incAtN {H : LkHeapMap} {v : BitVec 64}
    (hrc : ∀ o, H v = some o → o.hdr.rc ≠ 0#32) : HeapIncAt v H (H.incAtN v 1) := by
  refine ⟨fun q hqv => by
    unfold LkHeapMap.incAtN; cases h : H v with
    | none => rfl | some ov => simp [LkHeapMap.insert, hqv], ?_⟩
  cases h : H v with
  | none => unfold LkHeapMap.incAtN; rw [h]; exact h
  | some ov =>
    have hne0 := hrc ov h
    have hcond : ¬ ((1 : Nat) = 0 ∨ ov.hdr.rc = 0#32) := fun hc => hc.elim (by decide) hne0
    have hincNe0 : (lkIncRcN ov.hdr 1).rc ≠ 0#32 := by
      have hrl := rcAtLeast1More_inc1 ov.hdr hne0
      have hstLo : 2 ^ 31 ≤ lkRcSticky.toNat := by decide
      have hskLo : 2 ^ 31 ≤ lkRcStuckSt.toNat := by decide
      unfold lkIncRcN
      rw [ite_eq_right hcond]
      split
      · split
        · intro hz; have ht := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          have : 0 < ov.hdr.rc.toNat := Nat.pos_of_ne_zero fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)
          simp at ht
        · dsimp only; decide
      · split
        · exact hne0
        · split
          · intro hz; have ht := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ov.hdr.rc.isLt; omega)] at ht
            simp at ht; omega
          · dsimp only; decide
    have hfields : (lkIncRcN ov.hdr 1).tag = ov.hdr.tag ∧
        (lkIncRcN ov.hdr 1).other = ov.hdr.other ∧ (lkIncRcN ov.hdr 1).csSz = ov.hdr.csSz := by
      unfold lkIncRcN; rw [ite_eq_right hcond]
      split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨{ ov with hdr := lkIncRcN ov.hdr 1 },
      by unfold LkHeapMap.incAtN; rw [h]; simp [LkHeapMap.insert],
      hne0, hincNe0, rfl, rfl, hfields.1, hfields.2.1, hfields.2.2,
      rcAtLeast1More_inc1 ov.hdr hne0⟩

theorem heapIncAt_to_heapLe {v : BitVec 64} {H1 H2 : LkHeapMap} (h : HeapIncAt v H1 H2) :
    H1 ⊆_heap H2 := by
  intro q o _ hq; by_cases hqv : q = v
  · subst hqv; have h2 := h.2; rw [hq] at h2
    obtain ⟨oh, hoh, _, _, _, hpay, htag, hoth, hcs, _⟩ := h2
    exact ⟨oh, hoh, hpay, htag, hoth, hcs⟩
  · exact ⟨o, by rw [h.1 q hqv, hq], rfl, rfl, rfl, rfl⟩

theorem heapIncAt_to_heapTcWf {M : Nat} {v : BitVec 64} {H1 H2 : LkHeapMap}
    (h : HeapIncAt v H1 H2) (htc : LkHeapTcWf M H1) : LkHeapTcWf M H2 := by
  cases hv : H1 v with
  | none =>
    have hEq : H2 = H1 := by
      funext q; by_cases hqv : q = v
      · subst hqv; have h2 := h.2; rw [hv] at h2; exact h2.trans hv.symm
      · exact h.1 q hqv
    rwa [hEq]
  | some ob =>
    have h2 := h.2; rw [hv] at h2
    obtain ⟨oh, hoh, _, _, hcap, hpay, htag, hoth, _⟩ := h2
    have hohEq : oh = { ob with hdr := oh.hdr } := by
      cases oh; cases ob; simp only at hcap hpay; subst hcap; subst hpay; rfl
    have hEq : H2 = H1.insert v { ob with hdr := oh.hdr } := by
      funext q; by_cases hqv : q = v
      · subst hqv; rw [hoh, hohEq]; simp [LkHeapMap.insert]
      · simp [LkHeapMap.insert, hqv, h.1 q hqv]
    rw [hEq]; exact lkHeapTcWf_of_rcOnly (hdr' := oh.hdr) htc hv htag hoth

theorem heapIncAt_to_csSzWf {v : BitVec 64} {H1 H2 : LkHeapMap}
    (h : HeapIncAt v H1 H2) (hcs : ∀ p o, H1 p = some o → LkObjCsSzWf o) :
    ∀ p o, H2 p = some o → LkObjCsSzWf o := by
  intro p o hp; by_cases hpv : p = v
  · subst hpv; have h2 := h.2
    cases hv : H1 p with
    | none => rw [hv] at h2; rw [h2] at hp; cases hp
    | some ob =>
      rw [hv] at h2; obtain ⟨oh, hoh, _, _, hcap, hpay, _, _, hcsz, _⟩ := h2
      rw [hoh] at hp; injection hp with hEq; subst hEq
      intro objs sc hpo; rw [hcsz, hcap]; exact hcs p ob hv objs sc (hpay ▸ hpo)
  · rw [h.1 p hpv] at hp; exact hcs p o hp

theorem heapIncAt_nonFreeAt {v : BitVec 64} {H1 H2 : LkHeapMap}
    (h : HeapIncAt v H1 H2) (hv : ∃ ob, H1 v = some ob) : LkDecNonFreeAt H2 v := by
  obtain ⟨ob, hob⟩ := hv; have h2 := h.2; rw [hob] at h2
  obtain ⟨oh, hoh, hob0, _, _, _, _, _, _, hrc⟩ := h2
  exact Or.inr (Or.inr ⟨oh, hoh, rcAtLeast1More_not_lastRef hrc hob0⟩)

private theorem lkDecChildOomPost_never_in_dom {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c p : BitVec 64} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hnone : H p = none) (h : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c (fun H' Q' Hq' => H' p = none ∧ P H' Q' Hq') := by
  unfold LkDecChildOomPost at h ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at h ⊢; exact ⟨hnone, h⟩
  · rw [ite_eq_right hskip] at h ⊢; dsimp only [LkPersistMap.empty] at h ⊢
    cases hHc : H c with
    | none => rw [hHc] at h; exact False.elim h
    | some eo =>
      rw [hHc] at h; dsimp only at h ⊢
      have hpc : p ≠ c := fun heq => by rw [heq, hHc] at hnone; cases hnone
      by_cases hl : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hl] at h ⊢
        exact ⟨⟨by rw [lkHeapMap_erase_ne _ hpc]; exact hnone, h.1⟩,
               ⟨by simp [LkHeapMap.insert, hpc, hnone], h.2⟩⟩
      · rw [ite_eq_right hl] at h ⊢
        refine ⟨?_, h⟩; unfold LkHeapMap.decSharedAt; rw [hHc]; dsimp only
        simp [LkHeapMap.insert, hpc, hnone]

private theorem lkDecChildrenOomPost_never_in_dom {cs : List (BitVec 64)}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {p : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hnone : H p = none) (h : LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P) :
    LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs
      (fun H' Q' Hq' => H' p = none ∧ P H' Q' Hq') := by
  induction cs generalizing H Q Hq with
  | nil => exact ⟨hnone, h⟩
  | cons c cs ih =>
    exact lkDecChildOomPost_mono (lkDecChildOomPost_never_in_dom hnone h)
      fun _ _ _ ⟨hn1, h1⟩ => ih hn1 h1

private theorem lkWorklistDropOomSafe_never_in_dom {PostH : LkHeapMap → Prop} {p : BitVec 64} :
    ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
      (H : LkHeapMap) (Q : List (BitVec 64)) (Hq : LkHeapMap),
      H p = none →
      LkWorklistDropOomSafe LkPersistMap.empty PostH steps cur o_cur H Q Hq →
      ∃ H', H' p = none ∧ PostH H' := by
  intro steps; induction steps with
  | zero =>
    intro cur o_cur H Q Hq hnone h
    dsimp only [LkWorklistDropOomSafe] at h
    have h' := lkDecChildrenOomPost_never_in_dom hnone h
    suffices ∀ cs H1 Q1 Hq1,
        LkDecChildrenOomPost LkPersistMap.empty H1 Q1 Hq1 cs
          (fun H' Q' Hq' => H' p = none ∧ Q' = [] ∧ Hq' = LkHeapMap.empty ∧ PostH H') →
        ∃ H', H' p = none ∧ PostH H' from this o_cur.pay.children H Q Hq h'
    intro cs; induction cs with
    | nil => intro H1 _ _ ⟨hn, _, _, hp⟩; exact ⟨H1, hn, hp⟩
    | cons c tl ihc =>
      intro H1 Q1 Hq1 hc; unfold LkDecChildrenOomPost LkDecChildOomPost at hc
      by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hskip] at hc; exact ihc _ _ _ hc
      · rw [ite_eq_right hskip] at hc; dsimp only [LkPersistMap.empty] at hc
        cases hHc : H1 c with
        | none => rw [hHc] at hc; exact False.elim hc
        | some eo =>
          rw [hHc] at hc; dsimp only at hc
          by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hl] at hc; exact ihc _ _ _ hc.1
          · rw [ite_eq_right hl] at hc; exact ihc _ _ _ hc
  | succ k ih =>
    intro cur o_cur H Q Hq hnone h
    dsimp only [LkWorklistDropOomSafe] at h
    have h' := lkDecChildrenOomPost_never_in_dom hnone h
    suffices ∀ cs H1 Q1 Hq1,
        LkDecChildrenOomPost LkPersistMap.empty H1 Q1 Hq1 cs
          (fun H2 Q2 Hq2 => H2 p = none ∧
            ((Q2 = [] ∧ Hq2 = LkHeapMap.empty ∧ PostH H2) ∨
             ∃ Q2' nxt o_nxt, Q2 = Q2' ++ [nxt] ∧ Hq2 nxt = some o_nxt ∧
               LkWorklistDropOomSafe LkPersistMap.empty PostH k nxt o_nxt H2 Q2' (Hq2.erase nxt))) →
        ∃ H', H' p = none ∧ PostH H' from this o_cur.pay.children H Q Hq h'
    intro cs; induction cs with
    | nil =>
      intro H1 _ _ ⟨hn, hbr⟩
      rcases hbr with ⟨_, _, hp⟩ | ⟨_, nxt, o_nxt, _, _, hsub⟩
      · exact ⟨H1, hn, hp⟩
      · exact ih nxt o_nxt H1 _ _ hn hsub
    | cons c tl ihc =>
      intro H1 Q1 Hq1 hc; unfold LkDecChildrenOomPost LkDecChildOomPost at hc
      by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
      · rw [ite_eq_left hskip] at hc; exact ihc _ _ _ hc
      · rw [ite_eq_right hskip] at hc; dsimp only [LkPersistMap.empty] at hc
        cases hHc : H1 c with
        | none => rw [hHc] at hc; exact False.elim hc
        | some eo =>
          rw [hHc] at hc; dsimp only at hc
          by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hl] at hc; exact ihc _ _ _ hc.1
          · rw [ite_eq_right hl] at hc; exact ihc _ _ _ hc

private theorem lkDecChildrenOomPost_exists_witness {cs : List (BitVec 64)}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P) :
    ∃ H' Q' Hq', P H' Q' Hq' := by
  induction cs generalizing H Q Hq with
  | nil => exact ⟨H, Q, Hq, h⟩
  | cons c tl ih =>
    unfold LkDecChildrenOomPost LkDecChildOomPost at h
    by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
    · rw [ite_eq_left hskip] at h; exact ih h
    · rw [ite_eq_right hskip] at h; dsimp only [LkPersistMap.empty] at h
      cases hHc : H c with
      | none => rw [hHc] at h; exact False.elim h
      | some eo =>
        rw [hHc] at h; dsimp only at h
        by_cases hl : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hl] at h; exact ih h.1
        · rw [ite_eq_right hl] at h; exact ih h

/-- Masterkey `[P0-4]` lemma: bumping a protected root `v` (`S v`) preserves `LkWorklistDropOomSafe`
across every OOM branch AND guarantees `HeapIncAt v H_base H'` (hence `LkDecNonFreeAt H' v`!) on
every terminal heap `H'`! -/
theorem lkWorklistDropOomSafe_incAtN {M : Nat} {H0 : LkHeapMap} {S : BitVec 64 → Prop}
    {v : BitVec 64} (hSv : S v) (hv0 : ∃ ov, H0 v = some ov) :
    ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
      (H_curr : LkHeapMap) (Q : List (BitVec 64)) (H_queued : LkHeapMap),
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => LkHeapLeOn S H0 H' ∧ LkHeapTcWf M H' ∧ ∀ p o, H' p = some o → LkObjCsSzWf o)
        steps cur o_cur H_curr Q H_queued →
      ∀ (H_hi : LkHeapMap),
        HeapIncAt v H_curr H_hi →
        LkWorklistDropOomSafe LkPersistMap.empty
          (fun H' => ∃ H_base, HeapIncAt v H_base H' ∧
            LkHeapLeOn S H0 H_base ∧ LkHeapTcWf M H_base ∧
            ∀ p o, H_base p = some o → LkObjCsSzWf o)
          steps cur o_cur H_hi Q H_queued := by
  let Post0 : LkHeapMap → Prop := fun H' =>
    LkHeapLeOn S H0 H' ∧ LkHeapTcWf M H' ∧ ∀ p o, H' p = some o → LkObjCsSzWf o
  let PostHi : LkHeapMap → Prop := fun H' =>
    ∃ H_base, HeapIncAt v H_base H' ∧ Post0 H_base
  have hNoEraseV : ∀ (H' : LkHeapMap), H' v = none → ¬ Post0 H' := fun H' hvN ⟨hle, _, _⟩ => by
    obtain ⟨ov, hov⟩ := hv0; obtain ⟨_, h1, _⟩ := hle v ov hSv hov; rw [hvN] at h1; cases h1
  have hStepChild : ∀ {H_b H_hi Hq : LkHeapMap} {Q : List (BitVec 64)} {c : BitVec 64}
      {Pb : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
      {Ph : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapIncAt v H_b H_hi →
      (∀ H1 Q1 Hq1, Pb H1 Q1 Hq1 → H1 v ≠ none) →
      (∀ H1 H1h Q1 Hq1, HeapIncAt v H1 H1h → Pb H1 Q1 Hq1 → Ph H1h Q1 Hq1) →
      LkDecChildOomPost H_b Hq LkPersistMap.empty Q c Pb →
      LkDecChildOomPost H_hi Hq LkPersistMap.empty Q c Ph := by
    intro H_b H_hi Hq Q c Pb Ph hInc hAlive hLift hcb
    unfold LkDecChildOomPost at hcb ⊢
    by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
    · rw [ite_eq_left hskip] at hcb ⊢; exact hLift H_b H_hi Q Hq hInc hcb
    · rw [ite_eq_right hskip] at hcb ⊢; dsimp only [LkPersistMap.empty] at hcb ⊢
      by_cases hcv : c = v
      · subst hcv
        cases hHb : H_b c with
        | none => rw [hHb] at hcb; exact False.elim hcb
        | some ob =>
          rw [hHb] at hcb; dsimp only at hcb
          have hInc2 := hInc.2; rw [hHb] at hInc2
          obtain ⟨oh, hoh, hob0, hoh0, hcap, hpay, htag, hoth, hcsz, hrc⟩ := hInc2
          rw [hoh]; dsimp only
          have hnlH : lkRcIsLastRef oh.hdr.rc = false := rcAtLeast1More_not_lastRef hrc hob0
          rw [ite_eq_right (by rw [hnlH]; decide)]
          by_cases hlb : lkRcIsLastRef ob.hdr.rc = true
          · rw [ite_eq_left hlb] at hcb
            exact False.elim (hAlive _ _ _ hcb.1 (lkHeapMap_erase_self _ _))
          · rw [ite_eq_right hlb] at hcb
            have hlbF : lkRcIsLastRef ob.hdr.rc = false := Bool.eq_false_iff.mpr hlb
            refine hLift (H_b.decSharedAt c) (H_hi.decSharedAt c) Q Hq ?_ hcb
            refine ⟨fun q hqv => by
              unfold LkHeapMap.decSharedAt; rw [hHb, hoh]; dsimp only
              simp [LkHeapMap.insert, hqv, hInc.1 q hqv], ?_⟩
            unfold LkHeapMap.decSharedAt; rw [hHb, hoh]; dsimp only
            simp only [LkHeapMap.insert, ↓reduceIte]
            have hdecNe0 : ∀ hd : LeanObjHdr, hd.rc ≠ 0#32 → lkRcIsLastRef hd.rc = false →
                (lkDecRc1 hd).rc ≠ 0#32 := by
              intro hd h0 hnl; unfold lkDecRc1
              split
              · intro hz; have ht := congrArg BitVec.toNat hz
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                  show (1#32 : BitVec 32).toNat = 1 from rfl] at ht; simp at ht; omega
              · split
                · intro hz; have ht := congrArg BitVec.toNat hz
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
                · exact h0
            have hdecFields : ∀ hd : LeanObjHdr,
                (lkDecRc1 hd).tag = hd.tag ∧ (lkDecRc1 hd).other = hd.other ∧
                (lkDecRc1 hd).csSz = hd.csSz := fun hd => by
              unfold lkDecRc1; split; · exact ⟨rfl, rfl, rfl⟩
              · split <;> exact ⟨rfl, rfl, rfl⟩
            exact ⟨{ oh with hdr := lkDecRc1 oh.hdr }, rfl,
              hdecNe0 ob.hdr hob0 hlbF, hdecNe0 oh.hdr hoh0 hnlH,
              hcap, hpay,
              by rw [(hdecFields oh.hdr).1, (hdecFields ob.hdr).1, htag],
              by rw [(hdecFields oh.hdr).2.1, (hdecFields ob.hdr).2.1, hoth],
              by rw [(hdecFields oh.hdr).2.2, (hdecFields ob.hdr).2.2, hcsz],
              rcAtLeast1More_dec1 hrc hob0 hlbF⟩
      · rw [hInc.1 c hcv]
        cases hHc : H_b c with
        | none => rw [hHc] at hcb; exact False.elim hcb
        | some eo =>
          rw [hHc] at hcb; dsimp only at hcb ⊢
          by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · rw [ite_eq_left hl] at hcb ⊢
            refine ⟨hLift (H_b.erase c) (H_hi.erase c) _ _ ?_ hcb.1,
                    hLift (H_b.insert c _) (H_hi.insert c _) _ _ ?_ hcb.2⟩
            · refine ⟨fun q hqv => by
                by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.erase]
                · simp [LkHeapMap.erase, hqc, hInc.1 q hqv], ?_⟩
              rw [lkHeapMap_erase_ne _ (Ne.symm hcv), lkHeapMap_erase_ne _ (Ne.symm hcv)]
              exact hInc.2
            · refine ⟨fun q hqv => by
                by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert]
                · simp [LkHeapMap.insert, hqc, hInc.1 q hqv], ?_⟩
              rw [lkHeapMap_insert_ne _ (Ne.symm hcv), lkHeapMap_insert_ne _ (Ne.symm hcv)]
              exact hInc.2
          · rw [ite_eq_right hl] at hcb ⊢
            refine hLift (H_b.decSharedAt c) (H_hi.decSharedAt c) _ _ ?_ hcb
            refine ⟨fun q hqv => by
              unfold LkHeapMap.decSharedAt; rw [hInc.1 c hcv, hHc]; dsimp only
              by_cases hqc : q = c
              · subst hqc; simp [LkHeapMap.insert]
              · simp [LkHeapMap.insert, hqc, hInc.1 q hqv], ?_⟩
            unfold LkHeapMap.decSharedAt; rw [hInc.1 c hcv, hHc]; dsimp only
            rw [lkHeapMap_insert_ne _ (Ne.symm hcv), lkHeapMap_insert_ne _ (Ne.symm hcv)]
            exact hInc.2
  have hStepChildren : ∀ (cs : List (BitVec 64)) {H_b H_hi Hq : LkHeapMap} {Q : List (BitVec 64)}
      {Pb Ph : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      HeapIncAt v H_b H_hi →
      (∀ H1 Q1 Hq1, Pb H1 Q1 Hq1 → H1 v ≠ none) →
      (∀ H1 H1h Q1 Hq1, HeapIncAt v H1 H1h → Pb H1 Q1 Hq1 → Ph H1h Q1 Hq1) →
      LkDecChildrenOomPost LkPersistMap.empty H_b Q Hq cs Pb →
      LkDecChildrenOomPost LkPersistMap.empty H_hi Q Hq cs Ph := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ _ _ hInc _ hLift h; exact hLift _ _ _ _ hInc h
    | cons c tl ihc =>
      intro H_b H_hi Hq Q Pb Ph hInc hAlive hLift h
      refine hStepChild hInc (fun H1 Q1 Hq1 h1 h1N => ?_)
        (fun H1 H1h Q1 Hq1 hInc1 h1 => ihc hInc1 hAlive hLift h1) h
      obtain ⟨H2, Q2, Hq2, h2N, h2P⟩ :=
        lkDecChildrenOomPost_exists_witness (lkDecChildrenOomPost_never_in_dom h1N h1)
      exact hAlive H2 Q2 Hq2 h2P h2N
  intro steps; induction steps with
  | zero =>
    intro cur o_cur H_curr Q Hq h H_hi hInc
    dsimp only [LkWorklistDropOomSafe] at h ⊢
    exact hStepChildren o_cur.pay.children hInc
      (fun H1 _ _ ⟨_, _, hp⟩ hN => hNoEraseV H1 hN hp)
      (fun H1 H1h _ _ hInc1 ⟨hQ1, hHq1, hp1⟩ => ⟨hQ1, hHq1, H1, hInc1, hp1⟩) h
  | succ k ih =>
    intro cur o_cur H_curr Q Hq h H_hi hInc
    dsimp only [LkWorklistDropOomSafe] at h ⊢
    refine hStepChildren o_cur.pay.children hInc
      (fun H1 _ _ hbr hN => ?_) (fun H1 H1h Q1 Hq1 hInc1 hbr => ?_) h
    · rcases hbr with ⟨_, _, hp⟩ | ⟨_, nxt, o_nxt, _, _, hsub⟩
      · exact hNoEraseV H1 hN hp
      · obtain ⟨H', hN', hp'⟩ := lkWorklistDropOomSafe_never_in_dom k nxt o_nxt H1 _ _ hN hsub
        exact hNoEraseV H' hN' hp'
    · rcases hbr with ⟨hQ1, hHq1, hp1⟩ | ⟨Q1', nxt, o_nxt, hQeq, hHqN, hsub⟩
      · exact Or.inl ⟨hQ1, hHq1, H1, hInc1, hp1⟩
      · exact Or.inr ⟨Q1', nxt, o_nxt, hQeq, hHqN,
          ih nxt o_nxt H1 Q1' (Hq1.erase nxt) hsub H1h hInc1⟩

theorem lkWorklistDropOomSafe_mono {Hp : LkPersistMap} {P1 P2 : LkHeapMap → Prop}
    (himp : ∀ H', P1 H' → P2 H') :
    ∀ (steps : Nat) (cur : BitVec 64) (o_cur : LkHeapObj)
      (H : LkHeapMap) (Q : List (BitVec 64)) (Hq : LkHeapMap),
      LkWorklistDropOomSafe Hp P1 steps cur o_cur H Q Hq →
      LkWorklistDropOomSafe Hp P2 steps cur o_cur H Q Hq
  | 0, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono h fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, himp _ h3⟩
  | k + 1, _, _, _, _, _, h =>
    lkDecChildrenOomPost_mono h fun _ _ _ hbr =>
      hbr.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, himp _ h3⟩)
        fun ⟨Q', nxt, o_nxt, h1, h2, hsub⟩ =>
          ⟨Q', nxt, o_nxt, h1, h2, lkWorklistDropOomSafe_mono himp k nxt o_nxt _ _ _ hsub⟩

/-- Direct corollary of `lkWorklistDropOomSafe_incAtN`: bumping a protected root `v` (`S v`)
preserves `LkDecOomSafeOnExt M H S o`! -/
theorem lkDecOomSafeOnExt_incAtN_preserved {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {v o : BitVec 64} (hSv : S v) (hvLive : ∃ ov, H v = some ov)
    (hrc : ∀ ov, H v = some ov → ov.hdr.rc ≠ 0#32)
    (hOom : LkDecOomSafeOnExt M H S o) :
    LkDecOomSafeOnExt M (H.incAtN v 1) S o := by
  have hInc := heapIncAt_of_incAtN (H := H) (v := v) hrc
  rcases hOom with hnf | ⟨eo, steps, ho, hlast, hdrop⟩
  · left
    rcases hnf with rfl | hsc | ⟨eo, heo, hnl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hov : o = v
      · subst hov; exact heapIncAt_nonFreeAt hInc ⟨eo, heo⟩
      · exact Or.inr (Or.inr ⟨eo, by rw [hInc.1 o hov]; exact heo, hnl⟩)
  · by_cases hov : o = v
    · subst hov; exact Or.inl (heapIncAt_nonFreeAt hInc ⟨eo, ho⟩)
    · right
      refine ⟨eo, steps, by rw [hInc.1 o hov]; exact ho, hlast, ?_⟩
      have hIncEr : HeapIncAt v (H.erase o) ((H.incAtN v 1).erase o) := by
        refine ⟨fun q hqv => by
          by_cases hqo : q = o
          · subst hqo; simp [LkHeapMap.erase]
          · simp [LkHeapMap.erase, hqo, hInc.1 q hqv], ?_⟩
        rw [lkHeapMap_erase_ne _ (Ne.symm hov), lkHeapMap_erase_ne _ (Ne.symm hov)]
        exact hInc.2
      have hdropHi := lkWorklistDropOomSafe_incAtN hSv hvLive steps o eo (H.erase o) []
        LkHeapMap.empty hdrop ((H.incAtN v 1).erase o) hIncEr
      have hleBack : LkHeapLe (H.incAtN v 1) H := by
        intro q ob _ hq; by_cases hqv : q = v
        · subst hqv; obtain ⟨ov, hov'⟩ := hvLive
          have h2 := hInc.2; rw [hov'] at h2
          obtain ⟨oh, hoh, _, _, _, hpay, htag, hoth, hcs, _⟩ := h2
          rw [hoh] at hq; injection hq with hEq; subst hEq
          exact ⟨ov, hov', hpay.symm, htag.symm, hoth.symm, hcs.symm⟩
        · rw [hInc.1 q hqv] at hq; exact ⟨ob, hq, rfl, rfl, rfl, rfl⟩
      exact lkWorklistDropOomSafe_mono (fun H' ⟨H_base, hInc', hleB, htcB, hcsB⟩ =>
        ⟨hleBack.to_on.trans (hleB.trans (heapIncAt_to_heapLe hInc').to_on),
         heapIncAt_to_heapTcWf hInc' htcB, heapIncAt_to_csSzWf hInc' hcsB⟩)
        steps o eo ((H.incAtN v 1).erase o) [] LkHeapMap.empty hdropHi

/-! ## 3. Cache-Buffer Disjointness, `LkTwoZoneExtInv` Rehash Swap, & Externs 14–18 -/

private theorem cell64_sep_ne {p q v1 v2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v1 ⋆ cell64 q v2 ⋆ F) m) : p ≠ q := by
  intro heq; subst heq
  have h1 : (cell64 p v1 ⋆ (cell64 p v2 ⋆ F)) m := by fperm hm
  obtain ⟨_, h2⟩ := store_cell64 (v2 + 1#64) h1
  have hvEq : v2 + 1#64 = v2 :=
    Option.some.inj ((loadVal_cell64 h2).symm.trans (loadVal_cell64 (by fperm h2)))
  have htn := congrArg BitVec.toNat hvEq
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl] at htn; omega

private theorem mapBufFoot_cell64 {entries cap : BitVec 64} {es : List LkExprMapEntryVal}
    {ac : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (he0 : entries ≠ 0#64) (hc0 : cap ≠ 0#64) (hlen : es.length = cap.toNat)
    (hm : (lkExprMapBufFoot entries cap es ac ⋆ F) m) :
    ∃ v R, (cell64 entries v ⋆ R) m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right he0] at hm
  cases es with
  | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hlen.symm)) hc0
  | cons hd _ =>
    unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm
    exact ⟨hd.key, _, by fperm hm⟩

private theorem psetBufFoot_cell64 {entries cap : BitVec 64} {es : List LkExprPairEntryVal}
    {ac : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (he0 : entries ≠ 0#64) (hc0 : cap ≠ 0#64) (hlen : es.length = cap.toNat)
    (hm : (lkExprPsetBufFoot entries cap es ac ⋆ F) m) :
    ∃ v R, (cell64 entries v ⋆ R) m := by
  unfold lkExprPsetBufFoot at hm; rw [ite_eq_right he0] at hm
  cases es with
  | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hlen.symm)) hc0
  | cons hd _ =>
    unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm
    exact ⟨hd.a, _, by fperm hm⟩

private theorem mapEntries_to_region :
    ∀ (base : BitVec 64) (es : List LkExprMapEntryVal) (m : Mem 64),
      es.length * 24 ≤ 2 ^ 64 → lkExprMapEntriesMem base es m →
      region base (es.length * 24) m
  | base, [], m, _, hm => by simpa [lkExprMapEntriesMem, region_zero] using hm
  | base, e :: tl, m, hlt, hm => by
    unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm
    have h1 : (cell64 base e.key ⋆ (cell64 (base + 8#64) e.val ⋆
        (cell (t := i32) (base + 16#64) e.keyHash ⋆ (cell (t := i32) (base + 20#64) e.state ⋆
          lkExprMapEntriesMem (base + 24#64) tl)))) m := by fperm hm
    have hR1 : (region base 8 ⋆ (region (base + 8#64) 8 ⋆
        (region (base + 16#64) 4 ⋆ (region (base + 20#64) 4 ⋆
          region (base + 24#64) (tl.length * 24))))) m := by
      have ha := sep_mono (P' := region base 8) (fun _ hx => cell_to_region hx) h1
      have hb := sep_mono_r (fun _ hx => sep_mono (P' := region (base + 8#64) 8)
        (fun _ hy => cell_to_region hy) hx) ha
      have hc := sep_mono_r (fun _ hx => sep_mono_r (fun _ hy =>
        sep_mono (P' := region (base + 16#64) 4) (fun _ hz => cell_to_region hz) hy) hx) hb
      have hd := sep_mono_r (fun _ hx => sep_mono_r (fun _ hy => sep_mono_r (fun _ hz =>
        sep_mono (P' := region (base + 20#64) 4) (fun _ hw => cell_to_region hw) hz) hy) hx) hc
      exact sep_mono_r (fun _ hx => sep_mono_r (fun _ hy => sep_mono_r (fun _ hz =>
        sep_mono_r (fun _ hw => mapEntries_to_region (base + 24#64) tl _ (by simp at hlt; omega) hw)
          hz) hy) hx) hd
    have h88 : (region base 16 ⋆ (region (base + 16#64) 4 ⋆ (region (base + 20#64) 4 ⋆
        region (base + 24#64) (tl.length * 24)))) m := by
      have h0 : ((region base 8 ⋆ region (base + 8#64) 8) ⋆
          (region (base + 16#64) 4 ⋆ (region (base + 20#64) 4 ⋆
            region (base + 24#64) (tl.length * 24)))) m := by fperm hR1
      rw [region_merge_eq (a := base) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)] at h0
      exact h0
    have h164 : (region base 20 ⋆ (region (base + 20#64) 4 ⋆
        region (base + 24#64) (tl.length * 24))) m := by
      have h0 : ((region base 16 ⋆ region (base + 16#64) 4) ⋆
          (region (base + 20#64) 4 ⋆ region (base + 24#64) (tl.length * 24))) m := by fperm h88
      rw [region_merge_eq (a := base) (n1 := 16) (n2 := 4) (n := 20) rfl (by decide)] at h0
      exact h0
    have h204 : (region base 24 ⋆ region (base + 24#64) (tl.length * 24)) m := by
      have h0 : ((region base 20 ⋆ region (base + 20#64) 4) ⋆
          region (base + 24#64) (tl.length * 24)) m := by fperm h164
      rw [region_merge_eq (a := base) (n1 := 20) (n2 := 4) (n := 24) rfl (by decide)] at h0
      exact h0
    rw [region_merge_eq (a := base) (n1 := 24) (n2 := tl.length * 24) (n := (e :: tl).length * 24)
      (by simp; omega) (by omega)] at h204
    exact h204

private theorem psetEntries_to_region :
    ∀ (base : BitVec 64) (es : List LkExprPairEntryVal) (m : Mem 64),
      es.length * 32 ≤ 2 ^ 64 → lkExprPsetEntriesMem base es m →
      region base (es.length * 32) m
  | base, [], m, _, hm => by simpa [lkExprPsetEntriesMem, region_zero] using hm
  | base, e :: tl, m, hlt, hm => by
    unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm
    have h1 : (cell64 base e.a ⋆ (cell64 (base + 8#64) e.b ⋆
        (cell (t := i32) (base + 16#64) e.ha ⋆ (cell (t := i32) (base + 20#64) e.hb ⋆
          (cell64 (base + 24#64) e.state ⋆ lkExprPsetEntriesMem (base + 32#64) tl))))) m := by
      fperm hm
    have hR : (region base 8 ⋆ (region (base + 8#64) 8 ⋆ (region (base + 16#64) 4 ⋆
        (region (base + 20#64) 4 ⋆ (region (base + 24#64) 8 ⋆
          region (base + 32#64) (tl.length * 32)))))) m := by
      have hA := sep_mono (P' := region base 8) (fun _ hx => cell_to_region hx) h1
      have hB := sep_mono_r (fun _ hx => sep_mono (P' := region (base + 8#64) 8)
        (fun _ hy => cell_to_region hy) hx) hA
      have hC := sep_mono_r (fun _ hx => sep_mono_r (fun _ hy =>
        sep_mono (P' := region (base + 16#64) 4) (fun _ hz => cell_to_region hz) hy) hx) hB
      have hD := sep_mono_r (fun _ hx => sep_mono_r (fun _ hy => sep_mono_r (fun _ hz =>
        sep_mono (P' := region (base + 20#64) 4) (fun _ hw => cell_to_region hw) hz) hy) hx) hC
      have hE := sep_mono_r (fun _ hx => sep_mono_r (fun _ hy => sep_mono_r (fun _ hz =>
        sep_mono_r (fun _ hw => sep_mono (P' := region (base + 24#64) 8)
          (fun _ hu => cell_to_region hu) hw) hz) hy) hx) hD
      exact sep_mono_r (fun _ hx => sep_mono_r (fun _ hy => sep_mono_r (fun _ hz =>
        sep_mono_r (fun _ hw => sep_mono_r (fun _ hu =>
          psetEntries_to_region (base + 32#64) tl _ (by simp at hlt; omega) hu) hw) hz) hy) hx) hE
    have h16 : (region base 16 ⋆ (region (base + 16#64) 4 ⋆ (region (base + 20#64) 4 ⋆
        (region (base + 24#64) 8 ⋆ region (base + 32#64) (tl.length * 32))))) m := by
      have h0 : ((region base 8 ⋆ region (base + 8#64) 8) ⋆
          (region (base + 16#64) 4 ⋆ (region (base + 20#64) 4 ⋆
            (region (base + 24#64) 8 ⋆ region (base + 32#64) (tl.length * 32))))) m := by fperm hR
      rw [region_merge_eq (a := base) (n1 := 8) (n2 := 8) (n := 16) rfl (by decide)] at h0; exact h0
    have h20 : (region base 20 ⋆ (region (base + 20#64) 4 ⋆
        (region (base + 24#64) 8 ⋆ region (base + 32#64) (tl.length * 32)))) m := by
      have h0 : ((region base 16 ⋆ region (base + 16#64) 4) ⋆
          (region (base + 20#64) 4 ⋆ (region (base + 24#64) 8 ⋆
            region (base + 32#64) (tl.length * 32)))) m := by fperm h16
      rw [region_merge_eq (a := base) (n1 := 16) (n2 := 4) (n := 20) rfl (by decide)] at h0
      exact h0
    have h24 : (region base 24 ⋆ (region (base + 24#64) 8 ⋆
        region (base + 32#64) (tl.length * 32))) m := by
      have h0 : ((region base 20 ⋆ region (base + 20#64) 4) ⋆
          (region (base + 24#64) 8 ⋆ region (base + 32#64) (tl.length * 32))) m := by fperm h20
      rw [region_merge_eq (a := base) (n1 := 20) (n2 := 4) (n := 24) rfl (by decide)] at h0
      exact h0
    have h32 : (region base 32 ⋆ region (base + 32#64) (tl.length * 32)) m := by
      have h0 : ((region base 24 ⋆ region (base + 24#64) 8) ⋆
          region (base + 32#64) (tl.length * 32)) m := by fperm h24
      rw [region_merge_eq (a := base) (n1 := 24) (n2 := 8) (n := 32) rfl (by decide)] at h0
      exact h0
    rw [region_merge_eq (a := base) (n1 := 32) (n2 := tl.length * 32) (n := (e :: tl).length * 32)
      (by simp; omega) (by omega)] at h32
    exact h32

theorem mapBufFoot_to_region {ms : SfMapState} (hwf : ms.Wf) (hne : ms.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap m) :
    region ms.entries ms.allocCap m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
  obtain ⟨hlen, hlt, _, hle, hfit, _⟩ := hwf.2.2.2 hne
  have h1 := sep_mono (P' := region ms.entries (ms.cap.toNat * 24))
    (fun _ hx => hlen ▸ mapEntries_to_region ms.entries ms.es _ (by omega) hx) hm
  rw [region_merge_eq (a := ms.entries) (n1 := ms.cap.toNat * 24)
    (n2 := ms.allocCap - ms.cap.toNat * 24) (n := ms.allocCap) (by omega) hfit] at h1
  exact h1

theorem psetBufFoot_to_region {ps : SfPsetState} (hwf : ps.Wf) (hne : ps.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap m) :
    region ps.entries ps.allocCap m := by
  unfold lkExprPsetBufFoot at hm; rw [ite_eq_right hne] at hm
  obtain ⟨hlen, hlt, _, hle, hfit, _⟩ := hwf.2.2.2 hne
  have h1 := sep_mono (P' := region ps.entries (ps.cap.toNat * 32))
    (fun _ hx => hlen ▸ psetEntries_to_region ps.entries ps.es _ (by omega) hx) hm
  rw [region_merge_eq (a := ps.entries) (n1 := ps.cap.toNat * 32)
    (n2 := ps.allocCap - ps.cap.toNat * 32) (n := ps.allocCap) (by omega) hfit] at h1
  exact h1

theorem mapCountUsed_set_empty :
    ∀ (es : List LkExprMapEntryVal) (dst : Nat) (hdst : dst < es.length) (e' : LkExprMapEntryVal),
      (es[dst]'hdst).state = 0#32 →
      lkExprMapCountUsed (es.set dst e') ≤ lkExprMapCountUsed es + 1
  | [], _, h, _, _ => by cases h
  | _ :: _, 0, _, _, _ => by
    simp only [List.set_cons_zero, lkExprMapCountUsed]; split <;> split <;> omega
  | _ :: tl, dst + 1, h, e', h0 => by
    simp only [List.set_cons_succ, lkExprMapCountUsed]
    have ih := mapCountUsed_set_empty tl dst (by simp at h; omega) e' h0; split <;> omega

theorem mapCountUsed_set_used :
    ∀ (es : List LkExprMapEntryVal) (dst : Nat) (hdst : dst < es.length) (v' : BitVec 64),
      lkExprMapCountUsed (es.set dst { es[dst]'hdst with val := v' }) = lkExprMapCountUsed es
  | [], _, h, _ => by cases h
  | _ :: _, 0, _, _ => by simp [lkExprMapCountUsed]
  | _ :: tl, dst + 1, h, v' => by
    simp only [List.set_cons_succ, lkExprMapCountUsed, List.getElem_cons_succ]
    rw [mapCountUsed_set_used tl dst (by simp at h; omega) v']

theorem psetCountUsed_set_empty :
    ∀ (es : List LkExprPairEntryVal) (dst : Nat) (hdst : dst < es.length) (e' : LkExprPairEntryVal),
      (es[dst]'hdst).state = 0#64 →
      lkExprPsetCountUsed (es.set dst e') ≤ lkExprPsetCountUsed es + 1
  | [], _, h, _, _ => by cases h
  | _ :: _, 0, _, _, _ => by
    simp only [List.set_cons_zero, lkExprPsetCountUsed]; split <;> split <;> omega
  | _ :: tl, dst + 1, h, e', h0 => by
    simp only [List.set_cons_succ, lkExprPsetCountUsed]
    have ih := psetCountUsed_set_empty tl dst (by simp at h; omega) e' h0; split <;> omega

theorem sfTcCaches_map_focus {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfCacheSlot) (hm : (cs.mem st ⋆ R) m) :
    ((sfGetMap cs slot).mem (slot.addr st) ⋆ sfRestMapMem cs slot st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfGetMap, sfRestMapMem, SfCacheSlot.addr] at hm ⊢; fperm hm)

theorem sfTcCaches_map_unfocus {st : BitVec 64} {cs : SfTcCaches} {ms : SfMapState}
    {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot)
    (hm : (ms.mem (slot.addr st) ⋆ sfRestMapMem cs slot st ⋆ R) m) :
    ((sfSetMap cs slot ms).mem st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfSetMap, sfRestMapMem, SfCacheSlot.addr] at hm ⊢; fperm hm)

theorem sfTcCaches_pset_focus {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfPsetSlot) (hm : (cs.mem st ⋆ R) m) :
    ((sfGetPset cs slot).mem (slot.addr st) ⋆ sfRestPsetMem cs slot st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfGetPset, sfRestPsetMem, SfPsetSlot.addr] at hm ⊢; fperm hm)

theorem sfTcCaches_pset_unfocus {st : BitVec 64} {cs : SfTcCaches} {ps : SfPsetState}
    {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot)
    (hm : (ps.mem (slot.addr st) ⋆ sfRestPsetMem cs slot st ⋆ R) m) :
    ((sfSetPset cs slot ps).mem st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfSetPset, sfRestPsetMem, SfPsetSlot.addr] at hm ⊢; fperm hm)

private theorem sep_buf_ne {P1 P2 F : Mem 64 → Prop} {p1 p2 : BitVec 64} {m : Mem 64}
    (h1 : ∀ mA, P1 mA → ∃ v R, (cell64 p1 v ⋆ R) mA)
    (h2 : ∀ mB, (P2 ⋆ F) mB → ∃ v R, (cell64 p2 v ⋆ R) mB)
    (hm : (P1 ⋆ (P2 ⋆ F)) m) : p1 ≠ p2 := by
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨v1, R1, hA'⟩ := h1 mA hA; obtain ⟨v2, R2, hB'⟩ := h2 mB hB
  exact cell64_sep_ne (by have hc := sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB'⟩; fperm hc)

private theorem sfTcCaches_bufs_sep {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cs.mem st ⋆ R) m) :
    ∃ Rh : Mem 64 → Prop,
      (lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap ⋆
       lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
         cs.mInferOnly.allocCap ⋆
       lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap ⋆
       lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
         cs.mWhnfCore.allocCap ⋆
       lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap ⋆
       lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap ⋆
       lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap ⋆ Rh) m := by
  unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
  exact ⟨lkExprMapHdrMem (st + 40#64) cs.mInfer.entries cs.mInfer.cap cs.mInfer.len ⋆
    lkExprMapHdrMem (st + 64#64) cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.len ⋆
    lkExprMapHdrMem (st + 88#64) cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.len ⋆
    lkExprMapHdrMem (st + 112#64) cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.len ⋆
    lkExprMapHdrMem (st + 136#64) cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.len ⋆
    lkExprPsetHdrMem (st + 160#64) cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.len ⋆
    lkExprPsetHdrMem (st + 184#64) cs.pFail.entries cs.pFail.cap cs.pFail.len ⋆ R, by fperm hm⟩

private theorem sfTcCaches_bufs_disj_pairs {env lkenv lps fvSt H st} {cs : SfTcCaches}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : cs.Wf env lkenv lps fvSt H) (hm : (cs.mem st ⋆ R) m) :
    let e1 := cs.mInfer.entries; let e2 := cs.mInferOnly.entries
    let e3 := cs.mWhnf.entries; let e4 := cs.mWhnfCore.entries
    let e5 := cs.mUnfold.entries; let e6 := cs.pDefEq.entries; let e7 := cs.pFail.entries
    (e1 ≠ 0#64 → e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e1 ≠ e5 ∧ e1 ≠ e6 ∧ e1 ≠ e7) ∧
    (e2 ≠ 0#64 → e2 ≠ e1 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ e5 ∧ e2 ≠ e6 ∧ e2 ≠ e7) ∧
    (e3 ≠ 0#64 → e3 ≠ e1 ∧ e3 ≠ e2 ∧ e3 ≠ e4 ∧ e3 ≠ e5 ∧ e3 ≠ e6 ∧ e3 ≠ e7) ∧
    (e4 ≠ 0#64 → e4 ≠ e1 ∧ e4 ≠ e2 ∧ e4 ≠ e3 ∧ e4 ≠ e5 ∧ e4 ≠ e6 ∧ e4 ≠ e7) ∧
    (e5 ≠ 0#64 → e5 ≠ e1 ∧ e5 ≠ e2 ∧ e5 ≠ e3 ∧ e5 ≠ e4 ∧ e5 ≠ e6 ∧ e5 ≠ e7) ∧
    (e6 ≠ 0#64 → e6 ≠ e1 ∧ e6 ≠ e2 ∧ e6 ≠ e3 ∧ e6 ≠ e4 ∧ e6 ≠ e5 ∧ e6 ≠ e7) ∧
    (e7 ≠ 0#64 → e7 ≠ e1 ∧ e7 ≠ e2 ∧ e7 ≠ e3 ∧ e7 ≠ e4 ∧ e7 ≠ e5 ∧ e7 ≠ e6) := by
  rcases hcs with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _⟩
  obtain ⟨Rh, hb⟩ := sfTcCaches_bufs_sep hm
  let b1 := lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap
  let b2 := lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
    cs.mInferOnly.allocCap
  let b3 := lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap
  let b4 := lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
    cs.mWhnfCore.allocCap
  let b5 := lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap
  let b6 := lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap
  let b7 := lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap
  have hb' : (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh) m := hb
  have mm : ∀ {m1 m2 : SfMapState}, m1.Wf → m2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprMapBufFoot m2.entries m2.cap m2.es m2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ m2.entries := fun {m1 m2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : m2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_buf_ne
        (fun _ hA => mapBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2.2 h1).1
          (by rw [sep_emp]; exact hA))
        (fun _ hB => mapBufFoot_cell64 h2 (fun h => h2 (hw2.2.1.mpr h)) (hw2.2.2.2 h2).1 hB)
        (by fperm hsep)
  have mp : ∀ {m1 : SfMapState} {p2 : SfPsetState}, m1.Wf → p2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ p2.entries := fun {m1 p2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_buf_ne
        (fun _ hA => mapBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2.2 h1).1
          (by rw [sep_emp]; exact hA))
        (fun _ hB => psetBufFoot_cell64 h2 (fun h => h2 (hw2.2.1.mpr h)) (hw2.2.2.2 h2).1 hB)
        (by fperm hsep)
  have pp : ∀ {p1 p2 : SfPsetState}, p1.Wf → p2.Wf →
      (∃ F, (lkExprPsetBufFoot p1.entries p1.cap p1.es p1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      p1.entries ≠ 0#64 → p1.entries ≠ p2.entries := fun {p1 p2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_buf_ne
        (fun _ hA => psetBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2.2 h1).1
          (by rw [sep_emp]; exact hA))
        (fun _ hB => psetBufFoot_cell64 h2 (fun h => h2 (hw2.2.1.mpr h)) (hw2.2.2.2 h2).1 hB)
        (by fperm hsep)
  have d12 := mm w1 w2 ⟨b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d13 := mm w1 w3 ⟨b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d14 := mm w1 w4 ⟨b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d15 := mm w1 w5 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d16 := mp w1 w6 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d17 := mp w1 w7 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩
  have d23 := mm w2 w3 ⟨b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d24 := mm w2 w4 ⟨b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d25 := mm w2 w5 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d26 := mp w2 w6 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d27 := mp w2 w7 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩
  have d34 := mm w3 w4 ⟨b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d35 := mm w3 w5 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d36 := mp w3 w6 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d37 := mp w3 w7 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩
  have d45 := mm w4 w5 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d46 := mp w4 w6 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d47 := mp w4 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩
  have d56 := mp w5 w6 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh, by fperm hb'⟩
  have d57 := mp w5 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh, by fperm hb'⟩
  have d67 := pp w6 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh, by fperm hb'⟩
  have sym : ∀ {a b : BitVec 64}, (a ≠ 0#64 → a ≠ b) → (b ≠ 0#64 → b ≠ a) :=
    fun h hb heq => h (heq ▸ hb) heq.symm
  exact
    ⟨fun h => ⟨d12 h, d13 h, d14 h, d15 h, d16 h, d17 h⟩,
     fun h => ⟨sym d12 h, d23 h, d24 h, d25 h, d26 h, d27 h⟩,
     fun h => ⟨sym d13 h, sym d23 h, d34 h, d35 h, d36 h, d37 h⟩,
     fun h => ⟨sym d14 h, sym d24 h, sym d34 h, d45 h, d46 h, d47 h⟩,
     fun h => ⟨sym d15 h, sym d25 h, sym d35 h, sym d45 h, d56 h, d57 h⟩,
     fun h => ⟨sym d16 h, sym d26 h, sym d36 h, sym d46 h, sym d56 h, d67 h⟩,
     fun h => ⟨sym d17 h, sym d27 h, sym d37 h, sym d47 h, sym d57 h, sym d67 h⟩⟩

theorem bufLive_get_map {env lkenv lps fvSt H st} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfCacheSlot) (hcs : cs.Wf env lkenv lps fvSt H)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  have hd := sfTcCaches_bufs_disj_pairs hcs hm
  have hstep : ∀ {ext : AllocMap} {p q : BitVec 64} {c : Nat},
      (p ≠ 0#64 → q ≠ p) → (if p = 0#64 then ext else AllocMap.insert ext p c) q = ext q := by
    intro ext p q c hne'; by_cases hp : p = 0#64
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; simp [AllocMap.insert, hne' hp]
  cases slot <;> dsimp only [sfGetMap, SfTcCaches.bufLive] at hne ⊢
  · obtain ⟨h12, h13, h14, h15, h16, h17⟩ := hd.1 hne
    rw [hstep (fun _ => h17), hstep (fun _ => h16), hstep (fun _ => h15), hstep (fun _ => h14),
      hstep (fun _ => h13), hstep (fun _ => h12), ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, h23, h24, h25, h26, h27⟩ := hd.2.1 hne
    rw [hstep (fun _ => h27), hstep (fun _ => h26), hstep (fun _ => h25), hstep (fun _ => h24),
      hstep (fun _ => h23), ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, _, h34, h35, h36, h37⟩ := hd.2.2.1 hne
    rw [hstep (fun _ => h37), hstep (fun _ => h36), hstep (fun _ => h35), hstep (fun _ => h34),
      ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, _, _, h45, h46, h47⟩ := hd.2.2.2.1 hne
    rw [hstep (fun _ => h47), hstep (fun _ => h46), hstep (fun _ => h45), ite_eq_right hne]
    simp [AllocMap.insert]
  · obtain ⟨_, _, _, _, h56, h57⟩ := hd.2.2.2.2.1 hne
    rw [hstep (fun _ => h57), hstep (fun _ => h56), ite_eq_right hne]; simp [AllocMap.insert]

theorem bufLive_get_pset {env lkenv lps fvSt H st} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfPsetSlot) (hcs : cs.Wf env lkenv lps fvSt H)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetPset cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetPset cs slot).entries = some (sfGetPset cs slot).allocCap := by
  have hd := sfTcCaches_bufs_disj_pairs hcs hm
  have hstep : ∀ {ext : AllocMap} {p q : BitVec 64} {c : Nat},
      (p ≠ 0#64 → q ≠ p) → (if p = 0#64 then ext else AllocMap.insert ext p c) q = ext q := by
    intro ext p q c hne'; by_cases hp : p = 0#64
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; simp [AllocMap.insert, hne' hp]
  cases slot <;> dsimp only [sfGetPset, SfTcCaches.bufLive] at hne ⊢
  · obtain ⟨_, _, _, _, _, h67⟩ := hd.2.2.2.2.2.1 hne
    rw [hstep (fun _ => h67), ite_eq_right hne]; simp [AllocMap.insert]
  · rw [ite_eq_right hne]; simp [AllocMap.insert]

private def bufLiveList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl => if b = 0#64 then bufLiveList tl else AllocMap.insert (bufLiveList tl) b c

private theorem bufLiveList_none_of_not_mem :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      (∀ x ∈ xs, x.1 ≠ q) → bufLiveList xs q = none
  | [], _, _ => rfl
  | (b, c) :: tl, q, hall => by
    unfold bufLiveList; by_cases hb : b = 0#64
    · rw [ite_eq_left hb]
      exact bufLiveList_none_of_not_mem fun x hx => hall x (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right hb, AllocMap.insert_ne _ (Ne.symm (hall (b, c) List.mem_cons_self))]
      exact bufLiveList_none_of_not_mem fun x hx => hall x (List.mem_cons_of_mem _ hx)

private theorem bufLiveList_not_mem_of_none :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      q ≠ 0#64 → bufLiveList xs q = none → ∀ x ∈ xs, x.1 ≠ q
  | [], _, _, _, _, h => nomatch h
  | (b, c) :: tl, q, hq0, hn, x, hx => by
    unfold bufLiveList at hn
    by_cases hb : b = 0#64
    · rw [ite_eq_left hb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fun h => hq0 (h.symm.trans hb)
      · exact bufLiveList_not_mem_of_none hq0 hn x hx'
    · rw [ite_eq_right hb] at hn
      have hqb : q ≠ b := fun h => by subst h; simp [AllocMap.insert] at hn
      rw [AllocMap.insert_ne _ hqb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Ne.symm hqb
      · exact bufLiveList_not_mem_of_none hq0 hn x hx'

private theorem bufLiveList_swap {pre post : List (BitVec 64 × Nat)}
    {oldB newB : BitVec 64} {oldC newC : Nat}
    (hneNew : newB ≠ 0#64)
    (hNewNone : bufLiveList (pre ++ (oldB, oldC) :: post) newB = none)
    (hOldDisj : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    bufLiveList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (bufLiveList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (bufLiveList (pre ++ (oldB, oldC) :: post)) newB newC).erase oldB := by
  have hNotNew := bufLiveList_not_mem_of_none hneNew hNewNone
  have hOldNeNew : oldB ≠ newB := hNotNew (oldB, oldC) (by simp)
  induction pre with
  | nil =>
    funext q; simp only [List.nil_append, bufLiveList, ite_eq_right hneNew]
    by_cases hqn : q = newB
    · subst hqn; simp only [AllocMap.insert_self]
      by_cases ho : oldB = 0#64
      · rw [ite_eq_left ho, AllocMap.insert_self]
      · rw [ite_eq_right ho, AllocMap.erase_ne _ hOldNeNew.symm, AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqn]
      by_cases ho : oldB = 0#64
      · rw [ite_eq_left ho, ite_eq_left ho, AllocMap.insert_ne _ hqn]
      · rw [ite_eq_right ho, ite_eq_right ho]
        by_cases hqo : q = oldB
        · subst hqo; rw [AllocMap.erase_self]
          exact bufLiveList_none_of_not_mem (hOldDisj ho).2
        · rw [AllocMap.erase_ne _ hqo, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqo]
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    have hNewTl : bufLiveList (tl ++ (oldB, oldC) :: post) newB = none := by
      refine bufLiveList_none_of_not_mem fun x hx =>
        hNotNew x (List.mem_cons_of_mem _ hx)
    have hih := ih hNewTl (fun ho => ⟨fun x hx => (hOldDisj ho).1 x (List.mem_cons_of_mem _ hx),
      (hOldDisj ho).2⟩) (fun x hx => hNotNew x (List.mem_cons_of_mem _ hx))
    have hbn : b ≠ newB := hNotNew (b, c) List.mem_cons_self
    funext q; simp only [List.cons_append, bufLiveList]
    by_cases hb0 : b = 0#64
    · rw [ite_eq_left hb0, ite_eq_left hb0, hih]
    · rw [ite_eq_right hb0, ite_eq_right hb0]
      by_cases hqb : q = b
      · subst hqb; rw [AllocMap.insert_self]
        by_cases ho : oldB = 0#64
        · rw [ite_eq_left ho, AllocMap.insert_ne _ hbn, AllocMap.insert_self]
        · have hbo : q ≠ oldB := (hOldDisj ho).1 (q, c) List.mem_cons_self
          rw [ite_eq_right ho, AllocMap.erase_ne _ hbo, AllocMap.insert_ne _ hbn,
            AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqb, hih]
        by_cases ho : oldB = 0#64
        · rw [ite_eq_left ho, ite_eq_left ho]
          by_cases hqn : q = newB
          · subst hqn; simp [AllocMap.insert]
          · rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqb]
        · rw [ite_eq_right ho, ite_eq_right ho]
          by_cases hqo : q = oldB
          · subst hqo; simp [AllocMap.erase]
          · rw [AllocMap.erase_ne _ hqo, AllocMap.erase_ne _ hqo]
            by_cases hqn : q = newB
            · subst hqn; simp [AllocMap.insert]
            · rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqb]

theorem bufLive_swap_map {env lkenv lps fvSt H st} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : cs.Wf env lkenv lps fvSt H) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ms'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ms'.entries = none) :
    (sfSetMap cs slot ms').bufLive =
      if (sfGetMap cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ms'.entries ms'.allocCap
      else (AllocMap.insert cs.bufLive ms'.entries ms'.allocCap).erase
        (sfGetMap cs slot).entries := by
  have hd := sfTcCaches_bufs_disj_pairs hcs hm
  cases slot
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap),
               (cs.mInferOnly.entries, cs.mInferOnly.allocCap)])
      (post := []) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         fun _ h => nomatch h⟩
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact a.symm⟩
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

theorem bufLive_swap_pset {env lkenv lps fvSt H st} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : cs.Wf env lkenv lps fvSt H) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ps'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ps'.entries = none) :
    (sfSetPset cs slot ps').bufLive =
      if (sfGetPset cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ps'.entries ps'.allocCap
      else (AllocMap.insert cs.bufLive ps'.entries ps'.allocCap).erase
        (sfGetPset cs slot).entries := by
  have hd := sfTcCaches_bufs_disj_pairs hcs hm
  cases slot
  · exact bufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact f.symm,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact bufLiveList_swap
      (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.2 ho
        ⟨(fun _ h => nomatch h),
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

@[expose] def lkZoneCore_swap_ext {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (regs1 : List RegionEntry) (oldB newB : BitVec 64) (oldCap newCap : Nat)
    (hnewNone : w.live newB = none)
    (holdDisj : oldB ≠ 0#64 → oldB ∉ w.addrs ∧ (0 < w.rm.delCap → oldB ≠ w.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (oldB, lc) → False) ∧
      ext oldB = some oldCap) :
    let live1 := if oldB = 0#64 then AllocMap.insert w.live newB newCap
                 else (AllocMap.insert w.live newB newCap).erase oldB
    let ext1 := if oldB = 0#64 then AllocMap.insert ext newB newCap
                else (AllocMap.insert ext newB newCap).erase oldB
    ∀ {F' : Mem 64 → Prop} {m' : Mem 64},
      (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F') m' →
      LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0 := by
  intro live1 ext1 F' m' _
  have hneNew : ∀ q c, w.live q = some c → q ≠ newB := fun q c hq heq => by
    subst heq; rw [hnewNone] at hq; cases hq
  have hliveEq : ∀ q, q ≠ newB → (oldB ≠ 0#64 → q ≠ oldB) → live1 q = w.live q :=
    fun q hqn hqo => by
    dsimp only [live1]; by_cases ho : oldB = 0#64
    · rw [ite_eq_left ho, AllocMap.insert_ne _ hqn]
    · rw [ite_eq_right ho, AllocMap.erase_ne _ (hqo ho), AllocMap.insert_ne _ hqn]
  have hextEq : ∀ q, q ≠ newB → (oldB ≠ 0#64 → q ≠ oldB) → ext1 q = ext q := fun q hqn hqo => by
    dsimp only [ext1]; by_cases ho : oldB = 0#64
    · rw [ite_eq_left ho, AllocMap.insert_ne _ hqn]
    · rw [ite_eq_right ho, AllocMap.erase_ne _ (hqo ho), AllocMap.insert_ne _ hqn]
  refine
    { w with
      regs := regs1, live := live1,
      capPos := fun hp =>
        let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hp
        ⟨h1, by rw [hliveEq _ (hneNew _ _ h2) (fun ho => ((holdDisj ho).2.1 hp).symm)]; exact h2,
         h3, h4, h5⟩,
      extra := fun q c hqc => by
        by_cases hqn : q = newB
        · subst hqn
          dsimp only [ext1, live1] at hqc ⊢
          by_cases ho : oldB = 0#64
          · rw [ite_eq_left ho] at hqc ⊢; rw [AllocMap.insert_self] at hqc ⊢; exact hqc
          · rw [ite_eq_right ho] at hqc ⊢
            have hneO : q ≠ oldB := Ne.symm (hneNew _ _ (w.extra _ _ (holdDisj ho).2.2.2))
            rw [AllocMap.erase_ne _ hneO, AllocMap.insert_self] at hqc ⊢; exact hqc
        · by_cases hqo : oldB ≠ 0#64 ∧ q = oldB
          · rcases hqo with ⟨ho, rfl⟩
            dsimp only [ext1] at hqc; rw [ite_eq_right ho, AllocMap.erase_self] at hqc; cases hqc
          · have hqo' : oldB ≠ 0#64 → q ≠ oldB := fun ho heq => hqo ⟨ho, heq⟩
            rw [hextEq q hqn hqo'] at hqc; rw [hliveEq q hqn hqo']; exact w.extra q c hqc,
      objWf := fun q o hqo => by
        have hw := w.objWf q o hqo
        have hqIn : q ∈ w.addrs := by
          rcases hqo with h1 | h2
          · exact (w.domH q).mp ⟨o, h1⟩
          · unfold LkHeapMap.empty at h2; cases h2
        have hqn : q ≠ newB := hneNew _ _ hw.2.2.2.2.1
        have hqo' : oldB ≠ 0#64 → q ≠ oldB := fun ho heq => (holdDisj ho).1 (heq ▸ hqIn)
        refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
          by rw [hliveEq q hqn hqo']; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun mpD lc hmp => ?_⟩
        have wm := hw.2.2.2.2.2.2 mpD lc hmp
        have hmn : mpD ≠ newB := hneNew _ _ wm.2.2
        have hmo : oldB ≠ 0#64 → mpD ≠ oldB := fun ho heq => by
          rcases hqo with h1 | h2
          · exact (holdDisj ho).2.2.1 q o lc h1 (heq ▸ hmp)
          · unfold LkHeapMap.empty at h2; cases h2
        exact ⟨wm.1, wm.2.1, by rw [hliveEq mpD hmn hmo]; exact wm.2.2⟩,
      liveDom := fun q => by
        by_cases hqn : q = newB
        · subst hqn
          have h1 : ∃ c, live1 q = some c := ⟨newCap, by
            dsimp only [live1]; by_cases ho : oldB = 0#64
            · rw [ite_eq_left ho, AllocMap.insert_self]
            · rw [ite_eq_right ho,
                AllocMap.erase_ne _ (Ne.symm (hneNew _ _ (w.extra _ _ (holdDisj ho).2.2.2))),
                AllocMap.insert_self]⟩
          have h2 : ∃ c, ext1 q = some c := ⟨newCap, by
            dsimp only [ext1]; by_cases ho : oldB = 0#64
            · rw [ite_eq_left ho, AllocMap.insert_self]
            · rw [ite_eq_right ho,
                AllocMap.erase_ne _ (Ne.symm (hneNew _ _ (w.extra _ _ (holdDisj ho).2.2.2))),
                AllocMap.insert_self]⟩
          exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl h2))), fun _ => h1⟩
        · by_cases hqo : oldB ≠ 0#64 ∧ q = oldB
          · rcases hqo with ⟨ho, rfl⟩
            obtain ⟨hNotA, hNotDs, hNotMpz, _⟩ := holdDisj ho
            constructor
            · rintro ⟨c, hc⟩; dsimp only [live1] at hc
              rw [ite_eq_right ho, AllocMap.erase_self] at hc; cases hc
            · rintro (hA | hQ | ⟨hp, hds⟩ | ⟨c, hc⟩ | ⟨r, o, lc, hro, hmp⟩)
              · exact absurd hA hNotA
              · cases hQ
              · exact absurd hds (hNotDs hp)
              · dsimp only [ext1] at hc; rw [ite_eq_right ho, AllocMap.erase_self] at hc; cases hc
              · rcases hro with h1 | h2
                · exact False.elim (hNotMpz r o lc h1 hmp)
                · unfold LkHeapMap.empty at h2; cases h2
          · have hqo' : oldB ≠ 0#64 → q ≠ oldB := fun ho heq => hqo ⟨ho, heq⟩
            rw [hliveEq q hqn hqo', hextEq q hqn hqo']; exact w.liveDom q }

theorem sfSlot_entryOk_exprs {env lkenv lps fvSt H k v} (slot : SfCacheSlot)
    (h : slot.entryOk env lkenv lps fvSt H k v) :
    (∃ kE, LiveExprIn H k kE) ∧ (∃ vE, LiveExprIn H v vE) := by
  cases slot <;> (rcases h with ⟨kE, vE, hk, hv, _⟩; exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩)

theorem sfSlot_entryOk_mono {env lkenv lps fvSt H H' k v} (slot : SfCacheSlot)
    (hle : H ⊆_heap H') (h : slot.entryOk env lkenv lps fvSt H k v) :
    slot.entryOk env lkenv lps fvSt H' k v := by
  cases slot with
  | infer | inferOnly => exact sfInferEntryOk_mono_on hle (heapClosed_true H) trivial trivial h
  | whnf | whnfCore | unfold =>
    exact sfWhnfEntryOk_mono_on hle (heapClosed_true H) trivial trivial h

theorem sfPsetSlot_entryOk_mono {env lkenv lps fvSt H H' a b} (slot : SfPsetSlot)
    (hle : H ⊆_heap H') (h : slot.entryOk env lkenv lps fvSt H a b) :
    slot.entryOk env lkenv lps fvSt H' a b := by
  cases slot with
  | defEq => exact sfDefEqEntryOk_mono_on hle (heapClosed_true H) trivial trivial h
  | fail => exact sfFailEntryOk_mono_on hle (heapClosed_true H) trivial trivial h

theorem sfPsetSlot_entryOk_symm {env lkenv lps fvSt H a b} (slot : SfPsetSlot)
    (h : slot.entryOk env lkenv lps fvSt H a b) : slot.entryOk env lkenv lps fvSt H b a := by
  cases slot with
  | defEq =>
    rcases h with ⟨aE, bE, ha, hb, hpost⟩
    exact ⟨bE, aE, hb, ha, fun Δ x y A hc htr hxT =>
      hpost Δ x y A hc (htr.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)) hxT⟩
  | fail => exact ⟨h.2, h.1⟩

theorem sfTcCaches_getMap_wf {env lkenv lps fvSt H} {cs : SfTcCaches} (slot : SfCacheSlot)
    (hcs : cs.Wf env lkenv lps fvSt H) :
    (sfGetMap cs slot).Wf ∧
      SfMapSemOk (slot.entryOk env lkenv lps fvSt H) (sfGetMap cs slot).es := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, _, _, _, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›⟩

theorem sfTcCaches_getPset_wf {env lkenv lps fvSt H} {cs : SfTcCaches} (slot : SfPsetSlot)
    (hcs : cs.Wf env lkenv lps fvSt H) :
    (sfGetPset cs slot).Wf ∧
      SfPsetSemOk (slot.entryOk env lkenv lps fvSt H) (sfGetPset cs slot).es := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, w6, s6, w7, s7⟩
  cases slot <;> exact ⟨‹_›, ‹_›⟩

theorem sfTcCaches_wf_setMap {env lkenv lps fvSt H} {cs : SfTcCaches}
    (slot : SfCacheSlot) (ms' : SfMapState) (hcs : cs.Wf env lkenv lps fvSt H)
    (hW' : ms'.Wf) (hS' : SfMapSemOk (slot.entryOk env lkenv lps fvSt H) ms'.es) :
    (sfSetMap cs slot ms').Wf env lkenv lps fvSt H := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  cases slot <;> dsimp only [sfSetMap]
  · exact ⟨hW', hS', w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  · exact ⟨w1, s1, hW', hS', w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  · exact ⟨w1, s1, w2, s2, hW', hS', w4, s4, w5, s5, w6, s6, w7, s7⟩
  · exact ⟨w1, s1, w2, s2, w3, s3, hW', hS', w5, s5, w6, s6, w7, s7⟩
  · exact ⟨w1, s1, w2, s2, w3, s3, w4, s4, hW', hS', w6, s6, w7, s7⟩

theorem sfTcCaches_wf_setPset {env lkenv lps fvSt H} {cs : SfTcCaches}
    (slot : SfPsetSlot) (ps' : SfPsetState) (hcs : cs.Wf env lkenv lps fvSt H)
    (hW' : ps'.Wf) (hS' : SfPsetSemOk (slot.entryOk env lkenv lps fvSt H) ps'.es) :
    (sfSetPset cs slot ps').Wf env lkenv lps fvSt H := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  cases slot <;> dsimp only [sfSetPset]
  · exact ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, hW', hS', w7, s7⟩
  · exact ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, hW', hS'⟩

theorem sfTcCaches_bufLive_same_map {cs : SfTcCaches} {slot : SfCacheSlot}
    {ms' : SfMapState} (he : ms'.entries = (sfGetMap cs slot).entries)
    (hc : ms'.allocCap = (sfGetMap cs slot).allocCap) :
    (sfSetMap cs slot ms').bufLive = cs.bufLive := by
  cases slot <;> (dsimp only [sfSetMap, sfGetMap, SfTcCaches.bufLive] at he hc ⊢; rw [he, hc])

theorem sfTcCaches_bufLive_same_pset {cs : SfTcCaches} {slot : SfPsetSlot}
    {ps' : SfPsetState} (he : ps'.entries = (sfGetPset cs slot).entries)
    (hc : ps'.allocCap = (sfGetPset cs slot).allocCap) :
    (sfSetPset cs slot ps').bufLive = cs.bufLive := by
  cases slot <;> (dsimp only [sfSetPset, sfGetPset, SfTcCaches.bufLive] at he hc ⊢; rw [he, hc])

theorem lkZoneCore_to_mapHeapWf {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {mSub m : Mem 64} {F : Mem 64 → Prop}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (htc : LkHeapTcWf M H) (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m) (hLift : (F ⋆ Eq mSub) m) :
    LkMapHeapWf M w.live H w.addrs mSub :=
  ⟨w.nd, w.domH, htc,
   fun p md e' k s hExpr hMem => hNoSyn p md e' k s (lkExprMemAt_lift_b hLift hExpr) hMem,
   fun p o hp =>
     let hw := w.objWf p o (Or.inl hp)
     ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
      hw.2.2.2.2.2.2⟩⟩


end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfGetMap
#assert_std3 sfSetMap
#assert_std3 sfRestMapMem
#assert_std3 sfGetPset
#assert_std3 sfSetPset
#assert_std3 sfRestPsetMem
#assert_std3 SfMapEvictSafe
#assert_std3 lkExpr_eqv_symm
#assert_std3 twoZoneEdge_mono
#assert_std3 heapReach_mono_on
#assert_std3 RcAtLeast1More
#assert_std3 HeapIncAt
#assert_std3 rcAtLeast1More_inc1
#assert_std3 rcAtLeast1More_not_lastRef
#assert_std3 rcAtLeast1More_dec1
#assert_std3 heapIncAt_of_incAtN
#assert_std3 heapIncAt_to_heapLe
#assert_std3 heapIncAt_to_heapTcWf
#assert_std3 heapIncAt_to_csSzWf
#assert_std3 heapIncAt_nonFreeAt
#assert_std3 lkWorklistDropOomSafe_incAtN
#assert_std3 lkWorklistDropOomSafe_mono
#assert_std3 lkDecOomSafeOnExt_incAtN_preserved
#assert_std3 mapBufFoot_to_region
#assert_std3 psetBufFoot_to_region
#assert_std3 mapCountUsed_set_empty
#assert_std3 mapCountUsed_set_used
#assert_std3 psetCountUsed_set_empty
#assert_std3 sfTcCaches_map_focus
#assert_std3 sfTcCaches_map_unfocus
#assert_std3 sfTcCaches_pset_focus
#assert_std3 sfTcCaches_pset_unfocus
#assert_std3 bufLive_get_map
#assert_std3 bufLive_get_pset
#assert_std3 bufLive_swap_map
#assert_std3 bufLive_swap_pset
#assert_std3 lkZoneCore_swap_ext
#assert_std3 lkZoneCore_to_mapHeapWf
#assert_std3 sfSlot_entryOk_exprs
#assert_std3 sfSlot_entryOk_mono
#assert_std3 sfPsetSlot_entryOk_mono
#assert_std3 sfPsetSlot_entryOk_symm
#assert_std3 sfTcCaches_getMap_wf
#assert_std3 sfTcCaches_getPset_wf
#assert_std3 sfTcCaches_wf_setMap
#assert_std3 sfTcCaches_wf_setPset
#assert_std3 sfTcCaches_bufLive_same_map
#assert_std3 sfTcCaches_bufLive_same_pset

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
