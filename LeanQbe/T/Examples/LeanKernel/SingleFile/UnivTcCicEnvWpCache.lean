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
# `UnivHeapDen`-Backed `TcLowerCicInv` HashMap & PSet Externs (`14`–`18`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) companion module discharging ALL `5`
HashMap and PSet extern fields of `TcLowerCicInv` (`sf_mapInsert_ok`, `sf_mapFind_whnf_sound`,
`sf_mapFind_infer_sound`, `sf_psetInsert_ok`, `sf_psetContains_defEq_sound`) plus shared
cache-disjointness and heap-reachability lemmas used by `UnivTcCicEnvWp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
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
    throwError "SingleFile.UnivTcCicEnvWpCache leaked arch imports: {arch.toList}"

public section

/-! ## 1. HashMap & PSet Slot Accessors, Safety Predicates, & Externs 14–18 -/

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

/-- Honest RC/eviction-safety side-condition for `lk_expr_map_insert` updating an existing slot:
every evicted cached value either has `rc ≠ 1` (`lkRcIsLastRef = false`) or is unreachable from the
post-update closed root set `SfTcRootSet`. -/
@[expose] def SfMapEvictSafe (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (slot : SfCacheSlot) (vNew : BitVec 64) (E : BitVec 64 → Prop) (m : Mem 64) : Prop :=
  ∀ (R : Mem 64 → Prop) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrs : List (BitVec 64)) (dyn : SfTcDyn) (cs : SfTcCaches),
    cs.Wf env lkenv live H → dyn.fl.toNat ≤ k →
    VLCtx.WF env lps.length Δ.entries → VLCtx.FVarsNodup Δ.entries →
    LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries → LiveLpsIn H dyn.lpP lps →
    (SfHeapCore cfg.rt regs live rm H addrs ⋆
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
      let csPost := sfSetMap cs slot { msA with es := msA.es.set dst { ent with val := vNew } }
      ∀ obj, H ent.val = some obj →
        lkRcIsLastRef obj.hdr.rc = false ∨ ¬ SfTcRootSet lkenv H dyn csPost E ent.val

/-- Outer-lambda binder compatibility for `infer` cache collision (`True` for `.whnf`/`.whnfCore`/
`.unfold`, for all non-`.lam` keys, and vacuously on every cache miss). -/
@[expose] def SfMapInferBindCompat (cfg : SfTcConfig) (env : SpecVEnv) (lkenv : LkEnv)
    (Ψ : CodeSpecEnv) (H : LkHeapMap) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (slot : SfCacheSlot) (kExpr : LkExpr) (m : Mem 64) : Prop :=
  (slot = .infer ∨ slot = .inferOnly) →
    ∀ (R : Mem 64 → Prop) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (dyn : SfTcDyn) (cs : SfTcCaches),
      cs.Wf env lkenv live H → dyn.fl.toNat ≤ k →
      VLCtx.WF env lps.length Δ.entries → VLCtx.FVarsNodup Δ.entries →
      LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries → LiveLpsIn H dyn.lpP lps →
      (SfHeapCore cfg.rt regs live rm H addrs ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m →
      ∀ e ∈ (sfGetMap cs slot).es, e.state ≠ 0#32 → ∀ eK, LiveExprIn H e.key eK →
        eK.eqv kExpr = true → LkExprLamBinderMatch kExpr eK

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
    exact ⟨fun s1 _ h => by cases s1 <;> simp at h,
           fun xs _ h => by cases xs <;> simp at h⟩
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

private theorem mapCountUsed_set_empty :
    ∀ (es : List LkExprMapEntryVal) (dst : Nat) (hdst : dst < es.length) (e' : LkExprMapEntryVal),
      (es[dst]'hdst).state = 0#32 →
      lkExprMapCountUsed (es.set dst e') ≤ lkExprMapCountUsed es + 1
  | [], _, h, _, _ => by cases h
  | _ :: _, 0, _, _, _ => by
    simp only [List.set_cons_zero, lkExprMapCountUsed]; split <;> split <;> omega
  | _ :: tl, dst + 1, h, e', h0 => by
    simp only [List.set_cons_succ, lkExprMapCountUsed]
    have ih := mapCountUsed_set_empty tl dst (by simp at h; omega) e' h0; split <;> omega

private theorem mapCountUsed_set_used :
    ∀ (es : List LkExprMapEntryVal) (dst : Nat) (hdst : dst < es.length) (v' : BitVec 64),
      lkExprMapCountUsed (es.set dst { es[dst]'hdst with val := v' }) = lkExprMapCountUsed es
  | [], _, h, _ => by cases h
  | _ :: _, 0, _, _ => by simp [lkExprMapCountUsed]
  | _ :: tl, dst + 1, h, v' => by
    simp only [List.set_cons_succ, lkExprMapCountUsed, List.getElem_cons_succ]
    rw [mapCountUsed_set_used tl dst (by simp at h; omega) v']

private theorem psetCountUsed_set_empty :
    ∀ (es : List LkExprPairEntryVal) (dst : Nat) (hdst : dst < es.length) (e' : LkExprPairEntryVal),
      (es[dst]'hdst).state = 0#64 →
      lkExprPsetCountUsed (es.set dst e') ≤ lkExprPsetCountUsed es + 1
  | [], _, h, _, _ => by cases h
  | _ :: _, 0, _, _, _ => by
    simp only [List.set_cons_zero, lkExprPsetCountUsed]; split <;> split <;> omega
  | _ :: tl, dst + 1, h, e', h0 => by
    simp only [List.set_cons_succ, lkExprPsetCountUsed]
    have ih := psetCountUsed_set_empty tl dst (by simp at h; omega) e' h0; split <;> omega

private theorem sfTcCaches_map_focus {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfCacheSlot) (hm : (cs.mem st ⋆ R) m) :
    ((sfGetMap cs slot).mem (slot.addr st) ⋆ sfRestMapMem cs slot st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfGetMap, sfRestMapMem, SfCacheSlot.addr] at hm ⊢; fperm hm)

private theorem sfTcCaches_map_unfocus {st : BitVec 64} {cs : SfTcCaches} {ms : SfMapState}
    {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot)
    (hm : (ms.mem (slot.addr st) ⋆ sfRestMapMem cs slot st ⋆ R) m) :
    ((sfSetMap cs slot ms).mem st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfSetMap, sfRestMapMem, SfCacheSlot.addr] at hm ⊢; fperm hm)

private theorem sfTcCaches_pset_focus {st : BitVec 64} {cs : SfTcCaches} {R : Mem 64 → Prop}
    {m : Mem 64} (slot : SfPsetSlot) (hm : (cs.mem st ⋆ R) m) :
    ((sfGetPset cs slot).mem (slot.addr st) ⋆ sfRestPsetMem cs slot st ⋆ R) m := by
  cases slot <;>
    (dsimp only [SfTcCaches.mem, sfGetPset, sfRestPsetMem, SfPsetSlot.addr] at hm ⊢; fperm hm)

private theorem sfTcCaches_pset_unfocus {st : BitVec 64} {cs : SfTcCaches} {ps : SfPsetState}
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

private theorem map_map_disj {live H} {ms1 ms2 : SfMapState} {m : Mem 64}
    (hw1 : ms1.Wf live H) (hw2 : ms2.Wf live H) (hne2 : ms2.entries ≠ 0#64)
    (hm : ∃ F, (lkExprMapBufFoot ms1.entries ms1.cap ms1.es ms1.allocCap ⋆
      lkExprMapBufFoot ms2.entries ms2.cap ms2.es ms2.allocCap ⋆ F) m) :
    ms1.entries ≠ ms2.entries := by
  obtain ⟨F, hm⟩ := hm
  by_cases h1 : ms1.entries = 0#64; · rw [h1]; exact hne2.symm
  · exact sep_buf_ne
      (fun _ hA => mapBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2 h1).1
        (by rw [sep_emp]; exact hA))
      (fun _ hB => mapBufFoot_cell64 hne2 (fun h => hne2 (hw2.2.1.mpr h)) (hw2.2.2 hne2).1 hB)
      (by fperm hm)

private theorem pset_map_disj {live H} {ps1 : SfPsetState} {ms2 : SfMapState} {m : Mem 64}
    (hw1 : ps1.Wf live H) (hw2 : ms2.Wf live H) (hne2 : ms2.entries ≠ 0#64)
    (hm : ∃ F, (lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆
      lkExprMapBufFoot ms2.entries ms2.cap ms2.es ms2.allocCap ⋆ F) m) :
    ps1.entries ≠ ms2.entries := by
  obtain ⟨F, hm⟩ := hm
  by_cases h1 : ps1.entries = 0#64; · rw [h1]; exact hne2.symm
  · exact sep_buf_ne
      (fun _ hA => psetBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2 h1).1
        (by rw [sep_emp]; exact hA))
      (fun _ hB => mapBufFoot_cell64 hne2 (fun h => hne2 (hw2.2.1.mpr h)) (hw2.2.2 hne2).1 hB)
      (by fperm hm)

private theorem pset_pset_disj {live H} {ps1 ps2 : SfPsetState} {m : Mem 64}
    (hw1 : ps1.Wf live H) (hw2 : ps2.Wf live H) (hne2 : ps2.entries ≠ 0#64)
    (hm : ∃ F, (lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆
      lkExprPsetBufFoot ps2.entries ps2.cap ps2.es ps2.allocCap ⋆ F) m) :
    ps1.entries ≠ ps2.entries := by
  obtain ⟨F, hm⟩ := hm
  by_cases h1 : ps1.entries = 0#64; · rw [h1]; exact hne2.symm
  · exact sep_buf_ne
      (fun _ hA => psetBufFoot_cell64 h1 (fun h => h1 (hw1.2.1.mpr h)) (hw1.2.2 h1).1
        (by rw [sep_emp]; exact hA))
      (fun _ hB => psetBufFoot_cell64 hne2 (fun h => hne2 (hw2.2.1.mpr h)) (hw2.2.2 hne2).1 hB)
      (by fperm hm)

private theorem sfSlot_entryOk_exprs {env lkenv H k v} (slot : SfCacheSlot)
    (h : slot.entryOk env lkenv H k v) :
    (∃ kE, LiveExprIn H k kE) ∧ (∃ vE, LiveExprIn H v vE) := by
  cases slot <;> (rcases h with ⟨kE, vE, hk, hv, _⟩; exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩)

private theorem sfSlot_entryOk_mono {env lkenv H H' k v} (slot : SfCacheSlot)
    (hle : H ⊆_heap H') (h : slot.entryOk env lkenv H k v) : slot.entryOk env lkenv H' k v := by
  cases slot with
  | infer | inferOnly => exact sfInferEntryOk_mono_on hle (heapClosed_true H) trivial trivial h
  | whnf | whnfCore | unfold =>
    exact sfWhnfEntryOk_mono_on hle (heapClosed_true H) trivial trivial h

private theorem sfPsetSlot_entryOk_mono {env lkenv H H' a b} (slot : SfPsetSlot)
    (hle : H ⊆_heap H') (h : slot.entryOk env lkenv H a b) : slot.entryOk env lkenv H' a b := by
  cases slot with
  | defEq => exact sfDefEqEntryOk_mono_on hle (heapClosed_true H) trivial trivial h
  | fail => exact sfFailEntryOk_mono_on hle (heapClosed_true H) trivial trivial h

private theorem sfPsetSlot_entryOk_symm {env lkenv H a b} (slot : SfPsetSlot)
    (h : slot.entryOk env lkenv H a b) : slot.entryOk env lkenv H b a := by
  cases slot with
  | defEq =>
    rcases h with ⟨aE, bE, ha, hb, hpost⟩
    exact ⟨bE, aE, hb, ha, fun lps Δ x y A hwf htr hxT =>
      hpost lps Δ x y A hwf
        (htr.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)) hxT⟩
  | fail => exact ⟨h.2, h.1⟩

private theorem lkRcIsLastRef_incRcN (h : LeanObjHdr) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false := by
  have hcheck : ∀ x : BitVec 32, x.toNat ≠ 1 → x.toNat ≠ 0xFFFFFFFF → lkRcIsLastRef x = false := by
    intro x h1 h2; unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun he => h1 (congrArg BitVec.toNat he), fun he => h2 (congrArg BitVec.toNat he)⟩
  have hstHi : lkRcSticky.toNat < 0xFFFFFFFF := by decide
  have hstLo : 2 ≤ lkRcSticky.toNat := by decide
  unfold lkIncRcN
  split
  · rename_i h0
    have hrc0 : h.rc = 0#32 := h0.elim (fun h1 => absurd h1 (by decide)) id
    rw [hrc0]; decide
  · rename_i hne0
    have hrcNe0 : h.rc.toNat ≠ 0 := fun h0 => hne0 (Or.inr (BitVec.eq_of_toNat_eq h0))
    split
    · split
      · apply hcheck <;> (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      · dsimp only; decide
    · split
      · rename_i hge hle; apply hcheck <;> omega
      · split
        · rename_i hge hgt hlt
          have hlt2 : h.rc.toNat < 2 ^ 32 := h.rc.isLt
          apply hcheck <;> (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        · dsimp only; decide

private theorem lkHeapLe_incAtN_back (H : LkHeapMap) (q : BitVec 64) :
    LkHeapLe (H.incAtN q 1) H := by
  intro a o _ ho; unfold LkHeapMap.incAtN at ho
  cases hq : H q with
  | none => rw [hq] at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩
  | some oq =>
    rw [hq] at ho; by_cases haq : a = q
    · subst haq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      obtain ⟨o1, h1, hp, ht, hoth, hcsz⟩ := lkHeapLe_of_incAtN H a 1 a oq trivial hq
      unfold LkHeapMap.incAtN at h1; rw [hq] at h1
      simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1; subst h1
      exact ⟨oq, hq, hp.symm, ht.symm, hoth.symm, hcsz.symm⟩
    · simp only [LkHeapMap.insert, haq, ↓reduceIte] at ho; exact ⟨o, ho, rfl, rfl, rfl, rfl⟩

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

private theorem sfTcRootSet_incAtN {lkenv : LkEnv} {H : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {E : BitVec 64 → Prop} {q p : BitVec 64}
    (h : SfTcRootSet lkenv (H.incAtN q 1) dyn cs E p) : SfTcRootSet lkenv H dyn cs E p := by
  have hleB := lkHeapLe_incAtN_back H q
  induction h with
  | root hr =>
    apply TwoZoneReach.root
    rcases hr with rfl | rfl | hr | hr | ⟨nm, hnm, hf⟩ | ⟨ci, nm, hci, hf⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, liveNameIn_mono hleB hnm, hf⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, liveCInfoIn_mono hleB hci, hf⟩))))
  | step _ hedge ih => exact .step ih (twoZoneEdge_mono hleB hedge)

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

private theorem sfTcCaches_wf_setMap {env lkenv live live' H st} {cs : SfTcCaches}
    {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : cs.Wf env lkenv live H) (hm : (cs.mem st ⋆ R) m) (hW' : ms'.Wf live' H)
    (hS' : SfMapSemOk (slot.entryOk env lkenv H) ms'.es)
    (hOther : ∀ b c, b ≠ 0#64 → b ≠ (sfGetMap cs slot).entries → live b = some c →
      live' b = some c) : (sfSetMap cs slot ms').Wf env lkenv live' H := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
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
  have keepM : ∀ {ms : SfMapState}, ms.Wf live H →
      ((sfGetMap cs slot).entries ≠ 0#64 → ms.entries ≠ (sfGetMap cs slot).entries) →
      ms.Wf live' H :=
    fun hw hne => sfMapState_wf_buf hw fun h =>
      ⟨hOther _ _ h (by by_cases h0 : (sfGetMap cs slot).entries = 0#64
                        · rw [h0]; exact h
                        · exact hne h0) (hw.2.2 h).2.2.2.2.2.1, (hw.2.2 h).2.2.2.2.2.2⟩
  have keepP : ∀ {ps : SfPsetState}, ps.Wf live H →
      ((sfGetMap cs slot).entries ≠ 0#64 → ps.entries ≠ (sfGetMap cs slot).entries) →
      ps.Wf live' H :=
    fun hw hne => sfPsetState_wf_buf hw fun h =>
      ⟨hOther _ _ h (by by_cases h0 : (sfGetMap cs slot).entries = 0#64
                        · rw [h0]; exact h
                        · exact hne h0) (hw.2.2 h).2.2.2.2.2.1, (hw.2.2 h).2.2.2.2.2.2⟩
  have mm : ∀ {ms1 ms2 : SfMapState}, ms1.Wf live H → ms2.Wf live H → ms2.entries ≠ 0#64 →
      (∃ R', (lkExprMapBufFoot ms1.entries ms1.cap ms1.es ms1.allocCap ⋆
        lkExprMapBufFoot ms2.entries ms2.cap ms2.es ms2.allocCap ⋆ R') m) →
      ms1.entries ≠ ms2.entries := fun w1 w2 h hsep => map_map_disj w1 w2 h hsep
  have pm : ∀ {ps1 : SfPsetState} {ms2 : SfMapState}, ps1.Wf live H → ms2.Wf live H →
      ms2.entries ≠ 0#64 →
      (∃ R', (lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆
        lkExprMapBufFoot ms2.entries ms2.cap ms2.es ms2.allocCap ⋆ R') m) →
      ps1.entries ≠ ms2.entries := fun w1 w2 h hsep => pset_map_disj w1 w2 h hsep
  cases slot <;> dsimp only [sfGetMap, sfSetMap]
  · exact ⟨hW', hS',
      keepM w2 (fun h => mm w2 w1 h ⟨b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s2,
      keepM w3 (fun h => mm w3 w1 h ⟨b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s3,
      keepM w4 (fun h => mm w4 w1 h ⟨b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s4,
      keepM w5 (fun h => mm w5 w1 h ⟨b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s5,
      keepP w6 (fun h => pm w6 w1 h ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s6,
      keepP w7 (fun h => pm w7 w1 h ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s7⟩
  · exact ⟨
      keepM w1 (fun h => mm w1 w2 h ⟨b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s1,
      hW', hS',
      keepM w3 (fun h => mm w3 w2 h ⟨b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s3,
      keepM w4 (fun h => mm w4 w2 h ⟨b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s4,
      keepM w5 (fun h => mm w5 w2 h ⟨b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s5,
      keepP w6 (fun h => pm w6 w2 h ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s6,
      keepP w7 (fun h => pm w7 w2 h ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s7⟩
  · exact ⟨
      keepM w1 (fun h => mm w1 w3 h ⟨b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s1,
      keepM w2 (fun h => mm w2 w3 h ⟨b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s2,
      hW', hS',
      keepM w4 (fun h => mm w4 w3 h ⟨b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s4,
      keepM w5 (fun h => mm w5 w3 h ⟨b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s5,
      keepP w6 (fun h => pm w6 w3 h ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s6,
      keepP w7 (fun h => pm w7 w3 h ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s7⟩
  · exact ⟨
      keepM w1 (fun h => mm w1 w4 h ⟨b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s1,
      keepM w2 (fun h => mm w2 w4 h ⟨b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s2,
      keepM w3 (fun h => mm w3 w4 h ⟨b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s3,
      hW', hS',
      keepM w5 (fun h => mm w5 w4 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s5,
      keepP w6 (fun h => pm w6 w4 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s6,
      keepP w7 (fun h => pm w7 w4 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s7⟩
  · exact ⟨
      keepM w1 (fun h => mm w1 w5 h ⟨b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s1,
      keepM w2 (fun h => mm w2 w5 h ⟨b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s2,
      keepM w3 (fun h => mm w3 w5 h ⟨b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s3,
      keepM w4 (fun h => mm w4 w5 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s4,
      hW', hS',
      keepP w6 (fun h => pm w6 w5 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s6,
      keepP w7 (fun h => pm w7 w5 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s7⟩

private theorem sfTcCaches_wf_setPset {env lkenv live live' H st} {cs : SfTcCaches}
    {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : cs.Wf env lkenv live H) (hm : (cs.mem st ⋆ R) m) (hW' : ps'.Wf live' H)
    (hS' : SfPsetSemOk (slot.entryOk env lkenv H) ps'.es)
    (hOther : ∀ b c, b ≠ 0#64 → b ≠ (sfGetPset cs slot).entries → live b = some c →
      live' b = some c) : (sfSetPset cs slot ps').Wf env lkenv live' H := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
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
  have keepM : ∀ {ms : SfMapState}, ms.Wf live H →
      ((sfGetPset cs slot).entries ≠ 0#64 → ms.entries ≠ (sfGetPset cs slot).entries) →
      ms.Wf live' H :=
    fun hw hne => sfMapState_wf_buf hw fun h =>
      ⟨hOther _ _ h (by by_cases h0 : (sfGetPset cs slot).entries = 0#64
                        · rw [h0]; exact h
                        · exact hne h0) (hw.2.2 h).2.2.2.2.2.1, (hw.2.2 h).2.2.2.2.2.2⟩
  have keepP : ∀ {ps : SfPsetState}, ps.Wf live H →
      ((sfGetPset cs slot).entries ≠ 0#64 → ps.entries ≠ (sfGetPset cs slot).entries) →
      ps.Wf live' H :=
    fun hw hne => sfPsetState_wf_buf hw fun h =>
      ⟨hOther _ _ h (by by_cases h0 : (sfGetPset cs slot).entries = 0#64
                        · rw [h0]; exact h
                        · exact hne h0) (hw.2.2 h).2.2.2.2.2.1, (hw.2.2 h).2.2.2.2.2.2⟩
  have mkM : ∀ {ps : SfPsetState} {ms : SfMapState}, ps.Wf live H → ms.Wf live H →
      (∃ R', (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
        lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ R') m) →
      ps.entries ≠ 0#64 → ms.entries ≠ ps.entries := fun {ps ms} hp hm hsep h0 => by
    by_cases h1 : ms.entries = 0#64
    · rw [h1]; exact h0.symm
    · exact (pset_map_disj (m := m) hp hm h1 hsep).symm
  have pp : ∀ {ps1 ps2 : SfPsetState}, ps1.Wf live H → ps2.Wf live H → ps2.entries ≠ 0#64 →
      (∃ R', (lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆
        lkExprPsetBufFoot ps2.entries ps2.cap ps2.es ps2.allocCap ⋆ R') m) →
      ps1.entries ≠ ps2.entries := fun w1 w2 h hsep => pset_pset_disj w1 w2 h hsep
  cases slot <;> dsimp only [sfGetPset, sfSetPset]
  · exact ⟨
      keepM w1 (mkM w6 w1 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s1,
      keepM w2 (mkM w6 w2 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s2,
      keepM w3 (mkM w6 w3 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s3,
      keepM w4 (mkM w6 w4 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s4,
      keepM w5 (mkM w6 w5 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh, by fperm hb'⟩), s5,
      hW', hS',
      keepP w7 (fun h => pp w7 w6 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh, by fperm hb'⟩), s7⟩
  · exact ⟨
      keepM w1 (mkM w7 w1 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s1,
      keepM w2 (mkM w7 w2 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s2,
      keepM w3 (mkM w7 w3 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s3,
      keepM w4 (mkM w7 w4 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s4,
      keepM w5 (mkM w7 w5 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh, by fperm hb'⟩), s5,
      keepP w6 (fun h => pp w6 w7 h ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh, by fperm hb'⟩), s6,
      hW', hS'⟩

private theorem sfTcCaches_getMap_wf {env lkenv live H} {cs : SfTcCaches} (slot : SfCacheSlot)
    (hcs : cs.Wf env lkenv live H) :
    (sfGetMap cs slot).Wf live H ∧ SfMapSemOk (slot.entryOk env lkenv H) (sfGetMap cs slot).es := by
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, _, _, _, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›⟩

private theorem sfTcCaches_getPset_wf {env lkenv live H} {cs : SfTcCaches} (slot : SfPsetSlot)
    (hcs : cs.Wf env lkenv live H) :
    (sfGetPset cs slot).Wf live H ∧
      SfPsetSemOk (slot.entryOk env lkenv H) (sfGetPset cs slot).es := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, w6, s6, w7, s7⟩
  cases slot <;> exact ⟨‹_›, ‹_›⟩

theorem sfMapInsert_spec {cfg env lkenv Ψ H Δ lps k slot kE v m}
    {E : BitVec 64 → Prop} {Q : Post [i32]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hent : slot.entryOk env lkenv H kE v)
    (hEvict : SfMapEvictSafe cfg env lkenv Ψ H Δ lps k slot v E m)
    (hBind : ∀ kExpr, LiveExprIn H kE kExpr →
      SfMapInferBindCompat cfg env lkenv Ψ H Δ lps k slot kExpr m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' → (r = 2#32 → H' = H) →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertLiveSpec SfDecLiveSpec (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  have hwf0 : SfHeapWf live H addrs := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1
  have hEv0 := hEvict R regs live rm addrs dyn cs hcs hfl hwf hnd hch hlp (by fperm hmem)
  obtain ⟨⟨kExpr, hkLive⟩, ⟨vExpr, hvLive⟩⟩ := sfSlot_entryOk_exprs slot hent
  have hBind0 := hBind kExpr hkLive
  obtain ⟨hmsW, hmsS⟩ := sfTcCaches_getMap_wf slot hcs
  let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestMapMem cs slot cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hAfter : ∀ (regsA : List RegionEntry) (liveA : AllocMap) (msA : SfMapState) (mA : Mem 64),
      SfHeapWf liveA H addrs → (sfSetMap cs slot msA).Wf env lkenv liveA H →
      msA.entries ≠ 0#64 → msA.cap ≠ 0#64 → msA.len.toNat < msA.cap.toNat →
      (∀ e ∈ msA.es, e.state ≠ 0#32 →
        ∃ e0 ∈ ms.es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val) →
      (MultiHeapInv cfg.rt regsA liveA ⋆ lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
       msA.mem (slot.addr cfg.st) ⋆ TcTail) mA →
      lkExprMapInsertAfterLiveSpec SfDecLiveSpec cfg.rt cfg.pool (slot.addr cfg.st) kE v mA Q := by
    intro regsA liveA msA mA hwfA hcsA hneA hcapA hlenLt hsubOld hmA
    let csA := sfSetMap cs slot msA
    obtain ⟨hmsAW, hmsAS⟩ := sfTcCaches_getMap_wf slot hcsA
    have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
    rw [hmsEq] at hmsAW hmsAS
    have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun msB => by
      cases slot <;> rfl
    have hmASplit : (MultiHeapInv cfg.rt regsA liveA ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
         lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
         lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ TcTail)) mA := by
      unfold SfMapState.mem at hmA; fperm hmA
    obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp hmASplit
    have hkeyOf : ∀ e ∈ msA.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H e.key ke := fun e he hs =>
      (sfSlot_entryOk_exprs slot (hmsAS e he hs)).1
    let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
      if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
    have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
        LiveExprIn H e.key (keyOf e.key) := fun e he hs _ => by
      have hex := hkeyOf e he hs; dsimp only [keyOf]; rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have mkBase : ∀ (regs' : List RegionEntry) (m' : Mem 64),
        (MultiHeapInv cfg.rt regs' liveA ⋆ Eq mR) m' →
        (SfHeapCore cfg.rt regs' liveA rm H addrs ⋆
         (msA.mem (slot.addr cfg.st) ⋆ TcTail)) m' := fun regs' m' hm' => by
      have h1 : (MultiHeapInv cfg.rt regs' liveA ⋆
          (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
           lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
           lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ TcTail)) m' :=
        let h' := sep_mono (fun _ hx => by subst hx; exact hmR) (by fperm hm' : (Eq mR ⋆ _) m')
        by fperm h'
      refine sep_mono (fun _ hc => ⟨hwfA, hc⟩) (by unfold SfMapState.mem; fperm h1)
    have repack : ∀ {regs' live' rm' H' addrs'} {S : BitVec 64 → Prop} {msB : SfMapState}
        {mB : Mem 64},
        LkHeapLeOn S H H' → HeapClosed H S → S dyn.head → S dyn.lpP →
        (∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p) →
        (∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p) →
        (sfSetMap cs slot msB).Wf env lkenv live' H' →
        (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
         (msB.mem (slot.addr cfg.st) ⋆ TcTail)) mB →
        SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k mB := by
      intro regs' live' rm' H' addrs' S msB mB hle hcl hSh hSl hNm hCi hcsB hmB
      have hmCs : ((sfSetMap cs slot msB).mem cfg.st ⋆
          (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) mB :=
        sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
          (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
           (sfSetMap cs slot msB).mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           SfHooksMem cfg env lkenv Ψ ⋆ R)) mB := by fperm hmCs
      have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle hcl hNm hCi hx) h1
      exact ⟨R, regs', live', rm', addrs', dyn, sfSetMap cs slot msB, hcsB, hfl, hwf, hnd,
        liveVLCtxChainWf_mono_on hle hcl hSh hch, liveLpsIn_mono_on hle hcl hSl hlp, by fperm h2⟩
    refine ⟨H, keyOf, kExpr, regsA, liveA, rm, addrs, msA.entries, msA.cap, msA.len, msA.es,
      msA.allocCap, TcTail, mR, hwfA, hcapA, hneA, (hmsAW.2.2 hneA).1, (hmsAW.2.2 hneA).2.1,
      sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩, hmR, hkLive, hSlotKeys,
      fun regs' m' _ hm' => hQ 2#32 H m' (LkHeapLeOn.refl _ H) (fun _ => rfl)
        (repack (LkHeapLe.refl H) (heapClosed_true H) trivial trivial
          (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hcsA (mkBase regs' m' hm')),
      fun dst hdst regs' m2 hst0 _ hm2 => ?_,
      fun dst hdst regs' m2 hstNe hkh heqv _ hm2 => ?_⟩
    · have hm2Core := mkBase regs' m2 hm2
      have hkPtr : LiveObjPtrOrNull H kE := Or.inr (Or.inr (liveExpr_ptr_props hkLive).2.2)
      refine sfHeapCore_inc hm2Core hkPtr fun m3 hm3 => ?_
      have hle1 := lkHeapLe_of_incAtN H kE 1
      have hvPtr : LiveObjPtrOrNull (H.incAtN kE 1) v :=
        liveObjPtrOrNull_mono hle1 (Or.inr (Or.inr (liveExpr_ptr_props hvLive).2.2))
      refine ⟨SfHeapCore cfg.rt regs' liveA rm (H.incAtN kE 1) addrs ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3, ?_⟩
      refine sfHeapCore_inc hm3 hvPtr fun m4 hm4 => ?_
      have hle2 := hle1.trans (lkHeapLe_of_incAtN (H.incAtN kE 1) v 1)
      let H2 := (H.incAtN kE 1).incAtN v 1
      refine ⟨SfHeapCore cfg.rt regs' liveA rm H2 addrs ⋆ TcTail,
        by unfold SfMapState.mem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      let msNew : SfMapState :=
        { msA with len := msA.len + 1#64,
                   es := msA.es.set dst ⟨kE, v, lkDataHash kExpr.data, 1#32⟩ }
      have hlen1 : (msA.len + 1#64).toNat = msA.len.toNat + 1 := by
        have hlt := (hmsAW.2.2 hneA).2.1
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hcsA2 := sfTcCaches_wf_inc (o := v) (sfTcCaches_wf_inc (o := kE) hcsA)
      have hWNew : msNew.Wf liveA H2 := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmsAW.2.2 hneA
        refine ⟨by dsimp only [msNew]; omega, hmsAW.2.1, fun _ =>
          ⟨by simp [msNew, h1], h2, by
            dsimp only [msNew]; rw [hlen1]
            exact Nat.le_trans (mapCountUsed_set_empty msA.es dst hdst _ hst0)
              (Nat.succ_le_succ h3),
           h4, h5, h6, sfBufNotInH_inc (sfBufNotInH_inc h7)⟩⟩
      have hSNew : SfMapSemOk (slot.entryOk env lkenv H2) msNew.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msNew, List.getElem_set_self]
          exact sfSlot_entryOk_mono slot hle2 hent
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact sfSlot_entryOk_mono slot hle2
            (hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst)
      have hm4Cs : (csA.mem cfg.st ⋆
          (SfHeapCore cfg.rt regs' liveA rm H2 addrs ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m4 :=
        sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm4; fperm hm4)
      have hcsNew : (sfSetMap cs slot msNew).Wf env lkenv liveA H2 := by
        rw [← hcsSetId msNew]
        exact sfTcCaches_wf_setMap slot msNew hcsA2 hm4Cs hWNew hSNew fun _ _ _ _ h => h
      exact hQ 1#32 H2 m5 hle2.to_on (fun h => absurd h (by decide))
        (repack hle2 (heapClosed_true H) trivial trivial
          (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hcsNew
          (by unfold SfMapState.mem; fperm hm5))
    · have hm2Core := mkBase regs' m2 hm2
      have hvPtr : LiveObjPtrOrNull H v := Or.inr (Or.inr (liveExpr_ptr_props hvLive).2.2)
      refine sfHeapCore_inc hm2Core hvPtr fun m3 hm3 => ?_
      have hle1 := lkHeapLe_of_incAtN H v 1; let H1 := H.incAtN v 1
      refine ⟨SfHeapCore cfg.rt regs' liveA rm H1 addrs ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
      let ent := msA.es[dst]'hdst
      let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := v } }
      let csUpd := sfSetMap cs slot msUpd
      have hcsA1 := sfTcCaches_wf_inc (o := v) hcsA
      have hWUpd : msUpd.Wf liveA H1 := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmsAW.2.2 hneA
        refine ⟨hmsAW.1, hmsAW.2.1, fun _ =>
          ⟨by simp [msUpd, h1], h2,
            by dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3,
           h4, h5, h6, sfBufNotInH_inc h7⟩⟩
      have hEntKeyLive : LiveExprIn H ent.key (keyOf ent.key) :=
        hSlotKeys ent (List.getElem_mem hdst) hstNe hkh
      have hSUpd : SfMapSemOk (slot.entryOk env lkenv H1) msUpd.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msUpd, List.getElem_set_self]
          have hent1 := sfSlot_entryOk_mono slot hle1 hent
          have hwfH := sfHeapWf_lkHeapWf hwf0
          cases slot with
          | whnf | whnfCore | unfold =>
            rcases hent1 with ⟨kE', vE', hk', hv', hpost⟩
            have hwfH1 : LkHeapWf H1 := fun p o hp =>
              let ⟨o0, h0, _⟩ := lkHeapLe_incAtN_back H v p o trivial hp; hwfH p o0 h0
            have hkEq1 := liveExprIn_func hwfH1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
            refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
              fun lps' Δ' e' A' hwf' htr' heT' => hpost lps' Δ' e' A' hwf'
                (trExprS_of_eqv heqv htr') heT'⟩
          | infer | inferOnly =>
            rcases hent1 with ⟨kE', vE', hk', hv', hpost⟩
            have hwfH1 : LkHeapWf H1 := fun p o hp =>
              let ⟨o0, h0, _⟩ := lkHeapLe_incAtN_back H v p o trivial hp; hwfH p o0 h0
            have hkEq1 := liveExprIn_func hwfH1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
            obtain ⟨e0, he0M, he0S, he0K, _⟩ := hsubOld ent (List.getElem_mem hdst) hstNe
            have hlam := hBind0 (by first | exact Or.inl rfl | exact Or.inr rfl)
              R regs live rm addrs dyn cs hcs hfl hwf hnd hch hlp (by fperm hmem) e0 he0M he0S
              (keyOf ent.key) (he0K ▸ hEntKeyLive) heqv
            refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
              fun lps' Δ' hwf' hpre' =>
                tcInferPost_of_eqv (lkExpr_eqv_symm _ _ heqv) hlam
                  (hpost lps' Δ' hwf' (tcInferPre_of_eqv heqv hpre'))⟩
        · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact sfSlot_entryOk_mono slot hle1
            (hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst)
      have hm3Cs : (csA.mem cfg.st ⋆
          (SfHeapCore cfg.rt regs' liveA rm H1 addrs ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m3 :=
        sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm3; fperm hm3)
      have hcsUpd : csUpd.Wf env lkenv liveA H1 := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
        exact sfTcCaches_wf_setMap slot msUpd hcsA1 hm3Cs hWUpd hSUpd fun _ _ _ _ h => h
      let S1 := SfTcRootSet lkenv H1 dyn csUpd E
      have hcl1 : HeapClosed H1 S1 := heapClosed_reach H1 _
      have hEvEnt : ∃ obj, H1 ent.val = some obj ∧
          (lkRcIsLastRef obj.hdr.rc = false ∨ ¬ S1 ent.val) := by
        obtain ⟨_, ⟨vOldE, hvOld⟩⟩ :=
          sfSlot_entryOk_exprs slot (hmsAS ent (List.getElem_mem hdst) hstNe)
        obtain ⟨obj0, hH0⟩ := (liveExpr_ptr_props hvOld).2.2
        have hEv := hEv0 msA dst hdst
          (fun e he hs => let ⟨e0, h1, h2, _, h4⟩ := hsubOld e he hs; ⟨e0, h1, h2, h4⟩)
          hstNe obj0 hH0
        unfold H1 LkHeapMap.incAtN
        cases hv0 : H v with
        | none =>
          exact ⟨obj0, hH0, hEv.elim Or.inl fun hns =>
            Or.inr fun hS1 => hns (sfTcRootSet_incAtN hS1)⟩
        | some ov =>
          by_cases hev : ent.val = v
          · subst hev; rw [hH0] at hv0; cases hv0
            exact ⟨{ obj0 with hdr := lkIncRcN obj0.hdr 1 }, by simp [LkHeapMap.insert],
              Or.inl (lkRcIsLastRef_incRcN obj0.hdr)⟩
          · exact ⟨obj0, by simp [LkHeapMap.insert, hev, hH0],
              hEv.elim Or.inl fun hns => Or.inr fun hS1 => hns (sfTcRootSet_incAtN hS1)⟩
      refine ⟨S1, regs', liveA, csUpd.bufLive, rm, H1, addrs,
        msUpd.mem (slot.addr cfg.st) ⋆ TcTail, hcl1, sfTcCaches_bufLive_ok hcsUpd,
        Or.inr (Or.inr hEvEnt), by unfold SfMapState.mem; fperm hm4,
        fun _ regs2 live2 rm2 H2 addrs2 m5 _ hle12 hbl2 hm5 => ?_⟩
      have hle02 : LkHeapLeOn (SfTcRootSet lkenv H dyn csUpd E) H H2 :=
        fun p o hS hHo => by
          have hS1' : S1 p := by
            clear hHo
            induction hS with
            | root hr =>
              apply TwoZoneReach.root
              rcases hr with rfl | rfl | hr | hr | ⟨nm, hnm, hf⟩ | ⟨ci, nm, hci, hf⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hr))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, liveNameIn_mono hle1 hnm, hf⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨ci, nm, liveCInfoIn_mono hle1 hci, hf⟩))))
            | step _ hedge ih => exact .step ih (twoZoneEdge_mono hle1 hedge)
          exact (hle1.to_on.trans hle12) p o hS1' hHo
      have hcs2 := sfTcCaches_wf_of_bufLive hle12 hcl1
        (fun p hp => TwoZoneReach.root (Or.inr (Or.inr (Or.inl hp)))) hcsUpd hbl2
      have hleE : LkHeapLeOn (HeapReach H E) H H2 :=
        hle02.anti fun p hp => by
          induction hp with
          | root he => exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl he))))
          | step _ hedge ih => exact .step ih hedge
      exact hQ 0#32 H2 m5 hleE (fun h => absurd h (by decide))
        (repack hle02 (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl))
          (TwoZoneReach.root (Or.inr (Or.inl rfl)))
          (fun p nm hnm hf =>
            TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nm, hnm, hf⟩))))))
          (fun p ci hci ⟨nm, hf⟩ =>
            TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ci, nm, hci, hf⟩))))))
          hcs2 hm5)
  have hmUnp : (MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
      ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    have h2 : (SfHeapCore cfg.rt regs live rm H addrs ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
      dsimp only [TcTail, ms]; fperm h1
    have h3 := sep_mono (fun _ hc => hc.2) h2; fperm h3
  have hmReh : (MultiHeapInv cfg.rt regs live ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
      (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆ TcTail)) m := by
    unfold SfMapState.mem at hmUnp; fperm hmUnp
  have doRehash : ∀ (newCap : BitVec 64),
      lkExprMapRehashSpec (cfg.rt, slot.addr cfg.st, newCap, ()) m
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec SfDecLiveSpec cfg.rt cfg.pool
            (slot.addr cfg.st) kE v m1 Q)
        (fun _ _ _ _ => False) := by
    intro newCap
    refine ⟨regs, live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap,
      lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆ TcTail,
      fun h => let x := hmsW.2.2 h; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩,
      hmReh, fun ok m1 hok => ?_⟩
    rcases hok with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hc1, _, hcapMax, hlenLt, regs1, ne, newEs, newAllocCap,
        _, hne0, _, hnone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      have hm1Core : (SfHeapCore cfg.rt regs live rm H addrs ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_mono (fun _ hc => ⟨hwf0, hc⟩) (by unfold SfMapState.mem; fperm hm1)
      have hm1Cs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm1Core; fperm hm1Core)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hm1Cs
      exact hQ 2#32 H m1 (LkHeapLeOn.refl _ H) (fun _ => rfl)
        ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, by fperm hm1Cs⟩
    · dsimp only; rw [ite_eq_right (by decide)]
      let live1 := if ms.entries = 0#64 then AllocMap.insert live ne newAllocCap
                   else (AllocMap.insert live ne newAllocCap).erase ms.entries
      have hwf1 : SfHeapWf live1 H addrs := by
        dsimp only [live1]; by_cases he0 : ms.entries = 0#64
        · rw [ite_eq_left he0]; exact sfHeapWf_insert_buf hwf0 hnone
        · rw [ite_eq_right he0]
          exact sfHeapWf_erase_buf (sfHeapWf_insert_buf hwf0 hnone) (hmsW.2.2 he0).2.2.2.2.2.2
      have hliveNe : live1 ne = some newAllocCap := by
        dsimp only [live1]; by_cases he0 : ms.entries = 0#64
        · rw [ite_eq_left he0]; simp [AllocMap.insert]
        · rw [ite_eq_right he0]
          have hneq : ne ≠ ms.entries := fun h => by
            subst h; have := (hmsW.2.2 he0).2.2.2.2.2.1; rw [hnone] at this; cases this
          simp [AllocMap.erase, AllocMap.insert, hneq]
      have hsub1 : ∀ e ∈ newEs, e.state ≠ 0#32 →
          ∃ e0 ∈ ms.es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val := by
        intro e he hst
        have hs1 : e.state = 1#32 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmem1 e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        exact ⟨e0, he0, by rw [hs0]; decide, hk0, hv0⟩
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hW1 : ms1.Wf live1 H :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hc1⟩, fun _ =>
          ⟨hesLen1, by dsimp only [ms1]; omega, by
            dsimp only [ms1]; rw [hcnt1]; split; · exact Nat.zero_le _
            · exact (hmsW.2.2 ‹_›).2.2.1,
           hle1, hfit1, hliveNe, sfBufNotInH_of_live_none hwf0 hnone⟩⟩
      have hS1 : SfMapSemOk (slot.entryOk env lkenv H) ms1.es := fun e he hst => by
        obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub1 e he hst
        rw [← hk0, ← hv0]; exact hmsS e0 he0 hs0
      have hOther : ∀ b c, b ≠ 0#64 → b ≠ ms.entries → live b = some c → live1 b = some c := by
        intro b c _ hneOld hlb
        have hbn : b ≠ ne := fun h => by subst h; rw [hnone] at hlb; cases hlb
        dsimp only [live1]; split
        · simp [AllocMap.insert, hbn, hlb]
        · simp [AllocMap.erase, AllocMap.insert, hneOld, hbn, hlb]
      have hcs1 := sfTcCaches_wf_setMap slot ms1 hcs (by fperm hmem) hW1 hS1 hOther
      exact hAfter regs1 live1 ms1 m1 hwf1 hcs1 hne0 hc1 hlenLt hsub1
        (by unfold SfMapState.mem; fperm hm1)
  refine ⟨ms.entries, ms.cap, ms.len,
    lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
    MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆ TcTail,
    by fperm hmReh, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< 1#64)
    · rw [ite_eq_right hgr]
      have he0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hcapLt : ms.cap.toNat < 2 ^ 59 := (hmsW.2.2 he0).2.1
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle : ms.len.toNat ≤ ms.cap.toNat := hmsW.1
        have hf : ms.cap.ult ((ms.len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgr
        unfold BitVec.ult at hf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hf
        have ha1 : (ms.len + 1#64).toNat = ms.len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1 : ((ms.len + 1#64) * 2#64).toNat = (ms.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      exact hAfter regs live ms m hwf0 (by rw [hsetEq]; exact hcs) he0 hc0 hlenLt
        (fun e he hs => ⟨e, he, hs, rfl, rfl⟩) hmUnp

/-- Extern 14 (`mapInsert_ok`): compiled live `lk_expr_map_insert` on all `5` cache slots. -/
theorem sf_mapInsert_ok {Γ cfg env lkenv Ψ H Δ lps k slot kE v m}
    {E : BitVec 64 → Prop} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hent : slot.entryOk env lkenv H kE v)
    (hEvict : SfMapEvictSafe cfg env lkenv Ψ H Δ lps k slot v E m)
    (hBind : ∀ kExpr, LiveExprIn H kE kExpr →
      SfMapInferBindCompat cfg env lkenv Ψ H Δ lps k slot kExpr m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H E) H H' →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, v, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hMapIns _ _ _ _
    (sfMapInsert_spec hm hent hEvict hBind fun r H' m' hle _ hm' => hQ r H' m' hle hm')

theorem sfMapFind_spec {cfg env lkenv Ψ H Δ lps k} {slot : SfCacheSlot} {e eE m}
    {Q : Post [i64]}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kP kE, LiveExprIn H kP kE ∧ kE.eqv eE = true ∧ slot.entryOk env lkenv H kP hit) →
      Q (hit, ()) m') :
    lkExprMapFindLiveSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  have hwf0 : SfHeapWf live H addrs := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1
  obtain ⟨hmsW, hmsS⟩ := sfTcCaches_getMap_wf slot hcs; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestMapMem cs slot cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmSp : (MultiHeapInv cfg.rt regs live ⋆
      (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
       lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    have h2 : (SfHeapCore cfg.rt regs live rm H addrs ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
      dsimp only [TcTail, ms]; fperm h1
    have h3 := sep_mono (fun _ hc => hc.2) h2; unfold SfMapState.mem at h3; fperm h3
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp hmSp
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  refine ⟨H, keyOf, eE, regs, live, rm, addrs, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap,
    TcTail, mR, hwf0, sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, he,
    fun _ hne => ⟨(hmsW.2.2 hne).1, (hmsW.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := (sfSlot_entryOk_exprs slot (hmsS ent hmE hsE)).1
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' := by
    have h1 : (MultiHeapInv cfg.rt regs' live ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
         lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
         lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ TcTail)) m' :=
      let h' := sep_mono (fun _ hx => by subst hx; exact hmR) (by fperm hm' : (Eq mR ⋆ _) m')
      by fperm h'
    have h2 : (SfHeapCore cfg.rt regs' live rm H addrs ⋆ (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_mono (fun _ hc => ⟨hwf0, hc⟩) (by unfold SfMapState.mem; fperm h1)
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at h2; fperm h2)
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨R, regs', live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, by fperm h3⟩
  refine hQ ret m' hmInv' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := (sfSlot_entryOk_exprs slot (hmsS ent hmE hsE)).1
    have hliveK : LiveExprIn H ent.key (keyOf ent.key) := by
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨ent.key, keyOf ent.key, hliveK, heqv, hmsS ent hmE hsE⟩

private theorem sfMapFind_whnf_spec {cfg env lkenv Ψ H Δ lps k} {slot : SfCacheSlot} {e eE e' A m}
    {Q : Post [i64]}
    (hSlot : slot = .whnf ∨ slot = .whnfCore ∨ slot = .unfold)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') :
    lkExprMapFindLiveSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfC := sf_inv_ctx_wf hm; have hwfH := lkLiveHeapInv_wf hm.to_liveHeapInv
  refine sfMapFind_spec hm he fun hit m' hm' hhit => hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
  have hwhnf : SfWhnfEntryOk env lkenv H kP hit := by
    rcases hSlot with rfl | rfl | rfl <;> exact hok
  rcases hwhnf with ⟨kE', vE, hk', hv', hpost⟩
  have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
  obtain ⟨r', hrTr, hdeq⟩ :=
    hpost lps Δ e' A hwfC (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT
  exact ⟨r', ⟨vE, hv', hrTr⟩, hdeq⟩

/-- Extern 15 (`mapFind_whnf_sound`): compiled live `lk_expr_map_find` on `st+88`/`st+112`. -/
theorem sf_mapFind_whnf_sound {Γ cfg env lkenv Ψ H Δ lps k st mp e eE e' A m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m) (hmp : mp = st + 88#64 ∨ mp = st + 112#64)
    (he : LiveExprIn H e eE) (htr : TrExprS env lkenv lps Δ eE e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOf env lkenv lps (LiveExprIn H) Δ hit r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64] (cfg.rt, cfg.pool, mp, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq
  rcases hmp with rfl | rfl
  · exact hEnv.hMapFind _ _ _ _ (sfMapFind_whnf_spec (slot := .whnf) (Or.inl rfl) hm he htr heT hQ)
  · exact hEnv.hMapFind _ _ _ _
      (sfMapFind_whnf_spec (slot := .whnfCore) (Or.inr (Or.inl rfl)) hm he htr heT hQ)

/-- Extern 16 (`mapFind_infer_sound`): compiled live `lk_expr_map_find` on `st+40`/`st+64`. -/
theorem sf_mapFind_infer_sound {Γ cfg env lkenv Ψ H Δ lps k st} {io : Bool} {e eE m}
    {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m)
    (he : LiveExprIn H e eE) (hpre : TcInferPre env lkenv lps Δ io eE)
    (hQ : ∀ hit m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kE rE e' r' u, kE.eqv eE = true ∧ LiveExprIn H hit rE ∧
          TrTyping env lkenv lps Δ eE rE ∧ TrExprS env lkenv lps Δ eE e' ∧
          TrExprS env lkenv lps Δ rE r' ∧ env.HasType lps.length Δ.toVCtx e' r' ∧
          env.HasType lps.length Δ.toVCtx r' (.sort u) ∧
          (LkExprLamBinderMatch kE eE → TcInferPost env lkenv lps (LiveExprIn H) Δ eE hit)) →
      Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, if io = true then st + 64#64 else st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq; have hwfC := sf_inv_ctx_wf hm; have hwfH := lkLiveHeapInv_wf hm.to_liveHeapInv
  let slot : SfCacheSlot := if io then .inferOnly else .infer
  have haddr : (if io = true then cfg.st + 64#64 else cfg.st + 40#64) = slot.addr cfg.st := by
    cases io <;> rfl
  rw [haddr]; apply hEnv.hMapFind
  refine sfMapFind_spec (slot := slot) hm he fun hit m' hm' hhit =>
    hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
  have hinf : SfInferEntryOk env lkenv H io kP hit := by cases io <;> exact hok
  rcases hinf with ⟨kE', _, hk', _, hpost⟩
  have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
  have hP := hpost lps Δ hwfC (tcInferPre_of_eqv (lkExpr_eqv_symm _ _ heqv) hpre)
  obtain ⟨rE, e', r', u, hr, hchk, htrE, htrR, hT, hS⟩ := hP
  exact ⟨kE, rE, e', r', u, heqv, hr, trTyping_of_eqv heqv hchk.sound, trExprS_of_eqv heqv htrE,
    htrR, hT, hS, fun hlam =>
      tcInferPost_of_eqv heqv hlam ⟨rE, e', r', u, hr, hchk, htrE, htrR, hT, hS⟩⟩

/-- Extern 17 (`psetInsert_ok`): compiled live `lk_expr_pset_insert` on `st+160`/`st+184`. -/
theorem sf_psetInsert_ok {Γ cfg env lkenv Ψ H Δ lps k} {slot : SfPsetSlot} {a b m}
    {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hent : slot.entryOk env lkenv H a b)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  have hwf0 : SfHeapWf live H addrs := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1
  obtain ⟨hpsW, hpsS⟩ := sfTcCaches_getPset_wf slot hcs; let ps := sfGetPset cs slot
  have hab : (∃ ea, LiveExprIn H a ea) ∧ (∃ eb, LiveExprIn H b eb) := by
    cases slot with
    | defEq => rcases hent with ⟨ea, eb, ha, hb, _⟩; exact ⟨⟨ea, ha⟩, ⟨eb, hb⟩⟩
    | fail => exact hent
  obtain ⟨⟨ea, haLive⟩, ⟨eb, hbLive⟩⟩ := hab
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestPsetMem cs slot cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmObjSp : (MultiHeapInv cfg.rt regs live ⋆
      (ps.mem (slot.addr cfg.st) ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆ TcTail))) m := by
    have h1 := sfTcCaches_pset_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    have h2 : (SfHeapCore cfg.rt regs live rm H addrs ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
      dsimp only [TcTail, ps]; fperm h1
    have h3 := sep_mono (fun _ hc => hc.2) h2; fperm h3
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp hmObjSp
  obtain ⟨mPs, mObj, hu1, hd1, hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1, hmPs, rfl⟩; fperm h
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have repack : ∀ {regs' live' H'} {psB : SfPsetState} {mB : Mem 64},
      H ⊆_heap H' → (sfSetPset cs slot psB).Wf env lkenv live' H' →
      (SfHeapCore cfg.rt regs' live' rm H' addrs ⋆
       (psB.mem (slot.addr cfg.st) ⋆ TcTail)) mB →
      SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k mB := by
    intro regs' live' H' psB mB hle hcsB hmB
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
    have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
        (SfHeapCore cfg.rt regs' live' rm H' addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆
         (sfSetPset cs slot psB).mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         SfHooksMem cfg env lkenv Ψ ⋆ R)) mB := by fperm hmCs
    have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle (heapClosed_true H)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
    exact ⟨R, regs', live', rm, addrs, dyn, sfSetPset cs slot psB, hcsB, hfl, hwf, hnd,
      liveVLCtxChainWf_mono_on hle (heapClosed_true H) trivial hch,
      liveLpsIn_mono hle hlp, by fperm h2⟩
  apply hEnv.hPsetIns
  refine ⟨H, exprOf, ea, eb, regs, live, rm, addrs, ps.entries, ps.cap, ps.len, ps.es, ps.allocCap,
    TcTail, mObj, mR, hwf0, hpsW.2.1, hpsW.2.2, sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩,
    hmR, hmObj, haLive, hbLive,
    fun _ _ e hmE hsE _ _ => by
      have habE : (∃ ea', LiveExprIn H e.a ea') ∧ (∃ eb', LiveExprIn H e.b eb') := by
        cases slot with
        | defEq => rcases hpsS e hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        | fail => exact hpsS e hmE hsE
      exact ⟨hExprOf _ habE.1, hExprOf _ habE.2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 : (MultiHeapInv cfg.rt regs' live ⋆ ps.mem (slot.addr cfg.st) ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆ TcTail)) m' :=
      let h' := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
      by unfold SfPsetState.mem; fperm h'
    have h2 : (SfHeapCore cfg.rt regs' live rm H addrs ⋆ (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_mono (fun _ hc => ⟨hwf0, hc⟩) (by fperm h1)
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    exact hQ r H m' (LkHeapLe.refl H)
      (by rw [← hsetEq] at hcs; exact repack (LkHeapLe.refl H) hcs h2)
  · rcases hSt with
      ⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    have hwf1 : SfHeapWf live1 H addrs ∧ SfBufNotInH H entries1 ∧ ps.len.toNat < cap1.toNat ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        (∀ b c, b ≠ 0#64 → b ≠ ps.entries → live b = some c → live1 b = some c) := by
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        refine ⟨?_, sfBufNotInH_of_live_none hwf0 hnone1, hlenLt1, fun e he hst => ?_,
          fun b c _ hneOld hlb => ?_⟩
        · rw [hliveEq]; by_cases he0 : ps.entries = 0#64
          · rw [ite_eq_left he0]; exact sfHeapWf_insert_buf hwf0 hnone1
          · rw [ite_eq_right he0]
            exact sfHeapWf_erase_buf (sfHeapWf_insert_buf hwf0 hnone1) (hpsW.2.2 he0).2.2.2.2.2.2
        · have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        · have hbn : b ≠ entries1 := fun h => by subst h; rw [hnone1] at hlb; cases hlb
          rw [hliveEq]; split
          · simp [AllocMap.insert, hbn, hlb]
          · simp [AllocMap.erase, AllocMap.insert, hneOld, hbn, hlb]
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle : ps.len.toNat ≤ ps.cap.toNat := hpsW.1
          have hlt : ps.cap.toNat < 2 ^ 58 := (hpsW.2.2 he1).2.1
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          have ha1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : ((ps.len + 1#64) * 2#64).toNat = (ps.len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        exact ⟨hwf0, (hpsW.2.2 he1).2.2.2.2.2.2, hlenLt1, fun e he hs => ⟨e, he, hs, rfl, rfl⟩,
          fun _ _ _ _ h => h⟩
    obtain ⟨hwf1', hnb1, hlenLt1, hsub1, hOther1⟩ := hwf1
    have hW1 : ps1.Wf live1 H :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩, fun _ =>
        ⟨hes1, hcapLt1, by dsimp only [ps1]; rw [hcnt1]; split; · exact Nat.zero_le _
                           · exact (hpsW.2.2 ‹_›).2.2.1,
         hle1, hfit1, hlive1, hnb1⟩⟩
    have hS1 : SfPsetSemOk (slot.entryOk env lkenv H) ps1.es := fun e he hst => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst
      rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hcs1 := sfTcCaches_wf_setPset slot ps1 hcs (by fperm hmem) hW1 hS1 hOther1
    have hm1Core : (SfHeapCore cfg.rt regs1 live1 rm H addrs ⋆
        (ps1.mem (slot.addr cfg.st) ⋆ TcTail)) m1 := by
      have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm1 : (Eq mObj ⋆ _) m1)
      refine sep_mono (fun _ hc => ⟨hwf1', hc⟩) (by unfold SfPsetState.mem; fperm h1)
    refine ⟨hQ 2#32 H m1 (LkHeapLe.refl H) (repack (LkHeapLe.refl H) hcs1 hm1Core), ?_⟩
    dsimp only [lkExprPsetCanonPair]
    let pC := if (lkDataHash ea.data).ule (lkDataHash eb.data) = true then
                (a, b, lkDataHash ea.data, lkDataHash eb.data)
              else (b, a, lkDataHash eb.data, lkDataHash ea.data)
    have hCanonOk : slot.entryOk env lkenv H pC.1 pC.2.1 := by
      dsimp only [pC]; split; · exact hent
      · exact sfPsetSlot_entryOk_symm slot hent
    have hCanonPtrs : LiveObjPtrOrNull H pC.1 ∧ LiveObjPtrOrNull H pC.2.1 := by
      dsimp only [pC]; split
      · exact ⟨Or.inr (Or.inr (liveExpr_ptr_props haLive).2.2),
               Or.inr (Or.inr (liveExpr_ptr_props hbLive).2.2)⟩
      · exact ⟨Or.inr (Or.inr (liveExpr_ptr_props hbLive).2.2),
               Or.inr (Or.inr (liveExpr_ptr_props haLive).2.2)⟩
    intro dst hdst hst0
    refine sfHeapCore_inc hm1Core hCanonPtrs.1 fun m2 hm2 => ?_
    have hleA := lkHeapLe_of_incAtN H pC.1 1
    have h1M : (MultiHeapInv cfg.rt regs1 live1 ⋆
        lkExprPsetHdrMem (slot.addr cfg.st) entries1 cap1 ps.len ⋆
        lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem (H.incAtN pC.1 1) addrs ⋆ TcTail)) m2 := by
      have h := sep_mono (fun _ hc => hc.2) hm2; unfold SfPsetState.mem at h; fperm h
    refine ⟨_, h1M, sfHeapCore_inc hm2 (liveObjPtrOrNull_mono hleA hCanonPtrs.2) fun m3 hm3 => ?_⟩
    have hleB := hleA.trans (lkHeapLe_of_incAtN (H.incAtN pC.1 1) pC.2.1 1)
    let H2 := (H.incAtN pC.1 1).incAtN pC.2.1 1
    have hwfH2 : SfHeapWf live1 H2 addrs := by
      obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm3; exact hC.1
    have h3M : (MultiHeapInv cfg.rt regs1 live1 ⋆
        lkExprPsetHdrMem (slot.addr cfg.st) entries1 cap1 ps.len ⋆
        lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H2 addrs ⋆ TcTail)) m3 := by
      have h := sep_mono (fun _ hc => hc.2) hm3; unfold SfPsetState.mem at h; fperm h
    refine ⟨_, h3M, fun m4 hm4 => ?_⟩
    let psNew : SfPsetState :=
      ⟨entries1, cap1, ps.len + 1#64,
        es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩, allocCap1⟩
    have hlen1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hWNew : psNew.Wf live1 H2 := by
      obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hW1.2.2 he1
      refine ⟨by dsimp only [psNew]; omega, hW1.2.1, fun _ =>
        ⟨by dsimp only [psNew]; rw [List.length_set, h1'], h2', by
          dsimp only [psNew]; rw [hlen1]
          exact Nat.le_trans (psetCountUsed_set_empty es1 dst hdst _ hst0) (Nat.succ_le_succ h3'),
         h4', h5', h6', sfBufNotInH_inc (sfBufNotInH_inc h7')⟩⟩
    have hSNew : SfPsetSemOk (slot.entryOk env lkenv H2) psNew.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; dsimp only [psNew] at hst ⊢; rw [List.getElem_set_self]
        exact sfPsetSlot_entryOk_mono slot hleB hCanonOk
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfPsetSlot_entryOk_mono slot hleB
          (hS1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst)
    have hcs1' := sfTcCaches_wf_inc (o := pC.2.1) (sfTcCaches_wf_inc (o := pC.1) hcs1)
    have hcsSetId : sfSetPset (sfSetPset cs slot ps1) slot psNew = sfSetPset cs slot psNew := by
      cases slot <;> rfl
    have hm3Cs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm3; fperm hm3)
    have hcsNew : (sfSetPset cs slot psNew).Wf env lkenv live1 H2 := by
      rw [← hcsSetId]
      exact sfTcCaches_wf_setPset slot psNew hcs1' hm3Cs hWNew hSNew fun _ _ _ _ h => h
    have hm4Core : (SfHeapCore cfg.rt regs1 live1 rm H2 addrs ⋆
        (psNew.mem (slot.addr cfg.st) ⋆ TcTail)) m4 :=
      sep_mono (fun _ hc => ⟨hwfH2, hc⟩)
        (by unfold SfPsetState.mem; dsimp only [psNew, pC]; fperm hm4)
    exact hQ 1#32 H2 m4 hleB (repack hleB hcsNew hm4Core)

/-- Extern 18 (`psetContains_defEq_sound`): compiled live `lk_expr_pset_contains` on `st+160`. -/
theorem sf_psetContains_defEq_sound {Γ cfg env lkenv Ψ H Δ lps k st a b aE bE a' b' A m}
    {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (hst : ∃ R1, (cell64 cfg.tc st ⋆ R1) m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (htra : TrExprS env lkenv lps Δ aE a') (htrb : TrExprS env lkenv lps Δ bE b')
    (haT : env.HasType lps.length Δ.toVCtx a' A)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) → Q (r, ()) m') :
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, st + 160#64, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hwfC := sf_inv_ctx_wf hm; have hwfH := lkLiveHeapInv_wf hm.to_liveHeapInv
  have hstEq : st = cfg.st := by
    obtain ⟨R1, h1⟩ := hst
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem
    exact Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hstEq
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  have hwf0 : SfHeapWf live H addrs := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1
  obtain ⟨hpsW, hpsS⟩ := sfTcCaches_getPset_wf .defEq hcs; let ps := cs.pDefEq
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ sfRestPsetMem cs .defEq cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  have hmSp : (MultiHeapInv cfg.rt regs live ⋆
      (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprPsetHdrMem (cfg.st + 160#64) ps.entries ps.cap ps.len ⋆
       lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    have h2 : (SfHeapCore cfg.rt regs live rm H addrs ⋆ (ps.mem (cfg.st + 160#64) ⋆ TcTail)) m := by
      dsimp only [TcTail, ps]; fperm h1
    have h3 := sep_mono (fun _ hc => hc.2) h2; unfold SfPsetState.mem at h3; fperm h3
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp hmSp
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  apply hEnv.hPsetCont
  refine ⟨H, exprOf, aE, bE, regs, live, rm, addrs, ps.entries, ps.cap, ps.len, ps.es, ps.allocCap,
    TcTail, mR, hwf0, sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, ha, hb,
    fun _ hne => ⟨(hpsW.2.2 hne).1, (hpsW.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      rcases hpsS ent hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨hExprOf _ ⟨x, hx⟩, hExprOf _ ⟨y, hy⟩⟩⟩,
    fun res regs' m' _ hm' hres => ?_⟩
  have hmInv' : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' := by
    have h1 : (MultiHeapInv cfg.rt regs' live ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkHeapObjsMem H addrs ⋆
         lkExprPsetHdrMem (cfg.st + 160#64) ps.entries ps.cap ps.len ⋆
         lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ TcTail)) m' :=
      let h' := sep_mono (fun _ hx => by subst hx; exact hmR) (by fperm hm' : (Eq mR ⋆ _) m')
      by fperm h'
    have h2 : (SfHeapCore cfg.rt regs' live rm H addrs ⋆ (ps.mem (cfg.st + 160#64) ⋆ TcTail)) m' :=
      sep_mono (fun _ hc => ⟨hwf0, hc⟩) (by unfold SfPsetState.mem; fperm h1)
    have h3 := sfTcCaches_pset_unfocus .defEq
      (by dsimp only [SfPsetSlot.addr, TcTail] at h2 ⊢; fperm h2)
    have hsetEq : sfSetPset cs .defEq ps = cs := rfl
    rw [hsetEq] at h3
    exact ⟨R, regs', live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, by fperm h3⟩
  refine hQ res m' hmInv' fun hne2 hne0 => ?_
  rcases hres with rfl | rfl | ⟨rfl, ent, hmE, hsE, hpair⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · rcases hpsS ent hmE hsE with ⟨xE, yE, hx, hy, hpost⟩
    have hxEq := liveExprIn_func hwfH (hExprOf _ ⟨xE, hx⟩) hx
    have hyEq := liveExprIn_func hwfH (hExprOf _ ⟨yE, hy⟩) hy
    dsimp only [exprOf] at hxEq hyEq hpair
    rw [dite_eq_left ⟨xE, hx⟩] at hxEq hpair
    rw [dite_eq_left ⟨yE, hy⟩] at hyEq hpair
    rw [hxEq, hyEq] at hpair
    rcases hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hpost lps Δ a' b' A hwfC
        (Or.inl ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ hxa) htra,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ hyb) htrb⟩) haT
    · exact hpost lps Δ a' b' A hwfC
        (Or.inr ⟨trExprS_of_eqv (lkExpr_eqv_symm _ _ hxb) htrb,
                 trExprS_of_eqv (lkExpr_eqv_symm _ _ hya) htra⟩) haT

/-! ## 2. AccelHook (`Plain` + `Mode-V`) & Delta-Unfold Extern Discharges (Externs 22–23) -/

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

theorem sfTcCore_wf_of_mem {cfg env lkenv Ψ H regs live rm addrs}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hmem : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
        dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ (SfHooksMem cfg env lkenv Ψ ⋆ R)) m) :
    SfHeapWf live H addrs := by
  have hC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  obtain ⟨_, _, _, _, hc, _⟩ := sep_iff.mp hC; exact hc.1

theorem region_disj_caches {env lkenv live H st raw capRaw} {cs : SfTcCaches}
    {R : Mem 64 → Prop} {m : Mem 64} (hcs : cs.Wf env lkenv live H) (h8 : 8 ≤ capRaw)
    (hcap : capRaw ≤ 2 ^ 64) (hm : (region raw capRaw ⋆ cs.mem st ⋆ R) m) :
    ∀ b, b ≠ 0#64 →
      (b = cs.mInfer.entries ∨ b = cs.mInferOnly.entries ∨ b = cs.mWhnf.entries ∨
       b = cs.mWhnfCore.entries ∨ b = cs.mUnfold.entries ∨ b = cs.pDefEq.entries ∨
       b = cs.pFail.entries) → b ≠ raw := by
  obtain ⟨Rh, hb⟩ := sfTcCaches_bufs_sep (by fperm hm : (cs.mem st ⋆ (region raw capRaw ⋆ R)) m)
  rcases hcs with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _⟩
  have hM : ∀ {ms : SfMapState} {F : Mem 64 → Prop}, ms.Wf live H → ms.entries ≠ 0#64 →
      (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ (region raw capRaw ⋆ F)) m →
      ms.entries ≠ raw := fun {ms F} hw hne hF =>
    sep_buf_ne
      (fun _ hA => mapBufFoot_cell64 hne (fun h => hne (hw.2.1.mpr h)) (hw.2.2 hne).1
        (by rw [sep_emp]; exact hA))
      (fun _ hB =>
        let ⟨v, hv⟩ := region_step64 (p := raw) (p' := raw + 8#64) (capRaw - 8)
          (by omega) hcap rfl hB
        ⟨v, region (raw + 8#64) (capRaw - 8) ⋆ F, by fperm hv⟩) hF
  have hP : ∀ {ps : SfPsetState} {F : Mem 64 → Prop}, ps.Wf live H → ps.entries ≠ 0#64 →
      (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ (region raw capRaw ⋆ F)) m →
      ps.entries ≠ raw := fun {ps F} hw hne hF =>
    sep_buf_ne
      (fun _ hA => psetBufFoot_cell64 hne (fun h => hne (hw.2.1.mpr h)) (hw.2.2 hne).1
        (by rw [sep_emp]; exact hA))
      (fun _ hB =>
        let ⟨v, hv⟩ := region_step64 (p := raw) (p' := raw + 8#64) (capRaw - 8)
          (by omega) hcap rfl hB
        ⟨v, region (raw + 8#64) (capRaw - 8) ⋆ F, by fperm hv⟩) hF
  unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
  intro b hb0 hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hM w1 hb0 (by fperm hm)
  · exact hM w2 hb0 (by fperm hm)
  · exact hM w3 hb0 (by fperm hm)
  · exact hM w4 hb0 (by fperm hm)
  · exact hM w5 hb0 (by fperm hm)
  · exact hP w6 hb0 (by fperm hm)
  · exact hP w7 hb0 (by fperm hm)

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfGetMap
#assert_std3 sfSetMap
#assert_std3 sfRestMapMem
#assert_std3 sfGetPset
#assert_std3 sfSetPset
#assert_std3 sfRestPsetMem
#assert_std3 SfMapEvictSafe
#assert_std3 SfMapInferBindCompat
#assert_std3 lkExpr_eqv_symm
#assert_std3 twoZoneEdge_mono
#assert_std3 sfMapInsert_spec
#assert_std3 sf_mapInsert_ok
#assert_std3 sfMapFind_spec
#assert_std3 sf_mapFind_whnf_sound
#assert_std3 sf_mapFind_infer_sound
#assert_std3 sf_psetInsert_ok
#assert_std3 sf_psetContains_defEq_sound
#assert_std3 heapReach_mono_on
#assert_std3 sfTcCore_wf_of_mem
#assert_std3 region_disj_caches

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCache
