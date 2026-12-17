/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed Concrete `UnivHeapDen` Realization of `DefEq` Delta/Post-Delta WPs (`Wp2`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) heap-indexed concrete realization of
the **SECOND HALF** of `EngineWpFullCic3.TcLowerDefEqInv` backed directly by
`SingleFile/UnivHeapDen.lean` (`LkLiveHeapInvCore`, `LkLiveHeapInv`, `LkConcreteHeapDen`,
`LkHeapLeOn S`, `LkHeapLe`, `HeapClosed`, `HeapReach`) and the real compiled lower-layer specs:

1. **Heap-Indexed Denotations & Concrete RC-Drop Safety (`denVOfH`, `SameAppHeadH`,
   `LiveFootprint`, `LkDecDropSafe`, `LkDecStep`, `LkHandlesSafe`, `BorrowStepH`, `FreshOwnedH`)**:
   - Eliminates any static pre-heap `H0` bottleneck: invariants are indexed by the CURRENT tracked
     live heap `invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop`, denotations are
     `LiveExprIn H` / `LiveLevelIn H` / `LiveNameIn H` / `LiveCInfoIn H` / `LiveRhIn H`, and steps
     advance `LkHeapExt H H'` (`H ⊆_heap H'`, supporting arbitrary fresh C0 allocations
     `H.insert r eo`) or footprint-scoped `LkHeapLeOn S H H'` (supporting freeing `lk_dec` outside
     live-closed surviving footprints `S`)!
2. **Concrete `LkLiveHeapInv` → Compiled-Spec Delta Externs (`TcLiveHeapBackedH`,
   `TcLiveDeltaExternsH`, `TcDeltaLowerOpsH`, `tcDeltaLowerOpsH_of_liveHeap`)**:
   - Discharges all 15 delta-specific lower externs directly from `LkLiveHeapInv rt H m` + real
     compiled specs (`lkCtorGetSpec`, `lkObjTagSpec`, `lkNameEqSpec`, `lkNatBeqRoSpec`,
     `lkExprGetAppFnSpec`, `lkCinfoCValFieldSpec 0`, `lkCinfoHintsSpec`, `lkRhCompareSpec`,
     `lkRhIsTagSpec 2#32`, `lkTcLevelListEquivSpec`, `lkTcIsDeltaSpec`), with:
     - pinned `(tc, st, rt, pool, envP)` + `envP ≠ 0#64` on `envFind_ok`,
     - pinned `(tc, st, rt, pool)` + `LiveExprIn H a aE` + `LiveExprIn H b bE` on
       `psetContains_fail_ok`,
     - pinned `(tc, st, rt, pool)` + `LkHeapLevelSizeWf` (`lkLevelSize < 2^60`) on `levEqv_ok`
       matching `Core/ProofsLevelCanonicalMain.lkLevelIsEquivalentSpec438`.
3. **Heap-Indexed Second-Half Contracts (`TcLowerDefEqDeltaPartH`) & `LkConcreteHeapDen` Closure**:
   - Proves `const_after_delta_ok`, `fvar_after_delta_ok`, `proj_match_after_delta_ok`,
     `try_unfold_proj_app_realizes`, `lazy_delta_step_realizes_strong` (and
     `lazy_delta_step_realizes`), and `lazy_delta_proj_realizes_strong` (with exact `st ≠ 2#32 →`
     polarity!) over heap-indexed `invH`.
   - Specializes directly to `(lkConcreteHeapDen rt).heapCore` (`LkLiveHeapInvCore rt H`) via
     `tcLiveHeapBackedH_of_concreteHeapCore` and `tcLowerDefEqDeltaPartH_of_concreteHeapCore`.
4. **Non-Vacuity Fresh-Allocation Composition Sanity Checks (`freshOwnedH_of_fresh_bvar`,
   `fresh_alloc_composition_sanity`, `fresh_alloc_pair_drop_sanity`)**:
   - Machine-checks end-to-end composition with freshly allocated `rc = 1#32` objects
     `H1 := H0.insert r eo` (where `H0 r = none`), proving `LkHeapExt H0 H1`,
     `LiveExprIn H1 r (.bvar 0)`, `FreshOwnedH H0 H1 S r`, `LkHandlesSafe H2 S [r1, r2]`,
     freeing `H.erase r` (`LkDecStep`), and preservation of existing live objects
     `LiveExprIn _ p0 e0`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaWp2 leaked arch imports: {arch.toList}"

/-! ## 0. Internal `ExtSub` Dispatch Helpers -/

private theorem ext_mem_by_anyH (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩
  rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact he

private theorem cCall_extH {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, hext (Extern.mk nm as bs) (ext_mem_by_anyH _ hex) xs m cont (fun _ _ _ _ => False) h,
    fun _ _ hq => hq⟩

private theorem cCall_directH {Γc : Env} {nm : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {cont : Post bs} (h : Γc nm as bs xs m cont (fun _ _ _ _ => False)) :
    cCall Γc nm as bs xs cont m :=
  ⟨cont, h, fun _ _ hq => hq⟩

local macro "ecallH" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_extH $hext ($h) (by decide)))

private theorem heapReach_swap2 (H : LkHeapMap) (S : BitVec 64 → Prop) (x y : BitVec 64) :
    HeapReach H (fun p => S p ∨ ∃ z ∈ [x, y], p = z) =
    HeapReach H (fun p => S p ∨ ∃ z ∈ [y, x], p = z) := by
  congr 1; funext p; apply propext; simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨z, hzx | hzy, hpz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, Or.inr hzx, hpz⟩
    · exact Or.inr ⟨z, Or.inl hzy, hpz⟩
  · rintro (h | ⟨z, hzy | hzx, hpz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, Or.inr hzy, hpz⟩
    · exact Or.inr ⟨z, Or.inl hzx, hpz⟩

private theorem heapReach_swap3 (H : LkHeapMap) (S : BitVec 64 → Prop) (a b c : BitVec 64) :
    HeapReach H (fun p => S p ∨ ∃ z ∈ [a, b, c], p = z) =
    HeapReach H (fun p => S p ∨ ∃ z ∈ [a, c, b], p = z) := by
  congr 1; funext p; apply propext; simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨z, h1 | h2 | h3, hpz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, Or.inl h1, hpz⟩
    · exact Or.inr ⟨z, Or.inr (Or.inr h2), hpz⟩
    · exact Or.inr ⟨z, Or.inr (Or.inl h3), hpz⟩
  · rintro (h | ⟨z, h1 | h3 | h2, hpz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, Or.inl h1, hpz⟩
    · exact Or.inr ⟨z, Or.inr (Or.inr h3), hpz⟩
    · exact Or.inr ⟨z, Or.inr (Or.inl h2), hpz⟩

public section

/-! ## 1. Heap-Indexed Runtime Bridge (`TcLowerCicDeltaOpsH`) & `TcLowerDefEqDeltaPartH` -/

/-- Minimal heap-indexed TypeChecker runtime/state externs (matching `SF-2a1`'s
`TcLowerCicRuntimePart` and `SF-2a2`'s `SfDecLiveSpec`) required alongside `TcDeltaLowerOpsH`
to prove all 6 heap-indexed contracts of `TcLowerDefEqDeltaPartH`! -/
structure TcLowerCicDeltaOpsH (env : SpecVEnv) (lkenv : LkEnv) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop where
  inv_mono : ∀ {H Δ lps k1 k2 m}, k1 ≤ k2 → invH H Δ lps k1 m → invH H Δ lps k2 m
  inv_ctx_wf : ∀ H Δ lps k m, invH H Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_err : ∀ H Δ lps k m, invH H Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_fuel : ∀ H Δ lps k m, invH H Δ lps k m →
    ∃ fl R, (cell64 (tc + 64#64) fl ⋆ R) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m' →
        invH H Δ lps (fl.toNat - 1) m')
  setErr_ok : ∀ H Δ lps k c e1 e2 nm m (Q : Post []), invH H Δ lps k m →
    (∀ m', invH H Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  inc_ok : ∀ H Δ lps k o m (Q : Post []), invH H Δ lps k m → LkLiveObjAtH H o →
    (∀ H' m', LkHeapExt H H' →
      (∀ obj, H o = some obj → ∃ obj', H' o = some obj' ∧
        lkRcGt 1 obj'.hdr.rc ∧ (lkRcGt 1 obj.hdr.rc → lkRcGt 2 obj'.hdr.rc)) →
      invH H' Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ H Δ lps k m (Q : Post [i32]), invH H Δ lps k m →
    (∀ r m', invH H Δ lps k m' → Q (r, ()) m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Δ lps k o m (Q : Post [i32]), invH H Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H Δ lps k a b aE bE m (Q : Post [i32]), invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', invH H Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  psetInsert_fail_ok : ∀ H Δ lps k a b aE bE m (Q : Post [i32]), invH H Δ lps k m →
    (∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, st + 184#64, a, b, ()) m Q
      (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ H Δ lps k n nVal m (Q : Post t1), invH H Δ lps k m → LiveNatIn H n nVal →
    (∀ r m', invH H Δ lps k m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat = nVal) → Q (r, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ H S Δ lps k e e' T m (Q : Post t1), invH H Δ lps k m →
    LiveFootprint H S → denVOfH env lkenv lps H Δ e e' → env.HasType lps.length Δ.toVCtx e' T →
    (∀ r H' m', BorrowStepH S H H' → invH H' Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfH env lkenv lps H' Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' T) →
      Q (r, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)

/-- **Heap-Indexed Second Half (`TcLowerDefEqDeltaPartH`) of `TcLowerDefEqInv`**:
all 6 delta / `try_unfold_proj_app` / post-delta contracts indexed directly by live tracked
heap `H : LkHeapMap`, advancing `LkHeapExt H H'` (post-delta) and `LkHeapLeOn S H H'` (delta /
`try_unfold_proj_app` / `lazy_delta_proj`), with exact `st ≠ 2#32 →` polarity on
`lazy_delta_proj_realizes_strong`! -/
structure TcLowerDefEqDeltaPartH (env : SpecVEnv) (lkenv : LkEnv) (rt tc : BitVec 64)
    (invH : LkHeapMap → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env) : Prop where
  const_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
      {onNoName onNoLvl onEq : Mem 64 → Prop},
    invH H Δ lps k m → LiveExprIn H tN (.const n1 l1) → LiveExprIn H sN (.const n2 l2) →
    TrExprS env lkenv lps Δ (.const n1 l1) tN' → TrExprS env lkenv lps Δ (.const n2 l2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → (∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts) →
    (∀ ec H' m', LkHeapExt H H' → invH H' Δ lps k m' → onErr ec m') →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNoName m') →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNoLvl m') →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A →
      onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m
  fvar_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H k Δ lps pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop},
    invH H Δ lps k m → LiveExprIn H tN (.fvar id1) → LiveExprIn H sN (.fvar id2) →
    TrExprS env lkenv lps Δ (.fvar id1) tN' → TrExprS env lkenv lps Δ (.fvar id2) sN' →
    env.HasType lps.length Δ.toVCtx tN' A →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNo m') →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → env.IsDefEq lps.length Δ.toVCtx tN' sN' A →
      onEq m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m
  proj_match_after_delta_ok : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
      {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop},
    invH H Δ lps k m → LiveExprIn H tN (.proj sn1 i1 teE) → LiveExprIn H sN (.proj sn2 i2 seE) →
    (∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNo m') →
    (∀ te se sn2P ti2P H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') →
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m
  try_unfold_proj_app_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S k Δ lps e e' A m Q}, invH H Δ lps k m → LiveFootprint H S → S e →
    denVOfH env lkenv lps H Δ e e' → env.HasType lps.length Δ.toVCtx e' A →
    (∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfH env lkenv lps H' Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') →
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes_strong : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S k Δ lps a b a' b' A Ts m Q}, invH H Δ lps k m → LiveFootprint H S →
    denVOfH env lkenv lps H Δ a a' → denVOfH env lkenv lps H Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A → env.HasType lps.length Δ.toVCtx b' Ts →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    (∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      SameAppHeadH lps H0 x y →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x x' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [a1, b1] → LkLiveObjAtH H' b1 →
      (err = 0#32 → LkHandlesSafe H' S [b1, a1] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOfH env lkenv lps H' Δ a1 a1' ∧
          denVOfH env lkenv lps H' Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_step_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S k Δ lps a b a' b' A Ts m Q}, invH H Δ lps k m → LiveFootprint H S →
    denVOfH env lkenv lps H Δ a a' → denVOfH env lkenv lps H Δ b b' →
    env.HasType lps.length Δ.toVCtx a' A → env.HasType lps.length Δ.toVCtx b' Ts →
    LkHandlesSafe H S [a, b] → LkHandlesSafe H S [b, a] →
    (∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      SameAppHeadH lps H0 x y →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 x x' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ a1 b1 st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [a1, b1] → LkLiveObjAtH H' b1 →
      (err = 0#32 → LkHandlesSafe H' S [b1, a1] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOfH env lkenv lps H' Δ a1 a1' ∧
            denVOfH env lkenv lps H' Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') →
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False)
  lazy_delta_proj_realizes_strong : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H S k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q},
    invH H Δ lps k m → LiveFootprint H S → S sn → S idx →
    LiveExprIn H te teE → LiveExprIn H se seE → LiveNameIn H sn snN → LiveNatIn H idx idxN →
    TrExprS env lkenv lps Δ (.proj snN idxN teE) tN' →
    TrExprS env lkenv lps Δ (.proj snN idxN seE) sN' →
    env.HasType lps.length Δ.toVCtx tN' A → env.HasType lps.length Δ.toVCtx sN' Ts →
    (∀ {H0 S0 k' a b a' b' T1 T2 m' Q'}, k' ≤ k → invH H0 Δ lps k' m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      LkHandlesSafe H0 S0 [a, b] → LkHandlesSafe H0 S0 [b, a] →
      (∀ a1 b1 st err H1 m'', LkHeapLeOn S0 H0 H1 → invH H1 Δ lps k' m'' →
        LkHandlesSafe H1 S0 [a1, b1] → LkLiveObjAtH H1 b1 →
        (err = 0#32 → LkHandlesSafe H1 S0 [b1, a1] ∧
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 →
            ∃ a1' b1', denVOfH env lkenv lps H1 Δ a1 a1' ∧
              denVOfH env lkenv lps H1 Δ b1 b1' ∧
              env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
              env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H0 S0 k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'}, k' ≤ k →
      invH H0 Δ lps k' m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ c c' → LiveNameIn H0 sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx proj' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H0 S0 k' a b a' b' T m' Q'}, k' ≤ k → invH H0 Δ lps k' m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ ok eq err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') →
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 4. Direct Heap-Indexed Proofs of All 6 `TcLowerDefEqDeltaPartH` Fields -/

private theorem extFailH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H fl Δ lps c e1 e2 nm m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Δ lps fl m)
    (hcont : ∀ ec m', invH H Δ lps fl m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallH hext hs.setErr_ok H Δ lps fl c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hs.inv_err H Δ lps fl m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩

private theorem extErrCodeH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H fl Δ lps fb m} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : invH H Δ lps fl m)
    (hcont : ∀ ec m', invH H Δ lps fl m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hs.inv_err H Δ lps fl m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err m hm
  · rw [ite_eq_right he]; exact extFailH hs hext hm hcont

private theorem extDec1NH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H fl Δ lps} {cont : Mem 64 → Prop} :
    ∀ (n : Nat) {m}, invH H Δ lps fl m →
      (∀ m', invH H Δ lps fl m' → cont m') →
      cDec1N Γc rt n cont m
  | 0, m, hm, hc => hc m hm
  | n + 1, m, hm, hc => by
      dsimp only [cDec1N]
      ecallH hext hs.dec_scalar_ok H Δ lps fl m _ hm fun _ m1 hm1 =>
        extDec1NH hs hext n hm1 hc

private theorem extDropHandleH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S fl Δ lps o rest m} {cont : Mem 64 → Prop}
    (hm : invH H Δ lps fl m) (hfp : LiveFootprint H S)
    (hrest : ∀ x ∈ rest, LkLiveObjAtH H x)
    (hhs : LkHandlesSafe H S (o :: rest))
    (hcont : ∀ H' m', LkDecStep (HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)) o H H' →
      invH H' Δ lps fl m' → LkHandlesSafe H' S rest → cont m') :
    cDec Γc rt o cont m := by
  let S' : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)
  have hfp' : LiveFootprint H S' :=
    liveFootprint_reach (ho.inv_noDangling hm) fun p hp =>
      hp.elim (hfp.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hrest x hx
  have h0 := hhs H (ho.inv_wf hm) (ho.inv_noDangling hm) (LkHeapExt.refl H)
  ecallH hext hs.dec_drop_ok H S' Δ lps fl o m _ hm hfp' h0.1 fun _ H' m' hst hm' =>
    hcont H' m' hst hm' (h0.2 H' (ho.inv_wf hm') (ho.inv_noDangling hm') hst)

private theorem extAdoptTcResH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S fl Δ lps raw rest m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : invH H Δ lps fl m) (hfp : LiveFootprint H S)
    (hrest : ∀ x ∈ rest, LkLiveObjAtH H x)
    (hhs0 : LkHandlesSafe H S rest)
    (hhsR : raw ≠ 0#64 → LkHandlesSafe H S (raw :: rest))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)) H H' →
      (∀ H1, LkDecStep (HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)) raw H H1 → True) →
      invH H' Δ lps fl m' → LkHandlesSafe H' S rest → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  let S' : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      refine extDropHandleH hs ho hext hm hfp hrest (hhsR hr) fun H2 m2 hst2 hm2 hhs2 => ?_
      let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Δ lps fl m2 hm2
      exact ⟨e2, R2, hme2, herr e2 H2 m2 hst2.1 (fun _ _ => trivial) hm2 hhs2⟩
    · rw [ite_eq_right hr]; exact herr e1 H m (LkHeapLeOn.refl S' H) (fun _ _ => trivial) hm hhs0
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact extFailH hs hext hm fun ec m' hm' =>
        herr ec H m' (LkHeapLeOn.refl S' H) (fun _ _ => trivial) hm' hhs0
    · rw [ite_eq_right hr0]; exact hok hr0

private theorem extAdoptTcOptResH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S fl Δ lps raw rest m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onNone : Mem 64 → Prop} {onSome : BitVec 64 → Mem 64 → Prop}
    (hm : invH H Δ lps fl m) (hfp : LiveFootprint H S)
    (hrest : ∀ x ∈ rest, LkLiveObjAtH H x)
    (hhs0 : LkHandlesSafe H S rest)
    (hhsR : raw ≠ 0#64 → LkHandlesSafe H S (raw :: rest))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)) H H' →
      invH H' Δ lps fl m' → LkHandlesSafe H' S rest → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  let S' : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ ∃ x ∈ rest, p = x)
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H Δ lps fl m hm
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he : e1 ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      refine extDropHandleH hs ho hext hm hfp hrest (hhsR hr) fun H2 m2 hst2 hm2 hhs2 => ?_
      let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Δ lps fl m2 hm2
      exact ⟨e2, R2, hme2, herr e2 H2 m2 hst2.1 hm2 hhs2⟩
    · rw [ite_eq_right hr]; exact herr e1 H m (LkHeapLeOn.refl S' H) hm hhs0
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact hnone
    · rw [ite_eq_right hr0]; exact hsome hr0

private theorem extNameEqH {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps pool' a b n1 n2 m} {cont : Bool → Mem 64 → Prop}
    (hm : invH H Δ lps k m) (ha : LiveNameIn H a n1) (hb : LiveNameIn H b n2)
    (hcont : ∀ eq, (eq = true → n1 = n2) → cont eq m) :
    mNameEq Γc pool' a b cont m := by
  dsimp only [mNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hcont true fun _ => liveNameIn_func (ho.inv_wf hm) ha hb
  · rw [ite_eq_right hab]
    ecallH hext ho.nameEq_ok H Δ lps k pool' a b n1 n2 m _ hm ha hb fun r heq =>
      hcont (decide (r ≠ 0#32)) fun ht => heq (of_decide_eq_true ht)

private theorem extLevelListEquivH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps tl sl l1 l2 m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hm : invH H Δ lps k m) (h1 : LiveLevelsIn H tl l1) (h2 : LiveLevelsIn H sl l2)
    (hErr : ∀ ec H' m', LkHeapExt H H' → invH H' Δ lps k m' → onErr ec m')
    (hOk : ∀ leq H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      (leq = true → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      onOk leq m') :
    mTcLevelListEquiv Γc tc tl sl onErr onOk m := by
  dsimp only [mTcLevelListEquiv]
  ecallH hext ho.levelListEquiv_ok H Δ lps k tl sl l1 l2 m _ hm h1 h2
    fun r H1 m1 hext1 hm1 hle => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extErrCodeH hs hext hm1 fun ec m2 hm2 => hErr ec H1 m2 hext1 hm2
  · rw [ite_eq_right hr2]
    exact hOk (decide (r = 1#32)) H1 m1 hext1 hm1 fun ht => hle (of_decide_eq_true ht)

private theorem extPsetContainsFailH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps a b aE bE m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hm : invH H Δ lps k m) (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m', LkHeapExt H H' → invH H' Δ lps k m' → onErr ec m')
    (hOk : ∀ r H' m', LkHeapExt H H' → invH H' Δ lps k m' → onOk r m') :
    mTcPsetContains Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetContains, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallH hext ho.psetContains_fail_ok H Δ lps k a b aE bE m _ hm
    ⟨cell64 (st + 16#64) envP ⋆ R, by fperm hptrs⟩ ha hb fun r H1 m1 hext1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extFailH hs hext hm1 fun ec m2 hm2 => hErr ec H1 m2 hext1 hm2
  · rw [ite_eq_right hr2]; exact hOk (decide (r ≠ 0#32)) H1 m1 hext1 hm1

private theorem extPsetInsertFailH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps a b aE bE m} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hm : invH H Δ lps k m) (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m', LkHeapExt H H' → invH H' Δ lps k m' → onErr ec m')
    (hOk : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onOk m') :
    mTcPsetInsert Γc rt tc (st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetInsert, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallH hext hs.psetInsert_fail_ok H Δ lps k a b aE bE m _ hm
    ⟨cell64 (st + 16#64) envP ⋆ R, by fperm hptrs⟩ ha hb fun r H1 m1 hext1 hm1 => ?_
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact extFailH hs hext hm1 fun ec m2 hm2 => hErr ec H1 m2 hext1 hm2
  · rw [ite_eq_right hr2]; exact hOk H1 m1 hext1 hm1

private theorem extUnfoldWhnfCoreH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps x y x' T m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hyLive : LkLiveObjAtH H y)
    (hhsXY : LkHandlesSafe H S [x, y]) (hhsYX : LkHandlesSafe H S [y, x])
    (hdx : denVOfH env lkenv lps H Δ x x') (hxT : env.HasType lps.length Δ.toVCtx x' T)
    (hWhnfCore : ∀ {H0 S0 z z' Tz cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ z z' → env.HasType lps.length Δ.toVCtx z' Tz →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx z' r' Tz) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, z, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hErr : ∀ ec H' m', LkHeapLeOn (HeapReach H (fun p => S p ∨ p = x ∨ p = y)) H H' →
      invH H' Δ lps k m' → LkHandlesSafe H' S [x, y] → LkHandlesSafe H' S [y, x] → onErr ec m')
    (hOk : ∀ w H' m', LkHeapLeOn (HeapReach H (fun p => S p ∨ p = x ∨ p = y)) H H' →
      invH H' Δ lps k m' →
      LkHandlesSafe H' S [x, w, y] → LkHandlesSafe H' S [x, y, w] →
      (∃ w', denVOfH env lkenv lps H' Δ w w' ∧ env.IsDefEq lps.length Δ.toVCtx x' w' T) →
      onOk w m') :
    mTcUnfoldWhnfCore Γc rt tc x onErr onOk m := by
  have hxLive : LkLiveObjAtH H x := liveExprIn_liveObjAtH hdx.choose_spec.1
  let Sxy : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = x ∨ p = y)
  have hfpSxy : LiveFootprint H Sxy :=
    liveFootprint_reach (ho.inv_noDangling hm) fun p hp => by
      rcases hp with hSp | rfl | rfl; exact hfp.2 p hSp; exact hxLive; exact hyLive
  have hSsubSxy : ∀ p, S p → Sxy p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hxyInSxy : ∀ z ∈ [x, y], Sxy z := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hyxInSxy : ∀ z ∈ [y, x], Sxy z := fun z hz =>
    hxyInSxy z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; exact hz.symm)
  dsimp only [mTcUnfoldWhnfCore]
  ecallH hext hs.unfoldDef_sound H Sxy Δ lps k x x' T m _ hm hfpSxy hdx hxT
    fun rawU H1 m1 hbr1 hm1 hunf => ?_
  have hfpS1 : LiveFootprint H1 S := liveFootprint_mono_on hfp (LkHeapLeOn.anti hSsubSxy hbr1.1)
  have hfpSxy1 : LiveFootprint H1 Sxy := liveFootprint_mono_on hfpSxy hbr1.1
  have hxLive1 : LkLiveObjAtH H1 x :=
    lkLiveObjAtH_mono_on hbr1.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hxLive
  have hyLive1 : LkLiveObjAtH H1 y :=
    lkLiveObjAtH_mono_on hbr1.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hyLive
  have hLiveXY1 : ∀ z ∈ [x, y], LkLiveObjAtH H1 z := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl; exact hxLive1; exact hyLive1
  have hhsXY1 : LkHandlesSafe H1 S [x, y] := hbr1.2 S [x, y] hfp hSsubSxy hxyInSxy hhsXY
  have hhsYX1 : LkHandlesSafe H1 S [y, x] := hbr1.2 S [y, x] hfp hSsubSxy hyxInSxy hhsYX
  have hXYeqYX : ∀ (H' : LkHeapMap),
      HeapReach H' (fun p => S p ∨ ∃ z ∈ [x, y], p = z) =
      HeapReach H' (fun p => S p ∨ ∃ z ∈ [y, x], p = z) := fun H' =>
    heapReach_swap2 H' S x y
  have hSxySub1 : ∀ p, Sxy p → HeapReach H1 (fun q => S q ∨ ∃ z ∈ [x, y], q = z) p := fun p hp =>
    heapReach_fwd_of_leOn hbr1.1 (fun q hq => by
      rcases hq with hSq | hqx | hqy
      · exact Or.inl hSq
      · exact Or.inr ⟨x, by simp, hqx⟩
      · exact Or.inr ⟨y, by simp, hqy⟩) hp
  -- Unfold `mAdoptTcRes` on `rawU` so dropping `rawU` preserves BOTH `[x, y]` and `[y, x]`!
  obtain ⟨e1, R1, hme1⟩ := hs.inv_err H1 Δ lps k m1 hm1
  refine ⟨e1, R1, hme1, ?_⟩; dsimp only
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1]
    by_cases hu0 : rawU ≠ 0#64
    · rw [ite_eq_left hu0]
      have hU1 := (hunf hu0).1.2.2 S [] [x, y] hfp hSsubSxy hxyInSxy hhsXY
      have hU2 := (hunf hu0).1.2.2 S [] [y, x] hfp hSsubSxy hyxInSxy hhsYX
      refine extDropHandleH hs ho hext hm1 hfpS1 hLiveXY1 hU1 fun H2 m2 hst2 hm2 hhsXY2 => ?_
      have hhsYX2 : LkHandlesSafe H2 S [y, x] :=
        (hU2 H1 (ho.inv_wf hm1) (ho.inv_noDangling hm1) (LkHeapExt.refl H1)).2
          H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (hXYeqYX H1 ▸ hst2)
      let ⟨e2, R2, hme2⟩ := hs.inv_err H2 Δ lps k m2 hm2
      exact ⟨e2, R2, hme2, hErr e2 H2 m2
        (LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.anti hSxySub1 hst2.1)) hm2 hhsXY2 hhsYX2⟩
    · rw [ite_eq_right hu0]; exact hErr e1 H1 m1 hbr1.1 hm1 hhsXY1 hhsYX1
  · rw [ite_eq_right he1]
    by_cases hu0 : rawU = 0#64
    · rw [ite_eq_left hu0]
      exact extFailH hs hext hm1 fun ec m' hm' => hErr ec H1 m' hbr1.1 hm' hhsXY1 hhsYX1
    · rw [ite_eq_right hu0]
      obtain ⟨hfrU, u', hdu, hEqU⟩ := hunf hu0
      have huLive1 : LkLiveObjAtH H1 rawU := liveExprIn_liveObjAtH hdu.choose_spec.1
      have hhsUXY : LkHandlesSafe H1 S [rawU, x, y] :=
        hfrU.2.2 S [] [x, y] hfp hSsubSxy hxyInSxy hhsXY
      have hhsUYX : LkHandlesSafe H1 S [rawU, y, x] :=
        hfrU.2.2 S [] [y, x] hfp hSsubSxy hyxInSxy hhsYX
      let Sxyu1 : BitVec 64 → Prop := HeapReach H1 (fun p => Sxy p ∨ p = rawU)
      have hfpSxyu1 : LiveFootprint H1 Sxyu1 :=
        liveFootprint_reach (ho.inv_noDangling hm1) fun p hp =>
          hp.elim (hfpSxy1.2 p) (fun h => h ▸ huLive1)
      have hSxy1sub : ∀ p, Sxy p → Sxyu1 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
      have hS1sub : ∀ p, S p → Sxyu1 p := fun _ hp => hSxy1sub _ (hSsubSxy _ hp)
      have hUXYIn : ∀ z ∈ [rawU, x, y], Sxyu1 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact TwoZoneReach.root (Or.inr rfl)
        · exact hSxy1sub _ (TwoZoneReach.root (Or.inr (Or.inl rfl)))
        · exact hSxy1sub _ (TwoZoneReach.root (Or.inr (Or.inr rfl)))
      have hUYXIn : ∀ z ∈ [rawU, y, x], Sxyu1 z := fun z hz =>
        hUXYIn z (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl))
      refine cCall_directH (hWhnfCore hm1 hfpSxyu1 hdu hEqU.refl_r
        fun rawW H2 m2 hbr2 hm2 hwhnf => ?_)
      have hfpS2 : LiveFootprint H2 S := liveFootprint_mono_on hfpS1 (LkHeapLeOn.anti hS1sub hbr2.1)
      have hleSxy12 : LkHeapLeOn Sxy H1 H2 := LkHeapLeOn.anti hSxy1sub hbr2.1
      have hLiveUXY2 : ∀ z ∈ [rawU, x, y], LkLiveObjAtH H2 z := fun z hz =>
        lkLiveObjAtH_mono_on hbr2.1 (hUXYIn z hz) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl; exact huLive1; exact hxLive1; exact hyLive1)
      have hhsUXY2 : LkHandlesSafe H2 S [rawU, x, y] :=
        hbr2.2 S [rawU, x, y] hfpS1 hS1sub hUXYIn hhsUXY
      have hhsUYX2 : LkHandlesSafe H2 S [rawU, y, x] :=
        hbr2.2 S [rawU, y, x] hfpS1 hS1sub hUYXIn hhsUYX
      have hUXYeqUYX : ∀ (H' : LkHeapMap),
          HeapReach H' (fun p => S p ∨ ∃ z ∈ [rawU, x, y], p = z) =
          HeapReach H' (fun p => S p ∨ ∃ z ∈ [rawU, y, x], p = z) := fun H' =>
        heapReach_swap3 H' S rawU x y
      have hDropU_err : ∀ ec H' m', LkHeapLeOn Sxy H2 H' → invH H' Δ lps k m' →
          LkHandlesSafe H' S [rawU, x, y] → LkHandlesSafe H' S [rawU, y, x] →
          cDec Γc rt rawU (fun m'' => onErr ec m'') m' := by
        intro ec H' m' hle' hm' h1 h2
        have hfpS' : LiveFootprint H' S :=
          liveFootprint_mono_on hfpS2 (LkHeapLeOn.anti hSsubSxy hle')
        have hLiveXY' : ∀ z ∈ [x, y], LkLiveObjAtH H' z := fun z hz =>
          lkLiveObjAtH_mono_on hle' (hxyInSxy z hz) (hLiveUXY2 z (List.mem_cons_of_mem _ hz))
        have hSxySub' : ∀ p, Sxy p → HeapReach H' (fun q => S q ∨ ∃ z ∈ [x, y], q = z) p :=
          fun p hp => heapReach_fwd_of_leOn
            (LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.trans hleSxy12 hle'))
            (fun q hq => by
              rcases hq with hSq | hqx | hqy
              · exact Or.inl hSq
              · exact Or.inr ⟨x, by simp, hqx⟩
              · exact Or.inr ⟨y, by simp, hqy⟩) hp
        refine extDropHandleH hs ho hext hm' hfpS' hLiveXY' h1 fun H3 m3 hst3 hm3 hhsXY3 => ?_
        have hhsYX3 : LkHandlesSafe H3 S [y, x] :=
          (h2 H' (ho.inv_wf hm') (ho.inv_noDangling hm') (LkHeapExt.refl H')).2
            H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (hXYeqYX H' ▸ hst3)
        exact hErr ec H3 m3
          (LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.trans hleSxy12
            (LkHeapLeOn.trans hle' (LkHeapLeOn.anti hSxySub' hst3.1)))) hm3 hhsXY3 hhsYX3
      obtain ⟨e2, R2, hme2⟩ := hs.inv_err H2 Δ lps k m2 hm2
      refine ⟨e2, R2, hme2, ?_⟩; dsimp only
      by_cases he2 : e2 ≠ 0#32
      · rw [ite_eq_left he2]
        by_cases hw0 : rawW ≠ 0#64
        · rw [ite_eq_left hw0]
          have hW1 := (hwhnf hw0).1.2.2 S [] [rawU, x, y] hfpS1 hS1sub hUXYIn hhsUXY
          have hW2 := (hwhnf hw0).1.2.2 S [] [rawU, y, x] hfpS1 hS1sub hUYXIn hhsUYX
          have hSxySub2 : ∀ p, Sxy p →
              HeapReach H2 (fun q => S q ∨ ∃ z ∈ [rawU, x, y], q = z) p := fun p hp =>
            heapReach_fwd_of_leOn (LkHeapLeOn.trans hbr1.1 hleSxy12)
              (fun q hq => by
                rcases hq with hSq | hqx | hqy
                · exact Or.inl hSq
                · exact Or.inr ⟨x, by simp, hqx⟩
                · exact Or.inr ⟨y, by simp, hqy⟩) hp
          refine extDropHandleH hs ho hext hm2 hfpS2 hLiveUXY2 hW1 fun H' m' hst' hm' h1' => ?_
          have h2' : LkHandlesSafe H' S [rawU, y, x] :=
            (hW2 H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)).2
              H' (ho.inv_wf hm') (ho.inv_noDangling hm') (hUXYeqUYX H2 ▸ hst')
          let ⟨e3, R3, hme3⟩ := hs.inv_err H' Δ lps k m' hm'
          exact ⟨e3, R3, hme3, hDropU_err e3 H' m' (LkHeapLeOn.anti hSxySub2 hst'.1) hm' h1' h2'⟩
        · rw [ite_eq_right hw0]
          exact hDropU_err e2 H2 m2 (LkHeapLeOn.refl Sxy H2) hm2 hhsUXY2 hhsUYX2
      · rw [ite_eq_right he2]
        by_cases hw0 : rawW = 0#64
        · rw [ite_eq_left hw0]
          exact extFailH hs hext hm2 fun ec m' hm' =>
            hDropU_err ec H2 m' (LkHeapLeOn.refl Sxy H2) hm' hhsUXY2 hhsUYX2
        · rw [ite_eq_right hw0]
          obtain ⟨hfrW, w', hdw, hEqW⟩ := hwhnf hw0
          have hwLive2 : LkLiveObjAtH H2 rawW := liveExprIn_liveObjAtH hdw.choose_spec.1
          have hhsU1 : LkHandlesSafe H2 S [rawU, x, rawW, y] :=
            hfrW.2.2 S [rawU, x] [y] hfpS1 hS1sub hUXYIn hhsUXY
          have hhsU2 : LkHandlesSafe H2 S [rawU, x, y, rawW] :=
            hfrW.2.2 S [rawU, x, y] [] hfpS1 hS1sub
              (by simpa only [List.append_nil] using hUXYIn)
              (by simpa only [List.append_nil] using hhsUXY)
          have hLiveXWY2 : ∀ z ∈ [x, rawW, y], LkLiveObjAtH H2 z := fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hzx | hzw | hzy
            · subst hzx; exact hLiveUXY2 z (by simp)
            · subst hzw; exact hwLive2
            · subst hzy; exact hLiveUXY2 z (by simp)
          let Sw2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ ∃ z ∈ [x, rawW, y], p = z)
          have hSw2Eq : Sw2 = HeapReach H2 (fun p => S p ∨ ∃ z ∈ [x, y, rawW], p = z) :=
            heapReach_swap3 H2 S x rawW y
          refine extDropHandleH hs ho hext hm2 hfpS2 hLiveXWY2 hhsU1
            fun H3 m3 hst3 hm3 hhsXWY3 => ?_
          have hhsXYW3 : LkHandlesSafe H3 S [x, y, rawW] := by
            have h0 := hhsU2 H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)
            exact h0.2 H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (hSw2Eq ▸ hst3)
          have hdw3 : denVOfH env lkenv lps H3 Δ rawW w' :=
            denVOfH_mono_on hst3.1 (heapClosed_reach H2 _)
              (TwoZoneReach.root (Or.inr ⟨rawW, by simp, rfl⟩)) hdw
          have hSxySub : ∀ p, Sxy p → Sw2 p := fun p hp =>
            heapReach_fwd_of_leOn (LkHeapLeOn.trans hbr1.1 hleSxy12)
              (fun q hq => by
                rcases hq with hSq | hqx | hqy
                · exact Or.inl hSq
                · exact Or.inr ⟨x, by simp, hqx⟩
                · exact Or.inr ⟨y, by simp, hqy⟩) hp
          exact hOk rawW H3 m3
            (LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.trans hleSxy12 (LkHeapLeOn.anti hSxySub hst3.1)))
            hm3 hhsXWY3 hhsXYW3 ⟨w', hdw3, .trans hEqU hEqW⟩

private theorem deltaStepQuickH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps a1 b1 a' b' a1' b1' A Ts m Q}
    (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hda1 : denVOfH env lkenv lps H Δ a1 a1') (hdb1 : denVOfH env lkenv lps H Δ b1 b1')
    (hEqA : env.IsDefEq lps.length Δ.toVCtx a' a1' A)
    (hEqB : env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)
    (hhsAB : LkHandlesSafe H S [a1, b1]) (hhsBA : LkHandlesSafe H S [b1, a1])
    (hQuick : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ x y st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [x, y] → LkLiveObjAtH H' y →
      (err = 0#32 → LkHandlesSafe H' S [y, x] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ x' y', denVOfH env lkenv lps H' Δ x x' ∧
          denVOfH env lkenv lps H' Δ y y' ∧
          env.IsDefEq lps.length Δ.toVCtx a' x' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' y' Ts)) →
      Q (x, y, st, err, ()) m') :
    leanTcDeltaStepQuick Γc rt tc a1 b1 Q m := by
  have hwf := hs.inv_ctx_wf H Δ lps k m hm
  let Sab : BitVec 64 → Prop := HeapReach H (fun p => S p ∨ p = a1 ∨ p = b1)
  have hfpSab : LiveFootprint H Sab :=
    liveFootprint_reach (ho.inv_noDangling hm) fun p hp => by
      rcases hp with hSp | rfl | rfl
      · exact hfp.2 p hSp
      · exact liveExprIn_liveObjAtH hda1.choose_spec.1
      · exact liveExprIn_liveObjAtH hdb1.choose_spec.1
  have hSsub : ∀ p, S p → Sab p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have habIn : ∀ z ∈ [a1, b1], Sab z := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hbaIn : ∀ z ∈ [b1, a1], Sab z := fun z hz =>
    habIn z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; exact hz.symm)
  dsimp only [leanTcDeltaStepQuick]
  refine cCall_directH (hQuick hm hfpSab hda1 hdb1 hEqA.refl_r ⟨_, hEqB.refl_r⟩
    fun ok q err H1 m1 hbr1 hm1 hq => ?_)
  have hleS1 : LkHeapLeOn S H H1 := LkHeapLeOn.anti hSsub hbr1.1
  have hhsAB1 : LkHandlesSafe H1 S [a1, b1] := hbr1.2 S [a1, b1] hfp hSsub habIn hhsAB
  have hhsBA1 : LkHandlesSafe H1 S [b1, a1] := hbr1.2 S [b1, a1] hfp hSsub hbaIn hhsBA
  have hda1' : denVOfH env lkenv lps H1 Δ a1 a1' :=
    denVOfH_mono_on hbr1.1 hfpSab.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hda1
  have hdb1' : denVOfH env lkenv lps H1 Δ b1 b1' :=
    denVOfH_mono_on hbr1.1 hfpSab.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdb1
  have hred : ∃ x' y', denVOfH env lkenv lps H1 Δ a1 x' ∧ denVOfH env lkenv lps H1 Δ b1 y' ∧
      env.IsDefEq lps.length Δ.toVCtx a' x' A ∧ env.IsDefEq lps.length Δ.toVCtx b' y' Ts :=
    ⟨a1', b1', hda1', hdb1', hEqA, hEqB⟩
  have hbLive1 : LkLiveObjAtH H1 b1 := liveExprIn_liveObjAtH hdb1'.choose_spec.1
  dsimp only
  cases ok
  · simp only [↓reduceIte]
    exact extDec1NH hs hext 4 hm1 fun m2 hm2 =>
      hQ a1 b1 4#32 err H1 m2 hleS1 hm2 hhsAB1 hbLive1 fun _ =>
        ⟨hhsBA1, fun hc => absurd hc (by decide), hred⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hq1 : q = 1#32
    · rw [ite_eq_left hq1]
      have h1 := hq rfl hq1
      have hB1B := hdm.defeq_cast_expr hwf (.symm hEqB) h1.refl_r
      exact extDec1NH hs hext 4 hm1 fun m2 hm2 =>
        hQ a1 b1 2#32 0#32 H1 m2 hleS1 hm2 hhsAB1 hbLive1 fun _ =>
          ⟨hhsBA1, fun _ => .trans hEqA (.trans h1 hB1B), hred⟩
    · rw [ite_eq_right hq1]
      by_cases hq0 : q = 0#32
      · rw [ite_eq_left hq0]
        exact extDec1NH hs hext 4 hm1 fun m2 hm2 =>
          hQ a1 b1 3#32 0#32 H1 m2 hleS1 hm2 hhsAB1 hbLive1 fun _ =>
            ⟨hhsBA1, fun hc => absurd hc (by decide), hred⟩
      · rw [ite_eq_right hq0]
        exact extDec1NH hs hext 4 hm1 fun m2 hm2 =>
          hQ a1 b1 0#32 0#32 H1 m2 hleS1 hm2 hhsAB1 hbLive1 fun _ =>
            ⟨hhsBA1, fun hc => absurd hc (by decide), hred⟩

private theorem deltaStepEqHintsH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps dt ds a b aE bE a' b' A Ts m Q}
    {ciT ciS : LkConstInfo} {nmT nmS : LkName} {lsT lsS : List LkLevel} {argsT argsS : List LkExpr}
    (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hdAE : LiveExprIn H a aE) (hdBE : LiveExprIn H b bE)
    (htrA : TrExprS env lkenv lps Δ aE a') (htrB : TrExprS env lkenv lps Δ bE b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hdtCi : LiveCInfoIn H dt ciT) (hdsCi : LiveCInfoIn H ds ciS)
    (haEq : aE = argsT.foldl .app (.const nmT lsT))
    (hbEq : bE = argsS.foldl .app (.const nmS lsS))
    (hnmT : ciT.name = nmT) (hnmS : ciS.name = nmS)
    (hQuick : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      SameAppHeadH lps H0 x y →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [a1, b1] → LkLiveObjAtH H' b1 →
      (err = 0#32 → LkHandlesSafe H' S [b1, a1] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOfH env lkenv lps H' Δ a1 a1' ∧
          denVOfH env lkenv lps H' Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcDeltaStepEqHints Γc rt tc st pool dt ds a b Q m := by
  let retD (x y : BitVec 64) (s e : BitVec 32) :=
    cDec1N Γc rt 4 (fun m' => Q (x, y, s, e, ()) m')
  let unfoldBoth (x y : BitVec 64) (m1 : Mem 64) : Prop :=
    mTcUnfoldWhnfCore Γc rt tc x (fun ec => retD x y 4#32 ec) (fun wt =>
      cDec Γc rt x (cDec Γc rt 1#64 (
        mTcUnfoldWhnfCore Γc rt tc y (fun ec => retD wt y 4#32 ec) (fun ws =>
          cDec Γc rt y (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt ws Q)))))) m1
  have hretErr : ∀ H1 ec m1, LkHeapLeOn S H H1 → invH H1 Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      LkHandlesSafe H1 S [a, b] → LkHandlesSafe H1 S [b, a] → retD a b 4#32 ec m1 :=
    fun H1 ec m1 hle1 hm1 hdA1 hdB1 hhs1 hhs2 =>
      extDec1NH hs hext 4 hm1 fun m2 hm2 =>
        hQ a b 4#32 ec H1 m2 hle1 hm2 hhs1 (liveExprIn_liveObjAtH hdB1) fun _ =>
          ⟨hhs2, fun hc => absurd hc (by decide),
            ⟨a', b', ⟨aE, hdA1, htrA⟩, ⟨bE, hdB1, htrB⟩, haT, hbT⟩⟩
  have hunfoldBoth : ∀ H1 m1, LkHeapLeOn S H H1 → invH H1 Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      LkHandlesSafe H1 S [a, b] → LkHandlesSafe H1 S [b, a] → unfoldBoth a b m1 :=
    fun H1 m1 hle1 hm1 hdAE1 hdBE1 hhsAB1 hhsBA1 => by
      dsimp only [unfoldBoth]
      have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp hle1
      refine extUnfoldWhnfCoreH hs ho hext hm1 hfp1 (liveExprIn_liveObjAtH hdBE1)
        hhsAB1 hhsBA1 ⟨aE, hdAE1, htrA⟩ haT hWhnfCore
        (fun ec H' m' hle' hm' hhsAB' hhsBA' =>
          hretErr H' ec m'
            (LkHeapLeOn.trans hle1
              (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'))
            hm'
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdAE1)
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE1)
            hhsAB' hhsBA')
        fun wt H2 m2 hle2 hm2 hhsAWTB hhsABWT ⟨wt', hdwt, hEqWt⟩ => ?_
      have hleS2 : LkHeapLeOn S H1 H2 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle2
      have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp1 hleS2
      have hdBE2 : LiveExprIn H2 b bE :=
        liveExprIn_mono_on hle2 (heapClosed_reach H1 _)
          (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE1
      have hLiveWTB2 : ∀ z ∈ [wt, b], LkLiveObjAtH H2 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact liveExprIn_liveObjAtH hdwt.choose_spec.1
        · exact liveExprIn_liveObjAtH hdBE2
      have hSwbEq : HeapReach H2 (fun p => S p ∨ ∃ z ∈ [wt, b], p = z) =
          HeapReach H2 (fun p => S p ∨ ∃ z ∈ [b, wt], p = z) :=
        heapReach_swap2 H2 S wt b
      refine extDropHandleH hs ho hext hm2 hfp2 hLiveWTB2 hhsAWTB fun H3 m3 hst3 hm3 hhsWTB3 => ?_
      have hhsBWT3 : LkHandlesSafe H3 S [b, wt] := by
        have h0 := hhsABWT H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)
        exact h0.2 H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (hSwbEq ▸ hst3)
      have hleS3 : LkHeapLeOn S H2 H3 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst3.1
      have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp2 hleS3
      have hdwt3 : denVOfH env lkenv lps H3 Δ wt wt' :=
        denVOfH_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨wt, by simp, rfl⟩)) hdwt
      have hdBE3 : LiveExprIn H3 b bE :=
        liveExprIn_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨b, by simp, rfl⟩)) hdBE2
      ecallH hext hs.dec_scalar_ok H3 Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_
      refine extUnfoldWhnfCoreH hs ho hext hm4 hfp3 (liveExprIn_liveObjAtH hdwt3.choose_spec.1)
        hhsBWT3 hhsWTB3 ⟨bE, hdBE3, htrB⟩ hbT hWhnfCore
        (fun ec H' m' hle' hm' hhsBWT' hhsWTB' =>
          have hdb' : LiveExprIn H' b bE :=
            liveExprIn_mono_on hle' (heapClosed_reach H3 _)
              (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdBE3
          have hdwt' : denVOfH env lkenv lps H' Δ wt wt' :=
            denVOfH_mono_on hle' (heapClosed_reach H3 _)
              (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdwt3
          extDec1NH hs hext 4 hm' fun m'' hm'' =>
            hQ wt b 4#32 ec H' m''
              (LkHeapLeOn.trans hle1 (LkHeapLeOn.trans hleS2 (LkHeapLeOn.trans hleS3
                (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'))))
              hm'' hhsWTB' (liveExprIn_liveObjAtH hdb') fun _ =>
                ⟨hhsBWT', fun hc => absurd hc (by decide),
                  ⟨wt', b', hdwt', ⟨bE, hdb', htrB⟩, hEqWt, hbT⟩⟩)
        fun ws H5 m5 hle5 hm5 hhsBWSWT hhsBWTWS ⟨ws', hdws, hEqWs⟩ => ?_
      have hleS5 : LkHeapLeOn S H3 H5 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle5
      have hfp5 : LiveFootprint H5 S := liveFootprint_mono_on hfp3 hleS5
      have hdwt5 : denVOfH env lkenv lps H5 Δ wt wt' :=
        denVOfH_mono_on hle5 (heapClosed_reach H3 _)
          (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdwt3
      have hLiveWTWS5 : ∀ z ∈ [wt, ws], LkLiveObjAtH H5 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact liveExprIn_liveObjAtH hdwt5.choose_spec.1
        · exact liveExprIn_liveObjAtH hdws.choose_spec.1
      have hSwwEq : HeapReach H5 (fun p => S p ∨ ∃ z ∈ [wt, ws], p = z) =
          HeapReach H5 (fun p => S p ∨ ∃ z ∈ [ws, wt], p = z) :=
        heapReach_swap2 H5 S wt ws
      refine extDropHandleH hs ho hext hm5 hfp5 hLiveWTWS5 hhsBWTWS
        fun H6 m6 hst6 hm6 hhsWTWS6 => ?_
      have hhsWSWT6 : LkHandlesSafe H6 S [ws, wt] := by
        have h0 := hhsBWSWT H5 (ho.inv_wf hm5) (ho.inv_noDangling hm5) (LkHeapExt.refl H5)
        exact h0.2 H6 (ho.inv_wf hm6) (ho.inv_noDangling hm6) (hSwwEq ▸ hst6)
      have hleS6 : LkHeapLeOn S H5 H6 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst6.1
      have hfp6 : LiveFootprint H6 S := liveFootprint_mono_on hfp5 hleS6
      have hdwt6 : denVOfH env lkenv lps H6 Δ wt wt' :=
        denVOfH_mono_on hst6.1 (heapClosed_reach H5 _)
          (TwoZoneReach.root (Or.inr ⟨wt, by simp, rfl⟩)) hdwt5
      have hdws6 : denVOfH env lkenv lps H6 Δ ws ws' :=
        denVOfH_mono_on hst6.1 (heapClosed_reach H5 _)
          (TwoZoneReach.root (Or.inr ⟨ws, by simp, rfl⟩)) hdws
      ecallH hext hs.dec_scalar_ok H6 Δ lps k m6 _ hm6 fun _ m7 hm7 => ?_
      exact deltaStepQuickH hdm hs ho hext hm7 hfp6 hdwt6 hdws6 hEqWt hEqWs hhsWTWS6 hhsWSWT6 hQuick
        fun x y stR errR H' m' hle' hm' hhs1 hyL hres =>
          hQ x y stR errR H' m'
            (LkHeapLeOn.trans hle1
              (LkHeapLeOn.trans hleS2 (LkHeapLeOn.trans hleS3
                (LkHeapLeOn.trans hleS5 (LkHeapLeOn.trans hleS6 hle')))))
            hm' hhs1 hyL hres
  have hafterSame : ∀ sameDecl, (sameDecl = true → nmT = nmS) →
      cTag Γc a (fun tag0 m2 =>
        if tag0 ≠ 5#32 then unfoldBoth a b m2
        else cTag Γc b (fun tag1 m3 =>
          if tag1 ≠ 5#32 then unfoldBoth a b m3
          else if sameDecl = false then unfoldBoth a b m3
          else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then unfoldBoth a b m4
              else mTcPsetContains Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                (fun inFail m5 =>
                  if inFail = true then unfoldBoth a b m5
                  else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (a, ()) (fun ft =>
                    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (b, ()) (fun fs =>
                    cGet Γc ft 1#32 (fun lt => cGet Γc fs 1#32 (fun ls =>
                    mTcLevelListEquiv Γc tc lt ls (fun ec => retD a b 4#32 ec) (fun leq m6 =>
                      let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                        if okA = true then retD a b 2#32 0#32 m7
                        else mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                          (unfoldBoth a b) m7
                      if leq = true then
                        cCall Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, a, b, ())
                          (fun (ok, aeq, err, ()) m7 =>
                            if ok = false then retD a b 4#32 err m7 else afterArgs aeq m7) m6
                      else afterArgs false m6))))) m5) m4)) m3) m2) m := by
    intro sameDecl hnmEq
    ecallH hext ho.tag_expr_ok H Δ lps k a aE m _ hm hdAE ?_
    dsimp only
    by_cases ht0 : BitVec.ofNat 32 (lkExprTag aE) ≠ 5#32
    · rw [ite_eq_left ht0]; exact hunfoldBoth H m (LkHeapLeOn.refl S H) hm hdAE hdBE hhsAB hhsBA
    · rw [ite_eq_right ht0]
      ecallH hext ho.tag_expr_ok H Δ lps k b bE m _ hm hdBE ?_
      dsimp only
      by_cases ht1 : BitVec.ofNat 32 (lkExprTag bE) ≠ 5#32
      · rw [ite_eq_left ht1]; exact hunfoldBoth H m (LkHeapLeOn.refl S H) hm hdAE hdBE hhsAB hhsBA
      · rw [ite_eq_right ht1]
        cases sameDecl
        · simp only [↓reduceIte]
          exact hunfoldBoth H m (LkHeapLeOn.refl S H) hm hdAE hdBE hhsAB hhsBA
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hnmSame : nmT = nmS := hnmEq rfl
          ecallH hext ho.cinfoHints_ok H Δ lps k dt ciT m _ hm hdtCi fun h2 ⟨rh2, hrh2⟩ => ?_
          ecallH hext ho.rhIsRegular_ok H Δ lps k h2 rh2 m _ hm hrh2 fun reg => ?_
          dsimp only
          by_cases hreg : reg = 0#32
          · rw [ite_eq_left hreg]
            exact hunfoldBoth H m (LkHeapLeOn.refl S H) hm hdAE hdBE hhsAB hhsBA
          · rw [ite_eq_right hreg]
            refine extPsetContainsFailH hs ho hext hm hdAE hdBE
              (fun ec H1 m1 hext1 hm1 =>
                hretErr H1 ec m1 hext1.1.to_on hm1 (liveExprIn_mono hext1.1 hdAE)
                  (liveExprIn_mono hext1.1 hdBE) (lkHandlesSafe_mono_ext hext1 hhsAB)
                  (lkHandlesSafe_mono_ext hext1 hhsBA))
              fun inFail H1 m1 hext1 hm1 => ?_
            cases inFail
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hdAF : LiveExprIn H1 a (argsT.foldl .app (.const nmT lsT)) :=
                haEq ▸ liveExprIn_mono hext1.1 hdAE
              have hdBF : LiveExprIn H1 b (argsS.foldl .app (.const nmS lsS)) :=
                hbEq ▸ liveExprIn_mono hext1.1 hdBE
              ecallH hext ho.getAppFn_ok H1 Δ lps k a _ m1 _ hm1 hdAF fun ft hft => ?_
              rw [lkExprAppDecomp_foldl_const] at hft
              ecallH hext ho.getAppFn_ok H1 Δ lps k b _ m1 _ hm1 hdBF fun fs hfs => ?_
              rw [lkExprAppDecomp_foldl_const] at hfs
              ecallH hext ho.ctorGet_const1 H1 Δ lps k ft nmT lsT m1 _ hm1 hft fun lt hlt => ?_
              ecallH hext ho.ctorGet_const1 H1 Δ lps k fs nmS lsS m1 _ hm1 hfs fun ls hsl => ?_
              refine extLevelListEquivH hs ho hext hm1 hlt hsl
                (fun ec H2 m2 hext2 hm2 =>
                  let hext12 := LkHeapExt.trans hext1 hext2
                  hretErr H2 ec m2 hext12.1.to_on hm2 (liveExprIn_mono hext12.1 hdAE)
                    (liveExprIn_mono hext12.1 hdBE) (lkHandlesSafe_mono_ext hext12 hhsAB)
                    (lkHandlesSafe_mono_ext hext12 hhsBA))
                fun leq H2 m2 hext2 hm2 hleq => ?_
              have hext12 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext2
              have hdAE2 : LiveExprIn H2 a aE := liveExprIn_mono hext12.1 hdAE
              have hdBE2 : LiveExprIn H2 b bE := liveExprIn_mono hext12.1 hdBE
              have hafterArgsF : ∀ H3 m3, LkHeapExt H H3 → invH H3 Δ lps k m3 →
                  mTcPsetInsert Γc rt tc (st + 184#64) a b (fun ec => retD a b 4#32 ec)
                    (unfoldBoth a b) m3 := fun H3 m3 hext3 hm3 =>
                extPsetInsertFailH hs ho hext hm3 (liveExprIn_mono hext3.1 hdAE)
                  (liveExprIn_mono hext3.1 hdBE)
                  (fun ec H4 m4 hext4 hm4 =>
                    let hext34 := LkHeapExt.trans hext3 hext4
                    hretErr H4 ec m4 hext34.1.to_on hm4 (liveExprIn_mono hext34.1 hdAE)
                      (liveExprIn_mono hext34.1 hdBE) (lkHandlesSafe_mono_ext hext34 hhsAB)
                      (lkHandlesSafe_mono_ext hext34 hhsBA))
                  fun H4 m4 hext4 hm4 =>
                    let hext34 := LkHeapExt.trans hext3 hext4
                    hunfoldBoth H4 m4 hext34.1.to_on hm4 (liveExprIn_mono hext34.1 hdAE)
                      (liveExprIn_mono hext34.1 hdBE) (lkHandlesSafe_mono_ext hext34 hhsAB)
                      (lkHandlesSafe_mono_ext hext34 hhsBA)
              cases leq
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hafterArgsF H2 m2 hext12 hm2
              · simp only [↓reduceIte]
                obtain ⟨us1, hus1⟩ := trExprS_foldl_app_const (haEq ▸ htrA)
                obtain ⟨us2, hus2⟩ := trExprS_foldl_app_const (hbEq ▸ htrB)
                have hsame : SameAppHeadH lps H2 a b :=
                  ⟨nmT, lsT, lsS, argsT, argsS, haEq ▸ hdAE2, hnmSame ▸ (hbEq ▸ hdBE2),
                    us1, us2, hus1, hus2, hleq rfl us1 us2 hus1 hus2⟩
                let Sab2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a ∨ p = b)
                have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp hext12.1.to_on
                have hfpSab2 : LiveFootprint H2 Sab2 :=
                  liveFootprint_reach (ho.inv_noDangling hm2) fun p hp => by
                    rcases hp with hSp | rfl | rfl
                    · exact hfp2.2 p hSp
                    · exact liveExprIn_liveObjAtH hdAE2
                    · exact liveExprIn_liveObjAtH hdBE2
                have hSsub2 : ∀ p, S p → Sab2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
                have habIn2 : ∀ z ∈ [a, b], Sab2 z := fun z hz => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
                  · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
                have hbaIn2 : ∀ z ∈ [b, a], Sab2 z := fun z hz =>
                  habIn2 z (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
                    exact hz.symm)
                refine cCall_directH (hDefEqArgs hm2 hfpSab2 hsame ⟨aE, hdAE2, htrA⟩
                  ⟨bE, hdBE2, htrB⟩ haT ⟨_, hbT⟩ fun ok aeq err H3 m3 hbr3 hm3 haeq => ?_)
                have hleS3 : LkHeapLeOn S H H3 :=
                  LkHeapLeOn.trans hext12.1.to_on (LkHeapLeOn.anti hSsub2 hbr3.1)
                have hhsAB3 : LkHandlesSafe H3 S [a, b] :=
                  hbr3.2 S [a, b] hfp2 hSsub2 habIn2 (lkHandlesSafe_mono_ext hext12 hhsAB)
                have hhsBA3 : LkHandlesSafe H3 S [b, a] :=
                  hbr3.2 S [b, a] hfp2 hSsub2 hbaIn2 (lkHandlesSafe_mono_ext hext12 hhsBA)
                have hdAE3 : LiveExprIn H3 a aE :=
                  liveExprIn_mono_on hbr3.1 hfpSab2.1
                    (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdAE2
                have hdBE3 : LiveExprIn H3 b bE :=
                  liveExprIn_mono_on hbr3.1 hfpSab2.1
                    (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE2
                dsimp only
                cases ok
                · simp only [↓reduceIte]
                  exact hretErr H3 err m3 hleS3 hm3 hdAE3 hdBE3 hhsAB3 hhsBA3
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  cases aeq
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact extPsetInsertFailH hs ho hext hm3 hdAE3 hdBE3
                      (fun ec H4 m4 hext4 hm4 =>
                        hretErr H4 ec m4 (LkHeapLeOn.trans hleS3 hext4.1.to_on) hm4
                          (liveExprIn_mono hext4.1 hdAE3) (liveExprIn_mono hext4.1 hdBE3)
                          (lkHandlesSafe_mono_ext hext4 hhsAB3)
                          (lkHandlesSafe_mono_ext hext4 hhsBA3))
                      fun H4 m4 hext4 hm4 =>
                        hunfoldBoth H4 m4 (LkHeapLeOn.trans hleS3 hext4.1.to_on) hm4
                          (liveExprIn_mono hext4.1 hdAE3) (liveExprIn_mono hext4.1 hdBE3)
                          (lkHandlesSafe_mono_ext hext4 hhsAB3)
                          (lkHandlesSafe_mono_ext hext4 hhsBA3)
                  · simp only [↓reduceIte]
                    exact extDec1NH hs hext 4 hm3 fun m4 hm4 =>
                      hQ a b 2#32 0#32 H3 m4 hleS3 hm4 hhsAB3 (liveExprIn_liveObjAtH hdBE3)
                        fun _ => ⟨hhsBA3, fun _ => haeq rfl rfl,
                          ⟨a', b', ⟨aE, hdAE3, htrA⟩, ⟨bE, hdBE3, htrB⟩, haT, hbT⟩⟩
            · simp only [↓reduceIte]
              exact hunfoldBoth H1 m1 hext1.1.to_on hm1 (liveExprIn_mono hext1.1 hdAE)
                (liveExprIn_mono hext1.1 hdBE) (lkHandlesSafe_mono_ext hext1 hhsAB)
                (lkHandlesSafe_mono_ext hext1 hhsBA)
  dsimp only [leanTcDeltaStepEqHints]
  by_cases hds : dt = ds
  · rw [ite_eq_left hds]
    refine hafterSame true fun _ => ?_
    have hciEq : ciT = ciS := liveCInfoIn_func (ho.inv_wf hm) hdtCi (hds ▸ hdsCi)
    rw [← hnmT, hciEq, hnmS]
  · rw [ite_eq_right hds]
    ecallH hext ho.cinfoName_ok H Δ lps k dt ciT m _ hm hdtCi fun nt hnt => ?_
    ecallH hext ho.cinfoName_ok H Δ lps k ds ciS m _ hm hdsCi fun ns hns => ?_
    refine extNameEqH ho hext hm hnt hns fun neq hneq =>
      hafterSame neq fun ht => by rw [← hnmT, hneq ht, hnmS]

public section

/-- Heap-indexed proof of `const_after_delta_ok` (`LkHeapExt H H'`, zero `lk_dec`). -/
theorem const_after_delta_okH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps pool' tN sN n1 l1 n2 l2 tN' sN' A m} {onErr : BitVec 32 → Mem 64 → Prop}
    {onNoName onNoLvl onEq : Mem 64 → Prop}
    (hm : invH H Δ lps k m) (hdT : LiveExprIn H tN (.const n1 l1))
    (hdS : LiveExprIn H sN (.const n2 l2))
    (htrT : TrExprS env lkenv lps Δ (.const n1 l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const n2 l2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (_hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx sN' Ts)
    (hErr : ∀ ec H' m', LkHeapExt H H' → invH H' Δ lps k m' → onErr ec m')
    (hNoName : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNoName m')
    (hNoLvl : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNoLvl m')
    (hEq : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m3 =>
        if neq = false then onNoName m3
        else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
          mTcLevelListEquiv Γc tc tl sl onErr (fun leq m4 =>
            if leq = true then onEq m4 else onNoLvl m4))) m3))) m := by
  have hwf := hs.inv_ctx_wf H Δ lps k m hm
  ecallH hext ho.ctorGet_const0 H Δ lps k tN n1 l1 m _ hm hdT fun tn htn => ?_
  ecallH hext ho.ctorGet_const0 H Δ lps k sN n2 l2 m _ hm hdS fun sn hsn => ?_
  refine extNameEqH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNoName H m (LkHeapExt.refl H) hm
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hnEq : n1 = n2 := hneq rfl
    subst hnEq
    ecallH hext ho.ctorGet_const1 H Δ lps k tN n1 l1 m _ hm hdT fun tl htl => ?_
    ecallH hext ho.ctorGet_const1 H Δ lps k sN n1 l2 m _ hm hdS fun sl hsl => ?_
    refine extLevelListEquivH hs ho hext hm htl hsl hErr fun leq H' m' hext' hm' hleq => ?_
    cases leq
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNoLvl H' m' hext' hm'
    · simp only [↓reduceIte]
      exact hEq H' m' hext' hm' (const_after_delta_isDefEq hdm hwf htrT htrS htT (hleq rfl))

/-- Heap-indexed proof of `fvar_after_delta_ok` (`LkHeapExt H H'`, zero `lk_dec`). -/
theorem fvar_after_delta_okH {rt pool st tc invH Γext Γc}
    {env : SpecVEnv} {lkenv : LkEnv}
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps pool' tN sN id1 id2 tN' sN' A m} {onNo onEq : Mem 64 → Prop}
    (hm : invH H Δ lps k m) (hdT : LiveExprIn H tN (.fvar id1))
    (hdS : LiveExprIn H sN (.fvar id2))
    (htrT : TrExprS env lkenv lps Δ (.fvar id1) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hNo : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNo m')
    (hEq : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      env.IsDefEq lps.length Δ.toVCtx tN' sN' A → onEq m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 => if neq = true then onEq m4 else onNo m4))) m := by
  ecallH hext ho.ctorGet_fvar0 H Δ lps k tN id1 m _ hm hdT fun tn htn => ?_
  ecallH hext ho.ctorGet_fvar0 H Δ lps k sN id2 m _ hm hdS fun sn hsn => ?_
  refine extNameEqH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNo H m (LkHeapExt.refl H) hm
  · simp only [↓reduceIte]
    have hid : id1 = id2 := hneq rfl
    subst hid
    exact hEq H m (LkHeapExt.refl H) hm (fvar_after_delta_isDefEq htrT htrS htT)

/-- Heap-indexed proof of `proj_match_after_delta_ok` (`LkHeapExt H H'`, zero `lk_dec`). -/
theorem proj_match_after_delta_okH {rt pool st tc invH Γext Γc}
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H k Δ lps pool' tN sN sn1 i1 teE sn2 i2 seE m} {onNo : Mem 64 → Prop}
    {onMatch : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : invH H Δ lps k m) (hdT : LiveExprIn H tN (.proj sn1 i1 teE))
    (hdS : LiveExprIn H sN (.proj sn2 i2 seE))
    (hNo : ∀ H' m', LkHeapExt H H' → invH H' Δ lps k m' → onNo m')
    (hMatch : ∀ te se sn2P ti2P H' m', LkHeapExt H H' → invH H' Δ lps k m' →
      LiveExprIn H' te teE → LiveExprIn H' se seE → LiveNameIn H' sn2P sn1 → LiveNatIn H' ti2P i1 →
      sn1 = sn2 → i1 = i2 → onMatch te se sn2P ti2P m') :
    cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
      mNameEq Γc pool' tn sn (fun neq m4 =>
        if neq = false then onNo m4
        else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
          cCall1 Γc "lk_nat_beq" t3 i64 (pool', ti, si, ()) (fun ib m5 =>
            if ib = 0#64 then onNo m5
            else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
              cGet Γc tN 0#32 (fun sn2P => cGet Γc tN 1#32 (fun ti2P =>
                onMatch te se sn2P ti2P)))) m5))) m4))) m := by
  ecallH hext ho.ctorGet_proj0 H Δ lps k tN sn1 i1 teE m _ hm hdT fun tn htn => ?_
  ecallH hext ho.ctorGet_proj0 H Δ lps k sN sn2 i2 seE m _ hm hdS fun sn hsn => ?_
  refine extNameEqH ho hext hm htn hsn fun neq hneq => ?_
  cases neq
  · simp only [↓reduceIte]; exact hNo H m (LkHeapExt.refl H) hm
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hsnEq : sn1 = sn2 := hneq rfl
    ecallH hext ho.ctorGet_proj1 H Δ lps k tN sn1 i1 teE m _ hm hdT fun ti hti => ?_
    ecallH hext ho.ctorGet_proj1 H Δ lps k sN sn2 i2 seE m _ hm hdS fun si hsi => ?_
    ecallH hext ho.natBeq_ok H Δ lps k pool' ti si i1 i2 m _ hm hti hsi fun ib hib => ?_
    dsimp only
    by_cases hib0 : ib = 0#64
    · rw [ite_eq_left hib0]; exact hNo H m (LkHeapExt.refl H) hm
    · rw [ite_eq_right hib0]
      have hiEq : i1 = i2 := hib hib0
      ecallH hext ho.ctorGet_proj2 H Δ lps k tN sn1 i1 teE m _ hm hdT fun te hte => ?_
      ecallH hext ho.ctorGet_proj2 H Δ lps k sN sn2 i2 seE m _ hm hdS fun se hse => ?_
      ecallH hext ho.ctorGet_proj0 H Δ lps k tN sn1 i1 teE m _ hm hdT fun sn2P hsn2P => ?_
      ecallH hext ho.ctorGet_proj1 H Δ lps k tN sn1 i1 teE m _ hm hdT fun ti2P hti2P => ?_
      exact hMatch te se sn2P ti2P H m (LkHeapExt.refl H) hm hte hse hsn2P hti2P hsnEq hiEq

/-- Heap-indexed proof of `lean__tc_try_unfold_proj_app` advancing `BorrowStepH S H H'`. -/
theorem try_unfold_proj_app_realizesH {env lkenv rt pool st tc invH Γext Γc}
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps e e' A m Q} (hm : invH H Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : denVOfH env lkenv lps H Δ e e') (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnfCore : ∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok hv r err H' m', BorrowStepH S H H' → invH H' Δ lps k m' →
      (ok = true → hv = true → FreshOwnedH H H' S r ∧
        ∃ r', denVOfH env lkenv lps H' Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      Q (ok, hv, r, err, ()) m') :
    leanTcTryUnfoldProjAppSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcTryUnfoldProjAppSpec]
  ecallH hext ho.getAppFn_ok H Δ lps k e eE m _ hm hdE fun f hf => ?_
  ecallH hext ho.tag_expr_ok H Δ lps k f (lkExprAppDecomp eE).1 m _ hm hf ?_
  dsimp only
  by_cases hft : BitVec.ofNat 32 (lkExprTag (lkExprAppDecomp eE).1) ≠ 11#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (borrowStepH_refl S H) hm fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    refine cCall_directH (hWhnfCore hm hfp ⟨eE, hdE, htrE⟩ heT
      fun rawEn H3 m3 hbr3 hm3 hen => ?_)
    have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp hbr3.1
    have hDropBr : ∀ {H' m'}, invH H' Δ lps k m' →
        (rawEn ≠ 0#64 → FreshOwnedH H H3 S rawEn) →
        LkDecStep S rawEn H3 H' → BorrowStepH S H H' := by
      intro H' m' hm' hfr hst
      refine ⟨LkHeapLeOn.trans hbr3.1 hst.1, fun S0 hs0 hfp0 hS0 hhsIn hhs0 => ?_⟩
      by_cases hr0 : rawEn = 0#64
      · subst hr0
        have hhs3 : LkHandlesSafe H3 S0 hs0 := hbr3.2 S0 hs0 hfp0 hS0 hhsIn hhs0
        -- Dropping `0#64`: `¬ HeapReach H3 (· = 0#64) p` for every live `H3 p = some obj`!
        have h0only : ∀ q, HeapReach H3 (fun x => x = 0#64) q → q = 0#64 := fun q hq => by
          induction hq with
          | root hq0 => exact hq0
          | step _ hg ih =>
            subst ih
            rcases hg with ⟨_, _, _, ⟨h0', _⟩, _⟩ | ⟨_, ⟨h0', _⟩, _⟩
            · exact (h0' rfl).elim
            · exact (h0' rfl).elim
        have hext0 : LkHeapExt H3 H' := by
          refine ⟨fun p o _ hpo => ?_, fun p o o' n hpo hpo' hrc => ?_⟩
          · have hnr : ¬ HeapReach H3 (fun q => q = 0#64) p := fun hr =>
              (ho.inv_wf hm3 0#64 o (h0only p hr ▸ hpo)).1 rfl
            exact ⟨o, hst.2.2.1 p o hpo hnr, rfl, rfl, rfl, rfl⟩
          · have hnr : ¬ HeapReach H3 (fun q => q = 0#64) p := fun hr =>
              (ho.inv_wf hm3 0#64 o (h0only p hr ▸ hpo)).1 rfl
            rw [hst.2.2.1 p o hpo hnr] at hpo'; cases hpo'; exact hrc
        exact lkHandlesSafe_mono_ext hext0 hhs3
      · have hfr3 := hfr hr0
        have hhsR : LkHandlesSafe H3 S0 (rawEn :: hs0) :=
          hfr3.2.2 S0 [] hs0 hfp0 hS0 hhsIn hhs0
        have hsub0 : ∀ p, HeapReach H3 (fun q => S0 q ∨ ∃ x ∈ hs0, q = x) p → S p := fun p hp => by
          induction hp with
          | root hq =>
            rcases hq with h | ⟨x, hx, rfl⟩
            · exact hS0 _ h
            · exact hhsIn _ hx
          | step _ hedge ih => exact hfp3.1 _ _ ih hedge
        have h0 := hhsR H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (LkHeapExt.refl H3)
        exact h0.2 H' (ho.inv_wf hm') (ho.inv_noDangling hm')
          ⟨LkHeapLeOn.anti hsub0 hst.1, hst.2.1, hst.2.2⟩
    -- Unfold `mAdoptTcRes` directly on `hfp3` so `hDropBr` preserves `BorrowStepH S H H'`!
    obtain ⟨e1, R1, hme1⟩ := hs.inv_err H3 Δ lps k m3 hm3
    refine ⟨e1, R1, hme1, ?_⟩; dsimp only
    by_cases he : e1 ≠ 0#32
    · rw [ite_eq_left he]
      by_cases hr : rawEn ≠ 0#64
      · rw [ite_eq_left hr]
        ecallH hext hs.dec_drop_ok H3 S Δ lps k rawEn m3 _ hm3 hfp3 (hen hr).1.2.1
          fun _ H4 m4 hst4 hm4 =>
            let ⟨e2, R2, hme2⟩ := hs.inv_err H4 Δ lps k m4 hm4
            ⟨e2, R2, hme2, hQ false false 0#64 e2 H4 m4
              (hDropBr hm4 (fun _ => (hen hr).1) hst4) hm4 fun hc => by cases hc⟩
      · rw [ite_eq_right hr]
        exact hQ false false 0#64 e1 H3 m3 hbr3 hm3 fun hc => by cases hc
    · rw [ite_eq_right he]
      by_cases hr0 : rawEn = 0#64
      · rw [ite_eq_left hr0]
        exact extFailH hs hext hm3 fun ec m4 hm4 =>
          hQ false false 0#64 ec H3 m4 hbr3 hm4 fun hc => by cases hc
      · rw [ite_eq_right hr0]
        obtain ⟨hfr3, en', ⟨enE, hdEn, htrEn⟩, hEqEn⟩ := hen hr0
        have hdE3 : LiveExprIn H3 e eE := liveExprIn_mono_on hbr3.1 hfp.1 hSe hdE
        by_cases hsame : rawEn = e
        · rw [ite_eq_left hsame]
          ecallH hext hs.dec_drop_ok H3 S Δ lps k rawEn m3 _ hm3 hfp3 hfr3.2.1
            fun _ H4 m4 hst4 hm4 =>
              hQ true false 0#64 0#32 H4 m4 (hDropBr hm4 (fun _ => hfr3) hst4) hm4
                fun _ hc => by cases hc
        · rw [ite_eq_right hsame]
          obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm3
          refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
            by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
            by fperm hptrs, ?_⟩
          ecallH hext hs.exprEqv_ok H3 Δ lps k rawEn e enE eE m3 _ hm3
            ⟨cell64 (st + 16#64) envP ⋆ R, by fperm hptrs⟩ hdEn hdE3 fun eqv m4 hm4 => ?_
          dsimp only
          by_cases he2 : eqv = 2#32
          · rw [ite_eq_left he2]
            refine extFailH hs hext hm4 fun ec m5 hm5 => ?_
            ecallH hext hs.dec_drop_ok H3 S Δ lps k rawEn m5 _ hm5 hfp3 hfr3.2.1
              fun _ H6 m6 hst6 hm6 =>
                hQ false false 0#64 ec H6 m6 (hDropBr hm6 (fun _ => hfr3) hst6) hm6
                  fun hc => by cases hc
          · rw [ite_eq_right he2]
            by_cases he0 : eqv = 0#32
            · rw [ite_eq_left he0]
              exact hQ true true rawEn 0#32 H3 m4 hbr3 hm4 fun _ _ =>
                ⟨hfr3, en', ⟨enE, hdEn, htrEn⟩, hEqEn⟩
            · rw [ite_eq_right he0]
              ecallH hext hs.dec_drop_ok H3 S Δ lps k rawEn m4 _ hm4 hfp3 hfr3.2.1
                fun _ H5 m5 hst5 hm5 =>
                  hQ true false 0#64 0#32 H5 m5 (hDropBr hm5 (fun _ => hfr3) hst5) hm5
                    fun _ hc => by cases hc

/-- **Heap-Indexed Strengthened `lazy_delta_reduction_step` Soundness** walking compiled
`leanTcLazyDeltaReductionStepSpec` (`EngineWpDefEq2.lean:582`) directly over live tracked heap
`H : LkHeapMap`! -/
theorem lazy_delta_step_realizes_strongH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps a b a' b' A Ts m Q} (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hda : denVOfH env lkenv lps H Δ a a') (hdb : denVOfH env lkenv lps H Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      SameAppHeadH lps H0 x y →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hUnfProj : ∀ {H0 S0 x x' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [a1, b1] → LkLiveObjAtH H' b1 →
      (err = 0#32 → LkHandlesSafe H' S [b1, a1] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (∃ a1' b1', denVOfH env lkenv lps H' Δ a1 a1' ∧
          denVOfH env lkenv lps H' Δ b1 b1' ∧
          env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
          env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨aE, hdAE, htrA⟩ := hda
  obtain ⟨bE, hdBE, htrB⟩ := hdb
  have hretErr : ∀ H1 ec m1, LkHeapLeOn S H H1 → invH H1 Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      LkHandlesSafe H1 S [a, b] → LkHandlesSafe H1 S [b, a] →
      cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m'') m1 :=
    fun H1 ec m1 hle1 hm1 hdA1 hdB1 hhs1 hhs2 =>
      extDec1NH hs hext 4 hm1 fun m2 hm2 =>
        hQ a b 4#32 ec H1 m2 hle1 hm2 hhs1 (liveExprIn_liveObjAtH hdB1) fun _ =>
          ⟨hhs2, fun hc => absurd hc (by decide),
            ⟨a', b', ⟨aE, hdA1, htrA⟩, ⟨bE, hdB1, htrB⟩, haT, hbT⟩⟩
  have hunfLeft : ∀ H1 m1, LkHeapLeOn S H H1 → invH H1 Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      LkHandlesSafe H1 S [a, b] → LkHandlesSafe H1 S [b, a] →
      mTcUnfoldWhnfCore Γc rt tc a
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun wt => cDec Γc rt a (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt b Q))) m1 :=
    fun H1 m1 hle1 hm1 hdA1 hdB1 hhs1 hhs2 => by
      have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp hle1
      refine extUnfoldWhnfCoreH hs ho hext hm1 hfp1 (liveExprIn_liveObjAtH hdB1)
        hhs1 hhs2 ⟨aE, hdA1, htrA⟩ haT hWhnfCore
        (fun ec H' m' hle' hm' hhsAB' hhsBA' =>
          hretErr H' ec m'
            (LkHeapLeOn.trans hle1
              (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'))
            hm'
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdA1)
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdB1)
            hhsAB' hhsBA')
        fun wt H2 m2 hle2 hm2 hhsAWTB hhsABWT ⟨wt', hdwt, hEqWt⟩ => ?_
      have hleS2 : LkHeapLeOn S H1 H2 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle2
      have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp1 hleS2
      have hdB2 : LiveExprIn H2 b bE :=
        liveExprIn_mono_on hle2 (heapClosed_reach H1 _)
          (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdB1
      have hLiveWTB2 : ∀ z ∈ [wt, b], LkLiveObjAtH H2 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact liveExprIn_liveObjAtH hdwt.choose_spec.1
        · exact liveExprIn_liveObjAtH hdB2
      have hSwbEq : HeapReach H2 (fun p => S p ∨ ∃ z ∈ [wt, b], p = z) =
          HeapReach H2 (fun p => S p ∨ ∃ z ∈ [b, wt], p = z) :=
        heapReach_swap2 H2 S wt b
      refine extDropHandleH hs ho hext hm2 hfp2 hLiveWTB2 hhsAWTB fun H3 m3 hst3 hm3 hhsWTB3 => ?_
      have hhsBWT3 : LkHandlesSafe H3 S [b, wt] := by
        have h0 := hhsABWT H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)
        exact h0.2 H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (hSwbEq ▸ hst3)
      have hleS3 : LkHeapLeOn S H2 H3 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst3.1
      have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp2 hleS3
      have hdwt3 : denVOfH env lkenv lps H3 Δ wt wt' :=
        denVOfH_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨wt, by simp, rfl⟩)) hdwt
      have hdB3 : LiveExprIn H3 b bE :=
        liveExprIn_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨b, by simp, rfl⟩)) hdB2
      ecallH hext hs.dec_scalar_ok H3 Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_
      exact deltaStepQuickH hdm hs ho hext hm4 hfp3 hdwt3 ⟨bE, hdB3, htrB⟩ hEqWt hbT
        hhsWTB3 hhsBWT3 hQuick fun x y stR errR H' m' hle' hm' hhs' hyL hres =>
          hQ x y stR errR H' m'
            (LkHeapLeOn.trans hle1 (LkHeapLeOn.trans hleS2 (LkHeapLeOn.trans hleS3 hle')))
            hm' hhs' hyL hres
  have hunfRight : ∀ H1 m1, LkHeapLeOn S H H1 → invH H1 Δ lps k m1 →
      LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      LkHandlesSafe H1 S [a, b] → LkHandlesSafe H1 S [b, a] →
      mTcUnfoldWhnfCore Γc rt tc b
        (fun ec => cDec1N Γc rt 4 (fun m'' => Q (a, b, 4#32, ec, ()) m''))
        (fun ws => cDec Γc rt b (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc a ws Q))) m1 :=
    fun H1 m1 hle1 hm1 hdA1 hdB1 hhsAB1 hhsBA1 => by
      have hfp1 : LiveFootprint H1 S := liveFootprint_mono_on hfp hle1
      refine extUnfoldWhnfCoreH hs ho hext hm1 hfp1 (liveExprIn_liveObjAtH hdA1)
        hhsBA1 hhsAB1 ⟨bE, hdB1, htrB⟩ hbT hWhnfCore
        (fun ec H' m' hle' hm' hhsBA' hhsAB' =>
          hretErr H' ec m'
            (LkHeapLeOn.trans hle1
              (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'))
            hm'
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdA1)
            (liveExprIn_mono_on hle' (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdB1)
            hhsAB' hhsBA')
        fun ws H2 m2 hle2 hm2 hhsBWSA hhsBAWS ⟨ws', hdws, hEqWs⟩ => ?_
      have hleS2 : LkHeapLeOn S H1 H2 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle2
      have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp1 hleS2
      have hdA2 : LiveExprIn H2 a aE :=
        liveExprIn_mono_on hle2 (heapClosed_reach H1 _)
          (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdA1
      have hLiveAWS2 : ∀ z ∈ [a, ws], LkLiveObjAtH H2 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact liveExprIn_liveObjAtH hdA2
        · exact liveExprIn_liveObjAtH hdws.choose_spec.1
      have hSawEq : HeapReach H2 (fun p => S p ∨ ∃ z ∈ [a, ws], p = z) =
          HeapReach H2 (fun p => S p ∨ ∃ z ∈ [ws, a], p = z) :=
        heapReach_swap2 H2 S a ws
      refine extDropHandleH hs ho hext hm2 hfp2 hLiveAWS2 hhsBAWS fun H3 m3 hst3 hm3 hhsAWS3 => ?_
      have hhsWSA3 : LkHandlesSafe H3 S [ws, a] := by
        have h0 := hhsBWSA H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)
        exact h0.2 H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (hSawEq ▸ hst3)
      have hleS3 : LkHeapLeOn S H2 H3 :=
        LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst3.1
      have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp2 hleS3
      have hdA3 : LiveExprIn H3 a aE :=
        liveExprIn_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨a, by simp, rfl⟩)) hdA2
      have hdws3 : denVOfH env lkenv lps H3 Δ ws ws' :=
        denVOfH_mono_on hst3.1 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨ws, by simp, rfl⟩)) hdws
      ecallH hext hs.dec_scalar_ok H3 Δ lps k m3 _ hm3 fun _ m4 hm4 => ?_
      exact deltaStepQuickH hdm hs ho hext hm4 hfp3 ⟨aE, hdA3, htrA⟩ hdws3 haT hEqWs
        hhsAWS3 hhsWSA3 hQuick fun x y stR errR H' m' hle' hm' hhs' hyL hres =>
          hQ x y stR errR H' m'
            (LkHeapLeOn.trans hle1 (LkHeapLeOn.trans hleS2 (LkHeapLeOn.trans hleS3 hle')))
            hm' hhs' hyL hres
  dsimp only [leanTcLazyDeltaReductionStepSpec, mTcStPool, mRd64]
  obtain ⟨envP, R, hptrs⟩ := ho.inv_ptrs hm
  refine ⟨st, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, pool, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆ R,
    by fperm hptrs, ?_⟩
  ecallH hext ho.isDelta_ok H Δ lps k a aE m _ hm hdAE fun dt H1 m1 hext1 hm1 hdt => ?_
  have hdBE1 : LiveExprIn H1 b bE := liveExprIn_mono hext1.1 hdBE
  ecallH hext ho.isDelta_ok H1 Δ lps k b bE m1 _ hm1 hdBE1 fun ds H2 m2 hext2 hm2 hds => ?_
  have hext12 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext2
  have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp hext12.1.to_on
  have hdAE2 : LiveExprIn H2 a aE := liveExprIn_mono hext12.1 hdAE
  have hdBE2 : LiveExprIn H2 b bE := liveExprIn_mono hext2.1 hdBE1
  have hhsAB2 : LkHandlesSafe H2 S [a, b] := lkHandlesSafe_mono_ext hext12 hhsAB
  have hhsBA2 : LkHandlesSafe H2 S [b, a] := lkHandlesSafe_mono_ext hext12 hhsBA
  dsimp only
  by_cases h00 : dt = 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h00]
    exact extDec1NH hs hext 4 hm2 fun m3 hm3 =>
      hQ a b 1#32 0#32 H2 m3 hext12.1.to_on hm3 hhsAB2 (liveExprIn_liveObjAtH hdBE2) fun _ =>
        ⟨hhsBA2, fun hc => absurd hc (by decide),
          ⟨a', b', ⟨aE, hdAE2, htrA⟩, ⟨bE, hdBE2, htrB⟩, haT, hbT⟩⟩
  · rw [ite_eq_right h00]
    let Sab2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a ∨ p = b)
    have hfpSab2 : LiveFootprint H2 Sab2 :=
      liveFootprint_reach (ho.inv_noDangling hm2) fun p hp => by
        rcases hp with hSp | rfl | rfl
        · exact hfp2.2 p hSp
        · exact liveExprIn_liveObjAtH hdAE2
        · exact liveExprIn_liveObjAtH hdBE2
    have hSsub2 : ∀ p, S p → Sab2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have habIn2 : ∀ z ∈ [a, b], Sab2 z := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
      · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
    have hbaIn2 : ∀ z ∈ [b, a], Sab2 z := fun z hz =>
      habIn2 z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; exact hz.symm)
    by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
    · rw [ite_eq_left h10]
      refine cCall_directH (hUnfProj hm2 hfpSab2 ⟨bE, hdBE2, htrB⟩ hbT
        fun ok hv sn err H3 m3 hbr3 hm3 hsn => ?_)
      have hleS3 : LkHeapLeOn S H2 H3 := LkHeapLeOn.anti hSsub2 hbr3.1
      have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp2 hleS3
      have hdAE3 : LiveExprIn H3 a aE :=
        liveExprIn_mono_on hbr3.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdAE2
      have hdBE3 : LiveExprIn H3 b bE :=
        liveExprIn_mono_on hbr3.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE2
      have hhsAB3 : LkHandlesSafe H3 S [a, b] := hbr3.2 S [a, b] hfp2 hSsub2 habIn2 hhsAB2
      have hhsBA3 : LkHandlesSafe H3 S [b, a] := hbr3.2 S [b, a] hfp2 hSsub2 hbaIn2 hhsBA2
      dsimp only; cases ok
      · simp only [↓reduceIte]
        exact hretErr H3 err m3 (LkHeapLeOn.trans hext12.1.to_on hleS3) hm3 hdAE3 hdBE3
          hhsAB3 hhsBA3
      · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hunfLeft H3 m3 (LkHeapLeOn.trans hext12.1.to_on hleS3) hm3 hdAE3 hdBE3
            hhsAB3 hhsBA3
        · simp only [↓reduceIte]
          obtain ⟨hfrSn, sn', hdsn, hEqSn⟩ := hsn rfl rfl
          have hhsBASn : LkHandlesSafe H3 S [b, a, sn] :=
            hfrSn.2.2 S [b, a] [] hfp2 hSsub2 (by simpa only [List.append_nil] using hbaIn2)
              (by simpa only [List.append_nil] using hhsBA2)
          have hhsBSnA : LkHandlesSafe H3 S [b, sn, a] :=
            hfrSn.2.2 S [b] [a] hfp2 hSsub2 hbaIn2 hhsBA2
          have hLiveASn3 : ∀ z ∈ [a, sn], LkLiveObjAtH H3 z := fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact liveExprIn_liveObjAtH hdAE3
            · exact liveExprIn_liveObjAtH hdsn.choose_spec.1
          have hSasEq : HeapReach H3 (fun p => S p ∨ ∃ z ∈ [a, sn], p = z) =
              HeapReach H3 (fun p => S p ∨ ∃ z ∈ [sn, a], p = z) :=
            heapReach_swap2 H3 S a sn
          refine extDropHandleH hs ho hext hm3 hfp3 hLiveASn3 hhsBASn
            fun H4 m4 hst4 hm4 hhsASn4 => ?_
          have hhsSnA4 : LkHandlesSafe H4 S [sn, a] := by
            have h0 := hhsBSnA H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (LkHeapExt.refl H3)
            exact h0.2 H4 (ho.inv_wf hm4) (ho.inv_noDangling hm4) (hSasEq ▸ hst4)
          have hleS4 : LkHeapLeOn S H3 H4 :=
            LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1
          have hfp4 : LiveFootprint H4 S := liveFootprint_mono_on hfp3 hleS4
          have hdAE4 : LiveExprIn H4 a aE :=
            liveExprIn_mono_on hst4.1 (heapClosed_reach H3 _)
              (TwoZoneReach.root (Or.inr ⟨a, by simp, rfl⟩)) hdAE3
          have hdsn4 : denVOfH env lkenv lps H4 Δ sn sn' :=
            denVOfH_mono_on hst4.1 (heapClosed_reach H3 _)
              (TwoZoneReach.root (Or.inr ⟨sn, by simp, rfl⟩)) hdsn
          ecallH hext hs.dec_scalar_ok H4 Δ lps k m4 _ hm4 fun _ m5 hm5 => ?_
          exact deltaStepQuickH hdm hs ho hext hm5 hfp4 ⟨aE, hdAE4, htrA⟩ hdsn4 haT hEqSn
            hhsASn4 hhsSnA4 hQuick fun x y stR errR H' m' hle' hm' hhs' hyL hres =>
              hQ x y stR errR H' m'
                (LkHeapLeOn.trans hext12.1.to_on
                  (LkHeapLeOn.trans hleS3 (LkHeapLeOn.trans hleS4 hle')))
                hm' hhs' hyL hres
    · rw [ite_eq_right h10]
      by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
      · rw [ite_eq_left h01]
        refine cCall_directH (hUnfProj hm2 hfpSab2 ⟨aE, hdAE2, htrA⟩ haT
          fun ok hv tn err H3 m3 hbr3 hm3 htn => ?_)
        have hleS3 : LkHeapLeOn S H2 H3 := LkHeapLeOn.anti hSsub2 hbr3.1
        have hfp3 : LiveFootprint H3 S := liveFootprint_mono_on hfp2 hleS3
        have hdAE3 : LiveExprIn H3 a aE :=
          liveExprIn_mono_on hbr3.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdAE2
        have hdBE3 : LiveExprIn H3 b bE :=
          liveExprIn_mono_on hbr3.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdBE2
        have hhsAB3 : LkHandlesSafe H3 S [a, b] := hbr3.2 S [a, b] hfp2 hSsub2 habIn2 hhsAB2
        have hhsBA3 : LkHandlesSafe H3 S [b, a] := hbr3.2 S [b, a] hfp2 hSsub2 hbaIn2 hhsBA2
        dsimp only; cases ok
        · simp only [↓reduceIte]
          exact hretErr H3 err m3 (LkHeapLeOn.trans hext12.1.to_on hleS3) hm3 hdAE3 hdBE3
            hhsAB3 hhsBA3
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hunfRight H3 m3 (LkHeapLeOn.trans hext12.1.to_on hleS3) hm3 hdAE3 hdBE3
              hhsAB3 hhsBA3
          · simp only [↓reduceIte]
            obtain ⟨hfrTn, tn', hdtn, hEqTn⟩ := htn rfl rfl
            have hhsATnB : LkHandlesSafe H3 S [a, tn, b] :=
              hfrTn.2.2 S [a] [b] hfp2 hSsub2 habIn2 hhsAB2
            have hhsABTn : LkHandlesSafe H3 S [a, b, tn] :=
              hfrTn.2.2 S [a, b] [] hfp2 hSsub2 (by simpa only [List.append_nil] using habIn2)
                (by simpa only [List.append_nil] using hhsAB2)
            have hLiveTnB3 : ∀ z ∈ [tn, b], LkLiveObjAtH H3 z := fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl
              · exact liveExprIn_liveObjAtH hdtn.choose_spec.1
              · exact liveExprIn_liveObjAtH hdBE3
            have hStbEq : HeapReach H3 (fun p => S p ∨ ∃ z ∈ [tn, b], p = z) =
                HeapReach H3 (fun p => S p ∨ ∃ z ∈ [b, tn], p = z) :=
              heapReach_swap2 H3 S tn b
            refine extDropHandleH hs ho hext hm3 hfp3 hLiveTnB3 hhsATnB
              fun H4 m4 hst4 hm4 hhsTnB4 => ?_
            have hhsBTn4 : LkHandlesSafe H4 S [b, tn] := by
              have h0 := hhsABTn H3 (ho.inv_wf hm3) (ho.inv_noDangling hm3) (LkHeapExt.refl H3)
              exact h0.2 H4 (ho.inv_wf hm4) (ho.inv_noDangling hm4) (hStbEq ▸ hst4)
            have hleS4 : LkHeapLeOn S H3 H4 :=
              LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1
            have hfp4 : LiveFootprint H4 S := liveFootprint_mono_on hfp3 hleS4
            have hdtn4 : denVOfH env lkenv lps H4 Δ tn tn' :=
              denVOfH_mono_on hst4.1 (heapClosed_reach H3 _)
                (TwoZoneReach.root (Or.inr ⟨tn, by simp, rfl⟩)) hdtn
            have hdBE4 : LiveExprIn H4 b bE :=
              liveExprIn_mono_on hst4.1 (heapClosed_reach H3 _)
                (TwoZoneReach.root (Or.inr ⟨b, by simp, rfl⟩)) hdBE3
            ecallH hext hs.dec_scalar_ok H4 Δ lps k m4 _ hm4 fun _ m5 hm5 => ?_
            exact deltaStepQuickH hdm hs ho hext hm5 hfp4 hdtn4 ⟨bE, hdBE4, htrB⟩ hEqTn hbT
              hhsTnB4 hhsBTn4 hQuick fun x y stR errR H' m' hle' hm' hhs' hyL hres =>
                hQ x y stR errR H' m'
                  (LkHeapLeOn.trans hext12.1.to_on
                    (LkHeapLeOn.trans hleS3 (LkHeapLeOn.trans hleS4 hle')))
                  hm' hhs' hyL hres
      · rw [ite_eq_right h01]
        have hdtNe : dt ≠ 0#64 := fun hz => h01 ⟨hz, fun hs0 => h00 ⟨hz, hs0⟩⟩
        have hdsNe : ds ≠ 0#64 := fun hz => h10 ⟨hdtNe, hz⟩
        obtain ⟨ciT, nmT, lsT, argsT, hdtCi1, haEq, hnmT⟩ := hdt hdtNe
        obtain ⟨ciS, nmS, lsS, argsS, hdsCi2, hbEq, hnmS⟩ := hds hdsNe
        have hdtCi2 : LiveCInfoIn H2 dt ciT := liveCInfoIn_mono hext2.1 hdtCi1
        ecallH hext ho.cinfoHints_ok H2 Δ lps k dt ciT m2 _ hm2 hdtCi2 fun ht ⟨rhT, hrhT⟩ => ?_
        ecallH hext ho.cinfoHints_ok H2 Δ lps k ds ciS m2 _ hm2 hdsCi2 fun hsH ⟨rhS, hrhS⟩ => ?_
        ecallH hext ho.rhCompare_ok H2 Δ lps k ht hsH rhT rhS m2 _ hm2 hrhT hrhS fun cmp => ?_
        dsimp only
        by_cases hc0 : cmp = 0#32
        · rw [ite_eq_left hc0]
          exact hunfLeft H2 m2 hext12.1.to_on hm2 hdAE2 hdBE2 hhsAB2 hhsBA2
        · rw [ite_eq_right hc0]
          by_cases hc2 : cmp = 2#32
          · rw [ite_eq_left hc2]
            exact hunfRight H2 m2 hext12.1.to_on hm2 hdAE2 hdBE2 hhsAB2 hhsBA2
          · rw [ite_eq_right hc2]
            exact deltaStepEqHintsH hdm hs ho hext hm2 hfp2 hdAE2 hdBE2 htrA htrB haT hbT
              hhsAB2 hhsBA2 hdtCi2 hdsCi2 haEq hbEq hnmT hnmS hQuick hWhnfCore hDefEqArgs
              fun a1 b1 stR errR H' m' hle' hm' hhs' hbL' hres =>
                hQ a1 b1 stR errR H' m' (LkHeapLeOn.trans hext12.1.to_on hle') hm' hhs' hbL' hres

/-- Heap-indexed `lazy_delta_step_realizes` corollary of `lazy_delta_step_realizes_strongH`. -/
theorem lazy_delta_step_realizesH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps a b a' b' A Ts m Q} (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hda : denVOfH env lkenv lps H Δ a a') (hdb : denVOfH env lkenv lps H Δ b b')
    (haT : env.HasType lps.length Δ.toVCtx a' A) (hbT : env.HasType lps.length Δ.toVCtx b' Ts)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQuick : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → r = 1#32 → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCore : ∀ {H0 S0 x x' T cr' cp' m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf_core" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqArgs : ∀ {H0 S0 x y x' y' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      SameAppHeadH lps H0 x y →
      denVOfH env lkenv lps H0 Δ x x' → denVOfH env lkenv lps H0 Δ y y' →
      env.HasType lps.length Δ.toVCtx x' T → (∃ Ty, env.HasType lps.length Δ.toVCtx y' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx x' y' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, x, y, ()) m' Q' (fun _ _ _ _ => False))
    (hUnfProj : ∀ {H0 S0 x x' T m' Q'}, invH H0 Δ lps k m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k m'' →
        (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx x' r' T) →
        Q' (ok, hv, r, err, ()) m'') →
      Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ a1 b1 st err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      LkHandlesSafe H' S [a1, b1] → LkLiveObjAtH H' b1 →
      (err = 0#32 → LkHandlesSafe H' S [b1, a1] ∧
        (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' A) ∧
        (st ≠ 2#32 → st ≠ 3#32 →
          ∃ a1' b1', denVOfH env lkenv lps H' Δ a1 a1' ∧
            denVOfH env lkenv lps H' Δ b1 b1' ∧
            env.IsDefEq lps.length Δ.toVCtx a' a1' A ∧
            env.IsDefEq lps.length Δ.toVCtx b' b1' Ts)) →
      Q (a1, b1, st, err, ()) m') :
    leanTcLazyDeltaReductionStepSpec Γc (rt, tc, a, b, ()) m Q (fun _ _ _ _ => False) :=
  lazy_delta_step_realizes_strongH hdm hs ho hext hm hfp hda hdb haT hbT hhsAB hhsBA
    hQuick hWhnfCore hDefEqArgs hUnfProj fun a1 b1 st err H' m' hle' hm' hhs1 hbL1 h =>
      hQ a1 b1 st err H' m' hle' hm' hhs1 hbL1 fun h0 =>
        let ⟨hba, h2, hred⟩ := h h0; ⟨hba, h2, fun _ _ => hred⟩

end

private theorem lazyDeltaProjLoopH_aux {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {kOut Δ lps sn idx snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A Ts Q}
    {S : BitVec 64 → Prop} (hSsn : S sn) (hSidx : S idx)
    (htrPT : TrProj env lkenv lps.length Δ.toVCtx snN idxN te' teTy tN' tProjTy)
    (htrPS : TrProj env lkenv lps.length Δ.toVCtx snN idxN se' seTy sN' sProjTy)
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hStep : ∀ {H0 S0 k' a b a' b' T1 T2 m' Q'}, k' ≤ kOut → invH H0 Δ lps k' m' →
      LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      LkHandlesSafe H0 S0 [a, b] → LkHandlesSafe H0 S0 [b, a] →
      (∀ a1 b1 st err H1 m'', LkHeapLeOn S0 H0 H1 → invH H1 Δ lps k' m'' →
        LkHandlesSafe H1 S0 [a1, b1] → LkLiveObjAtH H1 b1 →
        (err = 0#32 → LkHandlesSafe H1 S0 [b1, a1] ∧
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 →
            ∃ a1' b1', denVOfH env lkenv lps H1 Δ a1 a1' ∧
              denVOfH env lkenv lps H1 Δ b1 b1' ∧
              env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
              env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False))
    (hReduceProj : ∀ {H0 S0 k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'},
      k' ≤ kOut → invH H0 Δ lps k' m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ c c' → LiveNameIn H0 sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx proj' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqCore : ∀ {H0 S0 k' a b a' b' T m' Q'}, k' ≤ kOut → invH H0 Δ lps k' m' →
      LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (k : Nat) (hk : k ≤ kOut) (H : LkHeapMap) (a b : BitVec 64) (a' b' : VExpr) (m : Mem 64)
    (hm : invH H Δ lps k m) (hfp : LiveFootprint H S)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (hda : denVOfH env lkenv lps H Δ a a') (hdb : denVOfH env lkenv lps H Δ b b')
    (hdeqA : env.IsDefEq lps.length Δ.toVCtx te' a' teTy)
    (hdeqB : env.IsDefEq lps.length Δ.toVCtx se' b' seTy)
    (hhsAB : LkHandlesSafe H S [a, b]) (hhsBA : LkHandlesSafe H S [b, a])
    (hQ : ∀ ok eq err H' m', LkHeapLeOn S H H' → invH H' Δ lps kOut m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    leanTcLazyDeltaProjLoop Γc rt tc sn idx Q (k + 1) a b m := by
  have hwf := hs.inv_ctx_wf H Δ lps k m hm
  dsimp only [leanTcLazyDeltaProjLoop]
  obtain ⟨flV, Rfl, hmfl, hfle, hupd⟩ := hs.inv_fuel H Δ lps k m hm
  refine ⟨flV, Rfl, hmfl, ?_⟩
  by_cases hfl0 : flV = 0#64
  · rw [ite_eq_left hfl0]
    refine extFailH hs hext hm fun ec m1 hm1 => ?_
    refine extDropHandleH hs ho hext hm1 hfp (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact liveExprIn_liveObjAtH hdb.choose_spec.1)
      hhsAB fun H2 m2 hst2 hm2 hhsB2 => ?_
    have hleS2 : LkHeapLeOn S H H2 :=
      LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst2.1
    refine extDropHandleH hs ho hext hm2 (liveFootprint_mono_on hfp hleS2)
      (fun _ h => absurd h List.not_mem_nil) hhsB2 fun H3 m3 hst3 hm3 _ =>
        hQ false false ec H3 m3
          (LkHeapLeOn.trans hleS2
            (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst3.1))
          (hs.inv_mono hk hm3) fun hc => by cases hc
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflpos : 0 < flV.toNat := by
      have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    cases k with
    | zero => omega
    | succ k' =>
      have hk'le : k' ≤ kOut := by omega
      have hm1' : invH H Δ lps k' m1 := hs.inv_mono (by omega) (hupd hfl0 m1 hm1)
      refine cCall_directH (hStep hk'le hm1' hfp hda hdb hdeqA.refl_r hdeqB.refl_r hhsAB hhsBA
        fun a1 b1 st err H2 m2 hle2 hm2 hhsA1B1 hbLive2 hstep => ?_)
      have hfp2 : LiveFootprint H2 S := liveFootprint_mono_on hfp hle2
      have hdecPair : ∀ Hx mx res, LkHeapLeOn S H2 Hx → invH Hx Δ lps k' mx →
          LkHandlesSafe Hx S [a1, b1] → LkLiveObjAtH Hx b1 →
          (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
          cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1 (fun m'' => Q res m''))) mx := by
        rintro Hx mx ⟨ok, eq, errR, ⟨⟩⟩ hlex hmx hhsx hbLive hres
        have hfpx : LiveFootprint Hx S := liveFootprint_mono_on hfp2 hlex
        refine extDec1NH hs hext 2 hmx fun m3 hm3 => ?_
        refine extDropHandleH hs ho hext hm3 hfpx (fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact hbLive)
          hhsx fun H4 m4 hst4 hm4 hhsB4 => ?_
        have hleS4 : LkHeapLeOn S Hx H4 :=
          LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst4.1
        refine extDropHandleH hs ho hext hm4 (liveFootprint_mono_on hfpx hleS4)
          (fun _ h => absurd h List.not_mem_nil) hhsB4 fun H5 m5 hst5 hm5 _ =>
            hQ ok eq errR H5 m5
              (LkHeapLeOn.trans hle2 (LkHeapLeOn.trans hlex (LkHeapLeOn.trans hleS4
                (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst5.1))))
              (hs.inv_mono hk'le hm5) hres
      refine extDec1NH hs hext 4 hm2 fun m3 hm3 => ?_
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hdecPair H2 m3 (false, false, err, ()) (LkHeapLeOn.refl S H2) hm3 hhsA1B1 hbLive2
          fun hc => by cases hc
      · rw [ite_eq_right herr]
        obtain ⟨hhsB1A1, hEq2, hRed⟩ := hstep (Decidable.of_not_not herr)
        by_cases hs2 : st = 2#32
        · rw [ite_eq_left hs2]
          have hAB := hEq2 hs2
          have hBSe := hdm.defeq_cast_expr hwf (.symm hdeqB) hAB.refl_r
          have hTeSe : env.IsDefEq lps.length Δ.toVCtx te' se' teTy :=
            .trans hdeqA (.trans hAB hBSe)
          have hbLive2 : LkLiveObjAtH H2 b1 :=
            lkDecDropSafe_liveObjAt
              (hhsB1A1 H2 (ho.inv_wf hm2) (ho.inv_noDangling hm2) (LkHeapExt.refl H2)).1
          exact hdecPair H2 m3 (true, true, 0#32, ()) (LkHeapLeOn.refl S H2) hm3 hhsA1B1 hbLive2
            fun _ _ => hdm.proj_congr hwf htrPT htrPS hTeSe htT
        · rw [ite_eq_right hs2]
          obtain ⟨a1', b1', hda1, hdb1, hdaEq, hdbEq⟩ := hRed hs2
          have haLive2 : LkLiveObjAtH H2 a1 := liveExprIn_liveObjAtH hda1.choose_spec.1
          have hbLive2 : LkLiveObjAtH H2 b1 := liveExprIn_liveObjAtH hdb1.choose_spec.1
          have hdeqA1 : env.IsDefEq lps.length Δ.toVCtx te' a1' teTy := .trans hdeqA hdaEq
          have hdeqB1 : env.IsDefEq lps.length Δ.toVCtx se' b1' seTy := .trans hdeqB hdbEq
          have hsn2 : LiveNameIn H2 sn snN := liveNameIn_mono_on hle2 hfp.1 hSsn hsn
          have hidx2 : LiveNatIn H2 idx idxN := liveNatIn_mono_on hle2 hSidx hidx
          by_cases h13 : st = 1#32 ∨ st = 3#32
          · rw [ite_eq_left h13]
            have hfb : ∀ Hx mx, LkHeapLeOn S H2 Hx → invH Hx Δ lps k' mx →
                denVOfH env lkenv lps Hx Δ a1 a1' → denVOfH env lkenv lps Hx Δ b1 b1' →
                LkHandlesSafe Hx S [a1, b1] →
                cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a1, b1, ())
                  (fun res => cDec1N Γc rt 2 (cDec Γc rt a1 (cDec Γc rt b1
                    (fun m'' => Q res m'')))) mx := fun Hx mx hlex hmx hdax hdbx hhsx => by
              have hfpx : LiveFootprint Hx S := liveFootprint_mono_on hfp2 hlex
              let Sx : BitVec 64 → Prop := HeapReach Hx (fun p => S p ∨ p = a1 ∨ p = b1)
              have hfpSx : LiveFootprint Hx Sx :=
                liveFootprint_reach (ho.inv_noDangling hmx) fun p hp => by
                  rcases hp with hSp | rfl | rfl
                  · exact hfpx.2 p hSp
                  · exact liveExprIn_liveObjAtH hdax.choose_spec.1
                  · exact liveExprIn_liveObjAtH hdbx.choose_spec.1
              have hSsubx : ∀ p, S p → Sx p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have habInx : ∀ z ∈ [a1, b1], Sx z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
                · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
              refine cCall_directH (hDefEqCore hk'le hmx hfpSx hdax hdbx hdeqA1.refl_r
                ⟨_, hdeqB1.refl_r⟩ fun ok eq errD H5 m5 hbr5 hm5 hdeqD => ?_)
              have hle5 : LkHeapLeOn S Hx H5 := LkHeapLeOn.anti hSsubx hbr5.1
              have hhs5 : LkHandlesSafe H5 S [a1, b1] := hbr5.2 S [a1, b1] hfpx hSsubx habInx hhsx
              have hbLive5 : LkLiveObjAtH H5 b1 :=
                lkLiveObjAtH_mono_on hbr5.1 (TwoZoneReach.root (Or.inr (Or.inr rfl)))
                  (liveExprIn_liveObjAtH hdbx.choose_spec.1)
              exact hdecPair H5 m5 (ok, eq, errD, ()) (LkHeapLeOn.trans hlex hle5) hm5 hhs5 hbLive5
                fun hok heq => by
                  have hA1B1 := hdeqD hok heq
                  have hB1Se := hdm.defeq_cast_expr hwf (.symm hdeqB1) hA1B1.refl_r
                  exact hdm.proj_congr hwf htrPT htrPS (.trans hdeqA1 (.trans hA1B1 hB1Se)) htT
            ecallH hext hs.toProjIdx_ok H2 Δ lps k' idx idxN m3 _ hm3 hidx2
              fun idxV m4 hm4 hidxV => ?_
            dsimp only
            by_cases hff : idxV = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hff]
              exact hfb H2 m4 (LkHeapLeOn.refl S H2) hm4 hda1 hdb1 hhsA1B1
            · rw [ite_eq_right hff]
              have hidxEq : idxV.toNat = idxN := hidxV hff
              let Sab2 : BitVec 64 → Prop := HeapReach H2 (fun p => S p ∨ p = a1 ∨ p = b1)
              have hfpSab2 : LiveFootprint H2 Sab2 :=
                liveFootprint_reach (ho.inv_noDangling hm4) fun p hp => by
                  rcases hp with hSp | rfl | rfl
                  · exact hfp2.2 p hSp
                  · exact haLive2
                  · exact hbLive2
              have hSsub2 : ∀ p, S p → Sab2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have habIn2 : ∀ z ∈ [a1, b1], Sab2 z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
                · exact TwoZoneReach.root (Or.inr (Or.inr rfl))
              refine cCall_directH (hReduceProj hk'le hm4 hfpSab2 hda1 hsn2 hidxEq hdeqA1 htrPT htT
                fun rawPt H5 m5 hbr5 hm5 hpt => ?_)
              have hleS5 : LkHeapLeOn S H2 H5 := LkHeapLeOn.anti hSsub2 hbr5.1
              have hfp5 : LiveFootprint H5 S := liveFootprint_mono_on hfp2 hleS5
              have hda15 : denVOfH env lkenv lps H5 Δ a1 a1' :=
                denVOfH_mono_on hbr5.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hda1
              have hdb15 : denVOfH env lkenv lps H5 Δ b1 b1' :=
                denVOfH_mono_on hbr5.1 hfpSab2.1 (TwoZoneReach.root (Or.inr (Or.inr rfl))) hdb1
              have hsn5 : LiveNameIn H5 sn snN := liveNameIn_mono_on hleS5 hfp2.1 hSsn hsn2
              have hhsAB5 : LkHandlesSafe H5 S [a1, b1] :=
                hbr5.2 S [a1, b1] hfp2 hSsub2 habIn2 hhsA1B1
              have hLiveAB5 : ∀ z ∈ [a1, b1], LkLiveObjAtH H5 z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact liveExprIn_liveObjAtH hda15.choose_spec.1
                · exact liveExprIn_liveObjAtH hdb15.choose_spec.1
              refine extAdoptTcOptResH hs ho hext hm5 hfp5 hLiveAB5 hhsAB5
                (fun hpt0 => (hpt hpt0).1.2.2 S [] [a1, b1] hfp2 hSsub2 habIn2 hhsA1B1)
                (fun ec H' m' hle' hm' hhs' =>
                  hdecPair H' m' (false, false, ec, ())
                    (LkHeapLeOn.trans hleS5
                      (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'))
                    hm' hhs'
                    (lkLiveObjAtH_mono_on hle' (TwoZoneReach.root (Or.inr ⟨b1, by simp, rfl⟩))
                      (liveExprIn_liveObjAtH hdb15.choose_spec.1))
                    fun hc => by cases hc)
                (hfb H5 m5 hleS5 hm5 hda15 hdb15 hhsAB5)
                fun hpt0 => ?_
              obtain ⟨hfrPt, pt', hdpt, hEqPt⟩ := hpt hpt0
              have hptLive5 : LkLiveObjAtH H5 rawPt := liveExprIn_liveObjAtH hdpt.choose_spec.1
              have hhsPtAB5 : LkHandlesSafe H5 S [rawPt, a1, b1] :=
                hfrPt.2.2 S [] [a1, b1] hfp2 hSsub2 habIn2 hhsA1B1
              let Spt5 : BitVec 64 → Prop :=
                HeapReach H5 (fun p => S p ∨ p = rawPt ∨ p = a1 ∨ p = b1)
              have hfpSpt5 : LiveFootprint H5 Spt5 :=
                liveFootprint_reach (ho.inv_noDangling hm5) fun p hp => by
                  rcases hp with hSp | rfl | rfl | rfl
                  · exact hfp5.2 p hSp
                  · exact hptLive5
                  · exact liveExprIn_liveObjAtH hda15.choose_spec.1
                  · exact liveExprIn_liveObjAtH hdb15.choose_spec.1
              have hSsub5 : ∀ p, S p → Spt5 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have hPtABIn5 : ∀ z ∈ [rawPt, a1, b1], Spt5 z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
                · exact TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))
                · exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr rfl)))
              refine cCall_directH (hReduceProj hk'le hm5 hfpSpt5 hdb15 hsn5 hidxEq hdeqB1 htrPS hsT
                fun rawPs H6 m6 hbr6 hm6 hps => ?_)
              have hleS6 : LkHeapLeOn S H5 H6 := LkHeapLeOn.anti hSsub5 hbr6.1
              have hfp6 : LiveFootprint H6 S := liveFootprint_mono_on hfp5 hleS6
              have hdpt6 : denVOfH env lkenv lps H6 Δ rawPt pt' :=
                denVOfH_mono_on hbr6.1 hfpSpt5.1 (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdpt
              have hda16 : denVOfH env lkenv lps H6 Δ a1 a1' :=
                denVOfH_mono_on hbr6.1 hfpSpt5.1
                  (TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))) hda15
              have hdb16 : denVOfH env lkenv lps H6 Δ b1 b1' :=
                denVOfH_mono_on hbr6.1 hfpSpt5.1
                  (TwoZoneReach.root (Or.inr (Or.inr (Or.inr rfl)))) hdb15
              have hhsPtAB6 : LkHandlesSafe H6 S [rawPt, a1, b1] :=
                hbr6.2 S [rawPt, a1, b1] hfp5 hSsub5 hPtABIn5 hhsPtAB5
              have hLivePtAB6 : ∀ z ∈ [rawPt, a1, b1], LkLiveObjAtH H6 z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact liveExprIn_liveObjAtH hdpt6.choose_spec.1
                · exact liveExprIn_liveObjAtH hda16.choose_spec.1
                · exact liveExprIn_liveObjAtH hdb16.choose_spec.1
              refine extAdoptTcOptResH hs ho hext hm6 hfp6 hLivePtAB6 hhsPtAB6
                (fun hps0 => (hps hps0).1.2.2 S [] [rawPt, a1, b1] hfp5 hSsub5 hPtABIn5 hhsPtAB5)
                (fun ec H' m' hle' hm' hhsPtAB' => by
                  have hleS6' : LkHeapLeOn S H6 H' :=
                    LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hle'
                  have hfp' : LiveFootprint H' S := liveFootprint_mono_on hfp6 hleS6'
                  have hLiveAB' : ∀ z ∈ [a1, b1], LkLiveObjAtH H' z := fun z hz =>
                    lkLiveObjAtH_mono_on hle'
                      (TwoZoneReach.root (Or.inr ⟨z, List.mem_cons_of_mem _ hz, rfl⟩))
                      (hLivePtAB6 z (List.mem_cons_of_mem _ hz))
                  refine extDropHandleH hs ho hext hm' hfp' hLiveAB' hhsPtAB'
                    fun H7 m7 hst7 hm7 hhsAB7 =>
                      hdecPair H7 m7 (false, false, ec, ())
                        (LkHeapLeOn.trans hleS5 (LkHeapLeOn.trans hleS6 (LkHeapLeOn.trans hleS6'
                          (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst7.1))))
                        hm7 hhsAB7
                        (lkLiveObjAtH_mono_on hst7.1 (TwoZoneReach.root (Or.inr ⟨b1, by simp, rfl⟩))
                          (hLiveAB' b1 (by simp)))
                        fun hc => by cases hc)
                (by
                  have hLiveAB6 : ∀ z ∈ [a1, b1], LkLiveObjAtH H6 z := fun z hz =>
                    hLivePtAB6 z (List.mem_cons_of_mem _ hz)
                  refine extDropHandleH hs ho hext hm6 hfp6 hLiveAB6 hhsPtAB6
                    fun H7 m7 hst7 hm7 hhsAB7 =>
                      hfb H7 m7
                        (LkHeapLeOn.trans hleS5 (LkHeapLeOn.trans hleS6
                          (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst7.1)))
                        hm7
                        (denVOfH_mono_on hst7.1 (heapClosed_reach H6 _)
                          (TwoZoneReach.root (Or.inr ⟨a1, by simp, rfl⟩)) hda16)
                        (denVOfH_mono_on hst7.1 (heapClosed_reach H6 _)
                          (TwoZoneReach.root (Or.inr ⟨b1, by simp, rfl⟩)) hdb16)
                        hhsAB7)
                fun hps0 => ?_
              obtain ⟨hfrPs, ps', hdps, hEqPs⟩ := hps hps0
              have hhsPsPtAB6 : LkHandlesSafe H6 S [rawPs, rawPt, a1, b1] :=
                hfrPs.2.2 S [] [rawPt, a1, b1] hfp5 hSsub5 hPtABIn5 hhsPtAB5
              let Sps6 : BitVec 64 → Prop :=
                HeapReach H6 (fun p => S p ∨ p = rawPs ∨ p = rawPt ∨ p = a1 ∨ p = b1)
              have hfpSps6 : LiveFootprint H6 Sps6 :=
                liveFootprint_reach (ho.inv_noDangling hm6) fun p hp => by
                  rcases hp with hSp | rfl | rfl | rfl | rfl
                  · exact hfp6.2 p hSp
                  · exact liveExprIn_liveObjAtH hdps.choose_spec.1
                  · exact liveExprIn_liveObjAtH hdpt6.choose_spec.1
                  · exact liveExprIn_liveObjAtH hda16.choose_spec.1
                  · exact liveExprIn_liveObjAtH hdb16.choose_spec.1
              have hSsub6 : ∀ p, S p → Sps6 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
              have hPsPtABIn6 : ∀ z ∈ [rawPs, rawPt, a1, b1], Sps6 z := fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact TwoZoneReach.root (Or.inr (Or.inl rfl))
                · exact TwoZoneReach.root (Or.inr (Or.inr (Or.inl rfl)))
                · exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact TwoZoneReach.root (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              refine cCall_directH (hDefEqCore hk'le hm6 hfpSps6 hdpt6 hdps hEqPt.refl_r
                ⟨_, hEqPs.refl_r⟩ fun ok eq errD H7 m7 hbr7 hm7 hptps => ?_)
              have hleS7 : LkHeapLeOn S H6 H7 := LkHeapLeOn.anti hSsub6 hbr7.1
              have hfp7 : LiveFootprint H7 S := liveFootprint_mono_on hfp6 hleS7
              have hhsPsPtAB7 : LkHandlesSafe H7 S [rawPs, rawPt, a1, b1] :=
                hbr7.2 S [rawPs, rawPt, a1, b1] hfp6 hSsub6 hPsPtABIn6 hhsPsPtAB6
              have hLivePtAB7 : ∀ z ∈ [rawPt, a1, b1], LkLiveObjAtH H7 z := fun z hz =>
                lkLiveObjAtH_mono_on hbr7.1 (hPsPtABIn6 z (List.mem_cons_of_mem _ hz))
                  (hLivePtAB6 z hz)
              refine extDropHandleH hs ho hext hm7 hfp7 hLivePtAB7 hhsPsPtAB7
                fun H8 m8 hst8 hm8 hhsPtAB8 => ?_
              have hleS8 : LkHeapLeOn S H7 H8 :=
                LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst8.1
              have hfp8 : LiveFootprint H8 S := liveFootprint_mono_on hfp7 hleS8
              have hLiveAB8 : ∀ z ∈ [a1, b1], LkLiveObjAtH H8 z := fun z hz =>
                lkLiveObjAtH_mono_on hst8.1
                  (TwoZoneReach.root (Or.inr ⟨z, List.mem_cons_of_mem _ hz, rfl⟩))
                  (hLivePtAB7 z (List.mem_cons_of_mem _ hz))
              refine extDropHandleH hs ho hext hm8 hfp8 hLiveAB8 hhsPtAB8
                fun H9 m9 hst9 hm9 hhsAB9 =>
                  hdecPair H9 m9 (ok, eq, errD, ())
                    (LkHeapLeOn.trans hleS5 (LkHeapLeOn.trans hleS6 (LkHeapLeOn.trans hleS7
                      (LkHeapLeOn.trans hleS8
                        (LkHeapLeOn.anti (fun _ hp => TwoZoneReach.root (Or.inl hp)) hst9.1)))))
                    hm9 hhsAB9
                    (lkLiveObjAtH_mono_on hst9.1 (TwoZoneReach.root (Or.inr ⟨b1, by simp, rfl⟩))
                      (hLiveAB8 b1 (by simp)))
                    fun hok heq => by
                      have hPtPs := hptps hok heq
                      have hPsS := hdm.defeq_cast_expr hwf (.symm hEqPs) hPtPs.refl_r
                      exact .trans hEqPt (.trans hPtPs hPsS)
          · rw [ite_eq_right h13]
            exact extDec1NH hs hext 2 hm3 fun m4 hm4 =>
              lazyDeltaProjLoopH_aux hdm hs ho hext hSsn hSidx htrPT htrPS htT hsT
                hStep hReduceProj hDefEqCore k' hk'le H2 a1 b1 a1' b1' m4 hm4 hfp2 hsn2 hidx2
                hda1 hdb1 hdeqA1 hdeqB1 hhsA1B1 hhsB1A1 fun ok eq errR H' m' hle' hm' hres =>
                  hQ ok eq errR H' m' (LkHeapLeOn.trans hle2 hle') hm' hres
termination_by k

public section

/-- **Heap-Indexed Fuel-Induction Proof of `lean__tc_lazy_delta_proj_reduction`** walking
compiled `leanTcLazyDeltaProjReductionSpec` + `leanTcLazyDeltaProjLoop`, with exact
`st ≠ 2#32 →` polarity on `hStep` and automatic `LkHandlesSafe H2 S [te, se]` / `[se, te]`
discharged directly from `cInc te; cInc se`! -/
theorem lazy_delta_proj_realizes_strongH {env lkenv rt pool st tc invH Γext Γc}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) (hext : ExtSub Γext Γc)
    {H S k Δ lps te se sn idx snN idxN teE seE tN' sN' A Ts m Q}
    (hm : invH H Δ lps k m) (hfp : LiveFootprint H S) (hSsn : S sn) (hSidx : S idx)
    (hdte : LiveExprIn H te teE) (hdse : LiveExprIn H se seE)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN)
    (htrT : TrExprS env lkenv lps Δ (.proj snN idxN teE) tN')
    (htrS : TrExprS env lkenv lps Δ (.proj snN idxN seE) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hsT : env.HasType lps.length Δ.toVCtx sN' Ts)
    (hStep : ∀ {H0 S0 k' a b a' b' T1 T2 m' Q'}, k' ≤ k → invH H0 Δ lps k' m' →
      LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T1 → env.HasType lps.length Δ.toVCtx b' T2 →
      LkHandlesSafe H0 S0 [a, b] → LkHandlesSafe H0 S0 [b, a] →
      (∀ a1 b1 st err H1 m'', LkHeapLeOn S0 H0 H1 → invH H1 Δ lps k' m'' →
        LkHandlesSafe H1 S0 [a1, b1] → LkLiveObjAtH H1 b1 →
        (err = 0#32 → LkHandlesSafe H1 S0 [b1, a1] ∧
          (st = 2#32 → env.IsDefEq lps.length Δ.toVCtx a' b' T1) ∧
          (st ≠ 2#32 →
            ∃ a1' b1', denVOfH env lkenv lps H1 Δ a1 a1' ∧
              denVOfH env lkenv lps H1 Δ b1 b1' ∧
              env.IsDefEq lps.length Δ.toVCtx a' a1' T1 ∧
              env.IsDefEq lps.length Δ.toVCtx b' b1' T2)) →
        Q' (a1, b1, st, err, ()) m'') →
      Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ()) m' Q'
        (fun _ _ _ _ => False))
    (hReduceProj : ∀ {H0 S0 k' c sn0 idx0 snN0 idxN0 inner' innerTy c' proj' projTy T m' Q'},
      k' ≤ k → invH H0 Δ lps k' m' → LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ c c' → LiveNameIn H0 sn0 snN0 → idx0.toNat = idxN0 →
      env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
      TrProj env lkenv lps.length Δ.toVCtx snN0 idxN0 inner' innerTy proj' projTy →
      env.HasType lps.length Δ.toVCtx proj' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfH env lkenv lps H1 Δ r r' ∧ env.IsDefEq lps.length Δ.toVCtx proj' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_proj_core" t4 t1 (tc, c, sn0, idx0, ()) m' Q' (fun _ _ _ _ => False))
    (hDefEqCore : ∀ {H0 S0 k' a b a' b' T m' Q'}, k' ≤ k → invH H0 Δ lps k' m' →
      LiveFootprint H0 S0 →
      denVOfH env lkenv lps H0 Δ a a' → denVOfH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ty, env.HasType lps.length Δ.toVCtx b' Ty) →
      (∀ ok eq err H1 m'', BorrowStepH S0 H0 H1 → invH H1 Δ lps k' m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', LkHeapLeOn S H H' → invH H' Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tN' sN' A) →
      Q (ok, eq, err, ()) m') :
    leanTcLazyDeltaProjReductionSpec Γc (rt, tc, te, se, sn, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  cases htrT with
  | proj htrTe hteTy htrPT =>
    cases htrS with
    | proj htrSe hseTy htrPS =>
      obtain ⟨objTe, hTe0⟩ := liveExprIn_heap_some hdte
      obtain ⟨objSe, hSe0⟩ := liveExprIn_heap_some hdse
      dsimp only [leanTcLazyDeltaProjReductionSpec]
      ecallH hext hs.inc_ok H Δ lps k te m _ hm (Or.inr (Or.inr ⟨objTe, hTe0⟩))
        fun H1 m1 hext1 hinc1 hm1 => ?_
      obtain ⟨objTe1, hTe1, hgt1Te1, _⟩ := hinc1 objTe hTe0
      obtain ⟨objSe1, hSe1, _⟩ := hext1.1 se objSe trivial hSe0
      ecallH hext hs.inc_ok H1 Δ lps k se m1 _ hm1 (Or.inr (Or.inr ⟨objSe1, hSe1⟩))
        fun H2 m2 hext2 hinc2 hm2 => ?_
      have hext12 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext2
      obtain ⟨objSe2, hSe2, hgt1Se2, hgt2Se2⟩ := hinc2 objSe1 hSe1
      obtain ⟨objTe2, hTe2, _⟩ := hext2.1 te objTe1 trivial hTe1
      have hgt1Te2 : lkRcGt 1 objTe2.hdr.rc := hext2.2 te objTe1 objTe2 1 hTe1 hTe2 hgt1Te1
      have hgt2Eq : te = se → ∃ obj, H2 te = some obj ∧ lkRcGt 2 obj.hdr.rc := fun heq => by
        subst heq; rw [hTe1] at hSe1; cases hSe1; exact ⟨objSe2, hSe2, hgt2Se2 hgt1Te1⟩
      have hhsTS : LkHandlesSafe H2 S [te, se] :=
        lkHandlesSafe_of_inc2 ⟨objTe2, hTe2, hgt1Te2⟩ ⟨objSe2, hSe2, hgt1Se2⟩ hgt2Eq
      have hhsST : LkHandlesSafe H2 S [se, te] :=
        lkHandlesSafe_of_inc2 ⟨objSe2, hSe2, hgt1Se2⟩ ⟨objTe2, hTe2, hgt1Te2⟩
          (fun heq => by rw [heq]; exact hgt2Eq heq.symm)
      exact ⟨k + 1, lazyDeltaProjLoopH_aux hdm hs ho hext hSsn hSidx htrPT htrPS htT hsT
        hStep hReduceProj hDefEqCore k (Nat.le_refl k) H2 te se _ _ m2 hm2
        (liveFootprint_mono_on hfp hext12.1.to_on)
        (liveNameIn_mono hext12.1 hsn) (liveNatIn_mono hext12.1 hidx)
        ⟨teE, liveExprIn_mono hext12.1 hdte, htrTe⟩
        ⟨seE, liveExprIn_mono hext12.1 hdse, htrSe⟩ hteTy hseTy hhsTS hhsST
        fun ok eq err H' m' hle' hm' hres =>
          hQ ok eq err H' m' (LkHeapLeOn.trans hext12.1.to_on hle') hm' hres⟩

/-- Master heap-indexed constructor of `TcLowerDefEqDeltaPartH` from `(TcDeltaCicMeta,
TcLowerCicDeltaOpsH, TcDeltaLowerOpsH)`. -/
theorem tcLowerDefEqDeltaPartH_of_lower {env lkenv rt pool st tc invH Γext}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsH rt pool st tc invH Γext) :
    TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext where
  const_after_delta_ok := fun hext => const_after_delta_okH hdm hs ho hext
  fvar_after_delta_ok := fun hext => fvar_after_delta_okH ho hext
  proj_match_after_delta_ok := fun hext => proj_match_after_delta_okH ho hext
  try_unfold_proj_app_realizes := fun hext => try_unfold_proj_app_realizesH hs ho hext
  lazy_delta_step_realizes_strong := fun hext => lazy_delta_step_realizes_strongH hdm hs ho hext
  lazy_delta_step_realizes := fun hext => lazy_delta_step_realizesH hdm hs ho hext
  lazy_delta_proj_realizes_strong := fun hext => lazy_delta_proj_realizes_strongH hdm hs ho hext

/-- **Heap-Indexed Concrete `LkLiveHeapInv` Construction of `TcLowerDefEqDeltaPartH`**:
discharges all 6 second-half contracts over tracked live heap `H : LkHeapMap` directly from
`TcLiveHeapBackedH` + `TcLiveDeltaExternsH` + `TcLowerCicDeltaOpsH`! -/
theorem tcLowerDefEqDeltaPartH_of_liveHeap {env lkenv rt pool st tc invH SLevEqv SFind Γext}
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (hb : TcLiveHeapBackedH rt pool st tc invH)
    (he : TcLiveDeltaExternsH rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext :=
  tcLowerDefEqDeltaPartH_of_lower hdm hs (tcDeltaLowerOpsH_of_liveHeap hb he)

/-- **Direct `LkConcreteHeapDen` / `LkLiveHeapInvCore` Heap-Indexed Specialization**:
discharges `TcLowerDefEqDeltaPartH` directly from `SingleFile/UnivHeapDen.lean`'s
`(lkConcreteHeapDen rt).heapCore H` (`LkLiveHeapInvCore rt H`) with ZERO static pre-heap `H0`! -/
theorem tcLowerDefEqDeltaPartH_of_concreteHeapCore
    {env lkenv rt pool st tc invH SLevEqv SFind Γext}
    (hinv : ∀ {H Δ lps k m}, invH H Δ lps k m →
      LkHeapMpzWf H ∧ LkHeapLevelSizeWf H ∧ LkHeapNoDanglingH H ∧
      ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
        ((lkConcreteHeapDen rt).heapCore H ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆ R) m)
    (hdm : TcDeltaCicMeta env lkenv)
    (hs : TcLowerCicDeltaOpsH env lkenv rt pool st tc invH Γext)
    (he : TcLiveDeltaExternsH rt pool st tc invH SLevEqv SFind Γext) :
    TcLowerDefEqDeltaPartH env lkenv rt tc invH Γext :=
  tcLowerDefEqDeltaPartH_of_liveHeap hdm hs (tcLiveHeapBackedH_of_concreteHeapCore hinv) he

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 TcLowerCicDeltaOpsH
#assert_std3 TcLowerDefEqDeltaPartH
#assert_std3 const_after_delta_okH
#assert_std3 fvar_after_delta_okH
#assert_std3 proj_match_after_delta_okH
#assert_std3 try_unfold_proj_app_realizesH
#assert_std3 lazy_delta_step_realizes_strongH
#assert_std3 lazy_delta_step_realizesH
#assert_std3 lazy_delta_proj_realizes_strongH
#assert_std3 tcLowerDefEqDeltaPartH_of_lower
#assert_std3 tcLowerDefEqDeltaPartH_of_liveHeap
#assert_std3 tcLowerDefEqDeltaPartH_of_concreteHeapCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWp2
