/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified `LkTwoZoneInv` TypeChecker Invariant & Heap Ops (`SingleFile/UnivTcCicRuntimeWpCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) core infrastructure for
`SingleFile/UnivTcCicRuntimeWp`:

1. **Concrete Layout, Root Coverage, & Unified `lkUnivTcZoneInv`**:
   - `LkLiveObjAt`, `LkDecNonFreeAt`, `LkHeapNoDangling`, `LkHeapTcWf`.
   - `lkTcFieldsMem` (exact `120` B `LkTypeChecker`) and `lkTcStateHdrMem` (exact `24` B
     `LkTcState` header).
   - Exact stored-pointer root coverage `LkEnvSlotsCov` (`lkEnvLiveMem` hash-table slots only, so
     unrelated fresh temporaries sharing a `Name` like `` `Nat `` can be freed!), `LkTcRootsCov`
     (`tc.lctx.head` + `tc.lparams`), and composable `LkUnivTcCfg.stTailCov` + `stTail_mono_on`
     (allowing `SF-2a2` to store heap-backed `LkExprMap`/`LkExprPairSet` cache roots in `stTail`).
   - Unified `lkUnivTcZoneInv` (single `LkTwoZoneInv`-backed invariant for ALL structural `inv_*`
     fields AND ALL `Runtime`/`Core` externs) with `lkUnivTcZoneInv_mono_on` /
     `lkUnivTcZoneInv_mono`.
2. **`LkTwoZoneInv` Operational Primitives & Unified OOM-Freeing `LkDecOomSafeOn`**:
   - `lkTwoZoneInv_unpack`, `lkTwoZoneInv_pack_same`, `lkTwoZoneInv_inc_step`,
     `lkTwoZoneInv_dec_nonfree_step`, `lkTwoZoneInv_alloc_obj`, `lkUnivTcZoneInv_split_multiHeap`,
     `lkUnivTcZoneInv_objs_mem`, `lkUnivTcZoneInv_repack`.
   - `LkDecOomSafeOn` + `lkDecOomSafeOn_of_nonfree` + `lkDecOomSafeOn_fresh_1child` +
     `lkUnivTcZoneInv_dec_oom_step`: supports BOTH non-freeing (`rc ≠ 1`) AND freeing (`rc = 1`,
     e.g. fresh `lk_level_mk_succ` stolen into `lk_expr_mk_sort` at
     `TypeChecker/Infer.lean:268,529`).
3. **Direct `LkTwoZoneInv` World Witness for `lk_level_is_equivalent`**:
   - `lkTwoZoneExpWorld` (`LkBaseWorld` + `lkTwoZoneExpLevelWorldOps` + `lkTwoZoneExp_normLtOk` +
     `lkTwoZoneExp_canonOps`) instantiated directly on `LkZoneImmortalFull` (`LkTwoZoneInv`),
     connecting `"lk_level_is_equivalent"` (`lkLevelIsEquivalentSpec438`) directly to
     `lkUnivTcZoneInv`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicRuntimeWpCore leaked arch imports: {arch.toList}"

public section

/-! ## 1. Live-Object Predicates, Concrete Layout, Root Coverage, & Unified `lkUnivTcZoneInv` -/

/-- Pointer `p` is null, a tagged scalar, or a live object in tracked heap `H`. -/
@[expose] def LkLiveObjAt (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Pointer `p` is safely decrementable in-place without freeing (`0`, tagged scalar, or live
object in `H` with `lkRcIsLastRef o.hdr.rc = false`). -/
@[expose] def LkDecNonFreeAt (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o ∧ lkRcIsLastRef o.hdr.rc = false

theorem lkLiveObjAt_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') {p : BitVec 64} (hS : S p) (h : LkLiveObjAt H p) :
    LkLiveObjAt H' p := by
  rcases h with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hm p o hS ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

theorem lkLiveObjAt_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    (h : LkLiveObjAt H p) : LkLiveObjAt H' p :=
  lkLiveObjAt_mono_on (S := fun _ => True) hm.to_on trivial h

private theorem liveCtor_heap_some_c {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases hc with ⟨hne, hns, ⟨o, ho, ht, hoth, hp⟩ | ⟨_, hpers, _⟩⟩
  · exact ⟨hne, hns, o, ho, ht, hoth, hp⟩
  · cases hpers

theorem liveStrIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LkLiveObjAt H p := by
  rcases h with ⟨_, _, _, ⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hpers

theorem liveNatIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) : LkLiveObjAt H p := by
  rcases h with hden | hpers
  · rcases hden with ⟨_, hp⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩
    · rw [hp]; exact Or.inr (Or.inl (by
        unfold isTaggedScalar lkBox
        have h1 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero => simp
          | succ j =>
            have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
            simp [BitVec.getLsbD_and, hj]
        rw [h1]; rfl))
    · exact Or.inr (Or.inr ⟨o, ho⟩)
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

theorem liveNameIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAt H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLpsIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LkLiveObjAt H p := by
  cases lps with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLevelIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAt H p := by
  cases u with
  | zero => rw [h]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩)
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLitIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitIn H p l) : LkLiveObjAt H p := by
  cases l with
  | natVal _ | strVal _ =>
    rcases h with ⟨_, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveExprIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAt H p :=
  Or.inr (Or.inr (liveExprIn_heap_some h).2.2)

theorem liveCInfoIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LkLiveObjAt H p := by
  cases ci <;> (
    obtain ⟨_, hc, _⟩ := h
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
    exact Or.inr (Or.inr ⟨o, ho⟩))

theorem liveVLCtxChainIn_liveObjAt {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {H : LkHeapMap} {p : BitVec 64} {Δ : VLCtx} (h : LiveVLCtxChainIn env lkenv lps H p Δ) :
    LkLiveObjAt H p := by
  rcases Δ with ⟨xs⟩
  cases xs with
  | nil => simp only [LiveVLCtxChainIn] at h; rw [h]; exact Or.inr (Or.inl (by decide))
  | cons hd _ =>
    rcases hd with ⟨_, b⟩
    cases b with
    | vlam _ =>
      simp only [LiveVLCtxChainIn] at h
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩
      obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc; exact Or.inr (Or.inr ⟨o, ho⟩)
    | vlet _ _ =>
      simp only [LiveVLCtxChainIn] at h
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
      obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc; exact Or.inr (Or.inr ⟨o, ho⟩)

theorem lkLiveObjAt_ne_of_fresh {H : LkHeapMap} {p q : BitVec 64}
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hq : LkLiveObjAt H q) : q ≠ p := by
  intro heq; subst heq
  rcases hq with h0 | hsc | ⟨o, ho⟩
  · exact hp0 h0
  · rw [hns] at hsc; cases hsc
  · rw [hfresh] at ho; cases ho

theorem lkRcIsLastRef_lkIncRcN1 (hdr : LeanObjHdr) (hrc0 : hdr.rc ≠ 0#32) :
    lkRcIsLastRef (lkIncRcN hdr 1).rc = false := by
  have hne : hdr.rc.toNat ≠ 0 := fun hz => hrc0 (BitVec.eq_of_toNat_eq hz)
  have hlt32 := hdr.rc.isLt
  have mk : ∀ r : BitVec 32, r.toNat ≠ 1 → r.toNat ≠ 4294967295 → lkRcIsLastRef r = false := by
    intro r h1 h2
    unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun hc => h1 (congrArg BitVec.toNat hc), fun hc => h2 (congrArg BitVec.toNat hc)⟩
  unfold lkIncRcN
  split
  · rename_i h0; rcases h0 with h0 | h0
    · omega
    · exact absurd h0 hrc0
  · split
    · split
      · exact mk _ (by simp only [BitVec.toNat_ofNat]; omega)
          (by simp only [BitVec.toNat_ofNat]; omega)
      · exact mk lkRcStuckSt (by decide) (by decide)
    · have hst : lkRcSticky.toNat = 2415919104 := rfl
      split
      · exact mk hdr.rc (by omega) (by omega)
      · split
        · exact mk _ (by simp only [BitVec.toNat_ofNat]; omega)
            (by simp only [BitVec.toNat_ofNat]; omega)
        · exact mk lkRcSticky (by decide) (by decide)

theorem lkDecNonFreeAt_incAtN1 {H : LkHeapMap} {o : BitVec 64}
    (hrc0 : ∀ q obj, H q = some obj → obj.hdr.rc ≠ 0#32)
    (hobj : LkLiveObjAt H o) : LkDecNonFreeAt (H.incAtN o 1) o := by
  rcases hobj with rfl | hsc | ⟨obj, hobj⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · refine Or.inr (Or.inr ⟨{ obj with hdr := lkIncRcN obj.hdr 1 }, ?_,
      lkRcIsLastRef_lkIncRcN1 obj.hdr (hrc0 o obj hobj)⟩)
    unfold LkHeapMap.incAtN; rw [hobj]; simp [LkHeapMap.insert]

/-- Exact 120-byte spatial layout of `LkTypeChecker` (`TypeChecker/State.lean:233-258`) with every
scalar/pointer field separated by `⋆`. -/
@[expose] def lkTcFieldsMem (tc st sh sn lctxPool : BitVec 64)
    (defSafety er : BitVec 32) (lp rd maxRd fl : BitVec 64)
    (err diagPad : BitVec 32) (diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64) :
    Mem 64 → Prop :=
  cell64 tc st ⋆
  cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ cell64 (tc + 24#64) lctxPool ⋆
  cell (t := i32) (tc + 32#64) defSafety ⋆ cell (t := i32) (tc + 36#64) er ⋆
  cell64 (tc + 40#64) lp ⋆ cell64 (tc + 48#64) rd ⋆
  cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆
  cell (t := i32) (tc + 72#64) err ⋆ cell (t := i32) (tc + 76#64) diagPad ⋆
  cell64 (tc + 80#64) diagE1 ⋆ cell64 (tc + 88#64) diagE2 ⋆ cell64 (tc + 96#64) diagNm ⋆
  cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) natMaxSize

/-- Exact 24-byte header spatial layout of `LkTcState` (`rt`, `pool`, `env`, offsets `0..24`). -/
@[expose] def lkTcStateHdrMem (st rt pool envP : BitVec 64) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP

/-- No live object in `H` holds a dangling pointer to an unmapped non-scalar address. -/
@[expose] def LkHeapNoDangling (H : LkHeapMap) : Prop :=
  ∀ q o, H q = some o → ∀ c ∈ o.pay.children, LkLiveObjAt H c

/-- Heap-level structural invariants on tracked mutable heap `H`:
1. `LkHeapMpzBounded H` (`limbs.length < lkMaxMpzLimbs`),
2. `LkHeapNoDangling H` (every child pointer of every live object in `H` is live/scalar/null),
3. Every live `LkExpr` in `H` has `lkMDataDepth e ≤ M` and `LkExprEmptyMData e`. -/
@[expose] def LkHeapTcWf (M : Nat) (H : LkHeapMap) : Prop :=
  LkHeapMpzBounded H ∧
  LkHeapNoDangling H ∧
  (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)

/-- Exact stored-pointer root coverage of `lkEnvLiveMem` at `envP` in memory `m`: ONLY constrains
the actual `(ent.name, ent.cinfo)` pointers stored in occupied hash-table slots of `envP` (so
unrelated fresh temporaries sharing a `Name` like `` `Nat `` or `` `String `` can be freely
dropped!). -/
@[expose] def LkEnvSlotsCov (envP : BitVec 64) (m : Mem 64) (S : BitVec 64 → Prop) : Prop :=
  ∀ (entries cap len tomb : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvEntryVal)
    (R : Mem 64 → Prop),
    slots.length = cap.toNat →
    (lkEnvStructMem envP entries cap len tomb qi tl ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ R) m →
    ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → S ent.name ∧ S ent.cinfo

theorem lkEnvSlotsCov_univ (envP : BitVec 64) (m : Mem 64) :
    LkEnvSlotsCov envP m (fun _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- Exact stored-pointer root coverage of `tc`'s `lctx.head` (`tc + 8`) and `lparams` (`tc + 40`)
in memory `m`. -/
@[expose] def LkTcRootsCov (tc : BitVec 64) (m : Mem 64) (S : BitVec 64 → Prop) : Prop :=
  ∀ (sh lp : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 40#64) lp ⋆ R) m → S sh ∧ S lp

theorem lkTcRootsCov_univ (tc : BitVec 64) (m : Mem 64) :
    LkTcRootsCov tc m (fun _ => True) :=
  fun _ _ _ _ => ⟨trivial, trivial⟩

theorem lkEnvLiveMem_mono_on_slots {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {envP : BitVec 64} {lkenv : LkEnv} {mE mRest m : Mem 64}
    (hu : mE.union mRest = m) (hd : mE.inter mRest = ∅)
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hcov : LkEnvSlotsCov envP m S) (hEnv : lkEnvLiveMem H envP lkenv mE) :
    lkEnvLiveMem H' envP lkenv mE := by
  rcases hEnv with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hslen, hcapNe, hfwd, hbwd, hmE⟩
  have hmComb : (lkEnvStructMem envP entries cap len tomb qi tl ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆
      (cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
       cell64 (envP + 56#64) upGen ⋆ Eq mRest)) m := by
    have h0 := sep_iff.mpr ⟨mE, mRest, hu, hd, hmE, rfl⟩; fperm h0
  have hS : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 → S ent.name ∧ S ent.cinfo :=
    hcov entries cap len tomb qi tl slots _ hslen hmComb
  refine ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hslen, hcapNe,
    fun ent hent hocc => ?_, fun nm ci hfind => ?_, hmE⟩
  · obtain ⟨nm, ci, hnm, hh, hci, hcn, hfind⟩ := hfwd ent hent hocc
    obtain ⟨hSn, hSc⟩ := hS ent hent hocc
    exact ⟨nm, ci, liveNameIn_mono_on hle hcl hSn hnm, hh,
      liveCInfoIn_mono_on hle hcl hSc hci, hcn, hfind⟩
  · obtain ⟨ent, hent, hocc, hnm, hh, hci⟩ := hbwd nm ci hfind
    obtain ⟨hSn, hSc⟩ := hS ent hent hocc
    exact ⟨ent, hent, hocc, liveNameIn_mono_on hle hcl hSn hnm, hh,
      liveCInfoIn_mono_on hle hcl hSc hci⟩

private theorem lkEnvEntriesMem_det :
    ∀ {base : BitVec 64} {xs ys : List LkEnvEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkEnvEntriesMem base xs ⋆ R1) m → (lkEnvEntriesMem base ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hlen, _, _ => nomatch hlen
  | _, _ :: _, [], _, _, _, hlen, _, _ => nomatch hlen
  | base, e1 :: es1, e2 :: es2, R1, R2, m, hlen, h1, h2 => by
    dsimp only [lkEnvEntriesMem, LkEnvEntryVal.atPtr] at h1 h2
    have hn : e1.name = e2.name := upCell64_det ⟨_, by fperm h1⟩ ⟨_, by fperm h2⟩
    have hh : e1.hash = e2.hash := upCell64_det ⟨_, by fperm h1⟩ ⟨_, by fperm h2⟩
    have hc : e1.cinfo = e2.cinfo := upCell64_det ⟨_, by fperm h1⟩ ⟨_, by fperm h2⟩
    have hs : e1.state = e2.state := upCell64_det ⟨_, by fperm h1⟩ ⟨_, by fperm h2⟩
    have heq : e1 = e2 := by cases e1; cases e2; simp_all
    have htl := lkEnvEntriesMem_det (base := base + 32#64) (by simpa using hlen)
      (by fperm h1 : (lkEnvEntriesMem (base + 32#64) es1 ⋆ _) m)
      (by fperm h2 : (lkEnvEntriesMem (base + 32#64) es2 ⋆ _) m)
    rw [heq, htl]

theorem lkEnvSlotsCov_of_fresh {H : LkHeapMap} {envP p : BitVec 64} {lkenv : LkEnv}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : (lkEnvLiveMem H envP lkenv ⋆ R) m)
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    LkEnvSlotsCov envP m (fun q => q ≠ p) := by
  obtain ⟨mE, mR, hu, hd, ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hslen, _, hfwd, _, hmE⟩, _⟩ := sep_iff.mp hEnv
  have hmE' : (lkEnvStructMem envP entries cap len tomb qi tl ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆
      (cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
       cell64 (envP + 56#64) upGen ⋆ Eq mR)) m := by
    have h0 := sep_iff.mpr ⟨mE, mR, hu, hd, hmE, rfl⟩; fperm h0
  intro entries' cap' len' tomb' qi' tl' slots' R' hslen' hm' ent hent hocc
  dsimp only [lkEnvStructMem] at hmE' hm'
  have hentEq : entries' = entries := upCell64_det ⟨_, by fperm hm'⟩ ⟨_, by fperm hmE'⟩
  have hcapEq : cap' = cap := upCell64_det ⟨_, by fperm hm'⟩ ⟨_, by fperm hmE'⟩
  subst hentEq; subst hcapEq
  have hslotsEq : slots' = slots := by
    by_cases hcap0 : cap' = 0#64
    · subst hcap0
      have h1 : slots'.length = 0 := hslen'
      have h2 : slots.length = 0 := hslen
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · rw [ite_eq_right hcap0] at hmE' hm'
      exact lkEnvEntriesMem_det (hslen'.trans hslen.symm) (by fperm hm') (by fperm hmE')
  subst hslotsEq
  obtain ⟨nm, ci, hnm, _, hci, _, _⟩ := hfwd ent hent hocc
  exact ⟨lkLiveObjAt_ne_of_fresh hfresh hp0 hns (liveNameIn_liveObjAt hnm),
    lkLiveObjAt_ne_of_fresh hfresh hp0 hns (liveCInfoIn_liveObjAt hci)⟩

theorem lkTcRootsCov_of_fresh {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {H : LkHeapMap} {tc sh lp p : BitVec 64} {Δ : VLCtx} {R : Mem 64 → Prop} {m : Mem 64}
    (hcells : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 40#64) lp ⋆ R) m)
    (hchain : LiveVLCtxChainIn env lkenv lps H sh Δ) (hlp : LiveLpsIn H lp lps)
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    LkTcRootsCov tc m (fun q => q ≠ p) := by
  intro sh' lp' R' hm'
  have hsh : sh' = sh := upCell64_det ⟨_, by fperm hm'⟩ ⟨_, by fperm hcells⟩
  have hlpEq : lp' = lp := upCell64_det ⟨_, by fperm hm'⟩ ⟨_, by fperm hcells⟩
  subst hsh; subst hlpEq
  exact ⟨lkLiveObjAt_ne_of_fresh hfresh hp0 hns (liveVLCtxChainIn_liveObjAt hchain),
    lkLiveObjAt_ne_of_fresh hfresh hp0 hns (liveLpsIn_liveObjAt hlp)⟩

theorem lkFreshInsert_closed_and_unref {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDangling H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    HeapClosed (H.insert p eo) (fun q => q ≠ p) ∧
    (∀ q o, q ≠ p → (H.insert p eo) q = some o → p ∉ o.pay.children) := by
  have hunref : ∀ q o, q ≠ p → (H.insert p eo) q = some o → p ∉ o.pay.children := by
    intro q o hqp hq hmem
    simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
    exact lkLiveObjAt_ne_of_fresh hfresh hp0 hns (hnd q o hq p hmem) rfl
  refine ⟨fun r s hr hedge hsp => ?_, hunref⟩
  subst hsp
  rcases hedge with ⟨_, objs, sc, hc, hsIn⟩ | ⟨elems, ha, hsIn⟩
  · rcases hc with ⟨_, _, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩
    · exact hunref r obj hr hobj (by rw [hpay]; exact hsIn)
    · cases hpers
  · rcases ha with ⟨_, _, ⟨obj, _, hobj, _, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
    · exact hunref r obj hr hobj (by rw [hpay]; exact hsIn)
    · cases hpers

/-- Immutable configuration bundle for unified `lkUnivTcZoneInv`, exposing composable
`stTail : LkHeapMap → Mem 64 → Prop` (holding `LkTcState` offsets `+24..+216` for `SF-2a2`'s
heap-backed `LkExprMap`/`LkExprPairSet` caches, `ngen`, and `env_ver`) with its exact memory-indexed
root-coverage guard `stTailCov H m S`! -/
structure LkUnivTcCfg where
  env             : SpecVEnv
  lkenv           : LkEnv
  tc              : BitVec 64
  st              : BitVec 64
  rt              : BitVec 64
  pool            : BitVec 64
  envP            : BitVec 64
  M               : Nat
  stTail          : LkHeapMap → Mem 64 → Prop
  stTailCov       : LkHeapMap → Mem 64 → (BitVec 64 → Prop) → Prop
  stTailCov_univ  : ∀ H m, stTailCov H m (fun _ => True)
  stTailCov_fresh : ∀ {H mTail mRest m p eo},
    mTail.union mRest = m → mTail.inter mRest = ∅ →
    H p = none → p ≠ 0#64 → isTaggedScalar p = false →
    stTail H mTail → stTailCov (H.insert p eo) m (fun q => q ≠ p)
  F               : Mem 64 → Prop
  stTail_mono_on  : ∀ {S H H' mTail mRest m},
    mTail.union mRest = m → mTail.inter mRest = ∅ →
    LkHeapLeOn S H H' → HeapClosed H S →
    stTailCov H m S → stTail H mTail → stTail H' mTail

/-- **Unified `LkTwoZoneInv`-Backed TypeChecker Invariant (`lkUnivTcZoneInv`):**
single concrete invariant covering ALL `11` structural `inv_*` fields, `denE_mdata_le`, AND ALL
`Runtime`/`Core` externs (including freeing `lk_dec`, OOM-freeing `lk_level_mk_succ` /
`lk_expr_mk_sort`, and 3-allocation `lk_lit_type`) with exact `120` B `LkTypeChecker`, `24` B
`LkTcState` header, `lkEnvLiveMem`, `LiveVLCtxChainIn`, `LiveLpsIn`, composable `cfg.stTail H`,
and frame `cfg.F`! -/
@[expose] def lkUnivTcZoneInv (cfg : LkUnivTcCfg) (H : LkHeapMap)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  cfg.env.CtxWF lps.length Δ.toVCtx ∧
  cfg.tc + 8#64 ≠ 0#64 ∧
  LkHeapTcWf cfg.M H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  ∃ (sh sn lctxPool lp rd maxRd fl diagE1 diagE2 diagNm hooks natMaxSize : BitVec 64)
    (defSafety er err diagPad : BitVec 32),
    fl.toNat ≤ k ∧
    LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ ∧
    LiveLpsIn H lp lps ∧
    (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
     lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
     lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool defSafety er lp rd maxRd fl
       err diagPad diagE1 diagE2 diagNm hooks natMaxSize ⋆
     lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
     cfg.stTail H ⋆ cfg.F) m

theorem lkUnivTcZoneInv_liveHeapInv {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) : LkLiveHeapInv cfg.rt H m := by
  rcases hm with ⟨_, _, _, hcs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
  obtain ⟨m1, m2, hu, hd, htz, _⟩ := sep_iff.mp (by fperm hsep :
    (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ _) m)
  obtain ⟨F0, hF0⟩ := lkTwoZoneInv_to_liveHeapInv htz hcs
  exact ⟨F0 ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hF0, rfl⟩⟩

theorem lkUnivTcZoneInv_heapWf {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) : LkHeapWf H :=
  lkLiveHeapInv_wf (lkUnivTcZoneInv_liveHeapInv hm)

theorem lkUnivTcZoneInv_liveVLCtxIn {cfg : LkUnivTcCfg} {H : LkHeapMap} {Δ : VLCtx}
    {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) :
    LiveVLCtxIn cfg.env cfg.lkenv lps H m (cfg.tc + 8#64) Δ := by
  rcases hm with ⟨_, hne8, _, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, _, hchain, _, hsep⟩
  unfold lkTcFieldsMem at hsep
  refine ⟨hne8, sh, sn, lctxPool, ⟨_, by fperm hsep⟩, ?_, ?_, hchain⟩
  · have ha : cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; exact ⟨_, by fperm hsep⟩
  · have ha : cfg.tc + 8#64 + 16#64 = cfg.tc + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; exact ⟨_, by fperm hsep⟩

/-- Extract stored-pointer root coverage `(hEnvCov, S sh, S lp)` from `m` before a zone transition.
-/
theorem lkTcTailFrame_extract_cov {cfg : LkUnivTcCfg} {S : BitVec 64 → Prop} {H : LkHeapMap}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {m : Mem 64}
    (hcovEnv : LkEnvSlotsCov cfg.envP m S) (hcovTc : LkTcRootsCov cfg.tc m S)
    (hsep : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
      lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
        err dp d1 d2 dn hk nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
      cfg.stTail H ⋆ cfg.F) m) :
    S sh ∧ S lp ∧
    ∃ (mA mB : Mem 64), mA.union mB = m ∧ mA.inter mB = ∅ ∧
      LkTwoZoneInv cfg.rt H LkPersistMap.empty mA ∧
      (∀ H', LkHeapLeOn S H H' → HeapClosed H S → cfg.stTailCov H m S →
        (lkEnvLiveMem H' cfg.envP cfg.lkenv ⋆
         lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
           err dp d1 d2 dn hk nm ⋆
         lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
         cfg.stTail H' ⋆ cfg.F) mB) := by
  have htc : (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 40#64) lp ⋆
      (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       cell64 cfg.tc cfg.st ⋆ cell64 (cfg.tc + 16#64) sn ⋆ cell64 (cfg.tc + 24#64) lctxPool ⋆
       cell (t := i32) (cfg.tc + 32#64) ds ⋆ cell (t := i32) (cfg.tc + 36#64) er ⋆
       cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆ cell64 (cfg.tc + 64#64) fl ⋆
       cell (t := i32) (cfg.tc + 72#64) err ⋆ cell (t := i32) (cfg.tc + 76#64) dp ⋆
       cell64 (cfg.tc + 80#64) d1 ⋆ cell64 (cfg.tc + 88#64) d2 ⋆ cell64 (cfg.tc + 96#64) dn ⋆
       cell64 (cfg.tc + 104#64) hk ⋆ cell64 (cfg.tc + 112#64) nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m := by
    unfold lkTcFieldsMem at hsep; fperm hsep
  obtain ⟨hSsh, hSlp⟩ := hcovTc sh lp _ htc
  have h1 : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       (lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
        (lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
         (cfg.stTail H ⋆ cfg.F))))) m := by fperm hsep
  obtain ⟨mA, mB, hu, hd, htz, hB⟩ := sep_iff.mp h1
  obtain ⟨mE, mR1, hu1, hd1, hEnvM, hR1⟩ := sep_iff.mp hB
  obtain ⟨mT, mR2, hu2, hd2, hTcM, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mS, mR3, hu3, hd3, hStM, hR3⟩ := sep_iff.mp hR2
  obtain ⟨mTail, mF, hu4, hd4, hTailM, hFM⟩ := sep_iff.mp hR3
  have hEnvInM : (Eq mE ⋆ (Eq mA ⋆ Eq mR1)) m := by
    have h0 : (Eq mA ⋆ (Eq mE ⋆ Eq mR1)) m :=
      sep_iff.mpr ⟨mA, mB, hu, hd, rfl, sep_iff.mpr ⟨mE, mR1, hu1, hd1, rfl, rfl⟩⟩
    fperm h0
  obtain ⟨mE', mOther, huEO, hdEO, hmE', _⟩ := sep_iff.mp hEnvInM; subst hmE'
  have hTailInM : (Eq mTail ⋆ (Eq mA ⋆ Eq mE ⋆ Eq mT ⋆ Eq mS ⋆ Eq mF)) m := by
    have h0 : (Eq mA ⋆ (Eq mE ⋆ (Eq mT ⋆ (Eq mS ⋆ (Eq mTail ⋆ Eq mF))))) m :=
      sep_iff.mpr ⟨mA, mB, hu, hd, rfl, sep_iff.mpr ⟨mE, mR1, hu1, hd1, rfl,
        sep_iff.mpr ⟨mT, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mS, mR3, hu3, hd3, rfl,
          sep_iff.mpr ⟨mTail, mF, hu4, hd4, rfl, rfl⟩⟩⟩⟩⟩
    fperm h0
  obtain ⟨mTail', mTOther, huTO, hdTO, hmTail', _⟩ := sep_iff.mp hTailInM; subst hmTail'
  refine ⟨hSsh, hSlp, mA, mB, hu, hd, htz, fun H' hle hcl hcovTail => ?_⟩
  have hEnvM' := lkEnvLiveMem_mono_on_slots huEO hdEO hle hcl hcovEnv hEnvM
  have hTailM' := cfg.stTail_mono_on huTO hdTO hle hcl hcovTail hTailM
  have hr3' := sep_iff.mpr ⟨mTail, mF, hu4, hd4, hTailM', hFM⟩
  have hr2' := sep_iff.mpr ⟨mS, mR3, hu3, hd3, hStM, hr3'⟩
  have hr1' := sep_iff.mpr ⟨mT, mR2, hu2, hd2, hTcM, hr2'⟩
  have hrest' := sep_iff.mpr ⟨mE, mR1, hu1, hd1, hEnvM', hr1'⟩
  fperm hrest'

/-- **Footprint-Scoped Monotonicity of `lkUnivTcZoneInv` across `LkHeapLeOn S H H'`:**
uses exact stored-pointer root coverage `LkEnvSlotsCov`, `LkTcRootsCov`, and `cfg.stTailCov`! -/
theorem lkUnivTcZoneInv_mono_on {cfg : LkUnivTcCfg} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m m' : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m)
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hwf' : LkHeapTcWf cfg.M H') (hcs' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hcovEnv : LkEnvSlotsCov cfg.envP m S) (hcovTc : LkTcRootsCov cfg.tc m S)
    (hcovTail : cfg.stTailCov H m S)
    (hStep : ∀ P, (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ P) m →
      (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆ P) m') :
    lkUnivTcZoneInv cfg H' Δ lps k m' := by
  rcases hm with ⟨hctx, hne8, _, _, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  obtain ⟨hSsh, hSlp, mA, mB, hu, hd, htz, hBUp⟩ :=
    lkTcTailFrame_extract_cov hcovEnv hcovTc hsep
  have hstep' := hStep (Eq mB) (sep_iff.mpr ⟨mA, mB, hu, hd, htz, rfl⟩)
  obtain ⟨mA', mB', hu', hd', htz', hmB'⟩ := sep_iff.mp hstep'; subst hmB'
  have hcomb : (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆
      lkEnvLiveMem H' cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
        err dp d1 d2 dn hk nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
      cfg.stTail H' ⋆ cfg.F) m' := by
    have h0 := sep_iff.mpr ⟨mA', mB, hu', hd', htz', hBUp H' hle hcl hcovTail⟩; fperm h0
  exact ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, liveVLCtxChainIn_mono_on hle hcl hSsh hchain,
    liveLpsIn_mono_on hle hcl hSlp hlp, hcomb⟩

/-- Global monotonicity corollary of `lkUnivTcZoneInv` across `H ⊆_heap H'`. -/
theorem lkUnivTcZoneInv_mono {cfg : LkUnivTcCfg} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m m' : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) (hle : H ⊆_heap H')
    (hwf' : LkHeapTcWf cfg.M H') (hcs' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hStep : ∀ P, (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ P) m →
      (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆ P) m') :
    lkUnivTcZoneInv cfg H' Δ lps k m' :=
  lkUnivTcZoneInv_mono_on hm hle.to_on (heapClosed_true H) hwf' hcs'
    (lkEnvSlotsCov_univ cfg.envP m) (lkTcRootsCov_univ cfg.tc m) (cfg.stTailCov_univ H m) hStep

/-! ## 2. `LkHeapTcWf` / `LkObjCsSzWf` Preservation & `LkTwoZoneInv` Operational Primitives -/

theorem lkHeapTcWf_of_rcOnly {M : Nat} {H : LkHeapMap} {q : BitVec 64} {o : LkHeapObj}
    {hdr' : LeanObjHdr} (hwf : LkHeapTcWf M H) (hq : H q = some o)
    (ht : hdr'.tag = o.hdr.tag) (hoth : hdr'.other = o.hdr.other) :
    LkHeapTcWf M (H.insert q { o with hdr := hdr' }) := by
  have hrev : LkHeapMono (H.insert q { o with hdr := hdr' }) H := by
    intro p o1 ho1
    by_cases hpq : p = q
    · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho1; subst ho1
      exact ⟨o, hq, ht.symm, hoth.symm, rfl⟩
    · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at ho1; exact ⟨o1, ho1, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, fun p e he => hwf.2.2 p e (lkExpr_realizes_mono hrev he)⟩
  · intro p o1 mpA mpS mpD ls lc hp hpay
    by_cases hpq : p = q
    · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hwf.1 p o mpA mpS mpD ls lc hq hpay
    · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at hp
      exact hwf.1 p o1 mpA mpS mpD ls lc hp hpay
  · intro p o1 hp c hc
    have hcH : LkLiveObjAt H c := by
      by_cases hpq : p = q
      · subst hpq; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hwf.2.1 p o hq c hc
      · simp only [LkHeapMap.insert, hpq, ↓reduceIte] at hp; exact hwf.2.1 p o1 hp c hc
    rcases hcH with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hcq : c = q
      · subst hcq; exact Or.inr (Or.inr ⟨{ o with hdr := hdr' }, by simp [LkHeapMap.insert]⟩)
      · exact Or.inr (Or.inr ⟨oc, by simp [LkHeapMap.insert, hcq, hoc]⟩)

theorem lkHeapTcWf_incAtN {M : Nat} {H : LkHeapMap} (hwf : LkHeapTcWf M H)
    (o : BitVec 64) (n : Nat) : LkHeapTcWf M (H.incAtN o n) := by
  unfold LkHeapMap.incAtN
  cases ho : H o with
  | none => exact hwf
  | some obj =>
    have hf : (lkIncRcN obj.hdr n).tag = obj.hdr.tag ∧
        (lkIncRcN obj.hdr n).other = obj.hdr.other := by
      unfold lkIncRcN; split
      · exact ⟨rfl, rfl⟩
      · split
        · split <;> exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
    exact lkHeapTcWf_of_rcOnly hwf ho hf.1 hf.2

theorem lkHeapTcWf_decSharedAt {M : Nat} {H : LkHeapMap} (hwf : LkHeapTcWf M H)
    (o : BitVec 64) : LkHeapTcWf M (H.decSharedAt o) := by
  unfold LkHeapMap.decSharedAt
  cases ho : H o with
  | none => exact hwf
  | some obj =>
    have hf : (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
        (lkDecRc1 obj.hdr).other = obj.hdr.other := by
      unfold lkDecRc1; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    exact lkHeapTcWf_of_rcOnly hwf ho hf.1 hf.2

theorem lkObjCsSzWf_incAtN {H : LkHeapMap} (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (o : BitVec 64) (n : Nat) : ∀ p obj, (H.incAtN o n) p = some obj → LkObjCsSzWf obj := by
  intro p obj hp; unfold LkHeapMap.incAtN at hp
  cases ho : H o with
  | none => rw [ho] at hp; exact hcs p obj hp
  | some o0 =>
    rw [ho] at hp
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hcsEq : (lkIncRcN o0.hdr n).csSz = o0.hdr.csSz := by
        unfold lkIncRcN; split
        · rfl
        · split
          · split <;> rfl
          · split
            · rfl
            · split <;> rfl
      intro objs sc hpay; simpa [hcsEq] using hcs p o0 ho objs sc hpay
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hcs p obj hp

theorem lkObjCsSzWf_decSharedAt {H : LkHeapMap} (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (o : BitVec 64) : ∀ p obj, (H.decSharedAt o) p = some obj → LkObjCsSzWf obj := by
  intro p obj hp; unfold LkHeapMap.decSharedAt at hp
  cases ho : H o with
  | none => rw [ho] at hp; exact hcs p obj hp
  | some o0 =>
    rw [ho] at hp
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hcsEq : (lkDecRc1 o0.hdr).csSz = o0.hdr.csSz := by
        unfold lkDecRc1; split
        · rfl
        · split <;> rfl
      intro objs sc hpay; simpa [hcsEq] using hcs p o0 ho objs sc hpay
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hcs p obj hp

theorem lkHeapTcWf_of_fresh_insert {M : Nat} {H : LkHeapMap} {p : BitVec 64}
    {eo : LkHeapObj} (hwf : LkHeapTcWf M H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hnotMpz : ∀ a b c d e, eo.pay ≠ .mpz a b c d e)
    (hchLive : ∀ c ∈ eo.pay.children, LkLiveObjAt H c)
    (hpExpr : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    LkHeapTcWf M (H.insert p eo) := by
  have hle : H ⊆_heap H.insert p eo := lkHeapLe_of_alloc hfresh
  have hmono : LkHeapMonoOn (fun r => r ≠ p) (H.insert p eo) H := by
    intro r obj hr hobj; simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
    exact ⟨obj, hobj, rfl, rfl, rfl⟩
  have hcl : TwoZoneClosed (H.insert p eo) LkPersistMap.empty (fun r => r ≠ p) := by
    intro r s hr hedge hsp; subst hsp
    rcases hedge with ⟨_, objs, sc, hc, hsIn⟩ | ⟨elems, ha, hsIn⟩
    · rcases hc with ⟨_, _, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩
      · simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
        have hch : s ∈ obj.pay.children := by rw [hpay]; exact hsIn
        rcases hwf.2.1 r obj hobj s hch with h0 | hsc | ⟨os, hos⟩
        · exact hp0 h0
        · rw [hns] at hsc; cases hsc
        · rw [hfresh] at hos; cases hos
      · cases hpers
    · rcases ha with ⟨_, _, ⟨obj, _, hobj, _, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
      · simp only [LkHeapMap.insert, hr, ↓reduceIte] at hobj
        have hch : s ∈ obj.pay.children := by rw [hpay]; exact hsIn
        rcases hwf.2.1 r obj hobj s hch with h0 | hsc | ⟨os, hos⟩
        · exact hp0 h0
        · rw [hns] at hsc; cases hsc
        · rw [hfresh] at hos; cases hos
      · cases hpers
  refine ⟨?_, ?_, ?_⟩
  · intro q oq a b c d e hq hpay
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnotMpz a b c d e)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hwf.1 q oq a b c d e hq hpay
  · intro q oq hq c hc
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact lkLiveObjAt_mono hle (hchLive c hc)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact lkLiveObjAt_mono hle (hwf.2.1 q oq hq c hc)
  · intro q e he
    by_cases hqp : q = p
    · subst hqp; exact hpExpr e he
    · exact hwf.2.2 q e (lkExpr_realizes_monoOn hmono hcl hqp he)

private theorem lkHeapObjsMem_replace {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o o' : LkHeapObj} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R, (o.atPtr p ⋆ R) m ∧
        ∀ m', (o'.atPtr p ⋆ R) m' → lkHeapObjsMem (H.insert p o') addrs m'
  | [], _, _, _, _, _, hmem, _, _ => nomatch hmem
  | a :: as, p, o, o', m, hnd, hmem, ho, hm => by
    have hnd' := List.nodup_cons.mp hnd
    have hcongr : ∀ {H1 H2 : LkHeapMap} {xs : List (BitVec 64)},
        (∀ x ∈ xs, H1 x = H2 x) → lkHeapObjsMem H1 xs = lkHeapObjsMem H2 xs := by
      intro H1 H2 xs heq; induction xs with
      | nil => rfl
      | cons y ys ihy =>
        funext m0; dsimp only [lkHeapObjsMem]
        rw [heq y List.mem_cons_self, ihy fun z hz => heq z (List.mem_cons_of_mem _ hz)]
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm
      refine ⟨lkHeapObjsMem H as, hm, fun m' hm' => ?_⟩
      dsimp only [lkHeapObjsMem]
      rw [show (H.insert p o') p = some o' by simp [LkHeapMap.insert]]
      have heq : lkHeapObjsMem (H.insert p o') as = lkHeapObjsMem H as :=
        hcongr fun x hx => by
          have hne : x ≠ p := fun h => hnd'.1 (h ▸ hx); simp [LkHeapMap.insert, hne]
      rwa [heq]
    · have hne : a ≠ p := fun h => hnd'.1 (h ▸ hmem')
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR, hrep⟩ := lkHeapObjsMem_replace hnd'.2 hmem' ho h2
      have hcomb : (o.atPtr p ⋆ (Eq m1 ⋆ R)) m := by
        have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
        fperm h0
      refine ⟨Eq m1 ⋆ R, hcomb, fun m' hm' => ?_⟩
      have h0 : (Eq m1 ⋆ (o'.atPtr p ⋆ R)) m' := by fperm hm'
      obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp h0; subst hm1'
      dsimp only [lkHeapObjsMem]
      rw [show (H.insert p o') a = H a by simp [LkHeapMap.insert, hne]]
      exact sep_iff.mpr ⟨m1, m2', hu', hd', h1, hrep m2' hm2'⟩

private theorem lkObjPayload_wf_hdr_congr {h1 h2 : LeanObjHdr} {cap : Nat} {pay : LkObjPayload}
    (ht : h1.tag = h2.tag) (hoth : h1.other = h2.other) (hwf : pay.Wf h1 cap) :
    pay.Wf h2 cap := by
  cases pay <;> simp only [LkObjPayload.Wf] at hwf ⊢ <;> (try rw [← ht]) <;>
    (try rw [← hoth]) <;> exact hwf

theorem lkTwoZoneInv_of_heapZone {rt : BitVec 64} {H : LkHeapMap} {m1 : Mem 64}
    (hhz : LkHeapZoneInv rt H [] LkHeapMap.empty m1) :
    LkTwoZoneInv rt H LkPersistMap.empty m1 := by
  have hpersEmp : LkPersistMem LkPersistMap.empty ∅ :=
    ⟨[], List.Pairwise.nil, (fun _ => by simp [LkPersistMap.empty]),
      (fun _ _ h => by cases h), emp_iff.mpr rfl⟩
  have h : (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ emp) m1 := by rw [sep_emp]; exact hhz
  obtain ⟨ma, mb, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨fun _ => Or.inr rfl, sep_iff.mpr ⟨ma, mb, hu, hd, h1, emp_iff.mp h2 ▸ hpersEmp⟩⟩

theorem lkTwoZoneInv_unpack {rt : BitVec 64} {H : LkHeapMap} {P : Mem 64 → Prop}
    {m : Mem 64} (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ P) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      rm.delLen = 0 ∧ rm.delLen ≤ rm.delCap ∧ rm.liveObjs = addrs.length ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap) ∧
      (∀ q o, H q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)) ∧
      (∀ q, (∃ c, live q = some c) ↔
        (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
          ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap))) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ P) m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, hsep1⟩, hP⟩ := sep_iff.mp hm
  obtain ⟨mZ, mP, hu1, hd1, hZ, hPers⟩ := sep_iff.mp hsep1
  rcases hPers with ⟨paddrs, _, hpdom, _, hPemp⟩
  have hpNil : paddrs = [] := by
    cases paddrs with
    | nil => rfl
    | cons a _ => obtain ⟨_, hc⟩ := (hpdom a).mpr List.mem_cons_self; cases hc
  subst hpNil; dsimp only [lkPersistObjsMem] at hPemp
  have hmP : mP = ∅ := emp_iff.mp hPemp
  have hZ1 : LkHeapZoneInv rt H [] LkHeapMap.empty m1 := by
    have h0 : (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ emp) m1 :=
      sep_iff.mpr ⟨mZ, mP, hu1, hd1, hZ, emp_iff.mpr hmP⟩
    rw [sep_emp] at h0; exact h0
  rcases hZ1 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
    hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hwf, hliveDom, hmZ⟩
  have hmZ' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) m1 := by
    dsimp only [lkHeapObjsMem] at hmZ; rw [sep_emp] at hmZ; exact hmZ
  have hfull : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) ⋆ P) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmZ', hP⟩
  refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom,
    by simpa using hdelLen, hdelLe, by simpa using hliveObjs, hcap0,
    fun hcp => by obtain ⟨a, b, c, d, e⟩ := hcapPos hcp; exact ⟨a, b, c, d, by simpa using e⟩,
    fun q o hq => hwf q o (Or.inl hq), fun q => ?_, by fperm hfull⟩
  rw [hliveDom q]
  constructor
  · rintro (h1 | h2 | h3 | ⟨q0, o0, lc, hq0 | hq0, hmb⟩)
    · exact Or.inl h1
    · cases h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩)
    · cases hq0
  · rintro (h1 | h2 | ⟨q0, o0, lc, hq0, hmb⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, Or.inl hq0, hmb⟩))

theorem lkTwoZoneInv_pack_same {rt : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes : Nat} {Fr : Mem 64 → Prop} {m1 : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hwfO : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hm1 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Fr)) m1) :
    (LkTwoZoneInv rt H LkPersistMap.empty ⋆ Fr) m1 := by
  have h1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ Fr) m1 := by
    dsimp only [lkHeapObjsMem]; rw [sep_emp]; fperm hm1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hlive' : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ q ∈ ([] : List (BitVec 64)) ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, (H q0 = some o ∨ LkHeapMap.empty q0 = some o) ∧
          o.pay.mpzBuf? = some (q, lcap)) := fun q => by
    rw [hliveDom q]
    constructor
    · rintro (a | b | ⟨q0, o0, lc, hq0, hmb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc, Or.inl hq0, hmb⟩))
    · rintro (a | b | c | ⟨q0, o0, lc, hq0 | hq0, hmb⟩)
      · exact Or.inl a
      · cases b
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩)
      · cases hq0
  have hhz : LkHeapZoneInv rt H [] LkHeapMap.empty ma :=
    ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil, (fun _ => Or.inr rfl),
      hdom, (fun _ => by simp [LkHeapMap.empty]), hdelLen, hdelLe, (by simpa using hliveObjs),
      hcap0, (fun hcp => by
        obtain ⟨a, b, c, d, e⟩ := hcapPos hcp; exact ⟨a, b, c, d, by simpa using e⟩),
      (fun q o hq => by rcases hq with hq | hq; exact hwfO q o hq; cases hq), hlive', ha⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, lkTwoZoneInv_of_heapZone hhz, hb⟩

private theorem lkTwoZoneInv_rc_step {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {hdr' : LeanObjHdr} {F : Mem 64 → Prop} {m : Mem 64}
    (htz : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ F) m) (ho : H p = some o)
    (hrc' : hdr'.rc ≠ 0#32) (ht : hdr'.tag = o.hdr.tag) (hoth : hdr'.other = o.hdr.other) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ R) m' →
        (LkTwoZoneInv rt (H.insert p { o with hdr := hdr' }) LkPersistMap.empty ⋆ F) m' := by
  obtain ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdelLen, hdelLe, hliveObjs,
    hcap0, hcapPos, hwfO, hliveDom, hmUnp⟩ := lkTwoZoneInv_unpack htz
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  obtain ⟨mO, mRest, huOR, hdOR, hO, hRest⟩ := sep_iff.mp (by fperm hmUnp :
    (lkHeapObjsMem H addrs ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ F)) m)
  obtain ⟨RO, hRO, hrepO⟩ := lkHeapObjsMem_replace (o' := { o with hdr := hdr' }) hnd hmem ho hO
  dsimp only [LkHeapObj.atPtr] at hRO
  have hcomb : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mRest)) m := by
    have h1 := sep_iff.mpr ⟨mO, mRest, huOR, hdOR, hRO, rfl⟩; fperm h1
  refine ⟨o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mRest, hcomb, fun m' hm' => ?_⟩
  have h1 : ((({ o with hdr := hdr' }).atPtr p ⋆ RO) ⋆ Eq mRest) m' := by
    dsimp only [LkHeapObj.atPtr]; fperm hm'
  obtain ⟨mO', mRest', hu', hd', hO', hmR'⟩ := sep_iff.mp h1; subst hmR'
  have hmPacked : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem (H.insert p { o with hdr := hdr' }) addrs ⋆ F)) m' := by
    have hc := sep_iff.mpr ⟨mO', mRest, hu', hd', hrepO mO' hO', hRest⟩; fperm hc
  refine lkTwoZoneInv_pack_same hnd (fun q => ?_) hdelLen hdelLe hliveObjs hcap0 hcapPos
    (fun q oq hq => ?_) (fun q => ?_) hmPacked
  · by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, hmem]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have w := hwfO q o ho
      exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1,
        lkObjPayload_wf_hdr_congr ht.symm hoth.symm w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwfO q oq hq
  · rw [hliveDom q]
    constructor
    · rintro (a | b | ⟨q0, o0, lc, hq0, hmb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · by_cases hqp : q0 = p
        · subst hqp; rw [ho] at hq0; injection hq0 with heq; subst heq
          exact Or.inr (Or.inr ⟨q0, { o with hdr := hdr' }, lc, by simp [LkHeapMap.insert], hmb⟩)
        · exact Or.inr (Or.inr ⟨q0, o0, lc, by simp [LkHeapMap.insert, hqp, hq0], hmb⟩)
    · rintro (a | b | ⟨q0, o0, lc, hq0, hmb⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · by_cases hqp : q0 = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq0; subst hq0
          exact Or.inr (Or.inr ⟨q0, o, lc, ho, hmb⟩)
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq0
          exact Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩)

/-- **`lkIncSpec` Transition over `LkTwoZoneInv rt H empty`:** for ANY `LkLiveObjAt H o`, compiled
`lk_inc(o)` preserves `LkTwoZoneInv rt H empty ⋆ F` with exact `H.incAtN o 1`! -/
theorem lkTwoZoneInv_inc_step {rt o : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hobj : LkLiveObjAt H o) (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneInv rt (H.incAtN o 1) LkPersistMap.empty ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncSpec]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwfO, _, _⟩ := lkTwoZoneInv_unpack hm
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        have w := hwfO o obj ho
        rcases hskip with h0 | hsc
        · exact absurd h0 w.1
        · rw [w.2.1] at hsc; cases hsc
    have heq : H.incAtN o 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
    exact hQ m (heq.symm ▸ hm)
  · rw [ite_eq_right hskip]
    rcases hobj with h0 | hsc | ⟨obj, hobj⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hrc' := lkIncRcN_never_zero obj.hdr 1 (hwfO o obj hobj).2.2.2.1
      have hflds : (lkIncRcN obj.hdr 1).tag = obj.hdr.tag ∧
          (lkIncRcN obj.hdr 1).other = obj.hdr.other := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩
      obtain ⟨R, hR, hrep⟩ := lkTwoZoneInv_rc_step hm hobj hrc' hflds.1 hflds.2
      refine ⟨obj.hdr, R, hR, fun m' hm' => ?_⟩
      have hincEq : H.incAtN o 1 = H.insert o { obj with hdr := lkIncRcN obj.hdr 1 } := by
        unfold LkHeapMap.incAtN; rw [hobj]
      exact hQ m' (hincEq ▸ hrep m' hm')

/-- **Non-Freeing `lkDecCoreSpec` Transition over `LkTwoZoneInv rt H empty`:** for ANY
`LkDecNonFreeAt H o`, compiled `lk_dec(rt, o)` preserves `LkTwoZoneInv rt H empty ⋆ F` with exact
`H.decSharedAt o`! -/
theorem lkTwoZoneInv_dec_nonfree_step {rt o : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hobj : LkDecNonFreeAt H o) (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ F) m)
    (hQ : ∀ r m', (LkTwoZoneInv rt (H.decSharedAt o) LkPersistMap.empty ⋆ F) m' → Q (r, ()) m') :
    lkDecCoreSpec (rt, o, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwfO, _, _⟩ := lkTwoZoneInv_unpack hm
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        have w := hwfO o obj ho
        rcases hskip with h0 | hsc
        · exact absurd h0 w.1
        · rw [w.2.1] at hsc; cases hsc
    have heq : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 m (heq.symm ▸ hm)
  · rw [ite_eq_right hskip]
    rcases hobj with h0 | hsc | ⟨obj, hobj, hnotLast⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hrc' := lkDecRc1_never_zero obj.hdr (hwfO o obj hobj).2.2.2.1
      have hflds : (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
          (lkDecRc1 obj.hdr).other = obj.hdr.other := by
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl⟩
      obtain ⟨R, hR, hrep⟩ := lkTwoZoneInv_rc_step hm hobj hrc' hflds.1 hflds.2
      refine ⟨obj.hdr, R, hnotLast, hR, fun m' hm' => ?_⟩
      have hdecEq : H.decSharedAt o = H.insert o { obj with hdr := lkDecRc1 obj.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hobj]
      exact hQ 0#32 m' (hdecEq ▸ hrep m' hm')

private theorem not_mem_erase_of_nodup (N : Nat) :
    ∀ {xs : List Nat}, xs.Nodup → N ∉ xs.erase N
  | [], _ => by simp
  | a :: as, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases ha : a = N
    · subst ha; simp [List.erase_cons_head, hnd'.1]
    · simp only [List.erase_cons, beq_iff_eq, ha, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm ha, not_mem_erase_of_nodup N hnd'.2⟩

private theorem nodup_nat_lt_bound :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnotMem : N ∉ xs.erase N := not_mem_erase_of_nodup N hnd
      have hlen := List.length_erase_of_mem hmem
      have hpos := List.length_pos_of_mem hmem
      have hlt' : ∀ x ∈ xs.erase N, x < N := fun x hx => by
        have hne : x ≠ N := fun h => hnotMem (h ▸ hx)
        have := hlt x (List.mem_of_mem_erase hx); omega
      have ih := nodup_nat_lt_bound N (xs.erase N) (hnd.erase N) hlt'
      omega
    · have hlt' : ∀ x ∈ xs, x < N := fun x hx => by
        have hne : x ≠ N := fun h => hmem (h ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (nodup_nat_lt_bound N xs hnd hlt') (Nat.le_succ N)

private theorem addrs_aligned_length_le {addrs : List (BitVec 64)}
    (hnd : addrs.Nodup) (hal : ∀ p ∈ addrs, p.toNat % 16 = 0) :
    addrs.length ≤ 2 ^ 60 := by
  let xs : List Nat := addrs.map (fun p => p.toNat / 16)
  have hxsNd : xs.Nodup := by
    induction addrs with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_,
        ih hnd'.2 fun q hq => hal q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨b, hb, hdiv⟩ := List.mem_map.mp hmem
      dsimp only at hdiv
      have ha16 := hal a List.mem_cons_self
      have hb16 := hal b (List.mem_cons_of_mem _ hb)
      have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      exact hnd'.1 (heq ▸ hb)
  have hxsLt : ∀ x ∈ xs, x < 2 ^ 60 := fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; have := p.isLt; omega
  have hle := nodup_nat_lt_bound (2 ^ 60) xs hxsNd hxsLt
  simpa [xs] using hle

theorem lkTwoZoneInv_alloc_obj {rt p : BitVec 64} {H : LkHeapMap}
    {regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes : Nat} {eo : LkHeapObj}
    {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hwf : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hal : p.toNat % 16 = 0)
    (hrc : eo.hdr.rc ≠ 0#32) (hliveNone : live p = none)
    (heoWf : eo.pay.Wf eo.hdr eo.cap) (heoMpz : eo.pay.mpzBuf? = none)
    (hm' : (MultiHeapInv rt regs' (live.insert p eo.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ F) m') :
    H p = none ∧ H ⊆_heap H.insert p eo ∧
    (LkTwoZoneInv rt (H.insert p eo) LkPersistMap.empty ⋆ F) m' := by
  have hHnone : H p = none := by
    cases hp : H p with
    | none => rfl
    | some o => have hl := (hwf p o hp).2.2.2.2.1; rw [hliveNone] at hl; cases hl
  have hpNotMem : p ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (hdom p).mpr hm; rw [hHnone] at ho; cases ho
  have hlenBound : addrs.length ≤ 2 ^ 60 := addrs_aligned_length_le hnd fun q hq => by
    obtain ⟨o, ho⟩ := (hdom q).mpr hq; exact (hwf q o ho).2.2.1
  have hliveInc : (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat = addrs.length + 1 := by
    rw [hliveObjs, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : addrs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : addrs.length + 1 < 2 ^ 64)]
  have hcongr : lkHeapObjsMem (H.insert p eo) addrs = lkHeapObjsMem H addrs := by
    suffices ∀ xs : List (BitVec 64), p ∉ xs →
        lkHeapObjsMem (H.insert p eo) xs = lkHeapObjsMem H xs from this addrs hpNotMem
    intro xs hnot; induction xs with
    | nil => rfl
    | cons y ys ih =>
      funext m0; dsimp only [lkHeapObjsMem]
      have hne : y ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      rw [show (H.insert p eo) y = H y by simp [LkHeapMap.insert, hne],
        ih fun hm => hnot (List.mem_cons_of_mem _ hm)]
  refine ⟨hHnone, lkHeapLe_of_alloc hHnone, ?_⟩
  let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
  have hdsEq : lkDelStackMem rm [] dsRest dsCapBytes = lkDelStackMem rm' [] dsRest dsCapBytes := rfl
  have hcoreMem : ((MultiHeapInv rt regs' (live.insert p eo.cap) ⋆ lkRtMetaMem rt rm' ⋆
      lkDelStackMem rm' [] dsRest dsCapBytes ⋆
      lkHeapObjsMem (H.insert p eo) (p :: addrs) ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ F) m' := by
    dsimp only [lkHeapObjsMem]
    rw [show (H.insert p eo) p = some eo by simp [LkHeapMap.insert], hcongr, ← hdsEq]
    have h1 : ((MultiHeapInv rt regs' (live.insert p eo.cap) ⋆ lkRtMetaMem rt rm' ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        (eo.atPtr p ⋆ lkHeapObjsMem H addrs) ⋆ emp) ⋆ F) m' := by
      rw [sep_emp]; fperm hm'
    exact h1
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hcoreMem
  refine sep_iff.mpr ⟨m1, m2, hu, hd, lkTwoZoneInv_of_heapZone ?_, h2⟩
  refine ⟨regs', live.insert p eo.cap, rm', p :: addrs, dsRest, dsCapBytes,
    List.nodup_cons.mpr ⟨hpNotMem, hnd⟩, List.Pairwise.nil, fun _ => Or.inr rfl,
    ?_, fun _ => by simp [LkHeapMap.empty], hdelLen, hdelLe, by simp [rm', hliveInc],
    hcap0, fun hcp => ?_, fun q oq hq => ?_, fun q => ?_, h1⟩
  · intro q
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · obtain ⟨h1', h2', h3', h4', h5'⟩ := hcapPos hcp
    have hdsNe : rm.delStack ≠ p := fun hc => by rw [hc, hliveNone] at h2'; cases h2'
    exact ⟨h1', by dsimp only [rm']; simp [AllocMap.insert, hdsNe, h2'], h3', h4',
      by simpa using h5'⟩
  · rcases hq with hq | hq
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨hp0, hns, hal, hrc, by simp [AllocMap.insert], heoWf,
          fun _ _ hc => by rw [heoMpz] at hc; cases hc⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        have w := hwf q oq hq
        refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hqp, w.2.2.2.2.1],
          w.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
        have wm := w.2.2.2.2.2.2 mpD lcap hmb
        have hmpNe : mpD ≠ p := fun hc => by rw [hc, hliveNone] at wm; cases wm.2.2
        exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmpNe, wm.2.2]⟩
    · cases hq
  · constructor
    · rintro ⟨c, hc⟩
      by_cases hqp : q = p
      · subst hqp; exact Or.inl List.mem_cons_self
      · simp only [AllocMap.insert, hqp, ↓reduceIte] at hc
        rcases (hliveDom q).mp ⟨c, hc⟩ with hA | hD | ⟨q0, o0, lc, hq0, hmb⟩
        · exact Or.inl (List.mem_cons_of_mem _ hA)
        · exact Or.inr (Or.inr (Or.inl hD))
        · have hq0ne : q0 ≠ p := fun h => by rw [h, hHnone] at hq0; cases hq0
          exact Or.inr (Or.inr (Or.inr ⟨q0, o0, lc,
            Or.inl (by simp [LkHeapMap.insert, hq0ne, hq0]), hmb⟩))
    · intro hr
      rcases hr with hmem | hq | hds | ⟨q0, o0, lc, hq0 | hq0, hmb⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨eo.cap, by simp [AllocMap.insert]⟩
        · obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inl hmem')
          by_cases hqp : q = p
          · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
          · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · cases hq
      · obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inr (Or.inl hds))
        by_cases hqp : q = p
        · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
        · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · by_cases hq0p : q0 = p
        · subst hq0p
          simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq0; subst hq0
          rw [heoMpz] at hmb; cases hmb
        · simp only [LkHeapMap.insert, hq0p, ↓reduceIte] at hq0
          obtain ⟨c, hc⟩ := (hliveDom q).mpr (Or.inr (Or.inr ⟨q0, o0, lc, hq0, hmb⟩))
          by_cases hqp : q = p
          · subst hqp; exact ⟨eo.cap, by simp [AllocMap.insert]⟩
          · exact ⟨c, by simp [AllocMap.insert, hqp, hc]⟩
      · cases hq0

theorem sep_lift_mid {A R F : Mem 64 → Prop} {mR m : Mem 64}
    (hF : (F ⋆ Eq mR) m) (h : (A ⋆ R) mR) : (A ⋆ R ⋆ F) m := by
  have h1 := sep_eq_lift h hF; fperm h1

theorem lkUnivTcZoneInv_split_multiHeap {cfg : LkUnivTcCfg} {H : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv cfg.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv cfg.rt regs' live ⋆ Eq mR) m' →
        lkUnivTcZoneInv cfg H Δ lps k m') := by
  rcases hm with ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, hsep⟩
  let Fr : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F
  have htzF : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Fr) m := by dsimp only [Fr]; fperm hsep
  obtain ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdelLen, hdelLe, hliveObjs,
    hcap0, hcapPos, hwfO, hliveDom, hmUnp⟩ := lkTwoZoneInv_unpack htzF
  obtain ⟨mA, mR, huR, hdR, hA, hR⟩ := sep_iff.mp (by fperm hmUnp :
    (MultiHeapInv cfg.rt regs live ⋆
      (lkHeapObjsMem H addrs ⋆ lkRtMetaMem cfg.rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ Fr)) m)
  refine ⟨regs, live, addrs, mR, lkRtMetaMem cfg.rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆ Fr,
    hnd, hdom, fun q o hq => (hwfO q o hq).2.2.2.2.2.1,
    sep_iff.mpr ⟨mA, mR, huR, hdR, hA, rfl⟩, by fperm hR, fun regs' m' hm' => ?_⟩
  obtain ⟨mA', mR', hu', hd', hA', hR'⟩ := sep_iff.mp hm'; subst hR'
  have hpacked : (MultiHeapInv cfg.rt regs' live ⋆ lkRtMetaMem cfg.rt rm ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ Fr)) m' := by
    have hc := sep_iff.mpr ⟨mA', mR, hu', hd', hA', hR⟩; fperm hc
  have htz' := lkTwoZoneInv_pack_same hnd hdom hdelLen hdelLe hliveObjs hcap0 hcapPos hwfO
    hliveDom hpacked
  exact ⟨hctx, hne8, hwfTc, hcs0, sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, hchain, hlp, by dsimp only [Fr] at htz'; fperm htz'⟩

theorem lkUnivTcZoneInv_objs_mem {cfg : LkUnivTcCfg} {H : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : lkUnivTcZoneInv cfg H Δ lps k m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  obtain ⟨_, _, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, _⟩ := lkUnivTcZoneInv_split_multiHeap hm
  exact ⟨addrs, F0 ⋆ _, hnd, hdom, hwfO, by have h := sep_lift_mid hLift hR; fperm h⟩

theorem lkUnivTcZoneInv_repack {cfg : LkUnivTcCfg} {H H' : LkHeapMap}
    {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {m' : Mem 64}
    (hctx : cfg.env.CtxWF lps.length Δ.toVCtx) (hne8 : cfg.tc + 8#64 ≠ 0#64)
    (hwf' : LkHeapTcWf cfg.M H') (hcs' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hfl : fl.toNat ≤ k)
    (hchain : LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ)
    (hlp : LiveLpsIn H lp lps) (hle : H ⊆_heap H')
    (hTz' : (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl
         err dp d1 d2 dn hk nm ⋆
       lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m') :
    lkUnivTcZoneInv cfg H' Δ lps k m' := by
  have h1 : (LkTwoZoneInv cfg.rt H' LkPersistMap.empty ⋆
      (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
       (lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
        (lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ (cfg.stTail H ⋆ cfg.F))))) m' := by
    fperm hTz'
  obtain ⟨mA, mB, hu, hd, hC', hRest⟩ := sep_iff.mp h1
  obtain ⟨mE, mR1, hu1, hd1, hEnvM, hR1⟩ := sep_iff.mp hRest
  obtain ⟨mT, mR2, hu2, hd2, hTcM, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mS, mR3, hu3, hd3, hStM, hR3⟩ := sep_iff.mp hR2
  obtain ⟨mTail, mF, hu4, hd4, hTailM, hFM⟩ := sep_iff.mp hR3
  have hTailInM : (Eq mTail ⋆ (Eq mA ⋆ Eq mE ⋆ Eq mT ⋆ Eq mS ⋆ Eq mF)) m' := by
    have h0 : (Eq mA ⋆ (Eq mE ⋆ (Eq mT ⋆ (Eq mS ⋆ (Eq mTail ⋆ Eq mF))))) m' :=
      sep_iff.mpr ⟨mA, mB, hu, hd, rfl, sep_iff.mpr ⟨mE, mR1, hu1, hd1, rfl,
        sep_iff.mpr ⟨mT, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mS, mR3, hu3, hd3, rfl,
          sep_iff.mpr ⟨mTail, mF, hu4, hd4, rfl, rfl⟩⟩⟩⟩⟩
    fperm h0
  obtain ⟨mTail', mTOther, huTO, hdTO, hmTail', _⟩ := sep_iff.mp hTailInM; subst hmTail'
  have hr3' := sep_iff.mpr ⟨mTail, mF, hu4, hd4,
    cfg.stTail_mono_on huTO hdTO hle.to_on (heapClosed_true H) (cfg.stTailCov_univ H m') hTailM,
    hFM⟩
  have hr2' := sep_iff.mpr ⟨mS, mR3, hu3, hd3, hStM, hr3'⟩
  have hr1' := sep_iff.mpr ⟨mT, mR2, hu2, hd2, hTcM, hr2'⟩
  have hrest' := sep_iff.mpr ⟨mE, mR1, hu1, hd1, lkEnvLiveMem_mono hle hEnvM, hr1'⟩
  have htop := sep_iff.mpr ⟨mA, mB, hu, hd, hC', hrest'⟩
  exact ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl, d1, d2, dn, hk, nm,
    ds, er, err, dp, hfl, liveVLCtxChainIn_mono hle hchain, liveLpsIn_mono hle hlp, by fperm htop⟩

/-- Extract all fresh-allocation root-coverage witnesses (`LkEnvSlotsCov`, `LkTcRootsCov`,
`cfg.stTailCov`, `HeapClosed`, and no-external-parent-refs) for a freshly allocated pointer `p`! -/
theorem lkUnivTcZoneInv_fresh_cov {cfg : LkUnivTcCfg} {H : LkHeapMap} {p : BitVec 64}
    {eo : LkHeapObj} {Δ : VLCtx} {lps : List LkName}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {mA' mB0 m' : Mem 64}
    (hnd : LkHeapNoDangling H) (hfresh : H p = none)
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false)
    (hchain : LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ) (hlp : LiveLpsIn H lp lps)
    (hu' : mA'.union mB0 = m') (hd' : mA'.inter mB0 = ∅)
    (hB0 : (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F) mB0) :
    HeapClosed (H.insert p eo) (fun q => q ≠ p) ∧
    LkEnvSlotsCov cfg.envP m' (fun q => q ≠ p) ∧
    LkTcRootsCov cfg.tc m' (fun q => q ≠ p) ∧
    cfg.stTailCov (H.insert p eo) m' (fun q => q ≠ p) ∧
    (∀ q o, q ≠ p → (H.insert p eo) q = some o → p ∉ o.pay.children) := by
  obtain ⟨hcl, hunref⟩ := lkFreshInsert_closed_and_unref (eo := eo) hnd hfresh hp0 hns
  have hAll : (Eq mA' ⋆ (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
      (lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
       (lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ (cfg.stTail H ⋆ cfg.F))))) m' := by
    have h0 := sep_iff.mpr ⟨mA', mB0, hu', hd', rfl, hB0⟩; fperm h0
  have hcovEnv : LkEnvSlotsCov cfg.envP m' (fun q => q ≠ p) :=
    lkEnvSlotsCov_of_fresh (by fperm hAll) hfresh hp0 hns
  have hcovTc : LkTcRootsCov cfg.tc m' (fun q => q ≠ p) := by
    have hcells : (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 40#64) lp ⋆
        (Eq mA' ⋆ lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
         cell64 cfg.tc cfg.st ⋆ cell64 (cfg.tc + 16#64) sn ⋆ cell64 (cfg.tc + 24#64) lctxPool ⋆
         cell (t := i32) (cfg.tc + 32#64) ds ⋆ cell (t := i32) (cfg.tc + 36#64) er ⋆
         cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆ cell64 (cfg.tc + 64#64) fl ⋆
         cell (t := i32) (cfg.tc + 72#64) err ⋆ cell (t := i32) (cfg.tc + 76#64) dp ⋆
         cell64 (cfg.tc + 80#64) d1 ⋆ cell64 (cfg.tc + 88#64) d2 ⋆ cell64 (cfg.tc + 96#64) dn ⋆
         cell64 (cfg.tc + 104#64) hk ⋆ cell64 (cfg.tc + 112#64) nm ⋆
         lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m' := by
      unfold lkTcFieldsMem at hAll; fperm hAll
    exact lkTcRootsCov_of_fresh hcells hchain hlp hfresh hp0 hns
  have hcovTail : cfg.stTailCov (H.insert p eo) m' (fun q => q ≠ p) := by
    obtain ⟨mTail, mTRest, huT, hdT, hTailM, _⟩ := sep_iff.mp (by fperm hAll :
      (cfg.stTail H ⋆ (Eq mA' ⋆ lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
        lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
        lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.F)) m')
    exact cfg.stTailCov_fresh huT hdT hfresh hp0 hns hTailM
  exact ⟨hcl, hcovEnv, hcovTc, hcovTail, hunref⟩

/-- **Unified `lk_dec(rt, u)` OOM Safety Precondition (`[P1-1]`):**
covers BOTH non-freeing `u` (null, scalar, or shared/immortal `rc` with `lkRcIsLastRef = false`)
AND freeing `u` (`H u = some eu` with `rc = 1#32` — e.g. fresh `lk_level_mk_succ` /
`lk_level_mk_imax` results stolen into `lk_expr_mk_sort` at `TypeChecker/Infer.lean:268,529`!). -/
@[expose] def LkDecOomSafeOn (cfg : LkUnivTcCfg) (H : LkHeapMap) (S : BitVec 64 → Prop)
    (m : Mem 64) (u : BitVec 64) : Prop :=
  LkDecNonFreeAt H u ∨
  (HeapClosed H S ∧ LkEnvSlotsCov cfg.envP m S ∧ LkTcRootsCov cfg.tc m S ∧
   cfg.stTailCov H m S ∧
   ∃ (eu : LkHeapObj) (steps : Nat),
     H u = some eu ∧ lkRcIsLastRef eu.hdr.rc = true ∧
     LkWorklistDropOomSafe LkPersistMap.empty
       (fun H' => LkHeapLeOn S H H' ∧ LkHeapTcWf cfg.M H' ∧
         ∀ p obj, H' p = some obj → LkObjCsSzWf obj)
       steps u eu (H.erase u) [] LkHeapMap.empty)

theorem lkDecOomSafeOn_of_nonfree {cfg : LkUnivTcCfg} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {m : Mem 64} {u : BitVec 64} (h : LkDecNonFreeAt H u) : LkDecOomSafeOn cfg H S m u :=
  Or.inl h

/-- Constructive discharge of `LkDecOomSafeOn` for a freshly allocated `rc = 1#32` 1-child node
`eu` at `u ∉ S` whose single child `ch` is `LkDecNonFreeAt H ch` (e.g. a fresh `Level.succ` from
`lk_level_mk_succ` passed directly to `lk_expr_mk_sort` at `TypeChecker/Infer.lean:268,529`!). -/
theorem lkDecOomSafeOn_fresh_1child {cfg : LkUnivTcCfg} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {m : Mem 64} {u ch : BitVec 64} {eu : LkHeapObj} {sc : List UInt8}
    (hwfTc : LkHeapTcWf cfg.M H) (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hu : H u = some eu) (hlast : lkRcIsLastRef eu.hdr.rc = true)
    (hpay : eu.pay = .ctor [ch] sc) (hchNe : ch ≠ u) (hchNf : LkDecNonFreeAt H ch)
    (huNotS : ¬ S u) (hcl : HeapClosed H S)
    (hcovEnv : LkEnvSlotsCov cfg.envP m S) (hcovTc : LkTcRootsCov cfg.tc m S)
    (hcovTail : cfg.stTailCov H m S)
    (hnoRefU : ∀ q o, q ≠ u → H q = some o → u ∉ o.pay.children) :
    LkDecOomSafeOn cfg H S m u := by
  right; refine ⟨hcl, hcovEnv, hcovTc, hcovTail, eu, 0, hu, hlast, ?_⟩
  dsimp only [LkWorklistDropOomSafe]
  rw [hpay]; dsimp only [LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
  have heraseWf : ∀ H', (∀ p, p ≠ u → H' p = H p ∨ ∃ o hdr', H p = some o ∧
      H' p = some { o with hdr := hdr' } ∧ hdr'.tag = o.hdr.tag ∧ hdr'.other = o.hdr.other ∧
      hdr'.csSz = o.hdr.csSz) → H' u = none →
      LkHeapLeOn S H H' ∧ LkHeapTcWf cfg.M H' ∧ ∀ p obj, H' p = some obj → LkObjCsSzWf obj := by
    intro H' hrel hnoneU
    have hle : LkHeapLeOn S H H' := fun p o hSp hp => by
      have hpNe : p ≠ u := fun h => huNotS (h ▸ hSp)
      rcases hrel p hpNe with heq | ⟨o0, hdr', h0, h1, ht, hoth, hcs⟩
      · exact ⟨o, heq.trans hp, rfl, rfl, rfl, rfl⟩
      · rw [hp] at h0; injection h0 with hEq; subst hEq
        exact ⟨{ o with hdr := hdr' }, h1, rfl, ht, hoth, hcs⟩
    have hrev : LkHeapMono H' H := fun p o' hp' => by
      have hpNe : p ≠ u := fun h => by rw [h, hnoneU] at hp'; cases hp'
      rcases hrel p hpNe with heq | ⟨o0, hdr', h0, h1, ht, hoth, _⟩
      · exact ⟨o', heq ▸ hp', rfl, rfl, rfl⟩
      · rw [h1] at hp'; injection hp' with hEq; subst hEq
        exact ⟨o0, h0, ht.symm, hoth.symm, rfl⟩
    refine ⟨hle, ⟨?_, ?_, fun p e he => hwfTc.2.2 p e (lkExpr_realizes_mono hrev he)⟩, ?_⟩
    · intro p o' a b c d e hp' hmpz
      obtain ⟨o0, ho0, _, _, hpeq⟩ := hrev p o' hp'
      exact hwfTc.1 p o0 a b c d e ho0 (hpeq ▸ hmpz)
    · intro p o' hp' c hc
      have hpNe : p ≠ u := fun h => by rw [h, hnoneU] at hp'; cases hp'
      obtain ⟨o0, ho0, _, _, hpeq⟩ := hrev p o' hp'
      have hc0 : c ∈ o0.pay.children := hpeq ▸ hc
      have hcNe : c ≠ u := fun h => hnoRefU p o0 hpNe ho0 (h ▸ hc0)
      rcases hwfTc.2.1 p o0 ho0 c hc0 with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · rcases hrel c hcNe with heq | ⟨o1, hdr', h1, h2, _⟩
        · exact Or.inr (Or.inr ⟨oc, heq.trans hoc⟩)
        · exact Or.inr (Or.inr ⟨{ o1 with hdr := hdr' }, h2⟩)
    · intro p o' hp'
      have hpNe : p ≠ u := fun h => by rw [h, hnoneU] at hp'; cases hp'
      rcases hrel p hpNe with heq | ⟨o0, hdr', h0, h1, _, _, hcs⟩
      · exact hcs0 p o' (heq ▸ hp')
      · rw [h1] at hp'; injection hp' with hEq; subst hEq
        intro objs sc' hpay'; simpa [hcs] using hcs0 p o0 h0 objs sc' hpay'
  by_cases hskip : ch = 0#64 ∨ isTaggedScalar ch = true
  · rw [ite_eq_left hskip]
    refine ⟨rfl, rfl, heraseWf (H.erase u) (fun p hpNe => Or.inl (by simp [LkHeapMap.erase, hpNe]))
      (by simp [LkHeapMap.erase])⟩
  · rw [ite_eq_right hskip]
    rcases hchNf with h0 | hsc | ⟨oc, hoc, hnotLast⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · dsimp only [LkPersistMap.empty]
      rw [show (H.erase u) ch = some oc by simp [LkHeapMap.erase, hchNe, hoc]]; dsimp only
      rw [ite_eq_right (by simp [hnotLast])]
      have hflds : (lkDecRc1 oc.hdr).tag = oc.hdr.tag ∧ (lkDecRc1 oc.hdr).other = oc.hdr.other ∧
          (lkDecRc1 oc.hdr).csSz = oc.hdr.csSz := by
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      have hdecEq : (H.erase u).decSharedAt ch =
          (H.erase u).insert ch { oc with hdr := lkDecRc1 oc.hdr } := by
        unfold LkHeapMap.decSharedAt
        rw [show (H.erase u) ch = some oc by simp [LkHeapMap.erase, hchNe, hoc]]
      refine ⟨rfl, rfl, hdecEq ▸ heraseWf
        ((H.erase u).insert ch { oc with hdr := lkDecRc1 oc.hdr })
        (fun p hpNe => ?_) (by simp [LkHeapMap.insert, Ne.symm hchNe, LkHeapMap.erase])⟩
      by_cases hpch : p = ch
      · subst hpch; exact Or.inr ⟨oc, lkDecRc1 oc.hdr, hoc, by simp [LkHeapMap.insert],
          hflds.1, hflds.2.1, hflds.2.2⟩
      · exact Or.inl (by simp [LkHeapMap.insert, hpch, LkHeapMap.erase, hpNe])

/-- Unified `lkDecCoreSpec (cfg.rt, u, ())` OOM-cleanup step over `lkUnivTcZoneInv` (using the
exact frame sub-memory `Eq mB0` preserved across `MultiMayOom` / `lk_level_mk_succ` /
`lk_expr_mk_sort`), handling BOTH non-freeing `u` and freeing `rc = 1` `u` cleanly! -/
theorem lkUnivTcZoneInv_dec_oom_step {cfg : LkUnivTcCfg} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {u : BitVec 64}
    {sh sn lctxPool lp rd maxRd fl d1 d2 dn hk nm : BitVec 64}
    {ds er err dp : BitVec 32} {mA0 mB0 m m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hctx : cfg.env.CtxWF lps.length Δ.toVCtx) (hne8 : cfg.tc + 8#64 ≠ 0#64)
    (hwfTc : LkHeapTcWf cfg.M H) (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hfl : fl.toNat ≤ k)
    (hchain : LiveVLCtxChainIn cfg.env cfg.lkenv lps H sh Δ) (hlp : LiveLpsIn H lp lps)
    (hu0 : mA0.union mB0 = m) (hd0 : mA0.inter mB0 = ∅)
    (hA0 : LkTwoZoneInv cfg.rt H LkPersistMap.empty mA0)
    (hB0 : (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F) mB0)
    (hOomSafe : LkDecOomSafeOn cfg H S m u)
    (hTz1 : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ Eq mB0) m1)
    (hQ : ∀ r H' m2, LkHeapLeOn S H H' → lkUnivTcZoneInv cfg H' Δ lps k m2 → Q (r, ()) m2) :
    lkDecCoreSpec (cfg.rt, u, ()) m1 Q X := by
  rcases hOomSafe with hnf | ⟨hcl, hcovEnv, hcovTc, hcovTail, eu, steps, hu, hlast, hdrop⟩
  · exact lkTwoZoneInv_dec_nonfree_step hnf hTz1 fun r m2 hm2 => by
      obtain ⟨mA2, mB2, hu2, hd2, htz2, hmB2⟩ := sep_iff.mp hm2; subst hmB2
      exact hQ r (H.decSharedAt u) m2 (lkHeapLe_of_decSharedAt H u).to_on
        (lkUnivTcZoneInv_repack hctx hne8 (lkHeapTcWf_decSharedAt hwfTc u)
          (lkObjCsSzWf_decSharedAt hcs0 u) hfl hchain hlp (lkHeapLe_of_decSharedAt H u)
          (sep_iff.mpr ⟨mA2, mB0, hu2, hd2, htz2, hB0⟩))
  · have hsepM : (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆
        lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
        lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
        lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F) m := by
      have h0 := sep_iff.mpr ⟨mA0, mB0, hu0, hd0, hA0, hB0⟩; fperm h0
    have htc : (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 40#64) lp ⋆
        (LkTwoZoneInv cfg.rt H LkPersistMap.empty ⋆ lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
         cell64 cfg.tc cfg.st ⋆ cell64 (cfg.tc + 16#64) sn ⋆ cell64 (cfg.tc + 24#64) lctxPool ⋆
         cell (t := i32) (cfg.tc + 32#64) ds ⋆ cell (t := i32) (cfg.tc + 36#64) er ⋆
         cell64 (cfg.tc + 48#64) rd ⋆ cell64 (cfg.tc + 56#64) maxRd ⋆ cell64 (cfg.tc + 64#64) fl ⋆
         cell (t := i32) (cfg.tc + 72#64) err ⋆ cell (t := i32) (cfg.tc + 76#64) dp ⋆
         cell64 (cfg.tc + 80#64) d1 ⋆ cell64 (cfg.tc + 88#64) d2 ⋆ cell64 (cfg.tc + 96#64) dn ⋆
         cell64 (cfg.tc + 104#64) hk ⋆ cell64 (cfg.tc + 112#64) nm ⋆
         lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ cfg.stTail H ⋆ cfg.F)) m := by
      unfold lkTcFieldsMem at hsepM; fperm hsepM
    obtain ⟨hSsh, hSlp⟩ := hcovTc sh lp _ htc
    have hB0r : (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
        (lkTcFieldsMem cfg.tc cfg.st sh sn lctxPool ds er lp rd maxRd fl err dp d1 d2 dn hk nm ⋆
         (lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆ (cfg.stTail H ⋆ cfg.F)))) mB0 := by
      fperm hB0
    obtain ⟨mE, mR1, hu1, hd1, hEnvM, hR1⟩ := sep_iff.mp hB0r
    obtain ⟨mT, mR2, hu2, hd2, hTcM, hR2⟩ := sep_iff.mp hR1
    obtain ⟨mS, mR3, hu3, hd3, hStM, hR3⟩ := sep_iff.mp hR2
    obtain ⟨mTail, mF, hu4, hd4, hTailM, hFM⟩ := sep_iff.mp hR3
    have hEnvInM : (Eq mE ⋆ (Eq mA0 ⋆ Eq mR1)) m := by
      have h0 : (Eq mA0 ⋆ (Eq mE ⋆ Eq mR1)) m :=
        sep_iff.mpr ⟨mA0, mB0, hu0, hd0, rfl, sep_iff.mpr ⟨mE, mR1, hu1, hd1, rfl, rfl⟩⟩
      fperm h0
    obtain ⟨mE', mOther, huEO, hdEO, hmE', _⟩ := sep_iff.mp hEnvInM; subst hmE'
    have hTailInM : (Eq mTail ⋆ (Eq mA0 ⋆ Eq mE ⋆ Eq mT ⋆ Eq mS ⋆ Eq mF)) m := by
      have h0 : (Eq mA0 ⋆ (Eq mE ⋆ (Eq mT ⋆ (Eq mS ⋆ (Eq mTail ⋆ Eq mF))))) m :=
        sep_iff.mpr ⟨mA0, mB0, hu0, hd0, rfl, sep_iff.mpr ⟨mE, mR1, hu1, hd1, rfl,
          sep_iff.mpr ⟨mT, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mS, mR3, hu3, hd3, rfl,
            sep_iff.mpr ⟨mTail, mF, hu4, hd4, rfl, rfl⟩⟩⟩⟩⟩
      fperm h0
    obtain ⟨mTail', mTOther, huTO, hdTO, hmTail', _⟩ := sep_iff.mp hTailInM; subst hmTail'
    left; right; dsimp only [lkDecUncondSpec]
    refine ⟨H, LkPersistMap.empty, Eq mB0, hTz1,
      Or.inr (Or.inr ⟨eu, steps, _, hu, hlast, hdrop, fun H' m2 ⟨hle, hwf', hcs'⟩ htz2 => ?_⟩)⟩
    obtain ⟨mA2, mB2, hu2', hd2', hA2, hmB2⟩ := sep_iff.mp htz2; subst hmB2
    have hEnvM' := lkEnvLiveMem_mono_on_slots huEO hdEO hle hcl hcovEnv hEnvM
    have hTailM' := cfg.stTail_mono_on huTO hdTO hle hcl hcovTail hTailM
    have hr3' := sep_iff.mpr ⟨mTail, mF, hu4, hd4, hTailM', hFM⟩
    have hr2' := sep_iff.mpr ⟨mS, mR3, hu3, hd3, hStM, hr3'⟩
    have hr1' := sep_iff.mpr ⟨mT, mR2, hu2, hd2, hTcM, hr2'⟩
    have hrest' := sep_iff.mpr ⟨mE, mR1, hu1, hd1, hEnvM', hr1'⟩
    have htop := sep_iff.mpr ⟨mA2, mB0, hu2', hd2', hA2, hrest'⟩
    exact hQ 1#32 H' m2 hle ⟨hctx, hne8, hwf', hcs', sh, sn, lctxPool, lp, rd, maxRd, fl,
      d1, d2, dn, hk, nm, ds, er, err, dp, hfl,
      liveVLCtxChainIn_mono_on hle hcl hSsh hchain,
      liveLpsIn_mono_on hle hcl hSlp hlp, by fperm htop⟩

/-! ## 3. Direct `LkTwoZoneInv` World Witness for `lk_level_is_equivalent` -/

/-- Explicit universe level (`zero` / `succ^k zero`, with `getLevelOffset = .zero`). -/
@[expose] def lkLevelIsExplicit : LkLevel → Prop
  | .zero => True
  | .succ u => lkLevelIsExplicit u
  | _ => False

theorem lkLevel_isExplicit_props : ∀ {u : LkLevel}, lkLevelIsExplicit u →
    u.getLevelOffset = .zero ∧ u.structHasParam = false ∧ u.structHasMVar = false
  | .zero, _ => ⟨rfl, rfl, rfl⟩
  | .succ u', h => lkLevel_isExplicit_props (u := u') h
  | .max _ _, h | .imax _ _, h | .param _, h | .mvar _, h => False.elim h

private theorem lkLevel_getOffset_le_depth : ∀ u : LkLevel, u.getOffset ≤ u.structDepth
  | .zero => Nat.le_refl 0
  | .succ u => Nat.succ_le_succ (lkLevel_getOffset_le_depth u)
  | .max _ _ | .imax _ _ | .param _ | .mvar _ => Nat.zero_le _

/-- Exhausted `MultiHeapInv` capacity witness (`c0_mheap_malloc` / `lk_alloc_ctor` OOM cleanly). -/
@[expose] def LkMultiNoFreeAlloc (rt : BitVec 64) (regs : List RegionEntry)
    (live : AllocMap) : Prop :=
  ∀ (regs' : List RegionEntry) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64),
    SameRegionsGeom regs regs' → live p = none →
    ¬ (MultiHeapInv rt regs' (live.insert p cap) ⋆ F) m

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h23.1.trans h12.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < r2.length := by rw [h12.1]; exact hi1
  have h1 := h12.2 i hi1 hi2
  have h2 := h23.2 i hi2 hi3
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Immortal full-capacity sub-regime of `LkTwoZoneInv rt H LkPersistMap.empty` (`rc = lkRcStuckSt`
on every live object in `H` and `LkMultiNoFreeAlloc`), directly inhabiting `LkBaseWorld` +
`LkLevelWorldOps` + `LkLevelNormLtOk` + `LkLevelCanonOps` for `"lk_level_is_equivalent"`! -/
@[expose] def LkZoneImmortalFull (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  LkHeapMpzBounded H ∧
  (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt) ∧
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrs dsRest : List (BitVec 64)) (dsCapBytes : Nat),
    addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
    rm.delLen = 0 ∧ rm.delLen ≤ rm.delCap ∧ rm.liveObjs = addrs.length ∧
    (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
    (0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap) ∧
    (∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)) ∧
    (∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap))) ∧
    LkMultiNoFreeAlloc rt regs live ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) m

theorem lkZoneImmortalFull_to_twoZone {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkZoneImmortalFull rt H m) : LkTwoZoneInv rt H LkPersistMap.empty m := by
  rcases h with ⟨_, _, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle, hlo,
    hc0, hcp, hwfO, hld, _, hm⟩
  have h1 : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ emp) m :=
    lkTwoZoneInv_pack_same hnd hdom hdl hdle hlo hc0 hcp hwfO hld (by rw [sep_emp]; fperm hm)
  rw [sep_emp] at h1; exact h1

private theorem lkIncRcN_stuck (hdr : LeanObjHdr) (h : hdr.rc = lkRcStuckSt) :
    lkIncRcN hdr 1 = hdr := by
  unfold lkIncRcN; rw [h]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem lkDecRc1_stuck (hdr : LeanObjHdr) (h : hdr.rc = lkRcStuckSt) :
    lkDecRc1 hdr = hdr := by
  unfold lkDecRc1; rw [h]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem lkRcIsLastRef_stuck : lkRcIsLastRef lkRcStuckSt = false := by decide

private theorem lkZoneImmortalFull_rc_noop {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkZoneImmortalFull rt H ⋆ F) m) (ho : H p = some o) :
    o.hdr.rc = lkRcStuckSt ∧
    ∃ R, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m' → (LkZoneImmortalFull rt H ⋆ F) m' := by
  obtain ⟨mZ, mF, huZF, hdZF, ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes,
    hnd, hdom, hdl, hdle, hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩, hF⟩ := sep_iff.mp hm
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  obtain ⟨mO, mR, huOR, hdOR, hO, hR⟩ := sep_iff.mp (by fperm hmZ :
    (lkHeapObjsMem H addrs ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes)) mZ)
  obtain ⟨RO, hRO, hrepO⟩ := lkHeapObjsMem_replace (o' := o) hnd hmem ho hO
  dsimp only [LkHeapObj.atPtr] at hRO
  have hcomb : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mR ⋆ F)) m := by
    have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF,
      sep_iff.mpr ⟨mO, mR, huOR, hdOR, hRO, rfl⟩, hF⟩
    fperm h0
  refine ⟨hst p o ho, o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mR ⋆ F, hcomb, fun m' hm' => ?_⟩
  have h1 : (((o.atPtr p ⋆ RO) ⋆ Eq mR) ⋆ F) m' := by dsimp only [LkHeapObj.atPtr]; fperm hm'
  obtain ⟨mZ', mF', hu', hd', hZ', hF'⟩ := sep_iff.mp h1
  obtain ⟨mO', mR', hu2, hd2, hO', hmR'⟩ := sep_iff.mp hZ'; subst hmR'
  have hO'2 := hrepO mO' hO'
  have hinsSelf : H.insert p o = H := by
    funext q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, ho]
    · simp [LkHeapMap.insert, hqp]
  rw [hinsSelf] at hO'2
  have hmZ' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) mZ' := by
    have hc := sep_iff.mpr ⟨mO', mR, hu2, hd2, hO'2, hR⟩; fperm hc
  exact sep_iff.mpr ⟨mZ', mF', hu', hd',
    ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle, hlo,
      hc0, hcp, hwfO, hld, hnf, hmZ'⟩, hF'⟩

private theorem lkZoneImmortalFull_inc {rt p : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hval : LkLiveObjAt H p) (hm : (LkZoneImmortalFull rt H ⋆ F) m)
    (hQ : ∀ m', (LkZoneImmortalFull rt H ⋆ F) m' → Q () m') :
    lkIncSpec (p, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]; exact hQ m hm
  · rw [ite_eq_right hskip]
    rcases hval with h0 | hsc | ⟨o, ho⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · obtain ⟨hst, R, hR, hrep⟩ := lkZoneImmortalFull_rc_noop hm ho
      exact ⟨o.hdr, R, hR, fun m' hm' =>
        hQ m' (hrep m' (lkIncRcN_stuck o.hdr hst ▸ hm'))⟩

private theorem lkZoneImmortalFull_dec {rt p : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hval : LkLiveObjAt H p) (hm : (LkZoneImmortalFull rt H ⋆ F) m)
    (hQ : ∀ r m', (LkZoneImmortalFull rt H ⋆ F) m' → Q (r, ()) m') :
    lkDecCoreSpec (rt, p, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]; exact hQ 0#32 m hm
  · rw [ite_eq_right hskip]
    rcases hval with h0 | hsc | ⟨o, ho⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · obtain ⟨hst, R, hR, hrep⟩ := lkZoneImmortalFull_rc_noop hm ho
      exact ⟨o.hdr, R, by rw [hst]; exact lkRcIsLastRef_stuck, hR, fun m' hm' =>
        hQ 0#32 m' (hrep m' (lkDecRc1_stuck o.hdr hst ▸ hm'))⟩

/-- Concrete `LkBaseWorld` inhabitant directly over `LkZoneImmortalFull rt H` (a sub-regime of
`LkTwoZoneInv rt H LkPersistMap.empty`)! -/
@[expose] def lkTwoZoneExpWorld (rt pool : BitVec 64) (H : LkHeapMap) :
    LkBaseWorld rt pool Unit where
  Inv _ ext m := ext = AllocMap.empty ∧ LkZoneImmortalFull rt H m
  Step _ _ := True
  step_refl _ := trivial
  step_trans _ _ := trivial
  RealN _ nm p := LiveNameIn H p nm
  RealL _ u p := LiveLevelIn H p u ∧ lkLevelIsExplicit u ∧ u.DepthBounded
  RealE _ _ _ := False
  RealLList _ us p :=
    LkListRealizes H LkPersistMap.empty
      (fun u q => LiveLevelIn H q u ∧ lkLevelIsExplicit u ∧ u.DepthBounded) us p
  RealNList _ ns p := ns = [] ∧ p = 1#64
  ValidObj _ p := LkLiveObjAt H p
  valid_zero _ := Or.inl rfl
  valid_scalar h := Or.inr (Or.inl h)
  valid_mono _ h := h
  valid_of_realN h := liveNameIn_liveObjAt h
  valid_of_realL h := liveLevelIn_liveObjAt h.1
  valid_of_realE h := False.elim h
  valid_of_realLList := by
    intro _ us p hus; cases us with
    | nil => rw [hus]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases hus with ⟨_, _, hc, _⟩; obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some_c hc
      exact Or.inr (Or.inr ⟨o, ho⟩)
  valid_of_realNList h := by rw [h.2]; exact Or.inr (Or.inl (by decide))
  realE_det h := False.elim h
  realN_mono _ h := h
  realL_mono _ h := h
  realE_mono _ h := h
  realLList_mono _ h := h
  realNList_mono _ h := h
  malloc_ok := by
    intro _ ext sz F m Q X hm hQ
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes,
      hnd, hdom, hdl, hdle, hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩, hF⟩ := sep_iff.mp hm
    have hpack : (MultiHeapInv rt regs live ⋆
        (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
         lkHeapObjsMem H addrs ⋆ F)) m := by
      have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0
    dsimp only [c0MheapMallocSpec]
    refine ⟨regs, live, _, hpack, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, _, hnone, hm'⟩
    · have hsub : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) ⋆ F) m' := by fperm hm'
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
      exact hQ 0#64 m' (Or.inl ⟨rfl, sep_iff.mpr ⟨ma, mb, hua, hda,
        ⟨rfl, hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle, hlo,
          hc0, hcp, hwfO, hld, hnf, hma⟩, hmb⟩⟩)
    · exact False.elim (hnf regs' p cap (region p cap ⋆ lkRtMetaMem rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F) m' hgeom hnone
        (by fperm hm'))
  realloc_ok := by
    intro _ ext p _ _ _ _ _ _ _ hext _ _ hm _
    obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ := sep_iff.mp hm1
    simp [AllocMap.empty] at hext
  free_ok := by
    intro _ ext p _ _ _ _ _ _ hext hm _
    obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ := sep_iff.mp hm1
    simp [AllocMap.empty] at hext
  inc_ok := by
    intro _ ext p F m Q X hval hm hQ
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hZ⟩, hF⟩ := sep_iff.mp hm
    exact lkZoneImmortalFull_inc hval (sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hZ, hF⟩) fun m' hm' => by
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm'
      exact hQ () m' trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩)
  dec_ok := by
    intro _ ext p F m Q X hval hm hQ
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hZ⟩, hF⟩ := sep_iff.mp hm
    exact lkZoneImmortalFull_dec hval (sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hZ, hF⟩) fun r m' hm' => by
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm'
      exact hQ r () m' trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩)

private theorem lkZoneImmortalFull_split {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {ext : AllocMap} {m : Mem 64}
    (hm : ((lkTwoZoneExpWorld rt 0#64 H).Inv () ext ⋆ F) m) :
    ext = AllocMap.empty ∧ LkHeapMpzBounded H ∧ LkHeapWf H ∧
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        ((lkTwoZoneExpWorld rt 0#64 H).Inv () AllocMap.empty ⋆ F) m') := by
  obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes,
    hnd, hdom, hdl, hdle, hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩, hF⟩ := sep_iff.mp hm
  have hwfH : LkHeapWf H := fun q o hq => ⟨(hwfO q o hq).1, (hwfO q o hq).2.1⟩
  obtain ⟨mA, mR, huR, hdR, hA, hR⟩ := sep_iff.mp (by
    have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0 :
    (MultiHeapInv rt regs live ⋆
      (lkHeapObjsMem H addrs ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆ F)) m)
  refine ⟨rfl, hmpz, hwfH, regs, live, addrs, mR, _, hnd, hdom,
    fun q o hq => (hwfO q o hq).2.2.2.2.2.1, sep_iff.mpr ⟨mA, mR, huR, hdR, hA, rfl⟩,
    by fperm hR, fun regs' m' hgeom hm' => ?_⟩
  obtain ⟨mA', mR', hu', hd', hA', hmR'⟩ := sep_iff.mp hm'; subst hmR'
  have hsub : ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) ⋆ F) m' := by
    have hc := sep_iff.mpr ⟨mA', mR, hu', hd', hA', hR⟩; fperm hc
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
  have hnf' : LkMultiNoFreeAlloc rt regs' live := fun r2 p cap F2 m2 hg2 =>
    hnf r2 p cap F2 m2 (sameRegionsGeom_trans hgeom hg2)
  exact sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨rfl, hmpz, hst, regs', live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle, hlo,
      hc0, hcp, hwfO, hld, hnf', hma⟩, hmb⟩

private theorem lkZoneImmortalFull_liveHeapInv {rt : BitVec 64} {H : LkHeapMap}
    {F : Mem 64 → Prop} {ext : AllocMap} {m : Mem 64}
    (hm : ((lkTwoZoneExpWorld rt 0#64 H).Inv () ext ⋆ F) m) :
    ext = AllocMap.empty ∧ LkHeapMpzBounded H ∧ LkHeapWf H ∧
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  obtain ⟨rfl, hmpz, hwfH, _, _, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, _⟩ :=
    lkZoneImmortalFull_split hm
  exact ⟨rfl, hmpz, hwfH, addrs, F0 ⋆ _, hnd, hdom, hwfO,
    by have h := sep_lift_mid hLift hR; fperm h⟩

private theorem lkHeapObjsMem_obj_at {H : LkHeapMap} {addrs : List (BitVec 64)} {p : BitVec 64}
    {o : LkHeapObj} {F0 : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o0, H q = some o0) ↔ q ∈ addrs)
    (ho : H p = some o) (hm : (lkHeapObjsMem H addrs ⋆ F0) m) :
    ∃ R, (o.atPtr p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨R0, hR0, _⟩ := lkHeapObjsMem_replace (o' := o) hnd ((hdom p).mp ⟨o, ho⟩) ho h1
  exact ⟨R0 ⋆ F0, by have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hR0, h2⟩; fperm h0⟩

private theorem lkZoneImmortalFull_levelMemAt {rt : BitVec 64} {H : LkHeapMap}
    {F : Mem 64 → Prop} {ext : AllocMap} {m : Mem 64} {u : LkLevel} {p : BitVec 64}
    (hm : ((lkTwoZoneExpWorld rt 0#64 H).Inv () ext ⋆ F) m) (hu : LiveLevelIn H p u) :
    lkLevelMemAt (LiveNatIn H) m u p := by
  obtain ⟨_, _, _, addrs, _, _, hdom, hwfO, hObjs⟩ := lkZoneImmortalFull_liveHeapInv hm
  exact lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu

private theorem lkZoneImmortalFull_levelDataAt {rt : BitVec 64} {H : LkHeapMap}
    {F : Mem 64 → Prop} {ext : AllocMap} {m : Mem 64} {u : LkLevel} {p : BitVec 64}
    (hm : ((lkTwoZoneExpWorld rt 0#64 H).Inv () ext ⋆ F) m) (hu : LiveLevelIn H p u) :
    lkLevelDataAt p u.data m := by
  have hL := lkZoneImmortalFull_levelMemAt hm hu
  cases u with
  | zero => rw [hL]; dsimp only [lkLevelDataAt]; rw [ite_eq_left (by decide)]; rfl
  | succ _ | param _ | mvar _ =>
    rcases hL with ⟨hns, hdr, xp, R, _, ho, hm', _⟩
    dsimp only [lkLevelDataAt]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, R ⋆ cell64 (p + 8#64) xp, ?_⟩
    rw [ho]
    rw [show p + 8#64 + ((1#8 : BitVec 8).setWidth 64 <<< 3) = p + 16#64 by
      rw [show ((1#8 : BitVec 8).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl]
    fperm hm'
  | max _ _ | imax _ _ =>
    rcases hL with ⟨hns, hdr, xp, yp, R, _, ho, hm', _, _⟩
    dsimp only [lkLevelDataAt]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, R ⋆ cell64 (p + 8#64) xp ⋆ cell64 (p + 16#64) yp, ?_⟩
    rw [ho]
    rw [show p + 8#64 + ((2#8 : BitVec 8).setWidth 64 <<< 3) = p + 24#64 by
      rw [show ((2#8 : BitVec 8).setWidth 64 <<< 3) = 16#64 by decide, BitVec.add_assoc]; rfl]
    fperm hm'

private theorem lkZoneImmortalFull_oom_repack {rt : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hmpz : LkHeapMpzBounded H) (hst : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt)
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdl : rm.delLen = 0) (hdle : rm.delLen ≤ rm.delCap) (hlo : rm.liveObjs = addrs.length)
    (hc0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcp : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hwfO : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hld : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨
        ∃ q0 o lcap, H q0 = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hnf : LkMultiNoFreeAlloc rt regs live)
    (hm1 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F)) m1) :
    (LkZoneImmortalFull rt H ⋆ F) m1 := by
  have h0 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) ⋆ F) m1 := by fperm hm1
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle, hlo,
      hc0, hcp, hwfO, hld, hnf, hma⟩, hmb⟩

/-- Concrete `LkLevelWorldOps` inhabitant directly over `lkTwoZoneExpWorld rt pool H`! -/
theorem lkTwoZoneExpLevelWorldOps (rt pool : BitVec 64) (H : LkHeapMap) :
    LkLevelWorldOps (lkTwoZoneExpWorld rt pool H) where
  level_zero_ok _ :=
    ⟨rfl, trivial, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  level_zero_iff := by
    intro _ u p ⟨hu, _, _⟩
    cases u with
    | zero => rw [hu]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
    | succ _ | param _ | mvar _ =>
      rcases hu with ⟨_, hc, _⟩; obtain ⟨_, hns, _⟩ := liveCtor_heap_some_c hc
      exact ⟨⟨(fun h => by subst h; exact absurd hns (by decide)), (fun h => nomatch h)⟩,
        ⟨(fun h => by rw [hns] at h; cases h), (fun h => nomatch h)⟩⟩
    | max _ _ | imax _ _ =>
      rcases hu with ⟨_, _, hc, _⟩; obtain ⟨_, hns, _⟩ := liveCtor_heap_some_c hc
      exact ⟨⟨(fun h => by subst h; exact absurd hns (by decide)), (fun h => nomatch h)⟩,
        ⟨(fun h => by rw [hns] at h; cases h), (fun h => nomatch h)⟩⟩
  list_level_nil_ok _ := rfl
  list_level_nil_iff := by
    intro _ us p hus; cases us with
    | nil => rw [hus]; exact ⟨fun _ => rfl, fun _ => by decide⟩
    | cons _ _ =>
      rcases hus with ⟨_, _, hc, _⟩; obtain ⟨_, hns, _⟩ := liveCtor_heap_some_c hc
      exact ⟨(fun h => by rw [hns] at h; cases h), (fun h => nomatch h)⟩
  list_name_nil_iff h := by rw [h.2]; exact ⟨fun _ => h.1, fun _ => by decide⟩
  level_tag_ok := by
    intro _ ext u p F m Q X ⟨hu, _, _⟩ hm hQ
    have hL := lkZoneImmortalFull_levelMemAt (hm := hm) hu
    dsimp only [lkObjTagSpec]
    cases u with
    | zero => rw [hL, ite_eq_left (by decide)]; exact hQ
    | succ _ | param _ | mvar _ =>
      rcases hL with ⟨hns, hdr, _, R, ht, _, hm', _⟩
      rw [ite_eq_right (by simp [hns])]; exact ⟨hdr, _, by fperm hm', by rw [ht]; exact hQ⟩
    | max _ _ | imax _ _ =>
      rcases hL with ⟨hns, hdr, _, _, R, ht, _, hm', _, _⟩
      rw [ite_eq_right (by simp [hns])]; exact ⟨hdr, _, by fperm hm', by rw [ht]; exact hQ⟩
  level_has_param_ok := by
    intro _ ext u p F m Q X ⟨hu, _, hdb⟩ hm hQ
    dsimp only [lkLevelHasParamSpec]
    have hda := lkZoneImmortalFull_levelDataAt (hm := hm) hu
    dsimp only [lkLevelDataSpec]
    dsimp only [lkLevelDataAt] at hda
    by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at hda ⊢
      rw [← hda, (lkLevel_data_invariant u hdb).2.1]; exact hQ
    · rw [ite_eq_right hsc] at hda ⊢
      obtain ⟨hdr, R, hR⟩ := hda
      refine ⟨hdr, u.data, R, hR, ?_⟩
      rw [(lkLevel_data_invariant u hdb).2.1]; exact hQ
  level_is_one_ok := fun ⟨hu, _, _⟩ hm hQ =>
    ⟨LiveNatIn H, _, lkZoneImmortalFull_levelMemAt (hm := hm) hu, hQ⟩
  level_is_already_norm_cheap_ok := fun ⟨hu, _, _⟩ hm hQ =>
    ⟨LiveNatIn H, _, lkZoneImmortalFull_levelMemAt (hm := hm) hu, hQ⟩
  level_get_offset_ok := fun ⟨hu, _, _⟩ hm hlt hQ =>
    ⟨LiveNatIn H, _, hlt, lkZoneImmortalFull_levelMemAt (hm := hm) hu, hQ⟩
  level_get_level_offset_ok := by
    intro _ ext u p F m Q X ⟨hu, hexp, _⟩ hm hQ
    refine ⟨LiveNatIn H, u, lkZoneImmortalFull_levelMemAt (hm := hm) hu, fun bp hbp => ?_⟩
    have hz := (lkLevel_isExplicit_props hexp).1
    rw [hz] at hbp
    exact hQ bp ⟨by rw [hz]; exact hbp, by rw [hz]; trivial,
      by rw [hz]; unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  level_succ_arg_ok := by
    intro _ ext u p F m Q X ⟨hu, hexp, hdb⟩ hm hQ
    rcases hu with ⟨up, hc, hu'⟩
    have hdb' : u.DepthBounded := by
      unfold LkLevel.DepthBounded at hdb ⊢; dsimp only [LkLevel.structDepth] at hdb; omega
    obtain ⟨_, _, _, addrs, _, hnd, hdom, _, hObjs⟩ := lkZoneImmortalFull_liveHeapInv (hm := hm)
    obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_heap_some_c hc
    obtain ⟨F1, h1⟩ := lkHeapObjsMem_obj_at hnd hdom ho hObjs
    dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1; dsimp only [LkObjPayload.atPtr] at h1
    rw [array64_cons, array64_nil] at h1
    have h0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
      rw [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
    exact ⟨up, _, by rw [h0]; fperm h1, hQ up ⟨hu', hexp, hdb'⟩⟩
  level_max_lhs_ok h := h.2.1.elim
  level_max_rhs_ok h := h.2.1.elim
  level_imax_lhs_ok h := h.2.1.elim
  level_imax_rhs_ok h := h.2.1.elim
  level_param_name_ok h := h.2.1.elim
  list_level_hd_ok := by
    intro _ ext u us p F m Q X hus hm hQ
    rcases hus with ⟨hp, tp, hc, hu, _⟩
    obtain ⟨_, _, _, addrs, _, hnd, hdom, _, hObjs⟩ := lkZoneImmortalFull_liveHeapInv (hm := hm)
    obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_heap_some_c hc
    obtain ⟨F1, h1⟩ := lkHeapObjsMem_obj_at hnd hdom ho hObjs
    dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1; dsimp only [LkObjPayload.atPtr] at h1
    rw [array64_cons, array64_cons, array64_nil] at h1
    have h0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
      rw [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
    exact ⟨hp, _, by rw [h0]; fperm h1, hQ hp hu⟩
  list_level_tl_ok := by
    intro _ ext u us p F m Q X hus hm hQ
    rcases hus with ⟨hp, tp, hc, _, htl⟩
    obtain ⟨_, _, _, addrs, _, hnd, hdom, _, hObjs⟩ := lkZoneImmortalFull_liveHeapInv (hm := hm)
    obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_heap_some_c hc
    obtain ⟨F1, h1⟩ := lkHeapObjsMem_obj_at hnd hdom ho hObjs
    dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1; dsimp only [LkObjPayload.atPtr] at h1
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h1
    have hoff1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
      rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc]; rfl
    exact ⟨tp, _, by rw [hoff1]; fperm h1, hQ tp htl⟩
  list_name_hd_ok h := nomatch h.1
  list_name_tl_ok h := nomatch h.1
  level_lookup_param_ok := by
    intro _ ext ps vs nm psp vsp nmp F m Q X ⟨hps, hpsp⟩ hvs hnm hm hQ
    subst hps; subst hpsp
    obtain ⟨_, hmpz, hwfH, addrs, _, hnd, hdom, hwfO, hObjs⟩ :=
      lkZoneImmortalFull_liveHeapInv (hm := hm)
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hObjs
    have hvsM : lkListMemAt (fun q u => lkLevelMemAt (LiveNatIn H) m u q) m vs vsp :=
      lkHeapObjsMem_to_listMemAt hdom hwfO hObjs
        (fun q u hu => lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu.1) hvs
    exact ⟨LiveNatIn H, [], vs, nm, hNC, lkNameMemDet_of_nat_det hNC.2, rfl, hvsM,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs hnm, hQ 0#64 rfl⟩
  level_eq_ok := by
    intro _ ext u v up vp F m Q X ⟨hu, _, _⟩ ⟨hv, _, _⟩ hm hQ
    obtain ⟨rfl, hmpz, hwfH, regs, live, addrs, mR, _, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkZoneImmortalFull_split (hm := hm)
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hR
    exact ⟨LiveNatIn H, u, v, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hR hv,
      fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩
  level_subsumes_ok := by
    intro _ ext u v up vp F m Q X ⟨hu, _, hdbu⟩ ⟨hv, _, hdbv⟩ hm hQ
    obtain ⟨rfl, hmpz, hwfH, regs, live, addrs, mR, _, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkZoneImmortalFull_split (hm := hm)
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hR
    have huM := lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu
    have hvM := lkHeapObjsMem_to_levelMemAt hdom hwfO hR hv
    have hLD := lkLevelMemDet_of_nat_det (m := mR) hNC.2
    have hOffLt : ∀ w : LkLevel, w.DepthBounded → w.getOffset < 2 ^ 64 := fun w hw => by
      have h1 := lkLevel_getOffset_le_depth w
      unfold LkLevel.DepthBounded lkLevelMaxDepth at hw; omega
    exact ⟨LiveNatIn H, u, v, regs, live, mR, hOffLt u hdbu, hOffLt v hdbv,
      hLift, hNC, hLD, huM, hvM,
      fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩
  level_is_never_zero_ok := by
    intro _ ext u up F m Q X ⟨hu, _, _⟩ hm hQ
    obtain ⟨rfl, _, _, regs, live, addrs, mR, _, _, hdom, hwfO, hLift, hR, hRep⟩ :=
      lkZoneImmortalFull_split (hm := hm)
    exact ⟨LiveNatIn H, u, regs, live, mR, hLift, lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu,
      fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩
  level_mk_succ_ok := by
    intro _ ext u up F m Q X ⟨hu, _, _⟩ hm hQ
    dsimp only [lkLevelMkSuccSpec]
    refine ⟨u.data, lkZoneImmortalFull_levelDataAt (hm := hm) hu, ?_⟩
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hZ⟩, hF⟩ := sep_iff.mp hm
    have hOom : ∀ m1, (LkZoneImmortalFull rt H ⋆ F) m1 →
        lkDecCoreSpec (rt, up, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False) :=
      fun m1 hm1 => lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hu) hm1 fun _ m2 hm2 => by
        obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm2
        exact hQ 0#64 () m2 trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩) (Or.inl rfl)
    by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth u.data + 1
    · rw [ite_eq_left hbig]; exact hOom m (sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hZ, hF⟩)
    · rw [ite_eq_right hbig]
      rcases hZ with ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle,
        hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩
      refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F,
        by have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0,
        fun m1 _ hm1 => hOom m1 (lkZoneImmortalFull_oom_repack hmpz hst hnd hdom hdl hdle hlo
          hc0 hcp hwfO hld hnf hm1),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, hnone, hm'⟩ =>
          False.elim (hnf regs' p cap (lkRtMetaMem rt _ ⋆ LeanObjHdr.bytesRep.atPtr p _ ⋆
            cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _ ⋆ region (p + 24#64) (cap - 24) ⋆
            lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F) m' hgeom hnone
            (by fperm hm'))⟩
  level_mk_max_raw_ok := by
    intro _ ext u v up vp F m Q X ⟨hu, _, _⟩ ⟨hv, _, _⟩ hm hQ
    dsimp only [lkLevelMkMaxRawSpec, lkLevelMkBinSpec]
    refine ⟨u.data, v.data, lkZoneImmortalFull_levelDataAt (hm := hm) hu,
      lkZoneImmortalFull_levelDataAt (hm := hm) hv, ?_⟩
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hZ⟩, hF⟩ := sep_iff.mp hm
    have hOom : ∀ m1, (LkZoneImmortalFull rt H ⋆ F) m1 →
        lkDecCoreSpec (rt, up, ()) m1
          (fun _ m2 => lkDecCoreSpec (rt, vp, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := fun m1 hm1 =>
      lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hu) hm1 fun _ m2 hm2 =>
        lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hv) hm2 fun _ m3 hm3 => by
          obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm3
          exact hQ 0#64 () m3 trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩) (Or.inl rfl)
    by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth u.data) (lkLvlDataDepth v.data) + 1
    · rw [ite_eq_left hbig]; exact hOom m (sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hZ, hF⟩)
    · rw [ite_eq_right hbig]
      rcases hZ with ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle,
        hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩
      refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F,
        by have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0,
        fun m1 _ hm1 => hOom m1 (lkZoneImmortalFull_oom_repack hmpz hst hnd hdom hdl hdle hlo
          hc0 hcp hwfO hld hnf hm1),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, hnone, hm'⟩ =>
          False.elim (hnf regs' p cap (lkRtMetaMem rt _ ⋆ LeanObjHdr.bytesRep.atPtr p _ ⋆
            cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆
            region (p + 32#64) (cap - 32) ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
            lkHeapObjsMem H addrs ⋆ F) m' hgeom hnone (by fperm hm'))⟩
  level_mk_imax_raw_ok := by
    intro _ ext u v up vp F m Q X ⟨hu, _, _⟩ ⟨hv, _, _⟩ hm hQ
    dsimp only [lkLevelMkIMaxRawSpec, lkLevelMkBinSpec]
    refine ⟨u.data, v.data, lkZoneImmortalFull_levelDataAt (hm := hm) hu,
      lkZoneImmortalFull_levelDataAt (hm := hm) hv, ?_⟩
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hZ⟩, hF⟩ := sep_iff.mp hm
    have hOom : ∀ m1, (LkZoneImmortalFull rt H ⋆ F) m1 →
        lkDecCoreSpec (rt, up, ()) m1
          (fun _ m2 => lkDecCoreSpec (rt, vp, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := fun m1 hm1 =>
      lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hu) hm1 fun _ m2 hm2 =>
        lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hv) hm2 fun _ m3 hm3 => by
          obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm3
          exact hQ 0#64 () m3 trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩) (Or.inl rfl)
    by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth u.data) (lkLvlDataDepth v.data) + 1
    · rw [ite_eq_left hbig]; exact hOom m (sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hZ, hF⟩)
    · rw [ite_eq_right hbig]
      rcases hZ with ⟨hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hdom, hdl, hdle,
        hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩
      refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F,
        by have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0,
        fun m1 _ hm1 => hOom m1 (lkZoneImmortalFull_oom_repack hmpz hst hnd hdom hdl hdle hlo
          hc0 hcp hwfO hld hnf hm1),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, hnone, hm'⟩ =>
          False.elim (hnf regs' p cap (lkRtMetaMem rt _ ⋆ LeanObjHdr.bytesRep.atPtr p _ ⋆
            cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆
            region (p + 32#64) (cap - 32) ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
            lkHeapObjsMem H addrs ⋆ F) m' hgeom hnone (by fperm hm'))⟩
  level_mk_param_ok := by
    intro _ ext nm np F m Q X hnm hm hQ
    dsimp only [lkLevelMkParamSpec, lkLevelMkNameLeafSpec]
    obtain ⟨_, _, _, addrs, _, _, hdom, hwfO, hObjs⟩ := lkZoneImmortalFull_liveHeapInv (hm := hm)
    have hnmH : lkNameHashAt np nm.hash m := by
      have hN := lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs hnm
      cases nm with
      | anonymous => rw [hN]; dsimp only [lkNameHashAt]; rw [ite_eq_left (by decide)]; rfl
      | str _ _ | num _ _ =>
        rcases hN with ⟨hns, _, _, _, R, _, hm', _⟩
        dsimp only [lkNameHashAt]; rw [ite_eq_right (by simp [hns])]; exact ⟨_, by fperm hm'⟩
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hmpz, hst, regs, live, rm, addrs0, dsRest, dsCapBytes,
      hnd, hdom0, hdl, hdle, hlo, hc0, hcp, hwfO0, hld, hnf, hmZ⟩, hF⟩ := sep_iff.mp hm
    refine ⟨nm.hash, regs, live, rm,
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs0 ⋆ F,
      hnmH, by have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0,
      fun m1 _ hm1 => lkZoneImmortalFull_dec (liveNameIn_liveObjAt hnm)
        (lkZoneImmortalFull_oom_repack hmpz hst hnd hdom0 hdl hdle hlo hc0 hcp hwfO0 hld hnf hm1)
        fun _ m2 hm2 => by
          obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm2
          exact hQ 0#64 () m2 trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩)
            (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, hnone, hm'⟩ =>
        False.elim (hnf regs' p cap (lkRtMetaMem rt _ ⋆ LeanObjHdr.bytesRep.atPtr p _ ⋆
          cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ region (p + 24#64) (cap - 24) ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs0 ⋆ F) m' hgeom hnone
          (by fperm hm'))⟩
  list_cons_level_ok := by
    intro _ ext u us up usp F m Q X hu hus hm hQ
    dsimp only [lkListConsSpec]
    obtain ⟨mZ, mF, huZF, hdZF, ⟨rfl, hmpz, hst, regs, live, rm, addrs, dsRest, dsCapBytes,
      hnd, hdom, hdl, hdle, hlo, hc0, hcp, hwfO, hld, hnf, hmZ⟩, hF⟩ := sep_iff.mp hm
    have hvalUs : LkLiveObjAt H usp := (lkTwoZoneExpWorld rt pool H).valid_of_realLList hus
    refine ⟨regs, live, rm, lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F,
      by have h0 := sep_iff.mpr ⟨mZ, mF, huZF, hdZF, hmZ, hF⟩; fperm h0,
      fun m1 _ hm1 => lkZoneImmortalFull_dec (liveLevelIn_liveObjAt hu.1)
        (lkZoneImmortalFull_oom_repack hmpz hst hnd hdom hdl hdle hlo hc0 hcp hwfO hld hnf hm1)
        fun _ m2 hm2 => lkZoneImmortalFull_dec hvalUs hm2 fun _ m3 hm3 => by
          obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm3
          exact hQ 0#64 () m3 trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, hma⟩, hmb⟩)
            (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, hnone, hm'⟩ =>
        False.elim (hnf regs' p cap (lkRtMetaMem rt _ ⋆ LeanObjHdr.bytesRep.atPtr p _ ⋆
          cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) usp ⋆ region (p + 24#64) (cap - 24) ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆ F) m' hgeom hnone
          (by fperm hm'))⟩

/-- Concrete `LkLevelNormLtOk` directly over `lkTwoZoneExpWorld rt pool H`! -/
theorem lkTwoZoneExp_normLtOk (rt pool : BitVec 64) (H : LkHeapMap) :
    LkLevelNormLtOk (lkTwoZoneExpWorld rt pool H) := by
  intro _ ext u v up vp F m Q X ⟨hu, _, _⟩ ⟨hv, _, _⟩ hm hQ
  obtain ⟨rfl, hmpz, hwfH, regs, live, addrs, mR, _, hnd, hdom, hwfO, hLift, hR, hRep⟩ :=
    lkZoneImmortalFull_split (hm := hm)
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hR
  exact ⟨LiveNatIn H, u, v, regs, live, mR, hLift, hNC, lkNameMemDet_of_nat_det hNC.2,
    lkLevelMemDet_of_nat_det hNC.2, lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hv,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

/-- Concrete `LkLevelCanonOps` directly over `lkTwoZoneExpWorld rt pool H`! -/
theorem lkTwoZoneExp_canonOps (rt pool : BitVec 64) (H : LkHeapMap) :
    LkLevelCanonOps (lkTwoZoneExpWorld rt pool H) where
  level_mvar_name_ok h := h.2.1.elim
  name_ne_zero := by
    intro _ nm np hnm; cases nm with
    | anonymous => rw [hnm]; decide
    | str _ _ | num _ _ => rcases hnm with ⟨_, _, hc, _⟩; exact (liveCtor_heap_some_c hc).1
  name_eq_ok := by
    intro _ ext na nb pa pb F m Q X ha hb hm hQ
    obtain ⟨_, hmpz, hwfH, addrs, _, hnd, hdom, hwfO, hObjs⟩ :=
      lkZoneImmortalFull_liveHeapInv (hm := hm)
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpz hObjs
    exact ⟨LiveNatIn H, na, nb, hNC, lkNameMemDet_of_nat_det hNC.2,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs ha,
      lkHeapObjsMem_to_nameMemAt hdom hwfO hObjs hb, hQ⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkLiveObjAt
#assert_std3 LkDecNonFreeAt
#assert_std3 lkLiveObjAt_mono_on
#assert_std3 lkLiveObjAt_mono
#assert_std3 liveStrIn_liveObjAt
#assert_std3 liveNatIn_liveObjAt
#assert_std3 liveNameIn_liveObjAt
#assert_std3 liveLpsIn_liveObjAt
#assert_std3 liveLevelIn_liveObjAt
#assert_std3 liveLitIn_liveObjAt
#assert_std3 liveExprIn_liveObjAt
#assert_std3 liveCInfoIn_liveObjAt
#assert_std3 liveVLCtxChainIn_liveObjAt
#assert_std3 lkLiveObjAt_ne_of_fresh
#assert_std3 lkRcIsLastRef_lkIncRcN1
#assert_std3 lkDecNonFreeAt_incAtN1
#assert_std3 lkTcFieldsMem
#assert_std3 lkTcStateHdrMem
#assert_std3 LkHeapNoDangling
#assert_std3 LkHeapTcWf
#assert_std3 LkEnvSlotsCov
#assert_std3 lkEnvSlotsCov_univ
#assert_std3 LkTcRootsCov
#assert_std3 lkTcRootsCov_univ
#assert_std3 lkEnvLiveMem_mono_on_slots
#assert_std3 lkEnvSlotsCov_of_fresh
#assert_std3 lkTcRootsCov_of_fresh
#assert_std3 lkFreshInsert_closed_and_unref
#assert_std3 LkUnivTcCfg
#assert_std3 lkUnivTcZoneInv
#assert_std3 lkUnivTcZoneInv_liveHeapInv
#assert_std3 lkUnivTcZoneInv_heapWf
#assert_std3 lkUnivTcZoneInv_liveVLCtxIn
#assert_std3 lkTcTailFrame_extract_cov
#assert_std3 lkUnivTcZoneInv_mono_on
#assert_std3 lkUnivTcZoneInv_mono
#assert_std3 lkHeapTcWf_of_rcOnly
#assert_std3 lkHeapTcWf_incAtN
#assert_std3 lkHeapTcWf_decSharedAt
#assert_std3 lkObjCsSzWf_incAtN
#assert_std3 lkObjCsSzWf_decSharedAt
#assert_std3 lkHeapTcWf_of_fresh_insert
#assert_std3 lkTwoZoneInv_of_heapZone
#assert_std3 lkTwoZoneInv_unpack
#assert_std3 lkTwoZoneInv_pack_same
#assert_std3 lkTwoZoneInv_inc_step
#assert_std3 lkTwoZoneInv_dec_nonfree_step
#assert_std3 lkTwoZoneInv_alloc_obj
#assert_std3 sep_lift_mid
#assert_std3 lkUnivTcZoneInv_split_multiHeap
#assert_std3 lkUnivTcZoneInv_objs_mem
#assert_std3 lkUnivTcZoneInv_repack
#assert_std3 lkUnivTcZoneInv_fresh_cov
#assert_std3 LkDecOomSafeOn
#assert_std3 lkDecOomSafeOn_of_nonfree
#assert_std3 lkDecOomSafeOn_fresh_1child
#assert_std3 lkUnivTcZoneInv_dec_oom_step
#assert_std3 lkLevelIsExplicit
#assert_std3 lkLevel_isExplicit_props
#assert_std3 LkMultiNoFreeAlloc
#assert_std3 LkZoneImmortalFull
#assert_std3 lkZoneImmortalFull_to_twoZone
#assert_std3 lkTwoZoneExpWorld
#assert_std3 lkTwoZoneExpLevelWorldOps
#assert_std3 lkTwoZoneExp_normLtOk
#assert_std3 lkTwoZoneExp_canonOps

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
