/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tracked-`LkHeapMap` Live-Object Heap Denotation (`SingleFile/UnivHeapDen`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
all public decls, `0` `sorry`) concrete live-object heap interface unifying
`DeclCicBridgeCore.LkHeapDen` and `EngineWpFullCic.TcDen` (`LkTcDen`) for universal `SingleFile`
soundness:

- **Tracked `LkHeapMap` Denotations (ZERO raw-memory unaligned scanning):**
  `Live{Name,Lps,Level,Lit,Expr,CInfo,Decl,Nat,Str}In (H : LkHeapMap)` reuse `Core.Spec` /
  `Env.Spec` `Realizes H LkPersistMap.empty` directly, separated by `⋆` (`LkLiveHeapInvCore rt H`)
  from mutable `LkEnv`, `LkAddDeclTcOps` (`opsPtr + 48`), `cvalPtr`, and `MultiHeap` metadata so
  non-`H` C0 mutations preserve EVERY `Live*In H p v` identically (`rfl`).
- **No Leak-Freedom Required + Constructor `m_cs_sz` Invariant:**
  `LkLiveHeapInv rt H m := ∃ F, (LkLiveHeapInvCore rt H ⋆ F) m` permits arbitrary leaked
  temporaries in `F` and tracks `LkObjCsSzWf o` (`8 + objs.length * 8 + sc.length ≤ csSz ≤ cap`).
- **Footprint-Scoped Monotonicity (`LkHeapLeOn S H H'`, `LkHeapLe H H'`):**
  Preserves tags, `m_other`, `m_cs_sz`, and payloads on `S` across fresh allocation, `lk_inc`,
  shared `lk_dec`, and freeing dead temporaries `q ∉ S` (`lkHeapLeOn_of_free`, `lkHeapLeOn_of_dec`)
  for all closed subgraphs (`HeapClosed H S`), yielding `live*In_mono_on` and `live*In_mono`.
- **`DeclCicBridgeCore.CValHeapFaithful` & `EngineWpFullCic.TcDen` Bridges:**
  `LkConcreteHeapDen.toLkHeapDenWith`, `toLkHeapDen` (using `D`'s own fields), `toCValLkHeapDen`
  with direct sanity proofs for `ops_slot`, `err_zero_stable`, `cval_fields`, `cval_lps_ty`,
  `expr_data_faithful`, `ty_denV`, and `cvalDenEnv_mono_on`, plus `toTcDenAt` / `toTcDenUnion`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivHeapDen leaked arch imports: {arch.toList}"

public section

/-- Alias for `Env.InductiveCicBridge.LkHeapDen` (used by `DeclCicBridgeCore`). -/
abbrev LkHeapDen := Env.InductiveCicBridge.LkHeapDen
/-- Alias for `TypeChecker.EngineWpFullCic.TcDen` (`LkTcDen`). -/
abbrev LkTcDen := TypeChecker.EngineWpFullCic.TcDen

/-! ## 1. Tracked `LkHeapMap` Denotations (`Live*In`) & `lkEnvLiveMem` -/

/-- Domain well-formedness of a tracked mutable `LkHeapMap` (`H`). -/
@[expose] def LkHeapWf (H : LkHeapMap) : Prop :=
  ∀ p o, H p = some o → p ≠ 0#64 ∧ isTaggedScalar p = false

theorem lkHeapWf_twoZoneWf {H : LkHeapMap} (hwf : LkHeapWf H) :
    TwoZoneWf H LkPersistMap.empty :=
  ⟨fun _ => Or.inr rfl, hwf, fun _ _ h => by cases h⟩

/-- Constructor `m_cs_sz` size invariant matching `lk_alloc_ctor` / `lkMkCtorHdr`:
for every `.ctor objs sc`, `8 + objs.length * 8 + sc.length ≤ o.hdr.csSz.toNat ≤ o.cap`. -/
@[expose] def LkObjCsSzWf (o : LkHeapObj) : Prop :=
  ∀ objs sc, o.pay = .ctor objs sc →
    8 + objs.length * 8 + sc.length ≤ o.hdr.csSz.toNat ∧ o.hdr.csSz.toNat ≤ o.cap

theorem lkObjCsSzWf_mkCtor {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {cap : Nat}
    (hlt : lkCtorAlignedSize objs.length sc.length < 65536)
    (hcap : lkCtorAlignedSize objs.length sc.length ≤ cap) :
    LkObjCsSzWf { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap,
                  pay := .ctor objs sc } := by
  intro objs' sc' heq
  injection heq with h1 h2; subst h1; subst h2
  dsimp only [lkMkCtorHdr]
  rw [ite_eq_left hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hge : 8 + objs.length * 8 + sc.length ≤ lkCtorAlignedSize objs.length sc.length := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  exact ⟨hge, hcap⟩

@[expose] def LiveNameIn (H : LkHeapMap) (p : BitVec 64) (nm : LkName) : Prop :=
  nm.Realizes H LkPersistMap.empty p
@[expose] def LiveLpsIn (H : LkHeapMap) (p : BitVec 64) (lps : List LkName) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) lps p
@[expose] def LiveLevelIn (H : LkHeapMap) (p : BitVec 64) (u : LkLevel) : Prop :=
  u.Realizes H LkPersistMap.empty p
@[expose] def LiveLitIn (H : LkHeapMap) (p : BitVec 64) (l : LkLiteral) : Prop :=
  l.Realizes H LkPersistMap.empty p
@[expose] def LiveExprIn (H : LkHeapMap) (p : BitVec 64) (e : LkExpr) : Prop :=
  e.Realizes H LkPersistMap.empty p
@[expose] def LiveCInfoIn (H : LkHeapMap) (p : BitVec 64) (ci : LkConstInfo) : Prop :=
  ci.Realizes H LkPersistMap.empty p
@[expose] def LiveDeclIn (H : LkHeapMap) (p : BitVec 64) (d : LkDecl) : Prop :=
  d.Realizes H LkPersistMap.empty p
@[expose] def LiveNatIn (H : LkHeapMap) (p : BitVec 64) (n : Nat) : Prop :=
  LkNatTwoZone H LkPersistMap.empty p n
@[expose] def LiveStrIn (H : LkHeapMap) (p : BitVec 64) (bs : List UInt8) : Prop :=
  LkStringRealizes H LkPersistMap.empty p bs

/-- Concrete `LkLocalDecl` cons-chain in tracked `H` mapped to `Spec.VLCtx` via `TrExprS`, with
the cons node's 8-byte scalar cache pinned to `fid.hash` (matching `LocalCtx.lean:553`). -/
@[expose] def LiveVLCtxChainIn (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) : BitVec 64 → VLCtx → Prop
  | p, ⟨[]⟩ => p = 1#64
  | p, ⟨(fv?, .vlam ty') :: rest⟩ =>
    ∃ (dp np idxp fidp unp typ : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE : LkExpr) (bi : LkBinderInfo),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 0
        [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ fv? = some fid ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ LiveVLCtxChainIn env lkenv lps H np ⟨rest⟩
  | p, ⟨(fv?, .vlet ty' val') :: rest⟩ =>
    ∃ (dp np idxp fidp unp typ valp : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE valE : LkExpr),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      LiveExprIn H typ tyE ∧ LiveExprIn H valp valE ∧ fv? = some fid ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ TrExprS env lkenv lps ⟨rest⟩ valE val' ∧
      LiveVLCtxChainIn env lkenv lps H np ⟨rest⟩

/-- Concrete `LkLocalCtx` (`24` B) denotation over tracked `H`. -/
@[expose] def LiveVLCtxIn (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) (m : Mem 64) (lctxPtr : BitVec 64) (Δ : VLCtx) : Prop :=
  lctxPtr ≠ 0#64 ∧
  ∃ head numIdx pool : BitVec 64,
    UpCell64 m lctxPtr head ∧ UpCell64 m (lctxPtr + 8#64) numIdx ∧
    UpCell64 m (lctxPtr + 16#64) pool ∧ LiveVLCtxChainIn env lkenv lps H head Δ

/-- Separating-conjunction spatial footprint of a strictly-local `LkEnv` (`64` B struct + open
hash-table slots, clean-cache-compatible `(state &&& 3) = 1` and bit-0 `quotInit`) whose live
`(name, cinfo)` pointers realize `(nm, ci)` inside tracked `H`. -/
@[expose] def lkEnvLiveMem (H : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  envPtr ≠ 0#64 ∧
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvEntryVal),
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧ (cap ≠ 0#64 → entries ≠ 0#64) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (lkEnvStructMem envPtr entries cap len tomb qi tl ⋆
     cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
     cell64 (envPtr + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) m

/-! ## 2. Footprint-Scoped Monotonicity (`LkHeapLeOn`, `LkHeapLe`) & `live*In_mono_on` -/

/-- Footprint-scoped heap-preservation relation preserving payload, tag, `m_other`, and `m_cs_sz`
for every live object in `S` (permitting `lk_inc`, shared `lk_dec`, fresh allocations, and freeing
dead temporaries outside `S`). -/
@[expose] def LkHeapLeOn (S : BitVec 64 → Prop) (H H' : LkHeapMap) : Prop :=
  ∀ p o, S p → H p = some o →
    ∃ o', H' p = some o' ∧
      o'.pay = o.pay ∧ o'.hdr.tag = o.hdr.tag ∧
      o'.hdr.other = o.hdr.other ∧ o'.hdr.csSz = o.hdr.csSz

/-- Global heap-preservation relation (`LkHeapLeOn (fun _ => True)`). -/
abbrev LkHeapLe (H H' : LkHeapMap) : Prop := LkHeapLeOn (fun _ => True) H H'
scoped infix:50 " ⊆_heap " => LkHeapLe

/-- Child-edge closure of a pointer set `S` in tracked mutable heap `H`. -/
abbrev HeapClosed (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  TwoZoneClosed H LkPersistMap.empty S

/-- Reflexive-transitive reachability from root set `R` along child edges in tracked `H`. -/
abbrev HeapReach (H : LkHeapMap) (R : BitVec 64 → Prop) : BitVec 64 → Prop :=
  TwoZoneReach H LkPersistMap.empty R

theorem LkHeapLeOn.refl (S : BitVec 64 → Prop) (H : LkHeapMap) : LkHeapLeOn S H H :=
  fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩

theorem LkHeapLeOn.trans {S : BitVec 64 → Prop} {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapLeOn S H1 H2) (h23 : LkHeapLeOn S H2 H3) : LkHeapLeOn S H1 H3 := by
  intro p o hS h1
  obtain ⟨o2, h2, hp2, ht2, ho2, hc2⟩ := h12 p o hS h1
  obtain ⟨o3, h3, hp3, ht3, ho3, hc3⟩ := h23 p o2 hS h2
  exact ⟨o3, h3, hp3.trans hp2, ht3.trans ht2, ho3.trans ho2, hc3.trans hc2⟩

theorem LkHeapLeOn.anti {S S' : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hsub : ∀ p, S' p → S p) (h : LkHeapLeOn S H H') : LkHeapLeOn S' H H' :=
  fun p o hS' => h p o (hsub p hS')

theorem LkHeapLeOn.to_lkHeapMonoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (h : LkHeapLeOn S H H') : LkHeapMonoOn S H H' := by
  intro p o hS ho
  obtain ⟨o', ho', hp, ht, hoth, _⟩ := h p o hS ho
  exact ⟨o', ho', ht, hoth, hp⟩

theorem LkHeapLe.refl (H : LkHeapMap) : H ⊆_heap H := LkHeapLeOn.refl _ H
theorem LkHeapLe.trans {H1 H2 H3 : LkHeapMap} (h12 : H1 ⊆_heap H2) (h23 : H2 ⊆_heap H3) :
    H1 ⊆_heap H3 := LkHeapLeOn.trans h12 h23
theorem LkHeapLe.to_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (h : H ⊆_heap H') :
    LkHeapLeOn S H H' := fun p o _ ho => h p o trivial ho
theorem LkHeapLe.to_lkHeapMono {H H' : LkHeapMap} (h : H ⊆_heap H') : LkHeapMono H H' :=
  lkHeapMono_iff_monoOn_true.mpr h.to_lkHeapMonoOn

theorem heapClosed_true (H : LkHeapMap) : HeapClosed H (fun _ => True) :=
  twoZoneClosed_true H LkPersistMap.empty
theorem heapClosed_reach (H : LkHeapMap) (R : BitVec 64 → Prop) :
    HeapClosed H (HeapReach H R) :=
  twoZoneClosed_reach H LkPersistMap.empty R

/-! ### Concrete C0 Heap Transition Lemmas (`alloc`, `inc`, `dec`, `free`) -/

theorem lkHeapLe_of_alloc {H : LkHeapMap} {q : BitVec 64} {obj : LkHeapObj}
    (hfresh : H q = none) : H ⊆_heap H.insert q obj := by
  intro p o _ ho
  have hne : p ≠ q := fun heq => by rw [heq, hfresh] at ho; cases ho
  exact ⟨o, by simp [LkHeapMap.insert, hne, ho], rfl, rfl, rfl, rfl⟩

theorem lkHeapLeOn_of_insert_outside {S : BitVec 64 → Prop} {H : LkHeapMap} {q : BitVec 64}
    {obj : LkHeapObj} (hnot : ¬ S q) : LkHeapLeOn S H (H.insert q obj) := by
  intro p o hS ho
  have hne : p ≠ q := fun heq => hnot (heq ▸ hS)
  exact ⟨o, by simp [LkHeapMap.insert, hne, ho], rfl, rfl, rfl, rfl⟩

theorem lkHeapLeOn_of_free {S : BitVec 64 → Prop} {H : LkHeapMap} {q : BitVec 64}
    (hnot : ¬ S q) : LkHeapLeOn S H (H.erase q) := by
  intro p o hS ho
  have hne : p ≠ q := fun heq => hnot (heq ▸ hS)
  exact ⟨o, by simp [LkHeapMap.erase, hne, ho], rfl, rfl, rfl, rfl⟩

theorem lkHeapLe_of_rcUpdate {H : LkHeapMap} {q : BitVec 64} {o : LkHeapObj} {rc' : BitVec 32}
    (hq : H q = some o) :
    H ⊆_heap H.insert q { o with hdr := { o.hdr with rc := rc' } } := by
  intro p o0 _ ho0
  by_cases hpq : p = q
  · subst hpq; rw [hq] at ho0; cases ho0
    exact ⟨{ o with hdr := { o.hdr with rc := rc' } }, by simp [LkHeapMap.insert],
      rfl, rfl, rfl, rfl⟩
  · exact ⟨o0, by simp [LkHeapMap.insert, hpq, ho0], rfl, rfl, rfl, rfl⟩

private theorem lkIncRcN_fields (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧
    (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lkDecRc1_fields (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem lkHeapLe_of_incAtN (H : LkHeapMap) (q : BitVec 64) (n : Nat) :
    H ⊆_heap H.incAtN q n := by
  unfold LkHeapMap.incAtN
  cases hq : H q with
  | none => exact LkHeapLe.refl H
  | some o =>
    intro p o0 _ ho0
    by_cases hpq : p = q
    · subst hpq; rw [hq] at ho0; cases ho0
      obtain ⟨ht, ho, hc⟩ := lkIncRcN_fields o.hdr n
      exact ⟨{ o with hdr := lkIncRcN o.hdr n }, by simp [LkHeapMap.insert], rfl, ht, ho, hc⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hpq, ho0], rfl, rfl, rfl, rfl⟩

theorem lkHeapLe_of_decSharedAt (H : LkHeapMap) (q : BitVec 64) :
    H ⊆_heap H.decSharedAt q := by
  unfold LkHeapMap.decSharedAt
  cases hq : H q with
  | none => exact LkHeapLe.refl H
  | some o =>
    intro p o0 _ ho0
    by_cases hpq : p = q
    · subst hpq; rw [hq] at ho0; cases ho0
      obtain ⟨ht, ho, hc⟩ := lkDecRc1_fields o.hdr
      exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert], rfl, ht, ho, hc⟩
    · exact ⟨o0, by simp [LkHeapMap.insert, hpq, ho0], rfl, rfl, rfl, rfl⟩

/-- Unified `lk_dec` transition lemma: whether `q` is decremented in-place (`H.decSharedAt q`) or
freed as a dead temporary outside `S` (`H.erase q` with `¬ S q`), `LkHeapLeOn S H H'` holds! -/
theorem lkHeapLeOn_of_dec {S : BitVec 64 → Prop} {H H' : LkHeapMap} {q : BitVec 64}
    (hdec : H' = H.decSharedAt q ∨ (¬ S q ∧ H' = H.erase q)) :
    LkHeapLeOn S H H' := by
  rcases hdec with rfl | ⟨hnot, rfl⟩
  · exact (lkHeapLe_of_decSharedAt H q).to_on
  · exact lkHeapLeOn_of_free hnot

/-! ### Value Preservation under `LkHeapLeOn S H H'` (Closed Subgraph `S`) & `H ⊆_heap H'` -/

private theorem closed_ctor_ch {S : BitVec 64 → Prop} {H : LkHeapMap} (hcl : HeapClosed H S)
    {p q : BitVec 64} (hS : S p) {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hq : q ∈ objs) : S q :=
  hcl p q hS (Or.inl ⟨tag, objs, sc, hc, hq⟩)

theorem liveStrIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    {p : BitVec 64} (hS : S p) {bs : List UInt8} (h : LiveStrIn H p bs) : LiveStrIn H' p bs :=
  lkStringRealizes_monoOn hm.to_lkHeapMonoOn hS h

theorem liveNatIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    {p : BitVec 64} (hS : S p) {n : Nat} (h : LiveNatIn H p n) : LiveNatIn H' p n :=
  lkNatTwoZone_monoOn hm.to_lkHeapMonoOn hS h

theorem liveNameIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {nm : LkName}
    (h : LiveNameIn H p nm) : LiveNameIn H' p nm :=
  lkName_realizes_monoOn hm.to_lkHeapMonoOn hcl hS h

theorem liveLpsIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {lps : List LkName}
    (h : LiveLpsIn H p lps) : LiveLpsIn H' p lps :=
  lkListRealizes_monoOn hm.to_lkHeapMonoOn hcl
    (fun _ _ hSq => liveNameIn_mono_on hm hcl hSq) hS h

theorem liveLevelIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {u : LkLevel}
    (h : LiveLevelIn H p u) : LiveLevelIn H' p u :=
  lkLevel_realizes_monoOn hm.to_lkHeapMonoOn hcl hS h

theorem liveLitIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {l : LkLiteral}
    (h : LiveLitIn H p l) : LiveLitIn H' p l := by
  cases l with
  | natVal _ =>
    rcases h with ⟨a, hc, hn⟩
    exact ⟨a, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hS hc (by simp)) hn⟩
  | strVal _ =>
    rcases h with ⟨a, hc, hs⟩
    exact ⟨a, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
      liveStrIn_mono_on hm (closed_ctor_ch hcl hS hc (by simp)) hs⟩

theorem liveExprIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {e : LkExpr}
    (h : LiveExprIn H p e) : LiveExprIn H' p e :=
  lkExpr_realizes_monoOn hm.to_lkHeapMonoOn hcl hS h

private theorem rh_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    {p : BitVec 64} (hS : S p) {rh : LkReducibilityHints}
    (h : rh.Realizes H LkPersistMap.empty p) : rh.Realizes H' LkPersistMap.empty p := by
  cases rh with
  | opaqueHint | abbrevHint => exact h
  | regularHint _ => exact lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS h

theorem liveCValIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {cv : LkConstantVal}
    (h : cv.Realizes H LkPersistMap.empty p) : cv.Realizes H' LkPersistMap.empty p := by
  rcases cv with ⟨_, _, _⟩; rcases h with ⟨np, lp, tp, hc, hn, hl, ht⟩
  exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) hn,
    liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) hl,
    liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) ht⟩

private theorem defnVal_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {v : LkDefinitionVal}
    (h : v.Realizes H LkPersistMap.empty p) : v.Realizes H' LkPersistMap.empty p := by
  rcases v with ⟨_, _, _, _, _⟩; rcases h with ⟨cp, vp, hp, ap, hc, r1, r2, r3, r4⟩
  exact ⟨cp, vp, hp, ap, lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
    liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) r1,
    liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) r2,
    rh_mono_on hm (closed_ctor_ch hcl hS hc (by simp)) r3,
    liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) r4⟩

theorem liveCInfoIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci := by
  have hm0 := hm.to_lkHeapMonoOn
  cases ci with
  | axInfo v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) hcv⟩
  | defnInfo _ =>
    rcases h with ⟨vp, hc, hv⟩
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc,
      defnVal_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) hv⟩
  | thmInfo v | opaqueInfo v =>
    rcases v with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
    · rcases h with ⟨vp, hc, cp, valp, ap, hvc, r1, r2, r3⟩
      have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
      exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, valp, ap, lkTwoZoneCtor_monoOn hm0 hvp hvc,
        liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1,
        liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r2,
        liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r3⟩
  | quotInfo v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, r1⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1⟩
  | inductInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, rfl, cp, npp, nip, ap, ctp, nnp, hvc, r1, r2, r3, r4, r5, r6⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, rfl, cp, npp, nip, ap, ctp, nnp,
      lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r2,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r3,
      liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r4,
      liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r5,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r6⟩
  | ctorInfo v =>
    rcases v with ⟨_, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, r1, r2, r3, r4, r5⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, ip, cip, npp, nfp,
      lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1,
      liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r2,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r3,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r4,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r5⟩
  | recInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ap, npp, nip, nmp, nminp, rp, hvc, r1, r2, r3, r4, r5, r6, r7⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    refine ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, ap, npp, nip, nmp, nminp, rp,
      lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1,
      liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r2,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r3,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r4,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r5,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hvp hvc (by simp)) r6,
      lkListRealizes_monoOn hm0 hcl (fun r q hSq hr => ?_)
        (closed_ctor_ch hcl hvp hvc (by simp)) r7⟩
    rcases r with ⟨_, _, _⟩; rcases hr with ⟨rcp, rnfp, rrhsp, hrc, hr1, hr2, hr3⟩
    exact ⟨rcp, rnfp, rrhsp, lkTwoZoneCtor_monoOn hm0 hSq hrc,
      liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hSq hrc (by simp)) hr1,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hSq hrc (by simp)) hr2,
      liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hSq hrc (by simp)) hr3⟩

theorem liveDeclIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H')
    (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p) {d : LkDecl}
    (h : LiveDeclIn H p d) : LiveDeclIn H' p d := by
  have hm0 := hm.to_lkHeapMonoOn
  cases d with
  | axDecl v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, lkTwoZoneCtor_monoOn hm0 hvp hvc,
      liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) hcv⟩
  | defnDecl _ =>
    rcases h with ⟨vp, hc, hv⟩
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc,
      defnVal_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) hv⟩
  | thmDecl v | opaqueDecl v =>
    rcases v with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
    · rcases h with ⟨vp, hc, cp, valp, ap, hvc, r1, r2, r3⟩
      have hvp : S vp := closed_ctor_ch hcl hS hc (by simp)
      exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc, cp, valp, ap, lkTwoZoneCtor_monoOn hm0 hvp hvc,
        liveCValIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r1,
        liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r2,
        liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hvp hvc (by simp)) r3⟩
  | quotDecl => exact h
  | mutualDefnDecl _ =>
    rcases h with ⟨vp, hc, hvs⟩
    exact ⟨vp, lkTwoZoneCtor_monoOn hm0 hS hc,
      lkListRealizes_monoOn hm0 hcl (fun _ _ hSq => defnVal_mono_on hm hcl hSq)
        (closed_ctor_ch hcl hS hc (by simp)) hvs⟩
  | inductDecl _ _ _ _ =>
    rcases h with ⟨lp, npp, tp, hc, hl, hn, ht⟩
    refine ⟨lp, npp, tp, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveLpsIn_mono_on hm hcl (closed_ctor_ch hcl hS hc (by simp)) hl,
      liveNatIn_mono_on hm (closed_ctor_ch hcl hS hc (by simp)) hn,
      lkListRealizes_monoOn hm0 hcl (fun it q hSq hit => ?_)
        (closed_ctor_ch hcl hS hc (by simp)) ht⟩
    rcases it with ⟨_, _, _, _, _, _, _, _⟩; rcases hit with ⟨nmp, typ, csp, hitc, hnm, hty, hcs⟩
    refine ⟨nmp, typ, csp, lkTwoZoneCtor_monoOn hm0 hSq hitc,
      liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hSq hitc (by simp)) hnm,
      liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hSq hitc (by simp)) hty,
      lkListRealizes_monoOn hm0 hcl (fun cd r hSr hcd => ?_)
        (closed_ctor_ch hcl hSq hitc (by simp)) hcs⟩
    rcases cd with ⟨_, _⟩; rcases hcd with ⟨cnmp, ctyp, hcdc, hcnm, hcty⟩
    exact ⟨cnmp, ctyp, lkTwoZoneCtor_monoOn hm0 hSr hcdc,
      liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hSr hcdc (by simp)) hcnm,
      liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hSr hcdc (by simp)) hcty⟩

theorem liveVLCtxChainIn_mono_on {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    {p : BitVec 64} {Δ : VLCtx} (hS : S p)
    (h : LiveVLCtxChainIn env lkenv lps H p Δ) : LiveVLCtxChainIn env lkenv lps H' p Δ := by
  rcases Δ with ⟨entries⟩
  induction entries generalizing p with
  | nil => unfold LiveVLCtxChainIn at h ⊢; exact h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      unfold LiveVLCtxChainIn at h ⊢
      rcases h with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        hc, hdc, hi, hf, hu, ht, hfv, htr, hr⟩
      have hdp : S dp := closed_ctor_ch hcl hS hc (by simp)
      have hnp : S np := closed_ctor_ch hcl hS hc (by simp)
      exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
        lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
        liveNatIn_mono_on hm (closed_ctor_ch hcl hdp hdc (by simp)) hi,
        liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) hf,
        liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) hu,
        liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) ht,
        hfv, htr, ih hnp hr⟩
    | vlet ty' val' =>
      unfold LiveVLCtxChainIn at h ⊢
      rcases h with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        hc, hdc, hi, hf, hu, ht, hv, hfv, htrt, htrv, hr⟩
      have hdp : S dp := closed_ctor_ch hcl hS hc (by simp)
      have hnp : S np := closed_ctor_ch hcl hS hc (by simp)
      exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hS hc,
        lkTwoZoneCtor_monoOn hm.to_lkHeapMonoOn hdp hdc,
        liveNatIn_mono_on hm (closed_ctor_ch hcl hdp hdc (by simp)) hi,
        liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) hf,
        liveNameIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) hu,
        liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) ht,
        liveExprIn_mono_on hm hcl (closed_ctor_ch hcl hdp hdc (by simp)) hv,
        hfv, htrt, htrv, ih hnp hr⟩

theorem lkEnvLiveMem_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hcovNm : ∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p)
    (h : lkEnvLiveMem H envPtr lkenv m) : lkEnvLiveMem H' envPtr lkenv m := by
  rcases h with ⟨h0, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hq, htl, hsl, hcap, hsnd, hcmp, hmem⟩
  refine ⟨h0, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hq, htl, hsl, hcap, ?_, ?_, hmem⟩
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci,
      liveNameIn_mono_on hm hcl (hcovNm ent.name nm hnm (by simp [hf])) hnm, hh,
      liveCInfoIn_mono_on hm hcl (hcovCi ent.cinfo ci hci ⟨nm, hf⟩) hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst,
      liveNameIn_mono_on hm hcl (hcovNm ent.name nm hnm (by simp [hf])) hnm, hh,
      liveCInfoIn_mono_on hm hcl (hcovCi ent.cinfo ci hci ⟨nm, hf⟩) hci⟩

theorem liveStrIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LiveStrIn H' p bs := liveStrIn_mono_on hm trivial h
theorem liveNatIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) : LiveNatIn H' p n := liveNatIn_mono_on hm trivial h
theorem liveNameIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LiveNameIn H' p nm :=
  liveNameIn_mono_on hm (heapClosed_true H) trivial h
theorem liveLpsIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LiveLpsIn H' p lps :=
  liveLpsIn_mono_on hm (heapClosed_true H) trivial h
theorem liveLevelIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LiveLevelIn H' p u :=
  liveLevelIn_mono_on hm (heapClosed_true H) trivial h
theorem liveLitIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitIn H p l) : LiveLitIn H' p l :=
  liveLitIn_mono_on hm (heapClosed_true H) trivial h
theorem liveExprIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mono_on hm (heapClosed_true H) trivial h
theorem liveCInfoIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci :=
  liveCInfoIn_mono_on hm (heapClosed_true H) trivial h
theorem liveDeclIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {d : LkDecl}
    (h : LiveDeclIn H p d) : LiveDeclIn H' p d :=
  liveDeclIn_mono_on hm (heapClosed_true H) trivial h
theorem liveVLCtxChainIn_mono {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64} {Δ : VLCtx}
    (h : LiveVLCtxChainIn env lkenv lps H p Δ) : LiveVLCtxChainIn env lkenv lps H' p Δ :=
  liveVLCtxChainIn_mono_on hm (heapClosed_true H) trivial h
theorem lkEnvLiveMem_mono {H H' : LkHeapMap} (hm : H ⊆_heap H')
    {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : lkEnvLiveMem H envPtr lkenv m) : lkEnvLiveMem H' envPtr lkenv m :=
  lkEnvLiveMem_mono_on hm (heapClosed_true H) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) h

/-! ## 3. Functionality, `BVarRangeBounded`, & `LkLiveHeapInv` Separation Bridges -/

theorem liveNameIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkName}
    (ha : LiveNameIn H p a) (hb : LiveNameIn H p b) : a = b :=
  lkName_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveLpsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : List LkName}
    (ha : LiveLpsIn H p a) (hb : LiveLpsIn H p b) : a = b :=
  lkListRealizes_det (R := LkName.Realizes H LkPersistMap.empty) (lkHeapWf_twoZoneWf hwf)
    (fun _ _ _ h1 h2 => lkName_realizes_det (lkHeapWf_twoZoneWf hwf) h1 h2) ha hb
theorem liveLevelIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkLevel}
    (ha : LiveLevelIn H p a) (hb : LiveLevelIn H p b) : a = b :=
  lkLevel_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveLitIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkLiteral}
    (ha : LiveLitIn H p a) (hb : LiveLitIn H p b) : a = b :=
  lkLiteral_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveExprIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkExpr}
    (ha : LiveExprIn H p a) (hb : LiveExprIn H p b) : a = b :=
  lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveCInfoIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkConstInfo}
    (ha : LiveCInfoIn H p a) (hb : LiveCInfoIn H p b) : a = b :=
  lkConstInfo_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveDeclIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : LkDecl}
    (ha : LiveDeclIn H p a) (hb : LiveDeclIn H p b) : a = b :=
  lkDecl_realizes_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveNatIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : Nat}
    (ha : LiveNatIn H p a) (hb : LiveNatIn H p b) : a = b :=
  lkNatTwoZone_det (lkHeapWf_twoZoneWf hwf) ha hb
theorem liveStrIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {a b : List UInt8}
    (ha : LiveStrIn H p a) (hb : LiveStrIn H p b) : a = b :=
  lkStringRealizes_det (lkHeapWf_twoZoneWf hwf) ha hb

private theorem lkEnvEntriesMem_getElem_cells :
    ∀ (slots : List LkEnvEntryVal) (base : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64),
      (lkEnvEntriesMem base slots ⋆ F) m →
      ∀ (i : Nat) (hi : i < slots.length),
        let p := base + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: es, base, F, m, hm, i, hi => by
    dsimp only [lkEnvEntriesMem] at hm
    rw [sep_assoc] at hm
    cases i with
    | zero =>
      dsimp only [LkEnvEntryVal.atPtr] at hm
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      have h0 : UpCell64 m base e.name := by
        have t := hm; rw [sep_assoc, sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
      have h1 : UpCell64 m (base + 8#64) e.hash := by
        have t := hm; rw [sep_assoc, sep_assoc, sep_comm (cell64 base e.name), sep_assoc] at t
        exact ⟨_, t⟩
      have h2 : UpCell64 m (base + 16#64) e.cinfo := by
        have t := hm; rw [sep_assoc, sep_comm _ (cell64 (base + 16#64) e.cinfo), sep_assoc] at t
        exact ⟨_, t⟩
      have h3 : UpCell64 m (base + 24#64) e.state := by
        have t := hm; rw [sep_comm _ (cell64 (base + 24#64) e.state), sep_assoc] at t
        exact ⟨_, t⟩
      exact ⟨h0, h1, h2, h3⟩
    | succ k =>
      rw [sep_comm (e.atPtr base), sep_assoc] at hm
      have ih := lkEnvEntriesMem_getElem_cells es (base + 32#64) (F ⋆ e.atPtr base) m hm k
        (Nat.lt_of_succ_lt_succ hi)
      have haddr : base + 32#64 + BitVec.ofNat 64 (k * 32) =
          base + BitVec.ofNat 64 ((k + 1) * 32) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      simpa [haddr] using ih

private theorem lkEnvLiveMem_extract {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (lkEnvLiveMem H envPtr lkenv ⋆ F) m) :
    ∃ (entries cap : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvEntryVal),
      UpCell64 m envPtr entries ∧ UpCell64 m (envPtr + 8#64) cap ∧
      UpCell32 m (envPtr + 32#64) qi ∧ UpCell32 m (envPtr + 36#64) tl ∧
      ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
      slots.length = cap.toNat ∧
      (cap ≠ 0#64 → ∀ (i : Nat) (hi : i < slots.length),
        let p := entries + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) := by
  obtain ⟨m1, m2, hu, hd, h1, hF⟩ := sep_iff.mp h
  rcases h1 with ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hq, htl, hsl, _, hsnd, hcmp, hmem⟩
  have hmAll : ((lkEnvStructMem envPtr entries cap len tomb qi tl ⋆
      cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
      cell64 (envPtr + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ Eq m2) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmem, rfl⟩
  -- Unpack struct cells
  have hst : (lkEnvStructMem envPtr entries cap len tomb qi tl ⋆
      ((cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
        cell64 (envPtr + 56#64) upGen ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ Eq m2)) m := by
    have htmp := hmAll
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc] at htmp
    rw [← sep_assoc (cell64 (envPtr + 40#64) ver)] at htmp
    rw [← sep_assoc (cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64)] at htmp
    rw [← sep_assoc ((cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64) ⋆
      cell64 (envPtr + 56#64) upGen)] at htmp
    exact htmp
  dsimp only [lkEnvStructMem] at hst
  have htlC : UpCell32 m (envPtr + 36#64) tl := by
    have htmp := hst
    rw [sep_comm _ (cell (t := i32) (envPtr + 36#64) tl), sep_assoc] at htmp
    exact ⟨_, htmp⟩
  have hqiC : UpCell32 m (envPtr + 32#64) qi := by
    have htmp := hst
    rw [sep_assoc, sep_comm _ (cell (t := i32) (envPtr + 32#64) qi), sep_assoc] at htmp
    exact ⟨_, htmp⟩
  have hcapC : UpCell64 m (envPtr + 8#64) cap := by
    have htmp := hst
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (cell64 envPtr entries), sep_assoc] at htmp
    exact ⟨_, htmp⟩
  have hentC : UpCell64 m envPtr entries := by
    have htmp := hst
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at htmp
    exact ⟨_, htmp⟩
  refine ⟨entries, cap, qi, tl, slots, hentC, hcapC, hqiC, htlC, hq, htl, hsl, ?_, hsnd, hcmp⟩
  intro hne i hi
  have hslots : (lkEnvEntriesMem entries slots ⋆
      (Eq m2 ⋆ (lkEnvStructMem envPtr entries cap len tomb qi tl ⋆
        cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
        cell64 (envPtr + 56#64) upGen))) m := by
    have htmp := hmAll
    rw [ite_eq_right hne, sep_comm _ (lkEnvEntriesMem entries slots), sep_assoc,
      sep_comm _ (Eq m2)] at htmp
    exact htmp
  exact lkEnvEntriesMem_getElem_cells slots entries _ m hslots i hi

theorem lkEnvLiveMem_func {H : LkHeapMap} (hwf : LkHeapWf H) {envPtr : BitVec 64}
    {e1 e2 : LkEnv} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvLiveMem H envPtr e1 ⋆ F1) m) (h2 : (lkEnvLiveMem H envPtr e2 ⋆ F2) m) :
    e1.quotInit = e2.quotInit ∧ e1.trustLevel = e2.trustLevel ∧
    ∀ nm, e1.find? nm = e2.find? nm := by
  obtain ⟨ent1, cap1, qi1, tl1, s1, he1, hc1, hqi1, htl1, hq1, ht1, hsl1, harr1, hsnd1, hcmp1⟩ :=
    lkEnvLiveMem_extract h1
  obtain ⟨ent2, cap2, qi2, tl2, s2, he2, hc2, hqi2, htl2, hq2, ht2, hsl2, harr2, hsnd2, hcmp2⟩ :=
    lkEnvLiveMem_extract h2
  have := upCell32_det hqi1 hqi2; subst this
  have := upCell32_det htl1 htl2; subst this
  have := upCell64_det hc1 hc2; subst this
  have := upCell64_det he1 he2; subst this
  have hsEq : s1 = s2 := by
    by_cases hcz : cap1 = 0#64
    · have h0 : cap1.toNat = 0 := by rw [hcz]; rfl
      rw [List.eq_nil_of_length_eq_zero (hsl1.trans h0),
        List.eq_nil_of_length_eq_zero (hsl2.trans h0)]
    · have hg1 := harr1 hcz; have hg2 := harr2 hcz
      apply List.ext_getElem (hsl1.trans hsl2.symm)
      intro i hi1 hi2
      have g1 := hg1 i hi1; have g2 := hg2 i hi2
      cases hs1i : s1[i] with | mk n1 h1 c1 st1 =>
      cases hs2i : s2[i] with | mk n2 h2 c2 st2 =>
      rw [hs1i] at g1; rw [hs2i] at g2; dsimp only at g1 g2
      rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
        upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]
  subst hsEq
  refine ⟨hq1.symm.trans hq2, ht1.symm.trans ht2, fun nm => ?_⟩
  cases hf1 : e1.find? nm with
  | some ci1 =>
    obtain ⟨ent, hmem, hst, hnm, _, hci⟩ := hcmp1 nm ci1 hf1
    obtain ⟨nm2, ci2, hnm2, _, hci2, _, hf2⟩ := hsnd2 ent hmem hst
    rw [← liveNameIn_func hwf hnm hnm2, ← liveCInfoIn_func hwf hci hci2] at hf2; exact hf2.symm
  | none =>
    cases hf2 : e2.find? nm with
    | none => rfl
    | some ci2 =>
      obtain ⟨ent, hmem, hst, hnm, _, _⟩ := hcmp2 nm ci2 hf2
      obtain ⟨nm1, _, hnm1, _, _, _, hf1'⟩ := hsnd1 ent hmem hst
      rw [← liveNameIn_func hwf hnm hnm1, hf1] at hf1'; cases hf1'

theorem liveExprIn_bvarBounded {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : e.BVarRangeBounded := by
  induction e generalizing p with
  | bvar _ => exact h.choose_spec.2.2
  | fvar _ | mvar _ | lit _ => trivial
  | sort _ => exact h.choose_spec.2.2
  | const _ _ => rcases h with ⟨_, _, _, _, _, hb⟩; exact hb
  | app _ _ ihf iha => rcases h with ⟨_, _, _, hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    rcases h with ⟨_, _, _, _, _, ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    rcases h with ⟨_, _, _, _, _, _, ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | mdata _ _ ihe => rcases h with ⟨_, _, _, _, he⟩; exact ihe he
  | proj _ _ _ ihe => rcases h with ⟨_, _, _, _, _, _, he⟩; exact ihe he

/-! ## 4. `LkRtMemBacked`, `LkLiveHeapInvCore`, `LkLiveHeapInv`, & `liveExprIn_data_eq` -/

/-- Runtime heap backing inside `MultiHeapInv rt` (NO leak-freedom constraint). -/
@[expose] def LkRtMemBacked (rt : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (F : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F) m

/-- Exact-footprint (unframed) `MultiHeapInv rt`-backed live-object heap invariant (`H`)
with constructor `LkObjCsSzWf` (`8 + objs.length * 8 + sc.length ≤ o.hdr.csSz.toNat ≤ o.cap`):
strictly separated via `⋆` from mutable `LkEnv`, `LkAddDeclTcOps` (`opsPtr + 48`), `cvalPtr`,
and any leaked temporaries. -/
@[expose] def LkLiveHeapInvCore (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64)),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) m

/-- Leak-tolerant `MultiHeapInv rt`-backed live-object heap invariant (`H : LkHeapMap`)
with arbitrary separated frame `F`. -/
@[expose] def LkLiveHeapInv (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ∃ F : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ F) m

theorem lkLiveHeapInv_of_core {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {F : Mem 64 → Prop}
    (h : (LkLiveHeapInvCore rt H ⋆ F) m) : LkLiveHeapInv rt H m := ⟨F, h⟩

theorem lkLiveHeapInv_to_rtMemBacked {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) : LkRtMemBacked rt m := by
  rcases h with ⟨F, hsep⟩
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, _, _, _, hm1⟩, hF⟩ := sep_iff.mp hsep
  have h12 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  exact ⟨regs, live, rm, lkHeapObjsMem H addrs ⋆ F, by rwa [sep_assoc] at h12⟩

theorem lkLiveHeapInv_wf {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) : LkHeapWf H := by
  rcases h with ⟨_, hsep⟩
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
  intro p o ho; exact ⟨(hwf p o ho).1, (hwf p o ho).2.1⟩

theorem lkLiveHeapInv_twoZoneWf {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) : TwoZoneWf H LkPersistMap.empty :=
  lkHeapWf_twoZoneWf (lkLiveHeapInv_wf h)

theorem lkLiveHeapInv_csSzWf {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) : ∀ p o, H p = some o → LkObjCsSzWf o := by
  rcases h with ⟨_, hsep⟩
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
  intro p o ho; exact (hwf p o ho).2.2.2.2.2.2.1

theorem lkHeapZoneInv_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkHeapZoneInv rt H [] LkHeapMap.empty m)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) : LkLiveHeapInv rt H m := by
  rcases h with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _, _, _, _, _, _,
    hwf, _, hm⟩
  let D : Mem 64 → Prop :=
    if rm.delCap = 0 then emp
    else array64 rm.delStack ([] ++ dsRest) ⋆
         region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)
  have hm' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
      (D ⋆ lkHeapObjsMem LkHeapMap.empty [])) m := by
    rw [sep_assoc (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) D,
      sep_comm D, ← sep_assoc (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm),
      sep_assoc] at hm
    exact hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm'
  refine ⟨D ⋆ lkHeapObjsMem LkHeapMap.empty [], sep_iff.mpr ⟨m1, m2, hu, hd, ?_, h2⟩⟩
  refine ⟨regs, live, rm, addrs, hnd, hdom, fun p o ho => ?_, h1⟩
  have w := hwf p o (Or.inl ho)
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, hcs p o ho, w.2.2.2.2.2.2⟩

theorem lkTwoZoneInv_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkTwoZoneInv rt H LkPersistMap.empty m)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) : LkLiveHeapInv rt H m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h.2
  obtain ⟨F, hF⟩ := lkHeapZoneInv_to_liveHeapInv h1 hcs
  exact ⟨F ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩⟩

private theorem lkHeapObjsMem_extract {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hmem, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm; exact ⟨lkHeapObjsMem H as, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_extract hmem' ho h2
      have hcomb : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
      rw [← sep_assoc, sep_comm (Eq m1), sep_assoc] at hcomb
      exact ⟨Eq m1 ⋆ R, hcomb⟩

theorem lkLiveHeapInvCore_obj_sep {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInvCore rt H m) (ho : H p = some o) :
    ∃ F, (o.atPtr p ⋆ F) m := by
  rcases hinv with ⟨regs, live, rm, addrs, _, hdom, _, hm⟩
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := lkHeapObjsMem_extract hmem ho h2
  have hcomb : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
  rw [← sep_assoc, sep_comm (Eq m1), sep_assoc] at hcomb
  exact ⟨Eq m1 ⋆ R, hcomb⟩

theorem lkLiveHeapInv_obj_sep {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    ∃ F, (o.atPtr p ⋆ F) m := by
  rcases hinv with ⟨F0, hsep⟩
  obtain ⟨m1, m2, hu, hd, hcore, hF0⟩ := sep_iff.mp hsep
  obtain ⟨R, hR⟩ := lkLiveHeapInvCore_obj_sep hcore ho
  have hcomb : ((o.atPtr p ⋆ R) ⋆ F0) m := sep_iff.mpr ⟨m1, m2, hu, hd, hR, hF0⟩
  rw [sep_assoc] at hcomb
  exact ⟨R ⋆ F0, hcomb⟩

private theorem liveExprIn_ctor_data {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8), tag ≤ lkMaxCtorTag ∧
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ => rcases h with ⟨a, hc, _, _⟩; exact ⟨0, [a], [], by decide, by simpa using hc⟩
  | fvar _ => rcases h with ⟨a, hc, _⟩; exact ⟨1, [a], [], by decide, by simpa using hc⟩
  | mvar _ => rcases h with ⟨a, hc, _⟩; exact ⟨2, [a], [], by decide, by simpa using hc⟩
  | sort _ => rcases h with ⟨a, hc, _, _⟩; exact ⟨3, [a], [], by decide, by simpa using hc⟩
  | const _ _ =>
    rcases h with ⟨a, b, hc, _, _, _⟩; exact ⟨4, [a, b], [], by decide, by simpa using hc⟩
  | app _ _ => rcases h with ⟨a, b, hc, _, _⟩; exact ⟨5, [a, b], [], by decide, by simpa using hc⟩
  | lam _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩
    exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, hc⟩
  | forallE _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩
    exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, hc⟩
  | letE _ _ _ _ nd =>
    rcases h with ⟨a, b, c, d, hc, _, _, _, _⟩
    exact ⟨8, [a, b, c, d], [if nd then 1 else 0], by decide, hc⟩
  | lit _ => rcases h with ⟨a, hc, _⟩; exact ⟨9, [a], [], by decide, by simpa using hc⟩
  | mdata _ _ =>
    rcases h with ⟨a, b, hc, _, _⟩; exact ⟨10, [a, b], [], by decide, by simpa using hc⟩
  | proj _ _ _ =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩; exact ⟨11, [a, b, c], [], by decide, by simpa using hc⟩

/-- Exact `CValHeapFaithful.expr_data_faithful` discharge from `LkLiveHeapInv rt H m`! -/
theorem liveExprIn_data_eq {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {p : BitVec 64}
    {e : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64} {R : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m) : d = e.data := by
  obtain ⟨tag, objs, tail, _, _, _, hzone⟩ := liveExprIn_ctor_data he
  rcases hzone with ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hpers, _⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    have hwO : o.pay.Wf o.hdr o.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf p o ho).2.2.2.2.2.1
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [sep_assoc] at hobj
    have hhdrEq : o.hdr = hdr := by
      have h1 : UpHdrAt m p o.hdr := ⟨_, hobj⟩
      have hm1 := hm; rw [sep_assoc] at hm1
      have h2 : UpHdrAt m p hdr := ⟨_, hm1⟩
      exact upHdrAt_det h1 h2
    rw [hpay] at hobj hwO
    have hfit : (scalarToBytes i64 e.data).length + tail.length ≤ 2 ^ 64 := by
      have h4 := hwO.2.2.2.1; have h5 := hwO.2.2.2.2
      simp only [List.length_append] at h4; omega
    dsimp only [LkObjPayload.atPtr] at hobj
    rw [sep_comm (LeanObjHdr.bytesRep.atPtr p o.hdr), sep_assoc] at hobj
    rw [sep_assoc, sep_assoc, sep_comm (array64 (p + 8#64) objs), sep_assoc] at hobj
    rw [show bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data ++ tail) =
        (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) e.data ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
           BitVec.ofNat 64 (scalarToBytes i64 e.data).length) tail) from
      eq_append_At _ _ _ hfit] at hobj
    rw [sep_assoc] at hobj
    have hoff : p + 8#64 + (hdr.other.setWidth 64 <<< 3) =
        p + BitVec.ofNat 64 (8 + objs.length * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have hlt := hdr.other.isLt
      have hoth' : hdr.other.toNat = objs.length := by rw [← hhdrEq]; exact hoth
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 64),
        Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, hoth',
        Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
    have hc1 : UpCell64 m (p + BitVec.ofNat 64 (8 + objs.length * 8)) e.data := ⟨_, hobj⟩
    have hmD : (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R)) m := by
      rw [sep_comm (LeanObjHdr.bytesRep.atPtr p hdr), sep_assoc] at hm; exact hm
    rw [hoff] at hmD
    have hc2 : UpCell64 m (p + BitVec.ofNat 64 (8 + objs.length * 8)) d := ⟨_, hmD⟩
    exact upCell64_det hc2 hc1
  · cases hpers

/-! ## 5. Separation-Logic Cell-Replacement Lemma (`sep_cell32_replace`) & Frozen Interface -/

/-- Exact separation-logic frame-update lemma for any 32-bit cell (e.g., `opsPtr + 48#64`
`err_buf` in `DeclCicBridgeCore.CValHeapFaithful.err_zero_stable`): overwriting a separated
32-bit cell preserves EVERY disjoint spatial predicate `P` untouched! -/
theorem sep_cell32_replace {P : Mem 64 → Prop} {p : BitVec 64} {v1 oldE v2 : BitVec 32}
    {m mw mR : Mem 64}
    (hP : (P ⋆ cell (t := i32) p v1) m)
    (hm : (cell (t := i32) p oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) p v2 ⋆ Eq mR) mw) :
    (P ⋆ cell (t := i32) p v2) mw := by
  obtain ⟨mP, mC1, hu1, hd1, hPmP, hC1⟩ := sep_iff.mp hP
  obtain ⟨mC0, mR0, hu0, hd0, hC0, hR0⟩ := sep_iff.mp hm
  obtain ⟨mC2, mR2, hu2, hd2, hC2, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hC1' : mC1 = (scalarToBytes i32 v1).At p := hC1.symm
  have hC0' : mC0 = (scalarToBytes i32 oldE).At p := hC0.symm
  subst hC1'; subst hC0'
  have hlen1 : (scalarToBytes i32 v1).length = 4 := scalarToBytes_length i32 v1
  have hlen0 : (scalarToBytes i32 oldE).length = 4 := scalarToBytes_length i32 oldE
  have hdomEq : ∀ k : BitVec 64,
      k ∈ (scalarToBytes i32 v1).At p ↔ k ∈ (scalarToBytes i32 oldE).At p := by
    intro k; rw [mem_At_iff, mem_At_iff, hlen1, hlen0]
  have hmPR : mP = mR := by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    by_cases hk : k ∈ (scalarToBytes i32 oldE).At p
    · have hk1 : k ∈ (scalarToBytes i32 v1).At p := (hdomEq k).mpr hk
      have hnp : k ∉ mP := fun hp =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hp, hk1⟩)
      have hnr : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd0 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnr]
    · have hk1 : k ∉ (scalarToBytes i32 v1).At p := fun h => hk ((hdomEq k).mp h)
      have hm1 : m[k]? = mP[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk1, Option.none_or]
      have hm0 : m[k]? = mR[k]? := by
        rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hk, Option.or_none]
      exact hm1.symm.trans hm0
  subst hmPR
  have hcomm : (Eq mP ⋆ cell (t := i32) p v2) mw := by
    rw [sep_comm]; exact sep_iff.mpr ⟨mC2, mP, hu2, hd2, hC2, rfl⟩
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp hcomm
  subst hA
  exact sep_iff.mpr ⟨mP, mB, huA, hdA, hPmP, hB⟩

/-- **Frozen Shared Concrete Heap Denotation Interface (`LkConcreteHeapDen rt`)**
based on tracked `LkHeapMap` (ZERO raw-memory unaligned scanning) and footprint-scoped
monotonicity, unlocking all Wave-B workers (`2a`, `2b`, `2c`, `2d`, `3a`, `3b`) simultaneously. -/
structure LkConcreteHeapDen (rt : BitVec 64) where
  heapCore  : LkHeapMap → Mem 64 → Prop
  heapInv   : LkHeapMap → Mem 64 → Prop
  heapLeOn  : (BitVec 64 → Prop) → LkHeapMap → LkHeapMap → Prop
  heapLe    : LkHeapMap → LkHeapMap → Prop
  closedOn  : LkHeapMap → (BitVec 64 → Prop) → Prop
  denName   : LkHeapMap → BitVec 64 → LkName → Prop
  denLevel  : LkHeapMap → BitVec 64 → LkLevel → Prop
  denLit    : LkHeapMap → BitVec 64 → LkLiteral → Prop
  denExpr   : LkHeapMap → BitVec 64 → LkExpr → Prop
  denCInfo  : LkHeapMap → BitVec 64 → LkConstInfo → Prop
  denDecl   : LkHeapMap → BitVec 64 → LkDecl → Prop
  denLps    : LkHeapMap → BitVec 64 → List LkName → Prop
  denNat    : LkHeapMap → BitVec 64 → Nat → Prop
  denStr    : LkHeapMap → BitVec 64 → List UInt8 → Prop
  denEnvMem : LkHeapMap → BitVec 64 → LkEnv → Mem 64 → Prop
  denLctx   : Spec.VEnv → LkEnv → List LkName → LkHeapMap → Mem 64 → BitVec 64 → VLCtx → Prop
  heapInv_of_core  : ∀ {H m F}, (heapCore H ⋆ F) m → heapInv H m
  heapInv_rtBacked : ∀ {H m}, heapInv H m → LkRtMemBacked rt m
  heapInv_wf       : ∀ {H m}, heapInv H m → LkHeapWf H
  heapLeOn_refl    : ∀ S H, heapLeOn S H H
  heapLeOn_trans   : ∀ {S H1 H2 H3}, heapLeOn S H1 H2 → heapLeOn S H2 H3 → heapLeOn S H1 H3
  heapLeOn_anti    : ∀ {S S' H H'}, (∀ p, S' p → S p) → heapLeOn S H H' → heapLeOn S' H H'
  heapLe_to_on     : ∀ {S H H'}, heapLe H H' → heapLeOn S H H'
  heapLe_refl      : ∀ H, heapLe H H
  heapLe_trans     : ∀ {H1 H2 H3}, heapLe H1 H2 → heapLe H2 H3 → heapLe H1 H3
  closedOn_true    : ∀ H, closedOn H (fun _ => True)
  denName_func  : ∀ {H p v1 v2}, LkHeapWf H → denName H p v1 → denName H p v2 → v1 = v2
  denLevel_func : ∀ {H p v1 v2}, LkHeapWf H → denLevel H p v1 → denLevel H p v2 → v1 = v2
  denLit_func   : ∀ {H p v1 v2}, LkHeapWf H → denLit H p v1 → denLit H p v2 → v1 = v2
  denExpr_func  : ∀ {H p v1 v2}, LkHeapWf H → denExpr H p v1 → denExpr H p v2 → v1 = v2
  denCInfo_func : ∀ {H p v1 v2}, LkHeapWf H → denCInfo H p v1 → denCInfo H p v2 → v1 = v2
  denDecl_func  : ∀ {H p v1 v2}, LkHeapWf H → denDecl H p v1 → denDecl H p v2 → v1 = v2
  denLps_func   : ∀ {H p v1 v2}, LkHeapWf H → denLps H p v1 → denLps H p v2 → v1 = v2
  denNat_func   : ∀ {H p v1 v2}, LkHeapWf H → denNat H p v1 → denNat H p v2 → v1 = v2
  denStr_func   : ∀ {H p v1 v2}, LkHeapWf H → denStr H p v1 → denStr H p v2 → v1 = v2
  denName_mono_on  : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denName H p v → denName H' p v
  denLevel_mono_on : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denLevel H p v → denLevel H' p v
  denLit_mono_on   : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denLit H p v → denLit H' p v
  denExpr_mono_on  : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denExpr H p v → denExpr H' p v
  denCInfo_mono_on : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denCInfo H p v → denCInfo H' p v
  denDecl_mono_on  : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denDecl H p v → denDecl H' p v
  denLps_mono_on   : ∀ {S H H' p v}, heapLeOn S H H' → closedOn H S → S p →
    denLps H p v → denLps H' p v
  denNat_mono_on   : ∀ {S H H' p v}, heapLeOn S H H' → S p → denNat H p v → denNat H' p v
  denStr_mono_on   : ∀ {S H H' p v}, heapLeOn S H H' → S p → denStr H p v → denStr H' p v
  denExpr_bvarBounded : ∀ {H p e}, denExpr H p e → e.BVarRangeBounded
  denExpr_data_eq : ∀ {H m p e hdr d R}, heapInv H m → denExpr H p e →
    (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m → d = e.data

/-- Canonical tracked-`LkHeapMap` concrete `LkConcreteHeapDen rt`. -/
@[expose] def lkConcreteHeapDen (rt : BitVec 64) : LkConcreteHeapDen rt where
  heapCore := LkLiveHeapInvCore rt; heapInv := LkLiveHeapInv rt
  heapLeOn := LkHeapLeOn; heapLe := LkHeapLe; closedOn := HeapClosed
  denName := LiveNameIn; denLevel := LiveLevelIn; denLit := LiveLitIn
  denExpr := LiveExprIn; denCInfo := LiveCInfoIn; denDecl := LiveDeclIn
  denLps := LiveLpsIn; denNat := LiveNatIn; denStr := LiveStrIn
  denEnvMem := lkEnvLiveMem; denLctx := LiveVLCtxIn
  heapInv_of_core := lkLiveHeapInv_of_core
  heapInv_rtBacked := lkLiveHeapInv_to_rtMemBacked
  heapInv_wf := lkLiveHeapInv_wf
  heapLeOn_refl := LkHeapLeOn.refl; heapLeOn_trans := LkHeapLeOn.trans
  heapLeOn_anti := LkHeapLeOn.anti; heapLe_to_on := LkHeapLe.to_on
  heapLe_refl := LkHeapLe.refl; heapLe_trans := LkHeapLe.trans
  closedOn_true := heapClosed_true
  denName_func  := fun hwf => liveNameIn_func hwf
  denLevel_func := fun hwf => liveLevelIn_func hwf
  denLit_func   := fun hwf => liveLitIn_func hwf
  denExpr_func  := fun hwf => liveExprIn_func hwf
  denCInfo_func := fun hwf => liveCInfoIn_func hwf
  denDecl_func  := fun hwf => liveDeclIn_func hwf
  denLps_func   := fun hwf => liveLpsIn_func hwf
  denNat_func   := fun hwf => liveNatIn_func hwf
  denStr_func   := fun hwf => liveStrIn_func hwf
  denName_mono_on := fun h hcl hS => liveNameIn_mono_on h hcl hS
  denLevel_mono_on := fun h hcl hS => liveLevelIn_mono_on h hcl hS
  denLit_mono_on := fun h hcl hS => liveLitIn_mono_on h hcl hS
  denExpr_mono_on := fun h hcl hS => liveExprIn_mono_on h hcl hS
  denCInfo_mono_on := fun h hcl hS => liveCInfoIn_mono_on h hcl hS
  denDecl_mono_on := fun h hcl hS => liveDeclIn_mono_on h hcl hS
  denLps_mono_on := fun h hcl hS => liveLpsIn_mono_on h hcl hS
  denNat_mono_on := fun h hS => liveNatIn_mono_on h hS
  denStr_mono_on := fun h hS => liveStrIn_mono_on h hS
  denExpr_bvarBounded := liveExprIn_bvarBounded
  denExpr_data_eq := liveExprIn_data_eq

/-! ### Global Monotonicity Corollaries on `LkConcreteHeapDen` -/

theorem LkConcreteHeapDen.denName_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : LkName} (h : D.heapLe H H') :
    D.denName H p v → D.denName H' p v :=
  D.denName_mono_on (D.heapLe_to_on h) (D.closedOn_true H) trivial
theorem LkConcreteHeapDen.denLevel_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : LkLevel} (h : D.heapLe H H') :
    D.denLevel H p v → D.denLevel H' p v :=
  D.denLevel_mono_on (D.heapLe_to_on h) (D.closedOn_true H) trivial
theorem LkConcreteHeapDen.denLit_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : LkLiteral} (h : D.heapLe H H') :
    D.denLit H p v → D.denLit H' p v :=
  D.denLit_mono_on (D.heapLe_to_on h) (D.closedOn_true H) trivial
theorem LkConcreteHeapDen.denExpr_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : LkExpr} (h : D.heapLe H H') :
    D.denExpr H p v → D.denExpr H' p v :=
  D.denExpr_mono_on (D.heapLe_to_on h) (D.closedOn_true H) trivial
theorem LkConcreteHeapDen.denLps_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : List LkName} (h : D.heapLe H H') :
    D.denLps H p v → D.denLps H' p v :=
  D.denLps_mono_on (D.heapLe_to_on h) (D.closedOn_true H) trivial
theorem LkConcreteHeapDen.denNat_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} {p : BitVec 64} {v : Nat} (h : D.heapLe H H') :
    D.denNat H p v → D.denNat H' p v :=
  D.denNat_mono_on (S := fun _ => True) (D.heapLe_to_on h) trivial

/-! ## 6. Bridges to `DeclCicBridgeCore.CValHeapFaithful` & `EngineWpFullCic.TcDen` -/

/-- Parameterized bridge from `D : LkConcreteHeapDen rt` to `DeclCicBridgeCore.LkHeapDen`,
taking `heapOf : Mem 64 → LkHeapMap → Prop` (e.g., separating `D.heapCore H` from `opsPtr + 48`)
and explicit `(denVExpr, denLctx, denEnv)`. -/
@[expose] def LkConcreteHeapDen.toLkHeapDenWith {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (heapOf : Mem 64 → LkHeapMap → Prop)
    (denVExpr : Mem 64 → BitVec 64 → VExpr → Prop)
    (denLctx : Mem 64 → BitVec 64 → VLCtx → Prop)
    (denEnv : Mem 64 → BitVec 64 → LkEnv → Prop) : LkHeapDen where
  denName  := fun m p nm  => ∃ H, heapOf m H ∧ D.denName H p nm
  denLps   := fun m p lps => ∃ H, heapOf m H ∧ D.denLps H p lps
  denExpr  := fun m p e   => ∃ H, heapOf m H ∧ D.denExpr H p e
  denVExpr := denVExpr
  denLctx  := denLctx
  denEnv   := denEnv

/-- Canonical `LkHeapDen` derived strictly from `D`'s own fields (`D.denLctx`, `D.denEnvMem`,
`D.heapCore`, `D.heapInv`) with customizable `heapOf`. -/
@[expose] def LkConcreteHeapDen.toLkHeapDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (heapOf : Mem 64 → LkHeapMap → Prop := fun m H => D.heapInv H m) : LkHeapDen :=
  D.toLkHeapDenWith heapOf
    (fun m p v => ∃ H eE, heapOf m H ∧ D.denExpr H p eE ∧
      TrExprS env lkenv lps .empty eE v)
    (fun m p Δ => ∃ H, heapOf m H ∧ D.denLctx env lkenv lps H m p Δ)
    (fun m ep e => ∃ H F, heapOf m H ∧ (D.heapCore H ⋆ D.denEnvMem H ep e ⋆ F) m)

/-- Exact `heapOf` relation separating `D.heapCore H` from `opsPtr + 48#64` (`err_buf`) via `⋆`,
making `CValHeapFaithful.err_zero_stable` preserve `H` identically! -/
@[expose] def LkConcreteHeapDen.cvalHeapOf {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (opsPtr : BitVec 64) (m : Mem 64) (H : LkHeapMap) : Prop :=
  ∃ (errBuf : BitVec 32) (F : Mem 64 → Prop),
    (D.heapCore H ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F) m

/-- Exact `CValHeapFaithful`-compatible `denEnv` bundling `D.heapCore H ⋆ lkAddDeclTcOpsMem
opsPtr addrs ... ⋆ D.denEnvMem H envPtr lkenv ⋆ F` plus `cv.Realizes H empty cvalPtr`. -/
@[expose] def LkConcreteHeapDen.cvalDenEnv {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (cvalPtr opsPtr : BitVec 64) (cv : LkConstantVal)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop),
    cv.Realizes H LkPersistMap.empty cvalPtr ∧
    (D.heapCore H ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     D.denEnvMem H envPtr lkenv ⋆ F) m

/-- Concrete `LkHeapDen` ready for direct `Env.DeclCicBridgeCore.CValHeapFaithful` instantiation
at `(rt, addrs, cvalPtr, opsPtr, env, lkenv, cv)`! -/
@[expose] def LkConcreteHeapDen.toCValLkHeapDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (cvalPtr opsPtr : BitVec 64)
    (env : Spec.VEnv) (lkenv : LkEnv) (cv : LkConstantVal) : LkHeapDen :=
  D.toLkHeapDenWith (D.cvalHeapOf opsPtr)
    (fun m p v => ∃ H eE, D.cvalHeapOf opsPtr m H ∧ D.denExpr H p eE ∧
      TrExprS env lkenv cv.levelParams .empty eE v)
    (fun m p Δ => ∃ H, D.cvalHeapOf opsPtr m H ∧ D.denLctx env lkenv cv.levelParams H m p Δ)
    (D.cvalDenEnv addrs cvalPtr opsPtr cv)

private theorem lkAddDeclTcOpsMem_split_err (ops : BitVec 64) (addrs : LkTcCallbackAddrs)
    (errBuf pad : BitVec 32) :
    lkAddDeclTcOpsMem ops addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
      addrs.addIndFn addrs.tcCtx errBuf pad =
    ((cell64 ops addrs.checkFn ⋆ cell64 (ops + 8#64) addrs.ensureSortFn ⋆
      cell64 (ops + 16#64) addrs.isPropFn ⋆ cell64 (ops + 24#64) addrs.isDefEqFn ⋆
      cell64 (ops + 32#64) addrs.addIndFn ⋆ cell64 (ops + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (ops + 52#64) pad) ⋆ cell (t := i32) (ops + 48#64) errBuf) := by
  dsimp only [lkAddDeclTcOpsMem]
  rw [sep_assoc _ (cell (t := i32) (ops + 48#64) errBuf),
    sep_comm (cell (t := i32) (ops + 48#64) errBuf), ← sep_assoc]

/-- Sanity theorem (`CValHeapFaithful.ops_slot`): every `opsPtr + {0,8,16,24,32,40}` slot
reads back the exact `addrs` callback pointer! -/
theorem LkConcreteHeapDen.toCValLkHeapDen_ops_slot {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {m : Mem 64} {off fnPtr : BitVec 64} {R : Mem 64 → Prop}
    (hEnv : (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv m envPtr lkenv)
    (hCell : (cell64 (opsPtr + off) fnPtr ⋆ R) m) :
    (off = 0#64 → fnPtr = addrs.checkFn) ∧
    (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
    (off = 16#64 → fnPtr = addrs.isPropFn) ∧
    (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
    (off = 32#64 → fnPtr = addrs.addIndFn) ∧
    (off = 40#64 → fnPtr = addrs.tcCtx) := by
  rcases hEnv with ⟨H, errBuf, pad, F, _, hm⟩
  dsimp only [lkAddDeclTcOpsMem] at hm
  rw [sep_assoc, sep_assoc] at hm
  rw [sep_comm (D.heapCore H), sep_assoc] at hm
  have h1 : UpCell64 m (opsPtr + off) fnPtr := ⟨R, hCell⟩
  have h40 : UpCell64 m (opsPtr + 40#64) addrs.tcCtx := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_comm _ (cell64 (opsPtr + 40#64) addrs.tcCtx),
      sep_assoc] at t; exact ⟨_, t⟩
  have h32 : UpCell64 m (opsPtr + 32#64) addrs.addIndFn := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_assoc,
      sep_comm _ (cell64 (opsPtr + 32#64) addrs.addIndFn), sep_assoc] at t; exact ⟨_, t⟩
  have h24 : UpCell64 m (opsPtr + 24#64) addrs.isDefEqFn := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm _ (cell64 (opsPtr + 24#64) addrs.isDefEqFn), sep_assoc] at t; exact ⟨_, t⟩
  have h16 : UpCell64 m (opsPtr + 16#64) addrs.isPropFn := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm _ (cell64 (opsPtr + 16#64) addrs.isPropFn), sep_assoc] at t; exact ⟨_, t⟩
  have h8 : UpCell64 m (opsPtr + 8#64) addrs.ensureSortFn := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (cell64 opsPtr addrs.checkFn), sep_assoc] at t; exact ⟨_, t⟩
  have h0 : UpCell64 m opsPtr addrs.checkFn := by
    have t := hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_assoc] at t; exact ⟨_, t⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; rw [BitVec.add_zero] at h1; exact upCell64_det h1 h0
  · subst h; exact upCell64_det h1 h8
  · subst h; exact upCell64_det h1 h16
  · subst h; exact upCell64_det h1 h24
  · subst h; exact upCell64_det h1 h32
  · subst h; exact upCell64_det h1 h40

private theorem cvalHeapOf_err_replace {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {opsPtr : BitVec 64} {m mw mR : Mem 64} {oldE : BitVec 32} {H : LkHeapMap}
    (hH : D.cvalHeapOf opsPtr m H)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw) :
    D.cvalHeapOf opsPtr mw H := by
  rcases hH with ⟨errBuf, F, hsep⟩
  rw [sep_assoc, sep_comm (cell (t := i32) (opsPtr + 48#64) errBuf), ← sep_assoc] at hsep
  have hrep := sep_cell32_replace hsep hm hmw
  rw [sep_assoc, sep_comm F, ← sep_assoc] at hrep
  exact ⟨0#32, F, hrep⟩

private theorem cvalSep_to_heapOf {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H : LkHeapMap} {opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {lkenv : LkEnv} {errBuf pad : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (hsep : (D.heapCore H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      D.denEnvMem H envPtr lkenv ⋆ F) m) :
    D.cvalHeapOf opsPtr m H := by
  let opsNoErr : Mem 64 → Prop :=
    cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
    cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
    cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
    cell (t := i32) (opsPtr + 52#64) pad
  have h1 : (D.heapCore H ⋆ (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆
      D.denEnvMem H envPtr lkenv ⋆ F) m := by
    rwa [lkAddDeclTcOpsMem_split_err] at hsep
  rw [sep_assoc, sep_assoc] at h1
  rw [sep_comm opsNoErr (cell (t := i32) (opsPtr + 48#64) errBuf),
    sep_assoc (cell (t := i32) (opsPtr + 48#64) errBuf),
    ← sep_assoc (D.heapCore H)] at h1
  exact ⟨errBuf, _, h1⟩

/-- Sanity theorem (`CValHeapFaithful.err_zero_stable`): zeroing `opsPtr + 48#64` (`err_buf`)
leaves `H` untouched and preserves `denEnv`, `denExpr`, `denVExpr`, and `denLps` trivially! -/
theorem LkConcreteHeapDen.toCValLkHeapDen_err_zero_stable {rt : BitVec 64}
    (D : LkConcreteHeapDen rt) {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {m mw mR : Mem 64} {oldE : BitVec 32}
    (hEnv : (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv m envPtr lkenv)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw) :
    (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv mw envPtr lkenv ∧
    (∀ p e, (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr m p e →
      (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr mw p e) ∧
    (∀ p v, (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denVExpr m p v →
      (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denVExpr mw p v) ∧
    (∀ p l, (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denLps m p l →
      (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denLps mw p l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hEnv with ⟨H, errBuf, pad, F, hcv, hsep⟩
    let opsNoErr : Mem 64 → Prop :=
      cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
      cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
      cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (opsPtr + 52#64) pad
    have h1 : (D.heapCore H ⋆ (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆
        D.denEnvMem H envPtr lkenv ⋆ F) m := by
      rwa [lkAddDeclTcOpsMem_split_err] at hsep
    rw [sep_assoc _ (D.denEnvMem H envPtr lkenv),
      ← sep_assoc (D.heapCore H) opsNoErr (cell (t := i32) (opsPtr + 48#64) errBuf),
      sep_assoc (D.heapCore H ⋆ opsNoErr),
      sep_comm (cell (t := i32) (opsPtr + 48#64) errBuf), ← sep_assoc] at h1
    have hrep := sep_cell32_replace h1 hm hmw
    rw [sep_assoc (D.heapCore H ⋆ opsNoErr),
      sep_comm (D.denEnvMem H envPtr lkenv ⋆ F), ← sep_assoc,
      sep_assoc (D.heapCore H) opsNoErr,
      ← sep_assoc _ (D.denEnvMem H envPtr lkenv)] at hrep
    rw [← lkAddDeclTcOpsMem_split_err] at hrep
    exact ⟨H, 0#32, pad, F, hcv, hrep⟩
  · intro p e ⟨H, hH, he⟩; exact ⟨H, cvalHeapOf_err_replace D hH hm hmw, he⟩
  · intro p v ⟨H, eE, hH, he, htr⟩; exact ⟨H, eE, cvalHeapOf_err_replace D hH hm hmw, he, htr⟩
  · intro p l ⟨H, hH, hl⟩; exact ⟨H, cvalHeapOf_err_replace D hH hm hmw, hl⟩

private theorem cval_extract_cells {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal} {m : Mem 64}
    (hEnv : ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv
      m envPtr lkenv) :
    ∃ (H : LkHeapMap) (np lp tp : BitVec 64),
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
      UpCell64 m (cvalPtr + 8#64) np ∧
      UpCell64 m (cvalPtr + 16#64) lp ∧
      UpCell64 m (cvalPtr + 24#64) tp ∧
      LiveNameIn H np cv.name ∧ LiveLpsIn H lp cv.levelParams ∧ LiveExprIn H tp cv.type := by
  rcases hEnv with ⟨H, errBuf, pad, F, hcv, hsep⟩
  have hHeapOf : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H :=
    cvalSep_to_heapOf (lkConcreteHeapDen rt) hsep
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, ⟨_, _, hzone⟩, hnm, hlps, hty⟩
  rcases hzone with ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩
  · have hinv : LkLiveHeapInv rt H m := by
      have t := hsep; rw [sep_assoc, sep_assoc] at t
      dsimp only [lkConcreteHeapDen] at t; exact ⟨_, t⟩
    obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    rw [array64_cons, array64_cons, array64_cons] at hobj
    have hnp : UpCell64 m (cvalPtr + 8#64) np := by
      have t := hobj
      rw [sep_assoc, sep_comm (LeanObjHdr.bytesRep.atPtr cvalPtr o.hdr), sep_assoc, sep_assoc,
        sep_assoc, sep_assoc, sep_assoc] at t
      exact ⟨_, t⟩
    have hlp : UpCell64 m (cvalPtr + 16#64) lp := by
      have t := hobj
      rw [sep_assoc, sep_comm (LeanObjHdr.bytesRep.atPtr cvalPtr o.hdr), sep_assoc, sep_assoc,
        sep_assoc, sep_assoc, sep_assoc, sep_comm (cell64 (cvalPtr + 8#64) np), sep_assoc] at t
      have ha : cvalPtr + 8#64 + 8 = cvalPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha] at t; exact ⟨_, t⟩
    have htp : UpCell64 m (cvalPtr + 24#64) tp := by
      have t := hobj
      rw [sep_assoc, sep_comm (LeanObjHdr.bytesRep.atPtr cvalPtr o.hdr), sep_assoc, sep_assoc,
        sep_assoc, sep_assoc, sep_assoc, sep_comm (cell64 (cvalPtr + 8#64) np), sep_assoc,
        sep_comm (cell64 (cvalPtr + 8#64 + 8) lp), sep_assoc] at t
      have ha : cvalPtr + 8#64 + 8 + 8 = cvalPtr + 24#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [ha, sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
    exact ⟨H, np, lp, tp, hHeapOf, hnp, hlp, htp, hnm, hlps, hty⟩
  · cases hpers

/-- Sanity theorem (`CValHeapFaithful.cval_fields`): reading `cvalPtr + {8,16,24}` yields
`(cv.name, cv.levelParams, cv.type)` in `toCValLkHeapDen`! -/
theorem toCValLkHeapDen_cval_fields {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {m : Mem 64} {nmP lpsP tyP : BitVec 64} {R0 R1 R2 : Mem 64 → Prop}
    (hEnv : ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv
      m envPtr lkenv)
    (h0 : (cell64 (cvalPtr + 8#64) nmP ⋆ R0) m)
    (h1 : (cell64 (cvalPtr + 16#64) lpsP ⋆ R1) m)
    (h2 : (cell64 (cvalPtr + 24#64) tyP ⋆ R2) m) :
    ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denName
      m nmP cv.name ∧
    ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denLps
      m lpsP cv.levelParams ∧
    ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr
      m tyP cv.type := by
  obtain ⟨H, np, lp, tp, hHeapOf, hnp, hlp, htp, hnm, hlps, hty⟩ := cval_extract_cells hEnv
  have he0 : nmP = np := upCell64_det ⟨R0, h0⟩ hnp
  have he1 : lpsP = lp := upCell64_det ⟨R1, h1⟩ hlp
  have he2 : tyP = tp := upCell64_det ⟨R2, h2⟩ htp
  subst he0; subst he1; subst he2
  dsimp only [LkConcreteHeapDen.toCValLkHeapDen, LkConcreteHeapDen.toLkHeapDenWith,
    lkConcreteHeapDen]
  exact ⟨⟨H, hHeapOf, hnm⟩, ⟨H, hHeapOf, hlps⟩, ⟨H, hHeapOf, hty⟩⟩

/-- Sanity theorem (`CValHeapFaithful.cval_lps_ty`): projection corollary of `cval_fields`. -/
theorem toCValLkHeapDen_cval_lps_ty {rt : BitVec 64}
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {m : Mem 64} {lpsP tyP : BitVec 64} {R1 R2 : Mem 64 → Prop}
    (hEnv : ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denEnv
      m envPtr lkenv)
    (h1 : (cell64 (cvalPtr + 16#64) lpsP ⋆ R1) m)
    (h2 : (cell64 (cvalPtr + 24#64) tyP ⋆ R2) m) :
    ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denLps
      m lpsP cv.levelParams ∧
    ((lkConcreteHeapDen rt).toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr
      m tyP cv.type := by
  obtain ⟨H, _, lp, tp, hHeapOf, _, hlp, htp, _, hlps, hty⟩ := cval_extract_cells hEnv
  have he1 : lpsP = lp := upCell64_det ⟨R1, h1⟩ hlp
  have he2 : tyP = tp := upCell64_det ⟨R2, h2⟩ htp
  subst he1; subst he2
  dsimp only [LkConcreteHeapDen.toCValLkHeapDen, LkConcreteHeapDen.toLkHeapDenWith,
    lkConcreteHeapDen]
  exact ⟨⟨H, hHeapOf, hlps⟩, ⟨H, hHeapOf, hty⟩⟩

/-- Sanity theorem (`CValHeapFaithful.expr_data_faithful`): `toCValLkHeapDen` discharges
`expr_data_faithful` directly from `D.denExpr_data_eq`! -/
theorem LkConcreteHeapDen.toCValLkHeapDen_expr_data_faithful {rt : BitVec 64}
    (D : LkConcreteHeapDen rt) {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {eP : BitVec 64} {eE : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (he : (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr m eP eE)
    (hm : (LeanObjHdr.bytesRep.atPtr eP hdr ⋆
      cell64 (eP + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m) : d = eE.data := by
  rcases he with ⟨H, ⟨errBuf, F, hsep⟩, hE⟩
  rw [sep_assoc] at hsep
  exact D.denExpr_data_eq (D.heapInv_of_core hsep) hE hm

/-- Sanity theorem (`CValHeapFaithful.ty_denV`): `toCValLkHeapDen` discharges `ty_denV` directly! -/
theorem LkConcreteHeapDen.toCValLkHeapDen_ty_denV {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr : BitVec 64}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {m : Mem 64} {tyP : BitVec 64} {ty' : VExpr}
    (hty : (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denExpr m tyP cv.type)
    (htr : TrExprS env lkenv cv.levelParams .empty cv.type ty') :
    (D.toCValLkHeapDen addrs cvalPtr opsPtr env lkenv cv).denVExpr m tyP ty' := by
  rcases hty with ⟨H, hH, he⟩; exact ⟨H, cv.type, hH, he, htr⟩

/-- Footprint-scoped `cvalDenEnv` preservation across `LkHeapLeOn S H H'` (e.g., `lk_dec`
freeing a dead temporary `q ∉ S` while keeping `cvalPtr` and `lkenv` entries inside closed `S`)! -/
theorem cvalDenEnv_mono_on {rt : BitVec 64} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {addrs : LkTcCallbackAddrs} {cvalPtr opsPtr envPtr : BitVec 64}
    {lkenv : LkEnv} {cv : LkConstantVal} {errBuf pad : BitVec 32} {F : Mem 64 → Prop}
    {m m' : Mem 64}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hScv : S cvalPtr)
    (hcovNm : ∀ p nm, LiveNameIn H p nm → lkenv.find? nm ≠ none → S p)
    (hcovCi : ∀ p ci, LiveCInfoIn H p ci → (∃ nm, lkenv.find? nm = some ci) → S p)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hMem : (LkLiveHeapInvCore rt H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      lkEnvLiveMem H envPtr lkenv ⋆ F) m)
    (hStep : ∀ P, (LkLiveHeapInvCore rt H ⋆ P) m → (LkLiveHeapInvCore rt H' ⋆ P) m') :
    (lkConcreteHeapDen rt).cvalDenEnv addrs cvalPtr opsPtr cv m' envPtr lkenv := by
  have h1 : (LkLiveHeapInvCore rt H ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvLiveMem H envPtr lkenv ⋆ F))) m := by
    rw [sep_assoc, sep_assoc] at hMem; exact hMem
  have h2 := hStep _ h1
  obtain ⟨mA, mB, hu, hd, hCore', hRest⟩ := sep_iff.mp h2
  obtain ⟨mO, mEF, hu1, hd1, hOps, hEF⟩ := sep_iff.mp hRest
  obtain ⟨mE, mF, hu2, hd2, hEnvM, hFM⟩ := sep_iff.mp hEF
  have hEnvM' := lkEnvLiveMem_mono_on hm hcl hcovNm hcovCi hEnvM
  have hcomb : (LkLiveHeapInvCore rt H' ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      lkEnvLiveMem H' envPtr lkenv ⋆ F) m' := by
    have hEF' : (lkEnvLiveMem H' envPtr lkenv ⋆ F) mEF :=
      sep_iff.mpr ⟨mE, mF, hu2, hd2, hEnvM', hFM⟩
    have hRest' : (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvLiveMem H' envPtr lkenv ⋆ F)) mB :=
      sep_iff.mpr ⟨mO, mEF, hu1, hd1, hOps, hEF'⟩
    have hTop : (LkLiveHeapInvCore rt H' ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         (lkEnvLiveMem H' envPtr lkenv ⋆ F))) m' :=
      sep_iff.mpr ⟨mA, mB, hu, hd, hCore', hRest'⟩
    rw [← sep_assoc, ← sep_assoc] at hTop; exact hTop
  dsimp only [LkConcreteHeapDen.cvalDenEnv, lkConcreteHeapDen]
  exact ⟨H', errBuf, pad, F, liveCValIn_mono_on hm hcl hScv hcv, hcomb⟩

/-! ### Bridges to `EngineWpFullCic.TcDen` (`LkTcDen`) -/

structure TcDenLe (d1 d2 : LkTcDen) : Prop where
  expr_le  : ∀ p e, d1.expr p e → d2.expr p e
  level_le : ∀ p u, d1.level p u → d2.level p u
  lit_le   : ∀ p l, d1.lit p l → d2.lit p l
  lps_le   : ∀ p xs, d1.lps p xs → d2.lps p xs
  name_le  : ∀ p nm, d1.name p nm → d2.name p nm
  nat_le   : ∀ p n, d1.nat p n → d2.nat p n

@[expose] def LkConcreteHeapDen.toTcDenAt {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (H : LkHeapMap) : LkTcDen where
  expr := D.denExpr H; level := D.denLevel H; lit := D.denLit H
  lps := D.denLps H; name := D.denName H; nat := D.denNat H

theorem LkConcreteHeapDen.toTcDenAt_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {H H' : LkHeapMap} (h : D.heapLe H H') : TcDenLe (D.toTcDenAt H) (D.toTcDenAt H') where
  expr_le := fun _ _ => D.denExpr_mono h; level_le := fun _ _ => D.denLevel_mono h
  lit_le := fun _ _ => D.denLit_mono h; lps_le := fun _ _ => D.denLps_mono h
  name_le := fun _ _ => D.denName_mono h; nat_le := fun _ _ => D.denNat_mono h

@[expose] def toTcDenOfHeap (H : LkHeapMap) : LkTcDen where
  expr := fun p e => e.Realizes H LkPersistMap.empty p
  level := fun p u => u.Realizes H LkPersistMap.empty p
  lit := fun p l => l.Realizes H LkPersistMap.empty p
  lps := fun p xs => LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) xs p
  name := fun p nm => nm.Realizes H LkPersistMap.empty p
  nat := fun p n => LkNatTwoZone H LkPersistMap.empty p n

theorem toTcDenOfHeap_mono {H H' : LkHeapMap} (hm : LkHeapMono H H') :
    TcDenLe (toTcDenOfHeap H) (toTcDenOfHeap H') where
  expr_le := fun _ _ => lkExpr_realizes_mono hm; level_le := fun _ _ => lkLevel_realizes_mono hm
  lit_le := fun _ l h => by
    cases l with
    | natVal _ =>
      rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkNatTwoZone_mono hm hn⟩
    | strVal _ =>
      rcases h with ⟨sp, hc, hs⟩; exact ⟨sp, lkTwoZoneCtor_mono hm hc, lkStringRealizes_mono hm hs⟩
  lps_le := fun _ _ =>
    lkListRealizes_mono hm (fun _ _ => Core.ProofsTwoZone.lkName_realizes_mono hm)
  name_le := fun _ _ => Core.ProofsTwoZone.lkName_realizes_mono hm
  nat_le := fun _ _ => lkNatTwoZone_mono hm

@[expose] def LkConcreteHeapDen.toTcDenUnion {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (Reach : LkHeapMap → Prop) : LkTcDen where
  expr := fun p e => ∃ H, Reach H ∧ D.denExpr H p e
  level := fun p u => ∃ H, Reach H ∧ D.denLevel H p u
  lit := fun p l => ∃ H, Reach H ∧ D.denLit H p l
  lps := fun p xs => ∃ H, Reach H ∧ D.denLps H p xs
  name := fun p nm => ∃ H, Reach H ∧ D.denName H p nm
  nat := fun p n => ∃ H, Reach H ∧ D.denNat H p n

theorem LkConcreteHeapDen.toTcDenUnion_expr_func {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {Reach : LkHeapMap → Prop}
    (hdir : ∀ H1 H2, Reach H1 → Reach H2 →
      ∃ H3, LkHeapWf H3 ∧ D.heapLe H1 H3 ∧ D.heapLe H2 H3)
    {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : (D.toTcDenUnion Reach).expr p e1) (h2 : (D.toTcDenUnion Reach).expr p e2) : e1 = e2 := by
  rcases h1 with ⟨H1, hr1, he1⟩; rcases h2 with ⟨H2, hr2, he2⟩
  obtain ⟨H3, hwf3, h13, h23⟩ := hdir H1 H2 hr1 hr2
  exact D.denExpr_func hwf3 (D.denExpr_mono h13 he1) (D.denExpr_mono h23 he2)

theorem LkConcreteHeapDen.toTcDenAt_le_union {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {Reach : LkHeapMap → Prop} {H : LkHeapMap} (hH : Reach H) :
    TcDenLe (D.toTcDenAt H) (D.toTcDenUnion Reach) where
  expr_le := fun _ _ h => ⟨H, hH, h⟩; level_le := fun _ _ h => ⟨H, hH, h⟩
  lit_le := fun _ _ h => ⟨H, hH, h⟩; lps_le := fun _ _ h => ⟨H, hH, h⟩
  name_le := fun _ _ h => ⟨H, hH, h⟩; nat_le := fun _ _ h => ⟨H, hH, h⟩

end

/-! ## 7. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkHeapDen
#assert_std3 LkTcDen
#assert_std3 LkHeapWf
#assert_std3 lkHeapWf_twoZoneWf
#assert_std3 LkObjCsSzWf
#assert_std3 lkObjCsSzWf_mkCtor
#assert_std3 LiveNameIn
#assert_std3 LiveLpsIn
#assert_std3 LiveLevelIn
#assert_std3 LiveLitIn
#assert_std3 LiveExprIn
#assert_std3 LiveCInfoIn
#assert_std3 LiveDeclIn
#assert_std3 LiveNatIn
#assert_std3 LiveStrIn
#assert_std3 LiveVLCtxChainIn
#assert_std3 LiveVLCtxIn
#assert_std3 lkEnvLiveMem
#assert_std3 LkHeapLeOn
#assert_std3 LkHeapLe
#assert_std3 HeapClosed
#assert_std3 HeapReach
#assert_std3 LkHeapLeOn.refl
#assert_std3 LkHeapLeOn.trans
#assert_std3 LkHeapLeOn.anti
#assert_std3 LkHeapLeOn.to_lkHeapMonoOn
#assert_std3 LkHeapLe.refl
#assert_std3 LkHeapLe.trans
#assert_std3 LkHeapLe.to_on
#assert_std3 LkHeapLe.to_lkHeapMono
#assert_std3 heapClosed_true
#assert_std3 heapClosed_reach
#assert_std3 lkHeapLe_of_alloc
#assert_std3 lkHeapLeOn_of_insert_outside
#assert_std3 lkHeapLeOn_of_free
#assert_std3 lkHeapLe_of_rcUpdate
#assert_std3 lkHeapLe_of_incAtN
#assert_std3 lkHeapLe_of_decSharedAt
#assert_std3 lkHeapLeOn_of_dec
#assert_std3 liveStrIn_mono_on
#assert_std3 liveNatIn_mono_on
#assert_std3 liveNameIn_mono_on
#assert_std3 liveLpsIn_mono_on
#assert_std3 liveLevelIn_mono_on
#assert_std3 liveLitIn_mono_on
#assert_std3 liveExprIn_mono_on
#assert_std3 liveCValIn_mono_on
#assert_std3 liveCInfoIn_mono_on
#assert_std3 liveDeclIn_mono_on
#assert_std3 liveVLCtxChainIn_mono_on
#assert_std3 lkEnvLiveMem_mono_on
#assert_std3 liveStrIn_mono
#assert_std3 liveNatIn_mono
#assert_std3 liveNameIn_mono
#assert_std3 liveLpsIn_mono
#assert_std3 liveLevelIn_mono
#assert_std3 liveLitIn_mono
#assert_std3 liveExprIn_mono
#assert_std3 liveCInfoIn_mono
#assert_std3 liveDeclIn_mono
#assert_std3 liveVLCtxChainIn_mono
#assert_std3 lkEnvLiveMem_mono
#assert_std3 liveNameIn_func
#assert_std3 liveLpsIn_func
#assert_std3 liveLevelIn_func
#assert_std3 liveLitIn_func
#assert_std3 liveExprIn_func
#assert_std3 liveCInfoIn_func
#assert_std3 liveDeclIn_func
#assert_std3 liveNatIn_func
#assert_std3 liveStrIn_func
#assert_std3 lkEnvLiveMem_func
#assert_std3 liveExprIn_bvarBounded
#assert_std3 LkRtMemBacked
#assert_std3 LkLiveHeapInvCore
#assert_std3 LkLiveHeapInv
#assert_std3 lkLiveHeapInv_of_core
#assert_std3 lkLiveHeapInv_to_rtMemBacked
#assert_std3 lkLiveHeapInv_wf
#assert_std3 lkLiveHeapInv_twoZoneWf
#assert_std3 lkLiveHeapInv_csSzWf
#assert_std3 lkHeapZoneInv_to_liveHeapInv
#assert_std3 lkTwoZoneInv_to_liveHeapInv
#assert_std3 lkLiveHeapInvCore_obj_sep
#assert_std3 lkLiveHeapInv_obj_sep
#assert_std3 liveExprIn_data_eq
#assert_std3 sep_cell32_replace
#assert_std3 LkConcreteHeapDen
#assert_std3 lkConcreteHeapDen
#assert_std3 LkConcreteHeapDen.denName_mono
#assert_std3 LkConcreteHeapDen.denLevel_mono
#assert_std3 LkConcreteHeapDen.denLit_mono
#assert_std3 LkConcreteHeapDen.denExpr_mono
#assert_std3 LkConcreteHeapDen.denLps_mono
#assert_std3 LkConcreteHeapDen.denNat_mono
#assert_std3 LkConcreteHeapDen.toLkHeapDenWith
#assert_std3 LkConcreteHeapDen.toLkHeapDen
#assert_std3 LkConcreteHeapDen.cvalHeapOf
#assert_std3 LkConcreteHeapDen.cvalDenEnv
#assert_std3 LkConcreteHeapDen.toCValLkHeapDen
#assert_std3 LkConcreteHeapDen.toCValLkHeapDen_ops_slot
#assert_std3 LkConcreteHeapDen.toCValLkHeapDen_err_zero_stable
#assert_std3 toCValLkHeapDen_cval_fields
#assert_std3 toCValLkHeapDen_cval_lps_ty
#assert_std3 LkConcreteHeapDen.toCValLkHeapDen_expr_data_faithful
#assert_std3 LkConcreteHeapDen.toCValLkHeapDen_ty_denV
#assert_std3 cvalDenEnv_mono_on
#assert_std3 TcDenLe
#assert_std3 LkConcreteHeapDen.toTcDenAt
#assert_std3 LkConcreteHeapDen.toTcDenAt_mono
#assert_std3 toTcDenOfHeap
#assert_std3 toTcDenOfHeap_mono
#assert_std3 LkConcreteHeapDen.toTcDenUnion
#assert_std3 LkConcreteHeapDen.toTcDenUnion_expr_func
#assert_std3 LkConcreteHeapDen.toTcDenAt_le_union

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
