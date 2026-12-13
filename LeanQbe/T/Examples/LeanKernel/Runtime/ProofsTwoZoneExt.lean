/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Generalized Two-Zone Invariant with External `C0MultiHeap` Buffers (`ProofsTwoZoneExt.lean`)

Extends `LkTwoZoneInv` with an explicit `extLive : AllocMap` (`LkTwoZoneExtInv`) tracking auxiliary
`C0MultiHeap` allocations owned by callers (e.g. `lk_rb_insert`'s 1024-byte path stack or
`LkHashMap` / `LkObjPtrPairSet` slot arrays) across `lk_alloc_ctor`, `lk_inc`, `lk_dec`, and
`lk_rb_mk_node` calls, while leaving `LkHeapZoneInv` and `LkTwoZoneInv` 100% untouched for
downstream `Core`/`Env`/`TypeChecker` compatibility.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open scoped LeanQbe.T.FC

/-! ## 1. Definitions & Framing Helpers -/

public section

/-- `ext` extended with one object pointer `p`. -/
@[expose] def lkExtSingle (ext : AllocMap) (p : BitVec 64) (cap : Nat) : AllocMap :=
  AllocMap.insert ext p cap

/-- `ext` extended with the live `C0MultiHeap` allocations of popped object `(p, o)`. -/
@[expose] def lkExtraLiveUnion (ext : AllocMap) (p : BitVec 64) (o : LkHeapObj) : AllocMap :=
  match o.pay.mpzBuf? with
  | none => AllocMap.insert ext p o.cap
  | some (mpD, lcap) => AllocMap.insert (AllocMap.insert ext p o.cap) mpD lcap

/-- Every address recorded in `ext` lies inside the spatial footprint of frame `F`, ensuring
automatic disjointness from any object separated from `F`. -/
@[expose] def LkExtFramed (ext : AllocMap) (F : Mem 64 → Prop) : Prop :=
  ∀ q c, ext q = some c → ∀ mF, F mF → q ∈ mF

/-- Two-zone invariant carrying an explicit `extLive : AllocMap` of live non-`LkObj` `C0MultiHeap`
buffers (e.g. scratch stacks or hash-table arrays). At `extLive = AllocMap.empty`, equivalent to
`LkTwoZoneInv`. -/
@[expose] def LkTwoZoneExtInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (H_persist : LkPersistMap) (extLive : AllocMap) : Mem 64 → Prop :=
  fun m =>
    (∀ p, H_heap p = none ∨ H_persist p = none) ∧
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 extLive 0 ⋆ LkPersistMem H_persist) m

theorem lkExtFramed_empty (F : Mem 64 → Prop) : LkExtFramed AllocMap.empty F :=
  fun _ _ h => by simp [AllocMap.empty] at h

theorem mem_dom_of_region_pos {p : BitVec 64} {n : Nat} (hn : 0 < n) {m : Mem 64}
    (h : region p n m) : p ∈ m :=
  region_mem_base hn h

theorem mem_dom_of_array64_pos {p : BitVec 64} {xs : List (BitVec 64)} (hx : 0 < xs.length)
    {m : Mem 64} (h : array64 p xs m) : p ∈ m := by
  cases xs with
  | nil => simp at hx
  | cons x tl =>
    rw [array64_cons] at h
    exact sep_mem_of_left h (fun _ => cell64_mem_base)

theorem mem_dom_of_lkSlot24Array_pos {p : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} (he : 0 < es.length)
    {m : Mem 64} (h : lkSlot24Array p es m) : p ∈ m := by
  cases es with
  | nil => simp at he
  | cons e tl =>
    unfold lkSlot24Array lkSlot24Cell at h
    exact sep_mem_of_left
      (sep_cast h (by ac_rfl) : (cell64 p e.1 ⋆ (cell64 (p + 8#64) e.2.1 ⋆
        cell64 (p + 16#64) e.2.2 ⋆ lkSlot24Array (p + 24#64) tl)) m)
      (fun _ => cell64_mem_base)

theorem lkExtFramed_insert {ext : AllocMap} {p : BitVec 64} {cap : Nat} {P F : Mem 64 → Prop}
    (hP : ∀ mP, P mP → p ∈ mP) (hF : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (P ⋆ F) := by
  intro q c hqc mPF hmPF
  by_cases hqp : q = p
  · subst hqp; exact sep_mem_of_left hmPF hP
  · rw [AllocMap.insert_ne _ hqp] at hqc
    exact sep_mem_of_left (sep_cast hmPF (by ac_rfl) : (F ⋆ P) mPF) (hF q c hqc)

theorem lkExtFramed_sep_right {ext : AllocMap} {P F : Mem 64 → Prop} (hF : LkExtFramed ext F) :
    LkExtFramed ext (P ⋆ F) := fun q c hqc _ hmPF =>
  sep_mem_of_left (sep_cast hmPF (by ac_rfl) : (F ⋆ P) _) (hF q c hqc)

theorem lkExtFramed_sep_left {ext : AllocMap} {P F : Mem 64 → Prop} (hP : LkExtFramed ext P) :
    LkExtFramed ext (P ⋆ F) := fun q c hqc _ hmPF =>
  sep_mem_of_left hmPF (hP q c hqc)

theorem lkExtFramed_disj_cell64 {ext : AllocMap} {p v : BitVec 64} {A F : Mem 64 → Prop}
    {m : Mem 64} (hf : LkExtFramed ext F) (hm : (cell64 p v ⋆ A ⋆ F) m) :
    ext p = none := by
  cases he : ext p with
  | none => rfl
  | some c =>
    exact False.elim (sep_disjoint_mem_ne
      (sep_cast hm (by ac_rfl) : (cell64 p v ⋆ (F ⋆ A)) m)
      (fun _ => cell64_mem_base)
      (fun _ h => sep_mem_of_left h (hf p c he)) rfl)

theorem lkExtFramed_disj_region {ext : AllocMap} {p : BitVec 64} {n : Nat} {A F : Mem 64 → Prop}
    {m : Mem 64} (hn : 0 < n) (hf : LkExtFramed ext F) (hm : (region p n ⋆ A ⋆ F) m) :
    ext p = none := by
  cases he : ext p with
  | none => rfl
  | some c =>
    exact False.elim (sep_disjoint_mem_ne
      (sep_cast hm (by ac_rfl) : (region p n ⋆ (F ⋆ A)) m)
      (fun _ => region_mem_base hn)
      (fun _ h => sep_mem_of_left h (hf p c he)) rfl)

theorem lkTwoZoneInv_to_extEmpty {rt : BitVec 64} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) :
    (LkTwoZoneExtInv rt H_heap H_persist AllocMap.empty ⋆ F) m := by
  rcases sep_pure_l.mp hm with ⟨hdisj, hm1⟩
  refine sep_pure_l.mpr ⟨hdisj, sep_cast (lkHeapZoneInv_to_core
    (sep_cast hm1 (by ac_rfl) :
      (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m)
    (LkTwoZoneInv.hasDelCap_zero hm)) (by ac_rfl)⟩

theorem lkTwoZoneExt_empty_to_inv {rt : BitVec 64} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_heap H_persist AllocMap.empty ⋆ F) m) :
    (LkTwoZoneInv rt H_heap H_persist ⋆ F) m := by
  rcases sep_pure_l.mp hm with ⟨hdisj, hm1⟩
  refine sep_pure_l.mpr ⟨hdisj, sep_cast (lkCore_to_heapZoneInv
    (sep_cast hm1 (by ac_rfl) :
      (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
        (LkPersistMem H_persist ⋆ F)) m)) (by ac_rfl)⟩

theorem lkTwoZoneExt_hasDelCap_of_eq_subheap {rt : BitVec 64} {H : LkHeapMap}
    {H_persist : LkPersistMap} {ext : AllocMap} {F1 F2 : Mem 64 → Prop} {mTZ m1 m2 : Mem 64}
    (hmTZ : LkTwoZoneExtInv rt H H_persist ext mTZ)
    (h1 : (Eq mTZ ⋆ F1) m1) (h2 : (Eq mTZ ⋆ F2) m2) :
    ∀ k, LkHasDelCap rt k m1 → LkHasDelCap rt k m2 := by
  rcases hmTZ with ⟨_, hHZP⟩
  rcases sep_iff.mp hHZP with ⟨mH, mP, hmU, hdHP, hHZ, _⟩
  rcases hHZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmH⟩
  have hFull1 : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ F1)) m1 := by
    have hTZ1 : ((lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [])) ⋆ Eq mP) mTZ :=
      sep_iff.mpr ⟨mH, mP, hmU, hdHP, sep_cast hmH (by ac_rfl), rfl⟩
    exact sep_cast (sep_mono (fun _ h => h ▸ hTZ1) h1) (by ac_rfl)
  have hFull2 : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ F2)) m2 := by
    have hTZ2 : ((lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [])) ⋆ Eq mP) mTZ :=
      sep_iff.mpr ⟨mH, mP, hmU, hdHP, sep_cast hmH (by ac_rfl), rfl⟩
    exact sep_cast (sep_mono (fun _ h => h ▸ hTZ2) h2) (by ac_rfl)
  have hld1 := lkRtMetaMem_load_delCap hFull1
  have hld2 := lkRtMetaMem_load_delCap hFull2
  intro k ⟨c, hl, hle⟩; rw [hld1] at hl; cases hl; exact ⟨_, hld2, hle⟩

private theorem lkZoneCore_hasDelCap_le_aux {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {extraObjs minCap : Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H Q Hq extraObjs ext minCap)
    (hm : (w.mem ⋆ F) m) : ∀ k, LkHasDelCap rt k m → k ≤ w.rm.delCap := by
  have hld := lkRtMetaMem_load_delCap (sep_cast hm (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
      lkHeapObjsMem Hq Q ⋆ F)) m)
  have hlt : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
  intro k ⟨c, hl, hle⟩; rw [hld] at hl; cases hl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hle; exact hle

private theorem lkZoneCore_to_hasDelCap_aux {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {extraObjs minCap : Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkZoneCoreInv rt H Q Hq extraObjs ext minCap ⋆ F) m) :
    LkHasDelCap rt minCap m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm
  have hld := lkRtMetaMem_load_delCap (sep_cast hmW (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
      lkHeapObjsMem Hq Q ⋆ F)) m)
  have hlt : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
  exact ⟨BitVec.ofNat 64 w.rm.delCap, hld, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact w.hMinCap⟩

private theorem lkZoneCore_weaken_minCap {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {extraObjs minCap : Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkZoneCoreInv rt H Q Hq extraObjs ext minCap ⋆ F) m) :
    (LkZoneCoreInv rt H Q Hq extraObjs ext 0 ⋆ F) m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm
  exact lkZoneCore_pack { w with hMinCap := Nat.zero_le _ } hmW

private theorem lkExtraLiveUnion_iff (ext : AllocMap) (p : BitVec 64) (o : LkHeapObj)
    (q : BitVec 64) :
    (∃ c, lkExtraLiveUnion ext p o q = some c) ↔
      (∃ c, ext q = some c) ∨ q = p ∨ ∃ lc, o.pay.mpzBuf? = some (q, lc) := by
  unfold lkExtraLiveUnion
  cases hmb : o.pay.mpzBuf? with
  | none =>
    dsimp only; by_cases hqp : q = p
    · subst hqp; simp [AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqp]; simp [hqp]
  | some pr =>
    rcases pr with ⟨mpD, lcap⟩; dsimp only
    by_cases hqm : q = mpD
    · subst hqm; simp [AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqm]
      by_cases hqp : q = p
      · subst hqp; simp [AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqp]; simp [hqp, Ne.symm hqm]

private theorem lkExtraLiveUnion_live {ext live : AllocMap} {p : BitVec 64} {o : LkHeapObj}
    (hExt : ∀ q c, ext q = some c → live q = some c)
    (hp : live p = some o.cap)
    (hmpz : ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc) :
    ∀ q c, lkExtraLiveUnion ext p o q = some c → live q = some c := by
  intro q c hqc; unfold lkExtraLiveUnion at hqc
  cases hmb : o.pay.mpzBuf? with
  | none =>
    rw [hmb] at hqc; dsimp only at hqc; by_cases hqp : q = p
    · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc; exact hp
    · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc
  | some pr =>
    rcases pr with ⟨mpD, lcap⟩; rw [hmb] at hqc; dsimp only at hqc
    by_cases hqm : q = mpD
    · subst hqm; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
      exact hmpz q lcap hmb
    · rw [AllocMap.insert_ne _ hqm] at hqc
      by_cases hqp : q = p
      · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc; exact hp
      · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc

/-! ## 2. Auxiliary `C0MultiHeap` Scratch Allocation & Free under `LkTwoZoneExtInv` -/

theorem lkTwoZoneExt_malloc {rt sz : BitVec 64} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hQ : ∀ p m',
      ((p = 0#64 ∧ (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m') ∨
       (∃ cap : Nat,
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ sz.toNat ≤ cap ∧ 16 ≤ cap ∧ cap % 16 = 0 ∧
          p.toNat + cap < 2 ^ 64 ∧ ext p = none ∧
          (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
          (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext p cap) ⋆
           region p cap ⋆ F) m')) →
      Qpost (p, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Qpost X := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
  dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
    by dsimp only [LkZoneCoreData.mem] at hmW; sep_ac hmW, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hsz_le, _, hcap16, hcap_al, hp_fit, hp_none, hm'⟩
  · have hld := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
      (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := fun k hk =>
      ⟨BitVec.ofNat 64 w.rm.delCap, hld, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hcap_le k hk⟩
    have hm1' := lkZoneCore_pack w (F := LkPersistMem H_persist ⋆ F)
      (by dsimp only [LkZoneCoreData.mem]; sep_ac hm')
    exact hQ 0#64 m' (Or.inl ⟨rfl, hcap', sep_pure_l.mpr ⟨hdisjHP, sep_cast hm1' (by ac_rfl)⟩⟩)
  · have hp_ext_none : ext p = none := by
      cases he : ext p with
      | none => rfl
      | some c => have := w.extra p c he; rw [hp_none] at this; nomatch this
    have hp_notA : p ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH p).mpr h; have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1
      rw [hp_none] at this; nomatch this
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hp_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H_heap q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2 p lc hmb).2.2
      rw [hp_none] at this; nomatch this
    let w' : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0 (AllocMap.insert ext p cap) 0 :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap,
        capPos := fun hpos =>
          have ⟨a, b, c, d, e⟩ := w.capPos hpos
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hpos))]; exact b, c, d, e⟩,
        extra := fun q c hqc => by
          by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.extra q c hqc,
        objWf := fun q o hqo => by
          have hwf := w.objWf q o hqo
          have hqp : q ≠ p := fun heq => by
            subst heq; rcases hqo with h1 | h2
            · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
            · simp [LkHeapMap.empty] at h2
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            fun d l hdl => ?_⟩
          have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
          have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2 d l hdl
          exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [AllocMap.insert_self]
          · simp only [AllocMap.insert_ne _ hqp, w.liveDom q] }
    have hld := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
      (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
        region p cap ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem H_persist ⋆ F)) m')
    have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := fun k hk =>
      ⟨BitVec.ofNat 64 w.rm.delCap, hld, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hcap_le k hk⟩
    have hm1' := lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ region p cap ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w']; sep_ac hm')
    have hm2' : (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext p cap) ⋆
        region p cap ⋆ F) m' := by
      have h0 : (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert ext p cap) ⋆
          (region p cap ⋆ F)) m' :=
        sep_pure_l.mpr ⟨hdisjHP, sep_cast hm1' (by ac_rfl)⟩
      exact sep_cast h0 (by ac_rfl)
    exact hQ p m' (Or.inr ⟨cap, hp_ne, hp_al, hsz_le, hcap16, hcap_al, hp_fit, hp_ext_none,
      hcap', hm2'⟩)

theorem lkTwoZoneExt_free {rt p : BitVec 64} {cap : Nat} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Qpost : Post []} {X : XPost}
    (hp_ne : p ≠ 0#64) (hcap_pos : 0 < cap) (hExt : ext p = some cap)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ region p cap ⋆ F) m)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.erase ext p) ⋆ F) m' → Qpost () m') :
    c0MheapFreeSpec (rt, p, ()) m Qpost X := by
  rcases sep_pure_l.mp (sep_cast hm (by ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ (region p cap ⋆ F)) m) with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆
      (region p cap ⋆ LkPersistMem H_persist ⋆ F)) m)
  have hlive_p : w.live p = some cap := w.extra p cap hExt
  have hdisj_p := lkZoneCore_disjoint_of_region (p := p) (cap := cap)
    (F := LkPersistMem H_persist ⋆ F) w hcap_pos (sep_cast hmW (by ac_rfl))
  have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
    ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap, hlive_p, by dsimp only [LkZoneCoreData.mem] at hmW; sep_ac hmW,
    fun regs' m' _ hm' => ?_⟩
  have hld := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt regs' (AllocMap.erase w.live p) ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
  have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := fun k hk =>
    ⟨BitVec.ofNat 64 w.rm.delCap, hld, by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hcap_le k hk⟩
  have hextEq : ext = AllocMap.insert (AllocMap.erase ext p) p cap := by
    funext q; by_cases h : q = p
    · subst h; simp [AllocMap.insert, hExt]
    · simp [AllocMap.insert, AllocMap.erase, h]
  let wE : LkZoneCoreData rt H_heap [] LkHeapMap.empty 0
      (AllocMap.insert (AllocMap.erase ext p) p cap) 0 :=
    { w with
      extra := fun q c hqc => w.extra q c (hextEq.symm ▸ hqc),
      liveDom := fun q => by rw [w.liveDom q, ← hextEq] }
  have hcore' := lkZoneCore_erase_extra (rt := rt) (p := p) (H_heap := H_heap)
    (H_queued := LkHeapMap.empty) (Q := []) (rm' := w.rm) (regs' := regs')
    (extraLive' := AllocMap.erase ext p) (F := LkPersistMem H_persist ⋆ F)
    wE w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
    (fun q c hqc => by
      by_cases hqp : q = p
      · subst hqp; simp [AllocMap.erase] at hqc
      · rw [AllocMap.erase_ne _ hqp] at hqc; exact ⟨hqp, w.extra q c hqc⟩)
    hdisj_p (by sep_ac hm')
  exact hQ m' hcap' (sep_pure_l.mpr ⟨hdisjHP, sep_cast hcore' (by ac_rfl)⟩)

/-! ## 3. `lk_alloc_ctor`, `lk_inc`, & Ctor-Field Update under `LkTwoZoneExtInv` -/

theorem lkAllocCtorSpec_twoZoneExt (rt : BitVec 64) (tag numObjs scalarSz : BitVec 32)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i64]) (X : XPost)
    (htag : tag.toNat ≤ lkMaxCtorTag) (hno : numObjs.toNat ≤ lkMaxCtorNumObjs)
    (hsc : scalarSz.toNat ≤ lkMaxCtorScalarsSize)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hPost : ∀ p m',
      ((p = 0#64 ∧ (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H_heap p = none ∧ H_persist p = none ∧
        (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        ∃ (cap : Nat) (scalars : List UInt8),
          scalars.length = scalarSz.toNat ∧
          lkCtorAlignedSize numObjs.toNat scalarSz.toNat ≤ cap ∧
          let eo : LkHeapObj :=
            { hdr := lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat,
              cap := cap,
              pay := .ctor (List.replicate numObjs.toNat 1#64) scalars }
          (LkTwoZoneExtInv rt (H_heap.insert p eo) H_persist ext ⋆ F) m')) →
      Qpost (p, ()) m') :
    lkAllocCtorSpec (rt, tag, numObjs, scalarSz, ()) m Qpost X := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hld0 := lkRtMetaMem_load_delCap (sep_cast hmW (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m)
  dsimp only [lkAllocCtorSpec]
  rw [ite_eq_right (by omega : ¬ (lkMaxCtorTag < tag.toNat ∨
    lkMaxCtorNumObjs < numObjs.toNat ∨ lkMaxCtorScalarsSize < scalarSz.toNat))]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
    by dsimp only [LkZoneCoreData.mem] at hmW; sep_ac hmW, fun p m' hres => hPost p m' ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_sc, hal_le, _, _, _, hp_fit, hlive_none, hm'⟩
  · left
    have hld1 := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
      (lkRtMetaMem rt w.rm ⋆ (MultiHeapInv rt w.regs w.live ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    refine ⟨rfl, fun k ⟨c, hl, hle⟩ => by rw [hld0] at hl; cases hl; exact ⟨_, hld1, hle⟩,
      sep_pure_l.mpr ⟨hdisjHP, sep_cast (lkZoneCore_pack w (F := LkPersistMem H_persist ⋆ F)
        (by dsimp only [LkZoneCoreData.mem]; sep_ac hm')) (by ac_rfl)⟩⟩
  · have hraw_le : 8 + numObjs.toNat * 8 + scalarSz.toNat ≤ cap := by
      unfold lkCtorAlignedSize lkCtorRawSize lkAlign8 at hal_le; omega
    let rm1 := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    have htail_reg : (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
        (cap - (8 + numObjs.toNat * 8)) ⋆
        (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' :=
      sep_mono (P' := region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
          (cap - (8 + numObjs.toNat * 8)))
        (fun _ hx => lkCtorTailMem_to_region hal_le (by omega) hx)
        (sep_cast hm' (by ac_rfl) : (lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
          (MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
           array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    rw [region_split_at (a := scalarSz.toNat) (by omega) (by omega), addr_off_add] at htail_reg
    have htail_sp : (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) scalarSz.toNat ⋆
        (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8 + scalarSz.toNat))
          (cap - (8 + numObjs.toNat * 8 + scalarSz.toNat)) ⋆
         MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' := by
      rw [show cap - (8 + numObjs.toNat * 8) - scalarSz.toNat =
        cap - (8 + numObjs.toNat * 8 + scalarSz.toNat) by omega] at htail_reg
      sep_ac htail_reg
    obtain ⟨scalars, hm_sc1⟩ := sep_ex_l.mp htail_sp
    obtain ⟨hsc_len, hm_sc2'⟩ := sep_pure_l.mp hm_sc1
    have hm_sc2 : (bytes (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) scalars ⋆
        (region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8 + scalarSz.toNat))
          (cap - (8 + numObjs.toNat * 8 + scalarSz.toNat)) ⋆
         MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
         array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m' :=
      sep_mono (fun _ h => h.symm) hm_sc2'
    have hp_not_addrs : p ∉ w.addrs := fun hmem => by
      have ⟨c, hc⟩ := (w.liveDom p).mpr (Or.inl hmem); rw [hlive_none] at hc; nomatch hc
    have hp_H_none : H_heap p = none := by
      cases hHp : H_heap p with | none => rfl | some o =>
        exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_not_addrs
    have hp_P_none : H_persist p = none := by
      cases hPp : H_persist p with | none => rfl | some po =>
        have hdisj_m : (LeanObjHdr.bytesRep.atPtr p
              (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
            (LkPersistMem H_persist ⋆
             (lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
              MultiHeapInv rt regs' (w.live.insert p cap) ⋆ lkRtMetaMem rt rm1 ⋆
              array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m' := by sep_ac hm'
        exact False.elim (sep_disjoint_mem_ne hdisj_m
          (fun _ => cell64_mem_base)
          (fun _ h => sep_mem_of_left h (fun m2 hp => by
            have ⟨_, _, _, _, hmP, _⟩ :=
              lkPersistMem_open hPp (m := m2) (F := emp) (by rwa [sep_emp])
            exact sep_mem_of_left hmP (fun _ => cell64_mem_base))) rfl)
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat,
        cap := cap, pay := .ctor (List.replicate numObjs.toNat 1#64) scalars }
    have haddrs_lt : w.addrs.length + 1 < 2 ^ 64 := by
      have hmap_nd : (w.addrs.map BitVec.toNat).Nodup :=
        nodup_map_inj (fun _ _ h => BitVec.eq_of_toNat_eq h) w.nd
      have h0_not : 0 ∉ w.addrs.map BitVec.toNat := fun hmem => by
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
        obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
        exact (w.objWf q oq (Or.inl hHq)).1 (BitVec.eq_of_toNat_eq heq)
      have h1_not : 1 ∉ w.addrs.map BitVec.toNat := fun hmem => by
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
        obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
        have hsc := (w.objWf q oq (Or.inl hHq)).2.1
        rw [BitVec.eq_of_toNat_eq (show q.toNat = (1#64 : BitVec 64).toNat from heq)] at hsc
        exact absurd hsc (by decide)
      have hnd2 : (0 :: 1 :: w.addrs.map BitVec.toNat).Nodup :=
        List.nodup_cons.mpr ⟨by simp [h0_not], List.nodup_cons.mpr ⟨h1_not, hmap_nd⟩⟩
      have hle2 := nodup_lt_len (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat) hnd2 (fun x hx => by
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨q, _, rfl⟩
        · decide
        · decide
        · exact q.isLt)
      simp at hle2; omega
    have hrm_live :
        (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = (p :: w.addrs).length + 0 + 0 := by
      have hlo := w.liveObjs; simp at hlo
      rw [hlo, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
    have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      refine ⟨?_, ?_, by simp; omega, by simp [hsc_len]; exact hraw_le, by omega⟩
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]
        exact htag
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hno; omega)]
        simp
    have hcongr := lkHeapObjsMem_congr w.addrs fun q hq =>
      (lkHeapMap_insert_ne H_heap (p := p) (q := q)
        (fun hqp => hp_not_addrs (hqp ▸ hq)) eo).symm
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hlive_none] at this; nomatch this
    have hp_notExt : ∀ c, ext p = some c → False := fun c he => by
      have := w.extra p c he; rw [hlive_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H_heap q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2 p lc hmb).2.2
      rw [hlive_none] at this; nomatch this
    let w1 : LkZoneCoreData rt (H_heap.insert p eo) [] LkHeapMap.empty 0 ext 0 :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap, rm := rm1, addrs := p :: w.addrs,
        nd := List.nodup_cons.mpr ⟨hp_not_addrs, w.nd⟩,
        disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [lkHeapMap_insert_self]
          · simp only [lkHeapMap_insert_ne _ hqp, List.mem_cons, hqp, false_or]; exact w.domH q,
        liveObjs := hrm_live,
        capPos := fun hpos =>
          have ⟨a, b, c, d, e⟩ := w.capPos hpos
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hpos))]; exact b, c, d, e⟩,
        extra := fun q c hqc => by
          have hqp : q ≠ p := fun heq => hp_notExt c (heq ▸ hqc)
          rw [AllocMap.insert_ne _ hqp]; exact w.extra q c hqc,
        objWf := fun q o hqo => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p
            · subst hqp; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              refine ⟨hp_ne, hp_sc, hp_al, by dsimp only [eo, lkMkCtorHdr]; decide,
                AllocMap.insert_self _ _ _, heo_wf, fun _ _ h => by
                  simp [eo, LkObjPayload.mpzBuf?] at h⟩
            · rw [lkHeapMap_insert_ne _ hqp] at h1
              have hwf := w.objWf q o (Or.inl h1)
              refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                fun d l hdl => ?_⟩
              have hd_ne : d ≠ p := fun heq => hp_notMpz q o l (Or.inl h1) (heq ▸ hdl)
              have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2 d l hdl
              exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩
          · simp [LkHeapMap.empty] at h2,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
            have hmpz : (∃ r o lc, (H_heap r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc)) ↔
                (∃ r o lc, ((H_heap.insert p eo) r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc)) := by
              constructor <;> rintro ⟨r, o, lc, h1 | h2, hmb⟩
              · by_cases hrp : r = p
                · subst hrp; rw [hp_H_none] at h1; nomatch h1
                · exact ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrp]; exact h1), hmb⟩
              · exact ⟨r, o, lc, Or.inr h2, hmb⟩
              · by_cases hrp : r = p
                · subst hrp; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                  simp [eo, LkObjPayload.mpzBuf?] at hmb
                · rw [lkHeapMap_insert_ne _ hrp] at h1; exact ⟨r, o, lc, Or.inl h1, hmb⟩
              · exact ⟨r, o, lc, Or.inr h2, hmb⟩
            dsimp only [rm1]; simp only [List.mem_cons, hqp, false_or, hmpz] }
    have hld1 := lkRtMetaMem_load_delCap (sep_cast hm' (by ac_rfl) :
      (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs' (w.live.insert p cap) ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
        array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
        lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F)) m')
    right
    refine ⟨hp_ne, hp_sc, hp_H_none, hp_P_none,
      fun k ⟨c, hl, hle⟩ => by rw [hld0] at hl; cases hl; exact ⟨_, hld1, hle⟩,
      cap, scalars, hsc_len, hal_le, sep_pure_l.mpr ⟨fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inr hp_P_none
        · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q, ?_⟩⟩
    refine sep_cast (lkZoneCore_pack w1 (F := LkPersistMem H_persist ⋆ F) ?_) (by ac_rfl)
    dsimp only [LkZoneCoreData.mem, w1]; unfold lkHeapObjsMem
    rw [lkHeapMap_insert_self, ← hcongr]
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo; dsimp only
    rw [List.length_replicate, hsc_len]
    have hdelEq : lkDelStackMem rm1 [] w.dsRest w.dsCapBytes =
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
    rw [hdelEq]; sep_ac hm_sc2

theorem lkIncSpec_twoZoneExt {rt p : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Qpost : Post []} {X : XPost}
    (hwf : LkTwoZoneWf H_persist H_heap p)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hk : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt (lkTwoZoneShareStep H_heap p) H_persist ext ⋆ F) m' → Qpost () m') :
    lkIncSpec (p, ()) m Qpost X := by
  unfold lkIncSpec; unfold lkTwoZoneShareStep at hk
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at hk ⊢; exact hk m (fun _ h => h) hm
  · simp only [hskip, ↓reduceIte] at hk ⊢
    rcases hwf with rfl | hsc | ⟨hnone, po, hPp⟩ | ⟨eo, hHp, _⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
        (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
      have hmFull : (LkPersistMem H_persist ⋆ (w.mem ⋆ F)) m := by sep_ac hmW
      obtain ⟨_, _, hrc0, G, hmG, hClose⟩ := lkPersistMem_open hPp hmFull
      have hld1 := lkRtMetaMem_load_delCap (sep_cast hmFull
        (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
        (lkRtMetaMem rt w.rm ⋆ (LkPersistMem H_persist ⋆ MultiHeapInv rt w.regs w.live ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m)
      refine ⟨po.hdr, G, hmG, fun m' hm' => ?_⟩
      rw [lkIncRcN_persistent_noop po.hdr 1 hrc0] at hm'
      have hmP' := hClose m' hm'
      have hld2 := lkRtMetaMem_load_delCap (sep_cast hmP'
        (by dsimp only [LkZoneCoreData.mem]; ac_rfl) :
        (lkRtMetaMem rt w.rm ⋆ (LkPersistMem H_persist ⋆ MultiHeapInv rt w.regs w.live ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m')
      have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := by
        intro k ⟨cap, hld, hle⟩; rw [hld1] at hld; cases hld; exact ⟨_, hld2, hle⟩
      have hmZ' := lkZoneCore_pack w (F := LkPersistMem H_persist ⋆ F) (by sep_ac hmP')
      simp only [LkHeapMap.incAtN, hnone] at hk
      exact hk m' hcap' (sep_pure_l.mpr ⟨hdisjHP, sep_cast hmZ' (by ac_rfl)⟩)
    · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
        (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
      have hwf_p := w.objWf p eo (Or.inl hHp)
      have hrc0 : eo.hdr.rc ≠ 0#32 := hwf_p.2.2.2.1
      have h1 : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
          (lkIncRcN eo.hdr 1).other = eo.hdr.other := by
        unfold lkIncRcN
        split
        · exact ⟨rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩
      have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
      have hcore0 : (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext w.rm.delCap ⋆
          (LkPersistMem H_persist ⋆ F)) m :=
        lkZoneCore_pack { w with hMinCap := Nat.le_refl _ } hmW
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp (lkIncRcN_never_zero eo.hdr 1 hrc0)
        h1.1 h1.2 hcore0
      refine ⟨eo.hdr, G, hmG, fun m' hm' => ?_⟩
      have hcore1 := hRe m' hm'
      have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := fun k hk =>
        lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap_aux hcore1)
      have hcore2 := lkZoneCore_weaken_minCap hcore1
      simp only [LkHeapMap.incAtN, hHp] at hk
      exact hk m' hcap' (sep_pure_l.mpr ⟨fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
        · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q, sep_cast hcore2 (by ac_rfl)⟩)

theorem lkTwoZoneExt_update_ctor3_u64 {rt p a0 a1 a2 : BitVec 64} {hdr : LeanObjHdr}
    {cap : Nat} {sc : List UInt8} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H_heap p = some { hdr := hdr, cap := cap, pay := .ctor [a0, a1, a2] sc })
    (hsc : sc.length = 8)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m) :
    ∃ (k0 : BitVec 64) (G : Mem 64 → Prop),
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆
       cell64 (p + 24#64) a2 ⋆ cell64 (p + 32#64) k0 ⋆ G) m ∧
      ∀ (b0 b1 b2 k1 : BitVec 64) (m' : Mem 64),
        (cell64 (p + 8#64) b0 ⋆ cell64 (p + 16#64) b1 ⋆
         cell64 (p + 24#64) b2 ⋆ cell64 (p + 32#64) k1 ⋆ G) m' →
        (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        (LkTwoZoneExtInv rt
          (H_heap.insert p {
            hdr := hdr, cap := cap,
            pay := .ctor [b0, b1, b2] (scalarToBytes i64 k1) })
          H_persist ext ⋆ F) m' := by
  let eo : LkHeapObj := { hdr := hdr, cap := cap, pay := .ctor [a0, a1, a2] sc }
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
  have hlt64 : w.rm.delCap < 2 ^ 64 := by
    by_cases h0 : w.rm.delCap = 0; · omega
    · have ⟨_, _, hle8, hfit, _⟩ := w.capPos (by omega); omega
  have hp_mem : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHp⟩
  have hwf_p := w.objWf p eo (Or.inl hHp)
  have hsplit := lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp
  dsimp only [LkZoneCoreData.mem] at hmW
  rw [hsplit] at hmW
  unfold LkHeapObj.atPtr LkObjPayload.atPtr at hmW; dsimp only at hmW
  rw [show [a0, a1, a2].length = 3 from rfl, array64_cons, array64_cons, array64_cons, array64_nil,
    hsc, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide] at hmW
  let tailReg := region (p + BitVec.ofNat 64 (8 + 3 * 8 + 8)) (cap - (8 + 3 * 8 + 8))
  let Frame := LeanObjHdr.bytesRep.atPtr p hdr ⋆ tailReg ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap (w.addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem H_persist ⋆ F
  have hmSc : (region (p + 32#64) 8 ⋆
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆ Frame)) m :=
    sep_mono (P := bytes (p + 32#64) sc) (P' := region (p + 32#64) 8)
      (fun _ hx => ⟨sc, hsc, hx.symm⟩)
      (sep_cast hmW (by dsimp only [Frame, tailReg]; simp only [sep_emp]; ac_rfl))
  obtain ⟨mSc, mRest, hmuS, hdS, hrS, hRestS⟩ := sep_iff.mp hmSc
  obtain ⟨k0, hk0⟩ := region_to_cell_bits (b := 8) hrS
  refine ⟨k0, Frame,
    sep_cast (sep_iff.mpr ⟨mSc, mRest, hmuS, hdS, hk0, hRestS⟩) (by ac_rfl),
    fun b0 b1 b2 k1 m' hm' => ?_⟩
  let eo' : LkHeapObj :=
    { hdr := hdr, cap := cap, pay := .ctor [b0, b1, b2] (scalarToBytes i64 k1) }
  let H' := H_heap.insert p eo'
  have hscLen' : (scalarToBytes i64 k1).length = 8 := by
    show (Int.toBytes 8 (BitVec.setWidth 64 k1).toInt).length = 8; exact Int.toBytes_length 8 _
  have heo'_wf : eo'.pay.Wf hdr cap := by
    have h0 := hwf_p.2.2.2.2.2.1; unfold LkObjPayload.Wf at h0 ⊢
    simpa [eo, eo', hsc, hscLen'] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd hp_mem (lkHeapMap_insert_self _ _ _)
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [H', lkHeapMap_insert_self, hp_mem]
        · simp [H', lkHeapMap_insert_ne _ hqp, w.domH q],
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p
          · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1
            exact ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.1, hwf_p.2.2.2.1, hwf_p.2.2.2.2.1, heo'_wf,
              fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
            exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q]
        have hmpz : (∃ q0 o0 lc, (H_heap q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
            o0.pay.mpzBuf? = some (q, lc)) ↔
            (∃ q0 o0 lc, (H' q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
            o0.pay.mpzBuf? = some (q, lc)) := by
          constructor <;> rintro ⟨q0, o0, lc, h1 | h2, hmb⟩
          · by_cases hqp : q0 = p
            · subst hqp; rw [hHp, Option.some.injEq] at h1; subst h1
              simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨q0, o0, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact h1),
                hmb⟩
          · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
          · by_cases hqp : q0 = p
            · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
              subst h1; simp [eo', LkObjPayload.mpzBuf?] at hmb
            · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
              exact ⟨q0, o0, lc, Or.inl h1, hmb⟩
          · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
        simp only [hmpz] }
  have hld' := lkRtMetaMem_load_delCap (sep_cast hm' (by dsimp only [Frame]; ac_rfl) :
    (lkRtMetaMem rt w.rm ⋆ (cell64 (p + 8#64) b0 ⋆ cell64 (p + 16#64) b1 ⋆
      cell64 (p + 24#64) b2 ⋆ cell64 (p + 32#64) k1 ⋆ LeanObjHdr.bytesRep.atPtr p hdr ⋆ tailReg ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H_heap (w.addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem H_persist ⋆ F)) m')
  refine ⟨fun k hk => ⟨BitVec.ofNat 64 w.rm.delCap, hld', by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; exact hcap_le k hk⟩,
    sep_pure_l.mpr ⟨fun q => by
      by_cases hqp : q = p
      · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
      · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q, ?_⟩⟩
  refine sep_cast (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ F) ?_) (by ac_rfl)
  dsimp only [LkZoneCoreData.mem, w']; rw [hsplit', ← hcongr]
  unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
  rw [show [b0, b1, b2].length = 3 from rfl, array64_cons, array64_cons, array64_cons,
    array64_nil, hscLen',
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide, bytes_scalarToBytes_i64]
  dsimp only [Frame, tailReg] at hm'; simp only [sep_emp]; framecalc using hm'

/-! ## 4. Generalized `lk_drop_children`, `lk_dec`, & `lk_rb_mk_node` over `LkTwoZoneExtInv` -/

/-- `lk_drop_children` spec supporting arbitrary framed `ext : AllocMap` (disjoint from `cur` and
its `mpz` limb buffer via `LkExtFramed ext R`). -/
@[expose] def lkDropChildrenExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued H_heap' H_queued' : LkHeapMap)
      (H_persist : LkPersistMap) (Q Q' : List (BitVec 64)) (minCap : Nat) (ext : AllocMap)
      (R : Mem 64 → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      LkExtFramed ext R ∧
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      lkDecChildrenSteps H_persist H_heap Q H_queued o_cur.pay.children =
        some (H_heap', Q', H_queued') ∧
      Q'.length ≤ minCap ∧
      (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) minCap ⋆
       o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R) m ∧
      ∀ m',
        (LkZoneCoreInv rt H_heap' Q' H_queued' 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R) m' →
        Qpost (1#64, ()) m'

/-- `lk_dec` spec over `LkTwoZoneExtInv rt H_heap H_persist ext` with `LkExtFramed ext F`. -/
@[expose] def lkDecExtSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m ∧
      ((∃ po, H_persist p = some po ∧ Qpost (0#32, ()) m) ∨
       ((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
          (LkTwoZoneExtInv rt (H_heap.decSharedAt p) H_persist ext ⋆ F) m' → Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (H_heap' : LkHeapMap) (maxStack : Nat),
          H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap' ∧
          LkHasDelCap rt maxStack m ∧
          ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
            (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ F) m' → Qpost (1#32, ()) m'))

/-- `lk_rb_mk_node` spec over `LkTwoZoneExtInv rt H_heap H_persist ext`. -/
@[expose] def lkRbMkNodeExtSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (rt, color, left, right, key, val, ()) m Q _ =>
    ∃ (H_heap H1 H2 H_oom : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap)
      (F : Mem 64 → Prop),
      color.toNat ≤ lkMaxCtorTag ∧
      LkExtFramed ext F ∧
      LkDecReady rt H_persist H_heap left H1 m ∧
      (∀ m1, (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m1) →
        LkDecReady rt H_persist H1 right H2 m1) ∧
      (∀ m2, (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m2) →
        LkDecReady rt H_persist H2 val H_oom m2) ∧
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m ∧
      ∀ n m',
        ((n = 0#64 ∧ (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
          (LkTwoZoneExtInv rt H_oom H_persist ext ⋆ F) m') ∨
         (n ≠ 0#64 ∧ isTaggedScalar n = false ∧ H_heap n = none ∧ H_persist n = none ∧
          (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
          ∃ cap : Nat, lkCtorAlignedSize 3 8 ≤ cap ∧
            let eo : LkHeapObj :=
              { hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                pay := .ctor [left, right, val] (scalarToBytes i64 key) }
            (LkTwoZoneExtInv rt (H_heap.insert n eo) H_persist ext ⋆ F) m')) →
        Q (n, ()) m'

end

private theorem lk_drop_finish_pay_ext {rt cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q' : List (BitVec 64)} {minCap : Nat} {ext : AllocMap} {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : pay.Wf hdr cap) (hno : pay.mpzBuf? = none)
    (hm' : (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext minCap ⋆
            LeanObjHdr.bytesRep.atPtr cur hdr ⋆ pay.atPtr cur cap ⋆
            LkPersistMem H_persist ⋆ R) m') :
    (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext minCap ⋆
     LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆
     LkPersistMem H_persist ⋆ R) m' := by
  have hm_reg := sep_mono (P' := region (cur + 8#64) (cap - 8))
    (fun _ hx => lkObjPayload_to_region hwf hno hx) (sep_cast hm' (by ac_rfl) :
      (pay.atPtr cur cap ⋆ (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext minCap ⋆
        LeanObjHdr.bytesRep.atPtr cur hdr ⋆ LkPersistMem H_persist ⋆ R)) m')
  sep_ac hm_reg

private theorem lk_drop_children_loop_ext {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H_heap H_queued H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q Q' : List (BitVec 64)} {minCap : Nat} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hdisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hsteps : lkDecChildrenSteps H_persist H_heap Q H_queued objs = some (H_heap', Q', H_queued'))
    (hQ'le : Q'.length ≤ minCap)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 extraLive minCap ⋆
           LkPersistMem H_persist ⋆ array64 base objs ⋆ F) m)
    (hDone : ∀ xs' m', xs'.length = objs.length →
      (LkZoneCoreInv rt H_heap' Q' H_queued' 1 extraLive minCap ⋆
       LkPersistMem H_persist ⋆ array64 base xs' ⋆ F) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.fst, Arg.var nBv, ())) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p2 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p2.fst, ())) fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ld =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "lk_dec_child"
               (Arg.var rt, Arg.var ld, ()) fun r =>
             Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var r.fst, Arg.imm 0, ())) fun p4 =>
             Expr.jnz (Arg.var p4.fst) (Expr.ret (Arg.imm 0, ()))
               (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p5 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p5.fst, ())) fun p6 =>
                Expr.store (t := i64) (Arg.imm (1#64 : BitVec 64)) (Arg.var p6.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p7 =>
                   Expr.jump Js.fst (Arg.var p7.fst, ()))))
            (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  refine wp_while_record (ts := [i64])
    (α := BitVec 64 × List (BitVec 64) × LkHeapMap × List (BitVec 64) × LkHeapMap)
    (fun s => (s.1, ())) (fun s => objs.length - s.1.toNat)
    (fun s => s.1.toNat ≤ objs.length ∧ s.2.1.length = objs.length ∧
      s.2.1.drop s.1.toNat = objs.drop s.1.toNat ∧
      (∀ p, s.2.2.1 p = none ∨ H_persist p = none) ∧
      lkDecChildrenSteps H_persist s.2.2.1 s.2.2.2.1 s.2.2.2.2 (objs.drop s.1.toNat) =
        some (H_heap', Q', H_queued'))
    (fun s => LkZoneCoreInv rt s.2.2.1 s.2.2.2.1 s.2.2.2.2 1 extraLive minCap ⋆
              array64 base s.2.1)
    (LkPersistMem H_persist ⋆ F)
    (fun _L hL => hL (0#64, objs, H_heap, Q, H_queued) m
      ⟨Nat.zero_le _, rfl, rfl, hdisjHP, by simpa using hsteps⟩ (by sep_ac hm))
    fun _L ⟨i, xs, Hc, Qc, Hqc⟩ m1 ⟨hi_le, hxs_len, hdrop_eq, hdisj_c, hst_c⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hxs_len hdrop_eq hdisj_c hst_c hm1 ⊢
  by_cases hilt : i.toNat < objs.length
  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn]; simp [hilt]
    have hdrop_cons : objs.drop i.toNat = objs[i.toNat]'hilt :: objs.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hilt
    have hxs_lt : i.toNat < xs.length := by omega
    have hxs_i : xs[i.toNat]'hxs_lt = objs[i.toNat]'hilt := by
      have h1 := List.drop_eq_getElem_cons hxs_lt
      rw [hdrop_eq, hdrop_cons] at h1; exact (List.cons.inj h1).1.symm
    rw [hdrop_cons] at hst_c; unfold lkDecChildrenSteps at hst_c
    cases hstep : lkDecChildStep Hc Hqc H_persist Qc (objs[i.toNat]'hilt) with
    | none => rw [hstep] at hst_c; nomatch hst_c
    | some nxt =>
      rw [hstep] at hst_c; dsimp only at hst_c; rcases nxt with ⟨H1, Q1, Hq1⟩
      have hQ1_le : Q1.length ≤ minCap := Nat.le_trans (lkDecChildrenSteps_len_le hst_c) hQ'le
      have haddr : base + i * 8#64 = base + BitVec.ofNat 64 (8 * i.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      have hld := loadVal_array64 (a := base) (xs := xs) (i := i.toNat) (m := m1) hxs_lt
        (R := LkZoneCoreInv rt Hc Qc Hqc 1 extraLive minCap ⋆ LkPersistMem H_persist ⋆ F)
        (by sep_ac hm1)
      rw [← haddr, hxs_i] at hld
      refine FC.Head.head_wp_cmp_ult rfl rfl
        ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
      refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
      refine ⟨objs[i.toNat]'hilt, hld, ?_⟩
      apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
      refine ⟨Hc, Hqc, H1, Hq1, H_persist, Qc, Q1, 1, minCap, extraLive, array64 base xs ⋆ F,
        hdisj_c, hstep, hQ1_le, by sep_ac hm1, fun m2 hm2 => ?_⟩
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
      have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) (v := 1#64) (m := m2) hxs_lt
        (R := LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive minCap ⋆ LkPersistMem H_persist ⋆ F)
        (by sep_ac hm2)
      rw [← haddr] at hst
      refine ⟨hst.1, FC.Head.head_wp_add rfl rfl ?_⟩
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ih (i + 1#64, xs.set i.toNat 1#64, H1, Q1, Hq1) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hxs_len], by
          dsimp only; rw [hi1, list_drop_set_eq]
          have h1 := List.drop_eq_getElem_cons hxs_lt
          rw [hdrop_eq, hdrop_cons] at h1; exact (List.cons.inj h1).2.symm,
          lkDecChildStep_disj hdisj_c hstep, by dsimp only; rw [hi1]; exact hst_c⟩
        (by sep_ac hst.2)
  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn]; simp [hilt]
    rw [show i.toNat = objs.length by omega, List.drop_length, lkDecChildrenSteps] at hst_c
    simp only [Option.some.injEq, Prod.mk.injEq] at hst_c; rcases hst_c with ⟨rfl, rfl, rfl⟩
    exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
      fun _ => hDone xs m1 hxs_len (sep_cast hm1 (by ac_rfl))⟩

private theorem lk_drop_children_mpz_ext {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt cur : BitVec 64} {o_cur : LkHeapObj} {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {limbCap : Nat} {H_heap H_queued : LkHeapMap}
    {H_persist : LkPersistMap} {Q : List (BitVec 64)} {minCap : Nat} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext R)
    (hpay : o_cur.pay = .mpz mpAlloc mpSize mpD limbs limbCap)
    (htag_eq2 : o_cur.hdr.tag.toNat = 250) (hcap_le : 24 ≤ o_cur.cap)
    (hcap_fit : o_cur.cap ≤ 2 ^ 64)
    (hmpNe : mpD ≠ 0#64 → mpSize.toInt.natAbs = limbs.length ∧ limbs.length ≤ mpAlloc.toNat ∧
      limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
    (hmpzNe : ∀ d l, o_cur.pay.mpzBuf? = some (d, l) → d ≠ 0#64 ∧ d ≠ cur)
    (htag_tn : ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat)
    (htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) minCap ⋆
      (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
       (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m)
    (hPost : ∀ m', (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
      LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
      LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X (lk_drop_children_body Val Cont (rt, cur, ())) m := by
  unfold lk_drop_children_body
  by_cases hmpD0 : mpD = 0#64
  · rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
      simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    unfold LkObjPayload.atPtr at hm; dsimp only at hm
    rw [ite_eq_left hmpD0, sep_emp] at hm; subst hmpD0
    have hm_mpz0 : (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) 0#64 ⋆
        cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
        region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
          (lkExtSingle ext cur o_cur.cap) minCap ⋆ LkPersistMem H_persist ⋆ R) m := by
      change (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
        (cell64 cur o_cur.hdr.toWord ⋆
          (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
            cell64 (cur + 16#64) 0#64 ⋆ region (cur + 24#64) (o_cur.cap - 24))) ⋆
        LkPersistMem H_persist ⋆ R) m at hm
      sep_ac hm
    sym => fsteps; ftactic =>
      refine ⟨0#64, loadVal_cell64 (sep_cast hm_mpz0 (by ac_rfl) : (cell64 (cur + 16#64) 0#64 ⋆
        (cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
         cell (t := i32) (cur + 12#64) mpSize ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
         LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
         LkPersistMem H_persist ⋆ R)) m), ?_⟩
      sym => fsteps; tactic =>
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        have hm_reg := lk_drop_finish_pay_ext (cur := cur) (R := R) h1
          (by simp [LkObjPayload.mpzBuf?])
          (by unfold LkObjPayload.atPtr; dsimp only; simp only [↓reduceIte, sep_emp]; sep_ac hm)
        sep_ac hm_reg
  · rw [show lkExtraLiveUnion ext cur o_cur =
        AllocMap.insert (lkExtSingle ext cur o_cur.cap) mpD limbCap by
      simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    have ⟨_, hmpD_ne_cur⟩ := hmpzNe mpD limbCap (by simp [hpay, LkObjPayload.mpzBuf?, hmpD0])
    have ⟨_, _, hlim_le, hlim_fit⟩ := hmpNe hmpD0
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm (by ac_rfl) :
      (LkZoneCoreInv rt H_heap Q H_queued 1
        (AllocMap.insert (lkExtSingle ext cur o_cur.cap) mpD limbCap) minCap ⋆
       ((LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
        LkPersistMem H_persist ⋆ R)) m)
    have hlive_mpD : w.live mpD = some limbCap := w.extra mpD limbCap (AllocMap.insert_self _ _ _)
    let bodyF := cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
      cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) mpD ⋆
      region (cur + 24#64) (o_cur.cap - 24) ⋆ LkPersistMem H_persist ⋆ R
    have hlim_reg_m : (region mpD limbCap ⋆ w.mem ⋆ bodyF) m := by
      unfold LkObjPayload.atPtr at hmW; dsimp only at hmW
      rw [ite_eq_right hmpD0] at hmW
      have hmW' : ((array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) ⋆
          (w.mem ⋆ bodyF)) m := by
        dsimp only [bodyF]
        change (w.mem ⋆
          ((cell64 cur o_cur.hdr.toWord ⋆
            (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
              cell64 (cur + 16#64) mpD ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
              (array64 mpD limbs ⋆
                region (mpD + BitVec.ofNat 64 (limbs.length * 8))
                  (limbCap - limbs.length * 8)))) ⋆
           LkPersistMem H_persist ⋆ R)) m at hmW
        sep_ac hmW
      have h2 := sep_mono (P' := region mpD limbCap) (fun _ hx => by
        have h3 := sep_mono (P' := region mpD (8 * limbs.length))
          (fun _ ha => array64_to_region (by omega) ha) hx
        rw [region_merge_off (n := limbCap) (by congr 2; omega) (by omega) hlim_fit] at h3
        exact h3) hmW'
      sep_ac h2
    have hmpD_ge16 : 16 ≤ limbCap := by
      have hlim_u := hlim_reg_m; dsimp only [LkZoneCoreData.mem] at hlim_u
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp (sep_cast hlim_u (by ac_rfl) :
        (MultiHeapInv rt w.regs w.live ⋆ (region mpD limbCap ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem H_queued Q ⋆ bodyF)) m)
      exact multiHeapInv_live_ge16 hmh hlive_mpD
    have hExt_mpD_none : ext mpD = none :=
      lkExtFramed_disj_region (show 0 < limbCap by omega) hExtFr
        (show (region mpD limbCap ⋆ (w.mem ⋆ cell64 cur o_cur.hdr.toWord ⋆
          cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
          cell64 (cur + 16#64) mpD ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
          LkPersistMem H_persist) ⋆ R) m by dsimp only [bodyF] at hlim_reg_m; sep_ac hlim_reg_m)
    have hdisj_mpD := lkZoneCore_disjoint_of_region w (by omega) hlim_reg_m
    dsimp only [bodyF, LkZoneCoreData.mem] at hlim_reg_m; clear hm hmW
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem H_queued Q ⋆ bodyF, ?_⟩
      rw [ite_eq_right hmpD0]
      refine ⟨limbCap, hlive_mpD, by dsimp only [bodyF]; sep_ac hlim_reg_m,
        fun regs' m1 _ hm1 => ?_⟩
      dsimp only [bodyF] at hm1; unfold lkRtMetaMem at hm1
      sym => fsteps; tactic =>
        rename_i m2 hm2
        let rm' := { w.rm with liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs - 1#64).toNat }
        have hres := lkZoneCore_erase_extra (rm' := rm') (regs' := regs')
          (extraLive' := lkExtSingle ext cur o_cur.cap)
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
                (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).atPtr cur o_cur.cap ⋆
                LkPersistMem H_persist ⋆ R)
          w w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
          (fun q c hqc => by
            unfold lkExtSingle at hqc
            by_cases hqm : q = mpD
            · subst hqm
              rw [AllocMap.insert_ne _ hmpD_ne_cur, hExt_mpD_none] at hqc; nomatch hqc
            · exact ⟨hqm, w.extra q c (by rw [AllocMap.insert_ne _ hqm]; exact hqc)⟩)
          hdisj_mpD (by
            unfold LkObjPayload.atPtr lkRtMetaMem; dsimp only [rm']
            rw [BitVec.ofNat_toNat 64 _, BitVec.setWidth_eq, ite_eq_left rfl, sep_emp]
            have hdelEq : lkDelStackMem rm' Q w.dsRest w.dsCapBytes =
                lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
            have hhdr : LeanObjHdr.bytesRep.atPtr cur o_cur.hdr = cell64 cur o_cur.hdr.toWord := rfl
            rw [hdelEq, hhdr]; sep_ac hm2)
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        exact lk_drop_finish_pay_ext (cur := cur) (R := R) h1 (by simp [LkObjPayload.mpzBuf?])
          (by sep_ac hres)

public section

theorem lk_drop_children_ext_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenExtSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H_heap, H_queued, H_heap', H_queued', H_persist, Q, Q', minCap, ext, R,
      hdisjHP, hExtFr, hwf, hmpzNe, hsteps, hQ'le, hm, hPost⟩
  unfold Func.wp lk_drop_children_body
  have htag_eq :
      (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = o_cur.hdr.tag.setWidth 64 := by
    change (o_cur.hdr.toWord >>> (56 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_tag o_cur.hdr
  have htag_tn :
      ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat := by
    rw [htag_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [htag_tn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have hm_hdr : (cell64 cur o_cur.hdr.toWord ⋆ (o_cur.pay.atPtr cur o_cur.cap ⋆
      LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) minCap ⋆
      LkPersistMem H_persist ⋆ R)) m := by
    change (LkZoneCoreInv rt H_heap Q H_queued 1 _ minCap ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m at hm; sep_ac hm
  unfold LkHeapObj.atPtr at hm
  cases hpay : o_cur.pay with
  | ctor objs scalars =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_le, hoth_eq, hobj_le, hcap_le, hcap_fit⟩
      unfold lkMaxCtorTag at htag_le
      have hoth_tn : ((o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).toNat = objs.length := by
        have h1 :
            (o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = o_cur.hdr.other.setWidth 64 := by
          change (o_cur.hdr.toWord >>> (48 : Nat)) &&& 255#64 = _
          exact leanObjHdr_toWord_other o_cur.hdr
        rw [h1, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := o_cur.hdr.other.isLt; omega), hoth_eq]
      sym => fsteps_nogrp; ftactic =>
        refine lk_drop_children_loop_ext
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
            region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
              (o_cur.cap - (8 + objs.length * 8 + scalars.length)) ⋆ R)
          hDecChild hoth_tn (by omega) hdisjHP hsteps hQ'le
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; sep_ac hm) fun xs' m' hxl hm' =>
          hPost m' (lk_drop_finish_pay_ext (pay := .ctor xs' scalars)
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | array arrCap elems =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, helems_le, hcap_le, hcap_fit⟩
      unfold lkTagArray at htag_eq2
      have hlen_tn : (BitVec.ofNat 64 elems.length).toNat = elems.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨BitVec.ofNat 64 elems.length, loadVal_cell64 (sep_cast hm (by ac_rfl) :
          (cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
             array64 (cur + 24#64) elems ⋆ region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
               (o_cur.cap - (24 + elems.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m),
          FC.Head.head_wp_add rfl rfl ?_⟩
        dsimp only [Arg.val]
        refine lk_drop_children_loop_ext
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
            region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
              (o_cur.cap - (24 + elems.length * 8)) ⋆ R)
          hDecChild hlen_tn (by omega) hdisjHP hsteps hQ'le (by sep_ac hm) fun xs' m' hxl hm' =>
          hPost m' (lk_drop_finish_pay_ext (pay := .array arrCap xs')
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | closure funPtr arity numFixed pad objs =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hnf_eq, hnf_lt, hcap_le, hcap_fit⟩
      unfold lkTagClosure at htag_eq2
      have hnf_tn : (numFixed.setWidth 64).toNat = objs.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := numFixed.isLt; omega), hnf_eq]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨numFixed, loadVal_cell (t := i16) (by decide) (sep_cast hm (by ac_rfl) :
          (cell (t := i16) (cur + 18#64) numFixed ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
             cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i32) (cur + 20#64) pad ⋆
             array64 (cur + 24#64) objs ⋆ region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
               (o_cur.cap - (24 + objs.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine lk_drop_children_loop_ext
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
              cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i16) (cur + 18#64) numFixed ⋆
              cell (t := i32) (cur + 20#64) pad ⋆
              region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                (o_cur.cap - (24 + objs.length * 8)) ⋆ R)
            hDecChild hnf_tn (by have := numFixed.isLt; omega) hdisjHP hsteps hQ'le
            (by sep_ac hm) fun xs' m' hxl hm' =>
            hPost m' (lk_drop_finish_pay_ext (pay := .closure funPtr arity numFixed pad xs')
              (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
              (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; sep_ac hm'))
  | thunk val cls =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagThunk at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; dsimp only at hsteps; rcases s1 with ⟨H1, Q1, Hq1⟩
          cases h2 : lkDecChildStep H1 Hq1 H_persist Q1 cls with
          | none => rw [h2] at hsteps; nomatch hsteps
          | some s2 =>
              rw [h2] at hsteps; dsimp only at hsteps
              simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
              rcases s2 with ⟨H2, Q2, Hq2⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
              have hQ1_le := Nat.le_trans (lkDecChildrenSteps_len_le (cs := [cls])
                (by dsimp only [lkDecChildrenSteps]; rw [h2])) hQ'le
              unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
              sym => fsteps; ftactic =>
                refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) :
                  (cell64 (cur + 8#64) val ⋆
                  (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) cls ⋆
                   region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
                     (lkExtSingle ext cur o_cur.cap) minCap ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
                apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
                refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
                  lkExtSingle ext cur o_cur.cap,
                  LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
                  cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
                  hdisjHP, h1, hQ1_le, by sep_ac hm, fun m1 hm1 => ?_⟩
                sym => fsteps; ftactic =>
                  rename_i m1' hm1'
                  apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
                  refine ⟨H1, Hq1, H2, Hq2, H_persist, Q1, Q2, 1, minCap,
                    lkExtSingle ext cur o_cur.cap,
                    LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) 1#64 ⋆
                    cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
                    lkDecChildStep_disj hdisjHP h1, h2, hQ'le, by sep_ac hm1', fun m2 hm2 => ?_⟩
                  sym => fsteps; tactic =>
                    rename_i m2' hm2'
                    exact lk_drop_finish_pay_ext (pay := .thunk 1#64 1#64) hwf0 rfl
                      (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm2')
  | task val imp =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagTask at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
          rcases s1 with ⟨H1, Q1, Hq1⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
          unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
          sym => fsteps; ftactic =>
            refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
              (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) imp ⋆
               region (cur + 24#64) (o_cur.cap - 24) ⋆
               LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
               LkPersistMem H_persist ⋆ R)) m), ?_⟩
            apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
            refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
              lkExtSingle ext cur o_cur.cap,
              LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
              cell64 (cur + 16#64) imp ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
              hdisjHP, h1, hQ'le, by sep_ac hm, fun m1 hm1 => ?_⟩
            sym => fsteps; tactic =>
              rename_i m1' hm1'
              exact lk_drop_finish_pay_ext (pay := .task 1#64 imp) hwf0 rfl
                (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
  | ref val | promise val =>
      rw [hpay] at hwf hsteps hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩
      try unfold lkTagRef at htag_eq2
      try unfold lkTagPromise at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps] at hsteps
      cases h1 : lkDecChildStep H_heap H_queued H_persist Q val with
      | none => rw [h1] at hsteps; nomatch hsteps
      | some s1 =>
          rw [h1] at hsteps; simp only [Option.some.injEq, Prod.mk.injEq] at hsteps
          rcases s1 with ⟨H1, Q1, Hq1⟩; rcases hsteps with ⟨rfl, rfl, rfl⟩
          unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
          sym => fsteps; ftactic =>
            refine ⟨val, loadVal_cell64 (sep_cast hm_hdr (by ac_rfl) : (cell64 (cur + 8#64) val ⋆
              (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 16#64) (o_cur.cap - 16) ⋆
               LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) minCap ⋆
               LkPersistMem H_persist ⋆ R)) m), ?_⟩
            apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildSpec]
            refine ⟨H_heap, H_queued, H1, Hq1, H_persist, Q, Q1, 1, minCap,
              lkExtSingle ext cur o_cur.cap,
              LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
              region (cur + 16#64) (o_cur.cap - 16) ⋆ R, hdisjHP, h1, hQ'le, by sep_ac hm,
              fun m1 hm1 => ?_⟩
            sym => fsteps; tactic =>
              rename_i m1' hm1'
              first
              | exact lk_drop_finish_pay_ext (pay := .ref 1#64) hwf0 rfl
                  (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
              | exact lk_drop_finish_pay_ext (pay := .promise 1#64) hwf0 rfl
                  (by unfold LkObjPayload.atPtr; dsimp only; sep_ac hm1')
  | mpz mpAlloc mpSize mpD limbs limbCap =>
      rw [hpay] at hwf hsteps hm
      rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit, _, hmpNe⟩; unfold lkTagMpz at htag_eq2
      simp only [LkObjPayload.children, lkDecChildrenSteps,
        Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl, rfl⟩
      exact lk_drop_children_mpz_ext hFree hExtFr hpay htag_eq2 hcap_le hcap_fit hmpNe hmpzNe
        htag_tn htag_bv hm hPost
  | sarray _ _ _ | string _ _ _ _ | external _ _ =>
      have hno : o_cur.pay.mpzBuf? = none := by simp [hpay, LkObjPayload.mpzBuf?]
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hno]] at hm hm_hdr
      have htag_leaf : 247 < o_cur.hdr.tag.toNat ∧ o_cur.hdr.tag.toNat ≠ 250 ∧
          o_cur.hdr.tag.toNat ≠ 251 ∧ o_cur.hdr.tag.toNat ≠ 252 ∧ o_cur.hdr.tag.toNat ≠ 253 := by
        have ht := hwf; rw [hpay] at ht; have h1 := ht.1
        first
        | (unfold lkTagSArray at h1; omega)
        | (unfold lkTagString at h1; omega)
        | (unfold lkTagExternal at h1; omega)
      rw [hpay] at hsteps
      simp only [LkObjPayload.children, lkDecChildrenSteps,
        Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl, rfl⟩
      sym => fsteps; tactic => exact lk_drop_finish_pay_ext hwf hno (by sep_ac hm)

private theorem lk_dec_ext_nonfree_wp (Γ : Env) (rt p : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hnonfree : p = 0#64 ∨ isTaggedScalar p = true ∨
      ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt (H_heap.decSharedAt p) H_persist ext ⋆ F) m' → Qpost (0#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  dsimp [lk_dec]; unfold Func.wp lk_dec_body
  rcases hnonfree with rfl | hsc | ⟨eo, hHp, hnl⟩
  · have hEq : H_heap.decSharedAt 0#64 = H_heap := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H_heap 0#64 with
      | none => rfl
      | some o =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
        exact False.elim ((w.objWf 0#64 o (Or.inl h0)).1 rfl)
    rw [hEq] at hQ
    sym =>
      fsteps
      · tactic => exact fun _ h => h
      · tactic => exact hm
  · have hand := (isTaggedScalar_iff_and1_ne p).mp hsc
    have hEq : H_heap.decSharedAt p = H_heap := by
      unfold LkHeapMap.decSharedAt
      cases hp : H_heap p with
      | none => rfl
      | some o =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
        have h1 := (w.objWf p o (Or.inl hp)).2.1; rw [hsc] at h1; exact Bool.noConfusion h1
    rw [hEq] at hQ
    by_cases hp0 : p = 0#64
    · subst hp0; exact absurd rfl hand
    · sym =>
        fsteps
        · tactic => exact fun _ h => h
        · tactic => exact hm
  · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
      (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
    have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
    have hcore : (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext w.rm.delCap ⋆
        (LkPersistMem H_persist ⋆ F)) m :=
      lkZoneCore_pack { w with hMinCap := Nat.le_refl _ } hmW
    have hwf_p := w.objWf p eo (Or.inl hHp)
    have hp_ne0 := hwf_p.1; have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1
    have hrc_ne0 := hwf_p.2.2.2.1
    have hlow := leanObjHdr_toWord_low32 eo.hdr
    have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
      rw [hlow, FC.bv32_setWidth64_toNat]
    have hrc64_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
      rw [hlow] at hz; exact hrc_ne0 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
    have ⟨hne1, hneM1⟩ : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
      unfold lkRcIsLastRef lkRcLastMt at hnl
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnl; exact hnl
    have hne1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h =>
      hne1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
    have hneM1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h =>
      hneM1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
    by_cases hst : eo.hdr.rc.toNat < 2 ^ 31
    · have hgt1 : 1 < eo.hdr.rc.toNat := by
        have h0 : eo.hdr.rc.toNat ≠ 0 := fun h => hrc_ne0 (BitVec.eq_of_toNat_eq h)
        have h1 : eo.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
        omega
      have hst' : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
          (0x7FFFFFFF#64 : BitVec 64).toNat := by
        rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
      have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 hst
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
        (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
      change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
      sym =>
        fsteps
        · tactic =>
            rename_i m' hm'
            have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
              change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
              rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
            exact fun k hk =>
              lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap_aux (hRe m' hm1'))
        · tactic =>
            rename_i m' hm'
            have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
              change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
              rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
            rw [show LkHeapMap.decSharedAt H_heap p =
              LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
                simp [LkHeapMap.decSharedAt, hHp]]
            refine sep_pure_l.mpr ⟨fun q => by
              by_cases hqp : q = p
              · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
              · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
              sep_cast (lkZoneCore_weaken_minCap (hRe m' hm1')) (by ac_rfl)⟩
    · have hnotst' : ¬ (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
          (0x7FFFFFFF#64 : BitVec 64).toNat := by rw [hrc_tn]; change ¬ _ ≤ 0x7FFFFFFF; omega
      have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
      by_cases hmt : lkRcStickyDrop.toNat < eo.hdr.rc.toNat
      · have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
          have := eo.hdr.rc.isLt
          have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h => hneM1 (BitVec.eq_of_toNat_eq h)
          omega
        have hmt' : (0xA0000000#64 : BitVec 64).toNat <
            (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
        have ⟨hstep_hdr, hrc'_ne0, hadd⟩ := lkDecRc1_activeMt_eq eo.hdr hmt hltM1
        obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
          (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        sym =>
          fsteps
          · tactic =>
              rename_i m' hm'
              have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
              exact fun k hk =>
                lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap_aux (hRe m' hm1'))
          · tactic =>
              rename_i m' hm'
              have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
                change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
                rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
              rw [show LkHeapMap.decSharedAt H_heap p =
                LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
                  simp [LkHeapMap.decSharedAt, hHp]]
              refine sep_pure_l.mpr ⟨fun q => by
                by_cases hqp : q = p
                · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
                · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
                sep_cast (lkZoneCore_weaken_minCap (hRe m' hm1')) (by ac_rfl)⟩
      · have hnmt' : ¬ (0xA0000000#64 : BitVec 64).toNat <
            (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
        have hnoop : lkDecRc1 eo.hdr = eo.hdr := by
          unfold lkDecRc1; simp [show ¬ (1 < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 2 ^ 31) by omega,
            show ¬ (lkRcStickyDrop.toNat < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 0xFFFFFFFF) by
              omega]
        obtain ⟨G, hmG, _⟩ := lkZoneCore_update_hdr hHp hrc_ne0 rfl rfl hcore
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        have hEq : H_heap.decSharedAt p = H_heap := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.decSharedAt, hHp, hnoop, LkHeapMap.insert]
          · simp [LkHeapMap.decSharedAt, hHp, LkHeapMap.insert, hqp]
        rw [hEq] at hQ
        sym =>
          fsteps
          · tactic => exact fun _ h => h
          · tactic => exact hm

private theorem lk_dec_ext_drop_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (rt p : BitVec 64) (eo : LkHeapObj) (H_heap H_heap' : LkHeapMap)
    (H_persist : LkPersistMap) (maxStack : Nat) (ext : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hExtFr : LkExtFramed ext F)
    (hHp : H_heap p = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap')
    (hcap : LkHasDelCap rt maxStack m) (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hQ : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ F) m' → Qpost (1#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  dsimp [lk_dec]; unfold Func.wp lk_dec_body
  rcases hdrop with ⟨steps0, hdrop0⟩; rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  let minCap0 := w.rm.delCap
  have hcap_le := lkZoneCore_hasDelCap_le_aux w hmW
  have hmin_le : maxStack ≤ minCap0 := hcap_le maxStack hcap
  have hp_mem := (w.domH p).mp ⟨eo, hHp⟩; have hwf_p := w.objWf p eo (Or.inl hHp)
  have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1; have hp_ne0 := hwf_p.1
  have hlow := leanObjHdr_toWord_low32 eo.hdr
  have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
    rw [hlow, FC.bv32_setWidth64_toNat]
  have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
    rw [hlow] at hz; exact hwf_p.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
  have hlen_er : (w.addrs.erase p).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hp_mem]; have := List.length_pos_of_mem hp_mem; omega
  have hcongr0 := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_erase_ne H_heap (ne_of_mem_erase_nodup w.nd hq)).symm
  let w0 : LkZoneCoreData rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveUnion ext p eo) minCap0 :=
    { w with
      addrs := w.addrs.erase p, nd := List.Nodup.erase p w.nd, disjHQ := fun _ => Or.inr rfl,
      hMinCap := Nat.le_refl minCap0,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqp, List.mem_erase_of_ne hqp]; exact w.domH q,
      liveObjs := by have := w.liveObjs; simp at this ⊢; omega,
      extra := lkExtraLiveUnion_live w.extra hwf_p.2.2.2.2.1
        (fun d l h => (hwf_p.2.2.2.2.2.2 d l h).2.2),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
          · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q, lkExtraLiveUnion_iff]
        have hpop := lkZone_pop_live_iff (A := w.addrs) (A' := w.addrs.erase p) (B := [])
          (HA := H_heap) (HB := LkHeapMap.empty) (x := p) (q := q) (ox := eo)
          (P_ds := (0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c))
          (fun r => by
            by_cases hrp : r = p; · subst hrp; simp [hp_mem]
            · simp [List.mem_erase_of_ne hrp, hrp]) hHp
        rw [lkExtraLiveOfObj_iff] at hpop
        simp only [List.not_mem_nil, false_or] at hpop ⊢
        constructor
        · intro h
          have h1 : q ∈ w.addrs ∨
              ((0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
              ∃ r o lc, (H_heap r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc) := by
            rcases h with a | b | c | d
            · exact Or.inl a
            · exact Or.inr (Or.inl (Or.inl b))
            · exact Or.inr (Or.inl (Or.inr c))
            · exact Or.inr (Or.inr d)
          rcases hpop.mp h1 with a | (b | c) | d | e
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
          · exact Or.inr (Or.inr (Or.inr e))
        · intro h
          have h1 : q ∈ w.addrs.erase p ∨
              ((0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
              (q = p ∨ ∃ lc, eo.pay.mpzBuf? = some (q, lc)) ∨
              ∃ r o lc, (H_heap.erase p r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc) := by
            rcases h with a | b | (c | d) | e
            · exact Or.inl a
            · exact Or.inr (Or.inl (Or.inl b))
            · exact Or.inr (Or.inl (Or.inr c))
            · exact Or.inr (Or.inr (Or.inl d))
            · exact Or.inr (Or.inr (Or.inr e))
          rcases hpop.mpr h1 with a | (b | c) | d
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr d)) }
  have hm_loop0 : ((LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveUnion ext p eo) minCap0 ⋆ eo.atPtr p) ⋆ (LkPersistMem H_persist ⋆ F)) m := by
    refine sep_cast
      (lkZoneCore_pack w0 (F := eo.atPtr p ⋆ LkPersistMem H_persist ⋆ F) ?_) (by ac_rfl)
    dsimp only [LkZoneCoreData.mem, w0] at hmW ⊢
    rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp, hcongr0] at hmW; sep_ac hmW
  have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
      LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveUnion ext p eo) minCap0 ⋆
      LkPersistMem H_persist ⋆ F)) m := by
    change ((LkZoneCoreInv rt _ [] _ 1 _ minCap0 ⋆
      (cell64 p eo.hdr.toWord ⋆ eo.pay.atPtr p eo.cap)) ⋆
      (LkPersistMem H_persist ⋆ F)) m at hm_loop0
    sep_ac hm_loop0
  clear hmW w0
  have hrc_cases : eo.hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 ∨
      (eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 ∧
       eo.hdr.toWord &&& 0xFFFFFFFF#64 = 0xFFFFFFFF#64) := by
    unfold lkRcIsLastRef lkRcLastMt at hlast
    simp only [Bool.or_eq_true, beq_iff_eq] at hlast
    rcases hlast with h1 | hM1
    · left; rw [hlow, h1]; rfl
    · right; refine ⟨fun h => by
        have htn := congrArg BitVec.toNat h; rw [hrc_tn, hM1] at htn
        exact absurd htn (by decide),
        by rw [hlow, hM1]; rfl⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m' => m' = m) ?_ ?_
    · intro _J _ m' rfl
      refine wp_while_record (ts := [i64])
        (α := Nat × BitVec 64 × LkHeapObj × LkHeapMap × List (BitVec 64) × LkHeapMap)
        (fun s => (s.2.1, ())) (fun s => s.1)
        (fun s => s.2.1 ≠ 0#64 ∧ isTaggedScalar s.2.1 = false ∧
          s.2.2.1.pay.Wf s.2.2.1.hdr s.2.2.1.cap ∧
          (∀ mpD lc, s.2.2.1.pay.mpzBuf? = some (mpD, lc) → mpD ≠ 0#64 ∧ mpD ≠ s.2.1) ∧
          (∀ q, s.2.2.2.1 q = none ∨ H_persist q = none) ∧
          LkWorklistDropN H_persist s.1 s.2.1 s.2.2.1
            s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 maxStack H_heap')
        (fun s => LkZoneCoreInv rt s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 1
          (lkExtraLiveUnion ext s.2.1 s.2.2.1) minCap0 ⋆ s.2.2.1.atPtr s.2.1)
        (LkPersistMem H_persist ⋆ F)
        (fun _L hL => hL (steps0, p, eo, LkHeapMap.erase H_heap p, [], LkHeapMap.empty) m'
          ⟨hp_ne0, hwf_p.2.1, hwf_p.2.2.2.2.2.1,
           fun d l hdl => ⟨(hwf_p.2.2.2.2.2.2 d l hdl).1, (hwf_p.2.2.2.2.2.2 d l hdl).2.1⟩,
           fun q => by dsimp only; by_cases hqp : q = p
                       · subst hqp; exact Or.inl (lkHeapMap_erase_self _ _)
                       · rw [lkHeapMap_erase_ne _ hqp]; exact hdisjHP q,
           hdrop0⟩ hm_loop0)
        fun _L ⟨steps, cur, o_cur, Hc, Qc, Hqc⟩ m1
          ⟨hcur_ne, hcur_sc, hcur_wf, hcur_mpz, hdisj_c, hdrop_c⟩ hm1 ih => ?_
      dsimp only [Blocks.get] at hcur_ne hcur_sc hcur_wf hcur_mpz hdisj_c hdrop_c hm1 ⊢
      have hcur_cap_ge : 8 ≤ o_cur.cap ∧ o_cur.cap ≤ 2 ^ 64 := by
        cases hp : o_cur.pay <;> rw [hp] at hcur_wf <;>
          unfold LkObjPayload.Wf at hcur_wf <;> omega
      have ⟨H1, Q1, Hq1, hcs, hQ1_le, hbranch⟩ :
          ∃ H1 Q1 Hq1,
            lkDecChildrenSteps H_persist Hc Qc Hqc o_cur.pay.children = some (H1, Q1, Hq1) ∧
            Q1.length ≤ maxStack ∧
            ((H1 = H_heap' ∧ Q1 = [] ∧ Hq1 = LkHeapMap.empty) ∨
             ∃ k nxt o_nxt Q1', steps = k + 1 ∧ Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
               LkWorklistDropN H_persist k nxt o_nxt H1 Q1'
                 (LkHeapMap.erase Hq1 nxt) maxStack H_heap') := by
        cases hdrop_c with
        | done h => exact ⟨H_heap', [], LkHeapMap.empty, h, Nat.zero_le _, Or.inl ⟨rfl, rfl, rfl⟩⟩
        | @step k _ nxt _ o_nxt _ _ H1 Hq1 _ _ Q1' _ h hle hq hnext =>
            exact ⟨H1, Q1' ++ [nxt], Hq1, h, hle,
              Or.inr ⟨k, nxt, o_nxt, Q1', rfl, rfl, hq, hnext⟩⟩
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hDropChildren
      dsimp only [vals, Arg.val, lkDropChildrenExtSpec]
      refine ⟨o_cur, Hc, Hqc, H1, Hq1, H_persist, Qc, Q1, minCap0, ext, F, hdisj_c, hExtFr,
        hcur_wf, hcur_mpz, hcs, Nat.le_trans hQ1_le hmin_le, sep_cast hm1 (by ac_rfl),
        fun m2 hm2 => ?_⟩
      obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (sep_cast hm2 (by ac_rfl) :
        (LkZoneCoreInv rt H1 Q1 Hq1 1 (lkExtSingle ext cur o_cur.cap) minCap0 ⋆
         (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2)
      have hlive_cur : w2.live cur = some o_cur.cap :=
        w2.extra cur o_cur.cap (AllocMap.insert_self _ _ _)
      have hm2_c : (cell64 cur o_cur.hdr.toWord ⋆ (region (cur + 8#64) (o_cur.cap - 8) ⋆
          w2.mem ⋆ LkPersistMem H_persist ⋆ F)) m2 := by
        change (w2.mem ⋆ (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2 at hmW2
        sep_ac hmW2
      have hExt_cur_none : ext cur = none :=
        lkExtFramed_disj_cell64 hExtFr
          (show (cell64 cur o_cur.hdr.toWord ⋆
            (region (cur + 8#64) (o_cur.cap - 8) ⋆ w2.mem ⋆ LkPersistMem H_persist) ⋆ F) m2 by
            sep_ac hm2_c)
      have ⟨hok_st, hm3⟩ := store_cell64 0#64 hm2_c; refine ⟨hok_st, ?_⟩
      have hm3_reg : (region cur o_cur.cap ⋆ w2.mem ⋆ LkPersistMem H_persist ⋆ F)
          (storeMem m2 i64 cur 0#64) := by
        have h2 : ((region cur 8 ⋆ region (cur + 8#64) (o_cur.cap - 8)) ⋆
            (w2.mem ⋆ LkPersistMem H_persist ⋆ F)) _ :=
          sep_cast (sep_mono (P' := region cur 8) (fun _ => cell64_to_region8) hm3) (by ac_rfl)
        rw [region_merge_off (n := o_cur.cap) rfl
          (by have := hcur_cap_ge.1; omega) hcur_cap_ge.2] at h2
        sep_ac h2
      have hdisj_cur := lkZoneCore_disjoint_of_region (p := cur) (cap := o_cur.cap)
        (F := LkPersistMem H_persist ⋆ F) w2 (by have := hcur_cap_ge.1; omega)
        (sep_cast hm3_reg (by ac_rfl))
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w2.regs, w2.live,
        lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm Q1 w2.dsRest w2.dsCapBytes ⋆
        lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem Hq1 Q1 ⋆ LkPersistMem H_persist ⋆ F, ?_⟩
      rw [ite_eq_right hcur_ne]
      refine ⟨o_cur.cap, hlive_cur, by dsimp only [LkZoneCoreData.mem] at hm3_reg; sep_ac hm3_reg,
        fun regs3 m4 _ hm4 => ?_⟩
      rcases hbranch with ⟨rfl, rfl, rfl⟩ | ⟨k, nxt, o_nxt, Q1', rfl, rfl, hHq1_nxt, hnext⟩
      · unfold lkRtMetaMem at hm4
        have hdel0 : BitVec.ofNat 64 w2.rm.delLen = 0#64 := by rw [w2.delLen]; rfl
        rw [hdel0] at hm4
        have hlo_sub :
            BitVec.ofNat 64 w2.rm.liveObjs - 1#64 = BitVec.ofNat 64 (w2.addrs.length + 0) := by
          rw [w2.liveObjs, List.length_nil, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        sym =>
          fsteps
          · tactic =>
              rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
              have hcore5 := lkZoneCore_erase_extra (rm' := rm3) (extraLive' := ext)
                w2 w2.delLen w2.delLe w2.hMinCap rfl ⟨rfl, rfl⟩
                (fun q c hqc => by
                  have hqne : q ≠ cur := fun heq => by rw [heq, hExt_cur_none] at hqc; nomatch hqc
                  exact ⟨hqne, w2.extra q c
                    (by unfold lkExtSingle; rw [AllocMap.insert_ne _ hqne]; exact hqc)⟩)
                hdisj_cur (by
                  unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
                  sep_ac hm5 :
                  ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                    lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                    lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
              exact fun k hk =>
                lkHasDelCap_mono (hcap_le k hk) (lkZoneCore_to_hasDelCap_aux hcore5)
          · tactic =>
              rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
              have hcore5 := lkZoneCore_erase_extra (rm' := rm3) (extraLive' := ext)
                w2 w2.delLen w2.delLe w2.hMinCap rfl ⟨rfl, rfl⟩
                (fun q c hqc => by
                  have hqne : q ≠ cur := fun heq => by rw [heq, hExt_cur_none] at hqc; nomatch hqc
                  exact ⟨hqne, w2.extra q c
                    (by unfold lkExtSingle; rw [AllocMap.insert_ne _ hqne]; exact hqc)⟩)
                hdisj_cur (by
                  unfold lkRtMetaMem lkDelStackMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
                  sep_ac hm5 :
                  ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                    lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                    lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
              exact sep_pure_l.mpr ⟨lkDecChildrenSteps_disj hdisj_c hcs,
                sep_cast (lkZoneCore_weaken_minCap hcore5) (by ac_rfl)⟩
      · have hcap_pos : 0 < w2.rm.delCap := by have := w2.hMinCap; simp at hQ1_le; omega
        have ⟨hds_ne, hds_live, hds_le, hds_fit, hds_sum⟩ := w2.capPos hcap_pos
        have hrem_ne0 : BitVec.ofNat 64 w2.rm.delLen ≠ 0#64 := fun hz => by
          have h1 := congrArg BitVec.toNat hz
          rw [w2.delLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hds_sum ⊢; omega)] at h1
          simp at h1
        have hrem_sub : BitVec.ofNat 64 w2.rm.delLen - 1#64 = BitVec.ofNat 64 Q1'.length := by
          rw [w2.delLen, List.length_append, List.length_singleton, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ 1#64
        have hq1_idx : Q1'.length < ((Q1' ++ [nxt]) ++ w2.dsRest).length := by simp
        have hq1_get : ((Q1' ++ [nxt]) ++ w2.dsRest)[Q1'.length]'hq1_idx = nxt := by
          rw [List.getElem_append_left (by simp : Q1'.length < (Q1' ++ [nxt]).length),
            List.getElem_append_right (Nat.le_refl _)]; simp
        have hmul_q1 : (BitVec.ofNat 64 Q1'.length * 8#64).toNat / 8 = Q1'.length := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mul_div_cancel _ (by decide)]
        have hlo_sub : BitVec.ofNat 64 w2.rm.liveObjs - 1#64 =
            BitVec.ofNat 64 (w2.addrs.length + Q1'.length + 1) := by
          rw [w2.liveObjs, List.length_append, List.length_singleton,
            show w2.addrs.length + (Q1'.length + 1) + 1 =
              (w2.addrs.length + Q1'.length + 1) + 1 by omega,
            BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        unfold lkRtMetaMem lkDelStackMem at hm4
        rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0)] at hm4
        sym => fsteps_nogrp; tactic =>
          rename_i m5 hm5; rcases hdisj_cur with ⟨hcur_notA, hcur_notQ, hcur_neDS, hcur_notMpz⟩
          have hwf_nxt := w2.objWf nxt o_nxt (Or.inr hHq1_nxt)
          have hnxt_ne_cur : nxt ≠ cur :=
            fun heq => hcur_notQ (heq ▸ List.mem_append_right Q1' List.mem_cons_self)
          have hq1_nd : Q1'.Nodup ∧ nxt ∉ Q1' := by
            have hqnd := w2.qnd; rw [List.nodup_append] at hqnd
            exact ⟨hqnd.1, fun hm => hqnd.2.2 nxt hm nxt List.mem_cons_self rfl⟩
          have hcongrQ := lkHeapObjsMem_congr Q1' fun q hq =>
            (lkHeapMap_erase_ne Hq1 (p := nxt) (q := q)
              (fun heq => by subst heq; exact hq1_nd.2 hq)).symm
          let rm3 :=
            { w2.rm with delLen := Q1'.length, liveObjs := w2.addrs.length + Q1'.length + 1 }
          let w3 : LkZoneCoreData rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveUnion ext nxt o_nxt) minCap0 :=
            { w2 with
              regs := regs3, live := AllocMap.erase w2.live cur,
              rm := rm3, dsRest := nxt :: w2.dsRest, qnd := hq1_nd.1,
              disjHQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
                · rw [lkHeapMap_erase_ne _ hqn]; exact w2.disjHQ q,
              domQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn
                  exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hq1_nd.2⟩
                · have h0 := w2.domQ q
                  simp only [lkHeapMap_erase_ne _ hqn, List.mem_append,
                    List.mem_singleton, hqn, or_false] at h0 ⊢; exact h0,
              delLen := rfl,
              delLe := by
                have := w2.delLen; have := w2.delLe; dsimp only [rm3]; simp at *; omega,
              liveObjs := rfl, cap0 := fun h0 => by dsimp only [rm3] at h0; omega,
              capPos := fun hpos => ⟨hds_ne,
                (by rw [AllocMap.erase_ne _ (Ne.symm (hcur_neDS hpos))]; exact hds_live),
                hds_le, hds_fit, (by dsimp only [rm3]; simp at hds_sum ⊢; omega)⟩,
              extra := lkExtraLiveUnion_live
                (fun q c hqc => by
                  have hqne : q ≠ cur := fun heq => by rw [heq, hExt_cur_none] at hqc; nomatch hqc
                  rw [AllocMap.erase_ne _ hqne]
                  exact w2.extra q c
                    (by unfold lkExtSingle; rw [AllocMap.insert_ne _ hqne]; exact hqc))
                (by rw [AllocMap.erase_ne _ hnxt_ne_cur]; exact hwf_nxt.2.2.2.2.1)
                (fun d l hmb => by
                  have hd_ne : d ≠ cur := fun heq =>
                    hcur_notMpz nxt o_nxt l (Or.inr hHq1_nxt) (heq ▸ hmb)
                  rw [AllocMap.erase_ne _ hd_ne]; exact (hwf_nxt.2.2.2.2.2.2 d l hmb).2.2),
              objWf := fun q o hqo => by
                have hqo' : H1 q = some o ∨ Hq1 q = some o := by
                  rcases hqo with h1 | h2; exact Or.inl h1
                  by_cases hqn : q = nxt; · subst hqn; simp [LkHeapMap.erase] at h2
                  · rw [lkHeapMap_erase_ne _ hqn] at h2; exact Or.inr h2
                have hwf_q := w2.objWf q o hqo'
                have hq_ne : q ≠ cur := fun heq => by
                  subst heq; rcases hqo' with h1 | h2
                  · exact hcur_notA ((w2.domH q).mp ⟨o, h1⟩)
                  · exact hcur_notQ ((w2.domQ q).mp ⟨o, h2⟩)
                refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                  by rw [AllocMap.erase_ne _ hq_ne]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
                  fun d l hdl => ?_⟩
                have hd_ne : d ≠ cur := fun heq => hcur_notMpz q o l hqo' (heq ▸ hdl)
                have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
                exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
              liveDom := fun q => by
                by_cases hqc : q = cur
                · subst hqc; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
                  rintro (h1 | h2 | ⟨hpos, h3⟩ | h4 | ⟨r, o, lc, hro, hmb⟩)
                  · exact absurd h1 hcur_notA
                  · exact absurd (List.mem_append_left [nxt] h2) hcur_notQ
                  · exact absurd h3 (hcur_neDS hpos)
                  · rcases (lkExtraLiveUnion_iff _ _ _ _).mp h4 with ⟨_, he⟩ | rfl | ⟨lc, hmb⟩
                    · rw [hExt_cur_none] at he; nomatch he
                    · exact False.elim (hnxt_ne_cur rfl)
                    · exact False.elim (hcur_notMpz nxt o_nxt lc (Or.inr hHq1_nxt) hmb)
                  · rcases hro with h1 | h2
                    · exact False.elim (hcur_notMpz r o lc (Or.inl h1) hmb)
                    · by_cases hrn : r = nxt; · subst hrn; simp [LkHeapMap.erase] at h2
                      · rw [lkHeapMap_erase_ne _ hrn] at h2
                        exact False.elim (hcur_notMpz r o lc (Or.inr h2) hmb)
                · rw [AllocMap.erase_ne _ hqc, w2.liveDom q, lkExtraLiveUnion_iff]
                  unfold lkExtSingle; rw [AllocMap.insert_ne _ hqc]
                  dsimp only [rm3]
                  have hpop := lkZone_pop_live_iff (A := Q1' ++ [nxt]) (A' := Q1') (B := w2.addrs)
                    (HA := Hq1) (HB := H1) (x := nxt) (q := q) (ox := o_nxt)
                    (P_ds := (0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c))
                    (fun r => by simp [or_comm]) hHq1_nxt
                  rw [lkExtraLiveOfObj_iff] at hpop
                  simp only [false_or] at hpop
                  constructor
                  · intro h
                    have h1 : q ∈ Q1' ++ [nxt] ∨ q ∈ w2.addrs ∨
                        ((0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
                        ∃ r o lc, (Hq1 r = some o ∨ H1 r = some o) ∧
                          o.pay.mpzBuf? = some (q, lc) := by
                      rcases h with a | b | c | d | ⟨r, o, lc, h1 | h2, hmb⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩))
                      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩))
                    rcases hpop.mp h1 with a | b | (c | d) | e | ⟨r, o, lc, h1 | h2, hmb⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl d))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr e))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩)))
                  · intro h
                    have h1 : q ∈ Q1' ∨ q ∈ w2.addrs ∨
                        ((0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
                        (q = nxt ∨ ∃ lc, o_nxt.pay.mpzBuf? = some (q, lc)) ∨
                        ∃ r o lc, (LkHeapMap.erase Hq1 nxt r = some o ∨ H1 r = some o) ∧
                          o.pay.mpzBuf? = some (q, lc) := by
                      rcases h with a | b | c | (d | e) | ⟨r, o, lc, h1 | h2, hmb⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩)))
                    rcases hpop.mpr h1 with a | b | (c | d) | ⟨r, o, lc, h1 | h2, hmb⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩))) }
          have hm_next : ((LkZoneCoreInv rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveUnion ext nxt o_nxt) minCap0 ⋆ o_nxt.atPtr nxt) ⋆
              (LkPersistMem H_persist ⋆ F)) m5 := by
            refine sep_cast
              (lkZoneCore_pack w3 (F := o_nxt.atPtr nxt ⋆ LkPersistMem H_persist ⋆ F) ?_)
              (by ac_rfl)
            dsimp only [LkZoneCoreData.mem, w3]; unfold lkRtMetaMem lkDelStackMem
            dsimp only [rm3]
            rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0), ← hlo_sub, ← hrem_sub,
              show Q1' ++ nxt :: w2.dsRest = (Q1' ++ [nxt]) ++ w2.dsRest by simp]
            rw [lkHeapObjsMem_append_singleton Hq1 Q1' nxt hHq1_nxt, hcongrQ] at hm5; sep_ac hm5
          have hih := ih (k, nxt, o_nxt, H1, Q1', LkHeapMap.erase Hq1 nxt) m5
            (by dsimp only; omega)
            ⟨hwf_nxt.1, hwf_nxt.2.1, hwf_nxt.2.2.2.2.2.1,
             fun d l hdl => ⟨(hwf_nxt.2.2.2.2.2.2 d l hdl).1, (hwf_nxt.2.2.2.2.2.2 d l hdl).2.1⟩,
             lkDecChildrenSteps_disj hdisj_c hcs, hnext⟩ hm_next
          have hld_nxt := loadVal_array64 (a := w2.rm.delStack)
            (xs := (Q1' ++ [nxt]) ++ w2.dsRest) (i := Q1'.length) (m := m5) hq1_idx
            (R := MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆
              cell64 (rt + 1552#64) w2.rm.delStack ⋆
              cell64 (rt + 1560#64) (BitVec.ofNat 64 w2.rm.delLen - 1#64) ⋆
              cell64 (rt + 1568#64) (BitVec.ofNat 64 w2.rm.delCap) ⋆
              cell64 (rt + 1576#64) (BitVec.ofNat 64 w2.rm.liveObjs - 1#64) ⋆
              cell64 (rt + 1584#64) (BitVec.ofNat 64 w2.rm.liveMpzLimbs) ⋆
              cell64 (rt + 1592#64) (BitVec.ofNat 64 w2.rm.oomDrops) ⋆
              region (w2.rm.delStack + BitVec.ofNat 64 (w2.rm.delCap * 8))
                (w2.dsCapBytes - w2.rm.delCap * 8) ⋆
              lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem Hq1 (Q1' ++ [nxt]) ⋆
              LkPersistMem H_persist ⋆ F) (by sep_ac hm5)
          have haddr_nxt : w2.rm.delStack + BitVec.ofNat 64 (8 * Q1'.length) =
              w2.rm.delStack + (BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64 := by
            rw [hrem_sub]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by simp at hds_sum; omega),
              Nat.mod_eq_of_lt (by simp at hds_sum; omega),
              Nat.mod_eq_of_lt (by simp at hds_sum; omega), Nat.mul_comm]
          rw [haddr_nxt, hq1_get] at hld_nxt
          exact ⟨nxt, hld_nxt, hih⟩
    · intro J hJ; rcases hrc_cases with hrc1 | ⟨hrc_ne1, hrcM1⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = false := by simp [hrc1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun ht => absurd (ht.symm.trans hne1) (by decide), fun _ => hJ () m rfl⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = true := by simp [hrc_ne1]
        have hneM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 0xFFFFFFFF#64) = false := by simp [hrcM1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun _ => FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hneM1) (by decide), fun _ => hJ () m rfl⟩,
           fun hf => absurd (hne1.symm.trans hf) (by decide)⟩

theorem lk_dec_ext_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecExtSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H_heap, H_persist, ext, F, hExtFr, hm, hcases⟩
  rcases hcases with ⟨po, hPp, hQ⟩ | ⟨hnonfree, hQ⟩ |
    ⟨eo, H_heap', maxStack, hHp, hlast, hdrop, hcap, hQ⟩
  · unfold Func.wp lk_dec_body
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨hp_ne0, hp_ns, hrc0, G, hmG, _⟩ := lkPersistMem_open hPp
      (sep_cast hm1 (by ac_rfl) :
        (LkPersistMem H_persist ⋆
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ F)) m)
    have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hp_ns
    have hrc64 : po.hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
      rw [leanObjHdr_toWord_low32, hrc0]; rfl
    change (cell64 p po.hdr.toWord ⋆ G) m at hmG
    sym => fsteps
  · exact lk_dec_ext_nonfree_wp Γ rt p H_heap H_persist ext F m Qpost X hm hnonfree hQ
  · exact lk_dec_ext_drop_wp Γ hDropChildren hFree rt p eo H_heap H_heap' H_persist maxStack
      ext F m Qpost X hExtFr hHp hlast hdrop hcap hm hQ

theorem lkDecExtSpec_of_ready {rt p : BitVec 64} {H_persist : LkPersistMap}
    {H_heap H_heap' : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Qpost : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hready : LkDecReady rt H_persist H_heap p H_heap' m)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hk : ∀ r m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ F) m' → Qpost (r, ()) m') :
    lkDecExtSpec (rt, p, ()) m Qpost X := by
  refine ⟨H_heap, H_persist, ext, F, hExtFr, hm, ?_⟩
  unfold LkDecReady at hready
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at hready; subst H_heap'
    have hEq : H_heap.decSharedAt p = H_heap := by
      unfold LkHeapMap.decSharedAt
      cases h : H_heap p with
      | none => rfl
      | some o =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
        have hwf := w.objWf p o (Or.inl h)
        rcases hskip with rfl | hsc
        · exact False.elim (hwf.1 rfl)
        · rw [hwf.2.1] at hsc; exact Bool.noConfusion hsc
    exact Or.inr (Or.inl ⟨hskip.elim Or.inl (fun h => Or.inr (Or.inl h)),
      fun m' hc hm' => hk 0#32 m' hc (hEq ▸ hm')⟩)
  · simp only [hskip, ↓reduceIte] at hready
    match hHp : H_heap p with
    | none =>
      rw [hHp] at hready; rcases hready with ⟨rfl, po, hPp⟩
      exact Or.inl ⟨po, hPp, hk 0#32 m (fun _ h => h) hm⟩
    | some eo =>
      rw [hHp] at hready
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · simp only [hlast, ↓reduceIte] at hready; rcases hready with ⟨ms, hdc, hwl⟩
        exact Or.inr (Or.inr ⟨eo, H_heap', ms, rfl, hlast, hwl, hdc,
          fun m' hc hm' => hk 1#32 m' hc hm'⟩)
      · have hnl : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hready; subst hready
        exact Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨eo, rfl, hnl⟩),
          fun m' hc hm' => hk 0#32 m' hc hm'⟩)

theorem lk_rb_mk_node_ext_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkRbMkNodeExtSpec xs m Q X → Func.wp Γ lk_rb_mk_node.body xs m Q X := by
  rintro ⟨rt, color, left, right, key, val, ⟨⟩⟩ m Q X
    ⟨H_heap, H1, H2, H_oom, H_persist, ext, F, hcol, hExtFr, hdL, hdR, hdV, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_mk_node, lk_rb_mk_node_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; refine hAlloc _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkAllocCtorSpec_twoZoneExt rt color 3#32 8#32 H_heap H_persist ext F m _ X
        hcol (by unfold lkMaxCtorNumObjs; decide) (by unfold lkMaxCtorScalarsSize; decide) hm
        fun n m1 hres => ?_
      rcases hres with ⟨rfl, hc1, hm1⟩ |
        ⟨hn0, hnsc, hHn, hPn, hc1, cap, sc, hscLen, hcapLe, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
            refine lkDecExtSpec_of_ready hExtFr (lkDecReady_mono hc1 hdL) hm1 fun _ m2 hc2 hm2 => ?_
            have hc12 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m2 :=
              fun k hk => hc2 k (hc1 k hk)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                refine lkDecExtSpec_of_ready hExtFr (hdR m2 hc12) hm2 fun _ m3 hc3 hm3 => ?_
                have hc13 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m3 :=
                  fun k hk => hc3 k (hc12 k hk)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                    refine lkDecExtSpec_of_ready hExtFr (hdV m3 hc13) hm3 fun _ m4 hc4 hm4 => ?_
                    have hc14 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m4 :=
                      fun k hk => hc4 k (hc13 k hk)
                    sym => fsteps; tactic => exact Or.inl ⟨rfl, hc14, hm4⟩
      · have hHins : (LkHeapMap.insert H_heap n {
            hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
            pay := .ctor [1#64, 1#64, 1#64] sc }) n =
            some {
              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
              pay := .ctor [1#64, 1#64, 1#64] sc } := lkHeapMap_insert_self _ _ _
        obtain ⟨k0, G, hmG, hClose⟩ := lkTwoZoneExt_update_ctor3_u64 hHins hscLen hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hSet _ _ _ _ ?_; dsimp only [lkCtorSetSpec, vals, Arg.val]
            refine ⟨1#64, cell64 (n + 16#64) 1#64 ⋆ cell64 (n + 24#64) 1#64 ⋆
              cell64 (n + 32#64) k0 ⋆ G,
              by rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
                 framecalc using hmG, fun m2 hm2 => ?_⟩
            rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hSet _ _ _ _ ?_
                dsimp only [lkCtorSetSpec, vals, Arg.val]
                refine ⟨1#64, cell64 (n + 8#64) left ⋆ cell64 (n + 24#64) 1#64 ⋆
                  cell64 (n + 32#64) k0 ⋆ G,
                  by rw [BitVec.add_assoc,
                      show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                        16#64 by decide]
                     framecalc using hm2, fun m3 hm3 => ?_⟩
                rw [BitVec.add_assoc,
                  show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                    16#64 by decide] at hm3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; refine hSet _ _ _ _ ?_
                    dsimp only [lkCtorSetSpec, vals, Arg.val]
                    refine ⟨1#64, cell64 (n + 8#64) left ⋆ cell64 (n + 16#64) right ⋆
                      cell64 (n + 32#64) k0 ⋆ G,
                      by rw [BitVec.add_assoc,
                          show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                            24#64 by decide]
                         framecalc using hm3, fun m4 hm4 => ?_⟩
                    rw [BitVec.add_assoc,
                      show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                        24#64 by decide] at hm4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; refine hSetU64 _ _ _ _ ?_
                        dsimp only [lkCtorSetU64Spec, vals, Arg.val]
                        refine ⟨k0, cell64 (n + 8#64) left ⋆ cell64 (n + 16#64) right ⋆
                          cell64 (n + 24#64) val ⋆ G,
                          by rw [BitVec.add_assoc,
                              show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
                                32#64 by decide]
                             framecalc using hm4, fun m5 hm5 => ?_⟩
                        rw [BitVec.add_assoc,
                          show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
                            32#64 by decide] at hm5
                        obtain ⟨hc15', hm5'⟩ := hClose left right val key m5
                          (by framecalc using hm5)
                        have hEqH : LkHeapMap.insert (LkHeapMap.insert H_heap n {
                            hdr := lkMkCtorHdr color.toNat 3 8,
                            cap := cap, pay := .ctor [1#64, 1#64, 1#64] sc }) n {
                              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                              pay := .ctor [left, right, val] (scalarToBytes i64 key) } =
                            LkHeapMap.insert H_heap n {
                              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                              pay := .ctor [left, right, val] (scalarToBytes i64 key) } := by
                          funext q; by_cases hq : q = n <;> simp [LkHeapMap.insert, hq]
                        rw [hEqH] at hm5'
                        have hc15 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m5 :=
                          fun k hk => hc15' k (hc1 k hk)
                        sym =>
                          fsteps
                          tactic => exact Or.inr ⟨hn0, hnsc, hHn, hPn, hc15, cap, hcapLe, hm5'⟩

theorem lkDropChildrenExtSpec_xfree : lkDropChildrenExtSpec.XFree := by xfree
theorem lkDecExtSpec_xfree : lkDecExtSpec.XFree := by xfree
theorem lkRbMkNodeExtSpec_xfree : lkRbMkNodeExtSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
