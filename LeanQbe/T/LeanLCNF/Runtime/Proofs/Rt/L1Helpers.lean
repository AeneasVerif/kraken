/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Shared `Rt` L1 Helpers (`Runtime.Proofs.Rt.L1Helpers`)

Provides shared scoped `c0_load`/`c0_store` stat accessors, `rtCore`, small-freelist pool
split/pop/push lemmas, header/bitvec/worklist lemmas, and the shared 4-way tag dispatch lemma
`tag_dispatch_wp` used across `Runtime.Proofs.Rt.*` (`0` `public section`, `0` legacy imports,
`framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.FC

/-! ## 1. Scoped Stat Accessors & Core Runtime Frame -/

@[scoped c0_load] public theorem c0_load_rt_allocs64 {p : BitVec 64} {s : LcnfC0Rt}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    loadVal m i64 (p + 33608#64) = some s.s_st_allocs :=
  LcnfC0Rt.load_s_st_allocs h

@[scoped c0_store] public theorem c0_store_rt_allocs64 {p : BitVec 64} {s : LcnfC0Rt}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    storeOk m i64 (p + 33608#64) ∧
      (LcnfC0Rt.At p { s with s_st_allocs := v } ⋆ R) (storeMem m i64 (p + 33608#64) v) :=
  LcnfC0Rt.store_s_st_allocs v h

@[scoped c0_load] public theorem c0_load_rt_frees64 {p : BitVec 64} {s : LcnfC0Rt}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    loadVal m i64 (p + 33616#64) = some s.s_st_frees :=
  LcnfC0Rt.load_s_st_frees h

@[scoped c0_store] public theorem c0_store_rt_frees64 {p : BitVec 64} {s : LcnfC0Rt}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    storeOk m i64 (p + 33616#64) ∧
      (LcnfC0Rt.At p { s with s_st_frees := v } ⋆ R) (storeMem m i64 (p + 33616#64) v) :=
  LcnfC0Rt.store_s_st_frees v h

@[scoped c0_load] public theorem c0_load_rt_live64 {p : BitVec 64} {s : LcnfC0Rt}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    loadVal m i64 (p + 33624#64) = some s.s_st_live :=
  LcnfC0Rt.load_s_st_live h

@[scoped c0_store] public theorem c0_store_rt_live64 {p : BitVec 64} {s : LcnfC0Rt}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    storeOk m i64 (p + 33624#64) ∧
      (LcnfC0Rt.At p { s with s_st_live := v } ⋆ R) (storeMem m i64 (p + 33624#64) v) :=
  LcnfC0Rt.store_s_st_live v h

@[scoped c0_load] public theorem c0_load_rt_peak_live64 {p : BitVec 64} {s : LcnfC0Rt}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    loadVal m i64 (p + 33632#64) = some s.s_st_peak_live :=
  LcnfC0Rt.load_s_st_peak_live h

@[scoped c0_store] public theorem c0_store_rt_peak_live64 {p : BitVec 64} {s : LcnfC0Rt}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    storeOk m i64 (p + 33632#64) ∧
      (LcnfC0Rt.At p { s with s_st_peak_live := v } ⋆ R) (storeMem m i64 (p + 33632#64) v) :=
  LcnfC0Rt.store_s_st_peak_live v h

@[scoped c0_load] public theorem c0_load_rt_bytes64 {p : BitVec 64} {s : LcnfC0Rt}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    loadVal m i64 (p + 33664#64) = some s.s_st_bytes :=
  LcnfC0Rt.load_s_st_bytes h

@[scoped c0_store] public theorem c0_store_rt_bytes64 {p : BitVec 64} {s : LcnfC0Rt}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (LcnfC0Rt.At p s ⋆ R) m) :
    storeOk m i64 (p + 33664#64) ∧
      (LcnfC0Rt.At p { s with s_st_bytes := v } ⋆ R) (storeMem m i64 (p + 33664#64) v) :=
  LcnfC0Rt.store_s_st_bytes v h

/-- Core runtime slab frame omitting `smallPoolsAt`, `largeFreeList`, and bump `region`. -/
@[expose] public def rtCore (rt : BitVec 64) (st : RtC0State) (fl : List (BitVec 64))
    (h : LcnfC0Rt) : Mem 64 → Prop :=
  array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) fl ⋆ LcnfC0Rt.At rt h ⋆ array64 st.hdr.s_work st.workBuf

public theorem largeFreeList_eq (hd : BitVec 64) (ns : List (BitVec 64 × Nat)) :
    largeFreeList hd ns = largeSeg hd 0#64 ns := rfl

public theorem sep_mid_exists_pure {α : Type} {φ1 φ2 : α → Prop} {A : Mem 64 → Prop}
    {P : α → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (fun mf => ∃ x, φ1 x ∧ φ2 x ∧ P x mf) ⋆ R) m) :
    ∃ x, φ1 x ∧ φ2 x ∧ (A ⋆ P x ⋆ R) m := by
  have h0 : ((fun mf => ∃ x, φ1 x ∧ φ2 x ∧ P x mf) ⋆ (A ⋆ R)) m := by framecalc using h
  obtain ⟨x, h1⟩ := sep_ex_l.mp h0
  obtain ⟨hx1, h2⟩ := sep_pure_l.mp h1
  obtain ⟨hx2, h3⟩ := sep_pure_l.mp h2
  exact ⟨x, hx1, hx2, by framecalc using h3⟩

public theorem bv64_eq_lt_max {a b : Nat} (ha : a < rtMaxObjBytes) (hb : b < rtMaxObjBytes)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  unfold rtMaxObjBytes at ha hb
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    using this

/-! ## 2. Small Freelist Helpers -/

public theorem smallPoolSlot_hd_eq {cls : Nat} {hd : BitVec 64} {nodes : List (BitVec 64)}
    {m : Mem 64} (h2 : 2 ≤ cls) (h : smallPoolSlot cls hd nodes m) : hd = listHeadPtr nodes := by
  simp only [smallPoolSlot, h2, ↓reduceIte] at h
  cases nodes <;> exact h.1

public theorem smallPoolSlot_pop {cls : Nat} {hd : BitVec 64} {nodes : List (BitVec 64)}
    {m : Mem 64} (h2 : 2 ≤ cls) (hne : hd ≠ 0#64) (h : smallPoolSlot cls hd nodes m) :
    ∃ rest, nodes = hd :: rest ∧ hd.toNat % 8 = 0 ∧
      ((region hd 8 ⋆ cell64 (hd + 8#64) (listHeadPtr rest) ⋆
        region (hd + 16#64) (8 * cls - 16)) ⋆
        smallFreeList (8 * cls) (listHeadPtr rest) rest) m := by
  simp only [smallPoolSlot, h2, ↓reduceIte] at h
  cases nodes with
  | nil => exact absurd h.1 hne
  | cons p rest =>
    rcases h with ⟨rfl, _, halign, hmem⟩
    exact ⟨rest, rfl, halign, hmem⟩

public theorem smallPoolSlot_nil_of_zero {cls : Nat} {nodes : List (BitVec 64)}
    {m : Mem 64} (h2 : 2 ≤ cls) (h : smallPoolSlot cls 0#64 nodes m) : nodes = [] := by
  simp only [smallPoolSlot, h2, ↓reduceIte] at h
  cases nodes with
  | nil => rfl
  | cons _ _ => exact absurd h.1.symm h.2.1

public theorem smallPoolsAt_zero_empty {fl : List (BitVec 64)} {pools : Nat → List (BitVec 64)}
    {cls : Nat} {Q : Mem 64 → Prop} {m : Mem 64}
    (_hflLen : fl.length = rtNumClasses) (h2 : 2 ≤ cls) (hlt : cls < rtNumClasses)
    (hz : fl[cls]'(by omega) = 0#64)
    (h : (smallPoolsAt fl pools rtNumClasses ⋆ Q) m) : pools cls = [] := by
  rw [smallPoolsAt_split rtNumClasses fl pools hlt, sep_assoc] at h
  have hget : fl.getD cls 0#64 = 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : cls < fl.length), hz]
  rw [hget] at h
  exact (sep_pure_l.mp (sep_mono (P' := fun _ => pools cls = [] ∧ True)
    (fun _ hs => ⟨smallPoolSlot_nil_of_zero h2 hs, trivial⟩) h)).1

public theorem smallPoolsAt_pop {fl : List (BitVec 64)} {pools : Nat → List (BitVec 64)}
    {cls : Nat} {Q : Mem 64 → Prop} {m : Mem 64}
    (_hflLen : fl.length = rtNumClasses) (h2 : 2 ≤ cls) (hlt : cls < rtNumClasses)
    (hne : fl[cls]'(by omega) ≠ 0#64) (h : (smallPoolsAt fl pools rtNumClasses ⋆ Q) m) :
    ∃ rest, pools cls = (fl[cls]'(by omega)) :: rest ∧ (fl[cls]'(by omega)).toNat % 8 = 0 ∧
      ((region (fl[cls]'(by omega)) 8 ⋆ cell64 ((fl[cls]'(by omega)) + 8#64) (listHeadPtr rest) ⋆
        region ((fl[cls]'(by omega)) + 16#64) (8 * cls - 16)) ⋆
        smallFreeList (8 * cls) (listHeadPtr rest) rest ⋆
        smallPoolsExcl cls fl pools rtNumClasses ⋆ Q) m := by
  rw [smallPoolsAt_split rtNumClasses fl pools hlt, sep_assoc] at h
  have hget : fl.getD cls 0#64 = fl[cls]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : cls < fl.length)]
  rw [hget] at h
  obtain ⟨rest, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hslot => smallPoolSlot_pop h2 hne hslot) h)
  obtain ⟨hp, h2'⟩ := sep_pure_l.mp h1
  obtain ⟨halign, h3⟩ := sep_pure_l.mp h2'
  refine ⟨rest, hp, halign, ?_⟩
  change (((region (fl[cls]'(by omega)) 8 ⋆
      cell64 ((fl[cls]'(by omega)) + 8#64) (listHeadPtr rest) ⋆
      region ((fl[cls]'(by omega)) + 16#64) (8 * cls - 16)) ⋆
      smallFreeList (8 * cls) (listHeadPtr rest) rest) ⋆
      (smallPoolsExcl cls fl pools rtNumClasses ⋆ Q)) m at h3
  repeat rw [← sep_assoc] at h3
  exact h3

public theorem smallPoolsAt_pop_head {fl fl' : List (BitVec 64)}
    {pools pools' : Nat → List (BitVec 64)} {cls : Nat} {nxt : BitVec 64}
    {rest : List (BitVec 64)} {Q : Mem 64 → Prop} {m : Mem 64}
    (hlt : cls < rtNumClasses) (h2 : 2 ≤ cls)
    (hget : fl'.getD cls 0#64 = nxt) (hpcls : pools' cls = rest) (hnxt : nxt = listHeadPtr rest)
    (hfl : ∀ i, i ≠ cls → fl'.getD i 0#64 = fl.getD i 0#64)
    (hp : ∀ i, i ≠ cls → pools' i = pools i)
    (h : ((smallFreeList (8 * cls) nxt rest ⋆
      smallPoolsExcl cls fl pools rtNumClasses) ⋆ Q) m) :
    (smallPoolsAt fl' pools' rtNumClasses ⋆ Q) m := by
  subst hpcls hnxt
  rw [← hget] at h
  have hslot : ((smallPoolSlot cls (fl'.getD cls 0#64) (pools' cls) ⋆
      smallPoolsExcl cls fl' pools' rtNumClasses) ⋆ Q) m := by
    rw [smallPoolsExcl_update fl fl' pools pools' hfl hp]
    simpa only [smallPoolSlot, h2, ↓reduceIte] using h
  rwa [← smallPoolsAt_split rtNumClasses fl' pools' hlt] at hslot

public theorem smallPoolsAt_push_head {fl fl' : List (BitVec 64)}
    {pools pools' : Nat → List (BitVec 64)} {cls : Nat} {o oldHd : BitVec 64}
    {Q : Mem 64 → Prop} {m : Mem 64}
    (_hflLen : fl.length = rtNumClasses) (hlt : cls < rtNumClasses) (h2 : 2 ≤ cls)
    (hnz : o ≠ 0#64) (halign : o.toNat % 8 = 0)
    (hgetOld : fl.getD cls 0#64 = oldHd) (hgetNew : fl'.getD cls 0#64 = o)
    (hpcls : pools' cls = o :: pools cls)
    (hfl : ∀ i, i ≠ cls → fl'.getD i 0#64 = fl.getD i 0#64)
    (hp : ∀ i, i ≠ cls → pools' i = pools i)
    (h : (((region o 8 ⋆ cell64 (o + 8#64) oldHd) ⋆ region (o + 16#64) (8 * cls - 16)) ⋆
      (smallPoolsAt fl pools rtNumClasses ⋆ Q)) m) :
    (smallPoolsAt fl' pools' rtNumClasses ⋆ Q) m := by
  rw [smallPoolsAt_split rtNumClasses fl pools hlt, hgetOld] at h
  have hhd : oldHd = listHeadPtr (pools cls) := by
    have h' : (smallPoolSlot cls oldHd (pools cls) ⋆
        (smallPoolsExcl cls fl pools rtNumClasses ⋆
          ((region o 8 ⋆ cell64 (o + 8#64) oldHd) ⋆ region (o + 16#64) (8 * cls - 16)) ⋆ Q)) m :=
      sep_cast h (by ac_rfl)
    exact (sep_pure_l.mp (sep_mono (P' := fun _ => oldHd = listHeadPtr (pools cls) ∧ True)
      (fun _ hslot => ⟨smallPoolSlot_hd_eq h2 hslot, trivial⟩) h')).1
  rw [hhd] at h
  have h1 : (((((region o 8 ⋆ cell64 (o + 8#64) (listHeadPtr (pools cls))) ⋆
      region (o + 16#64) (8 * cls - 16)) ⋆
      smallFreeList (8 * cls) (listHeadPtr (pools cls)) (pools cls)) ⋆
      smallPoolsExcl cls fl pools rtNumClasses) ⋆ Q) m := by
    have hslotEq : smallPoolSlot cls (listHeadPtr (pools cls)) (pools cls) =
        smallFreeList (8 * cls) (listHeadPtr (pools cls)) (pools cls) := by
      simp [smallPoolSlot, h2]
    have h' : ((((region o 8 ⋆ cell64 (o + 8#64) (listHeadPtr (pools cls))) ⋆
        region (o + 16#64) (8 * cls - 16)) ⋆
        smallPoolSlot cls (listHeadPtr (pools cls)) (pools cls) ⋆
        smallPoolsExcl cls fl pools rtNumClasses) ⋆ Q) m :=
      sep_cast h (by ac_rfl)
    rw [hslotEq] at h'
    exact sep_cast h' (by ac_rfl)
  have hslot' : ((smallPoolSlot cls o (o :: pools cls) ⋆
      smallPoolsExcl cls fl pools rtNumClasses) ⋆ Q) m := by
    refine sep_mono (fun _ hx => sep_mono (fun _ hy => ?_) hx) h1
    simp only [smallPoolSlot, h2, ↓reduceIte]
    exact ⟨rfl, hnz, halign, hy⟩
  rw [← hpcls, ← hgetNew, ← smallPoolsExcl_update fl fl' pools pools' hfl hp] at hslot'
  rwa [← smallPoolsAt_split rtNumClasses fl' pools' hlt] at hslot'

/-! ## 3. BitVec, Header, Worklist & 4-Way Tag Dispatch Helpers -/

public theorem hdr_rc {o : LcnfObj} (hwf : o.Wf) :
    o.header &&& 4294967295#64 = BitVec.ofNat 64 o.rc.toNat :=
  LcnfObj.header_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1

public theorem hdr_clear_rc {o : LcnfObj} (hwf : o.Wf) :
    o.header &&& 18446744069414584320#64 = (o.withRc 0#32).header :=
  LcnfObj.header_clear_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1

public theorem hdr_tag {o : LcnfObj} (hwf : o.Wf) :
    o.header >>> 56 = BitVec.ofNat 64 o.tag :=
  LcnfObj.header_tag o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1

public theorem hdr_tag_toNat {o : LcnfObj} (hwf : o.Wf) :
    (o.header >>> 56).toNat = o.tag := by
  rw [hdr_tag hwf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hwf.2.2.2.2.2.1; omega)]

public theorem hdr_other {o : LcnfObj} (hwf : o.Wf) :
    o.header >>> 48 &&& 255#64 = BitVec.ofNat 64 o.other :=
  LcnfObj.header_other o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1

public theorem sext_56 : BitVec.signExtend 64 56#32 = 56#64 := rfl
public theorem sext_48 : BitVec.signExtend 64 48#32 = 48#64 := rfl
public theorem sext_16 : BitVec.signExtend 64 16#32 = 16#64 := rfl

public theorem hm_heap_left {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h
  exact h

public theorem hm_heap_unleft {A B C : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h
  exact h

public theorem bv64_ugt_zero_iff (n : Nat) (_hn : n < 2 ^ 64) :
    BitVec.ult 0#64 (BitVec.ofNat 64 n) = true ↔ 0 < n := by
  simp [BitVec.ult]

public theorem bv64_ult_iff (a b : Nat) (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp [BitVec.ult]

public theorem bv64_sub1_mul8 {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64) * 8#64 = BitVec.ofNat 64 (8 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (2 ^ 64 - 1 + n % 2 ^ 64) % 2 ^ 64 = n - 1 := by
    rw [Nat.mod_eq_of_lt hlt]; omega
  rw [h1, show (8#64 : BitVec 64).toNat = 8 by rfl]
  simp only [BitVec.toNat_ofNat, Nat.mul_comm]

public theorem bv64_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_mod]

public theorem bv64_ofNat_sub1 {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, show (1 : Nat) % 2 ^ 64 = 1 by decide,
    show 2 ^ 64 - 1 + n = 2 ^ 64 + (n - 1) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

public theorem nodup_take_last {α : Type _} {xs : List α} (hne : xs ≠ []) :
    xs.take (xs.length - 1) ++
      [xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) (by decide))] = xs := by
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have := List.take_append_drop (xs.length - 1) xs
  have hdrop : xs.drop (xs.length - 1) =
      [xs[xs.length - 1]'(Nat.sub_lt hpos (by decide))] := by
    rw [List.drop_eq_getElem_cons (Nat.sub_lt hpos (by decide)),
      List.drop_of_length_le (by omega)]
  rwa [hdrop] at this

public theorem mem_not_in_take_last {α : Type _} {xs : List α} (hne : xs ≠ [])
    (hnodup : xs.Nodup) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) (by decide)) ∉
      xs.take (xs.length - 1) := by
  have hsplit := nodup_take_last hne
  rw [← hsplit, List.nodup_append] at hnodup
  exact fun hm => hnodup.2.2 _ hm _ (by simp) rfl

public theorem workBuf_take_set {α : Type _} (wb : List α) {k : Nat} (hk : k < wb.length)
    (v : α) (xs : List α) (hpre : wb.take k = xs) : (wb.set k v).take (k + 1) = xs ++ [v] := by
  rw [list_take_set_append wb hk v, hpre]

public theorem rc32_toNat_eq_zero_iff (rc : BitVec 32) : rc.toNat = 0 ↔ rc = 0#32 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => h ▸ rfl⟩

public theorem rc32_toNat_eq_one_iff (rc : BitVec 32) : rc.toNat = 1 ↔ rc = 1#32 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => h ▸ rfl⟩

public theorem rc32_bv64_iff (rc : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    BitVec.ofNat 64 rc.toNat = BitVec.ofNat 64 k ↔ rc = BitVec.ofNat 32 k := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have hlt : rc.toNat < 2 ^ 64 := Nat.lt_trans rc.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact h1
  · intro h; subst h; simp [BitVec.toNat_ofNat]

public theorem bv64_ofNat_eq_zero_iff {rc : BitVec 32} :
    BitVec.ofNat 64 rc.toNat = 0#64 ↔ rc = 0#32 := rc32_bv64_iff rc 0 (by decide)

public theorem bv64_ofNat_eq_one_iff {rc : BitVec 32} :
    BitVec.ofNat 64 rc.toNat = 1#64 ↔ rc = 1#32 := rc32_bv64_iff rc 1 (by decide)

public theorem workCap_ne_zero_of_lt {st : RtC0State} {i n : Nat}
    (hi : i < n) (hCap : n ≤ st.workCap) (hc : st.hdr.s_work_cap.toNat = 0) : False :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) hCap) hc

public theorem work_overflow_absurd {len cap : Nat} {sCap sCap' : BitVec 64}
    (hlt : len < cap) (h64 : len < 2 ^ 64) (hCap : cap = sCap.toNat)
    (hEq : sCap' = sCap) (hc : BitVec.ofNat 64 len = sCap') : False := by
  have htoNat := congrArg BitVec.toNat hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, hEq, ← hCap] at htoNat
  omega

public theorem nodup_append_singleton {α : Type _} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hx : x ∉ xs) : (xs ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hnd, by simp, fun _ _ _ hb heq => by
    simp at hb; subst heq hb; exact hx ‹_›⟩

public theorem workBuf_init_take1 (wb : List (BitVec 64)) (h0 : 0 < wb.length)
    (a : BitVec 64) : (wb.set 0 a).take 1 = [a] := by
  simpa using workBuf_take_set wb h0 a [] (by simp)

public theorem workBuf_pop_eq (wb : List (BitVec 64)) (wl : List (BitVec 64)) {i : Nat}
    (htake : wb.take wl.length = wl) (hle : wl.length ≤ wb.length) (hi : i < wl.length) :
    wb[i]'(Nat.lt_of_lt_of_le hi hle) = wl[i] := by
  have hlt : i < (wb.take wl.length).length := by rw [List.length_take]; omega
  rw [← List.getElem_take (h := hlt)]
  simp [htake]

public theorem mem_append_singleton_ite {α : Type _} [DecidableEq α] {c : α} {xs : List α}
    (hc : c ∉ xs) (a : α) :
    (if a ∈ xs ++ [c] then 1 else 0) = (if a ∈ xs then 1 else 0) + if a = c then 1 else 0 := by
  by_cases hac : a = c
  · subst hac; simp [hc]
  · by_cases ha : a ∈ xs <;> simp [ha, hac]

public theorem count_drop_succ {α : Type _} [DecidableEq α]
    (a : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    List.count a (xs.drop i) =
      (if a = xs[i] then 1 else 0) + List.count a (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.count_cons, Nat.add_comm]
  by_cases ha : a = xs[i]
  · simp [ha]
  · simp [ha, Ne.symm ha]

public theorem count_take_succ {α : Type _} [DecidableEq α]
    (a : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    List.count a (xs.take (i + 1)) =
      List.count a (xs.take i) + (if a = xs[i] then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]
  by_cases ha : a = xs[i]
  · simp [ha]
  · simp [ha, Ne.symm ha]

/-- Shared 4-way tag-to-`(childCount, childByteOffset)` C0 dispatch block used in both
`lcnf_mark_persistent_body` and `lcnf_dec_ref_cold_body`. -/
public theorem tag_dispatch_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {objs : List LcnfObj} {F : Mem 64 → Prop}
    {idx : Nat} (hidx : idx < objs.length) (hwf : objs[idx].Wf)
    (hm : (lcnfHeap objs ⋆ F) m) (J : Cont [i64, i64])
    (hJ : J (BitVec.ofNat 64 objs[idx].childFields.length, objFieldsOff objs[idx], ()) m) :
    wp Γ Q X (Expr.let_ (Op.mk (.cmp .eq i64)
      (Arg.var (objs[idx].header >>> BitVec.signExtend 64 56#32), Arg.imm 245, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (Op.mk (.add i64) (Arg.var objs[idx].addr, Arg.imm 16, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 16, ())) fun p =>
              Expr.let_ (Op.mk (.lshr i64) (Arg.var ld, Arg.var p.fst, ())) fun p =>
                Expr.let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 65535, ())) fun p =>
                  Expr.jump J (Arg.var p.fst, Arg.imm 24, ()))
        (Expr.group (sig := [[i64, i64]])
          (fun _Js_1 => Blocks.cons
            (fun p => Expr.jump J (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
          fun Js => Expr.let_ (Op.mk (.cmp .eq i64)
            (Arg.var (objs[idx].header >>> BitVec.signExtend 64 56#32), Arg.imm 246, ())) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ (Op.mk (.add i64) (Arg.var objs[idx].addr, Arg.imm 8, ())) fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.jump Js.fst (Arg.var ld, Arg.imm 24, ()))
              (Expr.group (sig := [[i64, i64]]) (fun _Js_1 =>
                Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
                  Blocks.nil)
                fun Js => Expr.let_ (Op.mk (.cmp .ule i64)
                  (Arg.var (objs[idx].header >>> BitVec.signExtend 64 56#32), Arg.imm 244, ()))
                  fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 48, ())) fun p =>
                      Expr.let_ (Op.mk (.lshr i64) (Arg.var objs[idx].header, Arg.var p.fst, ()))
                        fun p =>
                        Expr.let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 255, ())) fun p =>
                          Expr.jump Js.fst (Arg.var p.fst, Arg.imm 8, ()))
                    (Expr.jump Js.fst (Arg.imm 0, Arg.imm 8, ()))))) m := by
  have htagN : (objs[idx].header >>> 56).toNat = objs[idx].tag := hdr_tag_toNat hwf
  have htagLt : objs[idx].tag < 256 := hwf.2.2.2.2.2.1
  c0_hstep
  by_cases hClo : objs[idx].tag = closureTag
  · refine wp_jnz_true (bv64_tag_eq _ (by decide) (htagN.trans hClo)) ?_
    c0_hsteps_nogrp
    refine wp_load_of (v := objs[idx].cloMeta) (lcnfHeap_load_cloMeta hidx hClo hm) ?_
    c0_hsteps!
    have hwfClo := hwf.2.2.2.2.2.2.2.2.2
    simp only [hClo, ↓reduceIte] at hwfClo
    have hnf : (objs[idx].cloMeta >>> 16#64 &&& 65535#64) =
        BitVec.ofNat 64 objs[idx].childFields.length := by
      rw [show objs[idx].childFields = objs[idx].fields by simp [LcnfObj.childFields, hClo],
        LcnfObj.cloMeta]
      exact cloMetaWord_nfix _ _ hwfClo.1 hwfClo.2.1
    rw [show objFieldsOff objs[idx] = 24#64 by simp [objFieldsOff, hClo]] at hJ
    erw [hnf]
    exact hJ
  · refine wp_jnz_false (bv64_tag_ne _ (by decide) (fun h => hClo (htagN.symm.trans h))) ?_
    refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p m' => p.1 = BitVec.ofNat 64 objs[idx].childFields.length ∧
        p.2 = objFieldsOff objs[idx] ∧ m' = m)
      (fun _ _ m' ⟨h1, h2, hm'⟩ => by c0_hsteps!; rw [h1, h2, hm']; exact hJ) (fun K hK => ?_)
    c0_hstep
    by_cases hArr : objs[idx].tag = arrayTag
    · refine wp_jnz_true (bv64_tag_eq _ (by decide) (htagN.trans hArr)) ?_
      c0_hsteps_nogrp
      refine wp_load_of (v := BitVec.ofNat 64 objs[idx].fields.length)
        (lcnfHeap_load_arrSize hidx hArr hm) ?_
      c0_hsteps!
      exact hK (BitVec.ofNat 64 objs[idx].fields.length, 24#64) m
        ⟨by simp [LcnfObj.childFields, hArr], by simp [objFieldsOff, hArr], rfl⟩
    · refine wp_jnz_false (bv64_tag_ne _ (by decide) (fun h => hArr (htagN.symm.trans h))) ?_
      refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m' => p.1 = BitVec.ofNat 64 objs[idx].childFields.length ∧
          p.2 = objFieldsOff objs[idx] ∧ m' = m)
        (fun _ _ m' hp => by c0_hsteps!; exact hK _ m' hp) (fun K2 hK2 => ?_)
      c0_hstep
      have hTagVal : objs[idx].header >>> BitVec.signExtend 64 56#32 =
          BitVec.ofNat 64 objs[idx].tag := by
        rw [sext_56]; exact hdr_tag hwf
      by_cases hCtor : objs[idx].tag ≤ 244
      · refine wp_jnz_true (by rw [hTagVal]; simp [BitVec.ule]; omega) ?_
        c0_hsteps!
        have hwfC := hwf.2.2.2.2.2.2.2.2.2
        have hs1 : objs[idx].tag ≠ sarrayTag := by simp [sarrayTag]; omega
        have hs2 : objs[idx].tag ≠ stringTag := by simp [stringTag]; omega
        have hs3 : objs[idx].tag ≠ mpzTag := by simp [mpzTag]; omega
        simp only [hClo, hArr, hs1, hs2, hs3, ↓reduceIte] at hwfC
        have hoth : objs[idx].header >>> BitVec.signExtend 64 48#32 &&& 255#64 =
            BitVec.ofNat 64 objs[idx].childFields.length := by
          rw [sext_48]; erw [hdr_other hwf]
          rw [show objs[idx].childFields = objs[idx].fields by simp [LcnfObj.childFields, hCtor],
            hwfC.2.1]
        exact hK2 (_, 8#64) m ⟨hoth, by simp [objFieldsOff, hClo, hArr], rfl⟩
      · refine wp_jnz_false (by rw [hTagVal]; simp [BitVec.ule]; omega) ?_
        c0_hsteps!
        exact hK2 (0#64, 8#64) m ⟨by simp [LcnfObj.childFields, hCtor, hClo, hArr],
          by simp [objFieldsOff, hClo, hArr], rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
