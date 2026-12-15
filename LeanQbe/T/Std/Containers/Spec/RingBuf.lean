/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Containers.Spec.ExecCommon
public import LeanQbe.T.Std.Containers.Src.RingBuf
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `C0RingBuf` Specification & Pure Deque Model (`Std/Containers/Spec/RingBuf.lean`)

Provides:
- `C0RingBuf` (`32` B) `c0_header_record_bytes!` view (`C0RingBuf.At`, `toBytes`, `fromBytes`)
- Pure logical queue/deque rotation model
  `ringView slots head len = (slots.drop head ++ slots.take head).take len`
- Division-free physical index map `ringPhysIdx cap head idx`
- Exact algebraic lemmas proving all 6 deque operations (`push_back`, `pop_front`, `peek_front`,
  `peek_at`, `push_front`, `pop_back`) implement pure `List (BitVec 64)` deque operations
- Bytecode reference model `execRingModel`
- Canonical `SpecEntry` list `specs`, `XFree` witnesses, and lookup helpers.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Std.Containers.Spec.RingBuf

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Std.Containers.Spec.ExecCommon
open LeanQbe.T.Std.Containers.Src.RingBuf

public section

/-! ## 1. Record-Bytes View (`C0RingBuf`, 32 B) -/

c0_header_record_bytes! [C0RingBuf] "c0_std_ringbuf.h"

/-! ## 2. Logical Rotation Model & Physical Indexing -/

/-- Full rotated buffer of `slots` starting at `head`. -/
@[expose] def ringRot (slots : List (BitVec 64)) (head : Nat) : List (BitVec 64) :=
  slots.drop head ++ slots.take head

/-- Abstract logical deque sequence of length `len` from `slots` at `head`. -/
@[expose] def ringView (slots : List (BitVec 64)) (head len : Nat) : List (BitVec 64) :=
  (ringRot slots head).take len

/-- Division-free modular index `(head + idx) mod cap` when `head < cap` and `idx < cap`. -/
@[expose] def ringPhysIdx (cap head idx : Nat) : Nat :=
  if idx < cap - head then head + idx else idx - (cap - head)

/-- Predecessor index `(head - 1) mod cap` when `head < cap` and `0 < cap`. -/
@[expose] def ringPrevHead (cap head : Nat) : Nat :=
  if head = 0 then cap - 1 else head - 1

/-- Successor index `(head + 1) mod cap` when `head < cap`. -/
@[expose] def ringNextHead (cap head : Nat) : Nat :=
  if head + 1 < cap then head + 1 else 0

/-- Structural invariant on backing slots, capacity, head, and length. -/
@[expose] def RingBuf.Wf (cap head len : Nat) (slots : List (BitVec 64)) : Prop :=
  cap < 2 ^ 61 ∧
  slots.length = cap ∧
  len ≤ cap ∧
  (if cap = 0 then head = 0 else head < cap)

/-- Spatial ownership of a `C0RingBuf` header + 64-bit backing slot array modeling deque `q`. -/
@[expose] def RingBuf.At (pR pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (head : Nat) (slots : List (BitVec 64)),
      RingBuf.Wf cap head q.length slots ∧
      q = ringView slots head q.length ∧
      (bytes pR ({ data := pData
                 , cap := BitVec.ofNat 64 cap
                 , head := BitVec.ofNat 64 head
                 , len := BitVec.ofNat 64 q.length } : C0RingBuf).toBytes ⋆
        array (t := i64) pData slots) m

/-! ## 3. Pure Rotation & Deque Correctness Lemmas -/

private theorem list_getElem_of_eq {α : Type _} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

theorem ringRot_length (slots : List (BitVec 64)) (head : Nat) :
    (ringRot slots head).length = slots.length := by
  unfold ringRot
  rw [List.length_append, List.length_drop, List.length_take]
  by_cases h : head ≤ slots.length
  · rw [Nat.min_eq_left h, Nat.sub_add_cancel h]
  · have hlt := Nat.lt_of_not_ge h
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.zero_add, Nat.min_eq_right (Nat.le_of_lt hlt)]

theorem ringView_length (slots : List (BitVec 64)) (head len : Nat) (hle : len ≤ slots.length) :
    (ringView slots head len).length = len := by
  unfold ringView
  rw [List.length_take, ringRot_length, Nat.min_eq_left hle]

private theorem ringPhysIdx_eq_mod {cap head idx : Nat} (hhead : head < cap) (hidx : idx < cap) :
    ringPhysIdx cap head idx = (head + idx) % cap := by
  unfold ringPhysIdx
  by_cases h : idx < cap - head
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (Nat.add_lt_of_lt_sub' h)]
  · have hle_sub : cap - head ≤ idx := Nat.le_of_not_lt h
    have hge : cap ≤ head + idx := by
      have h1 := Nat.add_le_add_left hle_sub head
      rwa [Nat.add_sub_of_le (Nat.le_of_lt hhead)] at h1
    have hsub : idx - (cap - head) = head + idx - cap := by
      have h1 : idx - (cap - head) + cap = head + idx :=
        calc idx - (cap - head) + cap
            = idx - (cap - head) + ((cap - head) + head) :=
                congrArg _ (Nat.sub_add_cancel (Nat.le_of_lt hhead)).symm
          _ = idx - (cap - head) + (cap - head) + head := (Nat.add_assoc ..).symm
          _ = idx + head := congrArg (· + head) (Nat.sub_add_cancel hle_sub)
          _ = head + idx := Nat.add_comm ..
      exact (Nat.sub_eq_of_eq_add h1.symm).symm
    rw [ite_eq_right h, hsub, Nat.mod_eq_sub_mod hge,
      Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add hhead hidx))]

private theorem ringNextHead_eq_mod {cap head : Nat} (hhead : head < cap) :
    ringNextHead cap head = (head + 1) % cap := by
  unfold ringNextHead
  by_cases h : head + 1 < cap
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
  · have heq : head + 1 = cap := Nat.le_antisymm hhead (Nat.le_of_not_lt h)
    rw [ite_eq_right h, heq, Nat.mod_self]

private theorem ringPrevHead_eq_mod {cap head : Nat} (hhead : head < cap) :
    ringPrevHead cap head = (head + (cap - 1)) % cap := by
  have hpos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hhead
  unfold ringPrevHead
  by_cases h : head = 0
  · rw [ite_eq_left h, h, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one)]
  · have h1 : 1 ≤ head := Nat.pos_of_ne_zero h
    have heq : head + (cap - 1) = (head - 1) + cap := by
      rw [← Nat.add_sub_assoc hpos, Nat.sub_add_comm h1]
    rw [ite_eq_right h, heq, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le head 1) hhead)]

theorem ringPhysIdx_lt {cap head idx : Nat} (hhead : head < cap) (hidx : idx < cap) :
    ringPhysIdx cap head idx < cap := by
  rw [ringPhysIdx_eq_mod hhead hidx]
  exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hhead)

theorem ringPhysIdx_inj {cap head i j : Nat} (hhead : head < cap) (hi : i < cap) (hj : j < cap)
    (heq : ringPhysIdx cap head i = ringPhysIdx cap head j) : i = j := by
  have hpos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hhead
  rw [ringPhysIdx_eq_mod hhead hi, ringPhysIdx_eq_mod hhead hj] at heq
  have hsub : (head + i + (cap - head)) % cap = (head + j + (cap - head)) % cap := by
    rw [Nat.add_mod (head + i), heq, ← Nat.add_mod]
  have hsimp : ∀ k, k < cap → (head + k + (cap - head)) % cap = k := fun k hk => by
    have : head + k + (cap - head) = k + cap := by
      rw [Nat.add_comm head k, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hhead)]
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  rw [hsimp i hi, hsimp j hj] at hsub
  exact hsub

theorem ringRot_getElem {slots : List (BitVec 64)} {head idx : Nat}
    (hhead : head < slots.length) (hidx : idx < slots.length) :
    (ringRot slots head)[idx]'(ringRot_length slots head ▸ hidx) =
      slots[ringPhysIdx slots.length head idx]'(ringPhysIdx_lt hhead hidx) := by
  by_cases hlt : idx < slots.length - head
  · have hlenD : idx < (slots.drop head).length := List.length_drop.symm ▸ hlt
    simp only [ringRot, List.getElem_append_left hlenD, List.getElem_drop]
    exact list_getElem_of_eq slots _ _ (by unfold ringPhysIdx; rw [ite_eq_left hlt])
  · have hlenD : (slots.drop head).length ≤ idx := List.length_drop.symm ▸ Nat.le_of_not_lt hlt
    simp only [ringRot, List.getElem_append_right hlenD, List.length_drop, List.getElem_take]
    exact list_getElem_of_eq slots _ _ (by unfold ringPhysIdx; rw [ite_eq_right hlt])

theorem ringRot_set {slots : List (BitVec 64)} {head idx : Nat} (val : BitVec 64)
    (hhead : head < slots.length) (hidx : idx < slots.length) :
    ringRot (slots.set (ringPhysIdx slots.length head idx) val) head =
      (ringRot slots head).set idx val := by
  have hphys : ringPhysIdx slots.length head idx < slots.length := ringPhysIdx_lt hhead hidx
  apply List.ext_getElem
  · rw [ringRot_length, List.length_set, List.length_set, ringRot_length]
  · intro i hi1 hi2
    have hi_len : i < slots.length := by rwa [ringRot_length, List.length_set] at hi1
    let slots' := slots.set (ringPhysIdx slots.length head idx) val
    have hlen' : slots'.length = slots.length := List.length_set ..
    have hhead' : head < slots'.length := hlen'.symm ▸ hhead
    have hi' : i < slots'.length := hlen'.symm ▸ hi_len
    rw [ringRot_getElem hhead' hi']
    by_cases heqi : i = idx
    · subst heqi
      rw [list_getElem_of_eq slots' _ (hlen'.symm ▸ hphys) (congrArg (ringPhysIdx · head i) hlen'),
        List.getElem_set_self, List.getElem_set_self]
    · have hne_phys : ringPhysIdx slots.length head i ≠ ringPhysIdx slots.length head idx :=
        fun h => heqi (ringPhysIdx_inj hhead hi_len hidx h)
      rw [list_getElem_of_eq slots' _ (hlen'.symm ▸ ringPhysIdx_lt hhead hi_len)
            (congrArg (ringPhysIdx · head i) hlen'),
        List.getElem_set_ne hne_phys.symm, List.getElem_set_ne (Ne.symm heqi),
        ringRot_getElem hhead hi_len]

theorem ringView_push_back {slots : List (BitVec 64)} {head len : Nat} (val : BitVec 64)
    (hhead : head < slots.length) (hlen : len < slots.length) :
    ringView (slots.set (ringPhysIdx slots.length head len) val) head (len + 1) =
      ringView slots head len ++ [val] := by
  unfold ringView
  rw [ringRot_set val hhead hlen]
  have hrotLen : (ringRot slots head).length = slots.length := ringRot_length slots head
  have hle_len : len ≤ (ringRot slots head).length := hrotLen.symm ▸ Nat.le_of_lt hlen
  have hle_succ : len + 1 ≤ (ringRot slots head).length := hrotLen.symm ▸ hlen
  apply List.ext_getElem
  · rw [List.length_take, List.length_set, Nat.min_eq_left hle_succ,
      List.length_append, List.length_take, Nat.min_eq_left hle_len, List.length_singleton]
  · intro i hi1 hi2
    have hi_lt : i < len + 1 := by
      rwa [List.length_take, List.length_set, Nat.min_eq_left hle_succ] at hi1
    rw [List.getElem_take]
    by_cases heq : i = len
    · subst heq
      rw [List.getElem_set_self]
      have hgeT : ((ringRot slots head).take i).length ≤ i := by
        rw [List.length_take, Nat.min_eq_left hle_len]; exact Nat.le_refl _
      rw [List.getElem_append_right hgeT]
      simp only [List.length_take, Nat.min_eq_left hle_len, Nat.sub_self, List.getElem_singleton]
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have hilt : i < len := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi_lt) heq
      have hltT : i < ((ringRot slots head).take len).length := by
        rw [List.length_take, Nat.min_eq_left hle_len]; exact hilt
      rw [List.getElem_append_left hltT, List.getElem_take]

theorem ringRot_nextHead {slots : List (BitVec 64)} {head : Nat}
    (hhead : head < slots.length) :
    ringRot slots (ringNextHead slots.length head) =
      (ringRot slots head).drop 1 ++ [slots[head]'hhead] := by
  have hpos : 0 < slots.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hhead
  have hnh_mod := ringNextHead_eq_mod hhead
  have hnh : ringNextHead slots.length head < slots.length := hnh_mod.symm ▸ Nat.mod_lt _ hpos
  apply List.ext_getElem
  · rw [ringRot_length, List.length_append, List.length_drop, ringRot_length,
      List.length_singleton, Nat.sub_add_cancel hpos]
  · intro i hi1 hi2
    have hi_len : i < slots.length := by rwa [ringRot_length] at hi1
    rw [ringRot_getElem hnh hi_len]
    by_cases hlast : i = slots.length - 1
    · subst hlast
      have hgeD : ((ringRot slots head).drop 1).length ≤ slots.length - 1 := by
        rw [List.length_drop, ringRot_length]; exact Nat.le_refl _
      simp only [List.getElem_append_right hgeD, List.length_drop, ringRot_length,
        Nat.sub_self, List.getElem_singleton]
      have hidx0 : ringPhysIdx slots.length (ringNextHead slots.length head) (slots.length - 1) =
          head := by
        rw [ringPhysIdx_eq_mod hnh hi_len, hnh_mod, Nat.mod_add_mod, Nat.add_assoc,
          Nat.add_comm 1, Nat.sub_add_cancel hpos, Nat.add_mod_right, Nat.mod_eq_of_lt hhead]
      exact list_getElem_of_eq slots _ hhead hidx0
    · have hlt_sub : i < slots.length - 1 :=
        Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi_len) hlast
      have hltD : i < ((ringRot slots head).drop 1).length := by
        rw [List.length_drop, ringRot_length]; exact hlt_sub
      have hi1_lt : 1 + i < slots.length := Nat.add_comm i 1 ▸ Nat.add_lt_of_lt_sub hlt_sub
      rw [List.getElem_append_left hltD, List.getElem_drop, ringRot_getElem hhead hi1_lt]
      refine list_getElem_of_eq slots _ _ ?_
      rw [ringPhysIdx_eq_mod hnh hi_len, ringPhysIdx_eq_mod hhead hi1_lt, hnh_mod,
        Nat.mod_add_mod, Nat.add_assoc]

theorem ringView_pop_front {slots : List (BitVec 64)} {head len : Nat}
    (hhead : head < slots.length) (hpos : 0 < len) (hlen : len ≤ slots.length) :
    ringView slots (ringNextHead slots.length head) (len - 1) =
      (ringView slots head len).drop 1 ∧
      slots[head]'hhead = (ringView slots head len)[0]'(Nat.lt_of_lt_of_eq hpos
        (ringView_length slots head len hlen).symm) := by
  have h1 : (ringView slots head len).drop 1 = ((ringRot slots head).drop 1).take (len - 1) := by
    unfold ringView; rw [List.drop_take]
  have h2 : ringView slots (ringNextHead slots.length head) (len - 1) =
      ((ringRot slots head).drop 1).take (len - 1) := by
    unfold ringView
    rw [ringRot_nextHead hhead, List.take_append_of_le_length (by
      rw [List.length_drop, ringRot_length]; exact Nat.sub_le_sub_right hlen 1)]
  have hhd : slots[head]'hhead =
      (ringView slots head len)[0]'(Nat.lt_of_lt_of_eq hpos
        (ringView_length slots head len hlen).symm) := by
    simp only [ringView, List.getElem_take]
    rw [ringRot_getElem hhead (Nat.lt_of_lt_of_le hpos hlen)]
    exact list_getElem_of_eq slots _ _ (by
      rw [ringPhysIdx_eq_mod hhead (Nat.lt_of_lt_of_le hpos hlen), Nat.add_zero,
        Nat.mod_eq_of_lt hhead])
  exact ⟨h2.trans h1.symm, hhd⟩

theorem ringView_peek_at {slots : List (BitVec 64)} {head len idx : Nat}
    (hhead : head < slots.length) (hidx : idx < len) (hlen : len ≤ slots.length) :
    slots[ringPhysIdx slots.length head idx]'(ringPhysIdx_lt hhead (Nat.lt_of_lt_of_le hidx hlen)) =
      (ringView slots head len)[idx]'(Nat.lt_of_lt_of_eq hidx
        (ringView_length slots head len hlen).symm) := by
  simp only [ringView, List.getElem_take]
  rw [ringRot_getElem hhead (Nat.lt_of_lt_of_le hidx hlen)]

theorem ringView_push_front {slots : List (BitVec 64)} {head len : Nat} (val : BitVec 64)
    (hhead : head < slots.length) (hlen : len < slots.length) :
    ringView (slots.set (ringPrevHead slots.length head) val)
        (ringPrevHead slots.length head) (len + 1) =
      val :: ringView slots head len := by
  have hpos : 0 < slots.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hhead
  let nh := ringPrevHead slots.length head
  have hnh_mod : nh = (head + (slots.length - 1)) % slots.length := ringPrevHead_eq_mod hhead
  have hnh : nh < slots.length := hnh_mod.symm ▸ Nat.mod_lt _ hpos
  let slots' := slots.set nh val
  have hlen' : slots'.length = slots.length := List.length_set ..
  have hhead' : nh < slots'.length := hlen'.symm ▸ hnh
  have hvlen : (ringView slots' nh (len + 1)).length = len + 1 :=
    ringView_length slots' nh (len + 1) (hlen'.symm ▸ hlen)
  apply List.ext_getElem
  · rw [List.length_cons, hvlen, ringView_length slots head len (Nat.le_of_lt hlen)]
  · intro i hi1 hi2
    have hi_lt : i < len + 1 := hvlen ▸ hi1
    have hi_sl : i < slots.length := Nat.lt_of_lt_of_le hi_lt hlen
    simp only [ringView, List.getElem_take]
    rw [ringRot_getElem hhead' (hlen'.symm ▸ hi_sl)]
    cases i with
    | zero =>
      have hidx0 : ringPhysIdx slots'.length nh 0 = nh := by
        rw [hlen', ringPhysIdx_eq_mod hnh hpos, Nat.add_zero, Nat.mod_eq_of_lt hnh]
      rw [list_getElem_of_eq slots' _ hhead' hidx0, List.getElem_set_self, List.getElem_cons_zero]
    | succ i' =>
      have hi'_lt : i' < slots.length := Nat.lt_trans (Nat.lt_succ_self i') hi_sl
      simp only [List.getElem_cons_succ, List.getElem_take]
      rw [ringRot_getElem hhead hi'_lt]
      have hsame_idx : ringPhysIdx slots'.length nh (i' + 1) =
          ringPhysIdx slots.length head i' := by
        rw [hlen', ringPhysIdx_eq_mod hnh hi_sl, ringPhysIdx_eq_mod hhead hi'_lt, hnh_mod,
          Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm (slots.length - 1),
          Nat.add_assoc i' 1, Nat.add_comm 1 (slots.length - 1), Nat.sub_add_cancel hpos,
          ← Nat.add_assoc, Nat.add_mod_right]
      have hne : nh ≠ ringPhysIdx slots.length head i' := by
        intro heq
        have h0 : ringPhysIdx slots.length nh 0 = nh := by
          rw [ringPhysIdx_eq_mod hnh hpos, Nat.add_zero, Nat.mod_eq_of_lt hnh]
        have hinj := ringPhysIdx_inj hnh hpos hi_sl
          (h0.trans (heq.trans (hlen' ▸ hsame_idx).symm))
        exact Nat.zero_ne_add_one i' hinj
      rw [list_getElem_of_eq slots' _ (hlen'.symm ▸ ringPhysIdx_lt hhead hi'_lt) hsame_idx,
        List.getElem_set_ne hne]

theorem ringView_pop_back {slots : List (BitVec 64)} {head len : Nat}
    (hhead : head < slots.length) (hpos : 0 < len) (hlen : len ≤ slots.length) :
    ringView slots head (len - 1) = (ringView slots head len).dropLast ∧
      slots[ringPhysIdx slots.length head (len - 1)]'(ringPhysIdx_lt hhead
        (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) hlen)) =
        (ringView slots head len)[len - 1]'(Nat.lt_of_lt_of_eq
          (Nat.sub_lt hpos Nat.zero_lt_one) (ringView_length slots head len hlen).symm) := by
  have hqlen : (ringView slots head len).length = len := ringView_length slots head len hlen
  have hle1 : len - 1 ≤ slots.length := Nat.le_trans (Nat.sub_le len 1) hlen
  have hdropLast : ringView slots head (len - 1) = (ringView slots head len).dropLast := by
    apply List.ext_getElem
    · rw [ringView_length slots head (len - 1) hle1, List.length_dropLast, hqlen]
    · intro i hi1 hi2
      have hdl : i < (ringView slots head len).dropLast.length := hi2
      change (ringView slots head (len - 1))[i]'hi1 = ((ringView slots head len).dropLast)[i]'hdl
      rw [List.getElem_dropLast hdl]
      simp only [ringView, List.getElem_take]
  exact ⟨hdropLast, ringView_peek_at (idx := len - 1) hhead (Nat.sub_lt hpos Nat.zero_lt_one) hlen⟩

/-! ## 4. Bytecode Driver Reference Model (`execRingModel`) -/

export ExecCommon (bytesToU64At u64ToLeBytes decodeOpPairs)

/-- Single-step state transition of `c0_ring_exec` for capacity `cap = 64`. -/
@[expose] def ringExecStep (q : List (BitVec 64)) (cap : Nat) (code arg : BitVec 64) :
    List (BitVec 64) × BitVec 64 :=
  if code == 0#64 then
    if q.length < cap then (q ++ [arg], 1#64) else (q, 0#64)
  else if code == 1#64 then
    match q with | [] => ([], 0#64) | v :: rest => (rest, 1#64 ^^^ (v * 3#64))
  else if code == 2#64 then
    if q.length < cap then (arg :: q, 1#64) else (q, 0#64)
  else if code == 3#64 then
    match q.reverse with | [] => ([], 0#64) | v :: restRev => (restRev.reverse, 1#64 ^^^ (v * 5#64))
  else if code == 4#64 then
    match q with | [] => ([], 0#64) | v :: _ => (q, 1#64 ^^^ (v * 7#64))
  else if code == 5#64 then
    if h : arg.toNat < q.length then (q, 1#64 ^^^ (q[arg.toNat]'h * 11#64)) else (q, 0#64)
  else if code == 6#64 then ([], 1#64)
  else
    let e := if q.length == 0 then 1#64 else 0#64
    let fl := if q.length ≥ cap then 1#64 else 0#64
    (q, BitVec.ofNat 64 q.length ^^^ (e <<< 32) ^^^ (fl <<< 33))

/-- Complete reference loop model for `c0_ring_exec`. -/
@[expose] def execRingLoop :
    List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → List (BitVec 64) →
      BitVec 64 × List (BitVec 64)
  | [], _, acc, q => (acc, q)
  | p :: rest, oi, acc, q =>
    let r := ringExecStep q 64 p.1 p.2
    execRingLoop rest (oi + 1) (execAccStep acc r.2 oi) r.1

/-- Reference output `(acc, final_len)` for `c0_ring_exec`. -/
@[expose] def execRingModel (opsBytes : List UInt8) : BitVec 64 × BitVec 64 :=
  let r := execRingLoop (decodeOpPairs opsBytes) 0 0#64 []
  (r.1, BitVec.ofNat 64 r.2.length)

/-! ## 5. Weakest-Precondition Function Specifications -/

/-- `c0_ring_init(r, data, cap) -> ()`. -/
@[expose] def c0RingInitSpec : Spec [i64, i64, i64] [] := fun (pR, pData, cap, ()) m Q _ =>
  cap.toNat < 2 ^ 61 ∧
  ∃ (hdr0 : List UInt8) (initSlots : List (BitVec 64)) (R : Mem 64 → Prop),
    hdr0.length = C0RingBuf.sizeof ∧ initSlots.length = cap.toNat ∧
    (bytes pR hdr0 ⋆ array (t := i64) pData initSlots ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData [] cap.toNat ⋆ R) m' → Q () m'

/-- `c0_ring_clear(r) -> ()`. -/
@[expose] def c0RingClearSpec : Spec [i64] [] := fun (pR, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData [] cap ⋆ R) m' → Q () m'

/-- `c0_ring_len(r) -> len`. -/
@[expose] def c0RingLenSpec : Spec [i64] [i64] := fun (pR, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData q cap ⋆ R) m' → Q (BitVec.ofNat 64 q.length, ()) m'

/-- `c0_ring_cap(r) -> cap`. -/
@[expose] def c0RingCapSpec : Spec [i64] [i64] := fun (pR, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData q cap ⋆ R) m' → Q (BitVec.ofNat 64 cap, ()) m'

/-- `c0_ring_empty(r) -> 0|1`. -/
@[expose] def c0RingEmptySpec : Spec [i64] [i64] := fun (pR, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData q cap ⋆ R) m' →
      Q ((if q.length == 0 then 1#64 else 0#64), ()) m'

/-- `c0_ring_full(r) -> 0|1`. -/
@[expose] def c0RingFullSpec : Spec [i64] [i64] := fun (pR, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', (RingBuf.At pR pData q cap ⋆ R) m' →
      Q ((if cap ≤ q.length then 1#64 else 0#64), ()) m'

/-- `c0_ring_push_back(r, val) -> ok`. -/
@[expose] def c0RingPushBackSpec : Spec [i64, i64] [i64] := fun (pR, val, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', let ok := q.length < cap; let q' := if ok then q ++ [val] else q
      (RingBuf.At pR pData q' cap ⋆ R) m' → Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_ring_pop_front(r, out) -> ok`. -/
@[expose] def c0RingPopFrontSpec : Spec [i64, i64] [i64] := fun (pR, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', match q with
      | [] => (RingBuf.At pR pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
      | v :: rest => (RingBuf.At pR pData rest cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_ring_peek_front(r, out) -> ok`. -/
@[expose] def c0RingPeekFrontSpec : Spec [i64, i64] [i64] := fun (pR, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', match q with
      | [] => (RingBuf.At pR pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'
      | v :: _ => (RingBuf.At pR pData q cap ⋆ cell64 pOut v ⋆ R) m' → Q (1#64, ()) m'

/-- `c0_ring_peek_at(r, idx, out) -> ok`. -/
@[expose] def c0RingPeekAtSpec : Spec [i64, i64, i64] [i64] := fun (pR, idx, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', if h : idx.toNat < q.length then
        (RingBuf.At pR pData q cap ⋆ cell64 pOut (q[idx.toNat]'h) ⋆ R) m' → Q (1#64, ()) m'
      else (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'

/-- `c0_ring_push_front(r, val) -> ok`. -/
@[expose] def c0RingPushFrontSpec : Spec [i64, i64] [i64] := fun (pR, val, ()) m Q _ =>
  ∃ (pData : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ R) m ∧
    ∀ m', let ok := q.length < cap; let q' := if ok then val :: q else q
      (RingBuf.At pR pData q' cap ⋆ R) m' → Q ((if ok then 1#64 else 0#64), ()) m'

/-- `c0_ring_pop_back(r, out) -> ok`. -/
@[expose] def c0RingPopBackSpec : Spec [i64, i64] [i64] := fun (pR, pOut, ()) m Q _ =>
  ∃ (pData oldOut : BitVec 64) (q : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
    (RingBuf.At pR pData q cap ⋆ cell64 pOut oldOut ⋆ R) m ∧
    ∀ m', if h : 0 < q.length then
        (RingBuf.At pR pData q.dropLast cap ⋆
          cell64 pOut (q[q.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)) ⋆ R) m' → Q (1#64, ()) m'
      else (RingBuf.At pR pData [] cap ⋆ cell64 pOut oldOut ⋆ R) m' → Q (0#64, ()) m'

/-- `c0_ring_exec(ops, ops_len, work, work_cap) -> acc`. -/
@[expose] def c0RingExecSpec : Spec [i64, i64, i64, i64] [i64] :=
  c0ContainerExecSpec 568 execRingModel

/-- `c0_ring_fi6(ops, ops_len, work, work_cap, out, out_len) -> acc`. -/
@[expose] def c0RingFi6Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  c0ContainerFi6Spec 568 execRingModel

/-! ## 6. Specification Table & `XFree` Witnesses -/

@[expose] def e_c0_ring_init : SpecEntry :=
  { name := "c0_ring_init", as := [i64, i64, i64], rs := [], spec := c0RingInitSpec }
@[expose] def e_c0_ring_clear : SpecEntry :=
  { name := "c0_ring_clear", as := [i64], rs := [], spec := c0RingClearSpec }
@[expose] def e_c0_ring_len : SpecEntry :=
  { name := "c0_ring_len", as := [i64], rs := [i64], spec := c0RingLenSpec }
@[expose] def e_c0_ring_cap : SpecEntry :=
  { name := "c0_ring_cap", as := [i64], rs := [i64], spec := c0RingCapSpec }
@[expose] def e_c0_ring_empty : SpecEntry :=
  { name := "c0_ring_empty", as := [i64], rs := [i64], spec := c0RingEmptySpec }
@[expose] def e_c0_ring_full : SpecEntry :=
  { name := "c0_ring_full", as := [i64], rs := [i64], spec := c0RingFullSpec }
@[expose] def e_c0_ring_push_back : SpecEntry :=
  { name := "c0_ring_push_back", as := [i64, i64], rs := [i64], spec := c0RingPushBackSpec }
@[expose] def e_c0_ring_pop_front : SpecEntry :=
  { name := "c0_ring_pop_front", as := [i64, i64], rs := [i64], spec := c0RingPopFrontSpec }
@[expose] def e_c0_ring_peek_front : SpecEntry :=
  { name := "c0_ring_peek_front", as := [i64, i64], rs := [i64], spec := c0RingPeekFrontSpec }
@[expose] def e_c0_ring_peek_at : SpecEntry :=
  { name := "c0_ring_peek_at", as := [i64, i64, i64], rs := [i64], spec := c0RingPeekAtSpec }
@[expose] def e_c0_ring_push_front : SpecEntry :=
  { name := "c0_ring_push_front", as := [i64, i64], rs := [i64], spec := c0RingPushFrontSpec }
@[expose] def e_c0_ring_pop_back : SpecEntry :=
  { name := "c0_ring_pop_back", as := [i64, i64], rs := [i64], spec := c0RingPopBackSpec }
@[expose] def e_c0_ring_exec : SpecEntry :=
  { name := "c0_ring_exec", as := [i64, i64, i64, i64], rs := [i64], spec := c0RingExecSpec }
@[expose] def e_c0_ring_fi6 : SpecEntry :=
  { name := "c0_ring_fi6", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
    spec := c0RingFi6Spec }

/-- Canonical specification table aligned 1-to-1 with `c0RingBufMod.fns` (`14` functions). -/
@[expose] def specs : List SpecEntry :=
  [ e_c0_ring_init, e_c0_ring_clear, e_c0_ring_len, e_c0_ring_cap
  , e_c0_ring_empty, e_c0_ring_full, e_c0_ring_push_back, e_c0_ring_pop_front
  , e_c0_ring_peek_front, e_c0_ring_peek_at, e_c0_ring_push_front, e_c0_ring_pop_back
  , e_c0_ring_exec, e_c0_ring_fi6
  ]

theorem specs_sigs : specs.map SpecEntry.sig = c0RingBufMod.sigs := by decide
theorem specs_nodup : c0RingBufMod.namesNodup :=
  Module.namesNodup_of_checkNamesNodup (by decide)

theorem c0RingInitSpec_xfree : Spec.XFree c0RingInitSpec := fun _ _ _ _ _ h => h
theorem c0RingClearSpec_xfree : Spec.XFree c0RingClearSpec := fun _ _ _ _ _ h => h
theorem c0RingLenSpec_xfree : Spec.XFree c0RingLenSpec := fun _ _ _ _ _ h => h
theorem c0RingCapSpec_xfree : Spec.XFree c0RingCapSpec := fun _ _ _ _ _ h => h
theorem c0RingEmptySpec_xfree : Spec.XFree c0RingEmptySpec := fun _ _ _ _ _ h => h
theorem c0RingFullSpec_xfree : Spec.XFree c0RingFullSpec := fun _ _ _ _ _ h => h
theorem c0RingPushBackSpec_xfree : Spec.XFree c0RingPushBackSpec := fun _ _ _ _ _ h => h
theorem c0RingPopFrontSpec_xfree : Spec.XFree c0RingPopFrontSpec := fun _ _ _ _ _ h => h
theorem c0RingPeekFrontSpec_xfree : Spec.XFree c0RingPeekFrontSpec := fun _ _ _ _ _ h => h
theorem c0RingPeekAtSpec_xfree : Spec.XFree c0RingPeekAtSpec := fun _ _ _ _ _ h => h
theorem c0RingPushFrontSpec_xfree : Spec.XFree c0RingPushFrontSpec := fun _ _ _ _ _ h => h
theorem c0RingPopBackSpec_xfree : Spec.XFree c0RingPopBackSpec := fun _ _ _ _ _ h => h
theorem c0RingExecSpec_xfree : Spec.XFree c0RingExecSpec := fun _ _ _ _ _ h => h
theorem c0RingFi6Spec_xfree : Spec.XFree c0RingFi6Spec := fun _ _ _ _ _ h => h

theorem has_c0_ring_init {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_init" c0RingInitSpec :=
  h.has (e := e_c0_ring_init) (List.mem_of_getElem? (i := 0) rfl) c0RingInitSpec_xfree
theorem has_c0_ring_clear {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_clear" c0RingClearSpec :=
  h.has (e := e_c0_ring_clear) (List.mem_of_getElem? (i := 1) rfl) c0RingClearSpec_xfree
theorem has_c0_ring_len {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_len" c0RingLenSpec :=
  h.has (e := e_c0_ring_len) (List.mem_of_getElem? (i := 2) rfl) c0RingLenSpec_xfree
theorem has_c0_ring_cap {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_cap" c0RingCapSpec :=
  h.has (e := e_c0_ring_cap) (List.mem_of_getElem? (i := 3) rfl) c0RingCapSpec_xfree
theorem has_c0_ring_empty {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_empty" c0RingEmptySpec :=
  h.has (e := e_c0_ring_empty) (List.mem_of_getElem? (i := 4) rfl) c0RingEmptySpec_xfree
theorem has_c0_ring_full {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_full" c0RingFullSpec :=
  h.has (e := e_c0_ring_full) (List.mem_of_getElem? (i := 5) rfl) c0RingFullSpec_xfree
theorem has_c0_ring_push_back {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_push_back" c0RingPushBackSpec :=
  h.has (e := e_c0_ring_push_back) (List.mem_of_getElem? (i := 6) rfl) c0RingPushBackSpec_xfree
theorem has_c0_ring_pop_front {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_pop_front" c0RingPopFrontSpec :=
  h.has (e := e_c0_ring_pop_front) (List.mem_of_getElem? (i := 7) rfl) c0RingPopFrontSpec_xfree
theorem has_c0_ring_peek_front {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_peek_front" c0RingPeekFrontSpec :=
  h.has (e := e_c0_ring_peek_front) (List.mem_of_getElem? (i := 8) rfl) c0RingPeekFrontSpec_xfree
theorem has_c0_ring_peek_at {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_peek_at" c0RingPeekAtSpec :=
  h.has (e := e_c0_ring_peek_at) (List.mem_of_getElem? (i := 9) rfl) c0RingPeekAtSpec_xfree
theorem has_c0_ring_push_front {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_push_front" c0RingPushFrontSpec :=
  h.has (e := e_c0_ring_push_front) (List.mem_of_getElem? (i := 10) rfl) c0RingPushFrontSpec_xfree
theorem has_c0_ring_pop_back {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_ring_pop_back" c0RingPopBackSpec :=
  h.has (e := e_c0_ring_pop_back) (List.mem_of_getElem? (i := 11) rfl) c0RingPopBackSpec_xfree
theorem has_c0_ring_exec {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_exec" c0RingExecSpec :=
  h.has (e := e_c0_ring_exec) (List.mem_of_getElem? (i := 12) rfl) c0RingExecSpec_xfree
theorem has_c0_ring_fi6 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "c0_ring_fi6" c0RingFi6Spec :=
  h.has (e := e_c0_ring_fi6) (List.mem_of_getElem? (i := 13) rfl) c0RingFi6Spec_xfree

end

end LeanQbe.T.Std.Containers.Spec.RingBuf
