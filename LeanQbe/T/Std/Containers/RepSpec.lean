/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.Owned
public import LeanQbe.T.Std.Containers.GenVec
public import LeanQbe.T.Std.Containers.GenMap
public import LeanQbe.T.Std.Containers.Spec.Vec
public import LeanQbe.T.Std.Containers.Spec.HashMap
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Logic.MemLemmas

/-!
# Representation-Polymorphic Container Specification Adapters (`Std.Containers.RepSpec`)

Zero-meta, strictly additive `Rep` / `BytesRep` / `OwnedRep` adapters bridging `GenVec`, `GenMap`
(`FxMap`, `FxSet`, `UndoTrail`), and verified `Std.Containers.Spec.{Vec,HashMap}` without touching
`GenVec.lean`, `GenMap.lean`, or `Std/Containers/Proofs/*`:
* `VecStateBy` & `VecByWf`: lifts `GenVec.VecStateAt` from scalar `Ty` + dummy slack lists to
  arbitrary `Rep α` / `BytesRep α` + byte-region slack (`VecStateAt_to_VecStateBy`,
  `VecStateBy_to_VecStateAt`, struct slot open/close/pop/region laws, `c0VecAt_eq_arrayBy_u64`,
  and `c0VecOwnedRep`).
* `FxSlotView`, `FxMapSlotsWf`, `FxMapStateBy`, & `FxSetStateBy`: representation-polymorphic
  Robin-Hood open-addressing + backward-shift deletion specification (0 tombstones, early-stop
  miss soundness, hit soundness, empty-table initialization), plus `c0MapSlotBytesRep`,
  `mapSlotArray_eq_arrayBy`, `c0HashMapAt_eq_arrayBy`, and `c0HashMapOwnedRep`.
* `UndoTrailStateBy` & `UndoTrailWf`: representation-polymorphic LIFO undo-log + checkpoint stack
  bridging `GenMap.UndoTrail_<T>` over arbitrary `Rep α`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.RepSpec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers

/-! ## 1. Helper Proof Obligations for `@[expose]` RAII & Record Definitions -/

public section

theorem wf_moved_c0Vec (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64))
    (live : AllocMap) (hm : buf = 0#64 ∧ cap = 0 ∧ bufCap = 0 ∧ xs = []) :
    Spec.Vec.Vec.Wf buf cap bufCap xs live := by
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨Nat.le_refl 0, Nat.zero_le _, ?_⟩, fun hne => absurd rfl hne⟩
  simp

theorem drop_moved_c0Vec (live : AllocMap) (buf : BitVec 64) (h0 : buf = 0#64) :
    live = (if buf = 0#64 then live else live.erase buf) := by
  simp [h0]

theorem wf_moved_c0HashMap (tbl : BitVec 64) (len used cap bufCap : Nat)
    (slots : List Spec.HashMap.C0MapSlot) (mdl : Spec.HashMap.MapModel) (live : AllocMap)
    (hm : tbl = 0#64 ∧ len = 0 ∧ used = 0 ∧ cap = 0 ∧ bufCap = 0 ∧
      slots = [] ∧ mdl = Spec.HashMap.mapEmptyModel) :
    Spec.HashMap.HashMap.Wf tbl len used cap bufCap slots mdl live := by
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, fun hne => absurd rfl hne⟩
  simp [Spec.HashMap.HashMap.MemWf]

end

/-! ## 2. Core Exposed Container Predicates, Models, and `OwnedRep` Adapters -/

@[expose] public section

/-- Representation-polymorphic `GenVec` spatial state: owns 16-byte `Vec_<T>` header `hdrAt`,
active prefix `arrayBy R data xs`, and uninitialized trailing byte capacity up to `bufCap`. -/
def VecStateBy {α : Type} (R : Rep α)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec data : BitVec 64) (cap : BitVec 32) (bufCap : Nat)
    (xs : List α) : Mem 64 → Prop :=
  hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
    arrayBy R data xs ⋆
    region (data + BitVec.ofNat 64 (R.size * xs.length)) (bufCap - R.size * xs.length)

/-- Pure bounds and capacity invariant for `VecStateBy`. -/
def VecByWf {α : Type} (R : Rep α) (data : BitVec 64) (cap : BitVec 32) (bufCap : Nat)
    (xs : List α) : Prop :=
  xs.length ≤ cap.toNat ∧
    if data = 0#64 then cap = 0#32 ∧ bufCap = 0 ∧ xs = []
    else R.size * cap.toNat ≤ bufCap ∧ data.toNat + bufCap < 2 ^ 64

/-- Spatial header predicate for 24-byte `C0Vec` (`Std.Containers.Spec.Vec`). -/
def c0VecHdrAt (v buf : BitVec 64) (len cap : Nat) : Mem 64 → Prop :=
  bytes v
    ({ data := buf
       len := BitVec.ofNat 64 len
       cap := BitVec.ofNat 64 cap } : Spec.Vec.C0Vec).toBytes

/-- Logical model of an allocator-backed `C0Vec` instance for `OwnedRep`. -/
structure C0VecModel where
  buf    : BitVec 64
  cap    : Nat
  bufCap : Nat
  xs     : List (BitVec 64)

/-- `.memOnly` `OwnedRep C0VecModel AllocMap` bridging `Std.Containers.Spec.Vec` to `Rep.Owned`. -/
noncomputable def c0VecOwnedRep (h poolBase : BitVec 64) (poolCap : Nat) :
    OwnedRep C0VecModel AllocMap where
  rep := {
    size := Spec.Vec.vecHdrBytes
    align := 8
    abi := .memOnly
    atPtr := fun v st => Spec.Vec.Vec.At v st.buf st.cap st.bufCap st.xs
    argPred := fun vs st => Spec.Vec.Vec.At vs.1 st.buf st.cap st.bufCap st.xs
    size_pos := Nat.zero_lt_succ 23
    align_pos := Nat.zero_lt_succ 7
    align_dvd_size := ⟨3, rfl⟩
    memOnly_argPred := fun h _ _ => by cases h; rfl
  }
  res := AllocHeapInv h poolBase poolCap
  wf := fun live st => Spec.Vec.Vec.Wf st.buf st.cap st.bufCap st.xs live
  movedVal := fun st => st.buf = 0#64 ∧ st.cap = 0 ∧ st.bufCap = 0 ∧ st.xs = []
  dropRel := fun live st live' =>
    live' = (if st.buf = 0#64 then live else live.erase st.buf)
  wf_moved := fun live st hm => wf_moved_c0Vec st.buf st.cap st.bufCap st.xs live hm
  drop_moved_noop := fun live st hm => drop_moved_c0Vec live st.buf hm.1
  copyRel? := none

/-- Pure 64-bit SplitMix64 hash mixing function emitted by `GenMap.emitFxHashBody`. -/
def fxSplitMix64 (x0 : BitVec 64) : BitVec 64 :=
  let x1 := (x0 ^^^ (x0 >>> 30)) * 0xbf58476d1ce4e5b9#64
  let x2 := (x1 ^^^ (x1 >>> 27)) * 0x94d049bb133111eb#64
  x2 ^^^ (x2 >>> 31)

/-- Logical field projection of one Robin-Hood `FxMap_<K, V>` slot (`psl = 0` means empty;
`psl = dist + 1` means occupied at probe distance `dist`). -/
structure FxSlotView (κ ν : Type) where
  key : κ
  val : ν
  psl : BitVec 32

/-- Probe index at 0-based displacement `dist` in a power-of-2 Robin-Hood table of size `cap`. -/
def fxProbeIdx {κ : Type} (hash : κ → BitVec 64) (cap : Nat) (k : κ) (dist : Nat) : Nat :=
  ((hash k).toNat + dist) % cap

/-- Representation-polymorphic Robin-Hood open-addressing + backward-shift deletion invariant for
`GenMap` `FxMap_<K, V>` and `FxSet_<K>` (`0` tombstones, `4 * len ≤ 3 * cap` load factor). -/
def FxMapSlotsWf {σ κ ν : Type} (view : σ → FxSlotView κ ν) (hash : κ → BitVec 64)
    (slots : List σ) (len cap : Nat) (mdl : κ → Option ν) : Prop :=
  Spec.HashMap.IsPow2 cap ∧
  2 ≤ cap ∧
  cap < 2 ^ 32 ∧
  slots.length = cap ∧
  len = slots.countP (fun s => (view s).psl != 0#32) ∧
  len * 4 ≤ cap * 3 ∧
  (∀ (i : Nat) (hi : i < slots.length),
    let sv := view (slots[i]'hi)
    sv.psl = 0#32 ∨
      (∃ dist : Nat, dist < cap ∧ sv.psl.toNat = dist + 1 ∧
        fxProbeIdx hash cap sv.key dist = i ∧
        mdl sv.key = some sv.val)) ∧
  (∀ (i j : Nat) (hi : i < slots.length) (hj : j < slots.length),
    i ≠ j →
    (view (slots[i]'hi)).psl ≠ 0#32 →
    (view (slots[j]'hj)).psl ≠ 0#32 →
    (view (slots[i]'hi)).key ≠ (view (slots[j]'hj)).key) ∧
  (∀ k v, mdl k = some v →
    ∃ dist : Nat, dist < cap ∧
      ∃ hIdx : fxProbeIdx hash cap k dist < slots.length,
        let sv := view (slots[fxProbeIdx hash cap k dist]'hIdx)
        sv.psl.toNat = dist + 1 ∧
        sv.key = k ∧
        sv.val = v ∧
        ∀ (t : Nat), t < dist →
          ∀ (hT : fxProbeIdx hash cap k t < slots.length),
            t + 1 ≤ (view (slots[fxProbeIdx hash cap k t]'hT)).psl.toNat)

/-- Representation-polymorphic spatial state for `GenMap` `FxMap_<K, V>` over `RSlot : Rep σ`. -/
def FxMapStateBy {σ : Type} (RSlot : Rep σ)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pMap pSlots : BitVec 64) (len cap : BitVec 32) (bufCap : Nat)
    (slots : List σ) : Mem 64 → Prop :=
  hdrAt pMap pSlots len cap ⋆
    arrayBy RSlot pSlots slots ⋆
    region (pSlots + BitVec.ofNat 64 (RSlot.size * slots.length))
      (bufCap - RSlot.size * slots.length)

/-- Representation-polymorphic spatial state for `GenMap` `FxSet_<K>` (unit-value specialization).
-/
abbrev FxSetStateBy {σ : Type} (RSlot : Rep σ)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pSet pSlots : BitVec 64) (len cap : BitVec 32) (bufCap : Nat)
    (slots : List σ) : Mem 64 → Prop :=
  FxMapStateBy RSlot hdrAt pSet pSlots len cap bufCap slots

/-- `BytesRep` adapter for 24-byte `Std.Containers.Spec.HashMap.C0MapSlot`. -/
noncomputable def c0MapSlotBytesRep : BytesRep Spec.HashMap.C0MapSlot :=
  BytesRep.mkMemOnly 24 8
    Spec.HashMap.C0MapSlot.toBytes
    Spec.HashMap.C0MapSlot.fromBytes
    (by decide) (by decide) ⟨3, rfl⟩
    Spec.HashMap.C0MapSlot.toBytes_length
    Spec.HashMap.C0MapSlot.fromBytes_toBytes
    true
    (fun _ => Spec.HashMap.C0MapSlot.toBytes_fromBytes)

/-- Logical model of an allocator-backed `C0Map` instance for `OwnedRep`. -/
structure C0HashMapModel where
  tbl    : BitVec 64
  len    : Nat
  used   : Nat
  cap    : Nat
  bufCap : Nat
  slots  : List Spec.HashMap.C0MapSlot
  mdl    : Spec.HashMap.MapModel

/-- `.memOnly` `OwnedRep C0HashMapModel AllocMap` bridging `Std.Containers.Spec.HashMap` to
`Rep.Owned`. -/
noncomputable def c0HashMapOwnedRep (h poolBase : BitVec 64) (poolCap : Nat) :
    OwnedRep C0HashMapModel AllocMap where
  rep := {
    size := Spec.HashMap.mapHdrBytes
    align := 8
    abi := .memOnly
    atPtr := fun mPtr st =>
      Spec.HashMap.HashMap.At mPtr st.tbl st.len st.used st.cap st.bufCap st.slots
    argPred := fun vs st =>
      Spec.HashMap.HashMap.At vs.1 st.tbl st.len st.used st.cap st.bufCap st.slots
    size_pos := Nat.zero_lt_succ 31
    align_pos := Nat.zero_lt_succ 7
    align_dvd_size := ⟨4, rfl⟩
    memOnly_argPred := fun h _ _ => by cases h; rfl
  }
  res := AllocHeapInv h poolBase poolCap
  wf := fun live st =>
    Spec.HashMap.HashMap.Wf st.tbl st.len st.used st.cap st.bufCap st.slots st.mdl live
  movedVal := fun st =>
    st.tbl = 0#64 ∧ st.len = 0 ∧ st.used = 0 ∧ st.cap = 0 ∧ st.bufCap = 0 ∧
      st.slots = [] ∧ st.mdl = Spec.HashMap.mapEmptyModel
  dropRel := fun live st live' =>
    live' = (if st.tbl = 0#64 then live else live.erase st.tbl)
  wf_moved := fun live st hm =>
    wf_moved_c0HashMap st.tbl st.len st.used st.cap st.bufCap st.slots st.mdl live hm
  drop_moved_noop := fun live st hm => drop_moved_c0Vec live st.tbl hm.1
  copyRel? := none

/-- Raw 32-byte header bytes for `GenMap.UndoTrail_<T>`
(`T * data; u32 len; u32 cap; u32 * marks; u32 marks_len; u32 marks_cap;`). -/
def rawUndoTrailHdrAt (pTrail pData : BitVec 64) (len cap : BitVec 32)
    (pMarks : BitVec 64) (marksLen marksCap : BitVec 32) : Mem 64 → Prop :=
  bytes pTrail (vecHdrBytes pData len cap ++ vecHdrBytes pMarks marksLen marksCap)

/-- Representation-polymorphic spatial predicate for `GenMap.UndoTrail_<T>` over `R : Rep α`. -/
def UndoTrailStateBy {α : Type} (R : Rep α)
    (pTrail pData : BitVec 64) (cap : BitVec 32) (dataBufCap : Nat)
    (pMarks : BitVec 64) (marksCap : BitVec 32) (marksBufCap : Nat)
    (entries : List α) (marks : List (BitVec 32)) : Mem 64 → Prop :=
  rawUndoTrailHdrAt pTrail pData (BitVec.ofNat 32 entries.length) cap
    pMarks (BitVec.ofNat 32 marks.length) marksCap ⋆
  arrayBy R pData entries ⋆
  region (pData + BitVec.ofNat 64 (R.size * entries.length))
    (dataBufCap - R.size * entries.length) ⋆
  array (t := i32) pMarks marks ⋆
  region (pMarks + BitVec.ofNat 64 (4 * marks.length))
    (marksBufCap - 4 * marks.length)

/-- Checkpoint monotonicity & bounds invariant for `UndoTrailStateBy`. -/
def UndoTrailWf {α : Type} (R : Rep α)
    (cap marksCap : BitVec 32) (dataBufCap marksBufCap : Nat)
    (entries : List α) (marks : List (BitVec 32)) : Prop :=
  entries.length ≤ cap.toNat ∧
  marks.length ≤ marksCap.toNat ∧
  R.size * cap.toNat ≤ dataBufCap ∧
  4 * marksCap.toNat ≤ marksBufCap ∧
  ∀ mk ∈ marks, mk.toNat ≤ entries.length

end

/-! ## 3. Bridge Theorems (`VecStateBy`, `FxMapStateBy`, `Spec.Vec`, `Spec.HashMap`, `UndoTrail`) -/

public section

private theorem region_zero_repSpec (a : BitVec 64) : region a 0 = emp := by
  funext m
  apply propext
  constructor
  · rintro ⟨bs, hl, rfl⟩
    rw [List.eq_nil_of_length_eq_zero hl, emp_iff, list_At_nil_eq_empty]
  · intro hm
    rw [emp_iff] at hm
    exact ⟨[], rfl, by rw [hm, list_At_nil_eq_empty]⟩

private theorem region_split_repSpec (a : BitVec 64) (n₁ n₂ : Nat) (h : n₁ + n₂ ≤ 2 ^ 64) :
    region a (n₁ + n₂) = (region a n₁ ⋆ region (a + BitVec.ofNat 64 n₁) n₂) := by
  funext m
  apply propext
  constructor
  · rintro ⟨bs, hl, rfl⟩
    have htake : (bs.take n₁).length = n₁ := List.length_take_of_le (by omega)
    have hdrop : (bs.drop n₁).length = n₂ := by rw [List.length_drop]; omega
    have happ := Mem.At_append_sep (bs.take n₁) (bs.drop n₁) a (by omega)
    rw [List.take_append_drop, htake] at happ
    obtain ⟨m₁, m₂, hu, hd, h₁, h₂⟩ := sep_iff.mp ((congrFun happ (bs.At a)).mp rfl)
    exact sep_iff.mpr ⟨m₁, m₂, hu, hd, ⟨bs.take n₁, htake, h₁.symm⟩,
      ⟨bs.drop n₁, hdrop, h₂.symm⟩⟩
  · intro hsep
    obtain ⟨m₁, m₂, hu, hd, ⟨bs₁, hl₁, rfl⟩, ⟨bs₂, hl₂, rfl⟩⟩ := sep_iff.mp hsep
    have happ := Mem.At_append_sep bs₁ bs₂ a (by omega)
    rw [hl₁] at happ
    exact ⟨bs₁ ++ bs₂, by rw [List.length_append]; omega,
      ((congrFun happ m).mpr (sep_iff.mpr ⟨_, _, hu, hd, rfl, rfl⟩)).symm⟩

/-- Bridge `GenVec.VecStateAt` (`xs ++ slack` over `array`) into `VecStateBy` (dropping dummy
`slack` witnesses into `region`). -/
theorem VecStateAt_to_VecStateBy (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec data : BitVec 64) (cap : BitVec 32) (xs slack : List (Val t))
    (hfit : t.bytes * (xs.length + slack.length) ≤ 2 ^ 64)
    {m : Mem 64} (hm : VecStateAt t hdrAt pVec data cap xs slack m) :
    VecStateBy (BytesRep.scalar t h hpos).toRep hdrAt pVec data cap
      (t.bytes * (xs.length + slack.length)) xs m := by
  dsimp only [VecStateAt] at hm
  rw [array_append, ← arrayBy_scalar_eq t h hpos data xs] at hm
  have hslFit : t.bytes * slack.length ≤ 2 ^ 64 := by
    rw [Nat.mul_add] at hfit; omega
  have hSub : t.bytes * (xs.length + slack.length) - t.bytes * xs.length =
      t.bytes * slack.length := by
    rw [Nat.mul_add, Nat.add_sub_cancel_left]
  dsimp only [VecStateBy]
  change (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
    arrayBy (BytesRep.scalar t h hpos).toRep data xs ⋆
    region (data + BitVec.ofNat 64 (t.bytes * xs.length))
      (t.bytes * (xs.length + slack.length) - t.bytes * xs.length)) m
  rw [hSub]
  have hm' : ((hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
      arrayBy (BytesRep.scalar t h hpos).toRep data xs) ⋆
      array (t := t) (data + BitVec.ofNat 64 (t.bytes * xs.length)) slack) m :=
    sep_cast hm (by ac_rfl)
  exact sep_mono_r (fun _ hs => array_to_region hslFit hs) hm'

/-- Converse bridge: reconstruct `GenVec.VecStateAt` (`∃ slack`) from `VecStateBy` on byte-width
scalars when `bufCap = t.bytes * cap.toNat`. -/
theorem VecStateBy_to_VecStateAt (t : Ty) (h : t.size = 8 * t.bytes) (hpos : 0 < t.bytes)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec data : BitVec 64) (cap : BitVec 32) (xs : List (Val t))
    (hle : xs.length ≤ cap.toNat) (hfit : t.bytes * cap.toNat ≤ 2 ^ 64)
    {m : Mem 64}
    (hm : VecStateBy (BytesRep.scalar t h hpos).toRep hdrAt pVec data cap
      (t.bytes * cap.toNat) xs m) :
    ∃ slack : List (Val t),
      slack.length = cap.toNat - xs.length ∧
      xs.length + slack.length = cap.toNat ∧
      VecStateAt t hdrAt pVec data cap xs slack m := by
  dsimp only [VecStateBy] at hm
  have hSub : t.bytes * cap.toNat - (BytesRep.scalar t h hpos).toRep.size * xs.length =
      (BytesRep.scalar t h hpos).size * (cap.toNat - xs.length) := by
    change t.bytes * cap.toNat - t.bytes * xs.length = t.bytes * (cap.toNat - xs.length)
    rw [Nat.mul_sub_left_distrib]
  have hslFit : (BytesRep.scalar t h hpos).size * (cap.toNat - xs.length) ≤ 2 ^ 64 := by
    change t.bytes * (cap.toNat - xs.length) ≤ 2 ^ 64
    exact Nat.le_trans (Nat.mul_le_mul_left t.bytes (Nat.sub_le _ _)) hfit
  rw [hSub] at hm
  have hmReg : (region (data + BitVec.ofNat 64 ((BytesRep.scalar t h hpos).toRep.size * xs.length))
        ((BytesRep.scalar t h hpos).size * (cap.toNat - xs.length)) ⋆
      (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
        arrayBy (BytesRep.scalar t h hpos).toRep data xs)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨slack, hslLen, hmArr⟩ :=
    region_to_arrayBy_frame (BytesRep.scalar t h hpos) (cap.toNat - xs.length) hslFit hmReg rfl
  refine ⟨slack, hslLen, by omega, ?_⟩
  dsimp only [VecStateAt]
  rw [array_append, ← arrayBy_scalar_eq t h hpos data xs,
    ← arrayBy_scalar_eq t h hpos _ slack]
  exact sep_cast hmArr (by ac_rfl)

theorem VecStateBy.init_region {α : Type} (R : Rep α)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec buf : BitVec 64) (cap : BitVec 32) (bufCap : Nat) :
    VecStateBy R hdrAt pVec buf cap bufCap [] = (hdrAt pVec buf 0#32 cap ⋆ region buf bufCap) := by
  dsimp only [VecStateBy]
  simp only [List.length_nil, arrayBy_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, sep_emp]

theorem VecStateBy.open_push_slot_frame {α : Type} (R : BytesRep α)
    {hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {pVec data : BitVec 64} {cap : BitVec 32} {bufCap : Nat} {xs : List α}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hlt : xs.length < cap.toNat) (hcapBytes : R.size * cap.toNat ≤ bufCap)
    (hfit : bufCap ≤ 2 ^ 64)
    (hm : (VecStateBy R.toRep hdrAt pVec data cap bufCap xs ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (data + BitVec.ofNat 64 (R.size * xs.length)) slot ⋆
        hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
        arrayBy R.toRep data xs ⋆
        region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (bufCap - R.size * (xs.length + 1)) ⋆ F) m := by
  dsimp only [VecStateBy] at hm
  have h1 : R.size * (xs.length + 1) ≤ bufCap :=
    Nat.le_trans (Nat.mul_le_mul_left R.size hlt) hcapBytes
  have hrem : bufCap - R.size * xs.length =
      R.size + (bufCap - R.size * (xs.length + 1)) := by
    rw [Nat.mul_add, Nat.mul_one] at h1 ⊢; omega
  have hmSplit : (region (data + BitVec.ofNat 64 (R.size * xs.length)) R.size ⋆
      (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
        arrayBy R.toRep data xs ⋆
        region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (bufCap - R.size * (xs.length + 1)) ⋆ F)) m := by
    rw [hrem, region_split_repSpec _ R.size _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show R.size * xs.length + R.size = R.size * (xs.length + 1) by
        rw [Nat.mul_add, Nat.mul_one]] at hm
    exact sep_cast hm (by ac_rfl)
  obtain ⟨slot, hslot⟩ := R.of_region_frame hmSplit hSurj
  exact ⟨slot, sep_cast hslot (by ac_rfl)⟩

theorem VecStateBy.close_push_slot_frame {α : Type} (R : BytesRep α)
    {hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {pVec data : BitVec 64} {cap : BitVec 32} {bufCap : Nat} {xs : List α} {v : α}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (R.atPtr (data + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      hdrAt pVec data (BitVec.ofNat 32 (xs.length + 1)) cap ⋆
      arrayBy R.toRep data xs ⋆
      region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
        (bufCap - R.size * (xs.length + 1)) ⋆ F) m) :
    (VecStateBy R.toRep hdrAt pVec data cap bufCap (xs ++ [v]) ⋆ F) m := by
  dsimp only [VecStateBy]
  rw [List.length_append, List.length_singleton, arrayBy_append_singleton]
  exact sep_cast hm (by ac_rfl)

theorem VecStateBy.pop_last_frame {α : Type} (R : BytesRep α)
    {hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {pVec data : BitVec 64} {cap : BitVec 32} {bufCap : Nat} {xs : List α} {last : α}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hcapBytes : R.size * (xs.length + 1) ≤ bufCap) (hfit : bufCap ≤ 2 ^ 64)
    (hm : (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆
      arrayBy R.toRep data (xs ++ [last]) ⋆
      region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
        (bufCap - R.size * (xs.length + 1)) ⋆ F) m) :
    (VecStateBy R.toRep hdrAt pVec data cap bufCap xs ⋆ F) m := by
  rw [arrayBy_append_singleton] at hm
  have hmReg : ((region (data + BitVec.ofNat 64 (R.size * xs.length)) R.size ⋆
      region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
        (bufCap - R.size * (xs.length + 1))) ⋆
      (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆ arrayBy R.toRep data xs ⋆ F)) m := by
    have hm1 : (R.atPtr (data + BitVec.ofNat 64 (R.size * xs.length)) last ⋆
        (region (data + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (bufCap - R.size * (xs.length + 1)) ⋆
          (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆ arrayBy R.toRep data xs ⋆ F))) m :=
      sep_cast hm (by ac_rfl)
    exact sep_cast (R.atPtr_to_region_frame hm1) (by ac_rfl)
  have hAddr : data + BitVec.ofNat 64 (R.size * (xs.length + 1)) =
      data + BitVec.ofNat 64 (R.size * xs.length) + BitVec.ofNat 64 R.size := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  have hSum : R.size + (bufCap - R.size * (xs.length + 1)) = bufCap - R.size * xs.length := by
    rw [Nat.mul_add, Nat.mul_one] at hcapBytes ⊢; omega
  rw [hAddr, ← region_split_repSpec _ R.size _ (by omega), hSum] at hmReg
  dsimp only [VecStateBy]
  exact sep_cast hmReg (by ac_rfl)

theorem VecStateBy.to_region {α : Type} (R : BytesRep α)
    {hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {pVec data : BitVec 64} {cap : BitVec 32} {bufCap : Nat} {xs : List α}
    {m : Mem 64} (hcapBytes : R.size * xs.length ≤ bufCap) (hfit : bufCap ≤ 2 ^ 64)
    (hm : VecStateBy R.toRep hdrAt pVec data cap bufCap xs m) :
    (hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆ region data bufCap) m := by
  dsimp only [VecStateBy] at hm
  have hm1 : (arrayBy R.toRep data xs ⋆
      (region (data + BitVec.ofNat 64 (R.size * xs.length)) (bufCap - R.size * xs.length) ⋆
        hdrAt pVec data (BitVec.ofNat 32 xs.length) cap)) m :=
    sep_cast hm (by ac_rfl)
  have hm2 : ((region data (R.size * xs.length) ⋆
      region (data + BitVec.ofNat 64 (R.size * xs.length)) (bufCap - R.size * xs.length)) ⋆
      hdrAt pVec data (BitVec.ofNat 32 xs.length) cap) m :=
    sep_cast (arrayBy_to_region_frame R (by omega) hm1) (by ac_rfl)
  rw [← region_split_repSpec data (R.size * xs.length) _ (by omega),
    Nat.add_sub_of_le hcapBytes] at hm2
  exact sep_cast hm2 (by ac_rfl)

/-- Exact spatial bridge from verified `Std.Containers.Spec.Vec.At` to `arrayBy Rep.u64`. -/
theorem c0VecAt_eq_arrayBy_u64 (v buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64))
    (hNull : buf = 0#64 → bufCap = 0 ∧ xs = []) :
    Spec.Vec.Vec.At v buf cap bufCap xs =
      (c0VecHdrAt v buf xs.length cap ⋆
        arrayBy Rep.u64 buf xs ⋆
        region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length)) := by
  unfold Spec.Vec.Vec.At c0VecHdrAt
  by_cases h0 : buf = 0#64
  · obtain ⟨rfl, rfl⟩ := hNull h0
    simp only [h0, ↓reduceIte, arrayBy_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      region_zero_repSpec, sep_emp]
  · simp only [h0, ↓reduceIte, arrayBy_u64_eq_array64]
    ac_rfl

/-! ### `FxMapStateBy` / Robin-Hood & `Spec.HashMap` Bridges -/

theorem fxSplitMix64_eq_mapHashVal : fxSplitMix64 = Spec.HashMap.mapHashVal :=
  rfl

theorem FxMapSlotsWf.empty_table {σ κ ν : Type} (view : σ → FxSlotView κ ν)
    (hash : κ → BitVec 64) (slots : List σ) (cap : Nat)
    (hpow : Spec.HashMap.IsPow2 cap) (hmin : 2 ≤ cap) (hmax : cap < 2 ^ 32)
    (hlen : slots.length = cap)
    (hempty : ∀ (i : Nat) (hi : i < slots.length), (view (slots[i]'hi)).psl = 0#32) :
    FxMapSlotsWf view hash slots 0 cap (fun _ => none) := by
  refine ⟨hpow, hmin, hmax, hlen, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
  · symm
    rw [List.countP_eq_zero]
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    simp [hempty i hi]
  · intro i hi
    exact Or.inl (hempty i hi)
  · intro i _ hi _ _ hne _
    exact absurd (hempty i hi) hne
  · intro _ _ h; cases h

theorem FxMapSlotsWf.lookup_hit {σ κ ν : Type} {view : σ → FxSlotView κ ν}
    {hash : κ → BitVec 64} {slots : List σ} {len cap : Nat} {mdl : κ → Option ν}
    (hwf : FxMapSlotsWf view hash slots len cap mdl)
    {k : κ} {i : Nat} (hi : i < slots.length)
    (hOcc : (view (slots[i]'hi)).psl ≠ 0#32)
    (hKey : (view (slots[i]'hi)).key = k) :
    mdl k = some (view (slots[i]'hi)).val := by
  rcases hwf.2.2.2.2.2.2.1 i hi with hZero | ⟨_, _, _, _, hMdl⟩
  · exact absurd hZero hOcc
  · rwa [hKey] at hMdl

/-- Robin-Hood early-termination soundness: if at step `dist < cap`, the probed slot has
`psl < dist + 1` (including `psl = 0`) and no earlier step `t < dist` matched `(psl = t + 1, k)`,
then `mdl k = none`. -/
theorem FxMapSlotsWf.lookup_early_miss {σ κ ν : Type} {view : σ → FxSlotView κ ν}
    {hash : κ → BitVec 64} {slots : List σ} {len cap : Nat} {mdl : κ → Option ν}
    (hwf : FxMapSlotsWf view hash slots len cap mdl)
    {k : κ} {dist : Nat} (_hdist : dist < cap)
    (hIdx : fxProbeIdx hash cap k dist < slots.length)
    (hRich : (view (slots[fxProbeIdx hash cap k dist]'hIdx)).psl.toNat < dist + 1)
    (hNoEarlier : ∀ (t : Nat), t < dist →
      ∀ (hT : fxProbeIdx hash cap k t < slots.length),
        ¬ ((view (slots[fxProbeIdx hash cap k t]'hT)).psl.toNat = t + 1 ∧
           (view (slots[fxProbeIdx hash cap k t]'hT)).key = k)) :
    mdl k = none := by
  cases hM : mdl k with
  | none => rfl
  | some v =>
    obtain ⟨d₀, _, hIdx₀, hPsl₀, hKey₀, _, hRobin⟩ := hwf.2.2.2.2.2.2.2.2 k v hM
    by_cases hlt : d₀ < dist
    · exact False.elim (hNoEarlier d₀ hlt hIdx₀ ⟨hPsl₀, hKey₀⟩)
    · by_cases heq : d₀ = dist
      · subst heq
        omega
      · have hgt : dist < d₀ := by omega
        have hGe := hRobin dist hgt hIdx
        omega

theorem FxMapStateBy.to_region {σ : Type} (RSlot : BytesRep σ)
    {hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {pMap pSlots : BitVec 64} {len cap : BitVec 32} {bufCap : Nat} {slots : List σ}
    {m : Mem 64} (hcapBytes : RSlot.size * slots.length ≤ bufCap) (hfit : bufCap ≤ 2 ^ 64)
    (hm : FxMapStateBy RSlot.toRep hdrAt pMap pSlots len cap bufCap slots m) :
    (hdrAt pMap pSlots len cap ⋆ region pSlots bufCap) m := by
  dsimp only [FxMapStateBy] at hm
  have hm1 : (arrayBy RSlot.toRep pSlots slots ⋆
      (region (pSlots + BitVec.ofNat 64 (RSlot.size * slots.length))
        (bufCap - RSlot.size * slots.length) ⋆ hdrAt pMap pSlots len cap)) m :=
    sep_cast hm (by ac_rfl)
  have hm2 : ((region pSlots (RSlot.size * slots.length) ⋆
      region (pSlots + BitVec.ofNat 64 (RSlot.size * slots.length))
        (bufCap - RSlot.size * slots.length)) ⋆ hdrAt pMap pSlots len cap) m :=
    sep_cast (arrayBy_to_region_frame RSlot (by omega) hm1) (by ac_rfl)
  rw [← region_split_repSpec pSlots (RSlot.size * slots.length) _ (by omega),
    Nat.add_sub_of_le hcapBytes] at hm2
  exact sep_cast hm2 (by ac_rfl)

/-- Exact bridge from verified `Std.Containers.Spec.HashMap.mapSlotArray` to
`arrayBy c0MapSlotBytesRep.toRep`. -/
theorem mapSlotArray_eq_arrayBy (tbl : BitVec 64) (slots : List Spec.HashMap.C0MapSlot) :
    Spec.HashMap.mapSlotArray tbl slots = arrayBy c0MapSlotBytesRep.toRep tbl slots := by
  induction slots generalizing tbl with
  | nil => rfl
  | cons s rest ih =>
    dsimp only [Spec.HashMap.mapSlotArray, Spec.HashMap.slotCell, arrayBy]
    rw [ih]
    rfl

/-- Exact spatial bridge from verified `Std.Containers.Spec.HashMap.At` to
`arrayBy c0MapSlotBytesRep.toRep`. -/
theorem c0HashMapAt_eq_arrayBy (mPtr tbl : BitVec 64) (len used cap bufCap : Nat)
    (slots : List Spec.HashMap.C0MapSlot)
    (hNull : tbl = 0#64 → bufCap = 0 ∧ slots = []) :
    Spec.HashMap.HashMap.At mPtr tbl len used cap bufCap slots =
      (bytes mPtr
        ({ slots := tbl
           len := BitVec.ofNat 64 len
           used := BitVec.ofNat 64 used
           cap := BitVec.ofNat 64 cap } : Spec.HashMap.C0Map).toBytes ⋆
        arrayBy c0MapSlotBytesRep.toRep tbl slots ⋆
        region (tbl + BitVec.ofNat 64 (24 * slots.length)) (bufCap - 24 * slots.length)) := by
  unfold Spec.HashMap.HashMap.At
  by_cases h0 : tbl = 0#64
  · obtain ⟨rfl, rfl⟩ := hNull h0
    simp only [h0, ↓reduceIte, arrayBy_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      region_zero_repSpec, sep_emp]
  · simp only [h0, ↓reduceIte, mapSlotArray_eq_arrayBy]
    ac_rfl

/-! ### `UndoTrailStateBy` Invariant Transitions -/

theorem UndoTrailWf.push_entry {α : Type} {R : Rep α}
    {cap marksCap : BitVec 32} {dataBufCap marksBufCap : Nat}
    {entries : List α} {marks : List (BitVec 32)} (x : α)
    (hwf : UndoTrailWf R cap marksCap dataBufCap marksBufCap entries marks)
    (hlt : entries.length < cap.toNat) :
    UndoTrailWf R cap marksCap dataBufCap marksBufCap (entries ++ [x]) marks := by
  rcases hwf with ⟨_, hmLe, hdCap, hmCap, hMarks⟩
  refine ⟨by rw [List.length_append, List.length_singleton]; omega, hmLe, hdCap, hmCap, ?_⟩
  intro mk hmk
  have h1 := hMarks mk hmk
  rw [List.length_append, List.length_singleton]
  omega

theorem UndoTrailWf.push_checkpoint {α : Type} {R : Rep α}
    {cap marksCap : BitVec 32} {dataBufCap marksBufCap : Nat}
    {entries : List α} {marks : List (BitVec 32)}
    (hwf : UndoTrailWf R cap marksCap dataBufCap marksBufCap entries marks)
    (hLen32 : entries.length < 2 ^ 32)
    (hlt : marks.length < marksCap.toNat) :
    UndoTrailWf R cap marksCap dataBufCap marksBufCap entries
      (marks ++ [BitVec.ofNat 32 entries.length]) := by
  rcases hwf with ⟨heLe, _, hdCap, hmCap, hMarks⟩
  refine ⟨heLe, by rw [List.length_append, List.length_singleton]; omega, hdCap, hmCap, ?_⟩
  intro mk hmk
  rcases List.mem_append.mp hmk with hOld | hNew
  · exact hMarks mk hOld
  · rcases List.mem_singleton.mp hNew with rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen32]
    exact Nat.le_refl _

theorem UndoTrailWf.rollback_to_level {α : Type} {R : Rep α}
    {cap marksCap : BitVec 32} {dataBufCap marksBufCap : Nat}
    {entries : List α} {marks : List (BitVec 32)} {lvl : Nat}
    (hwf : UndoTrailWf R cap marksCap dataBufCap marksBufCap entries marks)
    (hlvl : lvl < marks.length)
    (hMono : ∀ j (hj : j < lvl),
      (marks[j]'(Nat.lt_trans hj hlvl)).toNat ≤ (marks[lvl]'hlvl).toNat) :
    UndoTrailWf R cap marksCap dataBufCap marksBufCap
      (entries.take (marks[lvl]'hlvl).toNat) (marks.take lvl) := by
  rcases hwf with ⟨heLe, hmLe, hdCap, hmCap, hMarks⟩
  have hSavedLe : (marks[lvl]'hlvl).toNat ≤ entries.length :=
    hMarks (marks[lvl]'hlvl) (List.getElem_mem hlvl)
  refine ⟨by simp [List.length_take]; omega,
    by simp [List.length_take]; omega, hdCap, hmCap, ?_⟩
  intro mk hmk
  obtain ⟨j, hjLt, rfl⟩ := List.getElem_of_mem hmk
  rw [List.length_take_of_le (Nat.le_of_lt hlvl)] at hjLt
  rw [List.getElem_take, List.length_take_of_le hSavedLe]
  exact hMono j hjLt

end

end LeanQbe.T.Std.Containers.RepSpec
