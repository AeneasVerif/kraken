/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.Array
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Containers.Src.HashMap
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `HashMap` Specifications (`Std/Containers/Spec/HashMap.lean`)

Pure mathematical `BitVec 64 → Option (BitVec 64)` model, linear-probing invariant
(`SlotsModelWf`), spatial predicates (`mapSlotArray`, `HashMap.At`), and `XFree`
(`XPost := fun _ _ _ _ => False`) contracts for all `8` Extended C0 functions in `c0_map_fns`:
- `c0_map_hash`, `c0_map_insert_fresh`, `c0_map_rehash`, `c0_map_init`,
  `c0_map_free`, `c0_map_get`, `c0_map_del`, `c0_map_put`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Spec.HashMap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.HashMap

public section

c0_header_record_bytes! [C0MapSlot, C0Map] "c0_std_map.h"

end

@[expose] public section

/-! ## 1. Constants, Hash Function & Mathematical Model -/

def mapEmpty : BitVec 64 := 0#64
def mapOcc : BitVec 64 := 1#64
def mapTomb : BitVec 64 := 2#64
def mapMinCap : Nat := 8
def mapMaxCap : Nat := 0x0400000000000000
def mapHdrBytes : Nat := 32
def mapSlotBytes : Nat := 24

/-- Power-of-two capacity predicate (`cap = 2^e`). -/
def IsPow2 (n : Nat) : Prop :=
  ∃ e : Nat, n = 2 ^ e

/-- Pure 64-bit SplitMix64 mixing function matching `c0_map_hash`. -/
def mapHashVal (k : BitVec 64) : BitVec 64 :=
  let x1 := (k ^^^ (k >>> 30)) * 0xbf58476d1ce4e5b9#64
  let x2 := (x1 ^^^ (x1 >>> 27)) * 0x94d049bb133111eb#64
  x2 ^^^ (x2 >>> 31)

/-- Linear-probe slot index at step `s` in a power-of-2 table of size `cap`. -/
def probeIdx (cap : Nat) (k : BitVec 64) (s : Nat) : Nat :=
  ((mapHashVal k).toNat + s) % cap

/-- Mathematical key-value map model. -/
abbrev MapModel := BitVec 64 → Option (BitVec 64)

def mapEmptyModel : MapModel := fun _ => none

def mapPutModel (m : MapModel) (k v : BitVec 64) : MapModel :=
  fun q => if q = k then some v else m q

def mapDelModel (m : MapModel) (k : BitVec 64) : MapModel :=
  fun q => if q = k then none else m q

def countOcc (slots : List C0MapSlot) : Nat :=
  slots.countP fun s => decide (s.state = mapOcc)

def countUsed (slots : List C0MapSlot) : Nat :=
  slots.countP fun s => decide (s.state ≠ mapEmpty)

/-- Partial key-value model over indices `0 .. n-1` of `slots`, used for `c0_map_rehash`. -/
noncomputable def rehashPrefixModel (slots : List C0MapSlot) : Nat → MapModel
  | 0 => mapEmptyModel
  | n + 1 =>
      if (slots.getD n default).state = mapOcc then
        mapPutModel (rehashPrefixModel slots n) (slots.getD n default).key
          (slots.getD n default).val
      else rehashPrefixModel slots n

/-! ## 2. Spatial Predicates & Linear-Probing Invariants -/

/-- One 24-byte `C0MapSlot` record at address `a`. -/
def slotCell (a : BitVec 64) (s : C0MapSlot) : Mem 64 → Prop :=
  bytes a s.toBytes

/-- Contiguous array of `C0MapSlot` entries (`24` B stride). -/
def mapSlotArray (a : BitVec 64) : List C0MapSlot → Mem 64 → Prop
  | [] => emp
  | s :: rest => slotCell a s ⋆ mapSlotArray (a + 24#64) rest

/-- Spatial representation of `C0Map` at `mPtr` plus slot array and allocator slack. -/
def HashMap.At (mPtr tbl : BitVec 64) (len used cap bufCap : Nat)
    (slots : List C0MapSlot) : Mem 64 → Prop :=
  bytes mPtr
    ({ slots := tbl
       len := BitVec.ofNat 64 len
       used := BitVec.ofNat 64 used
       cap := BitVec.ofNat 64 cap } : C0Map).toBytes ⋆
  (if tbl = 0#64 then emp
   else mapSlotArray tbl slots ⋆
     region (tbl + BitVec.ofNat 64 (24 * slots.length)) (bufCap - 24 * slots.length))

/-- Core linear-probing invariant tying `slots` (`slots.length = cap`) to `mdl`. -/
def SlotsModelWf (slots : List C0MapSlot) (len used cap : Nat) (mdl : MapModel) : Prop :=
  slots.length = cap ∧
  (∀ i, i < cap →
    (slots.getD i default).state = mapEmpty ∨
    (slots.getD i default).state = mapOcc ∨
    (slots.getD i default).state = mapTomb) ∧
  len = countOcc slots ∧
  used = countUsed slots ∧
  (∀ i j, i < cap → j < cap → i ≠ j →
    (slots.getD i default).state = mapOcc →
    (slots.getD j default).state = mapOcc →
    (slots.getD i default).key ≠ (slots.getD j default).key) ∧
  (∀ i, i < cap →
    (slots.getD i default).state = mapOcc →
    mdl (slots.getD i default).key = some (slots.getD i default).val) ∧
  (∀ k v, mdl k = some v →
    ∃ s, s < cap ∧
      let idx := probeIdx cap k s
      (slots.getD idx default).state = mapOcc ∧
      (slots.getD idx default).key = k ∧
      (slots.getD idx default).val = v ∧
      ∀ t, t < s → (slots.getD (probeIdx cap k t) default).state ≠ mapEmpty)

/-- Heap-independent memory/table well-formedness for a `C0Map`. -/
def HashMap.MemWf (tbl : BitVec 64) (len used cap bufCap : Nat)
    (slots : List C0MapSlot) (mdl : MapModel) : Prop :=
  if tbl = 0#64 then
    len = 0 ∧ used = 0 ∧ cap = 0 ∧ bufCap = 0 ∧ slots = [] ∧ mdl = mapEmptyModel
  else
    IsPow2 cap ∧ mapMinCap ≤ cap ∧ cap ≤ mapMaxCap ∧
    len ≤ used ∧ used * 4 ≤ cap * 3 ∧
    24 * cap ≤ bufCap ∧ tbl.toNat % 8 = 0 ∧ tbl.toNat + bufCap < 2 ^ 64 ∧
    SlotsModelWf slots len used cap mdl

/-- Full heap-linked hash map well-formedness. -/
def HashMap.Wf (tbl : BitVec 64) (len used cap bufCap : Nat)
    (slots : List C0MapSlot) (mdl : MapModel) (live : AllocMap) : Prop :=
  HashMap.MemWf tbl len used cap bufCap slots mdl ∧ (tbl ≠ 0#64 → live tbl = some bufCap)

/-- Uniform `AllocMap` update after replacing slot array `oldTbl -> (newTbl, newBufCap)`. -/
def mapReallocLive (live : AllocMap) (oldTbl newTbl : BitVec 64) (newBufCap : Nat) :
    AllocMap :=
  (if oldTbl = 0#64 then live else live.erase oldTbl).insert newTbl newBufCap

/-! ## 3. Function Specifications (`XPost := fun _ _ _ _ => False`) -/

/-- `c0_map_hash(k) -> h`. -/
def c0MapHashSpec : Spec [i64] [i64] :=
  fun (k, ()) m Q _ =>
    Q (mapHashVal k, ()) m

/-- `c0_map_insert_fresh(tbl, cap, key, val) -> ()`. -/
def c0MapInsertFreshSpec : Spec [i64, i64, i64, i64] [] :=
  fun (tbl, capBv, key, val, ()) m Q _ =>
    ∃ (cap curLen curUsed : Nat) (slots : List C0MapSlot) (mdl : MapModel)
      (R : Mem 64 → Prop),
      capBv = BitVec.ofNat 64 cap ∧
      IsPow2 cap ∧ mapMinCap ≤ cap ∧ cap ≤ mapMaxCap ∧
      curUsed < cap ∧
      mdl key = none ∧
      SlotsModelWf slots curLen curUsed cap mdl ∧
      (mapSlotArray tbl slots ⋆ R) m ∧
      ∀ slots' m',
        SlotsModelWf slots' (curLen + 1) (curUsed + 1) cap (mapPutModel mdl key val) →
        (mapSlotArray tbl slots' ⋆ R) m' →
        Q () m'

/-- `c0_map_rehash(h, mPtr, new_cap) -> ok`. -/
def c0MapRehashSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, mPtr, newCap, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (tbl : BitVec 64) (len used cap bufCap : Nat)
      (slots : List C0MapSlot) (mdl : MapModel) (R : Mem 64 → Prop),
      HashMap.Wf tbl len used cap bufCap slots mdl live ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          (mapMaxCap < newCap.toNat ∨
           (newCap.toNat ≤ mapMaxCap ∧ mapMaxCap * 3 < (len + 1) * 4) ∨
           (∃ rcap : Nat, IsPow2 rcap ∧ mapMinCap ≤ rcap ∧ rcap ≤ mapMaxCap ∧
             (len + 1) * 4 ≤ rcap * 3 ∧
             rcap ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4)) ∧
             MayOom h poolBase poolCap live (rcap * 24))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆
            HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m') ∨
         (ok = true ∧
          ∃ (tbl' : BitVec 64) (cap' bufCap' : Nat)
            (slots' : List C0MapSlot) (live' : AllocMap),
            tbl' ≠ 0#64 ∧
            newCap.toNat ≤ cap' ∧
            (len + 1) * 4 ≤ cap' * 3 ∧
            cap' ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4)) ∧
            HashMap.Wf tbl' len len cap' bufCap' slots' mdl live' ∧
            (tbl' = tbl ∨ live tbl' = none) ∧
            live' = mapReallocLive live tbl tbl' bufCap' ∧
            (∀ q, q ≠ tbl → q ≠ tbl' → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              HashMap.At mPtr tbl' len len cap' bufCap' slots' ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_map_init(h, mPtr, init_cap) -> ok`. -/
def c0MapInitSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, mPtr, initCap, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ region mPtr mapHdrBytes ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          (mapMaxCap < initCap.toNat ∨
           (0 < initCap.toNat ∧ initCap.toNat ≤ mapMaxCap ∧
            ∃ rcap : Nat, IsPow2 rcap ∧ mapMinCap ≤ rcap ∧ rcap ≤ mapMaxCap ∧
              rcap ≤ max 8 (2 * initCap.toNat) ∧
              MayOom h poolBase poolCap live (rcap * 24))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆
            HashMap.At mPtr 0#64 0 0 0 0 [] ⋆ R) m') ∨
         (ok = true ∧
          ∃ (tbl : BitVec 64) (cap bufCap : Nat)
            (slots : List C0MapSlot) (live' : AllocMap),
            HashMap.Wf tbl 0 0 cap bufCap slots mapEmptyModel live' ∧
            (if initCap = 0#64 then
               tbl = 0#64 ∧ cap = 0 ∧ bufCap = 0 ∧ slots = [] ∧ live' = live
             else
               tbl ≠ 0#64 ∧ initCap.toNat ≤ cap ∧ live tbl = none ∧
               live' = live.insert tbl bufCap) ∧
            (∀ q, q ≠ tbl → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              HashMap.At mPtr tbl 0 0 cap bufCap slots ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_map_free(h, mPtr) -> ()`. -/
def c0MapFreeSpec : Spec [i64, i64] [] :=
  fun (h, mPtr, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (tbl : BitVec 64) (len used cap bufCap : Nat)
      (slots : List C0MapSlot) (mdl : MapModel) (R : Mem 64 → Prop),
      HashMap.Wf tbl len used cap bufCap slots mdl live ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m ∧
      ∀ m',
        let live' := if tbl = 0#64 then live else live.erase tbl
        ((∀ q, q ≠ tbl → live' q = live q) ∧
         (AllocHeapInv h poolBase poolCap live' ⋆
           HashMap.At mPtr 0#64 0 0 0 0 [] ⋆ R) m') →
        Q () m'

/-- `c0_map_get(mPtr, key) -> (found, val)`. -/
def c0MapGetSpec : Spec [i64, i64] [.bool, i64] :=
  fun (mPtr, key, ()) m Q _ =>
    ∃ (tbl : BitVec 64) (len used cap bufCap : Nat)
      (slots : List C0MapSlot) (mdl : MapModel) (R : Mem 64 → Prop),
      HashMap.MemWf tbl len used cap bufCap slots mdl ∧
      (HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m ∧
      (match mdl key with
       | none => Q (false, 0#64, ()) m
       | some v => Q (true, v, ()) m)

/-- `c0_map_del(mPtr, key) -> ok`. -/
def c0MapDelSpec : Spec [i64, i64] [.bool] :=
  fun (mPtr, key, ()) m Q _ =>
    ∃ (tbl : BitVec 64) (len used cap bufCap : Nat)
      (slots : List C0MapSlot) (mdl : MapModel) (R : Mem 64 → Prop),
      HashMap.MemWf tbl len used cap bufCap slots mdl ∧
      (HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m ∧
      ∀ len' slots' m',
        let ok := (mdl key).isSome
        len' = (if ok then len - 1 else len) →
        HashMap.MemWf tbl len' used cap bufCap slots' (mapDelModel mdl key) →
        (HashMap.At mPtr tbl len' used cap bufCap slots' ⋆ R) m' →
        Q (ok, ()) m'

/-- `c0_map_put(h, mPtr, key, val) -> ok`. -/
def c0MapPutSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (h, mPtr, key, val, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (tbl : BitVec 64) (len used cap bufCap : Nat)
      (slots : List C0MapSlot) (mdl : MapModel) (R : Mem 64 → Prop),
      HashMap.Wf tbl len used cap bufCap slots mdl live ∧
      (AllocHeapInv h poolBase poolCap live ⋆
        HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          ((mapMaxCap ≤ cap ∧ (len + 1) * 2 ≥ cap) ∨
           (mapMaxCap * 3 < (len + 1) * 4) ∨
           (∃ rcap : Nat, IsPow2 rcap ∧ mapMinCap ≤ rcap ∧ rcap ≤ mapMaxCap ∧
             (len + 1) * 4 ≤ rcap * 3 ∧
             rcap ≤ max (if cap = 0 then 16 else 4 * cap) (max 8 (3 * len + 4)) ∧
             MayOom h poolBase poolCap live (rcap * 24))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆
            HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m') ∨
         (ok = true ∧
          ∃ (tbl' : BitVec 64) (len' used' cap' bufCap' : Nat)
            (slots' : List C0MapSlot) (live' : AllocMap),
            HashMap.Wf tbl' len' used' cap' bufCap' slots' (mapPutModel mdl key val) live' ∧
            (∀ q, q ≠ tbl → q ≠ tbl' → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              HashMap.At mPtr tbl' len' used' cap' bufCap' slots' ⋆ R) m')) →
        Q (ok, ()) m'

/-! ## 4. Specification Table -/

def e_c0_map_hash : SpecEntry :=
  { name := "c0_map_hash", as := [i64], rs := [i64], spec := c0MapHashSpec }

def e_c0_map_insert_fresh : SpecEntry :=
  { name := "c0_map_insert_fresh", as := [i64, i64, i64, i64], rs := [],
    spec := c0MapInsertFreshSpec }

def e_c0_map_rehash : SpecEntry :=
  { name := "c0_map_rehash", as := [i64, i64, i64], rs := [.bool], spec := c0MapRehashSpec }

def e_c0_map_init : SpecEntry :=
  { name := "c0_map_init", as := [i64, i64, i64], rs := [.bool], spec := c0MapInitSpec }

def e_c0_map_free : SpecEntry :=
  { name := "c0_map_free", as := [i64, i64], rs := [], spec := c0MapFreeSpec }

def e_c0_map_get : SpecEntry :=
  { name := "c0_map_get", as := [i64, i64], rs := [.bool, i64], spec := c0MapGetSpec }

def e_c0_map_del : SpecEntry :=
  { name := "c0_map_del", as := [i64, i64], rs := [.bool], spec := c0MapDelSpec }

def e_c0_map_put : SpecEntry :=
  { name := "c0_map_put", as := [i64, i64, i64, i64], rs := [.bool], spec := c0MapPutSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_map_fns` (`8` functions). -/
def specs : List SpecEntry :=
  [ e_c0_map_hash
  , e_c0_map_insert_fresh
  , e_c0_map_rehash
  , e_c0_map_init
  , e_c0_map_free
  , e_c0_map_get
  , e_c0_map_del
  , e_c0_map_put
  ]

end

/-! ## 5. Pure Linear-Probing & Spatial Helper Lemmas -/

public section

theorem c0MapHashSpec_xfree : Spec.XFree c0MapHashSpec := fun _ _ _ _ _ h => h
theorem c0MapInsertFreshSpec_xfree : Spec.XFree c0MapInsertFreshSpec := fun _ _ _ _ _ h => h
theorem c0MapRehashSpec_xfree : Spec.XFree c0MapRehashSpec := fun _ _ _ _ _ h => h
theorem c0MapInitSpec_xfree : Spec.XFree c0MapInitSpec := fun _ _ _ _ _ h => h
theorem c0MapFreeSpec_xfree : Spec.XFree c0MapFreeSpec := fun _ _ _ _ _ h => h
theorem c0MapGetSpec_xfree : Spec.XFree c0MapGetSpec := fun _ _ _ _ _ h => h
theorem c0MapDelSpec_xfree : Spec.XFree c0MapDelSpec := fun _ _ _ _ _ h => h
theorem c0MapPutSpec_xfree : Spec.XFree c0MapPutSpec := fun _ _ _ _ _ h => h

theorem has_c0_map_hash {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_hash" c0MapHashSpec :=
  h.has (e := e_c0_map_hash) (by simp [specs]) c0MapHashSpec_xfree

theorem has_c0_map_insert_fresh {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_insert_fresh" c0MapInsertFreshSpec :=
  h.has (e := e_c0_map_insert_fresh) (by simp [specs]) c0MapInsertFreshSpec_xfree

theorem has_c0_map_rehash {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_rehash" c0MapRehashSpec :=
  h.has (e := e_c0_map_rehash) (by simp [specs]) c0MapRehashSpec_xfree

theorem has_c0_map_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_init" c0MapInitSpec :=
  h.has (e := e_c0_map_init) (by simp [specs]) c0MapInitSpec_xfree

theorem has_c0_map_free {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_free" c0MapFreeSpec :=
  h.has (e := e_c0_map_free) (by simp [specs]) c0MapFreeSpec_xfree

theorem has_c0_map_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_get" c0MapGetSpec :=
  h.has (e := e_c0_map_get) (by simp [specs]) c0MapGetSpec_xfree

theorem has_c0_map_del {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_del" c0MapDelSpec :=
  h.has (e := e_c0_map_del) (by simp [specs]) c0MapDelSpec_xfree

theorem has_c0_map_put {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_map_put" c0MapPutSpec :=
  h.has (e := e_c0_map_put) (by simp [specs]) c0MapPutSpec_xfree

theorem mapSlotArray_isArray : IsArray 24 slotCell mapSlotArray :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem HashMap.empty_to_region (mPtr : BitVec 64) :
    ∀ m, HashMap.At mPtr 0#64 0 0 0 0 [] m → region mPtr mapHdrBytes m := by
  intro m hm
  unfold HashMap.At at hm
  simp only [↓reduceIte, sep_emp] at hm
  have h32 : mapHdrBytes = 32 := rfl
  rw [h32]
  simpa [C0Map.toBytes_length] using bytes_to_region hm

theorem mapSlotArray_to_region {a : BitVec 64} {slots : List C0MapSlot}
    (hfit : 24 * slots.length ≤ 2 ^ 64) {m : Mem 64} (hm : mapSlotArray a slots m) :
    region a (24 * slots.length) m := by
  induction slots generalizing a m with
  | nil =>
    simp only [mapSlotArray, List.length_nil, Nat.mul_zero] at hm ⊢
    rw [region_zero]
    exact hm
  | cons s rest ih =>
    simp only [mapSlotArray] at hm
    simp only [List.length_cons] at hfit ⊢
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    have h24 : s.toBytes.length = 24 := C0MapSlot.toBytes_length s
    have hrl : region a 24 ml := by rw [← h24]; exact bytes_to_region hl
    have hrr : region (a + 24#64) (24 * rest.length) mr := ih (by omega) hr
    have hm' : (region a 24 ⋆ region (a + BitVec.ofNat 64 24) (24 * rest.length)) m :=
      sep_iff.mpr ⟨ml, mr, hun, hdisj, hrl, hrr⟩
    exact region_merge_of_sum (n1 := 24) (n2 := 24 * rest.length)
      (n := 24 * (rest.length + 1)) rfl (by omega) (by omega) ▸ hm'

theorem isPow2_mul2 {n : Nat} : IsPow2 n → IsPow2 (n * 2) := by
  rintro ⟨e, rfl⟩
  exact ⟨e + 1, by rw [Nat.pow_succ]⟩

theorem isPow2_pos {n : Nat} : IsPow2 n → 0 < n := by
  rintro ⟨e, rfl⟩
  exact Nat.one_le_two_pow

theorem and_mask_pow2_toNat {x cap : BitVec 64} (hpow : IsPow2 cap.toNat) :
    (x &&& (cap - 1#64)).toNat = x.toNat % cap.toNat := by
  rcases hpow with ⟨e, he⟩
  have hpos : 0 < cap.toNat := he ▸ Nat.one_le_two_pow
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1 : (1 : Nat) % 2 ^ 64 = 1 := rfl
    rw [h1]
    omega
  rw [BitVec.toNat_and, hsub, he]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat e

theorem probeIdx_zero {cap : Nat} (hpow : IsPow2 cap) (hfit : cap < 2 ^ 64)
    (k : BitVec 64) :
    ((mapHashVal k) &&& (BitVec.ofNat 64 cap - 1#64)).toNat = probeIdx cap k 0 := by
  have hcap : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hm := and_mask_pow2_toNat (x := mapHashVal k) (cap := BitVec.ofNat 64 cap)
    (by rwa [hcap])
  rw [hcap] at hm
  rw [hm, probeIdx, Nat.add_zero]

theorem probeIdx_succ {cap : Nat} (hpow : IsPow2 cap) (hfit : cap < 2 ^ 64)
    (k : BitVec 64) (s : Nat) (idx : BitVec 64) (hidx : idx.toNat = probeIdx cap k s)
    (hidx_lt : idx.toNat < cap) :
    ((idx + 1#64) &&& (BitVec.ofNat 64 cap - 1#64)).toNat = probeIdx cap k (s + 1) := by
  have hcap : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hm := and_mask_pow2_toNat (x := idx + 1#64) (cap := BitVec.ofNat 64 cap)
    (by rwa [hcap])
  rw [hcap] at hm
  rw [hm, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (1 : Nat) % 2 ^ 64 = 1 := rfl
  have hsum : idx.toNat + 1 < 2 ^ 64 := by omega
  rw [h1, Nat.mod_eq_of_lt hsum, hidx]
  unfold probeIdx
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem probeIdx_inj {cap s t : Nat} (hpos : 0 < cap) (k : BitVec 64)
    (hs : s < cap) (ht : t < cap) (heq : probeIdx cap k s = probeIdx cap k t) : s = t := by
  unfold probeIdx at heq
  let b := (mapHashVal k).toNat % cap
  have hb : b < cap := Nat.mod_lt _ hpos
  have hmod : (b + s) % cap = (b + t) % cap := by
    have ha := heq
    rw [← Nat.mod_add_mod] at ha
    conv at ha => rhs; rw [← Nat.mod_add_mod]
    exact ha
  by_cases hcs : b + s < cap
  · by_cases hct : b + t < cap
    · rw [Nat.mod_eq_of_lt hcs, Nat.mod_eq_of_lt hct] at hmod; omega
    · rw [Nat.mod_eq_of_lt hcs, show (b + t) % cap = b + t - cap from by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod
      omega
  · by_cases hct : b + t < cap
    · rw [Nat.mod_eq_of_lt hct, show (b + s) % cap = b + s - cap from by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod
      omega
    · rw [show (b + s) % cap = b + s - cap from by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (b + t) % cap = b + t - cap from by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hmod
      omega

theorem exists_step_of_lt {cap : Nat} (hpos : 0 < cap) (k : BitVec 64) {i : Nat}
    (hi : i < cap) : ∃ s, s < cap ∧ probeIdx cap k s = i := by
  let b := (mapHashVal k).toNat % cap
  have hb : b < cap := Nat.mod_lt _ hpos
  let s := if b ≤ i then i - b else cap - b + i
  refine ⟨s, by dsimp [s]; split <;> omega, ?_⟩
  unfold probeIdx
  rw [← Nat.mod_add_mod]
  change (b + s) % cap = i
  dsimp [s]
  split
  · rw [show b + (i - b) = i by omega, Nat.mod_eq_of_lt hi]
  · rw [show b + (cap - b + i) = cap + i by omega, Nat.add_mod, Nat.mod_self,
      Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]

theorem countP_set_diff {α : Type} (p : α → Bool) (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) :
    (xs.set i v).countP p + (if p xs[i] then 1 else 0) =
      xs.countP p + (if p v then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]
      split <;> split <;> omega
    | succ i =>
      simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih hi'
      split <;> omega

theorem exists_empty_of_countUsed_lt {slots : List C0MapSlot}
    (hlt : countUsed slots < slots.length) :
    ∃ i, i < slots.length ∧ (slots.getD i default).state = mapEmpty := by
  induction slots with
  | nil => simp at hlt
  | cons s rest ih =>
    unfold countUsed at hlt
    simp only [List.countP_cons, List.length_cons] at hlt
    by_cases hs : s.state = mapEmpty
    · exact ⟨0, by simp, by simp [hs]⟩
    · have hb : decide (s.state ≠ mapEmpty) = true := decide_eq_true hs
      simp [hb] at hlt
      obtain ⟨j, hj, hst⟩ := ih (by unfold countUsed; omega)
      exact ⟨j + 1, by simp [hj], by simpa [List.getD] using hst⟩

theorem mapReallocLive_ne {live : AllocMap} {oldTbl newTbl : BitVec 64} {newCap : Nat}
    {q : BitVec 64} (hne1 : q ≠ oldTbl) (hne2 : q ≠ newTbl) :
    mapReallocLive live oldTbl newTbl newCap q = live q := by
  unfold mapReallocLive
  rw [AllocMap.insert_ne _ hne2]
  split
  · rfl
  · exact AllocMap.erase_ne _ hne1

theorem HashMap.At_to_region {mPtr tbl : BitVec 64} {len used cap bufCap : Nat}
    {slots : List C0MapSlot} {mdl : MapModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : HashMap.MemWf tbl len used cap bufCap slots mdl) (ht : tbl ≠ 0#64)
    (hm : (HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m) :
    (bytes mPtr
      ({ slots := tbl, len := BitVec.ofNat 64 len,
         used := BitVec.ofNat 64 used, cap := BitVec.ofNat 64 cap } : C0Map).toBytes ⋆
      region tbl bufCap ⋆ R) m := by
  let hdr : C0Map := {
    slots := tbl, len := BitVec.ofNat 64 len,
    used := BitVec.ofNat 64 used, cap := BitVec.ofNat 64 cap }
  unfold HashMap.MemWf at hwf
  rw [ite_eq_right ht] at hwf
  rcases hwf with ⟨_, _, _, _, _, h24c, _, hfit, hswf⟩
  have hlen : slots.length = cap := hswf.1
  unfold HashMap.At at hm
  rw [ite_eq_right ht] at hm
  have hm1 : (mapSlotArray tbl slots ⋆
      (bytes mPtr hdr.toBytes ⋆
        region (tbl + BitVec.ofNat 64 (24 * slots.length))
          (bufCap - 24 * slots.length) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hm2 : (region tbl (24 * slots.length) ⋆
      (bytes mPtr hdr.toBytes ⋆
        region (tbl + BitVec.ofNat 64 (24 * slots.length))
          (bufCap - 24 * slots.length) ⋆ R)) m :=
    sep_mono (fun _ hx => mapSlotArray_to_region (by rw [hlen]; omega) hx) hm1
  have hm3 : ((region tbl (24 * slots.length) ⋆
      region (tbl + BitVec.ofNat 64 (24 * slots.length)) (bufCap - 24 * slots.length)) ⋆
      (bytes mPtr hdr.toBytes ⋆ R)) m := sep_cast hm2 (by ac_rfl)
  have hbuf : 24 * slots.length + (bufCap - 24 * slots.length) = bufCap := by rw [hlen]; omega
  rw [region_merge_of_sum rfl hbuf (by omega)] at hm3
  exact sep_cast hm3 (by ac_rfl)

theorem SlotsModelWf_replicate_empty {cap : Nat} :
    SlotsModelWf (List.replicate cap { key := 0#64, val := 0#64, state := mapEmpty })
      0 0 cap mapEmptyModel := by
  let e : C0MapSlot := { key := 0#64, val := 0#64, state := mapEmpty }
  refine ⟨List.length_replicate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    left; simp [List.getD, hi]
  · simp [countOcc, List.countP_replicate, mapOcc, mapEmpty]
  · simp [countUsed, List.countP_replicate, mapEmpty]
  · intro i j hi hj _ hiocc
    simp [List.getD, hi, mapEmpty, mapOcc] at hiocc
  · intro i hi hiocc
    simp [List.getD, hi, mapEmpty, mapOcc] at hiocc
  · intro k v hmv
    simp [mapEmptyModel] at hmv

theorem getD_eq_getElem {α : Type} [Inhabited α] (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.getD i default = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem getD_set_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat} (hi : i < xs.length) (v : α) :
    (xs.set i v).getD i default = v := by
  rw [getD_eq_getElem _ (by simp [hi]), List.getElem_set_self]

theorem getD_set_ne {α : Type} [Inhabited α] (xs : List α) {i j : Nat} (hne : j ≠ i) (v : α) :
    (xs.set i v).getD j default = xs.getD j default := by
  by_cases hj : j < xs.length
  · rw [getD_eq_getElem _ (by simp [hj]), getD_eq_getElem _ hj, List.getElem_set_ne (by omega)]
  · have hj_set : ¬ j < (xs.set i v).length := by simp [hj]
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (Nat.le_of_not_lt hj_set)]

theorem mapSlotArray_split_idx (tbl : BitVec 64) (slots : List C0MapSlot) (k : Nat)
    (hk : k < slots.length) :
    mapSlotArray tbl slots =
      (slotCell (tbl + BitVec.ofNat 64 (24 * k)) (slots.getD k default) ⋆
        (mapSlotArray tbl (slots.take k) ⋆
          mapSlotArray (tbl + BitVec.ofNat 64 (24 * k + 24)) (slots.drop (k + 1)))) := by
  rw [getD_eq_getElem slots hk]
  exact mapSlotArray_isArray.split_mul tbl slots k hk

theorem mapSlotArray_set_idx (tbl : BitVec 64) (slots : List C0MapSlot) (v : C0MapSlot)
    (k : Nat) (hk : k < slots.length) :
    mapSlotArray tbl (slots.set k v) =
      (slotCell (tbl + BitVec.ofNat 64 (24 * k)) v ⋆
        (mapSlotArray tbl (slots.take k) ⋆
          mapSlotArray (tbl + BitVec.ofNat 64 (24 * k + 24)) (slots.drop (k + 1)))) :=
  mapSlotArray_isArray.split_replace_mul tbl slots v k hk

theorem mapSlotArray_append_one (tbl : BitVec 64) (slots : List C0MapSlot) (v : C0MapSlot) :
    mapSlotArray tbl (slots ++ [v]) =
      (mapSlotArray tbl slots ⋆ slotCell (tbl + BitVec.ofNat 64 (24 * slots.length)) v) := by
  rw [mapSlotArray_isArray.append, mapSlotArray_isArray.cons, mapSlotArray_isArray.nil, sep_emp]

theorem probeIdx_lt {cap : Nat} (hpos : 0 < cap) (k : BitVec 64) (s : Nat) :
    probeIdx cap k s < cap :=
  Nat.mod_lt _ hpos

theorem probe_cannot_exhaust {slots : List C0MapSlot} {used cap : Nat} {k : BitVec 64}
    (hlen : slots.length = cap) (hused : used = countUsed slots) (hlt : used < cap)
    (hno : ∀ t, t < cap → (slots.getD (probeIdx cap k t) default).state ≠ mapEmpty) :
    False := by
  obtain ⟨i, hi, hempty⟩ := exists_empty_of_countUsed_lt (by omega : countUsed slots < slots.length)
  obtain ⟨s, hs, hpeq⟩ := exists_step_of_lt (cap := cap) (by omega) k (by omega : i < cap)
  have hne := hno s hs
  rw [hpeq] at hne
  exact hne hempty

theorem mdl_none_of_miss {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {k : BitVec 64} {s : Nat}
    (_hs : s < cap) (hempty : (slots.getD (probeIdx cap k s) default).state = mapEmpty)
    (hno_hit : ∀ t, t < s →
      ¬ ((slots.getD (probeIdx cap k t) default).state = mapOcc ∧
         (slots.getD (probeIdx cap k t) default).key = k)) :
    mdl k = none := by
  cases hm : mdl k with
  | none => rfl
  | some v =>
    obtain ⟨s0, hs0, hocc0, hkey0, _, hne0⟩ := hwf.2.2.2.2.2.2 k v hm
    have hnot_lt : ¬ s < s0 := fun h => hne0 s h hempty
    have hneq : s0 ≠ s := fun heq => by
      subst heq
      rw [hempty] at hocc0
      exact absurd hocc0 (by decide)
    exact False.elim (hno_hit s0 (by omega) ⟨hocc0, hkey0⟩)

theorem mdl_some_of_occ {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {i : Nat} (hi : i < cap)
    (hocc : (slots.getD i default).state = mapOcc) :
    mdl (slots.getD i default).key = some (slots.getD i default).val :=
  hwf.2.2.2.2.2.1 i hi hocc

private theorem countP_set_bool_change {α : Type} [Inhabited α] (p : α → Bool) (xs : List α)
    {i : Nat} (hi : i < xs.length) (v : α) (b1 b2 : Bool)
    (h1 : p (xs.getD i default) = b1) (h2 : p v = b2) :
    (xs.set i v).countP p + (if b1 = true then 1 else 0) =
      xs.countP p + (if b2 = true then 1 else 0) := by
  have hdiff := countP_set_diff p xs hi v
  rw [← getD_eq_getElem xs hi, h1, h2] at hdiff
  exact hdiff

theorem countOcc_set_inc (slots : List C0MapSlot) {i : Nat} (hi : i < slots.length)
    (v : C0MapSlot) (hcur : (slots.getD i default).state ≠ mapOcc) (hv : v.state = mapOcc) :
    countOcc (slots.set i v) = countOcc slots + 1 := by
  have h := countP_set_bool_change (fun sl : C0MapSlot => decide (sl.state = mapOcc))
    slots hi v false true (decide_eq_false hcur) (decide_eq_true hv)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  unfold countOcc; omega

theorem countOcc_set_same (slots : List C0MapSlot) {i : Nat} (hi : i < slots.length)
    (v : C0MapSlot) (hcur : (slots.getD i default).state = mapOcc) (hv : v.state = mapOcc) :
    countOcc (slots.set i v) = countOcc slots := by
  have h := countP_set_bool_change (fun sl : C0MapSlot => decide (sl.state = mapOcc))
    slots hi v true true (decide_eq_true hcur) (decide_eq_true hv)
  simp only [↓reduceIte] at h
  unfold countOcc; omega

theorem countOcc_set_dec (slots : List C0MapSlot) {i : Nat} (hi : i < slots.length)
    (v : C0MapSlot) (hcur : (slots.getD i default).state = mapOcc) (hv : v.state ≠ mapOcc) :
    0 < countOcc slots ∧ countOcc (slots.set i v) = countOcc slots - 1 := by
  have h := countP_set_bool_change (fun sl : C0MapSlot => decide (sl.state = mapOcc))
    slots hi v true false (decide_eq_true hcur) (decide_eq_false hv)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  unfold countOcc; omega

theorem countUsed_set_inc (slots : List C0MapSlot) {i : Nat} (hi : i < slots.length)
    (v : C0MapSlot) (hcur : (slots.getD i default).state = mapEmpty) (hv : v.state ≠ mapEmpty) :
    countUsed (slots.set i v) = countUsed slots + 1 := by
  have h := countP_set_bool_change (fun sl : C0MapSlot => decide (sl.state ≠ mapEmpty))
    slots hi v false true (decide_eq_false (by rw [hcur]; decide)) (decide_eq_true hv)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  unfold countUsed; omega

theorem countUsed_set_same (slots : List C0MapSlot) {i : Nat} (hi : i < slots.length)
    (v : C0MapSlot) (hcur : (slots.getD i default).state ≠ mapEmpty) (hv : v.state ≠ mapEmpty) :
    countUsed (slots.set i v) = countUsed slots := by
  have h := countP_set_bool_change (fun sl : C0MapSlot => decide (sl.state ≠ mapEmpty))
    slots hi v true true (decide_eq_true hcur) (decide_eq_true hv)
  simp only [↓reduceIte] at h
  unfold countUsed; omega

theorem SlotsModelWf_insert_empty {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {k v : BitVec 64} {s : Nat}
    (hs : s < cap)
    (hnone : mdl k = none)
    (hempty : (slots.getD (probeIdx cap k s) default).state = mapEmpty)
    (hno : ∀ t, t < s → (slots.getD (probeIdx cap k t) default).state ≠ mapEmpty) :
    SlotsModelWf (slots.set (probeIdx cap k s) { key := k, val := v, state := mapOcc })
      (len + 1) (used + 1) cap (mapPutModel mdl k v) := by
  rcases hwf with ⟨hlen_s, hst, hlen_occ, hused_ne, hinj, hbk, hfw⟩
  have hpos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  let idx := probeIdx cap k s
  have hidx_lt : idx < cap := probeIdx_lt hpos k s
  have hidx_len : idx < slots.length := by omega
  let ns : C0MapSlot := { key := k, val := v, state := mapOcc }
  refine ⟨by simp [hlen_s], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases heq : i = idx
    · subst heq; rw [getD_set_eq _ hidx_len]; exact Or.inr (Or.inl rfl)
    · rw [getD_set_ne _ heq]; exact hst i hi
  · rw [countOcc_set_inc slots hidx_len ns (by rw [hempty]; decide) rfl, hlen_occ]
  · rw [countUsed_set_inc slots hidx_len ns hempty (by simp [ns, mapOcc, mapEmpty]), hused_ne]
  · intro i j hi hj hij hiocc hjocc
    by_cases hi_eq : i = idx
    · subst hi_eq
      rw [getD_set_eq _ hidx_len] at hiocc ⊢
      rw [getD_set_ne _ hij.symm] at hjocc ⊢
      intro hkeq
      have hbad := hbk j hj hjocc
      rw [← hkeq] at hbad
      rw [hnone] at hbad; cases hbad
    · by_cases hj_eq : j = idx
      · subst hj_eq
        rw [getD_set_ne _ hi_eq] at hiocc ⊢
        rw [getD_set_eq _ hidx_len] at hjocc ⊢
        intro hkeq
        have hbad := hbk i hi hiocc
        rw [hkeq] at hbad
        rw [hnone] at hbad; cases hbad
      · rw [getD_set_ne _ hi_eq] at hiocc ⊢
        rw [getD_set_ne _ hj_eq] at hjocc ⊢
        exact hinj i j hi hj hij hiocc hjocc
  · intro i hi hiocc
    by_cases heq : i = idx
    · subst heq; rw [getD_set_eq _ hidx_len]; simp [mapPutModel]
    · rw [getD_set_ne _ heq] at hiocc ⊢
      have hk_ne : (slots.getD i default).key ≠ k := fun hkeq => by
        have hbad := hbk i hi hiocc
        rw [hkeq, hnone] at hbad; cases hbad
      simp only [mapPutModel, ite_eq_right hk_ne]
      exact hbk i hi hiocc
  · intro k' v' hkv
    by_cases heq_k : k' = k
    · subst heq_k
      simp only [mapPutModel, ↓reduceIte, Option.some.injEq] at hkv
      subst hkv
      refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_eq _ hidx_len]
      · rw [getD_set_eq _ hidx_len]
      · rw [getD_set_eq _ hidx_len]
      · intro t ht
        have hne_pt : probeIdx cap k' t ≠ idx := fun peq =>
          absurd (probeIdx_inj hpos k' (by omega) hs peq) (by omega)
        rw [getD_set_ne _ hne_pt]
        exact hno t ht
    · simp only [mapPutModel, heq_k, ↓reduceIte] at hkv
      obtain ⟨s0, hs0, hocc0, hkey0, hval0, hne0⟩ := hfw k' v' hkv
      have hne_s0 : probeIdx cap k' s0 ≠ idx := fun peq => by
        rw [peq, hempty] at hocc0; exact absurd hocc0 (by decide)
      refine ⟨s0, hs0, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne _ hne_s0]; exact hocc0
      · rw [getD_set_ne _ hne_s0]; exact hkey0
      · rw [getD_set_ne _ hne_s0]; exact hval0
      · intro t ht
        by_cases hteq : probeIdx cap k' t = idx
        · rw [hteq, getD_set_eq _ hidx_len]; simp [mapOcc, mapEmpty]
        · rw [getD_set_ne _ hteq]; exact hne0 t ht

theorem SlotsModelWf_update_occ {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {k v : BitVec 64} {i : Nat}
    (hi : i < cap)
    (hocc : (slots.getD i default).state = mapOcc)
    (hkey : (slots.getD i default).key = k) :
    SlotsModelWf (slots.set i { key := k, val := v, state := mapOcc })
      len used cap (mapPutModel mdl k v) := by
  rcases hwf with ⟨hlen_s, hst, hlen_occ, hused_ne, hinj, hbk, hfw⟩
  have hi_len : i < slots.length := by omega
  let ns : C0MapSlot := { key := k, val := v, state := mapOcc }
  refine ⟨by simp [hlen_s], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases heq : j = i
    · subst heq; rw [getD_set_eq _ hi_len]; exact Or.inr (Or.inl rfl)
    · rw [getD_set_ne _ heq]; exact hst j hj
  · rw [countOcc_set_same slots hi_len ns hocc rfl, hlen_occ]
  · rw [countUsed_set_same slots hi_len ns (by rw [hocc]; decide) (by simp [ns, mapOcc, mapEmpty]),
      hused_ne]
  · intro a b ha hb hab haocc hbocc
    by_cases ha_eq : a = i
    · subst ha_eq; rw [getD_set_eq _ hi_len] at haocc ⊢
      rw [getD_set_ne _ hab.symm] at hbocc ⊢
      rw [← hkey]; exact hinj a b ha hb hab hocc hbocc
    · by_cases hb_eq : b = i
      · subst hb_eq; rw [getD_set_ne _ ha_eq] at haocc ⊢
        rw [getD_set_eq _ hi_len] at hbocc ⊢
        rw [← hkey]; exact hinj a b ha hb hab haocc hocc
      · rw [getD_set_ne _ ha_eq] at haocc ⊢; rw [getD_set_ne _ hb_eq] at hbocc ⊢
        exact hinj a b ha hb hab haocc hbocc
  · intro j hj hjocc
    by_cases heq : j = i
    · subst heq; rw [getD_set_eq _ hi_len]; simp [mapPutModel]
    · rw [getD_set_ne _ heq] at hjocc ⊢
      have hne_k : (slots.getD j default).key ≠ k := by
        rw [← hkey]; exact hinj j i hj hi heq hjocc hocc
      simp only [mapPutModel, ite_eq_right hne_k]
      exact hbk j hj hjocc
  · intro k' v' hkv
    by_cases heq_k : k' = k
    · subst heq_k
      simp only [mapPutModel, ↓reduceIte, Option.some.injEq] at hkv
      subst hkv
      have hmdl_old := hbk i hi hocc
      rw [hkey] at hmdl_old
      obtain ⟨s0, hs0, hocc0, hkey0, _, hne0⟩ := hfw k' _ hmdl_old
      have hidx_eq : probeIdx cap k' s0 = i := by
        by_cases heq_i : probeIdx cap k' s0 = i
        · exact heq_i
        · exact False.elim
            (hinj _ i (probeIdx_lt (by omega) k' s0) hi heq_i hocc0 hocc (hkey0.trans hkey.symm))
      refine ⟨s0, hs0, ?_, ?_, ?_, ?_⟩
      · rw [hidx_eq, getD_set_eq _ hi_len]
      · rw [hidx_eq, getD_set_eq _ hi_len]
      · rw [hidx_eq, getD_set_eq _ hi_len]
      · intro t ht
        have hne_pt : probeIdx cap k' t ≠ i := fun peq =>
          absurd (probeIdx_inj (by omega) k' (by omega) hs0 (peq.trans hidx_eq.symm)) (by omega)
        rw [getD_set_ne _ hne_pt]; exact hne0 t ht
    · simp only [mapPutModel, heq_k, ↓reduceIte] at hkv
      obtain ⟨s0, hs0, hocc0, hkey0, hval0, hne0⟩ := hfw k' v' hkv
      have hne_i : probeIdx cap k' s0 ≠ i := fun peq => by
        rw [peq, hkey] at hkey0; exact heq_k hkey0.symm
      refine ⟨s0, hs0, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne _ hne_i]; exact hocc0
      · rw [getD_set_ne _ hne_i]; exact hkey0
      · rw [getD_set_ne _ hne_i]; exact hval0
      · intro t ht
        by_cases hteq : probeIdx cap k' t = i
        · rw [hteq, getD_set_eq _ hi_len]; simp [mapOcc, mapEmpty]
        · rw [getD_set_ne _ hteq]; exact hne0 t ht

theorem SlotsModelWf_insert_tomb {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {k v : BitVec 64} {st : Nat}
    (hst_lt : st < cap)
    (hnone : mdl k = none)
    (htomb : (slots.getD (probeIdx cap k st) default).state = mapTomb)
    (hno_empty : ∀ t, t < st → (slots.getD (probeIdx cap k t) default).state ≠ mapEmpty) :
    SlotsModelWf (slots.set (probeIdx cap k st) { key := k, val := v, state := mapOcc })
      (len + 1) used cap (mapPutModel mdl k v) := by
  rcases hwf with ⟨hlen_s, hst, hlen_occ, hused_ne, hinj, hbk, hfw⟩
  have hpos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hst_lt
  let ft := probeIdx cap k st
  have hft_lt : ft < cap := probeIdx_lt hpos k st
  have hft_len : ft < slots.length := by omega
  let ns : C0MapSlot := { key := k, val := v, state := mapOcc }
  refine ⟨by simp [hlen_s], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases heq : i = ft
    · subst heq; rw [getD_set_eq _ hft_len]; exact Or.inr (Or.inl rfl)
    · rw [getD_set_ne _ heq]; exact hst i hi
  · rw [countOcc_set_inc slots hft_len ns (by rw [htomb]; decide) rfl, hlen_occ]
  · rw [countUsed_set_same slots hft_len ns (by rw [htomb]; decide)
        (by simp [ns, mapOcc, mapEmpty]), hused_ne]
  · intro a b ha hb hab haocc hbocc
    by_cases ha_eq : a = ft
    · subst ha_eq; rw [getD_set_eq _ hft_len] at haocc ⊢
      rw [getD_set_ne _ hab.symm] at hbocc ⊢
      intro hkeq
      have hbad := hbk b hb hbocc
      rw [← hkeq, hnone] at hbad; cases hbad
    · by_cases hb_eq : b = ft
      · subst hb_eq; rw [getD_set_ne _ ha_eq] at haocc ⊢
        rw [getD_set_eq _ hft_len] at hbocc ⊢
        intro hkeq
        have hbad := hbk a ha haocc
        rw [hkeq, hnone] at hbad; cases hbad
      · rw [getD_set_ne _ ha_eq] at haocc ⊢; rw [getD_set_ne _ hb_eq] at hbocc ⊢
        exact hinj a b ha hb hab haocc hbocc
  · intro i hi hiocc
    by_cases heq : i = ft
    · subst heq; rw [getD_set_eq _ hft_len]; simp [mapPutModel]
    · rw [getD_set_ne _ heq] at hiocc ⊢
      have hk_ne : (slots.getD i default).key ≠ k := fun hkeq => by
        have hbad := hbk i hi hiocc; rw [hkeq, hnone] at hbad; cases hbad
      simp only [mapPutModel, ite_eq_right hk_ne]
      exact hbk i hi hiocc
  · intro k' v' hkv
    by_cases heq_k : k' = k
    · subst heq_k
      simp only [mapPutModel, ↓reduceIte, Option.some.injEq] at hkv
      subst hkv
      refine ⟨st, hst_lt, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_eq _ hft_len]
      · rw [getD_set_eq _ hft_len]
      · rw [getD_set_eq _ hft_len]
      · intro t ht
        have hne_pt : probeIdx cap k' t ≠ ft := fun peq =>
          absurd (probeIdx_inj hpos k' (by omega) hst_lt peq) (by omega)
        rw [getD_set_ne _ hne_pt]; exact hno_empty t ht
    · simp only [mapPutModel, heq_k, ↓reduceIte] at hkv
      obtain ⟨s0, hs0, hocc0, hkey0, hval0, hne0⟩ := hfw k' v' hkv
      have hne_ft : probeIdx cap k' s0 ≠ ft := fun peq => by
        rw [peq, htomb] at hocc0; exact absurd hocc0 (by decide)
      refine ⟨s0, hs0, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne _ hne_ft]; exact hocc0
      · rw [getD_set_ne _ hne_ft]; exact hkey0
      · rw [getD_set_ne _ hne_ft]; exact hval0
      · intro t ht
        by_cases hteq : probeIdx cap k' t = ft
        · rw [hteq, getD_set_eq _ hft_len]; simp [mapOcc, mapEmpty]
        · rw [getD_set_ne _ hteq]; exact hne0 t ht

theorem SlotsModelWf_del_occ {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (hwf : SlotsModelWf slots len used cap mdl) {k : BitVec 64} {i : Nat}
    (hi : i < cap)
    (hocc : (slots.getD i default).state = mapOcc)
    (hkey : (slots.getD i default).key = k) :
    0 < len ∧
    SlotsModelWf
      (slots.set i { (slots.getD i default) with state := mapTomb })
      (len - 1) used cap (mapDelModel mdl k) := by
  rcases hwf with ⟨hlen_s, hst, hlen_occ, hused_ne, hinj, hbk, hfw⟩
  have hi_len : i < slots.length := by omega
  let ns : C0MapSlot := { (slots.getD i default) with state := mapTomb }
  obtain ⟨hpos_occ, hdec_occ⟩ :=
    countOcc_set_dec slots hi_len ns hocc (by simp [ns, mapTomb, mapOcc])
  refine ⟨by omega, by simp [hlen_s], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases heq : j = i
    · subst heq; rw [getD_set_eq _ hi_len]; exact Or.inr (Or.inr rfl)
    · rw [getD_set_ne _ heq]; exact hst j hj
  · rw [hdec_occ, hlen_occ]
  · rw [countUsed_set_same slots hi_len ns (by rw [hocc]; decide) (by simp [ns, mapTomb, mapEmpty]),
      hused_ne]
  · intro a b ha hb hab haocc hbocc
    have ha_ne : a ≠ i := fun h => by
      subst h; rw [getD_set_eq _ hi_len] at haocc; simp [mapTomb, mapOcc] at haocc
    have hb_ne : b ≠ i := fun h => by
      subst h; rw [getD_set_eq _ hi_len] at hbocc; simp [mapTomb, mapOcc] at hbocc
    rw [getD_set_ne _ ha_ne] at haocc ⊢
    rw [getD_set_ne _ hb_ne] at hbocc ⊢
    exact hinj a b ha hb hab haocc hbocc
  · intro j hj hjocc
    have hj_ne : j ≠ i := fun h => by
      subst h; rw [getD_set_eq _ hi_len] at hjocc; simp [mapTomb, mapOcc] at hjocc
    rw [getD_set_ne _ hj_ne] at hjocc ⊢
    have hne_k : (slots.getD j default).key ≠ k := by
      rw [← hkey]; exact hinj j i hj hi hj_ne hjocc hocc
    simp only [mapDelModel, ite_eq_right hne_k]
    exact hbk j hj hjocc
  · intro k' v' hkv
    by_cases heq_k : k' = k
    · subst heq_k; simp [mapDelModel] at hkv
    · simp only [mapDelModel, heq_k, ↓reduceIte] at hkv
      obtain ⟨s0, hs0, hocc0, hkey0, hval0, hne0⟩ := hfw k' v' hkv
      have hne_i : probeIdx cap k' s0 ≠ i := fun peq => by
        rw [peq, hkey] at hkey0; exact heq_k hkey0.symm
      refine ⟨s0, hs0, ?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne _ hne_i]; exact hocc0
      · rw [getD_set_ne _ hne_i]; exact hkey0
      · rw [getD_set_ne _ hne_i]; exact hval0
      · intro t ht
        by_cases hteq : probeIdx cap k' t = i
        · rw [hteq, getD_set_eq _ hi_len]; simp [mapTomb, mapEmpty]
        · rw [getD_set_ne _ hteq]; exact hne0 t ht

theorem rehashPrefixModel_eq_some_iff (slots : List C0MapSlot) (cap : Nat)
    (huniq : ∀ i j, i < cap → j < cap → i ≠ j →
      (slots.getD i default).state = mapOcc → (slots.getD j default).state = mapOcc →
      (slots.getD i default).key ≠ (slots.getD j default).key) :
    ∀ n ≤ cap, ∀ k v,
      rehashPrefixModel slots n k = some v ↔
        ∃ i, i < n ∧ (slots.getD i default).state = mapOcc ∧
          (slots.getD i default).key = k ∧ (slots.getD i default).val = v := by
  intro n
  induction n with
  | zero =>
    intro _ k v
    simp [rehashPrefixModel, mapEmptyModel]
  | succ n ih =>
    intro hn k v
    have ihn := ih (Nat.le_trans (Nat.le_succ _) hn)
    dsimp only [rehashPrefixModel]
    by_cases hocc : (slots.getD n default).state = mapOcc
    · rw [ite_eq_left hocc]
      by_cases hkeq : k = (slots.getD n default).key
      · subst hkeq
        simp only [mapPutModel, ↓reduceIte, Option.some.injEq]
        constructor
        · intro hveq
          exact ⟨n, Nat.lt_succ_self n, hocc, rfl, hveq⟩
        · rintro ⟨i, hi, hiocc, hikey, hival⟩
          have heq_n : i = n := by
            by_cases h : i = n
            · exact h
            · exact False.elim (huniq i n (by omega) (by omega) h hiocc hocc hikey)
          subst heq_n; exact hival
      · simp only [mapPutModel, hkeq, ↓reduceIte]
        rw [ihn]
        constructor
        · rintro ⟨i, hi, hiocc, hikey, hival⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hiocc, hikey, hival⟩
        · rintro ⟨i, hi, hiocc, hikey, hival⟩
          have hne_n : i ≠ n := fun h => hkeq (by subst h; exact hikey.symm)
          exact ⟨i, by omega, hiocc, hikey, hival⟩
    · rw [ite_eq_right hocc]
      rw [ihn]
      constructor
      · rintro ⟨i, hi, hiocc, hikey, hival⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hiocc, hikey, hival⟩
      · rintro ⟨i, hi, hiocc, hikey, hival⟩
        have hne_n : i ≠ n := fun h => hocc (by subst h; exact hiocc)
        exact ⟨i, by omega, hiocc, hikey, hival⟩

theorem rehashPrefixModel_none_of_occ {slots : List C0MapSlot} {len used cap : Nat}
    {mdl : MapModel} (hwf : SlotsModelWf slots len used cap mdl) {j : Nat} (hj : j < cap)
    (hocc : (slots.getD j default).state = mapOcc) :
    rehashPrefixModel slots j (slots.getD j default).key = none := by
  cases hm : rehashPrefixModel slots j (slots.getD j default).key with
  | none => rfl
  | some v =>
    obtain ⟨i, hi, hiocc, hikey, _⟩ :=
      (rehashPrefixModel_eq_some_iff slots cap hwf.2.2.2.2.1 j (Nat.le_of_lt hj)
        (slots.getD j default).key v).mp hm
    exact absurd hikey (hwf.2.2.2.2.1 i j (by omega) hj (by omega) hiocc hocc)

theorem rehashPrefixModel_full_eq {slots : List C0MapSlot} {len used cap : Nat}
    {mdl : MapModel} (hwf : SlotsModelWf slots len used cap mdl) :
    rehashPrefixModel slots cap = mdl := by
  funext k
  cases hm : mdl k with
  | none =>
    cases hp : rehashPrefixModel slots cap k with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, hiocc, hikey, _⟩ :=
        (rehashPrefixModel_eq_some_iff slots cap hwf.2.2.2.2.1 cap (Nat.le_refl _) k v).mp hp
      have hbad := hwf.2.2.2.2.2.1 i hi hiocc
      rw [hikey, hm] at hbad; cases hbad
  | some v =>
    obtain ⟨s, hs, hocc, hkey, hval, _⟩ := hwf.2.2.2.2.2.2 k v hm
    have hpos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
    exact (rehashPrefixModel_eq_some_iff slots cap hwf.2.2.2.2.1 cap (Nat.le_refl _) k v).mpr
      ⟨probeIdx cap k s, probeIdx_lt hpos k s, hocc, hkey, hval⟩

theorem list_take_succ_append {α : Type} [Inhabited α] (xs : List α) {j : Nat}
    (hj : j < xs.length) :
    xs.take (j + 1) = xs.take j ++ [xs.getD j default] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.length_cons] at hj
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.take_succ_cons, ih hj', List.cons_append, List.getD, List.getElem?_cons_succ]

theorem countOcc_take_le (slots : List C0MapSlot) (j : Nat) :
    countOcc (slots.take j) ≤ countOcc slots := by
  unfold countOcc
  induction slots generalizing j with
  | nil => simp
  | cons s rest ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons, List.countP_cons]
      have hsub := ih j
      split <;> omega

theorem countOcc_take_succ (slots : List C0MapSlot) {j : Nat} (hj : j < slots.length) :
    countOcc (slots.take (j + 1)) =
      countOcc (slots.take j) +
        if (slots.getD j default).state = mapOcc then 1 else 0 := by
  rw [list_take_succ_append slots hj]
  unfold countOcc
  rw [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
  by_cases h : (slots.getD j default).state = mapOcc
  · simp
  · simp

theorem specs_sigs : specs.map SpecEntry.sig = c0_map_fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

end

@[expose] public section

/-! ## 6. Exposed Pure Model & Spatial Helpers -/

def emptyMapSlot : C0MapSlot :=
  { key := 0#64, val := 0#64, state := mapEmpty }

abbrev mapHdr (tbl : BitVec 64) (len used cap : Nat) : C0Map :=
  { slots := tbl, len := BitVec.ofNat 64 len,
    used := BitVec.ofNat 64 used, cap := BitVec.ofNat 64 cap }

abbrev mapTail (tbl : BitVec 64) (slots : List C0MapSlot) (bufCap : Nat) : Mem 64 → Prop :=
  region (tbl + BitVec.ofNat 64 (24 * slots.length)) (bufCap - 24 * slots.length)

def loadTarget (len : Nat) : Nat := ((len + 1) * 4 + 2) / 3

/-- Generic power-of-two doubling loop up to `min target mapMaxCap`. -/
def rcapPow2Loop (cur target : Nat) : Nat :=
  if _ : target ≤ cur then cur
  else if cur = 0 then cur
  else if mapMaxCap ≤ cur then cur
  else rcapPow2Loop (2 * cur) target
termination_by mapMaxCap - cur

def nextTombStep (s st : Nat) (state : BitVec 64) : Nat :=
  if st < s then st else if state = mapTomb then s else s + 1

end

public section

theorem loadTarget_iff (len cur : Nat) :
    (len + 1) * 4 ≤ cur * 3 ↔ loadTarget len ≤ cur := by
  unfold loadTarget; omega

theorem bv64_mul24_ofNat_eq {k : Nat} (hk : 24 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * 24#64 = BitVec.ofNat 64 (24 * k) := by
  have hk2 : k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, Nat.mul_comm]

theorem bv64_mul2_ofNat_eq {k : Nat} (hk : 2 * k < 2 ^ 64) :
    BitVec.ofNat 64 k * (2 : BitVec 64) = BitVec.ofNat 64 (2 * k) := by
  have hk2 : k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, Nat.mul_comm]

theorem bv64_add1_ofNat_eq {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by
  have hk2 : k < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2,
    show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem bv64_sub1_ofNat_eq {k : Nat} (hpos : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
  have hbv : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbv]; exact hpos)),
    hbv, show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem bv64_probe_zero {cap : Nat} (hpow : IsPow2 cap) (hfit : cap < 2 ^ 64)
    (k : BitVec 64) :
    BitVec.ofNat 64 (probeIdx cap k 0) = (mapHashVal k) &&& (BitVec.ofNat 64 cap - 1) := by
  have hpos := isPow2_pos hpow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := probeIdx_lt hpos k 0; omega),
    show (1 : BitVec 64) = 1#64 from rfl, probeIdx_zero hpow hfit k]

theorem bv64_probe_succ {cap : Nat} (hpow : IsPow2 cap) (hfit : cap < 2 ^ 64)
    (k : BitVec 64) (s : Nat) :
    ((BitVec.ofNat 64 (probeIdx cap k s) + (1 : BitVec 64)) &&& (BitVec.ofNat 64 cap - 1)) =
      BitVec.ofNat 64 (probeIdx cap k (s + 1)) := by
  have hpos := isPow2_pos hpow
  have hlt := probeIdx_lt hpos k s
  have hbv : (BitVec.ofNat 64 (probeIdx cap k s)).toNat = probeIdx cap k s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [show (1 : BitVec 64) = 1#64 from rfl,
    probeIdx_succ hpow hfit k s _ hbv (by rw [hbv]; exact hlt),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := probeIdx_lt hpos k (s + 1); omega)]

theorem pow2_lt_max_double_le {cur t : Nat} (hpow : IsPow2 cur)
    (hlt : cur < t) (ht : t ≤ mapMaxCap) : 2 * cur ≤ mapMaxCap := by
  rcases hpow with ⟨e, rfl⟩
  have h58 : mapMaxCap = 2 ^ 58 := rfl
  rw [h58] at ht ⊢
  have he : e < 58 := by
    by_cases h58le : 58 ≤ e
    · have : 2 ^ 58 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h58le; omega
    · omega
  rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rcapPow2Loop_ge {cur target : Nat} (h : target ≤ cur) :
    rcapPow2Loop cur target = cur := by
  unfold rcapPow2Loop; simp [h]

theorem rcapPow2Loop_step {cur target : Nat} (hlt : cur < target) (hpos : 0 < cur)
    (hlt_max : cur < mapMaxCap) :
    rcapPow2Loop cur target = rcapPow2Loop (2 * cur) target := by
  conv => lhs; unfold rcapPow2Loop
  simp [Nat.not_le_of_lt hlt, Nat.ne_of_gt hpos, Nat.not_le_of_lt hlt_max]

private theorem rcapPow2Loop_at_max (target : Nat) :
    rcapPow2Loop mapMaxCap target = mapMaxCap := by
  unfold rcapPow2Loop
  by_cases h : target ≤ mapMaxCap
  · simp [h]
  · simp [h, show mapMaxCap ≠ 0 by decide]

private theorem rcapPow2Loop_bounds_aux :
    ∀ (n cur target : Nat), mapMaxCap - cur ≤ n → IsPow2 cur → mapMinCap ≤ cur →
    cur ≤ mapMaxCap →
    IsPow2 (rcapPow2Loop cur target) ∧ mapMinCap ≤ rcapPow2Loop cur target ∧
    rcapPow2Loop cur target ≤ mapMaxCap ∧ cur ≤ rcapPow2Loop cur target ∧
    (target ≤ mapMaxCap →
      target ≤ rcapPow2Loop cur target ∧ rcapPow2Loop cur target ≤ max cur (2 * target)) ∧
    (mapMaxCap < target → rcapPow2Loop cur target = mapMaxCap)
  | 0, cur, target, hn, hpow, hmin, hmax => by
      have heq : cur = mapMaxCap := by omega
      subst heq; rw [rcapPow2Loop_at_max]
      refine ⟨hpow, hmin, hmax, Nat.le_refl _, fun ht => ⟨ht, Nat.le_max_left _ _⟩, fun _ => rfl⟩
  | n + 1, cur, target, hn, hpow, hmin, hmax => by
      by_cases h1 : target ≤ cur
      · rw [rcapPow2Loop_ge h1]
        exact ⟨hpow, hmin, hmax, Nat.le_refl _, fun _ => ⟨h1, Nat.le_max_left _ _⟩,
          fun hgt => absurd hgt (by omega)⟩
      · have hlt : cur < target := Nat.lt_of_not_le h1
        have hpos : 0 < cur := by unfold mapMinCap at hmin; omega
        by_cases hce : mapMaxCap ≤ cur
        · have heq : cur = mapMaxCap := by omega
          subst heq; rw [rcapPow2Loop_at_max]
          exact ⟨hpow, hmin, hmax, Nat.le_refl _, fun ht => absurd ht (by omega), fun _ => rfl⟩
        · have hlt_max : cur < mapMaxCap := Nat.lt_of_not_le hce
          rw [rcapPow2Loop_step hlt hpos hlt_max]
          have h2le : 2 * cur ≤ mapMaxCap := pow2_lt_max_double_le hpow hlt_max (Nat.le_refl _)
          have h2pow : IsPow2 (2 * cur) := by rw [Nat.mul_comm]; exact isPow2_mul2 hpow
          have ⟨a, b, c, d, e, f⟩ :=
            rcapPow2Loop_bounds_aux n (2 * cur) target (by omega) h2pow (by omega) h2le
          exact ⟨a, b, c, by omega, fun ht => ⟨(e ht).1, by omega⟩, f⟩

theorem rcapPow2Loop_bounds {cur target : Nat} (hpow : IsPow2 cur) (hmin : mapMinCap ≤ cur)
    (hmax : cur ≤ mapMaxCap) :
    IsPow2 (rcapPow2Loop cur target) ∧ mapMinCap ≤ rcapPow2Loop cur target ∧
    rcapPow2Loop cur target ≤ mapMaxCap ∧ cur ≤ rcapPow2Loop cur target ∧
    (target ≤ mapMaxCap →
      target ≤ rcapPow2Loop cur target ∧ rcapPow2Loop cur target ≤ max cur (2 * target)) ∧
    (mapMaxCap < target → rcapPow2Loop cur target = mapMaxCap) :=
  rcapPow2Loop_bounds_aux (mapMaxCap - cur) cur target (Nat.le_refl _) hpow hmin hmax

theorem mapReallocLive_insert_erase_ne (live : AllocMap) {tbl p2 : BitVec 64}
    (bufCap2 : Nat) (hne : p2 ≠ tbl) (htbl0 : tbl ≠ 0#64) :
    (live.insert p2 bufCap2).erase tbl = mapReallocLive live tbl p2 bufCap2 := by
  funext q
  unfold mapReallocLive AllocMap.insert AllocMap.erase
  by_cases hqt : q = tbl
  · simp [htbl0, hqt, hne.symm]
  · by_cases hqp : q = p2
    · subst hqp; simp [hqt]
    · simp [htbl0, hqt, hqp]

theorem HashMap.MemWf_len_cap_le {tbl : BitVec 64} {len used cap bufCap : Nat}
    {slots : List C0MapSlot} {mdl : MapModel}
    (h : HashMap.MemWf tbl len used cap bufCap slots mdl) :
    len ≤ mapMaxCap ∧ cap ≤ mapMaxCap ∧ len ≤ used := by
  by_cases ht0 : tbl = 0#64
  · simp only [HashMap.MemWf, ht0, ↓reduceIte] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, _⟩; decide
  · simp only [HashMap.MemWf, ht0, ↓reduceIte] at h
    rcases h with ⟨_, _, hmax, hlu, hload, _⟩; omega

theorem rehash_carve_slot {p2 : BitVec 64} {rcap bufCap2 i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < rcap) (h24 : 24 * rcap ≤ bufCap2)
    (hbb : p2.toNat + bufCap2 < 2 ^ 64)
    (hm : (region (p2 + BitVec.ofNat 64 (24 * i)) (bufCap2 - 24 * i) ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 24 ∧
      (bytes (p2 + BitVec.ofNat 64 (24 * i)) bs ⋆
        region (p2 + BitVec.ofNat 64 (24 * (i + 1))) (bufCap2 - 24 * (i + 1)) ⋆ R) m := by
  have hsp :
      region (p2 + BitVec.ofNat 64 (24 * i)) (bufCap2 - 24 * i) =
        (region (p2 + BitVec.ofNat 64 (24 * i)) 24 ⋆
         region (p2 + BitVec.ofNat 64 (24 * (i + 1))) (bufCap2 - 24 * (i + 1))) := by
    have h1 := region_split_eq (a := p2 + BitVec.ofNat 64 (24 * i)) (n1 := 24)
      (n2 := bufCap2 - 24 * (i + 1)) (n := bufCap2 - 24 * i) (by omega) (by omega)
    rw [ptr_add_ofNat_assoc, show 24 * i + 24 = 24 * (i + 1) by omega] at h1; exact h1
  rw [hsp] at hm
  have hm1 : (region (p2 + BitVec.ofNat 64 (24 * i)) 24 ⋆
      (region (p2 + BitVec.ofNat 64 (24 * (i + 1))) (bufCap2 - 24 * (i + 1)) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨bs, hlen, hm_ba⟩ := region_to_byteArr_frame (by decide) hm1
  rw [byteArr_eq_bytes _ bs (by omega)] at hm_ba
  exact ⟨bs, hlen, sep_cast hm_ba (by ac_rfl)⟩

theorem HashMap.At_split_slot {mPtr tbl : BitVec 64} {len used cap bufCap k : Nat}
    {slots : List C0MapSlot} {R : Mem 64 → Prop} {m : Mem 64}
    (ht : tbl ≠ 0#64) (hlen : slots.length = cap) (hk : k < cap)
    (hm : (HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) m) :
    (bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      bytes (tbl + BitVec.ofNat 64 (24 * k)) (slots.getD k default).toBytes ⋆
      mapSlotArray tbl (slots.take k) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * k + 24)) (slots.drop (k + 1)) ⋆
      region (tbl + BitVec.ofNat 64 (24 * cap)) (bufCap - 24 * cap) ⋆ R) m := by
  unfold HashMap.At at hm
  rw [ite_eq_right ht, hlen, mapSlotArray_split_idx tbl slots k (by omega)] at hm
  unfold slotCell at hm; exact sep_cast hm (by ac_rfl)

theorem HashMap.At_repack_slot {mPtr tbl : BitVec 64} {len' used' cap bufCap k : Nat}
    {slots : List C0MapSlot} {ns : C0MapSlot} {R : Mem 64 → Prop} {m : Mem 64}
    (ht : tbl ≠ 0#64) (hlen : slots.length = cap) (hk : k < cap)
    (hm : (bytes mPtr (mapHdr tbl len' used' cap).toBytes ⋆
      bytes (tbl + BitVec.ofNat 64 (24 * k)) ns.toBytes ⋆
      mapSlotArray tbl (slots.take k) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * k + 24)) (slots.drop (k + 1)) ⋆
      region (tbl + BitVec.ofNat 64 (24 * cap)) (bufCap - 24 * cap) ⋆ R) m) :
    (HashMap.At mPtr tbl len' used' cap bufCap (slots.set k ns) ⋆ R) m := by
  unfold HashMap.At
  rw [ite_eq_right ht, List.length_set, hlen, mapSlotArray_set_idx tbl slots ns k (by omega)]
  unfold slotCell; exact sep_cast hm (by ac_rfl)

theorem list_take_set_of_lt {α : Type} (xs : List α) (i j : Nat) (v : α) :
    (xs.set i v).take j = (xs.take j).set i v := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set]
  · intro k hk₁ hk₂
    simp only [List.getElem_take, List.getElem_set]

theorem list_drop_set_of_le {α : Type} (xs : List α) {i j : Nat} (h : i < j) (v : α) :
    (xs.set i v).drop j = xs.drop j := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_set]
  · intro k hk₁ hk₂
    simp only [List.getElem_drop, List.getElem_set]
    split
    · exact False.elim (by omega)
    · rfl

theorem mapSlotArray_extract2 (tbl : BitVec 64) (slots : List C0MapSlot)
    {i j : Nat} (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j) :
    ∃ Q : Mem 64 → Prop,
      (mapSlotArray tbl slots =
        (slotCell (tbl + BitVec.ofNat 64 (24 * i)) (slots.getD i default) ⋆
         slotCell (tbl + BitVec.ofNat 64 (24 * j)) (slots.getD j default) ⋆ Q)) ∧
      ∀ ns : C0MapSlot,
        (slotCell (tbl + BitVec.ofNat 64 (24 * i)) ns ⋆
         slotCell (tbl + BitVec.ofNat 64 (24 * j)) (slots.getD j default) ⋆ Q) =
        mapSlotArray tbl (slots.set i ns) := by
  by_cases hij : i < j
  · have hsp1 := mapSlotArray_split_idx tbl slots j hj
    have hsp2 := mapSlotArray_split_idx tbl (slots.take j) i (by simp [List.length_take]; omega)
    have hgi : (slots.take j).getD i default = slots.getD i default := by
      rw [getD_eq_getElem (slots.take j) (by simp [List.length_take]; omega),
        List.getElem_take, ← getD_eq_getElem slots hi]
    refine ⟨mapSlotArray tbl ((slots.take j).take i) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * i + 24)) ((slots.take j).drop (i + 1)) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * j + 24)) (slots.drop (j + 1)), ?_, fun ns => ?_⟩
    · rw [hsp1, hsp2, hgi]
      funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩
    · have hsp3 := mapSlotArray_split_idx tbl (slots.set i ns) j (by rw [List.length_set]; exact hj)
      have hsp4 := mapSlotArray_set_idx tbl (slots.take j) ns i (by simp; omega)
      have hgj : (slots.set i ns).getD j default = slots.getD j default := by
        rw [getD_eq_getElem (slots.set i ns) (by rw [List.length_set]; exact hj),
          List.getElem_set_ne (by omega), ← getD_eq_getElem slots hj]
      rw [hsp3, list_take_set_of_lt slots i j, list_drop_set_of_le slots (Nat.lt_succ_of_lt hij),
        hgj, hsp4]
      funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩
  · have hji : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hij) hne.symm
    have hsp1 := mapSlotArray_split_idx tbl slots i hi
    have hsp2 := mapSlotArray_split_idx tbl (slots.take i) j (by simp [List.length_take]; omega)
    have hgj : (slots.take i).getD j default = slots.getD j default := by
      rw [getD_eq_getElem (slots.take i) (by simp [List.length_take]; omega),
        List.getElem_take, ← getD_eq_getElem slots hj]
    refine ⟨mapSlotArray tbl ((slots.take i).take j) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * j + 24)) ((slots.take i).drop (j + 1)) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * i + 24)) (slots.drop (i + 1)), ?_, fun ns => ?_⟩
    · rw [hsp1, hsp2, hgj]
      funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩
    · rw [mapSlotArray_set_idx tbl slots ns i hi, hsp2, hgj]
      funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

theorem rehash_old_slots_to_region {mPtr tbl p2 : BitVec 64}
    {len used cap bufCap rcap2 bufCap2 : Nat}
    {slots nslots : List C0MapSlot} {R1 R2 : Mem 64 → Prop} {mlj : Mem 64}
    (hlen : slots.length = cap) (h24c : 24 * cap ≤ bufCap) (hbb : bufCap ≤ 2 ^ 64)
    (hcm : cap ≤ mapMaxCap)
    (hm_j : (mapSlotArray p2 nslots ⋆ mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
      R1 ⋆ bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap ⋆ R2) mlj) :
    (R1 ⋆ region tbl bufCap ⋆ (mapSlotArray p2 nslots ⋆
      mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R2)) mlj := by
  have ha : (mapSlotArray tbl slots ⋆ (mapTail tbl slots bufCap ⋆
      (mapSlotArray p2 nslots ⋆ mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
       R1 ⋆ bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R2))) mlj :=
    sep_cast hm_j (by ac_rfl)
  have hb : (region tbl (24 * slots.length) ⋆ (mapTail tbl slots bufCap ⋆
      (mapSlotArray p2 nslots ⋆ mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
       R1 ⋆ bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R2))) mlj :=
    sep_mono (fun _ hx =>
      mapSlotArray_to_region (by rw [hlen]; unfold mapMaxCap at hcm; omega) hx) ha
  dsimp only [mapTail] at hb ⊢
  rw [hlen] at hb
  have hc : ((region tbl (24 * cap) ⋆
      region (tbl + BitVec.ofNat 64 (24 * cap)) (bufCap - 24 * cap)) ⋆
      (mapSlotArray p2 nslots ⋆
       region (p2 + BitVec.ofNat 64 (24 * (List.replicate rcap2 emptyMapSlot).length))
         (bufCap2 - 24 * (List.replicate rcap2 emptyMapSlot).length) ⋆
       R1 ⋆ bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R2)) mlj :=
    sep_cast hb (by ac_rfl)
  rw [region_merge_of_sum rfl (by omega) hbb] at hc
  exact sep_cast hc (by ac_rfl)

theorem c0MapPut_rehash_fail {h : BitVec 64}
    {len cap tcap : Nat} {live : AllocMap} {poolBase : BitVec 64} {poolCap : Nat}
    (htcap_le : tcap ≤ if cap = 0 then 8 else 2 * cap) (htcap_max : tcap ≤ mapMaxCap)
    (hoom : mapMaxCap < tcap ∨ (tcap ≤ mapMaxCap ∧ mapMaxCap * 3 < (len + 1) * 4) ∨
      (∃ rcap : Nat, IsPow2 rcap ∧ mapMinCap ≤ rcap ∧ rcap ≤ mapMaxCap ∧
        (len + 1) * 4 ≤ rcap * 3 ∧ rcap ≤ max (2 * tcap) (max 8 (3 * len + 4)) ∧
        MayOom h poolBase poolCap live (rcap * 24))) :
    (mapMaxCap ≤ cap ∧ (len + 1) * 2 ≥ cap) ∨ (mapMaxCap * 3 < (len + 1) * 4) ∨
    (∃ rcap : Nat, IsPow2 rcap ∧ mapMinCap ≤ rcap ∧ rcap ≤ mapMaxCap ∧
      (len + 1) * 4 ≤ rcap * 3 ∧
      rcap ≤ max (if cap = 0 then 16 else 4 * cap) (max 8 (3 * len + 4)) ∧
      MayOom h poolBase poolCap live (rcap * 24)) := by
  rcases hoom with hgt | ⟨_, hab⟩ | ⟨rcap, hp, hmin, hmax, hld, h3x, hmay⟩
  · exact False.elim (by omega)
  · exact Or.inr (Or.inl hab)
  · by_cases h0 : cap = 0 <;> simp only [h0, ↓reduceIte] at htcap_le ⊢ <;>
      exact Or.inr (Or.inr ⟨rcap, hp, hmin, hmax, hld, by omega, hmay⟩)

theorem c0MapPut_rehash_ok_unfold {mPtr tbl' : BitVec 64}
    {len cap' bufCap' : Nat} {slots' : List C0MapSlot} {mdl : MapModel}
    {live' : AllocMap} {h poolBase : BitVec 64} {poolCap : Nat}
    {R : Mem 64 → Prop} {ml2 : Mem 64}
    (ht'_nz : tbl' ≠ 0#64) (hwf' : HashMap.Wf tbl' len len cap' bufCap' slots' mdl live')
    (hm_ok : (AllocHeapInv h poolBase poolCap live' ⋆
      HashMap.At mPtr tbl' len len cap' bufCap' slots' ⋆ R) ml2) :
    IsPow2 cap' ∧ mapMinCap ≤ cap' ∧ cap' ≤ mapMaxCap ∧ len < cap' ∧
    24 * cap' ≤ bufCap' ∧ tbl'.toNat % 8 = 0 ∧ tbl'.toNat + bufCap' < 2 ^ 64 ∧
    SlotsModelWf slots' len len cap' mdl ∧
    (mapSlotArray tbl' slots' ⋆ AllocHeapInv h poolBase poolCap live' ⋆
      bytes mPtr (mapHdr tbl' len len cap').toBytes ⋆ mapTail tbl' slots' bufCap' ⋆ R) ml2 := by
  have hmem' := hwf'.1
  unfold HashMap.MemWf at hmem'
  rw [ite_eq_right ht'_nz] at hmem'
  rcases hmem' with ⟨hpow', hmin', hmax', _, _, h24', hal', hbb', hswf'⟩
  have hlt' : len < cap' := by unfold mapMinCap at hmin'; omega
  unfold HashMap.At at hm_ok; rw [ite_eq_right ht'_nz] at hm_ok
  dsimp only [mapHdr, mapTail] at hm_ok ⊢
  exact ⟨hpow', hmin', hmax', hlt', h24', hal', hbb', hswf', sep_cast hm_ok (by ac_rfl)⟩

theorem c0MapPut_rehash_ok_pack {mPtr tbl' : BitVec 64}
    {len cap' bufCap' : Nat} {slots' slots'' : List C0MapSlot} {key val : BitVec 64}
    {mdl : MapModel} {live' : AllocMap} {h poolBase : BitVec 64} {poolCap : Nat}
    {R : Mem 64 → Prop} {ml3 : Mem 64}
    (ht'_nz : tbl' ≠ 0#64) (hpow' : IsPow2 cap') (hmin' : mapMinCap ≤ cap')
    (hmax' : cap' ≤ mapMaxCap) (hload' : (len + 1) * 4 ≤ cap' * 3)
    (h24' : 24 * cap' ≤ bufCap') (hal' : tbl'.toNat % 8 = 0) (hbb' : tbl'.toNat + bufCap' < 2 ^ 64)
    (hlive'_tbl : live' tbl' = some bufCap') (hlen_s : slots'.length = cap')
    (hswf'' : SlotsModelWf slots'' (len + 1) (len + 1) cap' (mapPutModel mdl key val))
    (hm_ins : (bytes mPtr (mapHdr tbl' (len + 1) (len + 1) cap').toBytes ⋆
      mapSlotArray tbl' slots'' ⋆ AllocHeapInv h poolBase poolCap live' ⋆
      mapTail tbl' slots' bufCap' ⋆ R) ml3) :
    HashMap.Wf tbl' (len + 1) (len + 1) cap' bufCap' slots'' (mapPutModel mdl key val) live' ∧
    (AllocHeapInv h poolBase poolCap live' ⋆
      HashMap.At mPtr tbl' (len + 1) (len + 1) cap' bufCap' slots'' ⋆ R) ml3 := by
  refine ⟨⟨?_, fun _ => hlive'_tbl⟩, ?_⟩
  · unfold HashMap.MemWf; rw [ite_eq_right ht'_nz]
    exact ⟨hpow', hmin', hmax', Nat.le_refl _, hload', h24', hal', hbb', hswf''⟩
  · have htl : mapTail tbl' slots' bufCap' =
        region (tbl' + BitVec.ofNat 64 (24 * cap')) (bufCap' - 24 * cap') := by
      unfold mapTail; rw [hlen_s]
    rw [htl] at hm_ins
    unfold HashMap.At; rw [ite_eq_right ht'_nz, hswf''.1]
    dsimp only [mapHdr] at hm_ins ⊢
    exact sep_cast hm_ins (by ac_rfl)

theorem bv64_used1_mul4_eq {used cap : Nat} (hmax : cap ≤ mapMaxCap) (hu : used < cap) :
    ((BitVec.ofNat 64 used + (1 : BitVec 64)) * (4 : BitVec 64)).toNat = (used + 1) * 4 := by
  have hlt : used + 1 < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
  have hm4 : (used + 1) * 4 < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
  rw [bv64_add1_ofNat_eq hlt, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hm4]

theorem bv64_cap_mul3_eq {cap : Nat} (hmax : cap ≤ mapMaxCap) :
    (BitVec.ofNat 64 cap * (3 : BitVec 64)).toNat = cap * 3 := by
  have hc : cap < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
  have hm3 : cap * 3 < 2 ^ 64 := by unfold mapMaxCap at hmax; omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt hm3]

theorem countOcc_le_countUsed (slots : List C0MapSlot) :
    countOcc slots ≤ countUsed slots := by
  induction slots with
  | nil => simp [countOcc, countUsed]
  | cons s rest ih =>
    unfold countOcc countUsed at ih ⊢
    rw [List.countP_cons, List.countP_cons]
    by_cases h1 : s.state = mapOcc
    · have h2 : s.state ≠ mapEmpty := by rw [h1]; decide
      rw [ite_eq_left (by simp [h1]), ite_eq_left (by simp [h2])]; omega
    · by_cases h2 : s.state = mapEmpty
      · rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]; omega
      · rw [ite_eq_right (by simp [h1]), ite_eq_left (by simp [h2])]; omega

theorem SlotsModelWf.len_le_used {slots : List C0MapSlot} {len used cap : Nat} {mdl : MapModel}
    (h : SlotsModelWf slots len used cap mdl) : len ≤ used := by
  rw [h.2.2.1, h.2.2.2.1]; exact countOcc_le_countUsed slots

theorem c0MapPut_tomb_unfold {h mPtr tbl poolBase : BitVec 64}
    {len used cap bufCap poolCap ft idx : Nat}
    {slots : List C0MapSlot} {live : AllocMap} {R : Mem 64 → Prop} {ml : Mem 64}
    (htbl0 : tbl ≠ 0#64) (hlen_s : slots.length = cap)
    (hft_lt : ft < cap) (hidx_lt : idx < cap) (hne : ft ≠ idx)
    (hft_mul : BitVec.ofNat 64 ft * 24#64 = BitVec.ofNat 64 (24 * ft))
    (hmul : BitVec.ofNat 64 idx * 24#64 = BitVec.ofNat 64 (24 * idx))
    (hm_lp_at : (AllocHeapInv h poolBase poolCap live ⋆
      HashMap.At mPtr tbl len used cap bufCap slots ⋆ R) ml) :
    ∃ Qrest,
      mapSlotArray tbl slots =
        slotCell (tbl + BitVec.ofNat 64 (24 * ft)) (slots.getD ft default) ⋆
        slotCell (tbl + BitVec.ofNat 64 (24 * idx)) (slots.getD idx default) ⋆ Qrest ∧
      (∀ ns, (slotCell (tbl + BitVec.ofNat 64 (24 * ft)) ns ⋆
        slotCell (tbl + BitVec.ofNat 64 (24 * idx)) (slots.getD idx default) ⋆ Qrest) =
        mapSlotArray tbl (slots.set ft ns)) ∧
      (bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
        bytes (tbl + BitVec.ofNat 64 ft * 24#64) (slots.getD ft default).toBytes ⋆
        bytes (tbl + BitVec.ofNat 64 idx * 24#64) (slots.getD idx default).toBytes ⋆
        Qrest ⋆ mapTail tbl slots bufCap ⋆ AllocHeapInv h poolBase poolCap live ⋆ R) ml := by
  obtain ⟨Qrest, hsp2, hrep2⟩ := mapSlotArray_extract2 tbl slots
    (by rw [hlen_s]; exact hft_lt) (by rw [hlen_s]; exact hidx_lt) hne
  refine ⟨Qrest, hsp2, hrep2, ?_⟩
  have ht := hm_lp_at
  unfold HashMap.At at ht; rw [ite_eq_right htbl0, hsp2] at ht
  unfold slotCell at ht; dsimp only [mapHdr, mapTail] at ht ⊢
  rw [hlen_s] at ht; rw [hft_mul, hmul, hlen_s]; exact sep_cast ht (by ac_rfl)

theorem c0MapPut_tomb_pack {h mPtr tbl poolBase key val : BitVec 64}
    {len used cap bufCap poolCap ft idx : Nat}
    {slots : List C0MapSlot} {mdl : MapModel} {live : AllocMap}
    {Qrest : Mem 64 → Prop} {R : Mem 64 → Prop} {ml' : Mem 64}
    (htbl0 : tbl ≠ 0#64) (hpow : IsPow2 cap) (hmin : mapMinCap ≤ cap) (hmax : cap ≤ mapMaxCap)
    (hload : used * 4 ≤ cap * 3) (h24 : 24 * cap ≤ bufCap)
    (hal : tbl.toNat % 8 = 0) (hbb : tbl.toNat + bufCap < 2 ^ 64)
    (hlive : tbl ≠ 0#64 → live tbl = some bufCap) (hlen_s : slots.length = cap)
    (hswf' : SlotsModelWf (slots.set ft { key := key, val := val, state := mapOcc })
      (len + 1) used cap (mapPutModel mdl key val))
    (hrep2 : ∀ ns, (slotCell (tbl + BitVec.ofNat 64 (24 * ft)) ns ⋆
      slotCell (tbl + BitVec.ofNat 64 (24 * idx)) (slots.getD idx default) ⋆ Qrest) =
      mapSlotArray tbl (slots.set ft ns))
    (hm_out : (bytes mPtr (mapHdr tbl (len + 1) used cap).toBytes ⋆
      bytes (tbl + BitVec.ofNat 64 (24 * ft))
        ({ key := key, val := val, state := mapOcc } : C0MapSlot).toBytes ⋆
      bytes (tbl + BitVec.ofNat 64 (24 * idx)) (slots.getD idx default).toBytes ⋆
      Qrest ⋆ mapTail tbl slots bufCap ⋆ AllocHeapInv h poolBase poolCap live ⋆ R) ml') :
    HashMap.Wf tbl (len + 1) used cap bufCap
      (slots.set ft { key := key, val := val, state := mapOcc })
      (mapPutModel mdl key val) live ∧
    (AllocHeapInv h poolBase poolCap live ⋆
      HashMap.At mPtr tbl (len + 1) used cap bufCap
        (slots.set ft { key := key, val := val, state := mapOcc }) ⋆ R) ml' := by
  refine ⟨⟨?_, hlive⟩, ?_⟩
  · unfold HashMap.MemWf; rw [ite_eq_right htbl0]
    exact ⟨hpow, hmin, hmax, hswf'.len_le_used, hload, h24, hal, hbb, hswf'⟩
  · unfold HashMap.At
    rw [ite_eq_right htbl0, List.length_set, hlen_s, ← hrep2]
    unfold slotCell; dsimp only [mapHdr, mapTail] at hm_out ⊢
    rw [hlen_s] at hm_out; exact sep_cast hm_out (by ac_rfl)

theorem bv64_add1_lit_ofNat_eq {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [show (1#64 : BitVec 64) = 1 from rfl, bv64_add1_ofNat_eq hk]

theorem bv64_sub1_lit_ofNat_eq {k : Nat} (hpos : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  rw [show (1#64 : BitVec 64) = 1 from rfl, bv64_sub1_ofNat_eq hpos hk]

theorem c0MapPut_slot_pack {h mPtr tbl poolBase : BitVec 64}
    {len used cap bufCap poolCap idx : Nat}
    {slots : List C0MapSlot} {ns : C0MapSlot} {mdl' : MapModel} {live : AllocMap}
    {R : Mem 64 → Prop} {ml' : Mem 64}
    (htbl0 : tbl ≠ 0#64) (hpow : IsPow2 cap) (hmin : mapMinCap ≤ cap) (hmax : cap ≤ mapMaxCap)
    (hle : len ≤ used) (hload : used * 4 ≤ cap * 3) (h24 : 24 * cap ≤ bufCap)
    (hal : tbl.toNat % 8 = 0) (hbb : tbl.toNat + bufCap < 2 ^ 64)
    (hlive : tbl ≠ 0#64 → live tbl = some bufCap) (hlen_s : slots.length = cap)
    (hidx_lt : idx < cap)
    (hswf' : SlotsModelWf (slots.set idx ns) len used cap mdl')
    (hm_sp : (bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      bytes (tbl + BitVec.ofNat 64 (24 * idx)) ns.toBytes ⋆
      mapSlotArray tbl (slots.take idx) ⋆
      mapSlotArray (tbl + BitVec.ofNat 64 (24 * idx + 24)) (slots.drop (idx + 1)) ⋆
      region (tbl + BitVec.ofNat 64 (24 * cap)) (bufCap - 24 * cap) ⋆
      AllocHeapInv h poolBase poolCap live ⋆ R) ml') :
    HashMap.Wf tbl len used cap bufCap (slots.set idx ns) mdl' live ∧
    (AllocHeapInv h poolBase poolCap live ⋆
      HashMap.At mPtr tbl len used cap bufCap (slots.set idx ns) ⋆ R) ml' := by
  refine ⟨⟨?_, hlive⟩, ?_⟩
  · unfold HashMap.MemWf; rw [ite_eq_right htbl0]
    exact ⟨hpow, hmin, hmax, hle, hload, h24, hal, hbb, hswf'⟩
  · have hm_rep := HashMap.At_repack_slot htbl0 hlen_s hidx_lt
      (len' := len) (used' := used) (ns := ns)
      (R := AllocHeapInv h poolBase poolCap live ⋆ R) (sep_cast hm_sp (by ac_rfl))
    exact sep_cast hm_rep (by ac_rfl)

theorem nextTombStep_props {slots : List C0MapSlot} {key : BitVec 64} {cap s st : Nat}
    (hst_le : st ≤ s)
    (htomb : st < s → (slots.getD (probeIdx cap key st) default).state = mapTomb)
    (hno_t : ∀ u, u < st → (slots.getD (probeIdx cap key u) default).state ≠ mapTomb) :
    let idx := probeIdx cap key s
    let st' := nextTombStep s st (slots.getD idx default).state
    st' ≤ s + 1 ∧
    (st' < s + 1 → (slots.getD (probeIdx cap key st') default).state = mapTomb) ∧
    (∀ u, u < st' → (slots.getD (probeIdx cap key u) default).state ≠ mapTomb) := by
  intro idx st'
  by_cases hp : st < s
  · refine ⟨by simp only [st', nextTombStep, ite_eq_left hp]; omega, ?_, ?_⟩
    · simp only [st', nextTombStep, ite_eq_left hp]; intro _; exact htomb hp
    · simp only [st', nextTombStep, ite_eq_left hp]; exact hno_t
  · have hsteq : st = s := by omega
    by_cases ht : (slots.getD idx default).state = mapTomb
    · refine ⟨by simp only [st', nextTombStep, ite_eq_right hp, ite_eq_left ht]; omega, ?_, ?_⟩
      · simp only [st', nextTombStep, ite_eq_right hp, ite_eq_left ht]; intro _; exact ht
      · simp only [st', nextTombStep, ite_eq_right hp, ite_eq_left ht]
        intro u hu; exact hno_t u (by omega)
    · refine ⟨by simp only [st', nextTombStep, ite_eq_right hp, ite_eq_right ht]; omega, ?_, ?_⟩
      · simp only [st', nextTombStep, ite_eq_right hp, ite_eq_right ht]; intro h; omega
      · simp only [st', nextTombStep, ite_eq_right hp, ite_eq_right ht]
        intro u hu
        by_cases hus : u < s
        · exact hno_t u (by omega)
        · rcases (by omega : u = s) with rfl; exact ht

theorem c0MapRehash_abort_bnds {newCap : BitVec 64} {len : Nat}
    (hlen : len ≤ mapMaxCap) (hnew_le : newCap.toNat ≤ mapMaxCap) :
    let rcap1 := rcapPow2Loop 8 newCap.toNat
    let tgt2 := loadTarget len
    let rcap2 := rcapPow2Loop rcap1 tgt2
    IsPow2 rcap1 ∧ mapMinCap ≤ rcap1 ∧ rcap1 ≤ mapMaxCap ∧ newCap.toNat ≤ rcap1 ∧
    IsPow2 rcap2 ∧ mapMinCap ≤ rcap2 ∧ rcap2 ≤ mapMaxCap ∧ rcap1 ≤ rcap2 ∧
    ((len + 1) * 4 ≤ mapMaxCap * 3 → rcap2 ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4))) ∧
    ((BitVec.ofNat 64 len + (1 : BitVec 64)) * 4).toNat = (len + 1) * 4 := by
  intro rcap1 tgt2 rcap2
  have h8pow : IsPow2 8 := ⟨3, rfl⟩
  have ⟨hr1_p, hr1_m, hr1_x, _, hr1_b, _⟩ :=
    rcapPow2Loop_bounds (target := newCap.toNat) h8pow (Nat.le_refl _) (by unfold mapMaxCap; omega)
  have ⟨hr1_ge, hr1_le2⟩ := hr1_b hnew_le
  have ⟨hr2_p, hr2_m, hr2_x, hr2_g, hr2_b, _⟩ :=
    rcapPow2Loop_bounds (target := tgt2) hr1_p hr1_m hr1_x
  have hl1 : len + 1 < 2 ^ 64 := by unfold mapMaxCap at hlen; omega
  have hl4_lt : (len + 1) * 4 < 2 ^ 64 := by unfold mapMaxCap at hlen; omega
  have hl4 : ((BitVec.ofNat 64 len + (1 : BitVec 64)) * 4).toNat = (len + 1) * 4 := by
    rw [bv64_add1_ofNat_eq hl1, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl1, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hl4_lt]
  refine ⟨hr1_p, hr1_m, hr1_x, hr1_ge, hr2_p, hr2_m, hr2_x, hr2_g, fun hab => ?_, hl4⟩
  have ⟨_, hr2_le2⟩ := hr2_b ((loadTarget_iff len mapMaxCap).mp hab)
  dsimp only [rcap1, tgt2, rcap2, loadTarget] at hr1_le2 hr2_le2 ⊢; omega

theorem c0MapRehash_ok_final {h mPtr tbl p2 poolBase : BitVec 64}
    {len cap' bufCap2 poolCap : Nat}
    {newCap : BitVec 64} {nslots : List C0MapSlot} {mdl : MapModel} {live live' : AllocMap}
    {R : Mem 64 → Prop} {mf : Mem 64}
    (hp2nz : p2 ≠ 0#64) (hr2_pow : IsPow2 cap') (hr2_min : mapMinCap ≤ cap')
    (hr2_max : cap' ≤ mapMaxCap) (hnew_le : newCap.toNat ≤ cap')
    (hld_done : (len + 1) * 4 ≤ cap' * 3)
    (hr2_ub : cap' ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4)))
    (h24le : 24 * cap' ≤ bufCap2) (hal : p2.toNat % 16 = 0) (hp2bb : p2.toNat + bufCap2 < 2 ^ 64)
    (hnone : live p2 = none) (hswf' : SlotsModelWf nslots len len cap' mdl)
    (hl_eq : live' = mapReallocLive live tbl p2 bufCap2)
    (hoth : ∀ q, q ≠ tbl → q ≠ p2 → live' q = live q)
    (hm_f : (AllocHeapInv h poolBase poolCap live' ⋆
      bytes mPtr (mapHdr p2 len len cap').toBytes ⋆ mapSlotArray p2 nslots ⋆
      mapTail p2 (List.replicate cap' emptyMapSlot) bufCap2 ⋆ R) mf) :
    ∃ tbl' cap'' bufCap' slots' live',
      tbl' ≠ 0#64 ∧ newCap.toNat ≤ cap'' ∧ (len + 1) * 4 ≤ cap'' * 3 ∧
      cap'' ≤ max (2 * newCap.toNat) (max 8 (3 * len + 4)) ∧
      HashMap.Wf tbl' len len cap'' bufCap' slots' mdl live' ∧
      (tbl' = tbl ∨ live tbl' = none) ∧
      live' = mapReallocLive live tbl tbl' bufCap' ∧
      (∀ q, q ≠ tbl → q ≠ tbl' → live' q = live q) ∧
      (AllocHeapInv h poolBase poolCap live' ⋆
        HashMap.At mPtr tbl' len len cap'' bufCap' slots' ⋆ R) mf := by
  have hmwf' : HashMap.Wf p2 len len cap' bufCap2 nslots mdl live' := by
    refine ⟨?_, fun _ => by rw [hl_eq]; exact AllocMap.insert_self _ _ _⟩
    unfold HashMap.MemWf; rw [ite_eq_right hp2nz]
    exact ⟨hr2_pow, hr2_min, hr2_max, Nat.le_refl _, by omega, h24le, by omega, hp2bb, hswf'⟩
  have hfr : p2 = tbl ∨ live p2 = none :=
    if hpt : p2 = tbl then Or.inl hpt else Or.inr hnone
  refine ⟨p2, cap', bufCap2, nslots, live', hp2nz, hnew_le, hld_done, hr2_ub, hmwf', hfr,
    hl_eq, hoth, ?_⟩
  unfold HashMap.At; rw [ite_eq_right hp2nz, hswf'.1]
  unfold mapTail at hm_f; rw [List.length_replicate] at hm_f
  dsimp only [mapHdr] at hm_f ⊢; exact sep_cast hm_f (by ac_rfl)

theorem c0MapPut_tc_dbl {cap : Nat} (hpow : IsPow2 cap) (hlt : cap < mapMaxCap) :
    2 * cap < 2 ^ 64 ∧ BitVec.ofNat 64 cap * (2 : BitVec 64) = BitVec.ofNat 64 (2 * cap) ∧
    2 * cap ≤ mapMaxCap ∧ (BitVec.ofNat 64 cap * (2 : BitVec 64)).toNat = 2 * cap := by
  have h2c_264 : 2 * cap < 2 ^ 64 := by unfold mapMaxCap at hlt; omega
  have h2c_bv := bv64_mul2_ofNat_eq h2c_264
  have h2c_max : 2 * cap ≤ mapMaxCap := pow2_lt_max_double_le hpow hlt (Nat.le_refl _)
  have h2c_toNat : (BitVec.ofNat 64 cap * (2 : BitVec 64)).toNat = 2 * cap := by
    rw [h2c_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2c_264]
  exact ⟨h2c_264, h2c_bv, h2c_max, h2c_toNat⟩

theorem countOcc_take_mono (slots : List C0MapSlot) {cap : Nat}
    (hcap : slots.length = cap) :
    ∀ k d, k + d ≤ cap → countOcc (slots.take k) ≤ countOcc (slots.take (k + d))
  | _, 0, _ => Nat.le_refl _
  | k, d + 1, hk => by
    have ih := countOcc_take_mono slots hcap k d (by omega)
    have hlt : k + d < slots.length := by rw [hcap]; omega
    have hsucc := countOcc_take_succ slots hlt
    rw [show k + (d + 1) = k + d + 1 from by omega, hsucc]
    split <;> omega

theorem bytes_append_8 {a : BitVec 64} {xs ys : List UInt8}
    (hx : xs.length = 8) (hy : ys.length ≤ 24) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + 8#64) ys) := by
  have h1 : xs.length ≤ 2 ^ 64 := by omega
  have h2 : ys.length ≤ 2 ^ 64 := by omega
  have h12 : (xs ++ ys).length ≤ 2 ^ 64 := by simp; omega
  rw [← byteArr_eq_bytes _ _ h12, ← byteArr_eq_bytes _ _ h1, ← byteArr_eq_bytes _ _ h2,
    byteArr_append, hx, show BitVec.ofNat 64 8 = 8#64 from rfl]

theorem rehash_carve_3cells {base : BitVec 64} {idx cap bufCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : idx < cap) (h24 : 24 * cap ≤ bufCap) (hbb : base.toNat + bufCap < 2 ^ 64)
    (hidx_264 : 24 * idx < 2 ^ 64)
    (hm : (region (base + BitVec.ofNat 64 (24 * idx)) (bufCap - 24 * idx) ⋆ R) m) :
    ∃ w0 w1 w2 : List UInt8, w0.length = 8 ∧ w1.length = 8 ∧ w2.length = 8 ∧
      (bytes (base + BitVec.ofNat 64 idx * 24#64) w0 ⋆
        bytes (base + BitVec.ofNat 64 idx * 24#64 + 8#64) w1 ⋆
        bytes (base + BitVec.ofNat 64 idx * 24#64 + 16#64) w2 ⋆
        region (base + BitVec.ofNat 64 (24 * (idx + 1))) (bufCap - 24 * (idx + 1)) ⋆ R) m := by
  obtain ⟨w, hw, hm_c⟩ := rehash_carve_slot hlt h24 hbb hm
  have hmul := bv64_mul24_ofNat_eq hidx_264
  rw [← hmul] at hm_c
  refine ⟨w.take 8, (w.drop 8).take 8, w.drop 16, by simp [hw], by simp [hw], by simp [hw], ?_⟩
  have hlen1 : (w.take 8).length = 8 := by simp [hw]
  have hd1 : (w.drop 8).length = 16 := by simp [hw]
  have hlen2 : ((w.drop 8).take 8).length = 8 := by simp [hd1]
  have hdd : List.drop 8 (List.drop 8 w) = List.drop 16 w := List.drop_drop
  have hsp : bytes (base + BitVec.ofNat 64 idx * 24#64) w =
      (bytes (base + BitVec.ofNat 64 idx * 24#64) (w.take 8) ⋆
       bytes (base + BitVec.ofNat 64 idx * 24#64 + 8#64) ((w.drop 8).take 8) ⋆
       bytes (base + BitVec.ofNat 64 idx * 24#64 + 16#64) (w.drop 16)) := by
    calc bytes (base + BitVec.ofNat 64 idx * 24#64) w
        = bytes _ (w.take 8 ++ w.drop 8) := by rw [List.take_append_drop]
      _ = (bytes _ (w.take 8) ⋆ bytes (_ + 8#64) (w.drop 8)) := bytes_append_8 hlen1 (by omega)
      _ = (bytes _ (w.take 8) ⋆ bytes (_ + 8#64) ((w.drop 8).take 8 ++ w.drop 16)) := by
            rw [← hdd, List.take_append_drop]
      _ = (bytes _ (w.take 8) ⋆ (bytes (_ + 8#64) ((w.drop 8).take 8) ⋆
            bytes (_ + 8#64 + 8#64) (w.drop 16))) := by
            rw [bytes_append_8 hlen2 (by simp [hw])]
      _ = _ := by
            rw [BitVec.add_assoc _ 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
              sep_assoc]
  rw [hsp] at hm_c; exact sep_cast hm_c (by ac_rfl)

theorem bytes_3cells_empty (a : BitVec 64) :
    (bytes a (Int.toBytes 8 (0#64).toInt) ⋆ bytes (a + 8#64) (Int.toBytes 8 (0#64).toInt) ⋆
      bytes (a + 16#64) (Int.toBytes 8 (0#64).toInt)) =
    slotCell a emptyMapSlot := by
  have hz : (Int.toBytes 8 (0#64).toInt).length = 8 := Int.toBytes_length 8 _
  have hb1 : (emptyMapSlot : C0MapSlot).toBytes =
      (Int.toBytes 8 (0#64).toInt ++ Int.toBytes 8 (0#64).toInt) ++
        Int.toBytes 8 (0#64).toInt := rfl
  have hb : (emptyMapSlot : C0MapSlot).toBytes =
      Int.toBytes 8 (0#64).toInt ++
        (Int.toBytes 8 (0#64).toInt ++ Int.toBytes 8 (0#64).toInt) := by
    rw [hb1, List.append_assoc]
  unfold slotCell; rw [hb, bytes_append_8 hz (by simp), bytes_append_8 hz (by simp),
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, sep_assoc]

theorem c0MapRehash_occ_pre {slots : List C0MapSlot} {len used cap rcap2 j : Nat}
    {mdl : MapModel}
    (hso : SlotsModelWf slots len used cap mdl) (hj : j < cap)
    (hocc : (slots.getD j default).state = mapOcc) (hlu : len < rcap2) :
    countOcc (slots.take j) < rcap2 ∧
      rehashPrefixModel slots j (slots.getD j default).key = none := by
  have hmono := countOcc_take_mono slots hso.1 j (cap - j) (by omega)
  rw [show j + (cap - j) = cap from by omega, ← hso.1, List.take_length, ← hso.2.2.1] at hmono
  exact ⟨by omega, rehashPrefixModel_none_of_occ hso hj hocc⟩

theorem c0MapRehash_copy_finish {mPtr tbl p2 poolBase h : BitVec 64}
    {len used cap bufCap rcap2 bufCap2 poolCap : Nat}
    {slots nslots : List C0MapSlot} {mdl : MapModel} {live : AllocMap}
    {R : Mem 64 → Prop} {mlj : Mem 64}
    (hso : SlotsModelWf slots len used cap mdl) (h24c : 24 * cap ≤ bufCap)
    (hcm : cap ≤ mapMaxCap) (hbb : tbl.toNat + bufCap < 2 ^ 64)
    (hsw_j : SlotsModelWf nslots (countOcc (slots.take cap)) (countOcc (slots.take cap))
      rcap2 (rehashPrefixModel slots cap))
    (hm_j : (mapSlotArray p2 nslots ⋆
      mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
      AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
      bytes mPtr (mapHdr tbl len used cap).toBytes ⋆
      mapSlotArray tbl slots ⋆ mapTail tbl slots bufCap ⋆ R) mlj) :
    SlotsModelWf nslots len len rcap2 mdl ∧
    (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 bufCap2) ⋆
      region tbl bufCap ⋆ (mapSlotArray p2 nslots ⋆
        mapTail p2 (List.replicate rcap2 emptyMapSlot) bufCap2 ⋆
        bytes mPtr (mapHdr tbl len used cap).toBytes ⋆ R)) mlj := by
  have htk : slots.take cap = slots := by rw [← hso.1, List.take_length]
  rw [htk, ← hso.2.2.1, rehashPrefixModel_full_eq hso] at hsw_j
  exact ⟨hsw_j, rehash_old_slots_to_region hso.1 h24c (by omega) hcm (sep_cast hm_j (by ac_rfl))⟩

end

end LeanQbe.T.Std.Containers.Spec.HashMap
