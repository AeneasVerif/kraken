/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Containers.Src.Vec
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# `Vec` Specifications (`Std/Containers/Spec/Vec.lean`)

Mathematical `List (BitVec 64)` model, `Vec.At` / `Vec.MemWf` / `Vec.Wf` separation-logic
predicates, and `XFree` (`XPost := fun _ _ _ _ => False`) contracts for all `7` Extended C0
functions in `c0_vec_fns`:
- `c0_vec_init`, `c0_vec_free`, `c0_vec_reserve`, `c0_vec_push`,
  `c0_vec_pop`, `c0_vec_get`, `c0_vec_set`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Spec.Vec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers.Src.Vec

public section

c0_header_record_bytes! [C0Vec] "c0_std_vec.h"

end

@[expose] public section

/-! ## 1. Constants & Structural Predicates -/

def vecMaxCap : Nat := 0x0FFFFFFFFFFFFFFF
def vecHalfCap : Nat := 0x07FFFFFFFFFFFFFF
def vecInitCap : Nat := 8
def vecHdrBytes : Nat := 24

/-- Spatial layout of `C0Vec` header at `v` plus backing `array64` prefix and slack tail. -/
def Vec.At (v buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) : Mem 64 → Prop :=
  bytes v
    ({ data := buf
       len := BitVec.ofNat 64 xs.length
       cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
  (if buf = 0#64 then emp
   else array64 buf xs ⋆
     region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length))

/-- Pure memory/bounds well-formedness of a vector (independent of `AllocMap`). -/
def Vec.MemWf (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) : Prop :=
  xs.length ≤ cap ∧ cap ≤ vecMaxCap ∧
  if buf = 0#64 then
    cap = 0 ∧ bufCap = 0 ∧ xs = []
  else
    0 < cap ∧ 8 * cap ≤ bufCap ∧ buf.toNat % 8 = 0 ∧ buf.toNat + bufCap < 2 ^ 64

/-- Full heap-linked vector well-formedness (`Vec.MemWf` + live `AllocMap` ownership). -/
def Vec.Wf (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64))
    (live : AllocMap) : Prop :=
  Vec.MemWf buf cap bufCap xs ∧ (buf ≠ 0#64 → live buf = some bufCap)

/-- Uniform `AllocMap` update after replacing or growing vector buffer `oldBuf -> (newBuf, cap)`. -/
def vecReallocLive (live : AllocMap) (oldBuf newBuf : BitVec 64) (newBufCap : Nat) :
    AllocMap :=
  (if oldBuf = 0#64 then live else live.erase oldBuf).insert newBuf newBufCap

/-! ## 2. Function Specifications (`XPost := fun _ _ _ _ => False`) -/

/-- `c0_vec_init(h, v, init_cap) -> ok`. -/
def c0VecInitSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, v, initCap, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ region v vecHdrBytes ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          (vecMaxCap < initCap.toNat ∨
           (0 < initCap.toNat ∧ initCap.toNat ≤ vecMaxCap ∧
            MayOom h poolBase poolCap live (initCap.toNat * 8))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v 0#64 0 0 [] ⋆ R) m') ∨
         (ok = true ∧
          initCap.toNat ≤ vecMaxCap ∧
          ∃ (buf : BitVec 64) (bufCap : Nat) (live' : AllocMap),
            Vec.Wf buf initCap.toNat bufCap [] live' ∧
            (if initCap = 0#64 then buf = 0#64 ∧ bufCap = 0 ∧ live' = live
             else buf ≠ 0#64 ∧ live buf = none ∧ live' = live.insert buf bufCap) ∧
            (∀ q, q ≠ buf → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              Vec.At v buf initCap.toNat bufCap [] ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_vec_free(h, v) -> ()`. -/
def c0VecFreeSpec : Spec [i64, i64] [] :=
  fun (h, v, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.Wf buf cap bufCap xs live ∧
      (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v buf cap bufCap xs ⋆ R) m ∧
      ∀ m',
        let live' := if buf = 0#64 then live else live.erase buf
        ((∀ q, q ≠ buf → live' q = live q) ∧
         (AllocHeapInv h poolBase poolCap live' ⋆ Vec.At v 0#64 0 0 [] ⋆ R) m') →
        Q () m'

/-- `c0_vec_reserve(h, v, need_cap) -> ok`. -/
def c0VecReserveSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, v, needCap, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.Wf buf cap bufCap xs live ∧
      (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v buf cap bufCap xs ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          (vecMaxCap < needCap.toNat ∨
           (cap < needCap.toNat ∧ needCap.toNat ≤ vecMaxCap ∧
            ∃ newCap, needCap.toNat ≤ newCap ∧ newCap ≤ vecMaxCap ∧
              newCap ≤ max 8 (2 * needCap.toNat) ∧
              MayOom h poolBase poolCap live (newCap * 8))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v buf cap bufCap xs ⋆ R) m') ∨
         (ok = true ∧
          needCap.toNat ≤ vecMaxCap ∧
          ∃ (buf' : BitVec 64) (cap' bufCap' : Nat) (live' : AllocMap),
            needCap.toNat ≤ cap' ∧
            cap ≤ cap' ∧
            cap' ≤ max cap (max 8 (2 * needCap.toNat)) ∧
            Vec.Wf buf' cap' bufCap' xs live' ∧
            (if needCap.toNat ≤ cap then
               buf' = buf ∧ cap' = cap ∧ bufCap' = bufCap ∧ live' = live
             else
               buf' ≠ 0#64 ∧ (buf' = buf ∨ live buf' = none) ∧
               live' = vecReallocLive live buf buf' bufCap') ∧
            (∀ q, q ≠ buf → q ≠ buf' → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆ Vec.At v buf' cap' bufCap' xs ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_vec_push(h, v, val) -> ok`. -/
def c0VecPushSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, v, val, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap)
      (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.Wf buf cap bufCap xs live ∧
      (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v buf cap bufCap xs ⋆ R) m ∧
      ∀ ok m',
        ((ok = false ∧
          (vecMaxCap ≤ xs.length ∨
           (cap ≤ xs.length ∧ xs.length < vecMaxCap ∧
            ∃ newCap, xs.length + 1 ≤ newCap ∧ newCap ≤ vecMaxCap ∧
              newCap ≤ max 8 (2 * (xs.length + 1)) ∧
              MayOom h poolBase poolCap live (newCap * 8))) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ Vec.At v buf cap bufCap xs ⋆ R) m') ∨
         (ok = true ∧
          ∃ (buf' : BitVec 64) (cap' bufCap' : Nat) (live' : AllocMap),
            Vec.Wf buf' cap' bufCap' (xs ++ [val]) live' ∧
            (∀ q, q ≠ buf → q ≠ buf' → live' q = live q) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              Vec.At v buf' cap' bufCap' (xs ++ [val]) ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_vec_pop(v) -> (ok, val)`. -/
def c0VecPopSpec : Spec [i64] [.bool, i64] :=
  fun (v, ()) m Q _ =>
    ∃ (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.MemWf buf cap bufCap xs ∧
      (Vec.At v buf cap bufCap xs ⋆ R) m ∧
      ∀ ok val m',
        (match xs.dropLast, xs.getLast? with
         | _, none => ok = false ∧ val = 0#64 ∧ (Vec.At v buf cap bufCap xs ⋆ R) m'
         | xs', some lastVal =>
           ok = true ∧ val = lastVal ∧
           Vec.MemWf buf cap bufCap xs' ∧
           (Vec.At v buf cap bufCap xs' ⋆ R) m') →
        Q (ok, val, ()) m'

/-- `c0_vec_get(v, idx) -> (ok, val)`. -/
def c0VecGetSpec : Spec [i64, i64] [.bool, i64] :=
  fun (v, idx, ()) m Q _ =>
    ∃ (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.MemWf buf cap bufCap xs ∧
      (Vec.At v buf cap bufCap xs ⋆ R) m ∧
      let ok := decide (idx.toNat < xs.length)
      let val := if h : idx.toNat < xs.length then xs[idx.toNat] else 0#64
      Q (ok, val, ()) m

/-- `c0_vec_set(v, idx, val) -> ok`. -/
def c0VecSetSpec : Spec [i64, i64, i64] [.bool] :=
  fun (v, idx, val, ()) m Q _ =>
    ∃ (buf : BitVec 64) (cap bufCap : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      Vec.MemWf buf cap bufCap xs ∧
      (Vec.At v buf cap bufCap xs ⋆ R) m ∧
      let ok := decide (idx.toNat < xs.length)
      let xs' := if idx.toNat < xs.length then xs.set idx.toNat val else xs
      ∀ m',
        (Vec.MemWf buf cap bufCap xs' ∧
         (Vec.At v buf cap bufCap xs' ⋆ R) m') →
        Q (ok, ()) m'

/-! ## 3. Specification Table -/

def e_c0_vec_init : SpecEntry :=
  { name := "c0_vec_init", as := [i64, i64, i64], rs := [.bool], spec := c0VecInitSpec }

def e_c0_vec_free : SpecEntry :=
  { name := "c0_vec_free", as := [i64, i64], rs := [], spec := c0VecFreeSpec }

def e_c0_vec_reserve : SpecEntry :=
  { name := "c0_vec_reserve", as := [i64, i64, i64], rs := [.bool], spec := c0VecReserveSpec }

def e_c0_vec_push : SpecEntry :=
  { name := "c0_vec_push", as := [i64, i64, i64], rs := [.bool], spec := c0VecPushSpec }

def e_c0_vec_pop : SpecEntry :=
  { name := "c0_vec_pop", as := [i64], rs := [.bool, i64], spec := c0VecPopSpec }

def e_c0_vec_get : SpecEntry :=
  { name := "c0_vec_get", as := [i64, i64], rs := [.bool, i64], spec := c0VecGetSpec }

def e_c0_vec_set : SpecEntry :=
  { name := "c0_vec_set", as := [i64, i64, i64], rs := [.bool], spec := c0VecSetSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_vec_fns` (`7` functions). -/
def specs : List SpecEntry :=
  [ e_c0_vec_init
  , e_c0_vec_free
  , e_c0_vec_reserve
  , e_c0_vec_push
  , e_c0_vec_pop
  , e_c0_vec_get
  , e_c0_vec_set
  ]

end

/-! ## 4. Pure Helper Lemmas -/

public section

theorem c0VecInitSpec_xfree : Spec.XFree c0VecInitSpec := fun _ _ _ _ _ h => h
theorem c0VecFreeSpec_xfree : Spec.XFree c0VecFreeSpec := fun _ _ _ _ _ h => h
theorem c0VecReserveSpec_xfree : Spec.XFree c0VecReserveSpec := fun _ _ _ _ _ h => h
theorem c0VecPushSpec_xfree : Spec.XFree c0VecPushSpec := fun _ _ _ _ _ h => h
theorem c0VecPopSpec_xfree : Spec.XFree c0VecPopSpec := fun _ _ _ _ _ h => h
theorem c0VecGetSpec_xfree : Spec.XFree c0VecGetSpec := fun _ _ _ _ _ h => h
theorem c0VecSetSpec_xfree : Spec.XFree c0VecSetSpec := fun _ _ _ _ _ h => h

theorem has_c0_vec_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_init" c0VecInitSpec :=
  h.has (e := e_c0_vec_init) (List.mem_of_getElem? (i := 0) rfl) c0VecInitSpec_xfree

theorem has_c0_vec_free {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_free" c0VecFreeSpec :=
  h.has (e := e_c0_vec_free) (List.mem_of_getElem? (i := 1) rfl) c0VecFreeSpec_xfree

theorem has_c0_vec_reserve {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_reserve" c0VecReserveSpec :=
  h.has (e := e_c0_vec_reserve) (List.mem_of_getElem? (i := 2) rfl) c0VecReserveSpec_xfree

theorem has_c0_vec_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_push" c0VecPushSpec :=
  h.has (e := e_c0_vec_push) (List.mem_of_getElem? (i := 3) rfl) c0VecPushSpec_xfree

theorem has_c0_vec_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_pop" c0VecPopSpec :=
  h.has (e := e_c0_vec_pop) (List.mem_of_getElem? (i := 4) rfl) c0VecPopSpec_xfree

theorem has_c0_vec_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_get" c0VecGetSpec :=
  h.has (e := e_c0_vec_get) (List.mem_of_getElem? (i := 5) rfl) c0VecGetSpec_xfree

theorem has_c0_vec_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_vec_set" c0VecSetSpec :=
  h.has (e := e_c0_vec_set) (List.mem_of_getElem? (i := 6) rfl) c0VecSetSpec_xfree

theorem Vec.empty_to_region (v : BitVec 64) :
    ∀ m, Vec.At v 0#64 0 0 [] m → region v vecHdrBytes m := by
  intro m hm
  unfold Vec.At at hm
  simp only [↓reduceIte, sep_emp] at hm
  have h24 : vecHdrBytes = 24 := rfl
  rw [h24]
  simpa [C0Vec.toBytes_length] using bytes_to_region hm

theorem Vec.MemWf.set {buf : BitVec 64} {cap bufCap : Nat} {xs : List (BitVec 64)}
    (hwf : Vec.MemWf buf cap bufCap xs) (i : Nat) (val : BitVec 64) :
    Vec.MemWf buf cap bufCap (xs.set i val) := by
  rcases hwf with ⟨hl, hc, hrest⟩
  refine ⟨by simp [hl], hc, ?_⟩
  by_cases h0 : buf = 0#64
  · rw [ite_eq_left h0] at hrest ⊢
    rcases hrest with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right h0] at hrest ⊢
    exact hrest

theorem Vec.MemWf.dropLast {buf : BitVec 64} {cap bufCap : Nat} {xs : List (BitVec 64)}
    (hwf : Vec.MemWf buf cap bufCap xs) :
    Vec.MemWf buf cap bufCap xs.dropLast := by
  rcases hwf with ⟨hl, hc, hrest⟩
  refine ⟨Nat.le_trans (List.length_dropLast ▸ Nat.sub_le _ _) hl, hc, ?_⟩
  by_cases h0 : buf = 0#64
  · rw [ite_eq_left h0] at hrest ⊢
    rcases hrest with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right h0] at hrest ⊢
    exact hrest

theorem Vec.At_to_bytes {v buf : BitVec 64} {cap bufCap : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : Vec.MemWf buf cap bufCap xs) (hb : buf ≠ 0#64)
    (hm : (Vec.At v buf cap bufCap xs ⋆ R) m) :
    ∃ bs : List UInt8,
      bs.length = bufCap ∧
      bs.take (8 * xs.length) = bytesOf (t := i64) xs ∧
      (bytes v
        ({ data := buf, len := BitVec.ofNat 64 xs.length,
           cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆
        bytes buf bs ⋆ R) m := by
  let hdr : C0Vec := { data := buf, len := BitVec.ofNat 64 xs.length, cap := BitVec.ofNat 64 cap }
  change (Vec.At v buf cap bufCap xs ⋆ R) m at hm
  unfold Vec.At at hm
  rw [ite_eq_right hb] at hm
  rcases hwf with ⟨hl, hc, hrest⟩
  rw [ite_eq_right hb] at hrest
  rcases hrest with ⟨_, h8c, _, hfit⟩
  have hfit_xs : 8 * xs.length ≤ bufCap := by omega
  have hfit_rem : bufCap - 8 * xs.length ≤ 2 ^ 64 := by omega
  have hm1 : (region (buf + BitVec.ofNat 64 (8 * xs.length)) (bufCap - 8 * xs.length) ⋆
      (bytes v hdr.toBytes ⋆ array64 buf xs ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨bsTail, hlenTail, hm2⟩ := region_to_byteArr_frame hfit_rem hm1
  have hbytes_xs : array64 buf xs = bytes buf (bytesOf (t := i64) xs) :=
    array64_eq_bytes buf xs (by omega)
  have hbytes_tail : byteArr (buf + BitVec.ofNat 64 (8 * xs.length)) bsTail =
      bytes (buf + BitVec.ofNat 64 (8 * xs.length)) bsTail :=
    byteArr_eq_bytes _ bsTail (by omega)
  rw [hbytes_tail] at hm2
  have hm3 : (bytes buf (bytesOf (t := i64) xs) ⋆
      bytes (buf + BitVec.ofNat 64 (8 * xs.length)) bsTail ⋆
      (bytes v hdr.toBytes ⋆ R)) m := by
    rw [← hbytes_xs]
    exact sep_cast hm2 (by ac_rfl)
  have hlen_prefix : (bytesOf (t := i64) xs).length = 8 * xs.length :=
    LeanQbe.T.FC.bytesOf_i64_length xs
  have hjoin : (bytes buf (bytesOf (t := i64) xs) ⋆
      bytes (buf + BitVec.ofNat 64 (8 * xs.length)) bsTail) =
      bytes buf (bytesOf (t := i64) xs ++ bsTail) := by
    have ha := Mem.At_append_sep (bytesOf (t := i64) xs) bsTail buf
      (by simp [hlen_prefix, hlenTail]; omega)
    rw [hlen_prefix] at ha
    exact ha.symm
  have hm4 : (bytes v hdr.toBytes ⋆
      bytes buf (bytesOf (t := i64) xs ++ bsTail) ⋆ R) m := by
    have ha : ((bytes buf (bytesOf (t := i64) xs) ⋆
        bytes (buf + BitVec.ofNat 64 (8 * xs.length)) bsTail) ⋆
        (bytes v hdr.toBytes ⋆ R)) m := sep_cast hm3 (by ac_rfl)
    rw [hjoin] at ha
    exact sep_cast ha (by ac_rfl)
  refine ⟨bytesOf (t := i64) xs ++ bsTail, ?_, ?_, hm4⟩
  · simp [hlen_prefix, hlenTail]; omega
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem Vec.bytes_to_At {v p2 : BitVec 64} {cap newBufCap : Nat}
    {xs : List (BitVec 64)} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : p2 ≠ 0#64) (hlen : bs.length = newBufCap)
    (hfit : 8 * xs.length ≤ newBufCap) (h264 : newBufCap ≤ 2 ^ 64)
    (htake : bs.take (8 * xs.length) = bytesOf (t := i64) xs)
    (hm : (bytes v
      ({ data := p2, len := BitVec.ofNat 64 xs.length,
         cap := BitVec.ofNat 64 cap } : C0Vec).toBytes ⋆ bytes p2 bs ⋆ R) m) :
    (Vec.At v p2 cap newBufCap xs ⋆ R) m := by
  let hdr : C0Vec := { data := p2, len := BitVec.ofNat 64 xs.length, cap := BitVec.ofNat 64 cap }
  have hm0 : (bytes v hdr.toBytes ⋆ bytes p2 bs ⋆ R) m := hm
  have hsp : bytes p2 bs =
      (bytes p2 (bs.take (8 * xs.length)) ⋆
       bytes (p2 + BitVec.ofNat 64 (8 * xs.length)) (bs.drop (8 * xs.length))) := by
    have h1 := Mem.At_append_sep (bs.take (8 * xs.length)) (bs.drop (8 * xs.length)) p2
      (by simp [List.length_take, List.length_drop, hlen]; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at h1
    exact h1
  rw [htake] at hsp
  have hbytes_xs : bytes p2 (bytesOf (t := i64) xs) = array64 p2 xs :=
    (array64_eq_bytes p2 xs (by omega)).symm
  rw [hbytes_xs] at hsp
  have hm1 : (bytes (p2 + BitVec.ofNat 64 (8 * xs.length)) (bs.drop (8 * xs.length)) ⋆
      (bytes v hdr.toBytes ⋆ array64 p2 xs ⋆ R)) m := by
    have ha : (bytes v hdr.toBytes ⋆ bytes p2 bs ⋆ R) m := hm0
    rw [hsp] at ha
    exact sep_cast ha (by ac_rfl)
  have hlen_drop : (bs.drop (8 * xs.length)).length = newBufCap - 8 * xs.length := by
    simp [List.length_drop, hlen]
  have hm2 : (region (p2 + BitVec.ofNat 64 (8 * xs.length)) (newBufCap - 8 * xs.length) ⋆
      (bytes v hdr.toBytes ⋆ array64 p2 xs ⋆ R)) m := by
    have hr := sep_mono (fun _ hx => bytes_to_region hx) hm1
    rwa [hlen_drop] at hr
  unfold Vec.At
  rw [ite_eq_right hb]
  exact sep_cast hm2 (by ac_rfl)

theorem vecReallocLive_ne {live : AllocMap} {oldBuf newBuf : BitVec 64} {newCap : Nat}
    {q : BitVec 64} (hne1 : q ≠ oldBuf) (hne2 : q ≠ newBuf) :
    vecReallocLive live oldBuf newBuf newCap q = live q := by
  unfold vecReallocLive
  rw [AllocMap.insert_ne _ hne2]
  split
  · rfl
  · exact AllocMap.erase_ne _ hne1

theorem specs_sigs : specs.map SpecEntry.sig = c0_vec_fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

end

end LeanQbe.T.Std.Containers.Spec.Vec
