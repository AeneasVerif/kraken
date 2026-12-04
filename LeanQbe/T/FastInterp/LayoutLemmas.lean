/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas

/-!
# Contiguous `base = 0` Layout & Extraction Lemmas (`LeanQbe.T.FastInterp.LayoutLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports, never assuming `USize.size = 2^64`) for the
`base = 0` contiguous 3-buffer layout `[0, len1) [len1, len1 + len2) [len1 + len2, +outlen)`:
- `initMem_size`, `initMem_lt_usize`, `initMemRaw_data_toList`
- `layout_sep_at` and `layout_sep` (`base = 0`)
- `initMemRaw_refines` and `initMem_refines`
- `extractOut_of_loadBytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. `zeroBytes` & `initMem` Structural Lemmas -/

public theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

public theorem zeroBytes_data_toList (n : Nat) :
    (zeroBytes n).data.toList = List.replicate n 0 := by
  simp [zeroBytes]

private theorem byteArray_append_data_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp

public theorem initMemRaw_size (bs1 bs2 : ByteArray) (outlen : Nat) :
    (initMemRaw bs1 bs2 outlen).size = bs1.size + bs2.size + outlen := by
  simp only [initMemRaw, ByteArray.size_append, zeroBytes_size]

public theorem initMemRaw_data_toList (bs1 bs2 : ByteArray) (outlen : Nat) :
    (initMemRaw bs1 bs2 outlen).data.toList =
      bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0 := by
  simp only [initMemRaw, byteArray_append_data_toList, zeroBytes_data_toList]

public theorem initMem_size {bs1 bs2 mem : ByteArray} {outlen : Nat}
    (h : initMem bs1 bs2 outlen = some mem) :
    mem.size = bs1.size + bs2.size + outlen := by
  unfold initMem at h
  split at h
  · cases h; exact initMemRaw_size bs1 bs2 outlen
  · cases h

public theorem initMem_lt_usize {bs1 bs2 mem : ByteArray} {outlen : Nat}
    (h : initMem bs1 bs2 outlen = some mem) :
    mem.size < USize.size := by
  unfold initMem at h
  split at h
  · next hfit =>
    cases h
    rw [initMemRaw_size]
    exact hfit
  · cases h

/-! ## 2. Separation-Logic Layout & `initMem_refines` -/

/-- Separation-logic decomposition of `(bs1 ++ bs2 ++ List.replicate n 0).At base`
for any starting address `base` without wraparound. -/
public theorem layout_sep_at (base : BitVec 64) (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n ≤ 2 ^ 64) :
    (bytes base bs1 ⋆
      bytes (base + BitVec.ofNat 64 bs1.length) bs2 ⋆
      region (base + BitVec.ofNat 64 (bs1.length + bs2.length)) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At base) := by
  have hsep12 : Eq ((bs1 ++ bs2).At base) =
      Eq (bs1.At base) ⋆ Eq (bs2.At (base + BitVec.ofNat 64 bs1.length)) :=
    Mem.At_append_sep bs1 bs2 base (by omega)
  have hsep12o : Eq (((bs1 ++ bs2) ++ List.replicate n 0).At base) =
      Eq ((bs1 ++ bs2).At base) ⋆
        Eq ((List.replicate n 0).At (base + BitVec.ofNat 64 (bs1 ++ bs2).length)) :=
    Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) base
      (by rw [List.length_append, List.length_replicate]; exact hfit)
  have haddr : base + BitVec.ofNat 64 (bs1 ++ bs2).length =
      base + BitVec.ofNat 64 (bs1.length + bs2.length) := by
    rw [List.length_append]
  have hm0 : Eq ((bs1 ++ bs2 ++ List.replicate n 0).At base)
      ((bs1 ++ bs2 ++ List.replicate n 0).At base) := rfl
  rw [hsep12o, hsep12, haddr] at hm0
  unfold bytes
  exact sep_mono_r (fun _ hm3 => ⟨List.replicate n 0, List.length_replicate, hm3.symm⟩) hm0

/-- Separation-logic decomposition of the `base = 0` contiguous 3-buffer memory
`(bs1 ++ bs2 ++ List.replicate n 0).At 0`. -/
public theorem layout_sep (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n ≤ 2 ^ 64) :
    (bytes p1 bs1 ⋆ bytes (p2 bs1.length) bs2 ⋆ region (po bs1.length bs2.length) n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At p1) := by
  have h := layout_sep_at p1 bs1 bs2 n hfit
  simpa [p1, p2, po, BitVec.zero_add] using h

/-- `MemRefines` holds for the initial `initMemRaw` byte array relative to the canonical
`base = 0` heap `(bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At 0`. -/
public theorem initMemRaw_refines (bs1 bs2 : ByteArray) (outlen : Nat)
    (hfit : bs1.size + bs2.size + outlen < USize.size) :
    MemRefines (initMemRaw bs1 bs2 outlen)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1) := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  let L := bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0
  have hLlen : L.length = bs1.size + bs2.size + outlen := by
    dsimp only [L]
    rw [List.length_append, List.length_append, List.length_replicate,
      Array.length_toList, Array.length_toList]
    rfl
  have hmem_sz : (initMemRaw bs1 bs2 outlen).size = L.length := by
    rw [initMemRaw_size, hLlen]
  intro q b hq
  have hmem_in : q ∈ L.At p1 := by
    rw [ExtHashMap.get?_eq_getElem?] at hq
    exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
  obtain ⟨j, hj, hq_eq⟩ := (mem_At_iff L p1 q).mp hmem_in
  have hj64 : j < 2 ^ 64 := by omega
  have hq_toNat : q.toNat = j := by
    subst hq_eq
    rw [p1]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  have hlt : q.toNat < (initMemRaw bs1 bs2 outlen).size := by omega
  refine ⟨hlt, ?_⟩
  have hget_at : (L.At p1).get? q = some L[j] := by
    subst hq_eq
    rw [get?_At_idx L p1 j (by omega) (by omega), List.getElem?_eq_getElem hj]
  rw [hq] at hget_at
  have hb : b = L[j] := Option.some.inj hget_at
  have hlist := initMemRaw_data_toList bs1 bs2 outlen
  have hget_mem : (initMemRaw bs1 bs2 outlen)[q.toNat]'hlt =
      (initMemRaw bs1 bs2 outlen).data.toList[j]'(by
        rw [Array.length_toList]; change j < (initMemRaw bs1 bs2 outlen).size; omega) := by
    show (initMemRaw bs1 bs2 outlen).data[q.toNat] = _
    rw [Array.getElem_toList]
    congr 1
  rw [hget_mem, hb]
  exact (fun (xs ys : List UInt8) (hxy : xs = ys) (hx : j < xs.length) (hy : j < ys.length) => by
    subst hxy; rfl) _ L hlist
    (by rw [Array.length_toList]; change j < (initMemRaw bs1 bs2 outlen).size; omega) hj

/-- `MemRefines` for a successful `initMem bs1 bs2 outlen = some mem` result. -/
public theorem initMem_refines {bs1 bs2 mem : ByteArray} {outlen : Nat}
    (hinit : initMem bs1 bs2 outlen = some mem) :
    MemRefines mem ((bs1.data.toList ++ bs2.data.toList ++ List.replicate outlen 0).At p1) := by
  unfold initMem at hinit
  split at hinit
  · next hfit =>
    cases hinit
    exact initMemRaw_refines bs1 bs2 outlen hfit
  · cases hinit

/-! ## 3. Output Extraction Bridge (`extractOut_of_loadBytes`) -/

private theorem ba_extract_data_toList (a : ByteArray) (s e : Nat) :
    (a.extract s e).data.toList = (a.data.toList.drop s).take (e - s) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

public theorem extractOut_of_loadBytes {mem' : ByteArray} {m' : Mem 64}
    {len1 len2 outlen : Nat} {out : List UInt8}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : len1 + len2 + outlen ≤ mem'.size)
    (hload : m'.loadBytes (po len1 len2) outlen = some out) :
    extractOut len1 len2 outlen mem' = ⟨out.toArray⟩ := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  unfold extractOut
  by_cases h0 : outlen = 0
  · subst h0
    rw [mem_loadBytes_def] at hload
    simp only [List.range_zero, List.map_nil, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at hload
    subst hload
    rfl
  · have hk : 1 ≤ outlen := Nat.pos_of_ne_zero h0
    have hbeq : (outlen == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hslice⟩ := memRefines_loadBytes href hsz hk hload
    have hpo_toNat : (po len1 len2).toNat = len1 + len2 := by
      rw [po, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hpo_toNat] at hslice
    have hlist : (mem'.extract (len1 + len2) (len1 + len2 + outlen)).data.toList = out := by
      rw [ba_extract_data_toList,
        show (len1 + len2 + outlen) - (len1 + len2) = outlen by omega,
        ← baSlice_eq_drop_take mem' (len1 + len2) outlen hfit, hslice]
    have harr : (mem'.extract (len1 + len2) (len1 + len2 + outlen)).data = out.toArray := by
      rw [← Array.toArray_toList (xs := (mem'.extract (len1 + len2) (len1 + len2 + outlen)).data),
        hlist]
    cases h_ex : mem'.extract (len1 + len2) (len1 + len2 + outlen) with
    | mk d =>
      rw [h_ex] at harr
      dsimp at harr
      rw [harr]

end LeanQbe.T.FastInterp
