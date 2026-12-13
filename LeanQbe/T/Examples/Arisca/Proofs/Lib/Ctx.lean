/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabChain
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# `ArCtx` Region & `c0_record_bytes!` Equivalence (`Arisca.Proofs.Lib.Ctx`)

`SlabChain`-backed `region cx 776 ↔ ∃ s, arCtxMem cx s` conversions and `c0_record_bytes!`
(`Spec.ArCtx`) bijection / `FrameCalc` bridges for `ArCtxState`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.Bedrock2.Test

/-! ## 1. `ArCtx` `SlabChain` Region Equivalence -/

private def arCtxSegs (s : ArCtxState) (hl : ArCtxLengthsOk s) : List SlabSeg :=
  [ SlabSeg.ofArray64 s.blk0 26 rfl
  , SlabSeg.ofArray64 s.g_lmask 6 hl.g_lmask
  , SlabSeg.ofArray64 s.g_tin 3 hl.g_tin
  , SlabSeg.ofArray64 s.g_tto 2 hl.g_tto
  , SlabSeg.ofArray64 s.blk1 6 rfl
  , SlabSeg.ofArray64 s.tm 2 hl.tm
  , SlabSeg.ofArray64 s.ts 2 hl.ts
  , SlabSeg.ofArray64 s.tl 2 hl.tl
  , SlabSeg.ofArray64 s.th 2 hl.th
  , SlabSeg.ofArray64 s.pool 2 hl.pool
  , SlabSeg.ofArray64 s.blk2 24 rfl
  , SlabSeg.ofArrayExact i32 s.u32Blk 84 rfl
  , SlabSeg.ofArrayExact i32 s.g_outs 8 (by simp [Ty.bytes, Ty.size, hl.g_outs])
  , SlabSeg.ofArrayExact i32 s.g_innet 12 (by simp [Ty.bytes, Ty.size, hl.g_innet])
  , SlabSeg.ofArrayExact i32 s.g_inneg 12 (by simp [Ty.bytes, Ty.size, hl.g_inneg])
  , SlabSeg.ofArrayExact i32 s.g_lnode 24 (by simp [Ty.bytes, Ty.size, hl.g_lnode])
  , SlabSeg.ofArrayExact i32 s.g_vs 16 (by simp [Ty.bytes, Ty.size, hl.g_vs])
  , SlabSeg.ofCell i32 s.pad_end ]

private theorem arCtxSegs_totalBytes (s : ArCtxState) (hl : ArCtxLengthsOk s) :
    SlabChain.totalBytes (arCtxSegs s hl) = 776 := by
  simp [arCtxSegs, SlabChain.totalBytes, SlabSeg.ofArray64, SlabSeg.ofArrayExact, SlabSeg.ofCell,
    Ty.bytes, Ty.size]

private theorem arCtxTree_eval_eq_slab (cx : BitVec 64) (s : ArCtxState) (hl : ArCtxLengthsOk s) :
    (arCtxTree cx s).eval = SlabChain.eval cx (arCtxSegs s hl) := by
  simp only [arCtxTree, SepTree.eval, SlabChain.eval, arCtxSegs,
    SlabSeg.ofArray64, SlabSeg.ofArrayExact, SlabSeg.ofCell, Ty.bytes, Ty.size,
    ptr_add_ofNat, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat, sep_emp]
  sep_perm

public theorem arCtxMem_to_region {cx : BitVec 64} {s : ArCtxState} {m : Mem 64}
    (hm : arCtxMem cx s m) : region cx 776 m := by
  rcases hm with ⟨hl, ht⟩
  rw [arCtxTree_eval_eq_slab cx s hl] at ht
  exact SlabChain.to_region_eq (arCtxSegs_totalBytes s hl) (by decide) ht

private theorem map_range_getD {α : Type _} (l : List α) (d : α) (n : Nat) (h : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

/-! ## 2. `c0_record_bytes!` (`Spec.ArCtx`) Bijection & `FrameCalc` Bridges -/

@[simp, grind =] public theorem mkC0Arr_toList {α : Type} (n : Nat) (d : α) (xs : List α)
    (h : xs.length = n) : (mkC0Arr n d xs).toList = xs :=
  map_range_getD xs d n h

@[simp, grind =] public theorem mkC0Arr_get {α : Type} [Inhabited α] (n : Nat) (d : α)
    (xs : List α) (i : Nat) (hi : i < n) : (mkC0Arr n d xs).get i = xs.getD i d := by
  simp [FC.C0Arr.get, mkC0Arr, List.getD_eq_getElem?_getD, hi]

@[simp, grind =] public theorem mkC0Arr_set {α : Type} (n : Nat) (d : α) (xs : List α)
    (i : Nat) (v : α) (h : xs.length = n) :
    mkC0Arr n d (xs.set i v) = (mkC0Arr n d xs).set i v := by
  apply FC.C0Arr.ext
  rw [mkC0Arr_toList n d (xs.set i v) (by simp [h]), FC.C0Arr.toList_set, mkC0Arr_toList n d xs h]

@[simp, grind =] public theorem arCtxLengthsOk_iff (s : ArCtxState) :
    ArCtxLengthsOk s ↔
      s.g_lmask.length = 6 ∧ s.g_tin.length = 3 ∧ s.g_tto.length = 2 ∧
      s.tm.length = 2 ∧ s.ts.length = 2 ∧ s.tl.length = 2 ∧ s.th.length = 2 ∧
      s.pool.length = 2 ∧ s.g_outs.length = 2 ∧ s.g_innet.length = 3 ∧
      s.g_inneg.length = 3 ∧ s.g_lnode.length = 6 ∧ s.g_vs.length = 4 := by
  constructor
  · intro h
    exact ⟨h.g_lmask, h.g_tin, h.g_tto, h.tm, h.ts, h.tl, h.th, h.pool,
      h.g_outs, h.g_innet, h.g_inneg, h.g_lnode, h.g_vs⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

public theorem arCtxLengthsOk_toArCtxState (r : ArCtx) : ArCtxLengthsOk (toArCtxState r) :=
  ⟨r.g_lmask.length_toList, r.g_tin.length_toList, r.g_tto.length_toList,
   r.tm.length_toList, r.ts.length_toList, r.tl.length_toList, r.th.length_toList,
   r.pool.length_toList, r.g_outs.length_toList, r.g_innet.length_toList,
   r.g_inneg.length_toList, r.g_lnode.length_toList, r.g_vs.length_toList⟩

public theorem arCtxLengthsOk_set_g_tto {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_tto := s.g_tto.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

public theorem arCtxLengthsOk_set_g_vs {s : ArCtxState} {vs : List (BitVec 32)}
    (h : ArCtxLengthsOk s) (hv : vs.length = s.g_vs.length) :
    ArCtxLengthsOk { s with g_vs := vs } := by
  simp only [arCtxLengthsOk_iff] at h ⊢; rw [hv]; exact h

public theorem arCtxLengthsOk_set_g_tin {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_tin := s.g_tin.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

public theorem arCtxLengthsOk_set_g_lnode {s : ArCtxState} (i : Nat) (v : BitVec 32)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_lnode := s.g_lnode.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

public theorem arCtxLengthsOk_set_g_lmask {s : ArCtxState} (i : Nat) (v : BitVec 64)
    (h : ArCtxLengthsOk s) : ArCtxLengthsOk { s with g_lmask := s.g_lmask.set i v } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; exact h

public theorem arCtxLengthsOk_set_g_in {s : ArCtxState} (h : ArCtxLengthsOk s)
    (i : Nat) (v1 v2 : BitVec 32) {vs : List (BitVec 32)}
    (hvs : vs.length = s.g_vs.length) :
    ArCtxLengthsOk { s with
      g_innet := s.g_innet.set i v1, g_inneg := s.g_inneg.set i v2, g_vs := vs } := by
  simp only [arCtxLengthsOk_iff, List.length_set] at h ⊢; rw [hvs]; exact h

@[simp] public theorem toArCtxState_toArCtx {s : ArCtxState} (hl : ArCtxLengthsOk s) :
    toArCtxState s.toArCtx = s := by
  cases s
  simp only [toArCtxState, ArCtxState.toArCtx,
    mkC0Arr_toList _ _ _ hl.g_lmask, mkC0Arr_toList _ _ _ hl.g_tin,
    mkC0Arr_toList _ _ _ hl.g_tto, mkC0Arr_toList _ _ _ hl.tm,
    mkC0Arr_toList _ _ _ hl.ts, mkC0Arr_toList _ _ _ hl.tl,
    mkC0Arr_toList _ _ _ hl.th, mkC0Arr_toList _ _ _ hl.pool,
    mkC0Arr_toList _ _ _ hl.g_outs, mkC0Arr_toList _ _ _ hl.g_innet,
    mkC0Arr_toList _ _ _ hl.g_inneg, mkC0Arr_toList _ _ _ hl.g_lnode,
    mkC0Arr_toList _ _ _ hl.g_vs]

@[simp] public theorem toArCtx_toArCtxState (r : ArCtx) : (toArCtxState r).toArCtx = r := by
  have hmk : ∀ {α : Type} {n : Nat} (d : α) (a : FC.C0Arr α n), mkC0Arr n d a.toList = a :=
    fun {_ n} d a => FC.C0Arr.ext (mkC0Arr_toList n d a.toList a.length_toList)
  cases r
  simp only [ArCtxState.toArCtx, toArCtxState, hmk]

private theorem array64_eq_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  have hb8 : i64.bytes = 8 := by decide
  funext m; apply propext; constructor
  · intro hm; rw [array64_eq_array] at hm
    exact (array_eq_bytesOf (t := i64) a xs (hb8 ▸ hfit) hm).symm
  · intro hm; rw [← hm, array64_eq_array]
    exact array_bytes (t := i64) a xs (hb8 ▸ hfit)

private theorem array_i32_eq_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem bytes_append_sep_eq (a : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) = bytes a (xs ++ ys) :=
  (Mem.At_append_sep xs ys a hfit).symm

private theorem cell_i32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v = bytes a (Int.toBytes 4 v.toInt) := rfl

private theorem arCtx_c0Arr64 (a : BitVec 64) {n : Nat} (xs : FC.C0Arr (BitVec 64) n)
    (hfit : 8 * n ≤ 2 ^ 64) :
    array64 a xs.toList = bytes a (FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) xs) :=
  (FC.bytes_c0Arr_i64_eq_array64 a xs hfit).symm

private theorem arCtx_c0Arr32 (a : BitVec 64) {n : Nat} (xs : FC.C0Arr (BitVec 32) n)
    (hfit : 4 * n ≤ 2 ^ 64) :
    array (t := i32) a xs.toList = bytes a (FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) xs) :=
  (FC.bytes_c0Arr_i32_eq_array a xs hfit).symm

private theorem merge_at_cx (cx off : BitVec 64) (xs ys : List UInt8) (kx ky : Nat)
    (hx : xs.length = kx) (hy : ys.length = ky)
    (hoff : off = BitVec.ofNat 64 kx) (hfit : kx + ky ≤ 2 ^ 64) :
    (bytes cx xs ⋆ bytes (cx + off) ys) = bytes cx (xs ++ ys) := by
  subst hx hy; rw [hoff]; exact bytes_append_sep_eq cx xs ys hfit

private theorem arCtxTree_toArCtxState_eq_bytes (cx : BitVec 64) (r : ArCtx) :
    (arCtxTree cx (toArCtxState r)).eval = bytes cx r.toBytes := by
  have hb8 : i64.bytes = 8 := rfl
  have hb4 : i32.bytes = 4 := rfl
  let s := toArCtxState r
  let b0 := bytesOf (t := i64) s.blk0
  let b1 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.g_lmask
  let b2 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.g_tin
  let b3 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.g_tto
  let b4 := bytesOf (t := i64) s.blk1
  let b5 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.tm
  let b6 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.ts
  let b7 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.tl
  let b8 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.th
  let b9 := FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64) r.pool
  let b10 := bytesOf (t := i64) s.blk2
  let b11 := bytesOf (t := i32) s.u32Blk
  let b12 := FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) r.g_outs
  let b13 := FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) r.g_innet
  let b14 := FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) r.g_inneg
  let b15 := FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) r.g_lnode
  let b16 := FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32) r.g_vs
  let b17 := Int.toBytes 4 r.pad_end.toInt
  have hl0 : b0.length = 208 := by dsimp only [b0]; rw [bytesOf_length, hb8]; rfl
  have hl1 : b1.length = 48 := FC.c0ArrToBytes_bits_length 8 64 6 r.g_lmask
  have hl2 : b2.length = 24 := FC.c0ArrToBytes_bits_length 8 64 3 r.g_tin
  have hl3 : b3.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.g_tto
  have hl4 : b4.length = 48 := by dsimp only [b4]; rw [bytesOf_length, hb8]; rfl
  have hl5 : b5.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.tm
  have hl6 : b6.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.ts
  have hl7 : b7.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.tl
  have hl8 : b8.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.th
  have hl9 : b9.length = 16 := FC.c0ArrToBytes_bits_length 8 64 2 r.pool
  have hl10 : b10.length = 192 := by dsimp only [b10]; rw [bytesOf_length, hb8]; rfl
  have hl11 : b11.length = 84 := by dsimp only [b11]; rw [bytesOf_length, hb4]; rfl
  have hl12 : b12.length = 8 := FC.c0ArrToBytes_bits_length 4 32 2 r.g_outs
  have hl13 : b13.length = 12 := FC.c0ArrToBytes_bits_length 4 32 3 r.g_innet
  have hl14 : b14.length = 12 := FC.c0ArrToBytes_bits_length 4 32 3 r.g_inneg
  have hl15 : b15.length = 24 := FC.c0ArrToBytes_bits_length 4 32 6 r.g_lnode
  have hl16 : b16.length = 16 := FC.c0ArrToBytes_bits_length 4 32 4 r.g_vs
  have hl17 : b17.length = 4 := Int.toBytes_length 4 r.pad_end.toInt
  have h1 : (arCtxTree cx s).eval =
      bytes cx b0 ⋆ bytes (cx + 208) b1 ⋆ bytes (cx + 256) b2 ⋆ bytes (cx + 280) b3 ⋆
      bytes (cx + 296) b4 ⋆ bytes (cx + 344) b5 ⋆ bytes (cx + 360) b6 ⋆ bytes (cx + 376) b7 ⋆
      bytes (cx + 392) b8 ⋆ bytes (cx + 408) b9 ⋆ bytes (cx + 424) b10 ⋆ bytes (cx + 616) b11 ⋆
      bytes (cx + 700) b12 ⋆ bytes (cx + 708) b13 ⋆ bytes (cx + 720) b14 ⋆ bytes (cx + 732) b15 ⋆
      bytes (cx + 756) b16 ⋆ bytes (cx + 772) b17 := by
    dsimp only [arCtxTree, SepTree.eval]
    rw [array64_eq_bytes cx s.blk0 (by simp [ArCtxState.blk0]),
      array64_eq_bytes (cx + 296) s.blk1 (by simp [ArCtxState.blk1]),
      array64_eq_bytes (cx + 424) s.blk2 (by simp [ArCtxState.blk2]),
      array_i32_eq_bytes (cx + 616) s.u32Blk (by simp [ArCtxState.u32Blk])]
    change (bytes cx b0 ⋆ array64 (cx + 208) r.g_lmask.toList ⋆
      (array64 (cx + 256) r.g_tin.toList ⋆ array64 (cx + 280) r.g_tto.toList) ⋆
      (bytes (cx + 296) b4 ⋆ array64 (cx + 344) r.tm.toList ⋆
        (array64 (cx + 360) r.ts.toList ⋆ (array64 (cx + 376) r.tl.toList ⋆
          array64 (cx + 392) r.th.toList))) ⋆
      (array64 (cx + 408) r.pool.toList ⋆ bytes (cx + 424) b10 ⋆
        (bytes (cx + 616) b11 ⋆ array (t := i32) (cx + 700) r.g_outs.toList) ⋆
        (array (t := i32) (cx + 708) r.g_innet.toList ⋆
          array (t := i32) (cx + 720) r.g_inneg.toList ⋆
          (array (t := i32) (cx + 732) r.g_lnode.toList ⋆
            (array (t := i32) (cx + 756) r.g_vs.toList ⋆
              cell (t := i32) (cx + 772) r.pad_end))))) = _
    rw [arCtx_c0Arr64 (cx + 208) r.g_lmask (by decide),
      arCtx_c0Arr64 (cx + 256) r.g_tin (by decide),
      arCtx_c0Arr64 (cx + 280) r.g_tto (by decide),
      arCtx_c0Arr64 (cx + 344) r.tm (by decide),
      arCtx_c0Arr64 (cx + 360) r.ts (by decide),
      arCtx_c0Arr64 (cx + 376) r.tl (by decide),
      arCtx_c0Arr64 (cx + 392) r.th (by decide),
      arCtx_c0Arr64 (cx + 408) r.pool (by decide),
      arCtx_c0Arr32 (cx + 700) r.g_outs (by decide),
      arCtx_c0Arr32 (cx + 708) r.g_innet (by decide),
      arCtx_c0Arr32 (cx + 720) r.g_inneg (by decide),
      arCtx_c0Arr32 (cx + 732) r.g_lnode (by decide),
      arCtx_c0Arr32 (cx + 756) r.g_vs (by decide),
      cell_i32_eq_bytes (cx + 772) r.pad_end]
    simp only [← sep_assoc]; rfl
  change (arCtxTree cx s).eval = bytes cx r.toBytes
  rw [h1]
  rw [merge_at_cx cx 208 b0 b1 208 48 hl0 hl1 rfl (by decide)]
  rw [merge_at_cx cx 256 _ b2 256 24 (by simp [hl0, hl1]) hl2 rfl (by decide)]
  rw [merge_at_cx cx 280 _ b3 280 16 (by simp [hl0, hl1, hl2]) hl3 rfl (by decide)]
  rw [merge_at_cx cx 296 _ b4 296 48 (by simp [hl0, hl1, hl2, hl3]) hl4 rfl (by decide)]
  rw [merge_at_cx cx 344 _ b5 344 16 (by simp [hl0, hl1, hl2, hl3, hl4]) hl5 rfl (by decide)]
  rw [merge_at_cx cx 360 _ b6 360 16 (by simp [hl0, hl1, hl2, hl3, hl4, hl5]) hl6 rfl (by decide)]
  rw [merge_at_cx cx 376 _ b7 376 16
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6]) hl7 rfl (by decide)]
  rw [merge_at_cx cx 392 _ b8 392 16
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]) hl8 rfl (by decide)]
  rw [merge_at_cx cx 408 _ b9 408 16
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8]) hl9 rfl (by decide)]
  rw [merge_at_cx cx 424 _ b10 424 192
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9]) hl10 rfl (by decide)]
  rw [merge_at_cx cx 616 _ b11 616 84
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]) hl11 rfl (by decide)]
  rw [merge_at_cx cx 700 _ b12 700 8
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11]) hl12 rfl (by decide)]
  rw [merge_at_cx cx 708 _ b13 708 12
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12])
    hl13 rfl (by decide)]
  rw [merge_at_cx cx 720 _ b14 720 12
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13])
    hl14 rfl (by decide)]
  rw [merge_at_cx cx 732 _ b15 732 24
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14])
    hl15 rfl (by decide)]
  rw [merge_at_cx cx 756 _ b16 756 16
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15])
    hl16 rfl (by decide)]
  rw [merge_at_cx cx 772 _ b17 772 4
    (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11,
              hl12, hl13, hl14, hl15, hl16])
    hl17 rfl (by decide)]
  refine congrArg (bytes cx) ?_
  dsimp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    s, toArCtxState, ArCtxState.blk0, ArCtxState.blk1, ArCtxState.blk2, ArCtxState.u32Blk,
    ArCtx.toBytes, bytesOf, toBits, Ty.bytes, Ty.size]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil,
    BitVec.setWidth_eq, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul]

private theorem arCtxTree_eval_eq_bytes (cx : BitVec 64) (s : ArCtxState) (hl : ArCtxLengthsOk s) :
    (arCtxTree cx s).eval = bytes cx s.toArCtx.toBytes := by
  conv => lhs; rw [← toArCtxState_toArCtx hl]
  exact arCtxTree_toArCtxState_eq_bytes cx s.toArCtx

public theorem arCtxMem_eq_bytes {cx : BitVec 64} {s : ArCtxState} (hl : ArCtxLengthsOk s) :
    arCtxMem cx s = bytes cx s.toArCtx.toBytes := by
  funext m
  exact propext ⟨fun h => (arCtxTree_eval_eq_bytes cx s hl ▸ h.2),
    fun h => ⟨hl, arCtxTree_eval_eq_bytes cx s hl ▸ h⟩⟩

private theorem arCtxMem_eq_At {cx : BitVec 64} {s : ArCtxState} (hl : ArCtxLengthsOk s) :
    arCtxMem cx s = Eq (s.toArCtx.At cx) :=
  arCtxMem_eq_bytes hl

public theorem arCtxMem_lengths {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arCtxMem cx s ⋆ R) m) : ArCtxLengthsOk s :=
  (sep_pure_l.mp hm).1

public theorem arCtxMem_to_bytes_rule (cx : BitVec 64) (s : ArCtxState) (m : Mem 64)
    (hm : arCtxMem cx s m) : ArCtxLengthsOk s ∧ bytes cx s.toArCtx.toBytes m :=
  ⟨hm.1, (congrFun (arCtxMem_eq_bytes hm.1) m).mp hm⟩

public theorem arCtxMem_of_bytes_rule (cx : BitVec 64) (s : ArCtxState) (hl : ArCtxLengthsOk s)
    (m : Mem 64) (hm : bytes cx s.toArCtx.toBytes m) : arCtxMem cx s m :=
  (congrFun (arCtxMem_eq_bytes hl) m).mpr hm

private theorem region_to_arCtxMem {cx : BitVec 64} {m : Mem 64} (hm : region cx 776 m) :
    ∃ s : ArCtxState, arCtxMem cx s m := by
  obtain ⟨r, hr⟩ := ArCtx.of_region hm
  refine ⟨toArCtxState r, ?_⟩
  rw [arCtxMem_eq_bytes (arCtxLengthsOk_toArCtxState r), toArCtx_toArCtxState]
  exact hr

end LeanQbe.T.Examples.Arisca.Proofs.Lib
