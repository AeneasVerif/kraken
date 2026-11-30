/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap.Base
public import LeanQbe.T.Logic.FrameCalc.Registry

/-!
# Shared Pure Helper Lemmas for `Proofs.Heap` (`Proofs.Heap.Basic`)

Pure `HeapOk`, `FullHdr`, and `BitVec` index arithmetic helpers shared across the per-function
WP proofs in `Proofs/Heap/*.lean` (zero `Src.*` imports, zero `Proof.*` imports, zero
module-wide `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Heap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap

/-- `framecalc` definitional equation for `HeapMem` (enables on-demand unfolding and repacking). -/
@[framecalc] public theorem heapMem_eq (p : BitVec 64) (h : FullHdr)
    (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) :
    HeapMem p h hp ps sc =
      (Eq (h.At p) ⋆ array (t := i32) h.heap hp ⋆ array (t := i32) h.pos ps ⋆
        array64 h.score sc) :=
  rfl

/-- Updating `FullHdr.heap_len` preserves `HeapOk`. -/
public theorem heapOk_set_heap_len {h : FullHdr} {hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    (hl : BitVec 64) (hok : HeapOk h hp ps sc) : HeapOk (h.set_heap_len hl) hp ps sc :=
  ⟨hok.cur_vars_lt, hok.hp_len, hok.ps_len, hok.sc_len⟩

/-- Length-preserving updates to `heap` and `pos` preserve `HeapOk`. -/
public theorem heapOk_upd {h : FullHdr} {hp ps hp' ps' : List (BitVec 32)} {sc : List (BitVec 64)}
    (hok : HeapOk h hp ps sc) (hhp : hp'.length = hp.length) (hps : ps'.length = ps.length) :
    HeapOk h hp' ps' sc :=
  ⟨hok.cur_vars_lt, hhp ▸ hok.hp_len, hps ▸ hok.ps_len, hok.sc_len⟩

/-- Setting `heap_len` to its existing value is the identity on `FullHdr`. -/
public theorem fullHdr_set_heap_len_self (h : FullHdr) : h.set_heap_len h.heap_len = h := by
  cases h; rfl

/-- Parent index arithmetic for `kissat_bubble_up`: `((i - 1) >>> 1).toNat = (i.toNat - 1) / 2`. -/
public theorem u32_sub1_lshr1_toNat {i : BitVec 32} (hi : 0 < i.toNat) :
    ((i - 1#32) >>> 1#32).toNat = (i.toNat - 1) / 2 := by
  rw [show ((i - 1#32) >>> 1#32) = (i - 1#32) >>> 1 from rfl]
  have hi_lt := i.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Parent index strictly decreases when `0 < i.toNat`. -/
public theorem u32_sub1_lshr1_lt {i : BitVec 32} (hi : 0 < i.toNat) :
    ((i - 1#32) >>> 1#32).toNat < i.toNat := by
  rw [u32_sub1_lshr1_toNat hi]; omega

/-- Left-child index arithmetic for `kissat_bubble_down`. -/
public theorem bv64_shl1_add1_toNat (i : BitVec 32) :
    (i.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * i.toNat + 1 := by
  have hi_lt := i.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Right-child index arithmetic for `kissat_bubble_down`. -/
public theorem bv64_shl1_add2_toNat (i : BitVec 32) :
    (i.setWidth 64 <<< (1 : Nat) + 1#64 + 1#64).toNat = 2 * i.toNat + 2 := by
  have hi_lt := i.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Truncating a `BitVec 64` below `2^32` to `BitVec 32` preserves `.toNat`. -/
public theorem bv64_setWidth32_toNat_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  bv_omega

end LeanQbe.T.Examples.Kissat.Proofs.Heap
