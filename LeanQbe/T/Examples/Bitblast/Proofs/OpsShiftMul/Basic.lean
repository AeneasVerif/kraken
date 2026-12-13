/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Shared Pure-Lits Helpers for `Proofs.OpsShiftMul.*` (`Proofs.OpsShiftMul.Basic`)

Shared BitVec arithmetic, array-update invariants, and postcondition-closing lemmas for the
6 pure `lits` functions in `OpsShiftMul`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public theorem ops_getD_eq_getElem {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem pureOp_bad_decide_false {hdr : BVHdrState} {aOff w : BitVec 32} {capOk : Prop}
    [Decidable capOk] (hbad : hdr.oom ≠ 0#32 ∨ sliceOkBool hdr aOff w = false) :
    decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧ capOk) = false := by
  rw [decide_eq_false_iff_not]
  exact fun h => hbad.elim (fun h1 => h1 h.1)
    (fun h1 => Bool.false_ne_true (h1.symm.trans h.2.1))

public theorem pureOp_oom_close {h : BitVec 64} {hdr : BVHdrState}
    {litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    {ok : BVHdrState → Bool} {outW : BitVec 32} {idxFn : Nat → Nat}
    (hf : ok hdr = false)
    (hm : (bvHdrMem h { hdr with oom := 1#32 } ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr.OpsFrame hdr' → hdr'.aig_len = hdr.aig_len → litsPool'.length = litsPool.length →
      (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (ok hdr = true → hdr'.oom = 0#32 ∧ ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + outW ∧
        ∀ j < outW.toNat, litsPool'.getD (ret.toNat + j) 0#32 = litsPool.getD (idxFn j) 0#32) →
      (ok hdr = false → hdr'.oom = 1#32 ∧ hdr'.lits_len = hdr.lits_len ∧
        ret = 0xFFFFFFFF#32 ∧ litsPool' = litsPool) →
      (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (0xFFFFFFFF#32, ⟨⟩) m := by
  have hoom := ops_lits_pure_guard_oom hdr
  exact hQ 0xFFFFFFFF#32 { hdr with oom := 1#32 } litsPool m hoom.2.2.2 hoom.1 rfl
    (fun _ _ => rfl) (fun ht => absurd (hf.symm.trans ht) Bool.false_ne_true)
    (fun _ => ⟨hoom.2.2.1, hoom.2.1, rfl, rfl⟩) hm

public theorem pureOp_ok_close {h : BitVec 64} {hdr : BVHdrState}
    {litsPool lp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    {ok : BVHdrState → Bool} {outW : BitVec 32} {idxFn : Nat → Nat}
    (ht : ok hdr = true) (hoom : hdr.oom = 0#32)
    (hlen : lp.length = litsPool.length)
    (hpre : ∀ p < hdr.lits_len.toNat, lp.getD p 0#32 = litsPool.getD p 0#32)
    (hsl : ∀ j < outW.toNat, lp.getD (hdr.lits_len.toNat + j) 0#32 = litsPool.getD (idxFn j) 0#32)
    (hm : (bvHdrMem h { hdr with lits_len := hdr.lits_len + outW } ⋆
      array (t := i32) hdr.lits_ptr lp ⋆ R) m)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
      hdr.OpsFrame hdr' → hdr'.aig_len = hdr.aig_len → litsPool'.length = litsPool.length →
      (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (ok hdr = true → hdr'.oom = 0#32 ∧ ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + outW ∧
        ∀ j < outW.toNat, litsPool'.getD (ret.toNat + j) 0#32 = litsPool.getD (idxFn j) 0#32) →
      (ok hdr = false → hdr'.oom = 1#32 ∧ hdr'.lits_len = hdr.lits_len ∧
        ret = 0xFFFFFFFF#32 ∧ litsPool' = litsPool) →
      (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (hdr.lits_len, ⟨⟩) m :=
  hQ hdr.lits_len { hdr with lits_len := hdr.lits_len + outW } lp m
    (ops_lits_alloc_ok_frame hdr outW) rfl hlen hpre
    (fun _ => ⟨hoom, rfl, rfl, hsl⟩) (fun hf => absurd (hf.symm.trans ht) Bool.false_ne_true) hm

public theorem pureOp_loop_step_val {idxFn : Nat → Nat} {pool0 lp : List (BitVec 32)}
    {litsLen j : Nat} {v : BitVec 32}
    (hlen : lp.length = pool0.length) (hpre : ∀ p < litsLen, lp.getD p 0#32 = pool0.getD p 0#32)
    (hset : ∀ k < j, lp.getD (litsLen + k) 0#32 = pool0.getD (idxFn k) 0#32)
    (hwr : litsLen + j < lp.length) (hv : v = pool0.getD (idxFn j) 0#32) :
    let lp' := lp.set (litsLen + j) v
    lp'.length = pool0.length ∧
    (∀ p < litsLen, lp'.getD p 0#32 = pool0.getD p 0#32) ∧
    (∀ k < j + 1, lp'.getD (litsLen + k) 0#32 = pool0.getD (idxFn k) 0#32) := by
  refine ⟨by simp [hlen], fun p hp => ?_, fun k hk => ?_⟩
  · have hne : litsLen + j ≠ p := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
    exact hpre p hp
  · by_cases hkj : k = j
    · subst hkj
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hwr, Option.getD_some, hv]
    · have hne : litsLen + j ≠ litsLen + k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
      exact hset k (by omega)

public theorem pureOp_loop_step {idxFn : Nat → Nat} {pool0 lp : List (BitVec 32)}
    {litsLen j srcIdx : Nat}
    (hlen : lp.length = pool0.length) (hpre : ∀ p < litsLen, lp.getD p 0#32 = pool0.getD p 0#32)
    (hset : ∀ k < j, lp.getD (litsLen + k) 0#32 = pool0.getD (idxFn k) 0#32)
    (hwr : litsLen + j < lp.length) (hsrc_bd : srcIdx < litsLen) (hsrc_lt : srcIdx < lp.length)
    (hidx : srcIdx = idxFn j) :
    let lp' := lp.set (litsLen + j) (lp[srcIdx]'hsrc_lt)
    lp'.length = pool0.length ∧
    (∀ p < litsLen, lp'.getD p 0#32 = pool0.getD p 0#32) ∧
    (∀ k < j + 1, lp'.getD (litsLen + k) 0#32 = pool0.getD (idxFn k) 0#32) := by
  have hv : lp[srcIdx]'hsrc_lt = pool0.getD (idxFn j) 0#32 := by
    rw [← ops_getD_eq_getElem lp 0#32 hsrc_lt, hpre srcIdx hsrc_bd, hidx]
  exact pureOp_loop_step_val hlen hpre hset hwr hv

public theorem bv32_mul_lt_2p64 (a b : BitVec 32) : a.toNat * b.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_sub_one_of_lt a.isLt) (Nat.le_sub_one_of_lt b.isLt))
    (by decide)

public theorem bv32_setWidth64_mul_toNat (a b : BitVec 32) :
    (a.setWidth 64 * b.setWidth 64).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (bv32_mul_lt_2p64 a b)]

public theorem pureOp_guard_false_alloc {hdr : BVHdrState} {litsPool : List (BitVec 32)}
    {aOff aw count : BitVec 32}
    (hcap : litsPool.length = hdr.lits_cap.toNat)
    (hoom0 : hdr.oom = 0#32) (hsl : sliceOkBool hdr aOff aw = true)
    (hok : count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) :
    (hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) ∧
    hdr.lits_len.toNat + count.toNat ≤ litsPool.length := by
  rw [sliceOkBool_true_iff] at hsl
  exact ⟨⟨hoom0, hsl.1, hok⟩, by omega⟩

public abbrev pureOpLoopInv (h : BitVec 64) (hdr1 : BVHdrState) (litsLen : Nat)
    (w : BitVec 32) (litsPool : List (BitVec 32)) (idxFn : Nat → Nat) (R : Mem 64 → Prop) :
    (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (j, lp) ml =>
    j.toNat ≤ w.toNat ∧
    lp.length = litsPool.length ∧
    (∀ p < litsLen, lp.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k < j.toNat, lp.getD (litsLen + k) 0#32 = litsPool.getD (idxFn k) 0#32) ∧
    (bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr lp ⋆ R) ml

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
