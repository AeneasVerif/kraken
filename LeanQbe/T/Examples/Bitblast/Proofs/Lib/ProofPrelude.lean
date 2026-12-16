/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Core
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Bitblast Lightweight Proof Prelude (`Proofs.Lib.ProofPrelude`)

Lightweight spec and pure/AIG/BitVec lemma prelude for `Bitblast/Proofs/*`, keeping its public
import closure restricted to `Bitblast.Spec.Core` (free of `FrameCalc`, `C0Stepper`, `WnfTactics`,
`FrameCalcExt.*`, and `C0Grind`). Heavy tactic stacks live in
`LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

/-- Bridge equating `bvHdrMem h s` with `c0_record_bytes!` `Eq (s.At h)`. -/
public theorem bvHdrMem_eq_BVHdrState_At (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.At h) := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s BVHdrState.At BVHdrState.toBytes
  have hb4 : i32.bytes = 4 := rfl
  have hw4 : ∀ v : BitVec 32, BitVec.setWidth (8 * i32.bytes) (toBits i32 v) = v :=
    BitVec.setWidth_eq
  simp only [array64, array, cell64, cell, Std.ExtHashMap.sep_emp,
    Std.ExtHashMap.sep_assoc, BitVec.add_assoc, hw4, hb4]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, Std.ExtHashMap.sep_assoc, BitVec.add_assoc]
  rfl

/-- Scoped `@[framecalc]` bridge from `bvHdrMem h s` to `c0_record_bytes!` `Eq (s.At h)`. -/
@[scoped framecalc] public theorem bvHdrMem_fc_eq (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.At h) :=
  bvHdrMem_eq_BVHdrState_At h s

fc_unfold bvBlastMem
fc_unfold bvBlastMemAt
fc_unfold bvCoiMem
fc_unfold bvCoiMemAt
fc_unfold bvCoiMemDataAt
fc_unfold bvDimacsMem

export LeanQbe.T.FC (bv32_setWidth64_toNat)

/-! ## 1. Shared `BitVec 32` / `BitVec 64` & `UInt8` Helpers -/

/-- Right-shift by `1` on `BitVec 32` divides `.toNat` by `2`. -/
public theorem bv32_ushr1_eq_div2 (x : BitVec 32) :
    (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Low-bit mask `(x &&& 1#32).toNat = x.toNat % 2`. -/
public theorem bv32_and1_toNat (x : BitVec 32) :
    (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]

/-- `(x &&& 1#32).toNat ≤ 1`. -/
public theorem bv32_and1_le_one (x : BitVec 32) :
    (x &&& 1#32).toNat ≤ 1 := by
  rw [bv32_and1_toNat]; omega

public theorem bv32_ofNat_zext64_toNat {x : Nat} (hx : x < 2 ^ 32) :
    ((BitVec.ofNat 32 x).setWidth 64).toNat = x := by
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

public theorem bv32_ofNat_add1 {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BitVec.ofNat 32 j + (1 : BitVec 32) = BitVec.ofNat 32 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

public theorem bv64_max_sub_eq (p : BitVec 64) :
    (18446744073709551615 : BitVec 64) - p = BitVec.ofNat 64 (2 ^ 64 - 1 - p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hmax]; omega)),
    hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_pad8_toNat (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64))) &&& (7 : BitVec 64)).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (8 : BitVec 64).toNat = 8 from rfl]; omega)),
      show (8 : BitVec 64).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl, hsub,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_pad8_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_pad8_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

public theorem bv64_sub_of_le_bv {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt)]

public theorem bv8_ofInt_ofBytes_take1_drop {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  have hdrop : List.take 1 (List.drop k bs) = [bs[k]'hk] := by
    induction bs generalizing k with
    | nil => contradiction
    | cons _ _ ih => cases k with | zero => simp | succ _ => exact ih (by simpa using hk)
  rw [hdrop]; apply BitVec.eq_of_toNat_eq
  have := (bs[k]'hk).toNat_lt; simp [Int.ofBytes]

public theorem nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · have hnot : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [hnot]
  · simp [Nat.blt_eq.mp h]

public theorem list_getElem_eq_getD {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs[i]'hi = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## 2. Shared `Aig`, `AigInv`, `Env.Sat`, & `wp` Helpers -/

public theorem u32_ofBv_shr1_toNat (l : BitVec 32) :
    ((UInt32.ofBitVec l) >>> 1).toNat = (l >>> 1).toNat := rfl

public theorem evalLit_ofBv_zero (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 0#32) = false :=
  Aig.evalLit_zero g ρ

public theorem evalLit_ofBv_one (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 1#32) = true :=
  Aig.evalLit_one g ρ

public theorem evalLit_ofBv_xor1 (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  have heq : UInt32.ofBitVec (l ^^^ 1#32) = UInt32.ofBitVec l ^^^ 1 :=
    UInt32.eq_of_toBitVec_eq rfl
  rw [heq]; exact Aig.evalLit_xor_one g ρ (UInt32.ofBitVec l)

public theorem aig_le_self (g : Aig) : g ≤ g :=
  Aig.extends_rfl g

public theorem aigInv_with_oom {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht : List (BitVec 32)} (haig : AigInv hdr g aw ht) (v : BitVec 32) :
    AigInv { hdr with oom := v } g aw ht :=
  { haig with }

public theorem aigInv_with_lits_len {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)}
    {ht : List (BitVec 32)} (haig : AigInv hdr g aw ht) (v : BitVec 32) :
    AigInv { hdr with lits_len := v } g aw ht :=
  { haig with }

public theorem split_init_branches {A P Q : Prop} (hP : P) (hQ : ¬ A → Q) :
    (A → P) ∧ (¬ A → P ∧ Q) :=
  ⟨fun _ => hP, fun h => ⟨hP, hQ h⟩⟩

public theorem wp_with_mem_pred {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {P : Mem 64 → Prop} {m : Mem 64}
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk hP

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
