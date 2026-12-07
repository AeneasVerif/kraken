/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Proofs1
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Vibesat.Xor.ProofsBase`: Shared Pure, BitVec, Gauss-Entailment & Workspace Carving Helpers

Shared `<= std3`, `0`-sorry pure and spatial helpers imported by `Xor/Proofs2.lean` and
`Xor/Proofs3.lean` to keep both WP proof modules compact (`<= 600` LOC each).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.C0Step
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure BitVec, Parity-Count & Literal Helpers -/

public theorem bv64_add_x (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_sub_x (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le h

public theorem bv64_mul8_x (a : BitVec 64) (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat = 8 * a.toNat := by
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_mul2_x (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2#64).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv32_eq_0_or_1_x {a : BitVec 32} (ha : a.toNat ≤ 1) : a = 0#32 ∨ a = 1#32 := by
  by_cases h0 : a.toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq (by change a.toNat = 1; omega))

public theorem xor_u32_01_le1 {a b : BitVec 32} (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1) :
    (a ^^^ b).toNat ≤ 1 := by
  rcases bv32_eq_0_or_1_x ha with rfl | rfl <;> rcases bv32_eq_0_or_1_x hb with rfl | rfl <;> decide

public theorem xor_u32_01_bne {a b : BitVec 32} (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1) :
    ((a ^^^ b) != 0#32) = ((a != 0#32) != (b != 0#32)) := by
  rcases bv32_eq_0_or_1_x ha with rfl | rfl <;> rcases bv32_eq_0_or_1_x hb with rfl | rfl <;> decide

public theorem pack_tcnt_rhs (tcnt : BitVec 64) (rhs : BitVec 32)
    (ht : tcnt.toNat ≤ 16384) (hr : rhs.toNat ≤ 1) :
    let r := (tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 rhs
    r ≠ 0xFFFFFFFFFFFFFFFF#64 ∧
    (r >>> (1 : Nat)).toNat = tcnt.toNat ∧
    ((r &&& 1#64) != 0#64) = (rhs != 0#32) := by
  have hsh : (tcnt <<< (1 : BitVec 64)).toNat = 2 * tcnt.toNat := by
    change (tcnt <<< (1 : BitVec 64).toNat).toNat = 2 * tcnt.toNat
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rcases bv32_eq_0_or_1_x hr with rfl | rfl
  · have hr0 :
        (tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 0#32 = tcnt <<< (1 : BitVec 64) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, bv_setWidth64_toNat_x]; simp
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [hr0] at h
      have h1 := congrArg BitVec.toNat h; rw [hsh] at h1
      change 2 * tcnt.toNat = 18446744073709551615 at h1; omega
    · rw [hr0, BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow]; omega
    · rw [hr0]
      have ha0 : ((tcnt <<< (1 : BitVec 64)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hsh, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; change (2 * tcnt.toNat) % 2 = 0; omega
      rw [ha0]; decide
  · have hto :
        ((tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 1#32).toNat = 2 * tcnt.toNat + 1 := by
      rw [BitVec.toNat_or, hsh, bv_setWidth64_toNat_x, show (1#32).toNat = 1 from rfl]
      rw [show 2 * tcnt.toNat = tcnt.toNat <<< 1 by rw [Nat.shiftLeft_eq]; omega]
      rw [Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have h1 := congrArg BitVec.toNat h; rw [hto] at h1
      change 2 * tcnt.toNat + 1 = 18446744073709551615 at h1; omega
    · rw [BitVec.toNat_ushiftRight, hto, Nat.shiftRight_eq_div_pow]; omega
    · have ha1 : (((tcnt <<< (1 : BitVec 64)) ||| BitVec.setWidth 64 1#32) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hto, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; change (2 * tcnt.toNat + 1) % 2 = 1; omega
      rw [ha1]; decide

public theorem unpack_tcnt_rhs_x (r : BitVec 64) :
    ((BitVec.setWidth 32 (r &&& 1#64)) != 0#32) = ((r &&& 1#64) != 0#64) ∧
    (BitVec.setWidth 32 (r &&& 1#64)).toNat ≤ 1 := by
  have h1 : (r &&& 1#64).toNat = r.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (BitVec.setWidth 32 (r &&& 1#64)).toNat = r.toNat % 2 := by
    rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega⟩
  by_cases h0 : r.toNat % 2 = 0
  · have ha : r &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl)
    rw [ha]; decide
  · have h1' : r.toNat % 2 = 1 := by omega
    have ha : r &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1, h1']; rfl)
    rw [ha]; decide

public theorem xorEvalVars_append (α : Nat → Bool) (xs ys : List Nat) :
    xorEvalVars α (xs ++ ys) = (xorEvalVars α xs != xorEvalVars α ys) := by
  induction xs with
  | nil => simp [xorEvalVars]
  | cons x xs ih =>
    simp only [List.cons_append, xorEvalVars_cons, ih]
    cases α x <;> cases xorEvalVars α xs <;> cases xorEvalVars α ys <;> rfl

public theorem xorEvalVars_snoc (α : Nat → Bool) (xs : List Nat) (v : Nat) :
    xorEvalVars α (xs ++ [v]) = (xorEvalVars α xs != α v) := by
  rw [xorEvalVars_append, xorEvalVars_cons, xorEvalVars_nil, Bool.bne_false]

public theorem bv32_lit_pol (v : BitVec 32) (hv : v.toNat < 8192) (p : BitVec 32)
    (hp : p.toNat ≤ 1) :
    ((v <<< (1 : BitVec 32)) ||| p).toNat = 2 * v.toNat + p.toNat := by
  have hsh : (v <<< (1 : BitVec 32)).toNat = 2 * v.toNat := by
    change (v <<< (1 : BitVec 32).toNat).toNat = 2 * v.toNat
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, hsh, show 2 * v.toNat = v.toNat <<< 1 by rw [Nat.shiftLeft_eq]; omega]
  rw [Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

public theorem bv32_lit_mkLit (v rhs : BitVec 32) (hv : v.toNat < 8192) (hr : rhs.toNat ≤ 1) :
    ((v <<< (1 : BitVec 32)) ||| (rhs ^^^ 1#32)).toNat = mkLit v.toNat (rhs != 0#32) := by
  rcases bv32_eq_0_or_1_x hr with rfl | rfl
  · rw [show (0#32 ^^^ 1#32) = 1#32 by decide, bv32_lit_pol v hv 1#32 (by decide)]
    unfold mkLit; simp only [show (0#32 != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [show (1#32 ^^^ 1#32) = 0#32 by decide, bv32_lit_pol v hv 0#32 (by decide)]
    unfold mkLit; simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte]; rfl

public theorem bv32_lit_mkLit_neg (v rhs : BitVec 32) (hv : v.toNat < 8192) (hr : rhs.toNat ≤ 1) :
    ((v <<< (1 : BitVec 32)) ||| rhs).toNat = mkLit v.toNat (!(rhs != 0#32)) := by
  rcases bv32_eq_0_or_1_x hr with rfl | rfl
  · rw [bv32_lit_pol v hv 0#32 (by decide)]
    unfold mkLit; simp only [show (0#32 != 0#32) = false by decide, Bool.not_false, ↓reduceIte]; rfl
  · rw [bv32_lit_pol v hv 1#32 (by decide)]
    unfold mkLit; simp only [show (1#32 != 0#32) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]; rfl

public theorem bv32_lit_pol_false_iff (α : Nat → Bool) (v p : BitVec 32)
    (hv : v.toNat < 8192) (hp : p.toNat ≤ 1) :
    litEval α ((v <<< (1 : BitVec 32)) ||| p).toNat = false → α v.toNat = (p != 0#32) := by
  rw [bv32_lit_pol v hv p hp]
  rcases bv32_eq_0_or_1_x hp with rfl | rfl
  · simp [litEval_pos]
  · simp [litEval_neg]

public theorem bv32_imp_lit_false_iff (α : Nat → Bool) (l : BitVec 32) :
    litEval α l.toNat = false →
      α (l >>> (1 : BitVec 32)).toNat = ((l &&& 1#32) != 0#32) := by
  rw [bv32_ushr1_toNat_x]
  have hand : (l &&& 1#32).toNat = l.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold litEval
  intro hf
  by_cases h0 : l.toNat % 2 = 0
  · have ha : l &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hand, h0]; rfl)
    rw [ha]; simp only [h0, beq_self_eq_true, ↓reduceIte] at hf; simp [hf]
  · have h1 : l.toNat % 2 = 1 := by omega
    have ha : l &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [hand, h1]; rfl)
    rw [ha]; simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hf
    cases hα : α (l.toNat / 2) <;> simp_all

public theorem bv32_imp_req_rhs_bne (l : BitVec 32) :
    (((l &&& 1#32) ^^^ 1#32) != 0#32) = !((l &&& 1#32) != 0#32) := by
  have hand : (l &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [xor_u32_01_bne hand (by decide)]; cases ((l &&& 1#32) != 0#32) <;> rfl

public def parityCountBefore (k : Nat) (rhs : Bool) (m : Nat) : Nat :=
  ((List.range m).filter (fun j => maskParity k j == !rhs)).length

public theorem parityCountBefore_succ (k : Nat) (rhs : Bool) (m : Nat) :
    parityCountBefore k rhs (m + 1) =
      parityCountBefore k rhs m + if maskParity k m == !rhs then 1 else 0 := by
  unfold parityCountBefore
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : (maskParity k m == !rhs) <;> simp [h]

private theorem parityCountBefore_lt_fin :
    ∀ k : Fin 7, 1 ≤ k.val → ∀ rhs : Bool, ∀ m : Fin 64,
      m.val < 2 ^ k.val → maskParity k.val m.val = !rhs →
      parityCountBefore k.val rhs m.val < 2 ^ (k.val - 1) := by
  decide

public theorem parityCountBefore_lt {k m : Nat} {rhs : Bool}
    (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hm : m < 2 ^ k) (hp : maskParity k m = !rhs) :
    parityCountBefore k rhs m < 2 ^ (k - 1) := by
  have hm64 : m < 64 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk6)
  exact parityCountBefore_lt_fin ⟨k, by omega⟩ hk1 rhs ⟨m, hm64⟩ hm hp

public theorem bit64_or_shl_getLsbD (mask : BitVec 64) {m j : Nat} (hm : m < 64) (hj : j < 64) :
    (mask ||| (1#64 <<< BitVec.ofNat 64 m)).getLsbD j = (mask.getLsbD j || (j == m)) := by
  rw [BitVec.getLsbD_or]
  have hm64 : (BitVec.ofNat 64 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh : (1#64 <<< BitVec.ofNat 64 m) = (1#64 <<< m) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, hm64]
  rw [hsh, BitVec.getLsbD_shiftLeft]
  by_cases hjm : j = m
  · subst hjm; simp [hj]
  · simp [show (j == m) = false from beq_false_of_ne hjm]
    intro _ hlt
    have hpos : j - m ≠ 0 := by omega
    cases hd : j - m with
    | zero => exact absurd hd hpos
    | succ d => simp

public theorem array32_split_at (p : BitVec 64) (xs : List (BitVec 32)) {off : Nat}
    (hoff : off ≤ xs.length) :
    array (t := i32) p xs =
      (array (t := i32) p (xs.take off) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * off)) (xs.drop off)) := by
  conv => lhs; rw [← List.take_append_drop off xs]
  rw [array_append (t := i32)]
  have hl : (xs.take off).length = off := List.length_take_of_le hoff
  simp only [Ty.bytes, Ty.size, i32, hl]

public theorem poolRowsOk_snoc {F0 : List (List Nat)} {nv nXors k : Nat} {rhs : BitVec 32}
    {pool0 pool1 : List (BitVec 32)} {vs : List (BitVec 32)}
    (hok : PoolRowsOk F0 nv nXors pool0)
    (hnx : nXors < 2048) (hk6 : k ≤ 6) (hrhs : rhs.toNat ≤ 1)
    (hvsL : vs.length = k) (hp0L : pool0.length = 16384) (hpL : pool1.length = 16384)
    (hpre : ∀ i < 8 * nXors, pool1.getD i 0#32 = pool0.getD i 0#32)
    (h0 : pool1.getD (8 * nXors) 0#32 = BitVec.ofNat 32 k)
    (h1 : pool1.getD (8 * nXors + 1) 0#32 = rhs)
    (hvs : ∀ t < k, pool1.getD (8 * nXors + 2 + t) 0#32 = vs.getD t 0#32)
    (hbnd : ∀ v ∈ vs.map BitVec.toNat, v < nv)
    (hent : XorRowEntailed F0 ⟨vs.map BitVec.toNat, rhs != 0#32⟩) :
    PoolRowsOk F0 nv (nXors + 1) pool1 := by
  refine ⟨by omega, fun rid hrid => ?_⟩
  by_cases hlt : rid < nXors
  · have hrow := hok.2 rid hlt
    have hk_eq : pool1.getD (8 * rid) 0#32 = pool0.getD (8 * rid) 0#32 := hpre _ (by omega)
    have hr_eq : pool1.getD (8 * rid + 1) 0#32 = pool0.getD (8 * rid + 1) 0#32 := hpre _ (by omega)
    have hdec_eq : decodePoolRow pool1 rid = decodePoolRow pool0 rid := by
      unfold decodePoolRow; dsimp only; rw [hk_eq, hr_eq]
      congr 1; congr 1
      apply List.ext_getElem
      · simp [slice32, hp0L, hpL]
      · intro j hj1 hj2
        rw [slice32_getElem_x pool1 _ _ j hj1, slice32_getElem_x pool0 _ _ j hj2]
        have hk6' : (pool0.getD (8 * rid) 0#32).toNat ≤ 6 := hrow.1
        have hjlt : j < (pool0.getD (8 * rid) 0#32).toNat := by
          simp only [slice32, List.length_take, List.length_drop, hpL] at hj1; omega
        rw [getElem_eq_getD_u32_x pool1 _ (by omega), getElem_eq_getD_u32_x pool0 _ (by omega)]
        exact hpre _ (by omega)
    dsimp only; rw [hk_eq, hr_eq, hdec_eq]; exact hrow
  · have heq : rid = nXors := by omega
    subst rid
    have hkN : (pool1.getD (8 * nXors) 0#32).toNat = k := by
      rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsl : slice32 pool1 (8 * nXors + 2) k = vs := by
      apply List.ext_getElem
      · simp [slice32, hpL, hvsL]; omega
      · intro j hj1 hj2
        rw [slice32_getElem_x pool1 _ _ j hj1, getElem_eq_getD_u32_x pool1 _ (by omega),
          hvs j (by omega), ← getElem_eq_getD_u32_x vs j hj2]
    have hdec : decodePoolRow pool1 nXors = ⟨vs.map BitVec.toNat, rhs != 0#32⟩ := by
      unfold decodePoolRow; dsimp only; rw [hkN, h1, hsl]
    dsimp only; rw [hkN, h1, hdec]; exact ⟨hk6, hrhs, hbnd, hent⟩

public theorem clauseSat_of_contradiction {α : Nat → Bool} {c : List Nat}
    (h : (∀ l ∈ c, litEval α l = false) → False) : ClauseSat α c := by
  refine Classical.byContradiction fun hns => h fun l hl => ?_
  cases hv : litEval α l with
  | false => rfl
  | true => exact absurd ⟨l, hl, hv⟩ hns

/-! ## 2. Byte / Word Conversion & 7-Slice Workspace Carving Helpers -/

public theorem cnf1Decoded_of_copy_x {cs outWs : List (BitVec 32)} {nv0 : Nat}
    {F0 : List (List Nat)} (hdec : Cnf1Decoded cs nv0 F0)
    (houtL : outWs.length = 16384) (hcsL : cs.length ≤ 16384)
    (htk : outWs.take (cs.getD 3 0#32).toNat = cs.take (cs.getD 3 0#32).toNat) :
    Cnf1Decoded outWs nv0 F0 := by
  rcases hdec with ⟨hcs4, hmagic, hnv, hnv28, htot4, htotLe, offs, hoffsL, hscan⟩
  have hget : ∀ i < 4, outWs.getD i 0#32 = cs.getD i 0#32 := by
    intro i hi
    have h1 : (outWs.take (cs.getD 3 0#32).toNat)[i]? =
        (cs.take (cs.getD 3 0#32).toNat)[i]? := congrArg (·[i]?) htk
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
    simp only [List.getD_eq_getElem?_getD, h1]
  refine ⟨by omega, ?_, ?_, hnv28, ?_, ?_, offs, ?_, ?_⟩
  · rw [hget 0 (by decide)]; exact hmagic
  · rw [hget 1 (by decide)]; exact hnv
  · rw [hget 3 (by decide)]; exact htot4
  · rw [hget 3 (by decide)]; omega
  · rw [hget 2 (by decide)]; exact hoffsL
  · rw [hget 3 (by decide), htk]; exact hscan

private theorem toBytes4_ofInt32_eq_x (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4, ← Int.toBytes_emod 4 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]; cases (BitVec.ofInt 32 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

public theorem exists_words32_x :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k → ∃ ws : List (BitVec 32), ws.length = k ∧ bytesOf (t := i32) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    have hlen1 : (bs.take 4).length = 4 := List.length_take_of_le h4
    have hlen2 : (bs.drop 4).length = 4 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words32_x k (bs.drop 4) hlen2
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (bs.take 4))).toInt ++
      bytesOf (t := i32) ws = bs
    rw [hbw, toBytes4_ofInt32_eq_x]
    have htb := Int.toBytes_ofBytes_all (bs.take 4); rw [hlen1] at htb
    rw [htb]; exact List.take_append_drop 4 bs

public theorem array32_eq_bytes_x (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) := by
  funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i32) p ws h hm).symm,
    fun hm => by rw [← hm]; exact array_bytes (t := i32) p ws h⟩

public theorem toNat_mod4_of_and3_x (n : BitVec 64) (h : n &&& 3#64 = 0#64) :
    n.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

public theorem toNat_shr2_x (n : BitVec 64) : (n >>> (2 : BitVec 64)).toNat = n.toNat / 4 := by
  change (n >>> (2 : BitVec 64).toNat).toNat = n.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 64).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow]

private theorem region_merge_eq_x {a b : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64) :
    (region a m1 ⋆ region b m2) = region a n := by
  subst hn hb; exact (region_split hfit).symm

private theorem region_pop_slice16384_x {a : BitVec 64} {rem : Nat}
    (hle : 65536 ≤ rem) (hfit : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = 16384 ∧
      (array (t := i32) a ws ⋆ region (a + 65536#64) (rem - 65536) ⋆ R) m := by
  have hsum : 65536 + (rem - 65536) = rem := by omega
  rw [← hsum, region_split (by omega)] at hm
  have hm1 : (region a (4 * 16384) ⋆ (region (a + 65536#64) (rem - 65536) ⋆ R)) m := by
    change (region a 65536 ⋆ (region (a + BitVec.ofNat 64 65536) (rem - 65536) ⋆ R)) m
    framecalc using hm
  have hm2 := sep_mono (fun _ hr => region_to_array_bits (b := 4) a 16384 (by decide) hr) hm1
  rw [sep_ex_l] at hm2; obtain ⟨ws, hm2⟩ := hm2
  rw [sep_pure_l] at hm2; obtain ⟨hwlen, hm3⟩ := hm2
  exact ⟨ws, hwlen, by framecalc using hm3⟩

public theorem carve_vxg2_work {work : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region work n ⋆ R) m) :
    ∃ out0 offs0 vals0 pool0 mrk0 tq0 tmp0 : List (BitVec 32),
      Vxg2SliceLens out0 offs0 vals0 pool0 mrk0 tq0 tmp0 ∧
      (Vxg2WorkSlices work out0 offs0 vals0 pool0 mrk0 tq0 tmp0 ⋆
        region (work + 458752#64) (n - 458752) ⋆ R) m := by
  obtain ⟨out0, hl0, hm⟩ := region_pop_slice16384_x (by omega) hfit hm
  have hm : (region (work + 65536#64) (n - 65536) ⋆ (array (t := i32) work out0 ⋆ R)) m := by
    framecalc using hm
  obtain ⟨offs0, hl1, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 65536#64 + 65536#64 = work + 131072#64 by rw [BitVec.add_assoc]; rfl,
      show n - 65536 - 65536 = n - 131072 by omega] at hm
  have hm : (region (work + 131072#64) (n - 131072) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆ R)) m := by
    framecalc using hm
  obtain ⟨vals0, hl2, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 131072#64 + 65536#64 = work + 196608#64 by rw [BitVec.add_assoc]; rfl,
      show n - 131072 - 65536 = n - 196608 by omega] at hm
  have hm : (region (work + 196608#64) (n - 196608) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) vals0 ⋆ R)) m := by framecalc using hm
  obtain ⟨pool0, hl3, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 196608#64 + 65536#64 = work + 262144#64 by rw [BitVec.add_assoc]; rfl,
      show n - 196608 - 65536 = n - 262144 by omega] at hm
  have hm : (region (work + 262144#64) (n - 262144) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) vals0 ⋆
        array (t := i32) (work + 196608#64) pool0 ⋆ R)) m := by framecalc using hm
  obtain ⟨mrk0, hl4, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 262144#64 + 65536#64 = work + 327680#64 by rw [BitVec.add_assoc]; rfl,
      show n - 262144 - 65536 = n - 327680 by omega] at hm
  have hm : (region (work + 327680#64) (n - 327680) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) vals0 ⋆
        array (t := i32) (work + 196608#64) pool0 ⋆
        array (t := i32) (work + 262144#64) mrk0 ⋆ R)) m := by framecalc using hm
  obtain ⟨tq0, hl5, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 327680#64 + 65536#64 = work + 393216#64 by rw [BitVec.add_assoc]; rfl,
      show n - 327680 - 65536 = n - 393216 by omega] at hm
  have hm : (region (work + 393216#64) (n - 393216) ⋆
      (array (t := i32) work out0 ⋆ array (t := i32) (work + 65536#64) offs0 ⋆
        array (t := i32) (work + 131072#64) vals0 ⋆
        array (t := i32) (work + 196608#64) pool0 ⋆
        array (t := i32) (work + 262144#64) mrk0 ⋆
        array (t := i32) (work + 327680#64) tq0 ⋆ R)) m := by framecalc using hm
  obtain ⟨tmp0, hl6, hm⟩ := region_pop_slice16384_x (by omega) (by omega) hm
  rw [show work + 393216#64 + 65536#64 = work + 458752#64 by rw [BitVec.add_assoc]; rfl,
      show n - 393216 - 65536 = n - 458752 by omega] at hm
  exact ⟨out0, offs0, vals0, pool0, mrk0, tq0, tmp0,
    ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩, by unfold Vxg2WorkSlices; framecalc using hm⟩

private theorem merge_slice_region_x {a : BitVec 64} {ws : List (BitVec 32)} {rem : Nat}
    (hl : ws.length = 16384) (hfit : 65536 + rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a ws ⋆ region (a + 65536#64) rem ⋆ R) m) :
    (region a (65536 + rem) ⋆ R) m := by
  have hm' : (array (t := i32) a ws ⋆ (region (a + 65536#64) rem ⋆ R)) m := by framecalc
  have h1 : (region a 65536 ⋆ (region (a + 65536#64) rem ⋆ R)) m :=
    sep_mono (fun _ ha => by
      have hr := array_to_region (t := i32) (by rw [hl]; decide) ha
      simpa [Ty.bytes, Ty.size, i32, hl] using hr) hm'
  have h2 : ((region a 65536 ⋆ region (a + BitVec.ofNat 64 65536) rem) ⋆ R) m := by
    change ((region a 65536 ⋆ region (a + 65536#64) rem) ⋆ R) m; framecalc using h1
  rwa [region_merge_eq_x rfl rfl hfit] at h2

public theorem collapse_vxg2_work_tail {work : BitVec 64} {n : Nat}
    {outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (array (t := i32) work outWs ⋆ region (work + 65536#64) (n - 65536) ⋆ R) m := by
  rcases hlens with ⟨_, hl1, hl2, hl3, hl4, hl5, hl6⟩
  unfold Vxg2WorkSlices at hm
  have hr6 := merge_slice_region_x hl6 (by omega) (show (array (t := i32) (work + 393216#64) tmpWs ⋆
      region ((work + 393216#64) + 65536#64) (n - 458752) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆ array (t := i32) (work + 196608#64) poolWs ⋆
        array (t := i32) (work + 262144#64) mrkWs ⋆
        array (t := i32) (work + 327680#64) tqWs ⋆ R)) m by
    rw [show (work + 393216#64) + 65536#64 = work + 458752#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hm)
  rw [show 65536 + (n - 458752) = n - 393216 by omega] at hr6
  have hr5 := merge_slice_region_x hl5 (by omega) (show (array (t := i32) (work + 327680#64) tqWs ⋆
      region ((work + 327680#64) + 65536#64) (n - 393216) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆ array (t := i32) (work + 196608#64) poolWs ⋆
        array (t := i32) (work + 262144#64) mrkWs ⋆ R)) m by
    rw [show (work + 327680#64) + 65536#64 = work + 393216#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hr6)
  rw [show 65536 + (n - 393216) = n - 327680 by omega] at hr5
  have hr4 := merge_slice_region_x hl4 (by omega) (show (array (t := i32) (work + 262144#64) mrkWs ⋆
      region ((work + 262144#64) + 65536#64) (n - 327680) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆
        array (t := i32) (work + 196608#64) poolWs ⋆ R)) m by
    rw [show (work + 262144#64) + 65536#64 = work + 327680#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hr5)
  rw [show 65536 + (n - 327680) = n - 262144 by omega] at hr4
  have hr3 := merge_slice_region_x hl3 (by omega)
    (show (array (t := i32) (work + 196608#64) poolWs ⋆
      region ((work + 196608#64) + 65536#64) (n - 262144) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆ R)) m by
    rw [show (work + 196608#64) + 65536#64 = work + 262144#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hr4)
  rw [show 65536 + (n - 262144) = n - 196608 by omega] at hr3
  have hr2 := merge_slice_region_x hl2 (by omega)
    (show (array (t := i32) (work + 131072#64) valsWs ⋆
      region ((work + 131072#64) + 65536#64) (n - 196608) ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆ R)) m by
    rw [show (work + 131072#64) + 65536#64 = work + 196608#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hr3)
  rw [show 65536 + (n - 196608) = n - 131072 by omega] at hr2
  have hr1 := merge_slice_region_x hl1 (by omega) (show (array (t := i32) (work + 65536#64) offsWs ⋆
      region ((work + 65536#64) + 65536#64) (n - 131072) ⋆
      (array (t := i32) work outWs ⋆ R)) m by
    rw [show (work + 65536#64) + 65536#64 = work + 131072#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hr2)
  rw [show 65536 + (n - 131072) = n - 65536 by omega] at hr1
  framecalc using hr1

public theorem collapse_vxg2_work_all {work : BitVec 64} {n : Nat}
    {outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32)}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (region work n ⋆ R) m := by
  have htail := collapse_vxg2_work_tail hn hfit hlens hm
  have hfull := merge_slice_region_x hlens.1 (by omega) htail
  rwa [show 65536 + (n - 65536) = n by omega] at hfull

/-! ## 3. Shared `vxg2_clear_marks` Failure-Return WP Helper -/

public theorem vxg2_clear_marks_ret_wp {Γ : Env}
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    {work tcnt retVal : BitVec 64} {mrkWs tqWs : List (BitVec 32)} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hmrkL : mrkWs.length = 16384) (htqL : tqWs.length = 16384)
    (hnv : nv ≤ 8192) (htcnt : tcnt.toNat ≤ 16384)
    (htqBnd : ∀ q < tcnt.toNat, (tqWs.getD q 0#32).toNat < nv)
    (hcov : ∀ v < nv, mrkWs.getD v 0#32 ≠ 0#32 → ∃ q < tcnt.toNat, (tqWs.getD q 0#32).toNat = v)
    (hm : (array (t := i32) (work + 262144#64) mrkWs ⋆
      array (t := i32) (work + 327680#64) tqWs ⋆ R) m)
    (hQ : ∀ mrk' m', mrk'.length = 16384 → (∀ v < nv, mrk'.getD v 0#32 = 0#32) →
      (array (t := i32) (work + 262144#64) mrk' ⋆
        array (t := i32) (work + 327680#64) tqWs ⋆ R) m' → Q (retVal, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_clear_marks"
      (Arg.var (work + 262144#64), Arg.var (work + 327680#64), Arg.var tcnt, ()) fun _ =>
        .ret (Arg.imm retVal, ())) m := by
  refine wp_call_of_spec _ _ (hClear (work + 262144#64, work + 327680#64, tcnt, ()) m _ X
    ⟨mrkWs, tqWs, nv, R, hm, by omega, by omega, by omega, by omega, htqBnd, hcov, ?_⟩)
  intro mrk' m' hmrk'L hmrk'Z hm'
  sym =>
    fsteps
    tactic => exact hQ mrk' m' (hmrk'L.trans hmrkL) hmrk'Z hm'

end LeanQbe.T.Examples.Vibesat.Xor
