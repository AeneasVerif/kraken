/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.Proof.Sem

/-!
# Pure `Bitblast.Ref.Aig ↔ Arisca.Aig` Equivalence Bridge (`Arisca.Proof.BitblastBridge`)

Bridges Bitblast's append-only AIG specification (`Bitblast.Ref.Aig`) to Arisca's AIG
model (`Arisca.Aig`), proving:
1. `bitblast_to_arisca_evalNode` & `bitblast_to_arisca_evalLit`: exact node/literal evaluation
   equivalence for well-formed AIGs (`g.Wf`).
2. `bitblast_to_arisca_miter_sound`: `SliceDenotes` equivalence on two `w`-bit output slices
   (`1 ≤ w ≤ 128`) implies `ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))`.
3. `ariscaAigOfBitblast_arraysRep`: Bitblast's packed AoS `u64` gate array (`lo32 = lhs`,
   `hi32 = rhs`) satisfies Arisca's `AigArraysRep` precondition directly (zero copying).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proof

open LeanQbe.T.Examples

public section

/-- Pure functional bridge converting a `Bitblast.Ref.Aig` and output literal list into an
`Arisca.Aig` (`M = A + nodes.size`, `I = A`). -/
@[expose] def ariscaAigOfBitblast (g : Bitblast.Ref.Aig) (outs : List UInt32) : Arisca.Aig :=
  { M := g.A + g.nodes.size
    I := g.A
    outs := outs.map UInt32.toNat
    ands := g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat)) }

private theorem u32_lsr1_toNat (l : UInt32) : (l >>> 1).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem u32_and1_bne0 (l : UInt32) : ((l &&& 1) != 0) = (l.toNat % 2 == 1) := by
  have hnat : (l &&& 1).toNat = l.toNat % 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hb : ∀ x : UInt32, (x != 0) = (x.toNat != 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; decide
    · have hne : x.toNat ≠ 0 := fun h =>
        hx (congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h))
      have h1 : (x != 0) = true := by simp [bne, hx]
      have h2 : (x.toNat != 0) = true := by simp [bne, hne]
      rw [h1, h2]
  rw [hb, hnat]
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h | h <;> simp [h]

private theorem ariscaAigOfBitblast_andAt_lt (g : Bitblast.Ref.Aig) (outs : List UInt32)
    {i : Nat} (hi : i < g.nodes.size) :
    (ariscaAigOfBitblast g outs).andAt (g.A + 1 + i) =
      (g.nodes[i].1.toNat, g.nodes[i].2.toNat) := by
  simp only [Arisca.Aig.andAt, ariscaAigOfBitblast]
  rw [show g.A + 1 + i - g.A - 1 = i by omega]
  have hi' : i < (g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat))).length := by
    simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  simp

private theorem ariscaAigOfBitblast_andAt_ge (g : Bitblast.Ref.Aig) (outs : List UInt32)
    {n : Nat} (hn : g.A + 1 + g.nodes.size ≤ n) :
    (ariscaAigOfBitblast g outs).andAt n = (0, 0) := by
  simp only [Arisca.Aig.andAt, ariscaAigOfBitblast]
  have hle : (g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat))).length ≤ n - g.A - 1 := by
    simp only [List.length_map, Array.length_toList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]

/-- Node evaluation equivalence between `ariscaAigOfBitblast g outs` and `g` for all nodes `n`. -/
theorem bitblast_to_arisca_evalNode (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (n : Nat) :
    (ariscaAigOfBitblast g outs).nodeVal (fun k => ρ (k + 1)) n = g.evalNode ρ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [Arisca.Aig.nodeVal_zero, Bitblast.Ref.Aig.evalNode_zero]
    · by_cases hnpi : n ≤ g.A
      · have hpiI : n ≤ (ariscaAigOfBitblast g outs).I := hnpi
        rw [Arisca.Aig.nodeVal_pi _ _ _ hn0 hpiI,
          Bitblast.Ref.Aig.evalNode_atom _ _ (by omega) hnpi]
        rw [show n - 1 + 1 = n by omega]
      · have hnpiI : ¬ n ≤ (ariscaAigOfBitblast g outs).I := hnpi
        by_cases hbound : n < g.A + 1 + g.nodes.size
        · let i := n - g.A - 1
          have hi : i < g.nodes.size := by omega
          have hn_eq : n = g.A + 1 + i := by omega
          have hat : (ariscaAigOfBitblast g outs).andAt n =
              (g.nodes[i].1.toNat, g.nodes[i].2.toNat) := by
            rw [hn_eq]; exact ariscaAigOfBitblast_andAt_lt g outs hi
          have hwf1 : (g.nodes[i].1 >>> 1).toNat < n := by
            rw [hn_eq]; exact (hwf i hi).1
          have hwf2 : (g.nodes[i].2 >>> 1).toNat < n := by
            rw [hn_eq]; exact (hwf i hi).2
          have hwf1' : ((ariscaAigOfBitblast g outs).andAt n).1 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf1
          have hwf2' : ((ariscaAigOfBitblast g outs).andAt n).2 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf2
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hwf1' hwf2', hat]
          have hevalGate : g.evalNode ρ n =
              (g.evalLit ρ g.nodes[i].1 && g.evalLit ρ g.nodes[i].2) := by
            rw [hn_eq]; exact Bitblast.Ref.Aig.evalNode_gate hwf ρ hi
          rw [hevalGate]
          simp only [Arisca.Aig.litVal, Bitblast.Ref.Aig.evalLit]
          rw [← u32_lsr1_toNat g.nodes[i].1, ← u32_lsr1_toNat g.nodes[i].2,
              ← u32_and1_bne0 g.nodes[i].1, ← u32_and1_bne0 g.nodes[i].2,
              ih _ hwf1, ih _ hwf2]
        · have hge : g.A + 1 + g.nodes.size ≤ n := by omega
          have hat : (ariscaAigOfBitblast g outs).andAt n = (0, 0) :=
            ariscaAigOfBitblast_andAt_ge g outs hge
          have hlt0 : ((ariscaAigOfBitblast g outs).andAt n).1 / 2 < n := by
            rw [hat]; simp; omega
          have hlt0' : ((ariscaAigOfBitblast g outs).andAt n).2 / 2 < n := by
            rw [hat]; simp; omega
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hlt0 hlt0', hat]
          simp only [Arisca.Aig.litVal, Nat.zero_div, Arisca.Aig.nodeVal_zero]
          have hsz : (Bitblast.Ref.Aig.evalNodes g ρ).size ≤ n := by
            rw [Bitblast.Ref.Aig.evalNodes_size]; exact hge
          have hbb : g.evalNode ρ n = false := by
            simp only [Bitblast.Ref.Aig.evalNode, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_none hsz, Option.getD_none]
          rw [hbb]; decide

/-- Literal evaluation equivalence between `ariscaAigOfBitblast g outs` and `g`. -/
theorem bitblast_to_arisca_evalLit (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (l : UInt32) :
    (ariscaAigOfBitblast g outs).litVal (fun k => ρ (k + 1)) l.toNat = g.evalLit ρ l := by
  simp only [Arisca.Aig.litVal, Bitblast.Ref.Aig.evalLit]
  rw [← u32_lsr1_toNat l, ← u32_and1_bne0 l,
      bitblast_to_arisca_evalNode g outs hwf ρ (l >>> 1).toNat]

private theorem outSliceL_append (ag : Arisca.Aig) (ρ : Nat → Bool) (off : Nat)
    (xs ys : List Nat) :
    outSliceL ag ρ off (xs ++ ys) = outSliceL ag ρ off xs + outSliceL ag ρ off ys := by
  induction xs with
  | nil => simp [outSliceL]
  | cons x xs ih => simp [outSliceL, ih, Nat.add_assoc]

private theorem outSlice_succ (ag : Arisca.Aig) (ρ : Nat → Bool) (off k : Nat) :
    outSlice ag ρ off (k + 1) =
      outSlice ag ρ off k + 2 ^ k * (ag.litVal ρ (ag.outs.getD (off + k) 0)).toNat := by
  simp only [outSlice, List.range_succ, outSliceL_append, outSliceL, Nat.add_zero]

private theorem outSlice_eq_of_sliceDenotes {g : Bitblast.Ref.Aig} (hwf : g.Wf)
    (outs : List UInt32) (ρ : Nat → Bool) {off w : Nat}
    {ls : List UInt32} {v : BitVec w}
    (hs : Bitblast.Ref.SliceDenotes g (fun n => ρ (n - 1)) ls v)
    (hmatch : ∀ j, j < w → outs.getD (off + j) 0 = ls.getD j 0) :
    BitVec.ofNat w (outSlice (ariscaAigOfBitblast g outs) ρ off w) = v := by
  let ag := ariscaAigOfBitblast g outs
  let σ := fun n => ρ (n - 1)
  have hρ : (fun k => σ (k + 1)) = ρ := by funext k; rfl
  have hbits : ∀ k, k ≤ w → outSlice ag ρ off k = v.toNat % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [outSlice, outSliceL, Nat.pow_zero, Nat.mod_one]
    | succ k ih =>
      have ihk := ih (Nat.le_of_lt hk)
      rw [outSlice_succ, ihk]
      have hout : ag.outs.getD (off + k) 0 = (ls.getD k 0).toNat := by
        rw [← hmatch k hk]
        simp only [ag, ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases outs[off + k]? <;> rfl
      have hlit : ag.litVal ρ (ag.outs.getD (off + k) 0) = v.getLsbD k := by
        rw [hout, ← hρ, bitblast_to_arisca_evalLit g outs hwf σ (ls.getD k 0), hs.2 k hk]
      rw [hlit]
      have hdiv : v.toNat % 2 ^ (k + 1) =
          2 ^ k * ((v.toNat / 2 ^ k) % 2) + v.toNat % 2 ^ k := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
      have hlsb : (v.getLsbD k).toNat = (v.toNat / 2 ^ k) % 2 := by
        simp only [BitVec.getLsbD]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hdec : decide (v.toNat / 2 ^ k % 2 = 1) with
        | true => simp [of_decide_eq_true hdec]
        | false =>
          have h0 : v.toNat / 2 ^ k % 2 = 0 := by
            have hm := Nat.mod_two_eq_zero_or_one (v.toNat / 2 ^ k)
            have hne := of_decide_eq_false hdec
            omega
          simp [h0]
      rw [hdiv, hlsb, Nat.add_comm]
  have hmod : outSlice ag ρ off w = v.toNat := by
    rw [hbits w (Nat.le_refl w), Nat.mod_eq_of_lt v.isLt]
  rw [hmod]
  simp [BitVec.ofNat_toNat]

/-- Miter specification equivalence between `Bitblast.Ref.SliceDenotes` and `Arisca`'s
`ariscaCircuitProp 2#32` (`SPEC_MITER`). -/
theorem bitblast_to_arisca_miter_sound (g : Bitblast.Ref.Aig) (hwf : g.Wf)
    (w : Nat) (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (lsA lsB : List UInt32)
    (specA specB : (Nat → Bool) → BitVec w)
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (heq : ∀ σ, specA σ = specB σ) :
    ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB)) := by
  have hlenA : lsA.length = w := (hA (fun _ => false)).1
  have hlenB : lsB.length = w := (hB (fun _ => false)).1
  have houts_len : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length = 2 * w := by
    simp [ariscaAigOfBitblast, List.length_append, hlenA, hlenB]; omega
  unfold ariscaCircuitProp
  split
  · refine ⟨by rw [houts_len]; omega, by rw [houts_len]; omega, by rw [houts_len]; omega,
            fun ρ => ?_⟩
    rw [show (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length / 2 = w by rw [houts_len]; omega]
    let σ : Nat → Bool := fun n => ρ (n - 1)
    have houtA : ∀ j, j < w → (lsA ++ lsB).getD j 0 = lsA.getD j 0 := by
      intro j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < lsA.length)]
    have houtB : ∀ j, j < w → (lsA ++ lsB).getD (w + j) 0 = lsB.getD j 0 := by
      intro j hj
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega : lsA.length ≤ w + j), hlenA,
          show w + j - w = j by omega]
    rw [outSlice_eq_of_sliceDenotes hwf (lsA ++ lsB) ρ (hA σ)
          (fun j hj => by simpa using houtA j hj),
        outSlice_eq_of_sliceDenotes hwf (lsA ++ lsB) ρ (hB σ) houtB,
        heq σ]
  · contradiction

/-- Packing `Bitblast.Ref.Aig` gates (`lo32 = lhs`, `hi32 = rhs`) into C0's AoS `u64 *aig`
array satisfies `Arisca`'s `AigArraysRep` representation invariant directly (zero copying). -/
theorem ariscaAigOfBitblast_arraysRep (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (hlenAig : aig.length = g.A + 1 + g.nodes.size)
    (hlenOlit : olit.length = outs.length)
    (hgates : ∀ j (hj : j < g.nodes.size),
      aig.getD (g.A + 1 + j) 0#64 =
        BitVec.ofNat 64 (g.nodes[j]'hj).1.toNat |||
          (BitVec.ofNat 64 (g.nodes[j]'hj).2.toNat <<< 32))
    (holits : ∀ j (hj : j < outs.length),
      (olit.getD j 0#32).toNat = (outs[j]'hj).toNat) :
    AigArraysRep (ariscaAigOfBitblast g outs) aig olit := by
  refine ⟨by simpa [ariscaAigOfBitblast] using hlenAig,
          by simpa [ariscaAigOfBitblast] using hlenOlit,
          ?_, ?_⟩
  · intro j hj
    have hj' : j < g.nodes.size := by simpa [ariscaAigOfBitblast] using hj
    have hg := hgates j hj'
    have hpack :
        let entry := aig.getD (g.A + 1 + j) 0#64
        (aigLo32 entry).toNat = (g.nodes[j]'hj').1.toNat ∧
          (aigHi32 entry).toNat = (g.nodes[j]'hj').2.toNat := by
      dsimp only
      rw [hg]
      have hof : ∀ x : UInt32, BitVec.ofNat 64 x.toNat = x.toBitVec.setWidth 64 := by
        intro x
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl
      rw [hof (g.nodes[j]'hj').1, hof (g.nodes[j]'hj').2]
      have hlo : aigLo32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').1.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [aigLo32, hi]
      have hhi : aigHi32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').2.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [aigHi32, hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
          show i < 64 by omega]
      exact ⟨congrArg BitVec.toNat hlo, congrArg BitVec.toNat hhi⟩
    have hp : (ariscaAigOfBitblast g outs).ands.getD j (0, 0) =
        ((g.nodes[j]'hj').1.toNat, (g.nodes[j]'hj').2.toNat) := by
      have hlenm : j < (g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat))).length := by
        simpa using hj'
      simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlenm]
    rw [hp]
    exact .inl hpack
  · intro j hj
    have hj' : j < outs.length := by simpa [ariscaAigOfBitblast] using hj
    have ho := holits j hj'
    have hget : (ariscaAigOfBitblast g outs).outs.getD j 0 = (outs[j]'hj').toNat := by
      have hleno : j < (outs.map UInt32.toNat).length := by simpa using hj'
      simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hleno]
    rw [ho, hget]

end

end LeanQbe.T.Examples.Arisca.Proof
