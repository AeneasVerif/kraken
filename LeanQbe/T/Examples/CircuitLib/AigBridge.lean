/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
public import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic

/-!
# Shared `Bitblast.Ref.Aig` ↔ `Arisca.Aig` Bridge (`CircuitLib.AigBridge`)

Pure functional and semantic equivalence bridge connecting `Bitblast.Ref.Aig` (`(lhs, rhs : UInt32)`
gates packed in AoS `u64` words and `Bitblast.Ref.SliceDenotes`) to `Arisca.Aig`,
`Arisca.Spec.ariscaCircuitProp`, and `Arisca.Spec.AigArraysRep` (`0` `Kissat` / `Proof.*` imports,
`<= std3`). Shared by `Arisca.Proofs.BitblastBridge`, `Bitblast.Proofs.ArtSolver.Basic`, and
`Cec.Proofs.ArtBridge.Basic`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.CircuitLib.AigBridge

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

/-- Translate a `Bitblast.Ref.Aig` and its `outs : List UInt32` into an `Arisca.Aig`. -/
@[expose] public def ariscaAigOfBitblast (g : Bitblast.Ref.Aig) (outs : List UInt32) :
    Arisca.Aig :=
  { M := g.A + g.nodes.size
    I := g.A
    outs := outs.map UInt32.toNat
    ands := g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat)) }

public theorem u32_lsr1_toNat (l : UInt32) : (l >>> 1).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem u32_and1_bne0 (l : UInt32) : ((l &&& 1) != 0) = (l.toNat % 2 == 1) := by
  have hnat : (l &&& 1).toNat = l.toNat % 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hb : ∀ x : UInt32, (x != 0) = (x.toNat != 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; decide
    · have hne : x.toNat ≠ 0 := fun h =>
        hx (congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq h))
      rw [show (x != 0) = true by simp [bne, hx], show (x.toNat != 0) = true by simp [bne, hne]]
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
public theorem bitblast_to_arisca_evalNode (g : Bitblast.Ref.Aig) (outs : List UInt32)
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
          Bitblast.Ref.Aig.evalNode_atom _ _ (by omega) hnpi, show n - 1 + 1 = n by omega]
      · have hnpiI : ¬ n ≤ (ariscaAigOfBitblast g outs).I := hnpi
        by_cases hbound : n < g.A + 1 + g.nodes.size
        · let i := n - g.A - 1
          have hi : i < g.nodes.size := by omega
          have hn_eq : n = g.A + 1 + i := by omega
          have hat : (ariscaAigOfBitblast g outs).andAt n =
              (g.nodes[i].1.toNat, g.nodes[i].2.toNat) :=
            hn_eq ▸ ariscaAigOfBitblast_andAt_lt g outs hi
          have hwf1 : (g.nodes[i].1 >>> 1).toNat < n := hn_eq ▸ (hwf i hi).1
          have hwf2 : (g.nodes[i].2 >>> 1).toNat < n := hn_eq ▸ (hwf i hi).2
          have hwf1' : ((ariscaAigOfBitblast g outs).andAt n).1 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf1
          have hwf2' : ((ariscaAigOfBitblast g outs).andAt n).2 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf2
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hwf1' hwf2', hat,
            show g.evalNode ρ n = (g.evalLit ρ g.nodes[i].1 && g.evalLit ρ g.nodes[i].2) from
              hn_eq ▸ Bitblast.Ref.Aig.evalNode_gate hwf ρ hi]
          simp only [Arisca.Aig.litVal, Bitblast.Ref.Aig.evalLit]
          rw [← u32_lsr1_toNat g.nodes[i].1, ← u32_lsr1_toNat g.nodes[i].2,
              ← u32_and1_bne0 g.nodes[i].1, ← u32_and1_bne0 g.nodes[i].2,
              ih _ hwf1, ih _ hwf2]
        · have hge : g.A + 1 + g.nodes.size ≤ n := by omega
          have hat := ariscaAigOfBitblast_andAt_ge g outs hge
          have hlt0 : ((ariscaAigOfBitblast g outs).andAt n).1 / 2 < n := by rw [hat]; simp; omega
          have hlt0' : ((ariscaAigOfBitblast g outs).andAt n).2 / 2 < n := by rw [hat]; simp; omega
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hlt0 hlt0', hat]
          simp only [Arisca.Aig.litVal, Nat.zero_div, Arisca.Aig.nodeVal_zero]
          have hsz : (Bitblast.Ref.Aig.evalNodes g ρ).size ≤ n := by
            rw [Bitblast.Ref.Aig.evalNodes_size]; exact hge
          have hbb : g.evalNode ρ n = false := by
            simp only [Bitblast.Ref.Aig.evalNode, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_none hsz, Option.getD_none]
          rw [hbb]; decide

/-- Literal evaluation equivalence between `ariscaAigOfBitblast g outs` and `g`. -/
public theorem bitblast_to_arisca_evalLit (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (l : UInt32) :
    (ariscaAigOfBitblast g outs).litVal (fun k => ρ (k + 1)) l.toNat = g.evalLit ρ l := by
  simp only [Arisca.Aig.litVal, Bitblast.Ref.Aig.evalLit]
  rw [← u32_lsr1_toNat l, ← u32_and1_bne0 l,
      bitblast_to_arisca_evalNode g outs hwf ρ (l >>> 1).toNat]

/-- Extract bitvector slice equality from `ariscaCircuitProp 2#32` on `lsA ++ lsB`. -/
public theorem bitblast_to_arisca_two_slices_eq {g : Bitblast.Ref.Aig} (hwf : g.Wf)
    {w : Nat} {lsA lsB : List UInt32} (hlenA : lsA.length = w) (hlenB : lsB.length = w)
    (σ : Nat → Bool) (vA vB : BitVec w)
    (hA : ∀ k, k < w → g.evalLit σ (lsA.getD k 0) = vA.getLsbD k)
    (hB : ∀ k, k < w → g.evalLit σ (lsB.getD k 0) = vB.getLsbD k)
    (hprop : Arisca.Spec.ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))) :
    vA = vB := by
  have houts_len : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length = 2 * w := by
    simp [ariscaAigOfBitblast, List.length_append, hlenA, hlenB]; omega
  exact Arisca.Proofs.Module.ariscaCircuitProp_two_slices_eq
    (ariscaAigOfBitblast g (lsA ++ lsB)) (fun k => σ (k + 1)) houts_len hprop
    (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD k 0 = (lsA.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_append_left,
          hlenA, hk]
      rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsA.getD k 0), hA k hk])
    (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD (w + k) 0 =
          (lsB.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, hlenA, hlenB, hk]
      rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsB.getD k 0), hB k hk])

/-- Miter soundness bridge: if `lsA` and `lsB` denote `w`-bit bitvectors `specA` and `specB`
that agree for every valuation `σ`, then `ariscaCircuitProp 2#32` holds on
`ariscaAigOfBitblast g (lsA ++ lsB)`. -/
public theorem bitblast_to_arisca_miter_sound (g : Bitblast.Ref.Aig) (hwf : g.Wf)
    (w : Nat) (hw1 : 1 ≤ w) (hw128 : w ≤ 128)
    (lsA lsB : List UInt32)
    (specA specB : (Nat → Bool) → BitVec w)
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (heq : ∀ σ, specA σ = specB σ) :
    Spec.ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB)) := by
  have hlenA : lsA.length = w := (hA (fun _ => false)).1
  have hlenB : lsB.length = w := (hB (fun _ => false)).1
  have hlen : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length = 2 * w := by
    simp [ariscaAigOfBitblast, List.length_append, hlenA, hlenB]; omega
  refine ⟨by rw [hlen]; omega, by rw [hlen]; omega, by rw [hlen]; omega, ?_⟩
  intro ρ
  let σ : Nat → Bool := fun k => if k = 0 then false else ρ (k - 1)
  have hρ : (fun k => σ (k + 1)) = ρ := by funext k; simp [σ]
  rw [show (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length / 2 = w by rw [hlen]; omega]
  have ha := Arisca.Proofs.Module.outSlice_eq_of_lsb (ariscaAigOfBitblast g (lsA ++ lsB)) ρ 0 w
    (specA σ) (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD k 0 = (lsA.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_append_left,
          hlenA, hk]
      have hl := bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsA.getD k 0)
      rw [hρ] at hl
      rw [Nat.zero_add, ho, hl]
      exact (hA σ).2 k hk)
  have hb := Arisca.Proofs.Module.outSlice_eq_of_lsb (ariscaAigOfBitblast g (lsA ++ lsB)) ρ w w
    (specB σ) (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD (w + k) 0 =
          (lsB.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, hlenA, hlenB, hk]
      have hl := bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsB.getD k 0)
      rw [hρ] at hl
      rw [ho, hl]
      exact (hB σ).2 k hk)
  rw [ha, hb, heq σ]

/-- Packing `Bitblast.Ref.Aig` gates (`lo32 = lhs`, `hi32 = rhs`) into C0's AoS `u64 *aig`
array satisfies `Arisca`'s `AigArraysRep` representation invariant directly. -/
public theorem ariscaAigOfBitblast_arraysRep (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (hlenAig : aig.length = g.A + 1 + g.nodes.size)
    (hlenOlit : olit.length = outs.length)
    (hgates : ∀ j (hj : j < g.nodes.size),
      aig.getD (g.A + 1 + j) 0#64 =
        BitVec.ofNat 64 (g.nodes[j]'hj).1.toNat |||
          (BitVec.ofNat 64 (g.nodes[j]'hj).2.toNat <<< 32))
    (holits : ∀ j (hj : j < outs.length),
      (olit.getD j 0#32).toNat = (outs[j]'hj).toNat) :
    Arisca.Spec.AigArraysRep (ariscaAigOfBitblast g outs) aig olit := by
  refine ⟨by simpa [ariscaAigOfBitblast] using hlenAig,
          by simpa [ariscaAigOfBitblast] using hlenOlit, ?_, ?_⟩
  · intro j hj
    have hj' : j < g.nodes.size := by simpa [ariscaAigOfBitblast] using hj
    have hg := hgates j hj'
    have hpack :
        let entry := aig.getD (g.A + 1 + j) 0#64
        (Arisca.Spec.aigLo32 entry).toNat = (g.nodes[j]'hj').1.toNat ∧
          (Arisca.Spec.aigHi32 entry).toNat = (g.nodes[j]'hj').2.toNat := by
      dsimp only
      rw [hg]
      have hof : ∀ x : UInt32, BitVec.ofNat 64 x.toNat = x.toBitVec.setWidth 64 := fun x =>
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl)
      rw [hof (g.nodes[j]'hj').1, hof (g.nodes[j]'hj').2]
      have hlo : Arisca.Spec.aigLo32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').1.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [Arisca.Spec.aigLo32, hi]
      have hhi : Arisca.Spec.aigHi32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').2.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Arisca.Spec.aigHi32, hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
          show i < 64 by omega]
      exact ⟨congrArg BitVec.toNat hlo, congrArg BitVec.toNat hhi⟩
    have hlenm : j < (g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat))).length := by
      simpa using hj'
    have hp : (ariscaAigOfBitblast g outs).ands.getD j (0, 0) =
        ((g.nodes[j]'hj').1.toNat, (g.nodes[j]'hj').2.toNat) := by
      simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlenm]
    rw [hp]
    exact .inl hpack
  · intro j hj
    have hj' : j < outs.length := by simpa [ariscaAigOfBitblast] using hj
    have hleno : j < (outs.map UInt32.toNat).length := by simpa using hj'
    rw [holits j hj']
    simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hleno]

end LeanQbe.T.Examples.CircuitLib.AigBridge
