/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
public import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Shared Helpers & Pure Bridges for `Proofs.ArtSolver.*` (`Proofs.ArtSolver.Basic`)

Provides:
1. Pure `Bitblast.Ref.Aig` ↔ `Arisca.Aig` evaluation and `AigArraysRep` bridges (`0` `Proof.*`
   imports) plus `bv_miter_unsat_of_ariscaCircuitProp`.
2. `ParsedBVP1` miter-root inversion (`parsedBVP1_miter_inv`) and `MiterRootOk` word-bounds.
3. FrameCalc workspace split/collapse lemmas for `bv_eval_miter_with_retry` and
   `bv_solve_bytes_arisca`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Pure `Bitblast.Ref.Aig` ↔ `Arisca.Aig` Bridge & Miter UNSAT -/

/-- Pure functional bridge converting a `Bitblast.Ref.Aig` and output literal list into an
`Arisca.Aig` (`M = A + nodes.size`, `I = A`). -/
@[expose] public def ariscaAigOfBitblast (g : Bitblast.Ref.Aig) (outs : List UInt32) :
    Arisca.Aig :=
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
public theorem bitblast_to_arisca_evalLit (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (l : UInt32) :
    (ariscaAigOfBitblast g outs).litVal (fun k => ρ (k + 1)) l.toNat = g.evalLit ρ l := by
  simp only [Arisca.Aig.litVal, Bitblast.Ref.Aig.evalLit]
  rw [← u32_lsr1_toNat l, ← u32_and1_bne0 l,
      bitblast_to_arisca_evalNode g outs hwf ρ (l >>> 1).toNat]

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
          by simpa [ariscaAigOfBitblast] using hlenOlit,
          ?_, ?_⟩
  · intro j hj
    have hj' : j < g.nodes.size := by simpa [ariscaAigOfBitblast] using hj
    have hg := hgates j hj'
    have hpack :
        let entry := aig.getD (g.A + 1 + j) 0#64
        (Arisca.Spec.aigLo32 entry).toNat = (g.nodes[j]'hj').1.toNat ∧
          (Arisca.Spec.aigHi32 entry).toNat = (g.nodes[j]'hj').2.toNat := by
      dsimp only
      rw [hg]
      have hof : ∀ x : UInt32, BitVec.ofNat 64 x.toNat = x.toBitVec.setWidth 64 := by
        intro x
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; rfl
      rw [hof (g.nodes[j]'hj').1, hof (g.nodes[j]'hj').2]
      have hlo : Arisca.Spec.aigLo32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').1.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Arisca.Spec.aigLo32, hi]
      have hhi : Arisca.Spec.aigHi32 ((g.nodes[j]'hj').1.toBitVec.setWidth 64 |||
          ((g.nodes[j]'hj').2.toBitVec.setWidth 64 <<< 32)) =
          (g.nodes[j]'hj').2.toBitVec := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Arisca.Spec.aigHi32, hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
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

/-- Top-level miter UNSAT bridge: `ariscaCircuitProp 2#32` on the two bitblasted output slices
`lsA ++ lsB` certifies `.Unsat` for `BVLogicalExpr.not (.literal (.bin lhsExpr .eq rhsExpr))`. -/
public theorem bv_miter_unsat_of_ariscaCircuitProp {g : Bitblast.Ref.Aig} (hwf : g.Wf)
    {w : Nat} (lhsExpr rhsExpr : BVExpr w) (progBytes : List UInt8)
    {lsA lsB : List UInt32}
    (hA : ∀ assign : BVExpr.Assignment,
      Bitblast.Ref.SliceDenotes g (atomAssign progBytes assign) lsA (lhsExpr.eval assign))
    (hB : ∀ assign : BVExpr.Assignment,
      Bitblast.Ref.SliceDenotes g (atomAssign progBytes assign) lsB (rhsExpr.eval assign))
    (hprop : Arisca.Spec.ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))) :
    (BVLogicalExpr.not (.literal (.bin lhsExpr .eq rhsExpr))).Unsat := by
  intro assign
  have hlenA : lsA.length = w := (hA assign).1
  have hlenB : lsB.length = w := (hB assign).1
  have houts_len : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length = 2 * w := by
    simp [ariscaAigOfBitblast, List.length_append, hlenA, hlenB]; omega
  let σ : Nat → Bool := atomAssign progBytes assign
  let ρ : Nat → Bool := fun k => σ (k + 1)
  have heq : lhsExpr.eval assign = rhsExpr.eval assign :=
    Arisca.Proofs.Module.ariscaCircuitProp_two_slices_eq
      (ariscaAigOfBitblast g (lsA ++ lsB)) ρ houts_len hprop
      (fun k hk => by
        have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD k 0 = (lsA.getD k 0).toNat := by
          simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_append_left,
            hlenA, hk]
        rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsA.getD k 0),
          (hA assign).2 k hk])
      (fun k hk => by
        have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD (w + k) 0 =
            (lsB.getD k 0).toNat := by
          simp [ariscaAigOfBitblast, List.getD_eq_getElem?_getD, hlenA, hlenB, hk]
        rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsB.getD k 0),
          (hB assign).2 k hk])
  simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heq]

/-! ## 2. `ParsedBVP1` Miter Inversion -/

/-- Invert `ParsedBVP1` + `MiterRootOk` into explicit `lhsExpr`, `rhsExpr : BVExpr ew`
matching `miterLhsNode`, `miterRhsNode`, and `prog = .not (.literal (.bin lhsExpr .eq rhsExpr))`. -/
public theorem parsedBVP1_miter_inv {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hmiter : MiterRootOk bs) :
    miterEqNode bs < u32At bs 5 ∧
    miterEqNode bs < u32At bs 3 ∧
    miterLhsNode bs < miterEqNode bs ∧
    miterRhsNode bs < miterEqNode bs ∧
    miterLhsNode bs < u32At bs 3 ∧
    miterRhsNode bs < u32At bs 3 ∧
    1 ≤ miterWidth bs ∧
    miterWidth bs ≤ 128 ∧
    ∃ (lhsExpr rhsExpr : BVExpr (miterWidth bs)),
      nodes.get? (miterLhsNode bs) = some (.bv (miterWidth bs) lhsExpr) ∧
      nodes.get? (miterRhsNode bs) = some (.bv (miterWidth bs) rhsExpr) ∧
      prog = .not (.literal (.bin lhsExpr .eq rhsExpr)) := by
  rcases hmiter with ⟨hr_op, he_op, hw1, hw128⟩
  have hr_lt := hp.valid.root_lt
  have hw_r : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 1) = 1 := by
    have hv_r := hp.valid.nodes_ok (u32At bs 5) hr_lt
    by_cases h1 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 1) = 1
    · exact h1
    · rw [validNodeAt_w_ne1 (by rw [hr_op]; unfold opAshr opBNot; decide)
        (by rw [hr_op]; unfold opBNot; decide) h1] at hv_r
      cases hv_r
  have hval_r := hp.valid.nodes_ok (u32At bs 5) hr_lt
  rw [validNodeAt_bnot hr_op hw_r] at hval_r
  dsimp only at hval_r
  split at hval_r
  · cases hval_r
  · rename_i hge_r
    have heq_lt_r : miterEqNode bs < u32At bs 5 := by unfold miterEqNode; omega
    have heq_lt_nn : miterEqNode bs < u32At bs 3 := by omega
    obtain ⟨_, hlhs_lt, hrhs_lt, _, _, _, ea, eb, hga, hgb, hget_eq⟩ :=
      parsed_node_eq hp heq_lt_nn he_op
    obtain ⟨nd_r, hget_r, hdec_r, _⟩ := hp.nodes_step (u32At bs 5) hr_lt
    rw [hr_op, hw_r] at hdec_r
    have hget_eq' :
        nodes.get? (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 2)) =
          some (.bool (.literal (.bin ea .eq eb))) := hget_eq
    simp only [decodeNode, opBNot, nat_blt_eq_decide, nat_beq_eq_decide, hget_eq'] at hdec_r
    injection hdec_r with hnd_eq
    have hr_bool : prog = .not (.literal (.bin ea .eq eb)) := by
      have h1 : some (ProgNode.bool prog) =
          some (ProgNode.bool (.not (.literal (.bin ea .eq eb)))) := by
        rw [← hp.root_get, hget_r, ← hnd_eq]
      injection h1 with h2
      exact ProgNode.bool.inj h2
    exact ⟨heq_lt_r, heq_lt_nn, by unfold miterLhsNode; exact hlhs_lt,
      by unfold miterRhsNode; exact hrhs_lt,
      by unfold miterLhsNode; omega, by unfold miterRhsNode; omega,
      hw1, hw128, ea, eb, hga, hgb, hr_bool⟩

/-! ## 3. Workspace Split & Collapse Helpers -/

/-- Split `array64 aigPtr aigWords` into active prefix `aigWords.take len` and unused tail. -/
public theorem array64_split_take_drop {aigPtr : BitVec 64} {aigWords : List (BitVec 64)}
    {len : Nat} (hlen : len ≤ aigWords.length) :
    array64 aigPtr aigWords =
      (array64 aigPtr (aigWords.take len) ⋆
        array64 (aigPtr + BitVec.ofNat 64 (8 * len)) (aigWords.drop len)) := by
  conv => lhs; rw [← List.take_append_drop len aigWords]
  rw [array64_append, List.length_take_of_le hlen]

/-- Rejoin `array64 aigPtr (aigWords.take len) ⋆ array64 ... (aigWords.drop len)` into
`array64 aigPtr aigWords`. -/
public theorem array64_join_take_drop {aigPtr : BitVec 64} {aigWords : List (BitVec 64)}
    {len : Nat} (hlen : len ≤ aigWords.length) {m : Mem 64}
    (hm : (array64 aigPtr (aigWords.take len) ⋆
      array64 (aigPtr + BitVec.ofNat 64 (8 * len)) (aigWords.drop len)) m) :
    array64 aigPtr aigWords m := by
  rwa [array64_split_take_drop hlen]

/-- Split `region base n` at offset `k ≤ n` into prefix `region base k` and tail. -/
public theorem region_split_at {base : BitVec 64} {n k : Nat} (hk : k ≤ n) (hn : n ≤ 2 ^ 64)
    {m : Mem 64} (hm : region base n m) :
    (region base k ⋆ region (base + BitVec.ofNat 64 k) (n - k)) m :=
  (congrFun (region_merge_eq (a := base) (n1 := k) (n2 := n - k) (n := n) (by omega) hn) m).mpr hm

/-- Merge `region base k ⋆ region (base + k) (n - k)` back into `region base n`. -/
public theorem region_join_at {base : BitVec 64} {n k : Nat} (hk : k ≤ n) (hn : n ≤ 2 ^ 64)
    {m : Mem 64} (hm : (region base k ⋆ region (base + BitVec.ofNat 64 k) (n - k)) m) :
    region base n m :=
  (congrFun (region_merge_eq (a := base) (n1 := k) (n2 := n - k) (n := n) (by omega) hn) m).mp hm

/-- Allocate an initial zeroed `olit` array of `2 * ew` `u32` words from `region p (8 * ew)`. -/
public theorem region_to_array32_2ew {p : BitVec 64} {ew : Nat} (hew : ew ≤ 128)
    {m : Mem 64} (hm : region p (8 * ew) m) :
    ∃ olit0 : List (BitVec 32), olit0.length = 2 * ew ∧ array (t := i32) p olit0 m := by
  have hm' : region p (4 * (2 * ew)) m := by simpa [show 4 * (2 * ew) = 8 * ew by omega] using hm
  exact region_to_array32 (2 * ew) (by omega) hm'

/-- Collapse `array (t := i32) p olit` (`olit.length = 2 * ew`) back into `region p (8 * ew)`. -/
public theorem array32_2ew_to_region {p : BitVec 64} {ew : Nat} {olit : List (BitVec 32)}
    (hlen : olit.length = 2 * ew) (hew : ew ≤ 128) {m : Mem 64}
    (hm : array (t := i32) p olit m) :
    region p (8 * ew) m := by
  have hb := FC.array_i32_to_bytes p olit (by omega) m hm
  simpa [FC.bytesOf_i32_length, hlen, show 4 * (2 * ew) = 8 * ew by omega] using
    bytes_to_region hb

/-- Align `u` up to 8 bytes (`(u + 7) &&& ~~~7#64`): exact `Nat` value. -/
public theorem bv64_align8_toNat (u : BitVec 64) (hu : u.toNat + 7 < 2 ^ 64) :
    ((u + 7#64) &&& ~~~7#64).toNat = ((u.toNat + 7) / 8) * 8 := by
  let w := u + 7#64
  have hw_and : w &&& ~~~7#64 = (w >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (~~~7#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by revert i; decide
    rw [hm]
    by_cases h3 : i < 3
    · simp [h3, show ¬ 3 ≤ i by omega]
    · simp [show 3 ≤ i by omega, hi, h3]
  have hw_nat : w.toNat = u.toNat + 7 := by
    dsimp only [w]
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hu]
  rw [hw_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl, hw_nat,
    Nat.mod_eq_of_lt (by omega : (u.toNat + 7) / 8 * 8 < 2 ^ 64)]

/-- Collapse `bvBlastMem` plus surrounding alignment/tail/pad regions back to
`region workPtr workCap.toNat`. -/
public theorem ba_collapse_blast_to_work {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workPtr workBase usedBb maxBb : BitVec 64} {avail padNat workCapNat : Nat}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hused_le : usedBb.toNat ≤ maxBb.toNat) (hmax_le : maxBb.toNat ≤ avail)
    (hpad_le : padNat ≤ workCapNat) (hav_eq : avail = workCapNat - padNat)
    (hfit : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ R) m) :
    (P ⋆ region workPtr workCapNat ⋆ R) m := by
  have h1 : (bvBlastMem cfg hdr ab so aw ht lp ⋆
      (region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
       region (workBase + maxBb) (avail - maxBb.toNat) ⋆
       region workPtr padNat ⋆ P ⋆ R)) m := sep_ac hm
  have h2 : (region workBase usedBb.toNat ⋆
      (region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
       region (workBase + maxBb) (avail - maxBb.toNat) ⋆
       region workPtr padNat ⋆ P ⋆ R)) m :=
    sep_mono (fun _ h => hwb ▸ hav ▸ bvBlastMem_to_region hok h) h1
  have hused_bv : workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat := by
    simp [BitVec.ofNat_toNat]
  have hmax_bv : workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat := by
    simp [BitVec.ofNat_toNat]
  rw [hused_bv, hmax_bv] at h2
  framecalc using h2

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
