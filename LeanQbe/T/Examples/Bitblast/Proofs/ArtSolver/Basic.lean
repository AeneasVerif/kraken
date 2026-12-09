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
public import LeanQbe.T.Examples.CircuitLib.AigBridge
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Helpers & Pure Bridges for `Proofs.ArtSolver.*` (`Proofs.ArtSolver.Basic`)

Provides:
1. Pure `Bitblast.Ref.Aig` ↔ `Arisca.Aig` evaluation and `AigArraysRep` bridges (`0` `Proof.*`
   imports) plus `bv_miter_unsat_of_ariscaCircuitProp`.
2. `ParsedBVP1` miter-root inversion (`parsedBVP1_miter_inv`) and `MiterRootOk` word-bounds.
3. FrameCalc workspace allocation and collapse lemmas for `bv_solve_bytes_arisca`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

/-! ## 1. Pure `Bitblast.Ref.Aig` ↔ `Arisca.Aig` Bridge & Miter UNSAT -/

/-- Pure functional bridge converting a `Bitblast.Ref.Aig` and output literal list into an
`Arisca.Aig` (`M = A + nodes.size`, `I = A`). -/
@[expose] public def ariscaAigOfBitblast (g : Bitblast.Ref.Aig) (outs : List UInt32) :
    Arisca.Aig :=
  { M := g.A + g.nodes.size
    I := g.A
    outs := outs.map UInt32.toNat
    ands := g.nodes.toList.map (fun p => (p.1.toNat, p.2.toNat)) }

/-- Node evaluation equivalence between `ariscaAigOfBitblast g outs` and `g` for all nodes `n`. -/
public theorem bitblast_to_arisca_evalNode (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (n : Nat) :
    (ariscaAigOfBitblast g outs).nodeVal (fun k => ρ (k + 1)) n = g.evalNode ρ n :=
  CircuitLib.AigBridge.bitblast_to_arisca_evalNode g outs hwf ρ n

/-- Literal evaluation equivalence between `ariscaAigOfBitblast g outs` and `g`. -/
public theorem bitblast_to_arisca_evalLit (g : Bitblast.Ref.Aig) (outs : List UInt32)
    (hwf : g.Wf) (ρ : Nat → Bool) (l : UInt32) :
    (ariscaAigOfBitblast g outs).litVal (fun k => ρ (k + 1)) l.toNat = g.evalLit ρ l :=
  CircuitLib.AigBridge.bitblast_to_arisca_evalLit g outs hwf ρ l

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
    Arisca.Spec.AigArraysRep (ariscaAigOfBitblast g outs) aig olit :=
  CircuitLib.AigBridge.ariscaAigOfBitblast_arraysRep g outs aig olit hlenAig hlenOlit hgates holits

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
  have heq := CircuitLib.AigBridge.bitblast_to_arisca_two_slices_eq hwf
    (hA assign).1 (hB assign).1 (atomAssign progBytes assign)
    (lhsExpr.eval assign) (rhsExpr.eval assign) (hA assign).2 (hB assign).2 hprop
  dsimp only [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval]
  rw [heq, beq_self_eq_true]; rfl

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
  · have heq_lt_r : miterEqNode bs < u32At bs 5 := by unfold miterEqNode; c0_grind
    have heq_lt_nn : miterEqNode bs < u32At bs 3 := by c0_grind
    obtain ⟨_, hlhs_lt, hrhs_lt, _, _, _, ea, eb, hga, hgb, hget_eq⟩ :=
      parsed_node_eq hp heq_lt_nn he_op
    obtain ⟨nd_r, hget_r, hdec_r, _⟩ := hp.nodes_step (u32At bs 5) hr_lt
    rw [hr_op, hw_r] at hdec_r
    have hdec_bnot : ∀ a b c,
        decodeNode vars cwords nodes opBNot 1 a b c =
          match nodes.get? a with
          | some (.bool p) => some (.bool (.not p))
          | _ => none := fun _ _ _ => rfl
    rw [hdec_bnot, show nodes.get?
        (u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 2)) =
        some (.bool (.literal (.bin ea .eq eb))) from hget_eq] at hdec_r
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

/-- Allocate an initial `olit` array of `2 * ew` `u32` words from `region p (8 * ew)`. -/
public theorem region_to_array32_2ew {p : BitVec 64} {ew : Nat} (hew : ew ≤ 128)
    {m : Mem 64} (hm : region p (8 * ew) m) :
    ∃ olit0 : List (BitVec 32), olit0.length = 2 * ew ∧ array (t := i32) p olit0 m := by
  have hm' : region p (4 * (2 * ew)) m := by simpa [show 4 * (2 * ew) = 8 * ew by c0_grind] using hm
  exact region_to_array32 (2 * ew) (by c0_grind) hm'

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
    · simp [h3, show ¬ 3 ≤ i by c0_grind]
    · simp [show 3 ≤ i by c0_grind, hi, h3]
  have hw_nat : w.toNat = u.toNat + 7 := by
    dsimp only [w]
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hu]
  rw [hw_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl, hw_nat,
    Nat.mod_eq_of_lt (by c0_grind : (u.toNat + 7) / 8 * 8 < 2 ^ 64)]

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
  have h2 : (region workBase usedBb.toNat ⋆
      (region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
       region (workBase + maxBb) (avail - maxBb.toNat) ⋆
       region workPtr padNat ⋆ P ⋆ R)) m :=
    sep_mono (fun _ h => hwb ▸ hav ▸ bvBlastMem_to_region hok h) (sep_ac hm)
  rw [show workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat by simp,
      show workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat by simp] at h2
  have hm1 : ((region workBase usedBb.toNat ⋆
      region (workBase + BitVec.ofNat 64 usedBb.toNat) (maxBb.toNat - usedBb.toNat)) ⋆
      region (workBase + BitVec.ofNat 64 maxBb.toNat) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ P ⋆ R) m := sep_ac h2
  rw [region_merge_eq (n := maxBb.toNat) (by c0_grind) (by c0_grind)] at hm1
  have hm2 : ((region workBase maxBb.toNat ⋆
      region (workBase + BitVec.ofNat 64 maxBb.toNat) (avail - maxBb.toNat)) ⋆
      region workPtr padNat ⋆ P ⋆ R) m := sep_ac hm1
  rw [region_merge_eq (n := avail) (by c0_grind) (by c0_grind)] at hm2
  have hm3 : ((region workPtr padNat ⋆ region (workPtr + BitVec.ofNat 64 padNat) avail) ⋆
      P ⋆ R) m := by rw [hwb_eq] at hm2; exact sep_ac hm2
  rw [region_merge_eq (n := workCapNat) (by c0_grind) hfit] at hm3
  exact sep_ac hm3

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
