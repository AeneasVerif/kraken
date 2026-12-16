/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas

/-!
# Pure Cut-Cone Truth-Table Simulation Semantics (`Cec.Model.CutSim`)

Pure mathematical semantics and soundness proof for exhaustive `k ≤ 12` cut-cone simulation
(`Bitblast.Ref.Aig` only, `0` C0/WP/Proof imports):
- `evalSimNode` / `evalSimLit`: local truth-table evaluation over cut assignment `assign < 2^nCut`.
- `SimCutOk`: structural invariant for `(ng, n2l, l2n, cone, nCut, nCone)`.
- `simAssign`: packs `ng.evalNode ρ (l2n[1 + j])` for `j < nCut` into a natural `< 2^nCut`.
- `cut_sim_sound`: exhaustive simulation equivalence over `assign < 2^nCut` implies
  `ng.evalLit ρ lhs = ng.evalLit ρ rhs` for every primary-input assignment `ρ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Pure Cut-Cone Truth-Table Evaluation & Correspondence Invariant -/

section Defs
@[expose] public section

/-- Structural fuel-bounded helper for `evalSimNode` (zero `_unsafe_rec`, `<= std3`). -/
def evalSimNodeAux (ng : Aig) (n2l l2n : List (BitVec 32)) (nCut : Nat) (assign : Nat) :
    Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | fuel + 1, v + 1 =>
    if v < nCut then assign.testBit v
    else
      let nd := (l2n[v + 1]?.getD 0#32).toNat
      let gate := ng.nodes.getD (nd - (ng.A + 1)) (0, 0)
      let v0 := (n2l[(gate.1 >>> 1).toNat]?.getD 0#32).toNat
      let v1 := (n2l[(gate.2 >>> 1).toNat]?.getD 0#32).toNat
      if _h0 : v0 < v + 1 then
        if _h1 : v1 < v + 1 then
          let b0 := xor (evalSimNodeAux ng n2l l2n nCut assign fuel v0) ((gate.1 &&& 1) != 0)
          let b1 := xor (evalSimNodeAux ng n2l l2n nCut assign fuel v1) ((gate.2 &&& 1) != 0)
          b0 && b1
        else false
      else false

/-- Recursive truth-table evaluation of local node `v` under `nCut`-bit cut assignment `assign`.
Local `0` evaluates to `false`; `1..nCut` evaluate to bits `0..nCut-1` of `assign`;
internal gates `nCut + 1 + i` evaluate their topological working-AIG AND gates. -/
def evalSimNode (ng : Aig) (n2l l2n : List (BitVec 32)) (nCut : Nat) (assign : Nat)
    (v : Nat) : Bool :=
  evalSimNodeAux ng n2l l2n nCut assign v v

/-- Truth-table evaluation of working-AIG literal `lit` under cut assignment `assign`. -/
def evalSimLit (ng : Aig) (n2l l2n : List (BitVec 32)) (nCut : Nat) (assign : Nat)
    (lit : UInt32) : Bool :=
  let v := (n2l[(lit >>> 1).toNat]?.getD 0#32).toNat
  xor (evalSimNode ng n2l l2n nCut assign v) ((lit &&& 1) != 0)

/-- Structural invariant linking `(ng, n2l, l2n, cone)` for exhaustive cut simulation. -/
structure SimCutOk (ng : Aig) (n2l l2n cone : List (BitVec 32)) (nCut nCone : Nat) : Prop where
  ng_wf : ng.Wf
  zero_l2n : l2n[0]? = some 0#32
  zero_n2l : n2l[0]? = some 0#32
  fwd_map : ∀ v, v < 1 + nCut + nCone →
    ∃ nd, l2n[v]? = some nd ∧ nd.toNat < ng.A + 1 + ng.nodes.size ∧
      n2l[nd.toNat]? = some (BitVec.ofNat 32 v)
  bwd_map : ∀ nd v, n2l[nd]? = some v → v.toNat < 1 + nCut + nCone →
    nd < 2 ^ 32 ∧ l2n[v.toNat]? = some (BitVec.ofNat 32 nd)
  gates_ok : ∀ i, i < nCone →
    ∃ nd gate v0 v1,
      cone[i]? = some nd ∧
      ng.A < nd.toNat ∧
      nd.toNat < ng.A + 1 + ng.nodes.size ∧
      l2n[1 + nCut + i]? = some nd ∧
      ng.nodes[nd.toNat - (ng.A + 1)]? = some gate ∧
      n2l[(gate.1 >>> 1).toNat]? = some v0 ∧ v0.toNat < 1 + nCut + i ∧
      n2l[(gate.2 >>> 1).toNat]? = some v1 ∧ v1.toNat < 1 + nCut + i

/-- Pack cut-input valuations `ng.evalNode ρ (l2n[1 + j])` (`j < k`) into a `Nat < 2^k`. -/
def simAssign (ng : Aig) (l2n : List (BitVec 32)) (ρ : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    simAssign ng l2n ρ k +
      (if ng.evalNode ρ (l2n[1 + k]?.getD 0#32).toNat then 2 ^ k else 0)

end
end Defs

/-! ## 2. Soundness Proofs -/

public section

/-- `simAssign ng l2n ρ k < 2^k` for all `k`. -/
theorem simAssign_lt (ng : Aig) (l2n : List (BitVec 32)) (ρ : Nat → Bool) :
    ∀ k, simAssign ng l2n ρ k < 2 ^ k
  | 0 => by simp [simAssign]
  | k + 1 => by
    have ih := simAssign_lt ng l2n ρ k
    unfold simAssign
    cases ng.evalNode ρ (l2n[1 + k]?.getD 0#32).toNat <;>
      simp [Nat.pow_succ] <;> omega

private theorem testBit_add_pow2_lt {a k j : Nat} (_ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k).testBit j = a.testBit j := by
  have hpow : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  rcases hpow with ⟨m, hm⟩
  have hdiv : (a + 2 ^ k) / 2 ^ j = a / 2 ^ j + m := by
    rw [hm, Nat.mul_comm (2 ^ j) m, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
  have hm_even : m % 2 = 0 := by
    have h2j1 : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases h2j1 with ⟨q, hq⟩
    have : 2 ^ j * m = 2 ^ j * (2 * q) := by
      rw [← hm, hq, Nat.pow_succ, Nat.mul_assoc]
    have hmq : m = 2 * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) this
    omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have : (a / 2 ^ j + m) % 2 = (a / 2 ^ j) % 2 := by omega
  simp [this]

private theorem testBit_add_pow2_self {a k : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit k = true := by
  have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt ha]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem testBit_lt_false {a k : Nat} (ha : a < 2 ^ k) :
    a.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha]

/-- Bit `j` of `simAssign ng l2n ρ k` equals `ng.evalNode ρ (l2n[1 + j])` for all `j < k`. -/
theorem simAssign_testBit (ng : Aig) (l2n : List (BitVec 32)) (ρ : Nat → Bool) :
    ∀ k j, j < k →
      (simAssign ng l2n ρ k).testBit j = ng.evalNode ρ (l2n[1 + j]?.getD 0#32).toNat
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    have hlt := simAssign_lt ng l2n ρ k
    unfold simAssign
    by_cases hjk : j = k
    · subst hjk
      cases hb : ng.evalNode ρ (l2n[1 + j]?.getD 0#32).toNat
      · simp [testBit_lt_false hlt]
      · simp [testBit_add_pow2_self hlt]
    · have hjk_lt : j < k := by omega
      have ih := simAssign_testBit ng l2n ρ k j hjk_lt
      cases hb : ng.evalNode ρ (l2n[1 + k]?.getD 0#32).toNat
      · simpa using ih
      · simp only [↓reduceIte, testBit_add_pow2_lt hlt hjk_lt]
        exact ih

private theorem evalSimNodeAux_fuel_irrel (ng : Aig) (n2l l2n : List (BitVec 32))
    (nCut assign : Nat) :
    ∀ fuel₁ fuel₂ v, v ≤ fuel₁ → v ≤ fuel₂ →
      evalSimNodeAux ng n2l l2n nCut assign fuel₁ v =
        evalSimNodeAux ng n2l l2n nCut assign fuel₂ v
  | f1, f2, 0, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, _ + 1, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _ + 1, _, h2 => absurd h2 (by omega)
  | f1 + 1, f2 + 1, v + 1, h1, h2 => by
    simp only [evalSimNodeAux]
    split
    · rfl
    · split
      · rename_i hv0
        split
        · rename_i hv1
          rw [evalSimNodeAux_fuel_irrel ng n2l l2n nCut assign f1 f2 _ (by omega) (by omega),
            evalSimNodeAux_fuel_irrel ng n2l l2n nCut assign f1 f2 _ (by omega) (by omega)]
        · rfl
      · rfl

theorem evalSimNode_zero (ng : Aig) (n2l l2n : List (BitVec 32)) (nCut assign : Nat) :
    evalSimNode ng n2l l2n nCut assign 0 = false := rfl

theorem evalSimNode_succ (ng : Aig) (n2l l2n : List (BitVec 32)) (nCut assign v : Nat) :
    evalSimNode ng n2l l2n nCut assign (v + 1) =
      if v < nCut then assign.testBit v
      else
        let nd := (l2n[v + 1]?.getD 0#32).toNat
        let gate := ng.nodes.getD (nd - (ng.A + 1)) (0, 0)
        let v0 := (n2l[(gate.1 >>> 1).toNat]?.getD 0#32).toNat
        let v1 := (n2l[(gate.2 >>> 1).toNat]?.getD 0#32).toNat
        if _h0 : v0 < v + 1 then
          if _h1 : v1 < v + 1 then
            let b0 := xor (evalSimNode ng n2l l2n nCut assign v0) ((gate.1 &&& 1) != 0)
            let b1 := xor (evalSimNode ng n2l l2n nCut assign v1) ((gate.2 &&& 1) != 0)
            b0 && b1
          else false
        else false := by
  unfold evalSimNode
  simp only [evalSimNodeAux]
  split
  · rfl
  · split
    · rename_i hv0
      split
      · rename_i hv1
        rw [evalSimNodeAux_fuel_irrel ng n2l l2n nCut assign v _ _ (by omega) (Nat.le_refl _),
          evalSimNodeAux_fuel_irrel ng n2l l2n nCut assign v _ _ (by omega) (Nat.le_refl _)]
      · rfl
    · rfl

/-- Strong induction over local indices `v < 1 + nCut + nCone`:
`evalSimNode ng n2l l2n nCut (simAssign ng l2n ρ nCut) v` equals
`ng.evalNode ρ (l2n[v]?.getD 0#32).toNat`. -/
theorem cut_sim_evalNode {ng : Aig} {n2l l2n cone : List (BitVec 32)} {nCut nCone : Nat}
    (h : SimCutOk ng n2l l2n cone nCut nCone) (ρ : Nat → Bool) :
    ∀ v, v < 1 + nCut + nCone →
      evalSimNode ng n2l l2n nCut (simAssign ng l2n ρ nCut) v =
        ng.evalNode ρ (l2n[v]?.getD 0#32).toNat := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv
    cases v with
    | zero =>
      simp only [evalSimNode_zero, h.zero_l2n, Option.getD_some]
      change false = ng.evalNode ρ 0
      rw [Aig.evalNode_zero]
    | succ u =>
      by_cases huc : u < nCut
      · simp only [evalSimNode_succ, huc, ↓reduceIte]
        rw [Nat.add_comm u 1]
        exact simAssign_testBit ng l2n ρ nCut u huc
      · let i := u - nCut
        have hi : i < nCone := by omega
        have hu_eq : 1 + nCut + i = u + 1 := by omega
        obtain ⟨nd, gate, v0, v1, _, hnd_gt, hnd_lt, hl2n_u, hgate, hn2l0, hv0_lt,
          hn2l1, hv1_lt⟩ := h.gates_ok i hi
        rw [hu_eq] at hl2n_u
        have hnd_get : (l2n[u + 1]?.getD 0#32).toNat = nd.toNat := by
          rw [hl2n_u]; rfl
        have hidx_lt : nd.toNat - (ng.A + 1) < ng.nodes.size := by omega
        have hgate_get : ng.nodes.getD (nd.toNat - (ng.A + 1)) (0, 0) = gate := by
          rw [Array.getD_eq_getD_getElem?, hgate]; rfl
        have hv0_get : (n2l[(gate.1 >>> 1).toNat]?.getD 0#32).toNat = v0.toNat := by
          rw [hn2l0]; rfl
        have hv1_get : (n2l[(gate.2 >>> 1).toNat]?.getD 0#32).toNat = v1.toNat := by
          rw [hn2l1]; rfl
        have hv0_lt' : v0.toNat < u + 1 := by omega
        have hv1_lt' : v1.toNat < u + 1 := by omega
        have hsim_unfold :
            evalSimNode ng n2l l2n nCut (simAssign ng l2n ρ nCut) (u + 1) =
              (xor (evalSimNode ng n2l l2n nCut (simAssign ng l2n ρ nCut) v0.toNat)
                  ((gate.1 &&& 1) != 0) &&
               xor (evalSimNode ng n2l l2n nCut (simAssign ng l2n ρ nCut) v1.toNat)
                  ((gate.2 &&& 1) != 0)) := by
          rw [evalSimNode_succ]
          simp only [huc, ↓reduceIte, hnd_get, hgate_get, hv0_get, hv1_get,
            hv0_lt', hv1_lt', ↓reduceDIte]
        have hnd_eq : ng.A + 1 + (nd.toNat - (ng.A + 1)) = nd.toNat := by omega
        have hg_ng : ng.evalNode ρ nd.toNat =
            (ng.evalLit ρ gate.1 && ng.evalLit ρ gate.2) := by
          rw [← hnd_eq]
          have hgn := Aig.evalNode_gate h.ng_wf ρ hidx_lt
          have hnode_eq : ng.nodes[nd.toNat - (ng.A + 1)]'hidx_lt = gate := by
            exact Option.some.inj (by rw [← Array.getElem?_eq_getElem hidx_lt, hgate])
          rw [hnode_eq] at hgn
          exact hgn
        obtain ⟨h0_bd, hl2n0⟩ := h.bwd_map _ _ hn2l0 (by omega)
        obtain ⟨h1_bd, hl2n1⟩ := h.bwd_map _ _ hn2l1 (by omega)
        have hih0 := ih v0.toNat hv0_lt' (by omega)
        have hih1 := ih v1.toNat hv1_lt' (by omega)
        rw [hl2n0, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0_bd] at hih0
        rw [hl2n1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_bd] at hih1
        rw [hsim_unfold, hih0, hih1, hnd_get, hg_ng]
        rfl

/-- Literal evaluation bridge: under `SimCutOk`, `evalSimLit` at `simAssign` equals
`ng.evalLit ρ` for any literal whose node is mapped in `n2l` to `< 1 + nCut + nCone`. -/
theorem cut_sim_evalLit {ng : Aig} {n2l l2n cone : List (BitVec 32)} {nCut nCone : Nat}
    (h : SimCutOk ng n2l l2n cone nCut nCone) (ρ : Nat → Bool)
    {lit : UInt32} {v : BitVec 32}
    (hmap : n2l[(lit >>> 1).toNat]? = some v) (hv : v.toNat < 1 + nCut + nCone) :
    evalSimLit ng n2l l2n nCut (simAssign ng l2n ρ nCut) lit = ng.evalLit ρ lit := by
  unfold evalSimLit Aig.evalLit
  rw [hmap, Option.getD_some]
  have hev := cut_sim_evalNode h ρ v.toNat hv
  obtain ⟨h_bd, hl2n⟩ := h.bwd_map _ _ hmap hv
  rw [hl2n, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h_bd] at hev
  dsimp only
  rw [hev]

/-- Main exhaustive cut-simulation soundness theorem (`cut_sim_sound`):
if `evalSimLit` agrees on `lhs` and `rhs` for all `assign < 2^nCut`, and both roots are mapped,
then `ng.evalLit ρ lhs = ng.evalLit ρ rhs` for every primary-input valuation `ρ`. -/
theorem cut_sim_sound {ng : Aig} {n2l l2n cone : List (BitVec 32)} {nCut nCone : Nat}
    (h : SimCutOk ng n2l l2n cone nCut nCone)
    {lhs rhs : UInt32} {vl vr : BitVec 32}
    (hl : n2l[(lhs >>> 1).toNat]? = some vl) (hvl : vl.toNat < 1 + nCut + nCone)
    (hr : n2l[(rhs >>> 1).toNat]? = some vr) (hvr : vr.toNat < 1 + nCut + nCone)
    (hsim : ∀ assign, assign < 2 ^ nCut →
      evalSimLit ng n2l l2n nCut assign lhs = evalSimLit ng n2l l2n nCut assign rhs) :
    ∀ ρ : Nat → Bool, ng.evalLit ρ lhs = ng.evalLit ρ rhs := by
  intro ρ
  rw [← cut_sim_evalLit h ρ hl hvl, ← cut_sim_evalLit h ρ hr hvr]
  exact hsim (simAssign ng l2n ρ nCut) (simAssign_lt ng l2n ρ nCut)

end

end LeanQbe.T.Examples.Cec.Model
