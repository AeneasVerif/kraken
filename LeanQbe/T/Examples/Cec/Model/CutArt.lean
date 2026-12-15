/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas

/-!
# Pure Cut-Cone AIG Semantics & Evaluation Soundness (`Cec.Model.CutArt`)

Pure mathematical semantics for extracting a self-contained local cut-cone AIG `gcut` from a
working AIG `ng` (`Bitblast.Ref.Aig` only, `0` ARiSCA imports, `0` C0/WP/Proof imports):
- `cutρ ng ρ l2n`: cut primary-input valuation induced by evaluating mapped working-AIG nodes
  `l2n k` under primary-input valuation `ρ`.
- `CutLitMapped φ l cl`: literal `l` in `ng` maps through partial node map `φ` to `cl` in `gcut`
  preserving polarity.
- `CutMapOk ng gcut φ l2n`: structural correspondence between `gcut` (`I = gcut.A`,
  `A = gcut.nodes.size`) and `ng` through partial inverse maps `(φ, l2n)` (`I = 0` legal).
- `cut_eval_sound`: `CutMapOk ng gcut φ l2n` implies `gcut.Wf` and exact literal evaluation
  preservation `gcut.evalLit (cutρ ng ρ l2n) cl = ng.evalLit ρ l` for every mapped literal.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Pure Cut-Cone Valuation, Literal Mapping & Correspondence Invariant -/

section Defs
@[expose] public section

/-- Cut-input valuation on `gcut` induced by evaluating working-AIG nodes `l2n k` under `ρ`. -/
def cutρ (ng : Aig) (ρ : Nat → Bool) (l2n : Nat → Nat) : Nat → Bool :=
  fun k => ng.evalNode ρ (l2n k)

/-- Pack local node index `v` and polarity bit of working literal `l` into a cut-cone literal. -/
def mapCutLit (v : Nat) (l : UInt32) : UInt32 :=
  (UInt32.ofNat v <<< 1) ||| (l &&& 1)

/-- Witness that working literal `l` maps under partial map `φ` to cut-cone literal `cl` with
identical polarity. -/
def CutLitMapped (φ : Nat → Option Nat) (l cl : UInt32) : Prop :=
  ∃ v : Nat,
    φ (l >>> 1).toNat = some v ∧
    (cl >>> 1).toNat = v ∧
    ((cl &&& 1) != 0) = ((l &&& 1) != 0)

/-- Structural soundness invariant relating extracted cut-cone AIG `gcut` to working AIG `ng` via
partial inverse maps `(φ, l2n)` (`0 ↦ 0`, cut PIs `1..gcut.A`, cone gates `gcut.A+1..`). -/
structure CutMapOk (ng gcut : Aig) (φ : Nat → Option Nat) (l2n : Nat → Nat) : Prop where
  ng_wf : ng.Wf
  zero_l2n : l2n 0 = 0
  zero_phi : φ 0 = some 0
  phi_l2n : ∀ k, k < gcut.A + 1 + gcut.nodes.size → φ (l2n k) = some k
  l2n_phi : ∀ nd k, φ nd = some k → k < gcut.A + 1 + gcut.nodes.size ∧ l2n k = nd
  gates_ok : ∀ j (hj : j < gcut.nodes.size),
    let nd := l2n (gcut.A + 1 + j)
    ∃ hnd : ng.A < nd ∧ nd - (ng.A + 1) < ng.nodes.size,
      let gate := ng.nodes[nd - (ng.A + 1)]'hnd.2
      let cgate := gcut.nodes[j]'hj
      (∃ v0, v0 < gcut.A + 1 + j ∧ φ (gate.1 >>> 1).toNat = some v0 ∧
        (cgate.1 >>> 1).toNat = v0 ∧ ((cgate.1 &&& 1) != 0) = ((gate.1 &&& 1) != 0)) ∧
      (∃ v1, v1 < gcut.A + 1 + j ∧ φ (gate.2 >>> 1).toNat = some v1 ∧
        (cgate.2 >>> 1).toNat = v1 ∧ ((cgate.2 &&& 1) != 0) = ((gate.2 &&& 1) != 0))

end
end Defs

/-! ## 2. Cut-Cone Well-Formedness & Evaluation Soundness Proofs -/

public section

theorem nat_two_mul_or_mod2 (v m : Nat) :
    (2 * v) ||| (m % 2) = 2 * v + m % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  | succ k =>
    simp only [Nat.testBit_succ]
    have hm : (m % 2) / 2 = 0 := by omega
    have hadd : (2 * v + m % 2) / 2 = v := by omega
    have h2v : (2 * v) / 2 = v := by omega
    rw [hm, hadd, h2v, Nat.zero_testBit, Bool.or_false]

/-- Packing `mapCutLit v l` with `v < 2^31` satisfies `CutLitMapped` whenever `φ` maps `l`'s node
to `v`. -/
theorem mapCutLit_mapped {φ : Nat → Option Nat} {l : UInt32} {v : Nat}
    (hφ : φ (l >>> 1).toNat = some v) (hv : v < 2 ^ 31) :
    CutLitMapped φ l (mapCutLit v l) := by
  have hshl : (UInt32.ofNat v <<< 1).toNat = 2 * v := by
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.mod_eq_of_lt (by omega : v < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega : v * 2 < 2 ^ 32)]
    omega
  have hand : (l &&& 1).toNat = l.toNat % 2 := by
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hval : (mapCutLit v l).toNat = 2 * v + l.toNat % 2 := by
    unfold mapCutLit
    rw [UInt32.toNat_or, hshl, hand, nat_two_mul_or_mod2]
  refine ⟨v, hφ, ?_, ?_⟩
  · rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one, hval]
    omega
  · have hbv : ((mapCutLit v l) &&& 1).toBitVec = (l &&& 1).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change ((mapCutLit v l) &&& 1).toNat = (l &&& 1).toNat
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hval, hand]
      omega
    have heq : (mapCutLit v l &&& 1) = (l &&& 1) := UInt32.eq_of_toBitVec_eq hbv
    rw [heq]

/-- Every cut-cone AIG satisfying `CutMapOk` is topologically well-formed (`gcut.Wf`). -/
theorem CutMapOk.cut_wf {ng gcut : Aig} {φ : Nat → Option Nat} {l2n : Nat → Nat}
    (h : CutMapOk ng gcut φ l2n) : gcut.Wf := by
  intro j hj
  obtain ⟨_, ⟨v0, hv0_lt, _, hc0_nd, _⟩, ⟨v1, hv1_lt, _, hc1_nd, _⟩⟩ := h.gates_ok j hj
  exact ⟨hc0_nd.symm ▸ hv0_lt, hc1_nd.symm ▸ hv1_lt⟩

/-- Strong induction over local node indices `k < gcut.A + 1 + gcut.nodes.size`: evaluating
node `k` in `gcut` under `cutρ ng ρ l2n` equals evaluating `l2n k` in `ng` under `ρ`. -/
theorem cut_evalNode_sound {ng gcut : Aig} {φ : Nat → Option Nat} {l2n : Nat → Nat}
    (h : CutMapOk ng gcut φ l2n) (ρ : Nat → Bool) :
    ∀ k, k < gcut.A + 1 + gcut.nodes.size →
      gcut.evalNode (cutρ ng ρ l2n) k = ng.evalNode ρ (l2n k) := by
  have hwf_cut : gcut.Wf := h.cut_wf
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [Aig.evalNode_zero, h.zero_l2n, Aig.evalNode_zero]
    · by_cases hkpi : k ≤ gcut.A
      · rw [Aig.evalNode_atom gcut (cutρ ng ρ l2n) (by omega) hkpi]
        rfl
      · let j := k - (gcut.A + 1)
        have hj : j < gcut.nodes.size := by omega
        have hk_eq : gcut.A + 1 + j = k := by omega
        obtain ⟨hnd, ⟨v0, hv0_lt, hφ0, hc0_nd, hc0_pol⟩, ⟨v1, hv1_lt, hφ1, hc1_nd, hc1_pol⟩⟩ :=
          h.gates_ok j hj
        have hnd1 : ng.A < l2n (gcut.A + 1 + j) := hnd.1
        have hnd_eq : ng.A + 1 + (l2n (gcut.A + 1 + j) - (ng.A + 1)) = l2n k := by
          rw [hk_eq] at hnd1 ⊢; omega
        have hg_cut : gcut.evalNode (cutρ ng ρ l2n) k =
            (gcut.evalLit (cutρ ng ρ l2n) (gcut.nodes[j]'hj).1 &&
             gcut.evalLit (cutρ ng ρ l2n) (gcut.nodes[j]'hj).2) := by
          rw [← hk_eq]
          exact Aig.evalNode_gate hwf_cut (cutρ ng ρ l2n) hj
        have hg_ng : ng.evalNode ρ (l2n k) =
            (ng.evalLit ρ (ng.nodes[l2n (gcut.A + 1 + j) - (ng.A + 1)]'hnd.2).1 &&
             ng.evalLit ρ (ng.nodes[l2n (gcut.A + 1 + j) - (ng.A + 1)]'hnd.2).2) := by
          rw [← hnd_eq]
          exact Aig.evalNode_gate h.ng_wf ρ hnd.2
        have hl0_eq : gcut.evalLit (cutρ ng ρ l2n) (gcut.nodes[j]'hj).1 =
            ng.evalLit ρ (ng.nodes[l2n (gcut.A + 1 + j) - (ng.A + 1)]'hnd.2).1 := by
          unfold Aig.evalLit
          rw [hc0_nd, hc0_pol, ih v0 (by omega) (by omega), (h.l2n_phi _ _ hφ0).2]
        have hl1_eq : gcut.evalLit (cutρ ng ρ l2n) (gcut.nodes[j]'hj).2 =
            ng.evalLit ρ (ng.nodes[l2n (gcut.A + 1 + j) - (ng.A + 1)]'hnd.2).2 := by
          unfold Aig.evalLit
          rw [hc1_nd, hc1_pol, ih v1 (by omega) (by omega), (h.l2n_phi _ _ hφ1).2]
        rw [hg_cut, hg_ng, hl0_eq, hl1_eq]

/-- Main cut-cone evaluation soundness theorem (`Cec.Model.cut_eval_sound`): `gcut` is well-formed
and every mapped working literal `l ↦ cl` evaluates identically in `gcut` under `cutρ ng ρ l2n`
and in `ng` under `ρ`. -/
theorem cut_eval_sound {ng gcut : Aig} {φ : Nat → Option Nat} {l2n : Nat → Nat}
    (h : CutMapOk ng gcut φ l2n) :
    gcut.Wf ∧
    ∀ (ρ : Nat → Bool) (l cl : UInt32),
      CutLitMapped φ l cl →
      gcut.evalLit (cutρ ng ρ l2n) cl = ng.evalLit ρ l := by
  refine ⟨h.cut_wf, fun ρ l cl hm => ?_⟩
  obtain ⟨v, hφ, hcl_nd, hcl_pol⟩ := hm
  have hv := h.l2n_phi _ _ hφ
  unfold Aig.evalLit
  rw [hcl_nd, hcl_pol, cut_evalNode_sound h ρ v hv.1, hv.2]

/-- Miter lifting corollary: equivalence of mapped output slices in `gcut` under all cut
valuations implies equivalence of the corresponding working-AIG literal pairs in `ng` under all
primary-input valuations `ρ`. -/
theorem cut_miter_equiv_of_gcut {ng gcut : Aig} {φ : Nat → Option Nat} {l2n : Nat → Nat}
    (h : CutMapOk ng gcut φ l2n)
    {lhs rhs lhsCut rhsCut : List UInt32} {w : Nat}
    (hl : lhs.length = w) (hr : rhs.length = w)
    (hlc : lhsCut.length = w) (hrc : rhsCut.length = w)
    (hml : ∀ j (hj : j < w), CutLitMapped φ (lhs[j]'(hl ▸ hj)) (lhsCut[j]'(hlc ▸ hj)))
    (hmr : ∀ j (hj : j < w), CutLitMapped φ (rhs[j]'(hr ▸ hj)) (rhsCut[j]'(hrc ▸ hj)))
    (heq : ∀ (ρ' : Nat → Bool) (j : Nat) (hj : j < w),
      gcut.evalLit ρ' (lhsCut[j]'(hlc ▸ hj)) = gcut.evalLit ρ' (rhsCut[j]'(hrc ▸ hj))) :
    ∀ (ρ : Nat → Bool) (j : Nat) (hj : j < w),
      ng.evalLit ρ (lhs[j]'(hl ▸ hj)) = ng.evalLit ρ (rhs[j]'(hr ▸ hj)) := by
  have hs := (cut_eval_sound h).2
  intro ρ j hj
  rw [← hs ρ _ _ (hml j hj), ← hs ρ _ _ (hmr j hj)]
  exact heq (cutρ ng ρ l2n) j hj

end

end LeanQbe.T.Examples.Cec.Model
