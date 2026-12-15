/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig

/-!
# Pure Soundness & Monotonicity Theorems for `Bitblast.Ref.Aig` (`Proofs.Lib.AigRefLemmas`)

Relocates the pure zero-axiom (`<= std3`, `0` sorry) prefix-monotonicity, evaluation, and
`pushNode`/`SliceDenotes` theorems out of `Bitblast/Ref/Aig.lean` so `Bitblast/Ref/` satisfies
strict `[P-Ref]` purity (`0` grandfathered `[P-Ref]` files repo-wide). Preserves the exact
`LeanQbe.T.Examples.Bitblast.Ref` / `Aig` namespace so callers require only an import line.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Ref

namespace Aig

public theorem extends_rfl (g : Aig) : g ≤ g :=
  ⟨rfl, Nat.le_refl _, fun _i h => Array.getElem?_eq_getElem h⟩

public theorem extends_trans {g₁ g₂ g₃ : Aig} (h12 : g₁ ≤ g₂) (h23 : g₂ ≤ g₃) : g₁ ≤ g₃ :=
  ⟨h12.1.trans h23.1, Nat.le_trans h12.2.1 h23.2.1, fun i hi => by
    have hi2 := Nat.lt_of_lt_of_le hi h12.2.1
    rw [h23.2.2 i hi2, ← Array.getElem?_eq_getElem hi2]; exact h12.2.2 i hi⟩

private theorem foldl_stepVal_size (gs : List (UInt32 × UInt32)) (acc : Array Bool) :
    (gs.foldl stepVal acc).size = acc.size + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
    rw [List.foldl_cons, List.length_cons, ih, stepVal, Array.size_push,
      Nat.add_right_comm, Nat.add_assoc]

public theorem evalNodes_size (g : Aig) (ρ : Nat → Bool) :
    (evalNodes g ρ).size = g.A + 1 + g.nodes.size := by
  rw [evalNodes, ← Array.foldl_toList, foldl_stepVal_size, initVals, Array.size_ofFn,
    Array.length_toList]

private theorem foldl_stepVal_getElem_lt (gs : List (UInt32 × UInt32)) (acc : Array Bool)
    {n : Nat} (hn : n < acc.size) :
    (gs.foldl stepVal acc)[n]'(foldl_stepVal_size gs acc ▸
      Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)) = acc[n]'hn := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (stepVal acc g) (by rw [stepVal, Array.size_push]; exact Nat.lt_succ_of_lt hn)]
    exact Array.getElem_push_lt hn

private theorem foldl_stepVal_prefix (gs1 gs2 : List (UInt32 × UInt32)) (acc : Array Bool)
    (hle : gs1.length ≤ gs2.length)
    (hpref : ∀ i (hi : i < gs1.length), gs2[i]'(Nat.lt_of_lt_of_le hi hle) = gs1[i])
    {n : Nat} (hn : n < acc.size + gs1.length) :
    (gs2.foldl stepVal acc)[n]'(foldl_stepVal_size gs2 acc ▸
      Nat.lt_of_lt_of_le hn (Nat.add_le_add_left hle _)) =
      (gs1.foldl stepVal acc)[n]'(foldl_stepVal_size gs1 acc ▸ hn) := by
  induction gs1 generalizing gs2 acc with
  | nil =>
    simp only [List.foldl_nil]
    exact foldl_stepVal_getElem_lt gs2 acc (Nat.add_zero acc.size ▸ hn)
  | cons g1 gs1 ih =>
    cases gs2 with
    | nil => exact absurd hle (Nat.not_succ_le_zero _)
    | cons g2 gs2 =>
      cases hpref 0 (Nat.zero_lt_succ _)
      simp only [List.foldl_cons, List.length_cons] at hle hn ⊢
      exact ih gs2 (stepVal acc g1) (Nat.le_of_succ_le_succ hle)
        (fun i hi => hpref (i + 1) (Nat.succ_lt_succ hi))
        (by rw [stepVal, Array.size_push, Nat.add_right_comm, Nat.add_assoc]; exact hn)

public theorem evalNode_extend {g g' : Aig} {ρ : Nat → Bool} (hext : g ≤ g')
    {n : Nat} (hn : n < g.A + 1 + g.nodes.size) :
    g'.evalNode ρ n = g.evalNode ρ n := by
  unfold evalNode evalNodes
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← hext.1]
  have hn1 : n < (g.nodes.toList.foldl stepVal (initVals g.A ρ)).size := by
    rw [foldl_stepVal_size, initVals, Array.size_ofFn, Array.length_toList]; exact hn
  have hn2 : n < (g'.nodes.toList.foldl stepVal (initVals g.A ρ)).size := by
    rw [foldl_stepVal_size, initVals, Array.size_ofFn, Array.length_toList]
    exact Nat.lt_of_lt_of_le hn (Nat.add_le_add_left hext.2.1 _)
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hn1, Array.getElem?_eq_getElem hn2,
    Option.getD_some, Option.getD_some]
  exact foldl_stepVal_prefix g.nodes.toList g'.nodes.toList (initVals g.A ρ)
    (by rw [Array.length_toList, Array.length_toList]; exact hext.2.1)
    (fun i hi => by
      have hi' : i < g.nodes.size := Array.length_toList ▸ hi
      have hmem := hext.2.2 i hi'
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi' hext.2.1), Option.some.injEq] at hmem
      exact hmem)
    (by rw [initVals, Array.size_ofFn, Array.length_toList]; exact hn)

public theorem evalLit_extend_node {g g' : Aig} {ρ : Nat → Bool} {l : UInt32}
    (hext : g ≤ g') (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    g'.evalLit ρ l = g.evalLit ρ l := by
  unfold evalLit; rw [evalNode_extend hext hl]

public theorem evalLit_extend {g g' : Aig} {ρ : Nat → Bool} {l : UInt32}
    (hext : g ≤ g') (hl : l.toNat < 2 * (g.A + 1 + g.nodes.size)) :
    g'.evalLit ρ l = g.evalLit ρ l :=
  evalLit_extend_node hext (by
    rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    exact Nat.div_lt_of_lt_mul hl)

private theorem evalNode_of_lt_init (g : Aig) (ρ : Nat → Bool) {n : Nat} (hn : n < g.A + 1) :
    g.evalNode ρ n = (if n == 0 then false else ρ n) := by
  unfold evalNode evalNodes
  rw [← Array.foldl_toList]
  have h0 : n < (initVals g.A ρ).size := by rw [initVals, Array.size_ofFn]; exact hn
  have hsz : n < (g.nodes.toList.foldl stepVal (initVals g.A ρ)).size :=
    foldl_stepVal_size _ _ ▸ Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
    foldl_stepVal_getElem_lt g.nodes.toList (initVals g.A ρ) h0]
  simp only [initVals, Array.getElem_ofFn]

public theorem evalNode_zero (g : Aig) (ρ : Nat → Bool) : g.evalNode ρ 0 = false :=
  evalNode_of_lt_init g ρ (Nat.zero_lt_succ _)

public theorem evalNode_atom (g : Aig) (ρ : Nat → Bool) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ g.A) :
    g.evalNode ρ n = ρ n := by
  rw [evalNode_of_lt_init g ρ (Nat.lt_succ_of_le h2), beq_false_of_ne (Nat.ne_of_gt h1)]
  rfl

private theorem evalNode_take_eq {g : Aig} {ρ : Nat → Bool} {k n : Nat}
    (hk : k ≤ g.nodes.size) (hn : n < g.A + 1 + k) :
    let gk : Aig := { A := g.A, nodes := g.nodes.take k }
    g.evalNode ρ n = gk.evalNode ρ n := by
  intro gk
  have hsz : gk.nodes.size = k := by
    change (g.nodes.take k).size = k
    rw [Array.take, Array.size_extract, Nat.min_eq_left hk, Nat.sub_zero]
  have hext : gk ≤ g :=
    ⟨rfl, hsz ▸ hk, fun i hi => by
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi (hsz ▸ hk))]
      simp only [gk, Array.take, Array.getElem_extract, Nat.zero_add]⟩
  exact evalNode_extend (ρ := ρ) hext (hsz.symm ▸ hn)

public theorem evalNode_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {i : Nat}
    (hi : i < g.nodes.size) :
    g.evalNode ρ (g.A + 1 + i) = (g.evalLit ρ g.nodes[i].1 && g.evalLit ρ g.nodes[i].2) := by
  rw [evalNode_take_eq (k := i + 1) (n := g.A + 1 + i) (Nat.succ_le_of_lt hi) (Nat.lt_succ_self _)]
  let gi : Aig := { A := g.A, nodes := g.nodes.take i }
  have hl1 : g.evalLit ρ g.nodes[i].1 = gi.evalLit ρ g.nodes[i].1 := by
    unfold evalLit; exact congrArg (· ^^ _) (evalNode_take_eq (Nat.le_of_lt hi) (hwf i hi).1)
  have hl2 : g.evalLit ρ g.nodes[i].2 = gi.evalLit ρ g.nodes[i].2 := by
    unfold evalLit; exact congrArg (· ^^ _) (evalNode_take_eq (Nat.le_of_lt hi) (hwf i hi).2)
  rw [hl1, hl2]
  have hsz_gi : (evalNodes gi ρ).size = g.A + 1 + i := by
    rw [evalNodes_size]
    change g.A + 1 + (g.nodes.take i).size = _
    rw [Array.take, Array.size_extract, Nat.min_eq_left (Nat.le_of_lt hi), Nat.sub_zero]
  have hfold : evalNodes { A := g.A, nodes := g.nodes.take (i + 1) } ρ =
      stepVal (evalNodes gi ρ) g.nodes[i] := by
    unfold evalNodes
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    simp only [gi, Array.take, Array.toList_extract, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero]
    rw [List.take_succ_eq_append_getElem (Array.length_toList ▸ hi), List.foldl_append]
    rfl
  unfold evalNode
  rw [hfold, stepVal, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Array.size_push, hsz_gi]; exact Nat.lt_succ_self _),
    Option.getD_some, Array.getElem_push]
  simp only [hsz_gi, Nat.lt_irrefl, ↓reduceDIte]
  rfl

@[simp] public theorem evalLit_zero (g : Aig) (ρ : Nat → Bool) : g.evalLit ρ 0 = false := by
  simp only [evalLit, show ((0 : UInt32) >>> 1).toNat = 0 from rfl, evalNode_zero]; rfl

@[simp] public theorem evalLit_one (g : Aig) (ρ : Nat → Bool) : g.evalLit ρ 1 = true := by
  simp only [evalLit, show ((1 : UInt32) >>> 1).toNat = 0 from rfl, evalNode_zero]; rfl

private theorem one_getLsbD_succ (k : Nat) : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
  change (1 : Nat).testBit (k + 1) = false
  rw [Nat.testBit_succ]; exact Nat.zero_testBit k

private theorem u32_and1_eq (l : UInt32) :
    (l &&& 1) = if l.toBitVec.getLsbD 0 then 1 else 0 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
  cases h : l.toBitVec.getLsbD 0 <;> cases k with
  | zero =>
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and, h]
    rfl
  | succ k =>
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and]
    change (l.toBitVec.getLsbD (k + 1) && (1#32 : BitVec 32).getLsbD (k + 1)) = _
    rw [one_getLsbD_succ, Bool.and_false]
    first | exact (one_getLsbD_succ k).symm | exact (Nat.zero_testBit _).symm

public theorem evalLit_xor_one (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    g.evalLit ρ (l ^^^ 1) = !(g.evalLit ρ l) := by
  have hlsr : ((l ^^^ 1) >>> 1) = (l >>> 1) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
    change ((l.toBitVec ^^^ 1#32) >>> (1 : Nat)).getLsbD k = (l.toBitVec >>> (1 : Nat)).getLsbD k
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
      Nat.add_comm 1 k, one_getLsbD_succ, Bool.xor_false]
  have hand : (((l ^^^ 1) &&& 1) != 0) = !((l &&& 1) != 0) := by
    rw [u32_and1_eq, u32_and1_eq, UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      show (1 : UInt32).toBitVec.getLsbD 0 = true from rfl]
    cases l.toBitVec.getLsbD 0 <;> rfl
  unfold evalLit
  rw [hlsr, hand]
  cases g.evalNode ρ (l >>> 1).toNat <;> cases ((l &&& 1) != 0) <;> rfl

public theorem pushNode_extends (g : Aig) (lhs rhs : UInt32) :
    g ≤ (g.pushNode lhs rhs).1 :=
  ⟨rfl, by rw [pushNode, Array.size_push]; exact Nat.le_succ _, fun i hi => by
    rw [pushNode, Array.getElem?_eq_getElem (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi),
      Array.getElem_push_lt hi]⟩

public theorem pushNode_wf {g : Aig} (hwf : g.Wf) {lhs rhs : UInt32}
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (g.pushNode lhs rhs).1.Wf := by
  intro i hi
  have hi' : i < g.nodes.size + 1 := by simpa only [pushNode, Array.size_push] using hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | heq
  · simp only [pushNode, Array.getElem_push_lt hlt]; exact hwf i hlt
  · subst heq; simp only [pushNode, Array.getElem_push_eq]; exact ⟨hl, hr⟩

public theorem pushNode_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {lhs rhs : UInt32}
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    let res := g.pushNode lhs rhs
    res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
  intro res
  have hwf' := pushNode_wf hwf hl hr
  have hext := pushNode_extends g lhs rhs
  have h2 : res.2.toNat = 2 * (g.A + 1 + g.nodes.size) := by
    simp only [res, pushNode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbound]
  have hlsr : (res.2 >>> 1).toNat = g.A + 1 + g.nodes.size := by
    rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  have hand : (res.2 &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (res.2 &&& 1).toNat = (0 : UInt32).toNat
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
      show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod, h2]
    exact Nat.mul_mod_right 2 _
  have hgate := evalNode_gate hwf' ρ (i := g.nodes.size)
    (by simp only [pushNode, Array.size_push]; exact Nat.lt_succ_self _)
  simp only [pushNode, Array.getElem_push_eq] at hgate
  conv => lhs; unfold evalLit; rw [hlsr, hand]
  have hres1 : res.1 = { A := g.A, nodes := g.nodes.push (lhs, rhs) } := rfl
  rw [hres1, hgate, ← hres1, evalLit_extend_node hext hl, evalLit_extend_node hext hr]
  exact Bool.xor_false _

end Aig

public theorem SliceDenotes.extend {g g' : Aig} {ρ : Nat → Bool} {ls : List UInt32} {w : Nat}
    {v : BitVec w} (hext : g ≤ g')
    (hbounds : ∀ l ∈ ls, (l >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hs : SliceDenotes g ρ ls v) :
    SliceDenotes g' ρ ls v := by
  refine ⟨hs.1, fun i hi => ?_⟩
  have hlen : i < ls.length := hs.1.symm ▸ hi
  have hmem : ls.getD i 0 ∈ ls := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen
  rw [Aig.evalLit_extend_node hext (hbounds _ hmem)]
  exact hs.2 i hi

end LeanQbe.T.Examples.Bitblast.Ref
