/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval
public import LeanQbe.T.Examples.GrindCheckers.CC.Wire
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
import Init.Omega
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# Pure Soundness Bridges for `CC01`, `LFK1`, `ORD1`, and `LIA B&B` (`SubCcLfkBridges`)

Pure `<= std3` semantic bridges connecting `sc_check_sub_cc`, `sc_check_sub_lfk`, and
`sc_check_sub_lia_bb` directly to `Sundance.Spec.StepSound`:
1. **`CC01` Universal-Sort Bridge:** constructs `CC.Context (fun _ => Option (Σ σ, M.Val σ))`
   so every node `u < n_cc` evaluates in `CC.evalNodesK` to `some ⟨0, evalDagNode prob M ρ map[u]⟩`,
   directly feeding `StepSound.subCc_clause_sound`.
2. **Int & Real DAG Evaluation Inversion:** `evalDagNode` lemmas for Int/Real literals, negation,
   add/sub/mul, pooled add, and comparisons (`le`/`lt`/`ge`/`gt`).
3. **Linear Expression Accumulator & Hypothesis Match:** exact additive conservation invariant
   for `sc_lin_accum_expr` and `sc_match_lfk_atom` over BOTH `Int` and any `[RealField R]`,
   plus constant tautology (`-c * v0 < 0`), `ORD1` edge translation, and `LFK1` `decodeHyps`
   prefix-to-list bridge.
4. **LIA Branch-and-Bound Split Tree:** `sc_match_bb_path_bound` + post-order DFS `BbTreeValid`
   step lemmas feeding `StepSound.liaBbTree_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

/-! ## 1. `CC01` Universal-Sort Context & Node Evaluation -/

/-- Build a `Lean.RArray α` from `f : Nat → α` covering indices `lo .. lo + n`. -/
def rarrayOfFnAux {α : Type} (f : Nat → α) (lo : Nat) : Nat → Lean.RArray α
  | 0 => .leaf (f lo)
  | n + 1 => .branch (lo + 1) (.leaf (f lo)) (rarrayOfFnAux f (lo + 1) n)

/-- Build a `Lean.RArray α` from `f : Nat → α` covering indices `0 .. n`. -/
def rarrayOfFn {α : Type} (f : Nat → α) (n : Nat) : Lean.RArray α :=
  rarrayOfFnAux f 0 n

/-- Universal single-carrier sort family for `CC01` (zero dependent casts). -/
abbrev CcUnivSorts {sig : Sig} (M : Model sig) : Nat → Type :=
  fun _ => Option (Σ σ : SmtSort, M.Val σ)

/-- Build a `CC.Context` for `(prob, M, ρ)` over `CcUnivSorts M`. -/
noncomputable def mkCcContext (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) : CC.Context (CcUnivSorts M) where
  atoms := rarrayOfFn
    (fun i => (⟨0, evalDagNode (probToDag prob) M ρ i⟩ : Σ s : Nat, CcUnivSorts M s))
    prob.nodes.size
  funs := rarrayOfFn
    (fun s =>
      { s0 := 0, s1 := 0, cod := 0
        fn1 := fun v0 => evalSymApply M s [v0]
        fn2 := fun v0 v1 => evalSymApply M s [v0, v1] })
    prob.syms.size

/-- Wire-level check performed by `sc_check_sub_cc` on one `CC01` node `u < n_cc`. -/
def CcNodeMatches (prob : SundanceProb) (ps mapWs : List (BitVec 32)) (u : Nat) : Prop :=
  let tid := (mapWs.getD u 0#32).toNat
  let tag := (ps.getD (6 + 4 * u) 0#32).toNat
  let csym := (ps.getD (6 + 4 * u + 1) 0#32).toNat
  let ca0 := (ps.getD (6 + 4 * u + 2) 0#32).toNat
  let ca1 := (ps.getD (6 + 4 * u + 3) 0#32).toNat
  tid < prob.nodes.size ∧
  ((tag = 0 ∧ csym = tid) ∨
   (tag = 1 ∧ ca0 < u ∧ csym < prob.syms.size ∧
     ∃ n, prob.nodes[tid]? = some n ∧ n.op = NodeOp.symApp.toUInt16 ∧ n.ar = .symApp ∧
       n.a1.toNat = 2 ∧ prob.pool[n.a0.toNat]? = some (UInt32.ofNat csym) ∧
       prob.pool[n.a0.toNat + 1]? = some (UInt32.ofNat (mapWs.getD ca0 0#32).toNat)) ∨
   (tag = 2 ∧ ca0 < u ∧ ca1 < u ∧ csym < prob.syms.size ∧
     ∃ n, prob.nodes[tid]? = some n ∧ n.op = NodeOp.symApp.toUInt16 ∧ n.ar = .symApp ∧
       n.a1.toNat = 3 ∧ prob.pool[n.a0.toNat]? = some (UInt32.ofNat csym) ∧
       prob.pool[n.a0.toNat + 1]? = some (UInt32.ofNat (mapWs.getD ca0 0#32).toNat) ∧
       prob.pool[n.a0.toNat + 2]? = some (UInt32.ofNat (mapWs.getD ca1 0#32).toNat)))

/-! ## 2. Arithmetic Contexts & Linear Expression Evaluation -/

/-- Extract the `Int` value of a DAG node (defaulting to `0` if not `.int`). -/
noncomputable def evalIntNode (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (tid : Nat) : Int :=
  match evalDagNode (probToDag prob) M ρ tid with
  | some ⟨.int, x⟩ => x
  | _ => 0

/-- Extract the `M.R` value of a DAG node (coercing `.int` nodes via `RealField.ofInt`,
defaulting to `0` otherwise). -/
noncomputable def evalRealNode (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (tid : Nat) : M.R :=
  letI : RealField M.R := M.realField
  match evalDagNode (probToDag prob) M ρ tid with
  | some ⟨.real, x⟩ => x
  | some ⟨.int, a⟩ => RealField.ofInt a
  | _ => 0

/-- Valid `SortKind` for a variable/term in an arithmetic sub-checker (`arithSort = 0`: `Int` only;
`arithSort = 1`: `Real` or `Int` coerced via `RealField.ofInt`). -/
def ArithSortKindOk (arithSort : Nat) (k : SortKind) : Prop :=
  if arithSort = 0 then k = .int else k = .real ∨ k = .int

/-- `LFK1` `Int` context from `vmap`: var `0` is `1 : Int`, var `v ≥ 1` is `evalIntNode vmap[v]`. -/
noncomputable def mkLfkIntCtx (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) : Lean.Grind.Linarith.Context Int :=
  rarrayOfFn
    (fun v => if v == 0 then (1 : Int) else evalIntNode prob M ρ (vmap.getD v 0).toNat)
    nVars

/-- `LFK1` `M.R` context from `vmap`: var `0` is `1`, var `v ≥ 1` is `evalRealNode vmap[v]`. -/
noncomputable def mkLfkRealCtx (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) : Lean.Grind.Linarith.Context M.R :=
  letI : RealField M.R := M.realField
  rarrayOfFn
    (fun v => if v == 0 then (1 : M.R) else evalRealNode prob M ρ (vmap.getD v 0).toNat)
    nVars

/-- `ORD1` `Int` context from `vmap` (`u` maps to `vmap[u + 1]`). -/
noncomputable def mkOrdIntCtx (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) : Lean.Grind.Linarith.Context Int :=
  rarrayOfFn (fun v => evalIntNode prob M ρ (vmap.getD (v + 1) 0).toNat) nVars

/-- `ORD1` `M.R` context from `vmap` (`u` maps to `vmap[u + 1]`). -/
noncomputable def mkOrdRealCtx (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) : Lean.Grind.Linarith.Context M.R :=
  rarrayOfFn (fun v => evalRealNode prob M ρ (vmap.getD (v + 1) 0).toNat) nVars

/-- Weighted accumulator sum `∑_{v < n} acc[v] • ctx.get v` over any `[IntModule α]`. -/
noncomputable def evalLinAcc {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (acc : List Int) (n : Nat) : α :=
  Linarith.sumRange (fun v => acc.getD v 0 • ctx.get v) n

/-- Weighted worklist sum `∑_{k < sp} sc_k • eval(tid_k)` over any `[IntModule α]`. -/
noncomputable def evalLinStack {α : Type} [Lean.Grind.IntModule α]
    (evalFn : Nat → α) (stk : List (Nat × Int)) : α :=
  stk.foldl (fun s p => s + p.2 • evalFn p.1) 0

/-- B&B path entry `(varTid, boundK, dir)` (`dir = 0`: `x ≤ k`, `dir = 1`: `k ≤ x`). -/
noncomputable def bbPathEntryProp (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (varTid : Nat) (boundK : Int) (dir : Nat) : Prop :=
  if dir == 0 then evalIntNode prob M ρ varTid ≤ boundK
  else boundK ≤ evalIntNode prob M ρ varTid

end -- @[expose] public section

public section

/-! ## 3. `CC01` Universal-Sort Evaluation & Clause Soundness -/

private theorem rarrayOfFnAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), lo ≤ i → i ≤ lo + n → (rarrayOfFnAux f lo n).get i = f i
  | 0, lo, i, hlo, hhi => by
    have : i = lo := by omega
    subst this; rfl
  | n + 1, lo, i, hlo, hhi => by
    unfold rarrayOfFnAux Lean.RArray.get
    by_cases heq : i = lo
    · subst heq
      have hb : (i + 1).ble i = false := by
        cases h : (i + 1).ble i
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp [hb]
    · have hb : (lo + 1).ble i = true := Nat.ble_eq_true_of_le (by omega)
      simp only [hb]
      exact rarrayOfFnAux_get f n (lo + 1) i (by omega) (by omega)

theorem rarrayOfFn_get {α : Type} (f : Nat → α) {n i : Nat} (hi : i ≤ n) :
    (rarrayOfFn f n).get i = f i :=
  rarrayOfFnAux_get f n 0 i (Nat.zero_le _) (by omega)

theorem evalDagNode_symApp_1 {prob : SundanceProb} (hwf : ProbDagWf prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {csym a0 : UInt32}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.symApp.toUInt16)
    (har : n.ar = .symApp) (ha1 : n.a1.toNat = 2)
    (hp0 : prob.pool[n.a0.toNat]? = some csym)
    (hp1 : prob.pool[n.a0.toNat + 1]? = some a0) :
    evalDagNode (probToDag prob) M ρ tid =
      evalSymApply M csym.toNat [evalDagNode (probToDag prob) M ρ a0.toNat] := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ⟨_, hsidLt, hchLt⟩ := hwf.1.2 tid hiSz n hn
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.1 hsidLt
  dsimp only [probToDag] at hσ
  have hltP : n.a0.toNat + 1 < prob.pool.size := by
    cases Nat.lt_or_ge (n.a0.toNat + 1) prob.pool.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hp1; cases hp1
  have hex : (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList = [a0] := by
    rw [ha1]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk0 : k = 0 := by simp at hk2; omega
    subst hk0
    simp only [Array.getElem_toList, Array.getElem_extract, Nat.add_zero, List.getElem_cons_zero]
    rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hp1; exact hp1
  have ha0Lt : a0.toNat < tid := by
    apply hchLt a0.toNat
    unfold dagNodeChildIds; rw [har]; simp only [probToDag]
    rw [hex]; simp only [ha1, show 1 ≤ 2 by decide, ↓reduceIte, List.mem_map]
    exact ⟨a0, List.mem_cons_self, rfl⟩
  rw [evalDagNode_symApp (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har (by omega)
    (by dsimp only [probToDag]; omega)]
  have hgd : ((probToDag prob).pool.getD n.a0.toNat 0).toNat = csym.toNat := by
    simp [probToDag, Array.getD_eq_getD_getElem?, hp0]
  have hex' : ((probToDag prob).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList =
      [a0] := hex
  rw [hgd, hex']
  simp only [List.map_cons, List.map_nil, ha0Lt, ↓reduceDIte]

theorem evalDagNode_symApp_2 {prob : SundanceProb} (hwf : ProbDagWf prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {csym a0 a1 : UInt32}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.symApp.toUInt16)
    (har : n.ar = .symApp) (ha1 : n.a1.toNat = 3)
    (hp0 : prob.pool[n.a0.toNat]? = some csym)
    (hp1 : prob.pool[n.a0.toNat + 1]? = some a0)
    (hp2 : prob.pool[n.a0.toNat + 2]? = some a1) :
    evalDagNode (probToDag prob) M ρ tid =
      evalSymApply M csym.toNat
        [evalDagNode (probToDag prob) M ρ a0.toNat,
         evalDagNode (probToDag prob) M ρ a1.toNat] := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ⟨_, hsidLt, hchLt⟩ := hwf.1.2 tid hiSz n hn
  obtain ⟨σ, hσ, _⟩ := resolveSort_of_dagWf hwf.1 hsidLt
  dsimp only [probToDag] at hσ
  have hltP2 : n.a0.toNat + 2 < prob.pool.size := by
    cases Nat.lt_or_ge (n.a0.toNat + 2) prob.pool.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hp2; cases hp2
  have hex : (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList = [a0, a1] := by
    rw [ha1]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk2' : k < 2 := by simpa using hk2
    simp only [Array.getElem_toList, Array.getElem_extract]
    match k with
    | 0 =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [Array.getElem?_eq_getElem (by omega : n.a0.toNat + 1 < prob.pool.size),
        Option.some.injEq] at hp1; exact hp1
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      have h2 := hp2
      rw [show n.a0.toNat + 2 = n.a0.toNat + 1 + 1 by omega] at h2
      rw [Array.getElem?_eq_getElem (by omega : n.a0.toNat + 1 + 1 < prob.pool.size),
        Option.some.injEq] at h2
      exact h2
  have hch : ∀ cid ∈ [a0, a1], cid.toNat < tid := by
    intro cid hcid
    apply hchLt cid.toNat
    unfold dagNodeChildIds; rw [har]; simp only [probToDag]
    rw [hex]; simp only [ha1, show 1 ≤ 3 by decide, ↓reduceIte, List.mem_map]
    exact ⟨cid, hcid, rfl⟩
  have ha0Lt : a0.toNat < tid := hch a0 (by simp)
  have ha1Lt : a1.toNat < tid := hch a1 (by simp)
  rw [evalDagNode_symApp (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har (by omega)
    (by dsimp only [probToDag]; omega)]
  have hgd : ((probToDag prob).pool.getD n.a0.toNat 0).toNat = csym.toNat := by
    simp [probToDag, Array.getD_eq_getD_getElem?, hp0]
  have hex' : ((probToDag prob).pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).toList =
      [a0, a1] := hex
  rw [hgd, hex']
  simp only [List.map_cons, List.map_nil, ha0Lt, ha1Lt, ↓reduceDIte]

/-- `CC.evalNodesLoopK` populates `tbl` with `some ⟨0, evalDagNode prob M ρ map[u]⟩` for all
`u < n_cc` when every node satisfies `CcNodeMatches`. -/
theorem cc_evalNodesLoopK_matches {prob : SundanceProb} (hwf : ProbDagWf prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    (ps mapWs : List (BitVec 32)) (nNodes : Nat)
    (hlen : 6 + 4 * nNodes ≤ ps.length)
    (hnLt : nNodes < 2 ^ 32)
    (hall : ∀ u < nNodes, CcNodeMatches prob ps mapWs u) :
    ∀ (rem idx : Nat) (tbl : CC.BinTrie (Option (Σ s' : Nat, CcUnivSorts M s'))),
      idx + rem = nNodes →
      (∀ u < idx, tbl.getK none u =
        some ⟨0, evalDagNode (probToDag prob) M ρ (mapWs.getD u 0#32).toNat⟩) →
      ∀ u < nNodes,
        (CC.evalNodesLoopK (mkCcContext prob M ρ) rem idx
          (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl).getK none u =
          some ⟨0, evalDagNode (probToDag prob) M ρ (mapWs.getD u 0#32).toNat⟩
  | 0, idx, tbl, hsum, hinv, u, hu => by
    have : u < idx := by omega
    exact hinv u this
  | rem + 1, idx, tbl, hsum, hinv, u, hu => by
    have hidxLt : idx < nNodes := by omega
    have hstep :
        CC.evalNodesLoopK (mkCcContext prob M ρ) (rem + 1) idx
          (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl =
        CC.evalNodesLoopK (mkCcContext prob M ρ) rem (idx + 1)
          (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * (idx + 1))))
          (CC.BinTrie.setK none
            (CC.evalNodeStepK (mkCcContext prob M ρ)
              (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) tbl)
            idx tbl) := by
      show CC.evalNodesLoopK (mkCcContext prob M ρ) rem (idx + 1)
        (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 128) _ = _
      rw [Linarith.shiftRight_add_eq,
        show 32 * (6 + 4 * idx) + 128 = 32 * (6 + 4 * (idx + 1)) by omega]
    rw [hstep]
    apply cc_evalNodesLoopK_matches hwf M ρ ps mapWs nNodes hlen hnLt hall rem (idx + 1) _
      (by omega)
    · intro j hj
      rw [CC.BinTrie.getK_setK none _ (by omega : idx < 2 ^ 32) j tbl]
      by_cases hje : j = idx
      · subst j; simp only [↓reduceIte]
        have hword : ∀ off, 6 + 4 * idx + off < ps.length →
            CC.w32 (Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx)))
              (32 * off)) = (ps.getD (6 + 4 * idx + off) 0#32).toNat := by
          intro off hoff
          rw [Linarith.shiftRight_add_eq,
            show 32 * (6 + 4 * idx) + 32 * off = 32 * (6 + 4 * idx + off) by omega]
          have hw := CC.w32_shiftRight_stream32 ps 0 (6 + 4 * idx + off) hoff
          simp only [Nat.mul_zero, Nat.add_zero] at hw
          rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some]
        have hw0 : CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) =
            (ps.getD (6 + 4 * idx) 0#32).toNat := by
          simpa using hword 0 (by omega)
        have hw1 := hword 1 (by omega)
        have hw2 := hword 2 (by omega)
        have hw3 := hword 3 (by omega)
        unfold CC.evalNodeStepK
        dsimp only
        rw [hw0, show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 32 =
            Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) (32 * 1) from rfl,
          hw1, show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 64 =
            Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) (32 * 2) from rfl,
          hw2, show Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) 96 =
            Nat.shiftRight (Nat.shiftRight (CC.stream32 ps) (32 * (6 + 4 * idx))) (32 * 3) from rfl,
          hw3]
        obtain ⟨htidLt, hmatch⟩ := hall idx hidxLt
        rcases hmatch with ⟨htag, hcsym⟩ | ⟨htag, hca0, hsymLt, n, hn, hop, har, ha1, hp0, hp1⟩ |
          ⟨htag, hca0, hca1, hsymLt, n, hn, hop, har, ha1, hp0, hp1, hp2⟩
        · simp only [htag, Nat.beq_refl]
          dsimp only [mkCcContext]
          rw [rarrayOfFn_get _ (by omega : (ps.getD (6 + 4 * idx + 1) 0#32).toNat ≤
            prob.nodes.size)]
          simp only [hcsym]
        · simp only [htag, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl]
          rw [hinv _ hca0]
          generalize hfn : (mkCcContext prob M ρ).funs.get
              (ps.getD (6 + 4 * idx + 1) 0#32).toNat = fn
          have hfeq : fn = CC.FunEntry.mk 0 0 0
              (fun v0 => evalSymApply M (ps.getD (6 + 4 * idx + 1) 0#32).toNat [v0])
              (fun v0 v1 => evalSymApply M (ps.getD (6 + 4 * idx + 1) 0#32).toNat [v0, v1]) :=
            hfn ▸ rarrayOfFn_get _ (by omega : (ps.getD (6 + 4 * idx + 1) 0#32).toNat ≤
              prob.syms.size)
          subst hfeq
          simp only [↓reduceDIte]
          have hsymU : (UInt32.ofNat (ps.getD (6 + 4 * idx + 1) 0#32).toNat).toNat =
              (ps.getD (6 + 4 * idx + 1) 0#32).toNat := by
            change _ % 2 ^ 32 = _
            exact Nat.mod_eq_of_lt (ps.getD (6 + 4 * idx + 1) 0#32).isLt
          have ha0U : (UInt32.ofNat
              (mapWs.getD (ps.getD (6 + 4 * idx + 2) 0#32).toNat 0#32).toNat).toNat =
              (mapWs.getD (ps.getD (6 + 4 * idx + 2) 0#32).toNat 0#32).toNat := by
            change _ % 2 ^ 32 = _
            exact Nat.mod_eq_of_lt (mapWs.getD _ 0#32).isLt
          rw [evalDagNode_symApp_1 hwf M ρ hn hop har ha1 hp0 hp1, hsymU, ha0U]
        · simp only [htag, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl]
          rw [hinv _ hca0, hinv _ hca1]
          generalize hfn : (mkCcContext prob M ρ).funs.get
              (ps.getD (6 + 4 * idx + 1) 0#32).toNat = fn
          have hfeq : fn = CC.FunEntry.mk 0 0 0
              (fun v0 => evalSymApply M (ps.getD (6 + 4 * idx + 1) 0#32).toNat [v0])
              (fun v0 v1 => evalSymApply M (ps.getD (6 + 4 * idx + 1) 0#32).toNat [v0, v1]) :=
            hfn ▸ rarrayOfFn_get _ (by omega : (ps.getD (6 + 4 * idx + 1) 0#32).toNat ≤
              prob.syms.size)
          subst hfeq
          simp only [↓reduceDIte]
          have hsymU : (UInt32.ofNat (ps.getD (6 + 4 * idx + 1) 0#32).toNat).toNat =
              (ps.getD (6 + 4 * idx + 1) 0#32).toNat := by
            change _ % 2 ^ 32 = _
            exact Nat.mod_eq_of_lt (ps.getD (6 + 4 * idx + 1) 0#32).isLt
          have ha0U : (UInt32.ofNat
              (mapWs.getD (ps.getD (6 + 4 * idx + 2) 0#32).toNat 0#32).toNat).toNat =
              (mapWs.getD (ps.getD (6 + 4 * idx + 2) 0#32).toNat 0#32).toNat := by
            change _ % 2 ^ 32 = _
            exact Nat.mod_eq_of_lt (mapWs.getD _ 0#32).isLt
          have ha1U : (UInt32.ofNat
              (mapWs.getD (ps.getD (6 + 4 * idx + 3) 0#32).toNat 0#32).toNat).toNat =
              (mapWs.getD (ps.getD (6 + 4 * idx + 3) 0#32).toNat 0#32).toNat := by
            change _ % 2 ^ 32 = _
            exact Nat.mod_eq_of_lt (mapWs.getD _ 0#32).isLt
          rw [evalDagNode_symApp_2 hwf M ρ hn hop har ha1 hp0 hp1 hp2, hsymU, ha0U, ha1U]
      · simp only [hje, ↓reduceIte]; exact hinv j (by omega)
    · exact hu

/-- Helper: `CC.eqsLoopLastK` holds when every `(eu, ev)` in `ps` has equal values in `vals`. -/
theorem cc_eqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat =
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.eqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    show vals.getK none (CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * base))) =
      vals.getK none (CC.w32 (CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base))))
    have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
    have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
    rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
        Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
      unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
    have hm := hall 0 (Nat.le_refl 0)
    simp only [Nat.mul_zero, Nat.add_zero] at hm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
      List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hm
  | c + 1, base, hlen, hall => by
    constructor
    · have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
      have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
      rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
          Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
        unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
      have hm := hall 0 (Nat.zero_le _)
      simp only [Nat.mul_zero, Nat.add_zero] at hm
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
        List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hm
    · rw [Linarith.shiftRight_add_eq, show 32 * base + 64 = 32 * (base + 2) by omega]
      apply cc_eqsLoopLastK_of_all vals ps c (base + 2) (by omega)
      intro k hk
      have := hall (k + 1) (by omega)
      rwa [show base + 2 * (k + 1) = base + 2 + 2 * k by omega,
           show base + 2 + 2 * k + 1 = base + 2 + 2 * k + 1 from rfl] at this

/-- Helper: `CC.diseqsLoopLastK` holds when every pair `(du, dv)` has distinct values in `vals`. -/
theorem cc_diseqsLoopLastK_of_all {Sorts : Nat → Type}
    (vals : CC.BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) :
    ∀ (c base : Nat), base + 2 * (c + 1) ≤ ps.length →
      (∀ k ≤ c, vals.getK none (ps.getD (base + 2 * k) 0#32).toNat ≠
        vals.getK none (ps.getD (base + 2 * k + 1) 0#32).toNat) →
      CC.diseqsLoopLastK vals c (Nat.shiftRight (CC.stream32 ps) (32 * base))
  | 0, base, hlen, hall => by
    show vals.getK none (CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * base))) ≠
      vals.getK none (CC.w32 (CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base))))
    have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
    have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
    rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
        Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
      unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
    have hm := hall 0 (Nat.le_refl 0)
    simp only [Nat.mul_zero, Nat.add_zero] at hm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
      List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hm
  | c + 1, base, hlen, hall => by
    constructor
    · have h0 := CC.w32_shiftRight_stream32 ps 0 base (by omega)
      have h1 := CC.w32_shiftRight_stream32 ps 0 (base + 1) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0 h1
      rw [h0, show CC.drop32 (Nat.shiftRight (CC.stream32 ps) (32 * base)) =
          Nat.shiftRight (CC.stream32 ps) (32 * (base + 1)) by
        unfold CC.drop32; rw [Linarith.shiftRight_add_eq]; congr 1, h1]
      have hm := hall 0 (Nat.zero_le _)
      simp only [Nat.mul_zero, Nat.add_zero] at hm
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : base < ps.length),
        List.getElem?_eq_getElem (by omega : base + 1 < ps.length)] using hm
    · rw [Linarith.shiftRight_add_eq, show 32 * base + 64 = 32 * (base + 2) by omega]
      apply cc_diseqsLoopLastK_of_all vals ps c (base + 2) (by omega)
      intro k hk
      have := hall (k + 1) (by omega)
      rwa [show base + 2 * (k + 1) = base + 2 + 2 * k by omega] at this

/-- End-to-end `sc_check_sub_cc` soundness bridge directly into `StepSound.subCc_clause_sound`. -/
theorem subCc_of_check {prob : SundanceProb} (hwf : ProbDagWf prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    (ps mapWs : List (BitVec 32)) (concl : TermId)
    (hvalid : CC.CcCheckValid ps)
    (hlen : ps.length = 6 + 4 * (ps.getD 1 0#32).toNat +
      2 * (ps.getD 2 0#32).toNat + 2 * (ps.getD 3 0#32).toNat)
    (hnPos : 0 < (ps.getD 1 0#32).toNat)
    (hnodes : ∀ u < (ps.getD 1 0#32).toNat, CcNodeMatches prob ps mapWs u)
    (heqs : ¬ evalBoolNode (probToDag prob) M ρ concl →
      ∀ k < (ps.getD 2 0#32).toNat,
        let eu := (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat + 2 * k) 0#32).toNat
        let ev := (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat + 2 * k + 1) 0#32).toNat
        eu < (ps.getD 1 0#32).toNat ∧ ev < (ps.getD 1 0#32).toNat ∧
        evalDagNode (probToDag prob) M ρ (mapWs.getD eu 0#32).toNat =
          evalDagNode (probToDag prob) M ρ (mapWs.getD ev 0#32).toNat)
    (hgoal : ¬ evalBoolNode (probToDag prob) M ρ concl →
      if 0 < (ps.getD 3 0#32).toNat then
        ∀ j < (ps.getD 3 0#32).toNat,
          let du := (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat +
            2 * (ps.getD 2 0#32).toNat + 2 * j) 0#32).toNat
          let dv := (ps.getD (6 + 4 * (ps.getD 1 0#32).toNat +
            2 * (ps.getD 2 0#32).toNat + 2 * j + 1) 0#32).toNat
          du < (ps.getD 1 0#32).toNat ∧ dv < (ps.getD 1 0#32).toNat ∧
          evalDagNode (probToDag prob) M ρ (mapWs.getD du 0#32).toNat ≠
            evalDagNode (probToDag prob) M ρ (mapWs.getD dv 0#32).toNat
      else
        let gl := (ps.getD 4 0#32).toNat
        let gr := (ps.getD 5 0#32).toNat
        gl < (ps.getD 1 0#32).toNat ∧ gr < (ps.getD 1 0#32).toNat ∧
        evalDagNode (probToDag prob) M ρ (mapWs.getD gl 0#32).toNat ≠
          evalDagNode (probToDag prob) M ρ (mapWs.getD gr 0#32).toNat) :
    evalBoolNode (probToDag prob) M ρ concl := by
  let ctx := mkCcContext prob M ρ
  have hwHdr : ∀ idx < 6, CC.w32 (Nat.shiftRight (CC.stream32 ps) (32 * idx)) =
      (ps.getD idx 0#32).toNat := by
    intro idx hi
    have hw := CC.w32_shiftRight_stream32 ps 0 idx (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hNN : CC.probNNodesK (CC.stream32 ps) = (ps.getD 1 0#32).toNat := by
    simpa [CC.probNNodesK] using hwHdr 1 (by decide)
  have hNE : CC.probNEqsK (CC.stream32 ps) = (ps.getD 2 0#32).toNat := by
    simpa [CC.probNEqsK] using hwHdr 2 (by decide)
  have hND : CC.probNDiseqsK (CC.stream32 ps) = (ps.getD 3 0#32).toNat := by
    simpa [CC.probNDiseqsK] using hwHdr 3 (by decide)
  have hGL : CC.probGoalLhsK (CC.stream32 ps) = (ps.getD 4 0#32).toNat := by
    simpa [CC.probGoalLhsK] using hwHdr 4 (by decide)
  have hGR : CC.probGoalRhsK (CC.stream32 ps) = (ps.getD 5 0#32).toNat := by
    simpa [CC.probGoalRhsK] using hwHdr 5 (by decide)
  have hevAll : ∀ u < (ps.getD 1 0#32).toNat,
      (CC.evalNodesK ctx (CC.stream32 ps)).getK none u =
        some ⟨0, evalDagNode (probToDag prob) M ρ (mapWs.getD u 0#32).toNat⟩ := by
    unfold CC.evalNodesK CC.probNodesStartK
    rw [hNN, show (192 : Nat) = 32 * (6 + 4 * 0) from rfl]
    exact cc_evalNodesLoopK_matches hwf M ρ ps mapWs (ps.getD 1 0#32).toNat (by omega)
      (ps.getD 1 0#32).isLt hnodes (ps.getD 1 0#32).toNat 0 .empty (by omega)
      (fun _ h => by omega)
  have hHyps : ¬ evalBoolNode (probToDag prob) M ρ concl →
      CC.hypsHoldK ctx (CC.stream32 ps) := by
    intro hnc
    unfold CC.hypsHoldK CC.probEqsStartK
    rw [hNE, hNN]
    cases hne : (ps.getD 2 0#32).toNat with
    | zero => trivial
    | succ c =>
      rw [show Nat.add 192 (Nat.mul 128 (ps.getD 1 0#32).toNat) =
          32 * (6 + 4 * (ps.getD 1 0#32).toNat) by
        change 192 + 128 * (ps.getD 1 0#32).toNat = _; omega]
      apply cc_eqsLoopLastK_of_all _ ps c (6 + 4 * (ps.getD 1 0#32).toNat) (by omega)
      intro k hk
      obtain ⟨heu, hev, heq⟩ := heqs hnc k (by omega)
      rw [hevAll _ heu, hevAll _ hev, heq]
  apply subCc_clause_sound (probToDag prob) M ρ ps ctx concl hvalid
  by_cases hnd : 0 < (ps.getD 3 0#32).toNat
  · apply Or.inl; refine ⟨hnd, fun hnc => ⟨hHyps hnc, ?_⟩⟩
    unfold CC.diseqsHoldK CC.probDiseqsStartK
    rw [hND, hNN, hNE]
    cases hnd' : (ps.getD 3 0#32).toNat with
    | zero => omega
    | succ c =>
      rw [show Nat.add 192 (Nat.add (Nat.mul 128 (ps.getD 1 0#32).toNat)
            (Nat.mul 64 (ps.getD 2 0#32).toNat)) =
          32 * (6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat) by
        change 192 + (128 * (ps.getD 1 0#32).toNat + 64 * (ps.getD 2 0#32).toNat) = _; omega]
      apply cc_diseqsLoopLastK_of_all _ ps c
        (6 + 4 * (ps.getD 1 0#32).toNat + 2 * (ps.getD 2 0#32).toNat) (by omega)
      intro j hj
      have hgj := hgoal hnc
      simp only [hnd, ↓reduceIte] at hgj
      obtain ⟨hdu, hdv, hne'⟩ := hgj j (by omega)
      rw [hevAll _ hdu, hevAll _ hdv]
      intro hEq; exact hne' (eq_of_heq (Sigma.mk.inj (Option.some.inj hEq)).2)
  · apply Or.inr; refine ⟨by omega, fun hnc => ⟨hHyps hnc, ?_⟩⟩
    have hgj := hgoal hnc
    simp only [hnd, ↓reduceIte] at hgj
    obtain ⟨hgl, hgr, hne'⟩ := hgj
    unfold CC.denoteGoalLhsK CC.denoteGoalRhsK
    rw [hGL, hGR, hevAll _ hgl, hevAll _ hgr]
    intro hEq; exact hne' (eq_of_heq (Sigma.mk.inj (Option.some.inj hEq)).2)

/-! ## 4. Int & Real Operator Evaluation & Linear Accumulator Conservation -/

theorem evalIntNode_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hi : sr.kind = .int) :
    evalDagNode (probToDag prob) M ρ tid = some ⟨.int, evalIntNode prob M ρ tid⟩ := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', σ, v, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  have : σ = .int := by
    have := resolveSort_kind_int hsr hi; rw [hσ, Option.some.injEq] at this; exact this
  subst this
  unfold evalIntNode; rw [hev]

theorem evalRealNode_of_typed {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hr : sr.kind = .real) :
    evalDagNode (probToDag prob) M ρ tid = some ⟨.real, evalRealNode prob M ρ tid⟩ := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', σ, v, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  have : σ = .real := by
    have := resolveSort_kind_real hsr hr; rw [hσ, Option.some.injEq] at this; exact this
  subst this
  unfold evalRealNode; rw [hev]

theorem evalRealNode_of_typed_int {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hi : sr.kind = .int) :
    letI : RealField M.R := M.realField
    evalRealNode prob M ρ tid = RealField.ofInt (evalIntNode prob M ρ tid) := by
  letI : RealField M.R := M.realField
  have hev := evalIntNode_of_typed hwf htyp M ρ hn hsr hi
  unfold evalRealNode; rw [hev]

theorem evalRealNode_toReal {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) (har : n.ar = .inline1)
    (hop : n.op = NodeOp.toReal.toUInt16) :
    evalRealNode prob M ρ tid = evalRealNode prob M ρ n.a0.toNat := by
  letI : RealField M.R := M.realField
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hty⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
  have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
  have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hty.1
  have hσ := resolveSort_kind_real hsr hty.2
  unfold evalRealNode
  rw [evalDagNode_inline1 (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt, hev0]
  rfl

theorem evalIntNode_lit_zero {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.intPos.toUInt16)
    (har : n.ar = .literal) (ha1 : n.a1.toNat = 0) (hle : n.a0.toNat ≤ prob.lits.size)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hi : sr.kind = .int) :
    evalIntNode prob M ρ tid = 0 := by
  have hσ := resolveSort_kind_int hsr hi
  have hle' : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by omega
  have hmag : decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat = 0 := by
    rw [ha1]; rfl
  unfold evalIntNode
  have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.int, (0 : Int)⟩ := by
    conv => lhs; unfold evalDagNode
    simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hle', hmag]
  rw [hev]

theorem evalIntNode_lit {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec} {w : UInt64}
    (hn : prob.nodes[tid]? = some n) (har : n.ar = .literal) (ha1 : n.a1.toNat = 1)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hi : sr.kind = .int)
    (hlit : prob.lits[n.a0.toNat]? = some w) :
    (n.op = NodeOp.intPos.toUInt16 → evalIntNode prob M ρ tid = (w.toNat : Int)) ∧
    (n.op = NodeOp.intNeg.toUInt16 → 0 < w.toNat →
      evalIntNode prob M ρ tid = -(w.toNat : Int)) := by
  have hσ := resolveSort_kind_int hsr hi
  have hle : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by
    cases Nat.lt_or_ge n.a0.toNat prob.lits.size with
    | inl h => omega
    | inr h => rw [Array.getElem?_eq_none h] at hlit; cases hlit
  have hmag : decodeLimbsNat prob.lits n.a0.toNat n.a1.toNat = w.toNat := by
    rw [ha1]; unfold decodeLimbsNat decodeLimbsNat
    simp [Array.getD_eq_getD_getElem?, hlit]
  constructor
  · intro hop
    unfold evalIntNode
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.int, (w.toNat : Int)⟩ := by
      conv => lhs; unfold evalDagNode
      simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hle, hmag]
    rw [hev]
  · intro hop hpos
    unfold evalIntNode
    have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.int, -(w.toNat : Int)⟩ := by
      conv => lhs; unfold evalDagNode
      simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hle, hmag, hpos]
    rw [hev]

theorem evalRealNode_lit_zero {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.realLit.toUInt16)
    (har : n.ar = .literal) (ha1 : n.a1.toNat = 0) (hle : n.a0.toNat ≤ prob.lits.size)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hr : sr.kind = .real) :
    letI : RealField M.R := M.realField
    evalRealNode prob M ρ tid = RealField.ofInt 0 := by
  letI : RealField M.R := M.realField
  have hσ := resolveSort_kind_real hsr hr
  have hle' : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by omega
  have hex : (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [] := by
    rw [ha1, Nat.add_zero]; simp
  have hdec : decodeRealLit? (R := M.R) prob.lits n.a0.toNat n.a1.toNat =
      some (RealField.ofInt 0) := by
    unfold decodeRealLit?
    simp only [hle', ↓reduceIte, hex, limbsToRat?, Option.map_some]
    congr 1
    rw [show (0 : Rat) = mkRat 0 1 by decide, RealField.ofRat_mkRat _ (by decide),
      RealField.fromNat_one, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one,
      Lean.Grind.Semiring.mul_one]
  unfold evalRealNode
  have hev : evalDagNode (probToDag prob) M ρ tid = some ⟨.real, RealField.ofInt 0⟩ := by
    conv => lhs; unfold evalDagNode
    simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hle', hdec]
  rw [hev]

theorem evalRealNode_lit_canon3 {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} {sr : SortRec} {hdr mag : UInt64}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.realLit.toUInt16)
    (har : n.ar = .literal) (ha1 : n.a1.toNat = 3)
    (hsr : prob.sorts[n.sortId.toNat]? = some sr) (hr : sr.kind = .real)
    (hl0 : prob.lits[n.a0.toNat]? = some hdr)
    (hl1 : prob.lits[n.a0.toNat + 1]? = some mag)
    (hl2 : prob.lits[n.a0.toNat + 2]? = some 1)
    (hhdr : hdr = 2 ∨ hdr = 3) (hmag : 0 < mag.toNat) :
    letI : RealField M.R := M.realField
    evalRealNode prob M ρ tid =
      RealField.ofInt (if hdr = 3 then -(mag.toNat : Int) else (mag.toNat : Int)) := by
  letI : RealField M.R := M.realField
  have hσ := resolveSort_kind_real hsr hr
  have hle : n.a0.toNat + n.a1.toNat ≤ prob.lits.size := by
    cases Nat.lt_or_ge (n.a0.toNat + 2) prob.lits.size with
    | inl h => omega
    | inr h => rw [Array.getElem?_eq_none h] at hl2; cases hl2
  have hex : (prob.lits.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList = [hdr, mag, 1] := by
    rw [ha1]
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have hk3 : k < 3 := by simpa using hk2
    simp only [Array.getElem_toList, Array.getElem_extract]
    match k with
    | 0 =>
      simp only [Nat.add_zero]
      rw [Array.getElem?_eq_getElem (by omega : n.a0.toNat < prob.lits.size),
        Option.some.injEq] at hl0; exact hl0
    | 1 =>
      rw [Array.getElem?_eq_getElem (by omega : n.a0.toNat + 1 < prob.lits.size),
        Option.some.injEq] at hl1; exact hl1
    | 2 =>
      rw [Array.getElem?_eq_getElem (by omega : n.a0.toNat + 2 < prob.lits.size),
        Option.some.injEq] at hl2; exact hl2
  have hmagNe0 : mag ≠ 0 := by intro h; subst h; simp at hmag
  have hmagPosNe : mag.toNat ≠ 0 := by omega
  have hdec : decodeRealLit? (R := M.R) prob.lits n.a0.toNat n.a1.toNat =
      some (RealField.ofInt (if hdr = 3 then -(mag.toNat : Int) else (mag.toNat : Int))) := by
    unfold decodeRealLit?
    simp only [hle, ↓reduceIte, hex]
    have hlr : limbsToRat? [hdr, mag, 1] =
        some (mkRat (if hdr = 3 then -(mag.toNat : Int) else (mag.toNat : Int)) 1) := by
      rcases hhdr with rfl | rfl <;>
        simp [limbsToRat?, splitAtExact, splitAtExactLoop, nonZeroTopLimbB, limbsToNat,
          hmagNe0, hmagPosNe]
    rw [hlr, Option.map_some]
    congr 1
    rw [RealField.ofRat_mkRat _ (by decide), RealField.fromNat_one,
      Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]
  unfold evalRealNode
  have hev : evalDagNode (probToDag prob) M ρ tid =
      some ⟨.real,
        RealField.ofInt (if hdr = 3 then -(mag.toNat : Int) else (mag.toNat : Int))⟩ := by
    conv => lhs; unfold evalDagNode
    simp [probToDag, hn, hop, NodeOp.ofUInt16?_toUInt16, hσ, har, hle, hdec]
  rw [hev]

/-- Linear-expression operator evaluation for `Int` (`neg`, `add`, `sub`, `mul`, pooled `add`). -/
theorem evalIntNode_ops {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) :
    (n.ar = .inline1 ∧ n.op = NodeOp.intNegOp.toUInt16 →
      evalIntNode prob M ρ tid = -evalIntNode prob M ρ n.a0.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intAdd.toUInt16 →
      evalIntNode prob M ρ tid =
        evalIntNode prob M ρ n.a0.toNat + evalIntNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intSub.toUInt16 →
      evalIntNode prob M ρ tid =
        evalIntNode prob M ρ n.a0.toNat - evalIntNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intMul.toUInt16 →
      evalIntNode prob M ρ tid =
        evalIntNode prob M ρ n.a0.toNat * evalIntNode prob M ρ n.a1.toNat) := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hi0 : sk0.kind = .int ∧ sr.kind = .int := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hi0.1
    have hσ := resolveSort_kind_int hsr hi0.2
    unfold evalIntNode
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt, hev0]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hi01 : sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hi01.1
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi01.2.1
    have hσ := resolveSort_kind_int hsr hi01.2.2
    unfold evalIntNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hi01 : sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hi01.1
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi01.2.1
    have hσ := resolveSort_kind_int hsr hi01.2.2
    unfold evalIntNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hi01 : sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hi01.1
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi01.2.1
    have hσ := resolveSort_kind_int hsr hi01.2.2
    unfold evalIntNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl

/-- Linear-expression operator evaluation for `Real` (`neg`, `add`, `sub`, `mul`). -/
theorem evalRealNode_ops {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) :
    letI : RealField M.R := M.realField
    (n.ar = .inline1 ∧ n.op = NodeOp.realNegOp.toUInt16 →
      evalRealNode prob M ρ tid = -evalRealNode prob M ρ n.a0.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.realAdd.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat + evalRealNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.realSub.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat - evalRealNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.realMul.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat * evalRealNode prob M ρ n.a1.toNat) := by
  letI : RealField M.R := M.realField
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hr0 : sk0.kind = .real ∧ sr.kind = .real := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalRealNode_of_typed hwf htyp M ρ hc0 hsk0 hr0.1
    have hσ := resolveSort_kind_real hsr hr0.2
    unfold evalRealNode
    rw [evalDagNode_inline1 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt, hev0]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hr01 : sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalRealNode_of_typed hwf htyp M ρ hc0 hsk0 hr01.1
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr01.2.1
    have hσ := resolveSort_kind_real hsr hr01.2.2
    unfold evalRealNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hr01 : sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalRealNode_of_typed hwf htyp M ρ hc0 hsk0 hr01.1
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr01.2.1
    have hσ := resolveSort_kind_real hsr hr01.2.2
    unfold evalRealNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl
  · rintro ⟨har, hop⟩
    rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcases⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    have hr01 : sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real := hcases
    have ha0Lt : n.a0.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have ha1Lt : n.a1.toNat < tid := (hwf.1.2 tid hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
    have hev0 := evalRealNode_of_typed hwf htyp M ρ hc0 hsk0 hr01.1
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr01.2.1
    have hσ := resolveSort_kind_real hsr hr01.2.2
    unfold evalRealNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har ha0Lt ha1Lt, hev0, hev1]
    rfl

/-- Linear-expression `Int` operators evaluated in `M.R` via `evalRealNode` (homomorphism of
`RealField.ofInt`). -/
theorem evalRealNode_int_ops {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) :
    letI : RealField M.R := M.realField
    (n.ar = .inline1 ∧ n.op = NodeOp.intNegOp.toUInt16 →
      evalRealNode prob M ρ tid = -evalRealNode prob M ρ n.a0.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intAdd.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat + evalRealNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intSub.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat - evalRealNode prob M ρ n.a1.toNat) ∧
    (n.ar = .inline2 ∧ n.op = NodeOp.intMul.toUInt16 →
      evalRealNode prob M ρ tid =
        evalRealNode prob M ρ n.a0.toNat * evalRealNode prob M ρ n.a1.toNat) := by
  letI : RealField M.R := M.realField
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  have hops := evalIntNode_ops hwf htyp M ρ hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨har, hop⟩
    rw [har] at hbody; obtain ⟨c0, hc0, sk0, hsk0, hty⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
    rw [evalRealNode_of_typed_int hwf htyp M ρ hn hsr hty.2,
      evalRealNode_of_typed_int hwf htyp M ρ hc0 hsk0 hty.1, hops.1 ⟨har, hop⟩, RealField.ofInt_neg]
  · rintro ⟨har, hop⟩
    rw [har] at hbody; obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hty⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
    rw [evalRealNode_of_typed_int hwf htyp M ρ hn hsr hty.2.2,
      evalRealNode_of_typed_int hwf htyp M ρ hc0 hsk0 hty.1,
      evalRealNode_of_typed_int hwf htyp M ρ hc1 hsk1 hty.2.1,
      hops.2.1 ⟨har, hop⟩, RealField.ofInt_add]
  · rintro ⟨har, hop⟩
    rw [har] at hbody; obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hty⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
    rw [evalRealNode_of_typed_int hwf htyp M ρ hn hsr hty.2.2,
      evalRealNode_of_typed_int hwf htyp M ρ hc0 hsk0 hty.1,
      evalRealNode_of_typed_int hwf htyp M ρ hc1 hsk1 hty.2.1,
      hops.2.2.1 ⟨har, hop⟩, RealField.ofInt_sub]
  · rintro ⟨har, hop⟩
    rw [har] at hbody; obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hty⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
    rw [evalRealNode_of_typed_int hwf htyp M ρ hn hsr hty.2.2,
      evalRealNode_of_typed_int hwf htyp M ρ hc0 hsk0 hty.1,
      evalRealNode_of_typed_int hwf htyp M ρ hc1 hsk1 hty.2.1,
      hops.2.2.2 ⟨har, hop⟩, RealField.ofInt_mul]

/-- Pooled `intAdd` evaluates to the sum of its children's `evalIntNode` values. -/
theorem evalIntNode_pooled_add {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.intAdd.toUInt16)
    (har : n.ar = .pooled) :
    evalIntNode prob M ρ tid =
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map
        (fun cid => evalIntNode prob M ρ cid.toNat)).foldr (· + ·) 0 := by
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hpool : sr.kind = .int ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .int := hcases
  have hchLt := (hwf.1.2 tid hiSz n hn).2.2
  let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
  have hmap : (ids.map fun cid =>
      if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none).mapM
      (castVal? .int) = some (ids.map fun cid => evalIntNode prob M ρ cid.toNat) := by
    have hstep : ∀ (l : List UInt32),
        (∀ cid ∈ l, cid.toNat < tid ∧
          evalDagNode (probToDag prob) M ρ cid.toNat =
            some ⟨.int, evalIntNode prob M ρ cid.toNat⟩) →
        (l.map fun cid =>
          if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none).mapM
          (castVal? .int) = some (l.map fun cid => evalIntNode prob M ρ cid.toNat) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c cs ih =>
        obtain ⟨hclt, hcev⟩ := hl c List.mem_cons_self
        have ihr := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, hclt, ↓reduceDIte, hcev, List.mapM_cons, castVal?,
          Option.bind_eq_bind, Option.bind_some, ihr]
        rfl
    apply hstep ids
    intro cid hcid
    rw [Array.mem_toList_iff] at hcid
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    obtain ⟨pk, hpk, ck, hck, sk, hsk, hki⟩ := hpool.2 k hkLt
    have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
      rw [Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
    rw [hpkEq]
    have hltI : pk.toNat < tid := by
      apply hchLt pk.toNat
      unfold dagNodeChildIds; rw [har]
      simp only [probToDag, List.mem_map]
      exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
    exact ⟨hltI, evalIntNode_of_typed hwf htyp M ρ hck hsk hki⟩
  have hσ := resolveSort_kind_int hsr hpool.1
  unfold evalIntNode
  rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
  change (match evalPooledOp (probToDag prob) M .intAdd .int _ (ids.map _) with
    | some ⟨.int, x⟩ => x | _ => 0) = _
  simp only [evalPooledOp, hmap, Option.map_some]
  suffices ∀ l : List Int, Ints.intAddN l = l.foldr (· + ·) 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => simp [Ints.intAddN, ih]

/-- Pooled `realAdd` evaluates to the sum of its children's `evalRealNode` values. -/
theorem evalRealNode_pooled_add {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : Nat} {n : NodeRec}
    (hn : prob.nodes[tid]? = some n) (hop : n.op = NodeOp.realAdd.toUInt16)
    (har : n.ar = .pooled) :
    letI : RealField M.R := M.realField
    evalRealNode prob M ρ tid =
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map
        (fun cid => evalRealNode prob M ρ cid.toNat)).foldr (· + ·) 0 := by
  letI : RealField M.R := M.realField
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨hpLe, hcases⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
  have hpool : sr.kind = .real ∧
      ∀ k < n.a1.toNat, ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .real := hcases
  have hchLt := (hwf.1.2 tid hiSz n hn).2.2
  let ids := (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList
  have hmap : (ids.map fun cid =>
      if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none).mapM
      (castVal? .real) = some (ids.map fun cid => evalRealNode prob M ρ cid.toNat) := by
    have hstep : ∀ (l : List UInt32),
        (∀ cid ∈ l, cid.toNat < tid ∧
          evalDagNode (probToDag prob) M ρ cid.toNat =
            some ⟨.real, evalRealNode prob M ρ cid.toNat⟩) →
        (l.map fun cid =>
          if _ : cid.toNat < tid then evalDagNode (probToDag prob) M ρ cid.toNat else none).mapM
          (castVal? .real) = some (l.map fun cid => evalRealNode prob M ρ cid.toNat) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c cs ih =>
        obtain ⟨hclt, hcev⟩ := hl c List.mem_cons_self
        have ihr := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, hclt, ↓reduceDIte, hcev, List.mapM_cons, castVal?,
          Option.bind_eq_bind, Option.bind_some, ihr]
        rfl
    apply hstep ids
    intro cid hcid
    rw [Array.mem_toList_iff] at hcid
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
    have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
    obtain ⟨pk, hpk, ck, hck, sk, hsk, hkr⟩ := hpool.2 k hkLt
    have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
      rw [Array.getElem_extract]
      have hltP : n.a0.toNat + k < prob.pool.size := by omega
      rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
    rw [hpkEq]
    have hltI : pk.toNat < tid := by
      apply hchLt pk.toNat
      unfold dagNodeChildIds; rw [har]
      simp only [probToDag, List.mem_map]
      exact ⟨pk, hpkEq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hk), rfl⟩
    exact ⟨hltI, evalRealNode_of_typed hwf htyp M ρ hck hsk hkr⟩
  have hσ := resolveSort_kind_real hsr hpool.1
  unfold evalRealNode
  rw [evalDagNode_pooled_other (probToDag prob) M ρ hn
    (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) hσ har hpLe (by decide) (by decide)]
  change (match evalPooledOp (probToDag prob) M .realAdd .real _ (ids.map _) with
    | some ⟨.real, x⟩ => x | some ⟨.int, a⟩ => RealField.ofInt a | _ => 0) = _
  simp only [evalPooledOp, hmap, Option.map_some]
  suffices ∀ l : List M.R, Reals.realAddN l = l.foldr (· + ·) 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => simp [Reals.realAddN, ih]

/-- Pooled `intAdd` evaluated in `M.R` via `evalRealNode`. -/
theorem evalRealNode_pooled_int_add {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : Nat} {n : NodeRec} (hn : prob.nodes[tid]? = some n)
    (hop : n.op = NodeOp.intAdd.toUInt16) (har : n.ar = .pooled) :
    letI : RealField M.R := M.realField
    evalRealNode prob M ρ tid =
      ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map
        (fun cid => evalRealNode prob M ρ cid.toNat)).foldr (· + ·) 0 := by
  letI : RealField M.R := M.realField
  have hiSz : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody
  obtain ⟨hpLe, hty⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
  rw [evalRealNode_of_typed_int hwf htyp M ρ hn hsr hty.1,
    evalIntNode_pooled_add hwf htyp M ρ hn hop har]
  have hfold : ∀ (l : List UInt32),
      (∀ cid ∈ l, evalRealNode prob M ρ cid.toNat =
        RealField.ofInt (evalIntNode prob M ρ cid.toNat)) →
      RealField.ofInt ((l.map fun cid => evalIntNode prob M ρ cid.toNat).foldr (· + ·) 0) =
        (l.map fun cid => evalRealNode prob M ρ cid.toNat).foldr (· + ·) 0 := by
    intro l hl
    induction l with
    | nil => exact RealField.ofInt_zero
    | cons c cs ih =>
      simp only [List.map_cons, List.foldr_cons, RealField.ofInt_add]
      rw [hl c List.mem_cons_self, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  apply hfold
  intro cid hcid
  rw [Array.mem_toList_iff] at hcid
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hcid
  have hkLt : k < n.a1.toNat := by simp only [Array.size_extract] at hk; omega
  obtain ⟨pk, hpk, ck, hck, sk, hsk, hki⟩ := hty.2 k hkLt
  have hpkEq : (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat))[k] = pk := by
    rw [Array.getElem_extract]
    have hltP : n.a0.toNat + k < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem hltP, Option.some.injEq] at hpk; exact hpk
  rw [hpkEq]
  exact evalRealNode_of_typed_int hwf htyp M ρ hck hsk hki

/-- Arithmetic comparison evaluation (`intLe`/`intLt`/`intGe`/`intGt`/`eq` on `Int`). -/
theorem evalBoolNode_int_cmp {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n c0 : NodeRec} {sk0 : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hi0 : sk0.kind = .int) :
    (n.op = NodeOp.intLe.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalIntNode prob M ρ n.a0.toNat ≤ evalIntNode prob M ρ n.a1.toNat)) ∧
    (n.op = NodeOp.intLt.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalIntNode prob M ρ n.a0.toNat < evalIntNode prob M ρ n.a1.toNat)) ∧
    (n.op = NodeOp.intGe.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalIntNode prob M ρ n.a1.toNat ≤ evalIntNode prob M ρ n.a0.toNat)) ∧
    (n.op = NodeOp.intGt.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalIntNode prob M ρ n.a1.toNat < evalIntNode prob M ρ n.a0.toNat)) ∧
    (n.op = NodeOp.eq.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalIntNode prob M ρ n.a0.toNat = evalIntNode prob M ρ n.a1.toNat)) := by
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat :=
    (hwf.1.2 tid.toNat hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat :=
    (hwf.1.2 tid.toNat hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', sk1, hsk0', hsk1, hcases⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hev0 := evalIntNode_of_typed hwf htyp M ρ hc0 hsk0 hi0
  have hcmp : ∀ (op : NodeOp),
      (op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt) → n.op = op.toUInt16 →
      sk1.kind = .int ∧ sr.kind = .bool := by
    intro op hop' hop
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    rcases hop' with rfl | rfl | rfl | rfl <;> exact ⟨hcases.2.1, hcases.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    obtain ⟨hi1, hb⟩ := hcmp .intLe (Or.inl rfl) hop
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hi1, hb⟩ := hcmp .intLt (Or.inr (Or.inl rfl)) hop
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hi1, hb⟩ := hcmp .intGe (Or.inr (Or.inr (Or.inl rfl))) hop
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hi1, hb⟩ := hcmp .intGt (Or.inr (Or.inr (Or.inr rfl))) hop
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 hsk1 hi1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    have heqS : c0.sortId = c1.sortId := by
      rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1
    have hev1 := evalIntNode_of_typed hwf htyp M ρ hc1 (by rwa [← heqS]) hi0
    rw [evalBoolNode_eq_iff hwf htyp M ρ hn hop har, hev0, hev1]
    constructor
    · intro h; exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    · intro h; rw [h]

/-- Arithmetic comparison evaluation (`realLe`/`realLt`/`realGe`/`realGt`/`eq` on `M.R`). -/
theorem evalBoolNode_real_cmp {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M) {tid : TermId} {n c0 : NodeRec} {sk0 : SortRec}
    (hn : prob.nodes[tid.toNat]? = some n) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0) (hr0 : sk0.kind = .real) :
    letI : RealField M.R := M.realField
    (n.op = NodeOp.realLe.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalRealNode prob M ρ n.a0.toNat ≤ evalRealNode prob M ρ n.a1.toNat)) ∧
    (n.op = NodeOp.realLt.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalRealNode prob M ρ n.a0.toNat < evalRealNode prob M ρ n.a1.toNat)) ∧
    (n.op = NodeOp.realGe.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalRealNode prob M ρ n.a1.toNat ≤ evalRealNode prob M ρ n.a0.toNat)) ∧
    (n.op = NodeOp.realGt.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalRealNode prob M ρ n.a1.toNat < evalRealNode prob M ρ n.a0.toNat)) ∧
    (n.op = NodeOp.eq.toUInt16 →
      (evalBoolNode (probToDag prob) M ρ tid ↔
        evalRealNode prob M ρ n.a0.toNat = evalRealNode prob M ρ n.a1.toNat)) := by
  letI : RealField M.R := M.realField
  have hiSz : tid.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge tid.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hn; cases hn
  have ha0Lt : n.a0.toNat < tid.toNat :=
    (hwf.1.2 tid.toNat hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
  have ha1Lt : n.a1.toNat < tid.toNat :=
    (hwf.1.2 tid.toNat hiSz n hn).2.2 _ (by simp [dagNodeChildIds, har])
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid.toNat hiSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', sk1, hsk0', hsk1, hcases⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  have hev0 := evalRealNode_of_typed hwf htyp M ρ hc0 hsk0 hr0
  have hcmp : ∀ (op : NodeOp),
      (op = .realLe ∨ op = .realLt ∨ op = .realGe ∨ op = .realGt) → n.op = op.toUInt16 →
      sk1.kind = .real ∧ sr.kind = .bool := by
    intro op hop' hop
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases
    rcases hop' with rfl | rfl | rfl | rfl <;> exact ⟨hcases.2.1, hcases.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    obtain ⟨hr1, hb⟩ := hcmp .realLe (Or.inl rfl) hop
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hr1, hb⟩ := hcmp .realLt (Or.inr (Or.inl rfl)) hop
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hr1, hb⟩ := hcmp .realGe (Or.inr (Or.inr (Or.inl rfl))) hop
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    obtain ⟨hr1, hb⟩ := hcmp .realGt (Or.inr (Or.inr (Or.inr rfl))) hop
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 hsk1 hr1
    unfold evalBoolNode
    rw [evalDagNode_inline2 (probToDag prob) M ρ hn
      (by rw [hop]; exact NodeOp.ofUInt16?_toUInt16 _) (resolveSort_kind_bool hsr hb)
      har ha0Lt ha1Lt,
      hev0, hev1]; rfl
  · intro hop
    have heqS : c0.sortId = c1.sortId := by
      rw [hop, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.1
    have hev1 := evalRealNode_of_typed hwf htyp M ρ hc1 (by rwa [← heqS]) hr0
    rw [evalBoolNode_eq_iff hwf htyp M ρ hn hop har, hev0, hev1]
    constructor
    · intro h; exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    · intro h; rw [h]

/-! ## 5. Generic Linear Accumulator Algebra (`Int` & `[RealField R]`) -/

private theorem sumRange_congr {α : Type} [Lean.Grind.IntModule α] (f g : Nat → α) :
    ∀ n, (∀ i < n, f i = g i) → Linarith.sumRange f n = Linarith.sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Linarith.sumRange, h n (Nat.lt_succ_self n),
      sumRange_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem sumRange_zero' {α : Type} [Lean.Grind.IntModule α] (f : Nat → α) :
    ∀ n, (∀ i < n, f i = 0) → Linarith.sumRange f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Linarith.sumRange, h n (Nat.lt_succ_self n), Lean.Grind.AddCommMonoid.add_zero]
    exact sumRange_zero' f n (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem sumRange_update_add {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (acc : List Int) (v : Nat) (d : Int) :
    ∀ n, v < n → n ≤ acc.length →
      evalLinAcc ctx (acc.set v (acc.getD v 0 + d)) n =
        evalLinAcc ctx acc n + d • ctx.get v
  | 0, hv, _ => by omega
  | n + 1, hv, hle => by
    unfold evalLinAcc at *
    simp only [Linarith.sumRange]
    by_cases hvn : v = n
    · subst hvn
      have hpre : Linarith.sumRange
          (fun i => (acc.set v (acc.getD v 0 + d)).getD i 0 • ctx.get i) v =
          Linarith.sumRange (fun i => acc.getD i 0 • ctx.get i) v := by
        apply sumRange_congr
        intro i hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_lt hi).symm]
      have hget : (acc.set v (acc.getD v 0 + d)).getD v 0 = acc.getD v 0 + d := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : v < acc.length)]
      rw [hpre, hget, Lean.Grind.IntModule.add_zsmul, Lean.Grind.AddCommMonoid.add_assoc]
    · have hvLt : v < n := by omega
      have hget : (acc.set v (acc.getD v 0 + d)).getD n 0 = acc.getD n 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hvn]
      have hih := sumRange_update_add ctx acc v d n hvLt (by omega)
      unfold evalLinAcc at hih
      rw [hih, hget]
      rw [Lean.Grind.AddCommMonoid.add_assoc,
        Lean.Grind.AddCommMonoid.add_comm (d • ctx.get v) (acc.getD n 0 • ctx.get n),
        ← Lean.Grind.AddCommMonoid.add_assoc]

theorem evalLinAcc_zero {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (acc : List Int) (n : Nat)
    (hz : ∀ v < n, acc.getD v 0 = 0) : evalLinAcc ctx acc n = 0 := by
  unfold evalLinAcc
  exact sumRange_zero' _ n (fun v hv => by rw [hz v hv, Lean.Grind.IntModule.zero_zsmul])

theorem evalLinAcc_subtract_terms {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (nVars : Nat) :
    ∀ (ts : List Linarith.LinTerm) (acc : List Int),
      nVars ≤ acc.length →
      (∀ t ∈ ts, t.var < nVars) →
      let acc' := ts.foldl (fun a t => a.set t.var (a.getD t.var 0 + (-t.coeff))) acc
      evalLinAcc ctx acc' nVars + Linarith.denoteTerms ctx ts = evalLinAcc ctx acc nVars
  | [], acc, _, _ => by
    simp [Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero]
  | t :: ts, acc, hlen, hvars => by
    have htLt : t.var < nVars := hvars t List.mem_cons_self
    have hrest := evalLinAcc_subtract_terms ctx nVars ts
      (acc.set t.var (acc.getD t.var 0 + (-t.coeff)))
      (by simp [hlen]) (fun x hx => hvars x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons, Linarith.denoteTerms] at hrest ⊢
    have hupd := sumRange_update_add ctx acc t.var (-t.coeff) nVars htLt hlen
    rw [hupd] at hrest
    have hinv : evalLinAcc ctx
        (ts.foldl (fun a t => a.set t.var (a.getD t.var 0 + -t.coeff))
          (acc.set t.var (acc.getD t.var 0 + -t.coeff))) nVars +
        Linarith.denoteTerms ctx ts + t.coeff • ctx.get t.var = evalLinAcc ctx acc nVars := by
      rw [hrest, Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.IntModule.neg_zsmul,
        Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero]
    rw [← hinv]
    rw [Lean.Grind.AddCommMonoid.add_comm (t.coeff • ctx.get t.var),
      Lean.Grind.AddCommMonoid.add_assoc]

/-- Constant tautology hypothesis `(-c) • v0 < 0` (`c > 0`, `v0 = 1`) holds over `Int` and `M.R`. -/
theorem lfk_const_taut_int {ctx : Lean.Grind.Linarith.Context Int} (h0 : ctx.get 0 = 1)
    {c : Int} (hneg : c < 0) :
    Linarith.LinHyp.holds ctx ⟨.lt, [⟨0, c⟩]⟩ := by
  simp only [Linarith.LinHyp.holds, Linarith.denoteTerms, h0]
  change c * 1 + 0 < 0; omega

theorem lfk_const_taut_real {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R} (h0 : ctx.get 0 = 1)
    {c : Int} (hneg : c < 0) :
    Linarith.LinHyp.holds ctx ⟨.lt, [⟨0, c⟩]⟩ := by
  simp only [Linarith.LinHyp.holds, Linarith.denoteTerms, h0, Lean.Grind.AddCommMonoid.add_zero]
  have hsmul : c • (1 : R) = RealField.ofInt c := by
    rw [Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Semiring.mul_one]; rfl
  rw [hsmul, ← RealField.ofInt_zero (R := R)]
  exact RealField.ofInt_lt_iff.mpr hneg

/-- `ORD1` single-edge bridge: if the synthesized `LFK1` hypothesis
`[(u + 1, 1), (v + 1, -1), (0, -k)] ≤ 0` holds in `lfkCtx`, then `ordCtx u ≤ ordCtx v + k`. -/
theorem ord_edge_of_lfk_hyp_int {lfkCtx ordCtx : Lean.Grind.Linarith.Context Int}
    {u v : Nat} {k : Int}
    (h0 : lfkCtx.get 0 = 1) (hu : lfkCtx.get (u + 1) = ordCtx.get u)
    (hv : lfkCtx.get (v + 1) = ordCtx.get v)
    (hh : Linarith.LinHyp.holds lfkCtx ⟨.le, [⟨u + 1, 1⟩, ⟨v + 1, -1⟩, ⟨0, -k⟩]⟩) :
    ordCtx.get u ≤ ordCtx.get v + @Int.cast Int Lean.Grind.Ring.intCast k := by
  simp only [Linarith.LinHyp.holds, Linarith.denoteTerms, h0, hu, hv] at hh
  change (1 : Int) * ordCtx.get u + ((-1 : Int) * ordCtx.get v + ((-k) * 1 + 0)) ≤ 0 at hh
  change ordCtx.get u ≤ ordCtx.get v + k
  omega

theorem ord_edge_of_lfk_hyp_real {R : Type} [RealField R]
    {lfkCtx ordCtx : Lean.Grind.Linarith.Context R}
    {u v : Nat} {k : Int}
    (h0 : lfkCtx.get 0 = 1) (hu : lfkCtx.get (u + 1) = ordCtx.get u)
    (hv : lfkCtx.get (v + 1) = ordCtx.get v)
    (hh : Linarith.LinHyp.holds lfkCtx ⟨.le, [⟨u + 1, 1⟩, ⟨v + 1, -1⟩, ⟨0, -k⟩]⟩) :
    ordCtx.get u ≤ ordCtx.get v + @Int.cast R Lean.Grind.Ring.intCast k := by
  simp only [Linarith.LinHyp.holds, Linarith.denoteTerms, h0, hu, hv,
    Lean.Grind.AddCommMonoid.add_zero, Lean.Grind.IntModule.one_zsmul,
    Lean.Grind.IntModule.neg_zsmul] at hh
  have hk : k • (1 : R) = @Int.cast R Lean.Grind.Ring.intCast k := by
    rw [Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Semiring.mul_one]
  rw [hk] at hh
  have h1 := Lean.Grind.OrderedAdd.add_le_left hh
    (ordCtx.get v + @Int.cast R Lean.Grind.Ring.intCast k)
  rw [Lean.Grind.AddCommMonoid.zero_add] at h1
  have hcancel : ordCtx.get u + (-ordCtx.get v + -@Int.cast R Lean.Grind.Ring.intCast k) +
      (ordCtx.get v + @Int.cast R Lean.Grind.Ring.intCast k) = ordCtx.get u := by
    rw [Lean.Grind.AddCommMonoid.add_assoc,
      Lean.Grind.AddCommMonoid.add_assoc (-ordCtx.get v),
      ← Lean.Grind.AddCommMonoid.add_assoc (-@Int.cast R Lean.Grind.Ring.intCast k),
      Lean.Grind.AddCommMonoid.add_comm (-@Int.cast R Lean.Grind.Ring.intCast k) (ordCtx.get v),
      Lean.Grind.AddCommMonoid.add_assoc (ordCtx.get v),
      Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero,
      Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero]
  rwa [hcancel] at h1

/-- Final `sc_match_lfk_atom` conclusion bridge over `Int`. -/
theorem lfk_atom_holds_of_acc_zero_int {ctx : Lean.Grind.Linarith.Context Int}
    {ts : List Linarith.LinTerm} {hkind : Linarith.HypKind} {a b : Int} {rel tight : Nat}
    (hrel : (rel = 0 ∧ a ≤ b) ∨ (rel = 1 ∧ a < b) ∨ (rel = 2 ∧ a = b))
    (htight :
      (hkind = .le ∧ ((rel = 1 ∧ tight = 1) ∨ ((rel = 0 ∨ rel = 2) ∧ tight = 0))) ∨
      (hkind = .lt ∧ rel = 1 ∧ tight = 0) ∨
      (hkind = .eq ∧ rel = 2 ∧ tight = 0))
    (hden : Linarith.denoteTerms ctx ts = (if tight = 1 then (1 : Int) else 0) + a - b) :
    Linarith.LinHyp.holds ctx ⟨hkind, ts⟩ := by
  unfold Linarith.LinHyp.holds
  rcases htight with ⟨rfl, ⟨rfl, rfl⟩ | ⟨h02, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]; simp; omega
  · rcases h02 with rfl | rfl <;> (
      rcases hrel with ⟨h, hle⟩ | ⟨h, _⟩ | ⟨h, heq⟩ <;> try omega
      all_goals (rw [hden]; simp; omega))
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]; simp; omega
  · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> try omega
    rw [hden]; simp; omega

/-- Final `sc_match_lfk_atom` conclusion bridge over `[RealField R]`. -/
theorem lfk_atom_holds_of_acc_zero_real {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R}
    {ts : List Linarith.LinTerm} {hkind : Linarith.HypKind} {a b : R} {rel : Nat}
    (hrel : (rel = 0 ∧ a ≤ b) ∨ (rel = 1 ∧ a < b) ∨ (rel = 2 ∧ a = b))
    (hmatch :
      (hkind = .le ∧ (rel = 0 ∨ rel = 2)) ∨
      (hkind = .lt ∧ rel = 1) ∨
      (hkind = .eq ∧ rel = 2))
    (hden : Linarith.denoteTerms ctx ts = a - b) :
    Linarith.LinHyp.holds ctx ⟨hkind, ts⟩ := by
  unfold Linarith.LinHyp.holds
  rcases hmatch with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hrel with ⟨_, hle⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]
    have h := Lean.Grind.OrderedAdd.add_le_left hle (-b)
    rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h
  · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> try omega
    rw [hden, heq, Lean.Grind.AddCommGroup.sub_self]; exact Std.IsPreorder.le_refl 0
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]
    have h := Lean.Grind.OrderedAdd.add_lt_left hlt (-b)
    rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h
  · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> try omega
    rw [hden, heq, Lean.Grind.AddCommGroup.sub_self]

/-- Tightened integer strict inequality `ai < bi` lifted to `1 + ofInt ai - ofInt bi ≤ 0` in
`[RealField R]` (for mixed `QF_LIRA` `Int` atoms in `arith_sort = 1`). -/
theorem lfk_atom_holds_of_acc_zero_real_tight {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R} {ts : List Linarith.LinTerm}
    {ai bi : Int} (hlt : ai < bi)
    (hden : Linarith.denoteTerms ctx ts = 1 + RealField.ofInt ai - RealField.ofInt bi) :
    Linarith.LinHyp.holds ctx ⟨.le, ts⟩ := by
  unfold Linarith.LinHyp.holds
  rw [hden]
  have hleZ : (1 + ai : Int) ≤ bi := by omega
  have hleR : RealField.ofInt (R := R) (1 + ai) ≤ RealField.ofInt bi :=
    RealField.ofInt_le_iff.mpr hleZ
  rw [RealField.ofInt_add, RealField.ofInt_one] at hleR
  have h := Lean.Grind.OrderedAdd.add_le_left hleR (-RealField.ofInt bi)
  rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h

/-- Worklist conservation helper for `evalLinStack`. -/
theorem evalLinStack_append_single {α : Type} [Lean.Grind.IntModule α]
    (evalFn : Nat → α) (stk : List (Nat × Int)) (tid : Nat) (sc : Int) :
    evalLinStack evalFn (stk ++ [(tid, sc)]) = evalLinStack evalFn stk + sc • evalFn tid := by
  simp [evalLinStack, List.foldl_append]

theorem evalLinStack_append_list {α : Type} [Lean.Grind.IntModule α]
    (evalFn : Nat → α) (stk : List (Nat × Int)) (sc : Int) :
    ∀ (xs : List Nat),
      evalLinStack evalFn (stk ++ xs.map (fun t => (t, sc))) =
        evalLinStack evalFn stk + sc • (xs.map evalFn).foldr (· + ·) 0
  | [] => by simp [evalLinStack, Lean.Grind.IntModule.zsmul_zero, Lean.Grind.AddCommMonoid.add_zero]
  | x :: xs => by
    have hcat : stk ++ (x :: xs).map (fun t => (t, sc)) =
        (stk ++ [(x, sc)]) ++ xs.map (fun t => (t, sc)) := by simp [List.append_assoc]
    rw [hcat, evalLinStack_append_list evalFn (stk ++ [(x, sc)]) sc xs,
      evalLinStack_append_single, Lean.Grind.AddCommMonoid.add_assoc,
      ← Lean.Grind.IntModule.zsmul_add]
    rfl

/-- `LFK1` `decodeHyps` step lemma connecting `sc_check_sub_lfk`/`sc_check_bb_leaf`'s hypothesis
loop directly to `Linarith.decodeHyps` and `Linarith.hypsHold`. -/
theorem lfk_decodeHyps_step {ws : List (BitVec 64)} {n off : Nat} {k : Linarith.HypKind}
    (hoff : off < ws.length)
    (hk : Linarith.decodeKind ((ws.getD off 0#64).toNat % 256) = some k)
    (hnt : let nt := ((ws.getD off 0#64).toNat / 256) % 2 ^ 24
      off + 1 + 2 * nt ≤ ws.length)
    {rest : List Linarith.LinHyp} {endOff : Nat}
    (hrest : Linarith.decodeHyps ws n
      (off + 1 + 2 * (((ws.getD off 0#64).toNat / 256) % 2 ^ 24)) = some (rest, endOff)) :
    Linarith.decodeHyps ws (n + 1) off =
      some (⟨k, Linarith.decodeTerms ws (off + 1)
        (((ws.getD off 0#64).toNat / 256) % 2 ^ 24)⟩ :: rest, endOff) := by
  unfold Linarith.decodeHyps
  simp only [hoff, ↓reduceIte, hk, hnt, hrest]

/-! ## 6. LIA Branch-and-Bound Path Bound & Split-Node Soundness -/

/-- `sc_match_bb_path_bound` soundness: a matched path entry implies the 2-term `LFK1` bound
hypothesis holds in `mkLfkIntCtx`. -/
theorem bb_path_bound_holds {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {vmap : List UInt32} {nVars varIdx : Nat} {varC cstC pk : Int} {pdir : Nat}
    (h0 : 0 < nVars) (hv1 : 1 ≤ varIdx) (hvLt : varIdx < nVars)
    (hdir : (pdir = 0 ∧ varC = 1 ∧ cstC = -pk) ∨ (pdir = 1 ∧ varC = -1 ∧ cstC = pk))
    (hpath : bbPathEntryProp prob M ρ (vmap.getD varIdx 0).toNat pk pdir) :
    Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars)
      ⟨.le, [⟨varIdx, varC⟩, ⟨0, cstC⟩]⟩ ∧
    Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars)
      ⟨.le, [⟨0, cstC⟩, ⟨varIdx, varC⟩]⟩ := by
  have hg0 : (mkLfkIntCtx prob M ρ vmap nVars).get 0 = 1 := by
    unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (by omega)]; rfl
  have hgv : (mkLfkIntCtx prob M ρ vmap nVars).get varIdx =
      evalIntNode prob M ρ (vmap.getD varIdx 0).toNat := by
    unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (by omega)]
    have hne : (varIdx == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold bbPathEntryProp at hpath
  simp only [Linarith.LinHyp.holds, Linarith.denoteTerms, hg0, hgv]
  rcases hdir with ⟨hpdir, hvc, hcc⟩ | ⟨hpdir, hvc, hcc⟩
  · rw [hpdir] at hpath; rw [hvc, hcc]
    simp only [beq_self_eq_true, ↓reduceIte] at hpath
    constructor
    · change (1 : Int) * evalIntNode prob M ρ (vmap.getD varIdx 0).toNat + ((-pk) * 1 + 0) ≤ 0
      omega
    · change (-pk) * 1 + ((1 : Int) * evalIntNode prob M ρ (vmap.getD varIdx 0).toNat + 0) ≤ 0
      omega
  · rw [hpdir] at hpath; rw [hvc, hcc]
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpath
    constructor
    · change (-1 : Int) * evalIntNode prob M ρ (vmap.getD varIdx 0).toNat + (pk * 1 + 0) ≤ 0
      omega
    · change pk * 1 + ((-1 : Int) * evalIntNode prob M ρ (vmap.getD varIdx 0).toNat + 0) ≤ 0
      omega

/-- `BbTreeValid` constructor for a verified `.leafLfk` node over `Int`. -/
theorem bbTreeValid_leafInt {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {nodes : Array BbTreeNode} {idx : Nat} {n : BbTreeNode} {assumps : List Prop}
    {pws : List (BitVec 64)} {ctx : Lean.Grind.Linarith.Context Int}
    {hs : List Linarith.LinHyp} {endOff : Nat}
    (hn : nodes[idx]? = some n) (htag : n.tag = .leafLfk)
    (hwit : LfkUnsatWitness pws)
    (hdec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
    (himp : (∀ P ∈ assumps, P) → Linarith.hypsHold ctx hs) :
    BbTreeValid (probToDag prob) M ρ nodes idx assumps := by
  unfold BbTreeValid
  simp only [hn, htag]
  exact Or.inl ⟨pws, ctx, hs, endOff, hwit, hdec, himp⟩

/-- `BbTreeValid` constructor for a verified `.splitInt` node on an `.int`-sorted variable. -/
theorem bbTreeValid_splitInt {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {nodes : Array BbTreeNode} {idx : Nat} {n : BbTreeNode} {assumps : List Prop}
    {vn : NodeRec} {sr : SortRec}
    (hn : nodes[idx]? = some n) (htag : n.tag = .splitInt)
    (hl : n.w4.toNat < idx) (hr : n.w5.toNat < idx)
    (hvn : prob.nodes[n.w1.toNat]? = some vn)
    (hsr : prob.sorts[vn.sortId.toNat]? = some sr) (hint : sr.kind = .int)
    (hvl : BbTreeValid (probToDag prob) M ρ nodes n.w4.toNat
      ((evalIntNode prob M ρ n.w1.toNat ≤ bbSplitBound prob.lits n) :: assumps))
    (hvr : BbTreeValid (probToDag prob) M ρ nodes n.w5.toNat
      ((bbSplitBound prob.lits n + 1 ≤ evalIntNode prob M ρ n.w1.toNat) :: assumps)) :
    BbTreeValid (probToDag prob) M ρ nodes idx assumps := by
  have hev := evalIntNode_of_typed hwf htyp M ρ hvn hsr hint
  have hintV : bbVarIsIntegral (probToDag prob) M ρ n.w1 := by
    unfold bbVarIsIntegral; rw [hev]; trivial
  have hpred : bbSplitPred (probToDag prob) M ρ n.w1 (bbSplitBound prob.lits n) =
      (evalIntNode prob M ρ n.w1.toNat ≤ bbSplitBound prob.lits n,
       bbSplitBound prob.lits n + 1 ≤ evalIntNode prob M ρ n.w1.toNat) := by
    unfold bbSplitPred; rw [hev]
  unfold BbTreeValid
  simp only [hn, htag, hl, hr, ↓reduceDIte]
  change let k := bbSplitBound prob.lits n
         let (leP, geP) := bbSplitPred (probToDag prob) M ρ n.w1 k
         ((∀ P ∈ assumps, P) → bbVarIsIntegral (probToDag prob) M ρ n.w1) ∧
         BbTreeValid (probToDag prob) M ρ nodes n.w4.toNat (leP :: assumps) ∧
         BbTreeValid (probToDag prob) M ρ nodes n.w5.toNat (geP :: assumps)
  dsimp only
  rw [hpred]
  exact ⟨fun _ => hintV, hvl, hvr⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
