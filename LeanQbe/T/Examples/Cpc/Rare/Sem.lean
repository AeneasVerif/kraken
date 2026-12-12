/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Match
public import LeanQbe.T.Examples.Cpc.Rare.SemFold
import Init.Omega
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

/-!
# Semantic Soundness of RARE Patterns & Rules (`Cpc.Rare.Sem`)

Re-exports `Cpc.Rare.SemFold` (`toRareDagView`, `SemInst`, `PatDenotes`, `SemGuardHolds`,
`Rule.Sound`, `RewriteRule.Sound`, `VerifiedRule`, `VerifiedRewriteRule`, `SemRomSound`,
operator dispatchers, and `Cpc.Rare.Tactics` inversion lemmas) and proves end-to-end
`Dag.DagView` and VM instantiation soundness (`<= std3`, `0` unsafe):

1. `Dag.DagView` characterization lemmas (`dag_evalDagNode_pureOp_of_wf`,
   `evalPatPureOp?_eq_of_evalDagPureOp?`, `guardEval_imp_semGuardHolds`).
2. `patMatch_patDenotes`, `patListMatch_patListDenotes`, `appvItemsMatch_appvItemsDenotes`.
3. `rule_sound_dag`, `RewriteRule.sound_toRule`, `rareVmExecStep_dag_sound`,
   `rareVmExecStep_rom_dag_sound`, `rareVmExec_dag_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. `BEq` / `ArityCode` & `Dag.DagView` Characterization Lemmas -/

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  have hb : (a == b) = true := by
    cases heq : (a == b)
    · simp only [bne, heq, Bool.not_false] at h; cases h
    · rfl
  exact beq_iff_eq.mp hb

private theorem nodeOp_eq_of_bne_sym {a b : NodeOp}
    (hb : b = .symRef ∨ b = .symApp) (h : (a != b) = false) : a = b := by
  rcases hb with rfl | rfl <;> (cases a <;> first | rfl | cases h)

private theorem arityCode_eq_of_bne_false {a b : ArityCode}
    (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem arityCode_eq_of_beq {a b : ArityCode}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem bool_or_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a <;> first | rfl | cases h

private theorem bool_or_false_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a <;> cases b <;> first | rfl | cases h

public theorem dag_nodeRec?_none_of_ge {d : Dag.DagView} {nid : Nat} (hge : d.nNodes ≤ nid) :
    d.nodeRec? nid = none := by
  unfold Dag.DagView.nodeRec? Dag.DagView.nNodes at *
  have hp : ¬ nid < d.prob.nodes.size := by omega
  have hc : ¬ nid - d.prob.nodes.size < d.cert.nodesX.size := by omega
  simp only [hp, ↓reduceDIte, hc]

public theorem dag_evalDagNode_sort_all {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    (nid : Nat) (env : VarEnv M.R M.U M.D) :
    (d.evalDagNode M nid env).1 = d.nodeSort nid := by
  by_cases hlt : nid < d.nNodes
  · exact d.dagWf_evalDagNode_sort hwf M hlt env
  · have hge : d.nNodes ≤ nid := Nat.le_of_not_lt hlt
    have hnone : d.nodeRec? nid = none := dag_nodeRec?_none_of_ge hge
    rw [d.evalDagNode_eq M nid env]
    unfold Dag.evalDagStep Dag.evalDagStep?
    rw [hnone]; rfl

public theorem dag_nodeOp?_of_lt {d : Dag.DagView} (hwf : d.Wf) {nid : Nat}
    (hn : nid < d.nNodes) :
    ∃ op : NodeOp, d.nodeOp? nid = some op ∧ op.toUInt16 = d.nodeOpCode nid := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.allNodes_node_local_spec hvt hn with
    ⟨r, _, _, _, _, hr, _, _, _, _, _, _, _, hrec⟩
  have hopSome : ∃ op : NodeOp, NodeOp.ofUInt16? r.op = some op :=
    (Dag.validateNodeRec?_inv hrec).2.1
  rcases hopSome with ⟨op, hop⟩
  refine ⟨op, ?_, ?_⟩
  · unfold Dag.DagView.nodeOp?; rw [hr]; dsimp only [bind, Option.bind]; rw [hop]
  · unfold Dag.DagView.nodeOpCode; rw [hr]
    exact Dag.toUInt16_of_nodeOpOfUInt16? hop

public theorem dag_nodeOp?_of_nodeOpCode {d : Dag.DagView} (hwf : d.Wf) {nid : Nat}
    (hn : nid < d.nNodes) {opCode : UInt16} {sop : NodeOp}
    (hdec : NodeOp.ofUInt16? opCode = some sop) (hcode : d.nodeOpCode nid = opCode) :
    d.nodeOp? nid = some sop := by
  rcases dag_nodeOp?_of_lt hwf hn with ⟨op, hop, hto⟩
  have heq : op = sop := by
    have : NodeOp.ofUInt16? op.toUInt16 = some sop := by
      rw [hto, hcode]; exact hdec
    rw [NodeOp.ofUInt16?_toUInt16] at this
    exact Option.some.inj this
  rw [heq] at hop
  exact hop

public theorem dag_intLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid : Nat}
    {z : Int} (hz : d.intLitAt? nid = some z) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.nodeBitWidth nid = 0 ∧
      d.evalDagNode M nid env = ⟨.int, z⟩ := by
  unfold Dag.DagView.intLitAt? at hz
  peel1 hz => r hr; peel1 hz => _ har; peel1 hz => _ hbad; peel1 hz => limbs hlim
  have harEq : r.ar = .literal := arityCode_eq_of_bne_false (Bool.eq_false_iff.mpr har)
  have hsortEq : d.sortOf r.sortId.toNat = .int :=
    eq_of_bne_false (bool_or_false_left (Bool.eq_false_iff.mpr hbad))
  have hsortInt : d.nodeSort nid = .int := by
    unfold Dag.DagView.nodeSort; rw [hr]; exact hsortEq
  have hbw0 : d.nodeBitWidth nid = 0 := by
    unfold Dag.DagView.nodeBitWidth; rw [hsortInt]
  by_cases hpos : r.op == NodeOp.intPos.toUInt16
  · rw [ite_eq_left hpos] at hz
    peel1 hz => _ htop
    rcases Option.some.inj hz with rfl
    exact ⟨hsortInt, hbw0, d.evalDagNode_intPos M hr (beq_iff_eq.mp hpos) harEq hlim env⟩
  · rw [ite_eq_right hpos] at hz
    peel1 hz => _ hneg
    peel1 hz => _ htop
    rcases Option.some.inj hz with rfl
    exact ⟨hsortInt, hbw0, d.evalDagNode_intNeg M hr (beq_iff_eq.mp hneg) harEq hlim env⟩

public theorem dag_natLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid n : Nat}
    (hn : d.natLitAt? nid = some n) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.evalDagNode M nid env = ⟨.int, Int.ofNat n⟩ := by
  unfold Dag.DagView.natLitAt? at hn
  peel1 hn => r hr; peel1 hn => _ h1; peel1 hn => _ h2; peel1 hn => limbs hlim
  have h1' := Bool.eq_false_iff.mpr h1
  have harEq : r.ar = .literal := arityCode_eq_of_bne_false (bool_or_false_left h1')
  have hopEq : r.op = NodeOp.intPos.toUInt16 := eq_of_bne_false (bool_or_false_right h1')
  have hsortInt : d.nodeSort nid = .int := by
    unfold Dag.DagView.nodeSort; rw [hr]
    exact eq_of_bne_false (bool_or_false_left (Bool.eq_false_iff.mpr h2))
  peel1 hn => _ hnz; simp only [Option.some.injEq] at hn; subst hn
  exact ⟨hsortInt, d.evalDagNode_intPos M hr hopEq harEq hlim env⟩

public theorem rareBvLitConst?_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid w n : Nat} (hbv : rareBvLitConst? d nid = some (w, n))
    (env : VarEnv M.R M.U M.D) :
    0 < w ∧ d.nodeSort nid = .bv w ∧ d.nodeBitWidth nid = w ∧ n < 2 ^ w ∧
      d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w n⟩ := by
  dsimp only [rareBvLitConst?, bind, Option.bind] at hbv
  peel1 hbv => r hr; peel1 hbv => _ hbad
  have hbadL := bool_or_false_left (Bool.eq_false_iff.mpr hbad)
  have harEq : r.ar = .literal := arityCode_eq_of_bne_false (bool_or_false_left hbadL)
  have hopEq : r.op = NodeOp.bvLit.toUInt16 := eq_of_bne_false (bool_or_false_right hbadL)
  cases hns : d.nodeSort nid with
  | bv w' =>
    rw [hns] at hbv; dsimp only at hbv
    peel1 hbv => _ hw0; peel1 hbv => limbs hlim; peel1 hbv => _ hcan
    simp only [Option.some.injEq, Prod.mk.injEq] at hbv; rcases hbv with ⟨rfl, rfl⟩
    exact ⟨Nat.pos_of_ne_zero fun h => hw0 (beq_iff_eq.mpr h), rfl,
      by unfold Dag.DagView.nodeBitWidth; rw [hns],
      limbsToNat_lt_of_bvLitCanonicalB limbs w' hcan,
      d.evalDagNode_bvLit M hr hopEq harEq hns hlim env⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
    rw [hns] at hbv; cases hbv

public theorem rareNodeConst_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {z : Int} (hz : rareNodeConst d nid = some z)
    (env : VarEnv M.R M.U M.D) :
    (d.nodeSort nid = .int ∧ d.nodeBitWidth nid = 0 ∧
      d.evalDagNode M nid env = ⟨.int, z⟩) ∨
    (∃ w : Nat, 0 < w ∧ 0 ≤ z ∧ z < 2 ^ w ∧
      d.nodeSort nid = .bv w ∧ d.nodeBitWidth nid = w ∧
      d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w z.toNat⟩) := by
  dsimp only [rareNodeConst] at hz
  cases hi : d.intLitAt? nid with
  | some zi =>
    rw [hi] at hz; simp only [Option.some.injEq] at hz; subst hz
    exact Or.inl (dag_intLitAt?_evalDagNode M hi env)
  | none =>
    rw [hi] at hz; dsimp only at hz; peel1 hz => ⟨w, n⟩ hbv
    simp only [Option.some.injEq] at hz; subst hz
    rcases rareBvLitConst?_evalDagNode M hbv env with ⟨hwPos, hsort, hbw, hnLt, hev⟩
    exact Or.inr ⟨w, hwPos, Int.zero_le_ofNat n,
      Int.ofNat_lt.mpr hnLt, hsort, hbw, by dsimp only [Int.toNat]; exact hev⟩

public theorem rareNodeConst_int_of_bw_zero {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {z : Int} (hbw : d.nodeBitWidth nid = 0)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M nid env = ⟨.int, z⟩ := by
  rcases rareNodeConst_evalDagNode M hz env with h | ⟨w, hwPos, _, _, _, hbw', hev⟩
  · exact h.2.2
  · omega

public theorem rareNodeConst_bv_of_bw_pos {d : Dag.DagView} (M : Model d.sig)
    {nid w : Nat} {z : Int} (hw : 0 < w) (hbw : d.nodeBitWidth nid = w)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    0 ≤ z ∧ z < 2 ^ w ∧ d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w z.toNat⟩ := by
  rcases rareNodeConst_evalDagNode M hz env with ⟨_, hbw0, _⟩ | ⟨w', _, h0, hlt, _, hbw', hev⟩
  · omega
  · have hweq : w' = w := by omega
    subst hweq
    exact ⟨h0, hlt, hev⟩

public theorem bitVec_ofNat_allOnes (w : Nat) :
    BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)

public theorem rareNodeIsNil_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {sop : NodeOp} (hv : isVariadicOp sop = true)
    (hnil : rareNodeIsNil d sop.toUInt16 nid = true) (env : VarEnv M.R M.U M.D) :
    IsVariadicNil (toTheoryModel M) sop (d.evalDagNode M nid env) := by
  dsimp only [rareNodeIsNil] at hnil
  rw [NodeOp.ofUInt16?_toUInt16] at hnil
  cases hr : d.nodeRec? nid with
  | none => rw [hr] at hnil; cases sop <;> cases hnil
  | some r =>
    rw [hr] at hnil
    cases sop <;> try (cases hv; done)
    · dsimp only at hnil; rw [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolTrue M hr (beq_iff_eq.mp hnil.2) (arityCode_eq_of_beq hnil.1) env).1
    · dsimp only at hnil; rw [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp hnil.2)
        (arityCode_eq_of_beq hnil.1) env).1
    · dsimp only at hnil; rw [Bool.and_eq_true] at hnil
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp hnil.2)
        (arityCode_eq_of_beq hnil.1) env).1
    · dsimp only at hnil
      exact (dag_intLitAt?_evalDagNode M (beq_iff_eq.mp hnil) env).2.2
    · dsimp only at hnil
      exact (dag_intLitAt?_evalDagNode M (beq_iff_eq.mp hnil) env).2.2
    · dsimp only at hnil; peel1 hnil => ⟨w, n⟩ hbv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
      rcases hnil with ⟨hwPos, rfl⟩
      rcases rareBvLitConst?_evalDagNode M hbv env with ⟨_, _, _, _, hev⟩
      refine ⟨w, hwPos, ?_⟩; dsimp only [toTheoryModel]; rw [hev, bitVec_ofNat_allOnes w]
    · dsimp only at hnil; peel1 hnil => ⟨w, n⟩ hbv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
      rcases hnil with ⟨hwPos, rfl⟩
      exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · dsimp only at hnil; peel1 hnil => ⟨w, n⟩ hbv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
      rcases hnil with ⟨hwPos, rfl⟩
      exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · dsimp only at hnil; peel1 hnil => ⟨w, n⟩ hbv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
      rcases hnil with ⟨hwPos, rfl⟩
      exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩
    · dsimp only at hnil; peel1 hnil => ⟨w, n⟩ hbv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnil
      rcases hnil with ⟨hwPos, rfl⟩
      exact ⟨w, hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩

private theorem extractBoundedPoolChildren?_zero (pool : Array UInt32) (bound off : Nat) :
    extractBoundedPoolChildren? pool bound off 0 = some [] := rfl

private theorem extractBoundedPoolChildren?_succ (pool : Array UInt32) (bound off k : Nat) :
    extractBoundedPoolChildren? pool bound off (k + 1) =
      if hOff : off < pool.size then
        if hc : pool[off].toNat < bound then
          match extractBoundedPoolChildren? pool bound (off + 1) k with
          | some rest => some (⟨pool[off].toNat, hc⟩ :: rest)
          | none => none
        else none
      else none := rfl

private theorem extractPoolChildren?_zero (pool : Array UInt32) (bound off : Nat) :
    extractPoolChildren? pool bound off 0 = some [] := rfl

private theorem extractPoolChildren?_succ (pool : Array UInt32) (bound off k : Nat) :
    extractPoolChildren? pool bound off (k + 1) =
      if h : off < pool.size then
        let c := pool[off].toNat
        if c < bound then
          match extractPoolChildren? pool bound (off + 1) k with
          | some rest => some (c :: rest)
          | none => none
        else none
      else none := rfl

private theorem extractPoolChildren?_of_bounded (pool : Array UInt32) (bound off cnt : Nat) :
    ∀ bcs : List { c : Nat // c < bound },
      extractBoundedPoolChildren? pool bound off cnt = some bcs →
      extractPoolChildren? pool bound off cnt = some (bcs.map Subtype.val) := by
  induction cnt generalizing off with
  | zero =>
    intro bcs h; rw [extractBoundedPoolChildren?_zero] at h; rw [extractPoolChildren?_zero]
    simp only [Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    intro bcs h; rw [extractBoundedPoolChildren?_succ] at h; rw [extractPoolChildren?_succ]
    peel1 h => _ hoff; peel1 h => _ hc; peel1 h => rest hrec
    simp only [Option.some.injEq] at h; subst h
    simp only [hoff, ↓reduceDIte, hc, ↓reduceIte, ih (off + 1) rest hrec]; rfl

private theorem validateNodeRec?_reject_nonPureAr {localPool : Array UInt32}
    {localLits : Array UInt64} {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo} {op : NodeOp}
    (hrec : validateNodeRec? localPool localLits sorts syms acc r = some info)
    (hop : NodeOp.ofUInt16? r.op = some op) (hpure : isRarePureOp op = true) :
    (r.ar = .inline0 → r.a0 = 0 ∧ r.a1 = 0) ∧
    (r.ar = .inline1 → r.a0.toNat < acc.size ∧ r.a1 = 0) ∧
    (r.ar = .inline2 → r.a0.toNat < acc.size ∧ r.a1.toNat < acc.size) ∧
    (r.ar ≠ .symRef ∧ r.ar ≠ .symApp ∧ r.ar ≠ .literal) := by
  unfold validateNodeRec? at hrec; peel1 hrec => _ hs
  simp only [hop] at hrec
  have harCases : ∀ h : r.ar = .symRef ∨ r.ar = .symApp ∨ r.ar = .literal, False := fun h => by
    rcases h with har | har | har <;> (rw [har] at hrec; dsimp only at hrec)
    · peel1 hrec => _ hok; simp only [Bool.or_eq_true, not_or] at hok
      have hopS : op = .symRef := nodeOp_eq_of_bne_sym (Or.inl rfl) (Bool.eq_false_iff.mpr hok.1)
      subst hopS; cases hpure
    · peel1 hrec => _ hok; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      have hopS : op = .symApp :=
        nodeOp_eq_of_bne_sym (Or.inr rfl) (Bool.eq_false_iff.mpr hok.1.1)
      subst hopS; cases hpure
    · peel1 hrec => _ hlim; peel1 hrec => limbs hl
      cases op with
      | intPos | intNeg | realLit | bvLit | strLit => cases hpure
      | _ => cases hrec
  refine ⟨?_, ?_, ?_, fun h => harCases (.inl h), fun h => harCases (.inr (.inl h)),
    fun h => harCases (.inr (.inr h))⟩
  · intro har; rw [har] at hrec; dsimp only at hrec; peel1 hrec => _ hok
    simp only [Bool.or_eq_true, not_or] at hok
    exact ⟨eq_of_bne_false (Bool.eq_false_iff.mpr hok.1.2),
      eq_of_bne_false (Bool.eq_false_iff.mpr hok.2)⟩
  · intro har; rw [har] at hrec; dsimp only at hrec; peel1 hrec => _ hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    exact ⟨Nat.lt_of_not_le hok.1.2, eq_of_bne_false (Bool.eq_false_iff.mpr hok.2)⟩
  · intro har; rw [har] at hrec; dsimp only at hrec; peel1 hrec => _ hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    exact ⟨Nat.lt_of_not_le hok.1.2, Nat.lt_of_not_le hok.2⟩

/-- Under `d.Wf`, every node with `isRarePureOp op = true` evaluates via `evalDagPureOp?` over
its `nodeChildren?` list with every child strictly below `cur`. -/
public theorem dag_evalDagNode_pureOp_of_wf {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {cur : Nat} (hcur : cur < d.nNodes) {op : NodeOp} (hop : d.nodeOp? cur = some op)
    (hpure : isRarePureOp op = true) (env : VarEnv M.R M.U M.D) :
    ∃ cs : List Nat,
      d.nodeChildren? cur = some cs ∧
      (∀ c ∈ cs, c < cur) ∧
      Dag.evalDagPureOp? d M op (d.nodeSort cur) cs
        (cs.map fun c => d.evalDagNode M c env) = some (d.evalDagNode M cur env) := by
  have hnb : isBinderNodeOp op = false := isBinderNodeOp_eq_false_of_isRarePureOp hpure
  rcases d.dagWf_evalDagStep?_some_nonBinder hwf M hcur hop hnb env with ⟨v, hstep, hev⟩
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.allNodes_node_local_spec hvt hcur with
    ⟨r, info, _, _, pref, hr, _, _, _, hpsz, _, _, _, hrec⟩
  have hrop : NodeOp.ofUInt16? r.op = some op := by
    unfold Dag.DagView.nodeOp? at hop; rw [hr] at hop; exact hop
  have hrecInv := validateNodeRec?_reject_nonPureAr hrec hrop hpure
  have hnfa : (op == .forallOp) = false := nodeOp_not_forall_of_nobind hnb
  have hnex : (op == .existsOp) = false := nodeOp_not_exists_of_nobind hnb
  rw [hev]
  cases har : r.ar with
  | symRef => exact (hrecInv.2.2.2.1 har).elim
  | symApp => exact (hrecInv.2.2.2.2.1 har).elim
  | literal => exact (hrecInv.2.2.2.2.2 har).elim
  | inline0 =>
    rcases hrecInv.1 har with ⟨ha0, ha1⟩
    refine ⟨[], ?_, fun _ hc => False.elim (List.not_mem_nil hc), ?_⟩
    · unfold Dag.DagView.nodeChildren?
      rw [hr]; dsimp only [bind, Option.bind]; rw [har]
      simp only [ha0, ha1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    · unfold Dag.evalDagStep? at hstep
      rw [hr] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [hrop] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [har] at hstep; dsimp only [List.map] at hstep
      exact hstep
  | inline1 =>
    rcases hrecInv.2.1 har with ⟨ha0, ha1⟩
    have hc0 : r.a0.toNat < cur := by omega
    refine ⟨[r.a0.toNat], ?_, by simp only [List.mem_singleton, forall_eq, hc0], ?_⟩
    · unfold Dag.DagView.nodeChildren?
      rw [hr]; dsimp only [bind, Option.bind]; rw [har]
      simp only [hc0, ha1, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    · unfold Dag.evalDagStep? at hstep
      rw [hr] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [hrop] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [har] at hstep
      dsimp only [List.map] at hstep
      simp only [hc0, ↓reduceDIte] at hstep
      exact hstep
  | inline2 =>
    rcases hrecInv.2.2.1 har with ⟨ha0, ha1⟩
    have hc0 : r.a0.toNat < cur := by omega
    have hc1 : r.a1.toNat < cur := by omega
    refine ⟨[r.a0.toNat, r.a1.toNat], ?_, ?_, ?_⟩
    · unfold Dag.DagView.nodeChildren?
      rw [hr]; dsimp only [bind, Option.bind]; rw [har]
      simp only [hc0, hc1, decide_true, Bool.and_self, ↓reduceIte]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · unfold Dag.evalDagStep? at hstep
      rw [hr] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [hrop] at hstep; dsimp only [bind, Option.bind] at hstep
      rw [har] at hstep
      dsimp only [List.map] at hstep
      simp only [hc0, hc1, ↓reduceDIte] at hstep
      exact hstep
  | pooled =>
    unfold Dag.evalDagStep? at hstep
    rw [hr] at hstep; dsimp only [bind, Option.bind] at hstep
    rw [hrop] at hstep; dsimp only [bind, Option.bind] at hstep
    rw [har] at hstep
    dsimp only at hstep
    peel1 hstep => bChildren hb
    simp only [hnfa, hnex, Bool.false_eq_true, ↓reduceIte] at hstep
    refine ⟨bChildren.map Subtype.val, ?_, ?_, ?_⟩
    · unfold Dag.DagView.nodeChildren?
      rw [hr]; dsimp only [bind, Option.bind]; rw [har]
      rw [extractPoolChildren?_of_bounded _ cur r.a0.toNat r.a1.toNat bChildren hb]
    · intro c hc; rcases List.mem_map.mp hc with ⟨⟨c', hc'⟩, _, rfl⟩; exact hc'
    · simpa only [List.map_map, Function.comp_def] using hstep

private theorem evalPatPureOp?_indexed1_aux {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} {cK cX : Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    {declSort : SmtSort}
    (hop : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    (hev : Dag.evalDagPureOp? d M op declSort [cK, cX]
      [d.evalDagNode M cK env, d.evalDagNode M cX env] = some dv) :
    evalPatPureOp? (toTheoryModel M) op
      [d.evalDagNode M cK env, d.evalDagNode M cX env] = some dv := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [Dag.evalDagPureOp?, evalPureOpWith?, bind, Option.bind] at hev
      cases hx : d.evalDagNode M cX env with
      | mk sx x =>
        rw [hx] at hev; cases sx with
        | bv wx =>
          peel1 hev => k hk; cases hev
          dsimp only [evalPatPureOp?, toTheoryModel]; rw [(dag_natLitAt?_evalDagNode M hk env).2]
        | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ => cases hev

public theorem evalPatPureOp?_eq_of_evalDagPureOp? {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} (hpure : isRarePureOp op = true) {declSort : SmtSort}
    {cs : List Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    (hev : Dag.evalDagPureOp? d M op declSort cs
      (cs.map fun c => d.evalDagNode M c env) = some dv) :
    evalPatPureOp? (toTheoryModel M) op
      (cs.map fun c => d.evalDagNode M c env) = some dv := by
  by_cases hidx : isIndexedBvOp op = false
  · rw [evalPatPureOp?_eq_evalTheoryOp? hidx declSort hpure]
    unfold Dag.evalDagPureOp? at hev
    cases op <;> first | exact hev | exact (Bool.noConfusion hidx)
  · cases hidxT : isIndexedBvOp op with
    | false => exact (hidx hidxT).elim
    | true =>
      cases op <;> try (cases hidxT; done)
      · rcases cs with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? evalPureOpWith? at hev; cases hev; done)
        dsimp only [List.map, Dag.evalDagPureOp?, evalPureOpWith?, bind, Option.bind] at hev
        dsimp only [List.map]
        cases hx : d.evalDagNode M cX env with
        | mk sx x =>
          rw [hx] at hev; cases sx with
          | bv wx =>
            peel1 hev => hi hhi; peel1 hev => lo hlo
            cases hev
            dsimp only [evalPatPureOp?, toTheoryModel]
            rw [(dag_natLitAt?_evalDagNode M hhi env).2, (dag_natLitAt?_evalDagNode M hlo env).2]
          | _ => cases hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? at hev; cases hev; done)
        exact evalPatPureOp?_indexed1_aux M (.inl rfl) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? at hev; cases hev; done)
        exact evalPatPureOp?_indexed1_aux M (.inr (.inl rfl)) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? at hev; cases hev; done)
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inl rfl))) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? at hev; cases hev; done)
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inr (.inl rfl)))) hev
      · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? at hev; cases hev; done)
        exact evalPatPureOp?_indexed1_aux M (.inr (.inr (.inr (.inr rfl)))) hev
      · rcases cs with _ | ⟨cW, _ | ⟨cN, _ | _⟩⟩ <;>
          try (unfold Dag.evalDagPureOp? evalPureOpWith? at hev; cases hev; done)
        dsimp only [List.map, Dag.evalDagPureOp?, evalPureOpWith?, bind, Option.bind] at hev
        dsimp only [List.map]
        cases hn : d.evalDagNode M cN env with
        | mk sn n =>
          rw [hn] at hev; cases sn with
          | int =>
            peel1 hev => w hw; cases hev
            dsimp only [evalPatPureOp?, toTheoryModel]
            rw [(dag_natLitAt?_evalDagNode M hw env).2]
          | _ => cases hev

private theorem evalDagNode_sort_bv_of_width {d : Dag.DagView} (hwf : d.Wf)
    (M : Model d.sig) {nid w : Nat} (hw : 0 < w)
    (hbw : d.nodeBitWidth nid = w) (env : VarEnv M.R M.U M.D) :
    ∃ x : BitVec w, d.evalDagNode M nid env = ⟨.bv w, x⟩ := by
  have hs := dag_evalDagNode_sort_all hwf M nid env
  cases hns : d.nodeSort nid with
  | bv w' =>
    have hweq : w' = w := by
      unfold Dag.DagView.nodeBitWidth at hbw; rw [hns] at hbw; exact hbw
    subst hweq
    cases hev : d.evalDagNode M nid env with
    | mk σ x =>
      rw [hev, hns] at hs
      dsimp only at hs
      subst hs
      exact ⟨x, rfl⟩
  | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
    unfold Dag.DagView.nodeBitWidth at hbw; rw [hns] at hbw; cases hbw; cases hw

private theorem nodeSort_of_effectiveSort_nonBv {d : Dag.DagView} {t : Nat}
    (hbw : d.nodeBitWidth t = 0) :
    ((toRareDagView d).effectiveSort t == .bool → d.nodeSort t = .bool) ∧
    ((toRareDagView d).effectiveSort t == .int → d.nodeSort t = .int) ∧
    ((toRareDagView d).effectiveSort t == .real → d.nodeSort t = .real) ∧
    ((toRareDagView d).effectiveSort t == .seq → ∃ elem, d.nodeSort t = .seq elem) := by
  have heff : (toRareDagView d).effectiveSort t = sortTagOfSmtSort (d.nodeSort t) := by
    dsimp only [DagView.effectiveSort, toRareDagView]
    have hnot : ¬ d.nodeBitWidth t > 0 := by omega
    rw [ite_eq_right hnot]
  rw [heff]
  unfold Dag.DagView.nodeBitWidth at hbw
  cases hns : d.nodeSort t <;> rw [hns] at hbw <;> dsimp only [sortTagOfSmtSort]
  · exact ⟨fun _ => rfl, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl, fun h => (by cases h)⟩
  · dsimp only at hbw; subst hbw
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩
  · rename_i elem
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun _ => ⟨elem, rfl⟩⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
      fun h => (by cases h)⟩

public theorem guardEval_imp_semGuardHolds {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} {env : VarEnv M.R M.U M.D} {g : Guard}
    (hg : guardEval (toRareDagView d) σ g = true) :
    SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g := by
  have heffEq (x : Nat) : (toRareDagView d).effectiveSort x = sortTagOfSmtSort (d.nodeSort x) := by
    dsimp only [DagView.effectiveSort, toRareDagView]
    by_cases hw : d.nodeBitWidth x > 0
    · rw [ite_eq_left hw]
      unfold Dag.DagView.nodeBitWidth at hw
      cases hs : d.nodeSort x <;> (rw [hs] at hw; dsimp only at hw; first | rfl | cases hw)
    · rw [ite_eq_right hw]
  have hbwEq (x : Nat) : smtBvWidth (d.nodeSort x) = d.nodeBitWidth x := by
    unfold Dag.DagView.nodeBitWidth; cases d.nodeSort x <;> rfl
  cases g with
  | sort r kind =>
    dsimp only [guardEval] at hg; peel1 hg => t ht
    refine ⟨d.evalDagNode M t env, by dsimp only [Subst.toSemInst]; rw [ht]; rfl, ?_⟩
    have hsort := dag_evalDagNode_sort_all hwf M t env
    cases kind with
    | bool =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      have hbw0 : d.nodeBitWidth t = 0 := hg.2
      exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hbw0).1 (beq_iff_eq.mpr hg.1))
    | int =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      have hbw0 : d.nodeBitWidth t = 0 := hg.2
      exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hbw0).2.1 (beq_iff_eq.mpr hg.1))
    | real =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      have hbw0 : d.nodeBitWidth t = 0 := hg.2
      exact hsort.trans ((nodeSort_of_effectiveSort_nonBv hbw0).2.2.1 (beq_iff_eq.mpr hg.1))
    | seq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      have hbw0 : d.nodeBitWidth t = 0 := hg.2
      rcases (nodeSort_of_effectiveSort_nonBv hbw0).2.2.2 (beq_iff_eq.mpr hg.1) with ⟨elem, hs⟩
      exact ⟨elem, hsort.trans hs⟩
    | bv rw =>
      peel1 hg => w hw; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
      have hbwW : d.nodeBitWidth t = w := hg.2
      rcases evalDagNode_sort_bv_of_width hwf M hg.1.1.2 hbwW env with ⟨x, hx⟩
      exact ⟨w, hw, hg.1.1.2, hg.1.2, by dsimp only [toTheoryModel]; rw [hx]⟩
    | same r2 =>
      peel1 hg => t2 ht2; simp only [Bool.and_eq_true, beq_iff_eq] at hg
      refine ⟨d.evalDagNode M t2 env, by dsimp only [Subst.toSemInst]; rw [ht2]; rfl, ?_⟩
      rw [hsort, dag_evalDagNode_sort_all hwf M t2 env, hbwEq t, hbwEq t2]
      refine ⟨?_, ?_⟩
      · rw [← heffEq t, ← heffEq t2]; exact hg.1.1
      · exact hg.1.2
  | numv rn r =>
    dsimp only [guardEval] at hg; peel1 hg => t ht; peel1 hg => n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    refine ⟨d.evalDagNode M t env, n, by dsimp only [Subst.toSemInst]; rw [ht]; rfl,
      hn, hg.1.2, ?_⟩
    dsimp only [toTheoryModel]
    have hconst : rareNodeConst d t = some (Int.ofNat n) := hg.2
    rcases rareNodeConst_evalDagNode M hconst env with ⟨_, _, hev⟩ | ⟨w, hwPos, _, hlt, _, _, hev⟩
    · exact Or.inl hev
    · refine Or.inr ⟨w, hwPos, Int.ofNat_lt.mp hlt, ?_⟩
      dsimp only [Int.toNat] at hev; exact hev
  | width rn r =>
    dsimp only [guardEval] at hg; peel1 hg => t ht; peel1 hg => w hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    have hbwW : d.nodeBitWidth t = w := hg.2
    rcases evalDagNode_sort_bv_of_width hwf M hg.1.1 hbwW env with ⟨x, hx⟩
    exact ⟨w, x,
      by dsimp only [Subst.toSemInst]; rw [ht]; exact congrArg some hx,
      hn, hg.1.1, hg.1.2⟩
  | gnum rel e1 e2 =>
    dsimp only [guardEval] at hg; peel1 hg => v1 h1; peel1 hg => v2 h2; exact ⟨v1, v2, h1, h2, hg⟩
  | glit pred r e =>
    dsimp only [guardEval] at hg; peel1 hg => t ht
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨_, hg⟩
    dsimp only [toRareDagView] at hg; peel1 hg => z hc
    simp only [Bool.and_eq_true] at hg
    refine ⟨d.evalDagNode M t env, d.nodeBitWidth t, z,
      by dsimp only [Subst.toSemInst]; rw [ht]; rfl, ?_, hg.2⟩
    dsimp only [toTheoryModel]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hg
    by_cases hw0 : d.nodeBitWidth t = 0
    · exact Or.inl ⟨hw0, rareNodeConst_int_of_bw_zero M hw0 hc env⟩
    · have hwPos : 0 < d.nodeBitWidth t := Nat.pos_of_ne_zero hw0
      rcases rareNodeConst_bv_of_bw_pos M hwPos rfl hc env with ⟨h0', hlt', hev⟩
      exact Or.inr ⟨hwPos, h0', hlt', hev⟩

/-! ## 2. End-to-End Instantiation & VM Soundness (`patMatch_patDenotes`, `rareVmExec`) -/

private theorem evalBvx_width_pos {nums : Nat → Option Nat} {k : BvxKind}
    {e1 e2 : List ExprOp} {w : Nat} {z : Int}
    (h : evalBvx nums k e1 e2 = some (w, z)) : 0 < w := by
  dsimp only [evalBvx] at h; peel1 h => w' he2; peel1 h => _ hw
  cases k <;> (try (peel1 h => _ h1; peel1 h => _ h2)) <;> cases h <;> exact hw

private theorem patListMatch_nil_iff (dag : DagView) (σ : Subst) (cs : List Nat) :
    PatListMatch dag σ [] cs ↔ cs = [] := by
  cases cs with
  | nil => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | cons _ _ => exact ⟨False.elim, fun h => by cases h⟩

private theorem patListMatch_cons_iff (dag : DagView) (σ : Subst) (p : Pat) (ps : List Pat)
    (cs : List Nat) :
    PatListMatch dag σ (p :: ps) cs ↔
      ∃ c rest, cs = c :: rest ∧ PatMatch dag σ p c ∧ PatListMatch dag σ ps rest := by
  cases cs with
  | nil => exact ⟨False.elim, fun ⟨_, _, h, _⟩ => by cases h⟩
  | cons c rest => exact ⟨fun h => ⟨c, rest, rfl, h.1, h.2⟩,
      fun ⟨_, _, heq, hp, hps⟩ => by cases heq; exact ⟨hp, hps⟩⟩

private theorem appvItemsMatch_nil_iff (dag : DagView) (σ : Subst) (cs : List Nat) :
    AppvItemsMatch dag σ [] cs ↔ cs = [] := Iff.rfl

private theorem appvItemsMatch_list_iff (dag : DagView) (σ : Subst) (l : Nat) (rest : List Pat)
    (cs : List Nat) :
    AppvItemsMatch dag σ (.list l :: rest) cs ↔
      ∃ slice tail, cs = slice ++ tail ∧ σ.lists l = some slice ∧
        AppvItemsMatch dag σ rest tail := Iff.rfl

private theorem appvItemsMatch_nonList_iff (dag : DagView) (σ : Subst)
    (p : Pat) (hnon : ∀ l, p ≠ .list l) (rest : List Pat) (cs : List Nat) :
    AppvItemsMatch dag σ (p :: rest) cs ↔
      ∃ c tail, cs = c :: tail ∧ PatMatch dag σ p c ∧ AppvItemsMatch dag σ rest tail := by
  cases p <;> first
    | exact Iff.rfl
    | exact (hnon _ rfl).elim

private theorem pat_eq_list_or_ne (p : Pat) : (∃ l, p = .list l) ∨ (∀ l, p ≠ .list l) := by
  cases p with
  | list l => exact Or.inl ⟨l, rfl⟩
  | _ => exact Or.inr (fun _ h => by cases h)

private theorem appvItemsDenotes_nonList_cons {tm : TheoryModel} {si : SemInst tm}
    {p : Pat} (hnon : ∀ l, p ≠ .list l) {rest : List Pat}
    {dv : DynVal tm.R tm.U tm.D} {tail : List (DynVal tm.R tm.U tm.D)}
    (hp : PatDenotes tm si p dv) (hrest : AppvItemsDenotes tm si rest tail) :
    AppvItemsDenotes tm si (p :: rest) (dv :: tail) := by
  cases p <;> try exact ⟨dv, tail, rfl, hp, hrest⟩
  exact (hnon _ rfl).elim

private theorem patTheoryWf_const (c : UInt16) :
    Pat.theoryWf (.const c) =
      match NodeOp.ofUInt16? c with
      | some sop => isRareConstOp sop
      | none => false := by unfold Pat.theoryWf; rfl

private theorem patTheoryWf_withGuard (g : Guard) (body : Pat) :
    Pat.theoryWf (.withGuard g body) = body.theoryWf := by
  conv => lhs; unfold Pat.theoryWf

private theorem patTheoryWf_app (op : UInt16) (args : List Pat) :
    Pat.theoryWf (.app op args) =
      ((match NodeOp.ofUInt16? op with
        | some sop => isRarePureOp sop
        | none => false) && args.all Pat.theoryWf) := by unfold Pat.theoryWf; rfl

private theorem patTheoryWf_appv (op : UInt16) (se : Bool) (items : List Pat) :
    Pat.theoryWf (.appv op se items) =
      ((match NodeOp.ofUInt16? op with
        | some sop => isVariadicOp sop
        | none => false) && items.all Pat.theoryWf) := by unfold Pat.theoryWf; rfl

mutual

/-- Soundness of syntactic pattern matching (`PatMatch`) w.r.t. denotational `PatDenotes`. -/
public theorem patMatch_patDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (p : Pat) (cur : Nat),
      cur < d.nNodes → p.theoryWf = true →
      PatMatch (toRareDagView d) σ p cur →
      PatDenotes (toTheoryModel M) (σ.toSemInst d M env) p (d.evalDagNode M cur env)
  | .var r, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    dsimp only [PatDenotes, Subst.toSemInst]
    rw [hm]; rfl
  | .wild w, cur, _, _, hm => by
    dsimp only [PatMatch] at hm
    dsimp only [PatDenotes, Subst.toSemInst]
    rw [hm]; rfl
  | .const c, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨_, hcode, hsz⟩
    rw [patTheoryWf_const] at hwfP; peel1 hwfP => sop hdec
    dsimp only [toRareDagView] at hcode hsz
    have hop : d.nodeOp? cur = some sop :=
      dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
    have hpure : isRarePureOp sop = true := isRarePureOp_of_isRareConstOp hwfP
    rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with ⟨cs, hcs, _, hev⟩
    have hcsNil : cs = [] := by
      rw [hcs] at hsz; cases cs with | nil => rfl | cons _ _ => cases hsz
    subst hcsNil
    have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev
    dsimp only [List.map] at hevPat; exact ⟨sop, hdec, hwfP, hevPat⟩
  | .num r, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm; rcases hm with ⟨hbw, _, ⟨z, hc⟩, hterm⟩
    have hev := rareNodeConst_int_of_bw_zero M hbw hc env
    exact ⟨z, hev, by dsimp only [Subst.toSemInst]; rw [hterm]; rfl⟩
  | .numx e, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm; rcases hm with ⟨v, he, hbw, _, hc⟩
    exact ⟨v, he, rareNodeConst_int_of_bw_zero M hbw hc env⟩
  | .bvlit rv rw, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm
    rcases hm with ⟨w, z, hwPos, hwLt, _, _, hbw, _, hc, htrv, hnrw⟩
    rcases rareNodeConst_bv_of_bw_pos M hwPos hbw hc env with ⟨h0', hlt', hev⟩
    exact ⟨w, z, hwPos, hwLt, h0', hlt', hev,
      by dsimp only [Subst.toSemInst]; rw [htrv]; rfl, hnrw⟩
  | .bvx k e1 e2, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm; rcases hm with ⟨w, z, hbvx, hbw, _, hc⟩
    rcases rareNodeConst_bv_of_bw_pos M (evalBvx_width_pos hbvx) hbw hc env with ⟨_, _, hev⟩
    exact ⟨w, z, hbvx, hev⟩
  | .withGuard g body, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rw [patTheoryWf_withGuard] at hwfP
    exact ⟨guardEval_imp_semGuardHolds hwf M hm.1,
      patMatch_patDenotes hwf M env body cur hcur hwfP hm.2⟩
  | .list l, _, _, _, hm => by exact hm
  | .app opCode args, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨_, hcode, hmList⟩
    rw [patTheoryWf_app, Bool.and_eq_true] at hwfP
    rcases hwfP with ⟨hwfOp, hwfArgs⟩
    peel1 hwfOp => sop hdec
    dsimp only [toRareDagView] at hcode hmList
    have hop : d.nodeOp? cur = some sop :=
      dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
    rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hwfOp env with ⟨cs, hcs, hcsLt, hev⟩
    rw [hcs] at hmList
    dsimp only at hmList
    exact ⟨sop, cs.map (fun c => d.evalDagNode M c env), hdec, hwfOp,
      patListMatch_patListDenotes hwf M env args cs
        (fun c hc => Nat.lt_trans (hcsLt c hc) hcur) hwfArgs hmList,
      evalPatPureOp?_eq_of_evalDagPureOp? M hwfOp hev⟩
  | .appv opCode se items, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨children, hdecmp, hitems⟩
    rw [patTheoryWf_appv, Bool.and_eq_true] at hwfP
    rcases hwfP with ⟨hwfOp, hwfItems⟩
    peel1 hwfOp => sop hdec
    have htoCode : sop.toUInt16 = opCode := Dag.toUInt16_of_nodeOpOfUInt16? hdec
    dsimp only [AppvDecomp, toRareDagView] at hdecmp
    rcases hdecmp with ⟨rfl, hnil⟩ | ⟨rfl, rfl⟩ | ⟨hlen, _, hcode, hargs⟩
    · have hnil' : rareNodeIsNil d sop.toUInt16 cur = true := by
        rw [htoCode]; exact hnil
      have hdenItems := appvItemsMatch_appvItemsDenotes hwf M env items []
        (fun _ hc => False.elim (List.not_mem_nil hc)) hwfItems hitems
      dsimp only [List.map] at hdenItems
      exact ⟨sop, [], hdec, hwfOp, hdenItems,
        Or.inl ⟨rfl, rareNodeIsNil_evalDagNode M hwfOp hnil' env⟩⟩
    · have hdenItems := appvItemsMatch_appvItemsDenotes hwf M env items [cur]
        (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hcur) hwfItems hitems
      dsimp only [List.map] at hdenItems
      exact ⟨sop, [d.evalDagNode M cur env], hdec, hwfOp, hdenItems, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · have hpure := isRarePureOp_of_isVariadicOp hwfOp
      have hop : d.nodeOp? cur = some sop :=
        dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
      rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with ⟨cs, hcs, hcsLt, hev⟩
      obtain rfl : children = cs := by rw [← hargs, hcs]
      have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev
      rw [evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hwfOp)
        .bool hpure] at hevPat
      have hlenPos : 1 ≤ (children.map (fun c => d.evalDagNode M c env)).length := by
        rw [List.length_map]; rcases hlen with h2 | ⟨h1, _⟩ <;> omega
      exact ⟨sop, children.map (fun c => d.evalDagNode M c env), hdec, hwfOp,
        appvItemsMatch_appvItemsDenotes hwf M env items children
          (fun c hc => Nat.lt_trans (hcsLt c hc) hcur) hwfItems hitems,
        Or.inr (Or.inr ⟨hlenPos, hevPat⟩)⟩

/-- Fixed-arity pattern list soundness (`PatListMatch → PatListDenotes`). -/
public theorem patListMatch_patListDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (ps : List Pat) (cs : List Nat),
      (∀ c ∈ cs, c < d.nNodes) → ps.all Pat.theoryWf = true →
      PatListMatch (toRareDagView d) σ ps cs →
      PatListDenotes (toTheoryModel M) (σ.toSemInst d M env) ps
        (cs.map fun c => d.evalDagNode M c env)
  | [], cs, _, _, hm => by
    rw [patListMatch_nil_iff] at hm; subst hm; rfl
  | p :: ps, cs, hcs, hwfPs, hm => by
    rw [patListMatch_cons_iff] at hm
    rcases hm with ⟨c, rest, rfl, hp, hps⟩
    simp only [List.all_cons, Bool.and_eq_true] at hwfPs
    have hcLt : c < d.nNodes := hcs c (List.mem_cons_self ..)
    have hrestLt : ∀ c' ∈ rest, c' < d.nNodes :=
      fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    exact ⟨d.evalDagNode M c env, rest.map (fun x => d.evalDagNode M x env), rfl,
      patMatch_patDenotes hwf M env p c hcLt hwfPs.1 hp,
      patListMatch_patListDenotes hwf M env ps rest hrestLt hwfPs.2 hps⟩

/-- Variadic pattern item list soundness (`AppvItemsMatch → AppvItemsDenotes`). -/
public theorem appvItemsMatch_appvItemsDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (items : List Pat) (cs : List Nat),
      (∀ c ∈ cs, c < d.nNodes) → items.all Pat.theoryWf = true →
      AppvItemsMatch (toRareDagView d) σ items cs →
      AppvItemsDenotes (toTheoryModel M) (σ.toSemInst d M env) items
        (cs.map fun c => d.evalDagNode M c env)
  | [], cs, _, _, hm => by
    rw [appvItemsMatch_nil_iff] at hm; subst hm; rfl
  | p :: rest, cs, hcs, hwfItems, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hwfItems
    rcases pat_eq_list_or_ne p with ⟨l, rfl⟩ | hnon
    · rw [appvItemsMatch_list_iff] at hm
      rcases hm with ⟨slice, tail, rfl, hsl, htail⟩
      have htailLt : ∀ c ∈ tail, c < d.nNodes :=
        fun c hc => hcs c (List.mem_append_right slice hc)
      refine ⟨slice.map (fun c => d.evalDagNode M c env),
        tail.map (fun c => d.evalDagNode M c env), List.map_append .., ?_,
        appvItemsMatch_appvItemsDenotes hwf M env rest tail htailLt hwfItems.2 htail⟩
      dsimp only [Subst.toSemInst]; rw [hsl]; rfl
    · rw [appvItemsMatch_nonList_iff _ _ _ hnon] at hm
      rcases hm with ⟨c, tail, rfl, hpMatch, htail⟩
      have hcLt : c < d.nNodes := hcs c (List.mem_cons_self ..)
      have htailLt : ∀ c' ∈ tail, c' < d.nNodes :=
        fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      exact appvItemsDenotes_nonList_cons hnon
        (patMatch_patDenotes hwf M env p c hcLt hwfItems.1 hpMatch)
        (appvItemsMatch_appvItemsDenotes hwf M env rest tail htailLt hwfItems.2 htail)

end

private theorem patListDenotes_all_prems {d : Dag.DagView} (M : Model d.sig)
    {si : SemInst (toTheoryModel M)} (env : VarEnv M.R M.U M.D)
    {ps : List Pat} {cids : List Nat}
    (hden : PatListDenotes (toTheoryModel M) si ps (cids.map fun c => d.evalDagNode M c env))
    (hholds : ∀ c ∈ cids, d.holdsNode M c env) :
    ∀ p ∈ ps, ∃ vp, PatDenotes (toTheoryModel M) si p vp ∧ dynHolds vp := by
  induction ps generalizing cids with
  | nil =>
    intro p hp; cases hp
  | cons p ps ih =>
    intro q hq
    cases cids with
    | nil =>
      dsimp only [PatListDenotes] at hden
      rcases hden with ⟨_, _, heq, _⟩
      cases heq
    | cons c rest =>
      dsimp only [PatListDenotes] at hden
      rcases hden with ⟨dv, dvRest, heq, hpDen, hpsDen⟩
      have hdvEq : dv = d.evalDagNode M c env := (List.cons.inj heq).1.symm
      have hrestEq : dvRest = rest.map (fun x => d.evalDagNode M x env) :=
        (List.cons.inj heq).2.symm
      rw [hdvEq] at hpDen
      rw [hrestEq] at hpsDen
      rcases List.mem_cons.mp hq with rfl | hqMem
      · exact ⟨d.evalDagNode M c env, hpDen, hholds c (List.mem_cons_self ..)⟩
      · exact ih hpsDen (fun c' hc' => hholds c' (List.mem_cons_of_mem c hc')) q hqMem

/-- Any `Rule.Sound` rule transfers directly from `PatMatch`/`guardEval` on `d : Dag.DagView`
to semantic truth (`d.holdsNode M concl env`). -/
public theorem rule_sound_dag {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {r : Rule} {σ : Subst} {concl : Nat} {prems : List Nat}
    (env : VarEnv M.R M.U M.D)
    (htwf : r.theoryWf = true) (hsound : r.Sound)
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems, c < d.nNodes)
    (hconclMatch : PatMatch (toRareDagView d) σ r.concl concl)
    (hpremsMatch : PatListMatch (toRareDagView d) σ r.prems prems)
    (hguards : ∀ g ∈ r.guards, guardEval (toRareDagView d) σ g = true)
    (hpremsHold : ∀ c ∈ prems, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  simp only [Rule.theoryWf, Bool.and_eq_true] at htwf
  have hgSem : ∀ g ∈ r.guards, SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g :=
    fun g hg => guardEval_imp_semGuardHolds hwf M (hguards g hg)
  have hpremsDen := patListMatch_patListDenotes hwf M env r.prems prems hpremsLt htwf.2 hpremsMatch
  have hpremsSem := patListDenotes_all_prems M env hpremsDen hpremsHold
  have hconclDen := patMatch_patDenotes hwf M env r.concl concl hconclLt htwf.1 hconclMatch
  exact hsound (toTheoryModel M) (σ.toSemInst d M env) hgSem hpremsSem
    (d.evalDagNode M concl env) hconclDen

/-- A semantically sound `RewriteRule` (`rr.Sound`) immediately yields a sound `Rule` when
lowered to `(rr.toRule NodeOp.eq.toUInt16)`. -/
public theorem RewriteRule.sound_toRule {rr : RewriteRule} (hs : rr.Sound) :
    (rr.toRule NodeOp.eq.toUInt16).Sound := by
  intro tm si hg hp vc hconcl
  dsimp only [RewriteRule.toRule, PatDenotes] at hconcl
  rcases hconcl with ⟨sop, childDvs, hdec, _, hlist, hev⟩
  have hsop : sop = .eq := by
    rw [NodeOp.ofUInt16?_toUInt16] at hdec
    exact (Option.some.inj hdec).symm
  subst hsop
  rcases hlist with ⟨vL, r1, rfl, hL, vR, r2, rfl, hR, hnil⟩
  have hnil' : r2 = [] := hnil
  subst hnil'
  dsimp only [evalPatPureOp?, evalTheoryOp?] at hev
  rcases vL with ⟨σL, a⟩
  rcases vR with ⟨σR, b⟩
  dsimp only [castDynList?, castDynVal?, bind, Option.bind] at hev
  simp only [↓reduceDIte] at hev
  by_cases hsort : σR = σL
  · subst hsort
    simp only [↓reduceDIte, Option.some.injEq] at hev
    subst hev
    have hEq := hs tm si hg hp ⟨σR, a⟩ ⟨σR, b⟩ hL hR rfl
    have haEq : a = b := eq_of_heq (Sigma.mk.inj hEq).2
    dsimp only [dynHolds]; exact haEq
  · rw [dite_eq_right hsort] at hev; cases hev

/-- End-to-end soundness of `rareVmExecStep` against a well-formed combined `Dag.DagView` and
an explicitly proved `Rule.Sound` rule decoded from ROM `rom`. -/
public theorem rareVmExecStep_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} {ruleId concl : Nat} {prems hints : Array Nat}
    {r : Rule} (hdec : decodeRomRule rom ruleId = some r)
    (htwf : r.theoryWf = true) (hsound : r.Sound)
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hstep : rareVmExecStep (toRareDagView d) rom ruleId concl prems hints = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  rcases rareVmExecStep_sound hstep with ⟨r', σ, hdec', _, hcm, hpm, hgm⟩
  have hrEq : r' = r := Option.some.inj (hdec'.symm.trans hdec)
  subst hrEq
  exact rule_sound_dag hwf M env htwf hsound hconclLt hpremsLt hcm hpm hgm hpremsHold

/-- End-to-end ROM-level soundness of `rareVmExecStep` under `SemRomSound rom`. -/
public theorem rareVmExecStep_rom_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} (hrom : SemRomSound rom)
    {ruleId concl : Nat} {prems hints : Array Nat}
    (hconclLt : concl < d.nNodes) (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hstep : rareVmExecStep (toRareDagView d) rom ruleId concl prems hints = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env) :
    d.holdsNode M concl env := by
  rcases rareVmExecStep_sound hstep with ⟨r, σ, hdec, _, hcm, hpm, hgm⟩
  cases hlu : romLookupEntry rom ruleId with
  | none => dsimp only [decodeRomRule] at hdec; rw [hlu] at hdec; cases hdec
  | some pair =>
    rcases pair with ⟨rmeta, ruleWords⟩
    rcases hrom ruleId rmeta ruleWords hlu with ⟨r', hdec', _, htwf', hsound'⟩
    dsimp only [decodeRomRule] at hdec hdec'
    rw [hlu] at hdec hdec'
    dsimp only at hdec hdec'
    have hrEq : r = r' := Option.some.inj (hdec.symm.trans hdec')
    subst hrEq
    exact rule_sound_dag hwf M env htwf' hsound' hconclLt hpremsLt hcm hpm hgm hpremsHold

/-- End-to-end rewrite soundness of `rareVmExec` against `Dag.DagView` (`d.evalDagNode M lhs env =
d.evalDagNode M rhs env`), with `eqOp := NodeOp.eq.toUInt16`. -/
public theorem rareVmExec_dag_sound {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {rom : ByteArray} {ruleId lhs rhs : Nat} {prems hints : Array Nat}
    {rr : RewriteRule}
    (hdec : decodeRomRule rom ruleId = some (rr.toRule NodeOp.eq.toUInt16))
    (htwf : rr.theoryWf = true) (hsound : rr.Sound)
    (hlhsLt : lhs < d.nNodes) (hrhsLt : rhs < d.nNodes)
    (hpremsLt : ∀ c ∈ prems.toList, c < d.nNodes)
    (hexec : rareVmExec (toRareDagView d) rom ruleId lhs rhs prems hints NodeOp.eq.toUInt16 = true)
    (env : VarEnv M.R M.U M.D)
    (hpremsHold : ∀ c ∈ prems.toList, d.holdsNode M c env)
    (hsortEq : d.nodeSort lhs = d.nodeSort rhs) :
    d.evalDagNode M lhs env = d.evalDagNode M rhs env := by
  rcases rareVmExec_match_sound hexec with
    ⟨patL, patR, premsPat, guards, σ, hdec', hml, hmr, hpm, hgm⟩
  have hrEq : Rule.mk (Pat.app NodeOp.eq.toUInt16 [patL, patR]) premsPat guards =
      rr.toRule NodeOp.eq.toUInt16 :=
    Option.some.inj (hdec'.symm.trans hdec)
  have hpremsPat : premsPat = rr.prems := congrArg Rule.prems hrEq
  have hguardsEq : guards = rr.guards := congrArg Rule.guards hrEq
  have hconclEq := congrArg Rule.concl hrEq
  have hpatL : patL = rr.lhs := by
    dsimp only [RewriteRule.toRule] at hconclEq
    simp only [Pat.app.injEq, List.cons.injEq] at hconclEq
    exact hconclEq.2.1
  have hpatR : patR = rr.rhs := by
    dsimp only [RewriteRule.toRule] at hconclEq
    simp only [Pat.app.injEq, List.cons.injEq] at hconclEq
    exact hconclEq.2.2.1
  subst hpremsPat hguardsEq hpatL hpatR
  simp only [RewriteRule.theoryWf, Bool.and_eq_true] at htwf
  have hgSem : ∀ g ∈ rr.guards, SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g :=
    fun g hg => guardEval_imp_semGuardHolds hwf M (hgm g hg)
  have hpremsDen := patListMatch_patListDenotes hwf M env rr.prems prems.toList hpremsLt htwf.2 hpm
  have hpremsSem := patListDenotes_all_prems M env hpremsDen hpremsHold
  have hdenL := patMatch_patDenotes hwf M env rr.lhs lhs hlhsLt htwf.1.1 hml
  have hdenR := patMatch_patDenotes hwf M env rr.rhs rhs hrhsLt htwf.1.2 hmr
  have hsEq : (d.evalDagNode M lhs env).1 = (d.evalDagNode M rhs env).1 := by
    rw [dag_evalDagNode_sort_all hwf M lhs env, dag_evalDagNode_sort_all hwf M rhs env, hsortEq]
  exact hsound (toTheoryModel M) (σ.toSemInst d M env) hgSem hpremsSem
    (d.evalDagNode M lhs env) (d.evalDagNode M rhs env) hdenL hdenR hsEq

end LeanQbe.T.Examples.Cpc.Rare
