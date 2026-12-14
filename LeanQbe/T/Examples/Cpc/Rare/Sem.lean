/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Match
public import LeanQbe.T.Examples.Cpc.Rare.SemFold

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
    (h : (a != b) = false) : a = b :=
  beq_iff_eq.mp (by cases hb : (a == b) with | false => simp [bne, hb] at h | true => rfl)

private theorem arityCode_eq_of_bne_false {a b : ArityCode}
    (h : (a != b) = false) : a = b :=
  (ArityCode.beq_iff a b).mp
    (by cases hb : (a == b) with | false => simp [bne, hb] at h | true => rfl)

private theorem arityCode_eq_of_beq {a b : ArityCode}
    (h : (a == b) = true) : a = b := (ArityCode.beq_iff a b).mp h

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem bool_or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem false_ne_true (h : false = true) : False := by cases h

private theorem none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

private theorem optBind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩

private theorem ite_none_false {b : Bool} {α : Type} {x : Option α} {y : α}
    (h : (if b = true then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩

private theorem ite_some_true {b : Bool} {α : Type} {a y : α}
    (h : (if b = true then some a else none) = some y) : b = true ∧ a = y := by
  cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

private theorem decide_false_lt_of_ge {a b : Nat} (h : decide (a ≥ b) = false) : a < b :=
  Nat.lt_of_not_le (of_decide_eq_false h)

private theorem dag_node_local_rec {d : Dag.DagView} (hwf : d.Wf) {nid : Nat} (hn : nid < d.nNodes)
    {P : Prop} (k : ∀ r info locSorts locSyms pref,
      d.nodeRec? nid = some r → pref.size = nid →
      validateNodeRec? (d.poolForNode nid) (d.litsForNode nid) locSorts locSyms pref r = some info →
      P) : P := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨_, _, _, hvt, _⟩
  exact (d.allNodes_node_local_spec hvt hn).elim fun r e1 =>
    e1.elim fun info e2 => e2.elim fun locSorts e3 => e3.elim fun locSyms e4 =>
    e4.elim fun pref h => k r info locSorts locSyms pref h.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2

public theorem dag_nodeRec?_none_of_ge {d : Dag.DagView} {nid : Nat} (hge : d.nNodes ≤ nid) :
    d.nodeRec? nid = none := by
  unfold Dag.DagView.nodeRec? Dag.DagView.nNodes at *
  have hp : ¬ nid < d.prob.nodes.size := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hge)
  have hc : ¬ nid - d.prob.nodes.size < d.cert.nodesX.size :=
    Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hge))
  rw [dite_eq_right hp, dite_eq_right hc]

public theorem dag_evalDagNode_sort_all {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    (nid : Nat) (env : VarEnv M.R M.U M.D) :
    (d.evalDagNode M nid env).1 = d.nodeSort nid := by
  by_cases hlt : nid < d.nNodes
  · exact d.dagWf_evalDagNode_sort hwf M hlt env
  · have hnone : d.nodeRec? nid = none := dag_nodeRec?_none_of_ge (Nat.le_of_not_lt hlt)
    rw [d.evalDagNode_eq M nid env]
    unfold Dag.evalDagStep Dag.evalDagStep?
    rw [hnone]; rfl

public theorem dag_nodeOp?_of_lt {d : Dag.DagView} (hwf : d.Wf) {nid : Nat}
    (hn : nid < d.nNodes) :
    ∃ op : NodeOp, d.nodeOp? nid = some op ∧ op.toUInt16 = d.nodeOpCode nid :=
  dag_node_local_rec hwf hn fun r _ _ _ _ hr _ hrec => by
    rcases (Dag.validateNodeRec?_inv hrec).2.1 with ⟨op, hop⟩
    exact ⟨op, by unfold Dag.DagView.nodeOp?; rw [hr]; exact hop,
      by unfold Dag.DagView.nodeOpCode; rw [hr]; exact Dag.toUInt16_of_nodeOpOfUInt16? hop⟩

public theorem dag_nodeOp?_of_nodeOpCode {d : Dag.DagView} (hwf : d.Wf) {nid : Nat}
    (hn : nid < d.nNodes) {opCode : UInt16} {sop : NodeOp}
    (hdec : NodeOp.ofUInt16? opCode = some sop) (hcode : d.nodeOpCode nid = opCode) :
    d.nodeOp? nid = some sop := by
  rcases dag_nodeOp?_of_lt hwf hn with ⟨op, hop, hto⟩
  have h1 : NodeOp.ofUInt16? op.toUInt16 = some sop := by rw [hto, hcode]; exact hdec
  rw [NodeOp.ofUInt16?_toUInt16] at h1
  exact Option.some.inj h1 ▸ hop

public theorem dag_intLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid : Nat}
    {z : Int} (hz : d.intLitAt? nid = some z) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.nodeBitWidth nid = 0 ∧
      d.evalDagNode M nid env = ⟨.int, z⟩ := by
  unfold Dag.DagView.intLitAt? at hz
  rcases optBind_some hz with ⟨r, hr, hz⟩
  rcases ite_none_false hz with ⟨har, hz⟩
  rcases ite_none_false hz with ⟨hbad, hz⟩
  rcases optBind_some hz with ⟨limbs, hlim, hz⟩
  have harEq : r.ar = .literal := arityCode_eq_of_bne_false har
  have hsortInt : d.nodeSort nid = .int := by
    unfold Dag.DagView.nodeSort; rw [hr]; exact eq_of_bne_false (bool_or_false hbad).1
  have hbw0 : d.nodeBitWidth nid = 0 := by unfold Dag.DagView.nodeBitWidth; rw [hsortInt]
  by_cases hpos : r.op == NodeOp.intPos.toUInt16
  · rw [ite_eq_left hpos] at hz
    rcases (ite_some_true hz).2 with rfl
    exact ⟨hsortInt, hbw0, d.evalDagNode_intPos M hr (beq_iff_eq.mp hpos) harEq hlim env⟩
  · rw [ite_eq_right hpos] at hz
    by_cases hneg : r.op == NodeOp.intNeg.toUInt16
    · rw [ite_eq_left hneg] at hz
      rcases (ite_some_true hz).2 with rfl
      exact ⟨hsortInt, hbw0, d.evalDagNode_intNeg M hr (beq_iff_eq.mp hneg) harEq hlim env⟩
    · rw [ite_eq_right hneg] at hz; cases hz

public theorem dag_natLitAt?_evalDagNode {d : Dag.DagView} (M : Model d.sig) {nid n : Nat}
    (hn : d.natLitAt? nid = some n) (env : VarEnv M.R M.U M.D) :
    d.nodeSort nid = .int ∧ d.evalDagNode M nid env = ⟨.int, Int.ofNat n⟩ := by
  unfold Dag.DagView.natLitAt? at hn
  rcases optBind_some hn with ⟨r, hr, hn⟩
  rcases ite_none_false hn with ⟨h1, hn⟩
  rcases ite_none_false hn with ⟨h2, hn⟩
  rcases optBind_some hn with ⟨limbs, hlim, hn⟩
  rcases bool_or_false h1 with ⟨har, hop⟩
  have hsortInt : d.nodeSort nid = .int := by
    unfold Dag.DagView.nodeSort; rw [hr]; exact eq_of_bne_false (bool_or_false h2).1
  rcases (ite_some_true hn).2 with rfl
  exact ⟨hsortInt,
    d.evalDagNode_intPos M hr (eq_of_bne_false hop) (arityCode_eq_of_bne_false har) hlim env⟩

public theorem rareBvLitConst?_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid w n : Nat} (hbv : rareBvLitConst? d nid = some (w, n))
    (env : VarEnv M.R M.U M.D) :
    0 < w ∧ d.nodeSort nid = .bv w ∧ d.nodeBitWidth nid = w ∧ n < 2 ^ w ∧
      d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w n⟩ := by
  dsimp only [rareBvLitConst?] at hbv
  rcases optBind_some hbv with ⟨r, hr, hbv⟩
  rcases ite_none_false hbv with ⟨hbad, hbv⟩
  rcases bool_or_false (bool_or_false hbad).1 with ⟨har, hop⟩
  generalize hns : d.nodeSort nid = ns at hbv
  cases ns with
  | bv w' =>
    rcases ite_none_false hbv with ⟨hw0, hbv⟩
    rcases optBind_some hbv with ⟨limbs, hlim, hbv⟩
    rcases ite_some_true hbv with ⟨hcan, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h] at hw0; cases hw0),
      rfl, (by unfold Dag.DagView.nodeBitWidth; rw [hns]),
      limbsToNat_lt_of_bvLitCanonicalB limbs w' hcan,
      d.evalDagNode_bvLit M hr (eq_of_bne_false hop) (arityCode_eq_of_bne_false har) hns hlim env⟩
  | _ => exact (none_ne_some hbv).elim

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
    rw [hi] at hz; rcases Option.some.inj hz with rfl
    exact Or.inl (dag_intLitAt?_evalDagNode M hi env)
  | none =>
    rw [hi] at hz; dsimp only at hz
    generalize hbv : rareBvLitConst? d nid = obv at hz
    cases obv with
    | none => cases hz
    | some p =>
      rcases p with ⟨w, n⟩; rcases Option.some.inj hz with rfl
      have h := rareBvLitConst?_evalDagNode M hbv env
      exact Or.inr ⟨w, h.1, Int.zero_le_ofNat n, Int.ofNat_lt.mpr h.2.2.2.1,
        h.2.1, h.2.2.1, h.2.2.2.2⟩

public theorem rareNodeConst_int_of_bw_zero {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {z : Int} (hbw : d.nodeBitWidth nid = 0)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    d.evalDagNode M nid env = ⟨.int, z⟩ :=
  (rareNodeConst_evalDagNode M hz env).elim (fun h => h.2.2)
    (fun h => h.elim fun _ hb => (Nat.ne_of_gt hb.1 (hb.2.2.2.2.1.symm.trans hbw)).elim)

public theorem rareNodeConst_bv_of_bw_pos {d : Dag.DagView} (M : Model d.sig)
    {nid w : Nat} {z : Int} (hw : 0 < w) (hbw : d.nodeBitWidth nid = w)
    (hz : rareNodeConst d nid = some z) (env : VarEnv M.R M.U M.D) :
    0 ≤ z ∧ z < 2 ^ w ∧ d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w z.toNat⟩ :=
  (rareNodeConst_evalDagNode M hz env).elim
    (fun h => (Nat.ne_of_gt hw (hbw.symm.trans h.2.1)).elim)
    (fun h => h.elim fun _ hb => by
      cases hb.2.2.2.2.1.symm.trans hbw; exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.2.2⟩)

public theorem bitVec_ofNat_allOnes (w : Nat) :
    BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)

private theorem rareBvLit_nil_elim {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {env : VarEnv M.R M.U M.D} {f : Nat → Nat}
    (h : (match rareBvLitConst? d nid with
      | some (w, n) => decide (0 < w) && (n == f w)
      | none => false) = true) :
    ∃ w, 0 < w ∧ d.evalDagNode M nid env = ⟨.bv w, BitVec.ofNat w (f w)⟩ := by
  generalize hbv : rareBvLitConst? d nid = obv at h
  cases obv with
  | none => cases h
  | some wn =>
    rcases wn with ⟨w, n⟩
    rcases bool_and_elim h with ⟨hwPos, hn⟩
    rcases beq_iff_eq.mp hn with rfl
    exact ⟨w, of_decide_eq_true hwPos, (rareBvLitConst?_evalDagNode M hbv env).2.2.2.2⟩

public theorem rareNodeIsNil_evalDagNode {d : Dag.DagView} (M : Model d.sig)
    {nid : Nat} {sop : NodeOp} (hv : isVariadicOp sop = true)
    (hnil : rareNodeIsNil d sop.toUInt16 nid = true) (env : VarEnv M.R M.U M.D) :
    IsVariadicNil (toTheoryModel M) sop (d.evalDagNode M nid env) := by
  dsimp only [rareNodeIsNil] at hnil
  rw [NodeOp.ofUInt16?_toUInt16] at hnil
  generalize hr : d.nodeRec? nid = or at hnil
  cases or with
  | none => exact (false_ne_true hnil).elim
  | some r =>
    rcases isVariadicOp_cases hv with (rfl | rfl | rfl) | hI | hB
    · dsimp only at hnil; rcases bool_and_elim hnil with ⟨h1, h2⟩
      exact (d.evalDagNode_boolTrue M hr (beq_iff_eq.mp h2) (arityCode_eq_of_beq h1) env).1
    · dsimp only at hnil; rcases bool_and_elim hnil with ⟨h1, h2⟩
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp h2) (arityCode_eq_of_beq h1) env).1
    · dsimp only at hnil; rcases bool_and_elim hnil with ⟨h1, h2⟩
      exact (d.evalDagNode_boolFalse M hr (beq_iff_eq.mp h2) (arityCode_eq_of_beq h1) env).1
    · rcases isIntVariadicOp_cases hI with rfl | rfl <;>
        (dsimp only at hnil; exact (dag_intLitAt?_evalDagNode M (beq_iff_eq.mp hnil) env).2.2)
    · rcases isBvVariadicOp_cases hB with rfl | rfl | rfl | rfl | rfl
      · dsimp only at hnil
        rcases rareBvLit_nil_elim M (f := fun w => 2 ^ w - 1) hnil with ⟨w, hwPos, hev⟩
        exact ⟨w, hwPos, by dsimp only [toTheoryModel]; rw [hev, bitVec_ofNat_allOnes w]⟩
      · dsimp only at hnil; exact rareBvLit_nil_elim M (f := fun _ => 0) hnil
      · dsimp only at hnil; exact rareBvLit_nil_elim M (f := fun _ => 0) hnil
      · dsimp only at hnil; exact rareBvLit_nil_elim M (f := fun _ => 0) hnil
      · dsimp only at hnil; exact rareBvLit_nil_elim M (f := fun _ => 1) hnil

private theorem extractPoolChildren?_of_bounded (pool : Array UInt32) (bound off cnt : Nat) :
    ∀ bcs : List { c : Nat // c < bound },
      extractBoundedPoolChildren? pool bound off cnt = some bcs →
      extractPoolChildren? pool bound off cnt = some (bcs.map Subtype.val) := by
  induction cnt generalizing off with
  | zero =>
    intro bcs h
    dsimp only [extractBoundedPoolChildren?] at h; rcases Option.some.inj h with rfl; rfl
  | succ k ih =>
    intro bcs h
    dsimp only [extractBoundedPoolChildren?, extractPoolChildren?] at h ⊢
    rcases Wire.dite_none_elim h with ⟨hoff, h⟩
    rcases Wire.dite_none_elim h with ⟨hc, h⟩
    generalize hrec : extractBoundedPoolChildren? pool bound (off + 1) k = or at h
    cases or with
    | none => cases h
    | some rest =>
      rcases Option.some.inj h with rfl
      rw [dite_eq_left hoff, ite_eq_left hc, ih (off + 1) rest hrec]; rfl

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
  exact dag_node_local_rec hwf hcur fun r _ _ _ pref hr hpsz hrec => by
    have hrop : NodeOp.ofUInt16? r.op = some op := by
      unfold Dag.DagView.nodeOp? at hop; rw [hr] at hop; exact hop
    rw [hev]
    rcases r with ⟨a0, a1, rop, ar, sortId⟩
    cases ar with
    | literal =>
      rcases Wire.validateNodeRec?_lit_inv hrec rfl with ⟨_, op', _, hop', _, _, _, _, hlit⟩
      rcases Option.some.inj (hop'.symm.trans hrop) with rfl
      rcases hlit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _⟩ <;> cases hpure
    | symRef =>
      dsimp only [validateNodeRec?] at hrec
      rcases Wire.dite_none_elim hrec with ⟨_, hrec⟩; rcases optBind_some hrec with ⟨op', hp, hrec⟩
      rcases Option.some.inj (hp.symm.trans hrop) with rfl
      rcases NodeOp.eq_of_bne_false (bool_or_false (ite_none_false hrec).1).1 with rfl
      cases hpure
    | symApp =>
      dsimp only [validateNodeRec?] at hrec
      rcases Wire.dite_none_elim hrec with ⟨_, hrec⟩; rcases optBind_some hrec with ⟨op', hp, hrec⟩
      rcases Option.some.inj (hp.symm.trans hrop) with rfl
      rcases NodeOp.eq_of_bne_false
        (bool_or_false (bool_or_false (ite_none_false hrec).1).1).1 with rfl; cases hpure
    | inline0 =>
      dsimp only [validateNodeRec?] at hrec
      rcases Wire.dite_none_elim hrec with ⟨_, hrec⟩; rcases optBind_some hrec with ⟨_, _, hrec⟩
      rcases bool_or_false (ite_none_false hrec).1 with ⟨h1, ha1⟩
      have ha0 := eq_of_bne_false (bool_or_false h1).2; have ha1' := eq_of_bne_false ha1
      unfold Dag.evalDagStep? at hstep; rw [hr] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [hrop] at hstep
      refine ⟨[], ?_, fun _ hc => (List.not_mem_nil hc).elim, hstep⟩
      unfold Dag.DagView.nodeChildren?; rw [hr]; dsimp only [bind, Option.bind]; rw [ha0, ha1']
      rfl
    | inline1 =>
      dsimp only [validateNodeRec?] at hrec
      rcases Wire.dite_none_elim hrec with ⟨_, hrec⟩; rcases optBind_some hrec with ⟨_, _, hrec⟩
      rcases bool_or_false (ite_none_false hrec).1 with ⟨h1, ha1⟩
      have hc0 : a0.toNat < cur := hpsz ▸ decide_false_lt_of_ge (bool_or_false h1).2
      have ha1' := eq_of_bne_false ha1
      unfold Dag.evalDagStep? at hstep; rw [hr] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [hrop] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [dite_eq_left hc0] at hstep
      refine ⟨[a0.toNat], ?_,
        fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hc0, hstep⟩
      unfold Dag.DagView.nodeChildren?; rw [hr]; dsimp only [bind, Option.bind]
      rw [ha1', decide_eq_true hc0]; rfl
    | inline2 =>
      dsimp only [validateNodeRec?] at hrec
      rcases Wire.dite_none_elim hrec with ⟨_, hrec⟩; rcases optBind_some hrec with ⟨_, _, hrec⟩
      rcases bool_or_false (ite_none_false hrec).1 with ⟨h1, ha1⟩
      have hc0 : a0.toNat < cur := hpsz ▸ decide_false_lt_of_ge (bool_or_false h1).2
      have hc1 : a1.toNat < cur := hpsz ▸ decide_false_lt_of_ge ha1
      unfold Dag.evalDagStep? at hstep; rw [hr] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [hrop] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [dite_eq_left hc0, dite_eq_left hc1] at hstep
      refine ⟨[a0.toNat, a1.toNat], ?_, ?_, hstep⟩
      · unfold Dag.DagView.nodeChildren?; rw [hr]; dsimp only [bind, Option.bind]
        rw [decide_eq_true hc0, decide_eq_true hc1]; rfl
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hc0
        · rcases List.mem_singleton.mp hc' with rfl; exact hc1
    | pooled =>
      unfold Dag.evalDagStep? at hstep; rw [hr] at hstep
      dsimp only [bind, Option.bind] at hstep; rw [hrop] at hstep
      dsimp only [bind, Option.bind] at hstep
      rcases optBind_some hstep with ⟨bChildren, hb, hstep⟩
      rw [nodeOp_not_forall_of_nobind hnb, nodeOp_not_exists_of_nobind hnb] at hstep
      refine ⟨bChildren.map Subtype.val, ?_,
        fun c hc => by rcases List.mem_map.mp hc with ⟨⟨_, hc'⟩, _, rfl⟩; exact hc',
        by rw [List.map_map]; exact hstep⟩
      unfold Dag.DagView.nodeChildren?; rw [hr]; dsimp only [bind, Option.bind]
      exact extractPoolChildren?_of_bounded _ cur a0.toNat a1.toNat bChildren hb

private theorem evalPureOpWith?_eq_evalTheoryOp? (tm : TheoryModel) (natAt? : Nat → Option Nat)
    (op : NodeOp) (declSort : SmtSort) (cs : List Nat) (vs : List (DynVal tm.R tm.U tm.D))
    (hidx : isIndexedBvOp op = false) :
    evalPureOpWith? tm natAt? op declSort cs vs = evalTheoryOp? tm op declSort vs := by
  cases op with
  | bvextract | bvZeroExtend | bvSignExtend | bvRepeat
  | bvRotateLeft | bvRotateRight | intToBv => cases hidx
  | _ => rfl

private theorem evalIdx1_bv_step {d : Dag.DagView} (M : Model d.sig)
    {cK : Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    {f : Nat → DynVal M.R M.U M.D} {g : DynVal M.R M.U M.D → Option (DynVal M.R M.U M.D)}
    (hg : ∀ k, g ⟨.int, Int.ofNat k⟩ = some (f k))
    (hev : (d.natLitAt? cK >>= fun k => some (f k)) = some dv) :
    g (d.evalDagNode M cK env) = some dv := by
  rcases optBind_some hev with ⟨k, hk, hsome⟩
  rw [(dag_natLitAt?_evalDagNode M hk env).2, hg k]; exact hsome

private theorem evalIdx1_not_bv {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} {declSort : SmtSort} {cK cX : Nat} {v0 : DynVal M.R M.U M.D}
    {sx : SmtSort} {x : Value M.R M.U M.D sx} {dv : DynVal M.R M.U M.D}
    (h1 : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    (hnb : ∀ w, sx ≠ .bv w)
    (hev : Dag.evalDagPureOp? d M op declSort [cK, cX] [v0, ⟨sx, x⟩] = some dv) : False := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    (cases sx <;> first | exact hnb _ rfl | exact none_ne_some hev)

private theorem evalIdx1_ne2 {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} {declSort : SmtSort} {cs : List Nat} {vs : List (DynVal M.R M.U M.D)}
    {dv : DynVal M.R M.U M.D}
    (h1 : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    (hne : ∀ a b, cs ≠ [a, b])
    (hev : Dag.evalDagPureOp? d M op declSort cs vs = some dv) : False := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> exact none_ne_some hev
  · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> exact none_ne_some hev
  · exact hne a b rfl
  · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> exact none_ne_some hev

public theorem evalPatPureOp?_eq_of_evalDagPureOp? {d : Dag.DagView} (M : Model d.sig)
    {op : NodeOp} (hpure : isRarePureOp op = true) {declSort : SmtSort}
    {cs : List Nat} {env : VarEnv M.R M.U M.D} {dv : DynVal M.R M.U M.D}
    (hev : Dag.evalDagPureOp? d M op declSort cs
      (cs.map fun c => d.evalDagNode M c env) = some dv) :
    evalPatPureOp? (toTheoryModel M) op
      (cs.map fun c => d.evalDagNode M c env) = some dv := by
  cases hidx : isIndexedBvOp op with
  | false =>
    rw [evalPatPureOp?_eq_evalTheoryOp? hidx declSort hpure]
    rwa [← evalPureOpWith?_eq_evalTheoryOp? (toTheoryModel M) d.natLitAt? op declSort cs _ hidx]
  | true =>
    rcases isIndexedBvOp_cases hidx with rfl | h1 | rfl
    · rcases cs with _ | ⟨cHi, _ | ⟨cLo, _ | ⟨cX, _ | _⟩⟩⟩ <;> try exact (none_ne_some hev).elim
      dsimp only [List.map, Dag.evalDagPureOp?, evalPureOpWith?] at hev ⊢
      generalize d.evalDagNode M cX env = dvX at hev ⊢
      rcases dvX with ⟨sx, x⟩
      cases sx with
      | bv wx =>
        rcases optBind_some hev with ⟨hi, hhi, hev⟩
        rcases optBind_some hev with ⟨lo, hlo, hsome⟩
        dsimp only [evalPatPureOp?, toTheoryModel]
        rw [(dag_natLitAt?_evalDagNode M hhi env).2, (dag_natLitAt?_evalDagNode M hlo env).2]
        exact hsome
      | _ => exact (none_ne_some hev).elim
    · rcases cs with _ | ⟨cK, _ | ⟨cX, _ | _⟩⟩
      · exact (evalIdx1_ne2 M h1 (fun _ _ h => by cases h) hev).elim
      · exact (evalIdx1_ne2 M h1 (fun _ _ h => by cases h) hev).elim
      · dsimp only [List.map] at hev ⊢
        generalize d.evalDagNode M cX env = dvX at hev ⊢
        rcases dvX with ⟨sx, x⟩
        cases sx with
        | bv wx =>
          rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
            exact evalIdx1_bv_step M
              (g := fun v => evalPatPureOp? (toTheoryModel M) _ [v, ⟨.bv wx, x⟩]) (fun _ => rfl) hev
        | _ => exact (evalIdx1_not_bv M h1 (fun _ h => by cases h) hev).elim
      · exact (evalIdx1_ne2 M h1 (fun _ _ h => by cases h) hev).elim
    · rcases cs with _ | ⟨cW, _ | ⟨cN, _ | _⟩⟩ <;> try exact (none_ne_some hev).elim
      dsimp only [List.map, Dag.evalDagPureOp?, evalPureOpWith?] at hev ⊢
      generalize d.evalDagNode M cN env = dvN at hev ⊢
      rcases dvN with ⟨sn, n⟩
      cases sn with
      | int =>
        exact evalIdx1_bv_step M
          (g := fun v => evalPatPureOp? (toTheoryModel M) .intToBv [v, ⟨.int, n⟩])
          (fun _ => rfl) hev
      | _ => exact (none_ne_some hev).elim

private theorem smtSort_bv_of_width {s : SmtSort} {w : Nat} (hw : 0 < w)
    (hbw : smtBvWidth s = w) : s = .bv w := by
  cases s with
  | bv w' => exact congrArg SmtSort.bv hbw
  | _ => cases hbw; cases hw

private theorem evalDagNode_sort_bv_of_width {d : Dag.DagView} (hwf : d.Wf)
    (M : Model d.sig) {nid w : Nat} (hw : 0 < w)
    (hbw : d.nodeBitWidth nid = w) (env : VarEnv M.R M.U M.D) :
    ∃ x : BitVec w, d.evalDagNode M nid env = ⟨.bv w, x⟩ := by
  have hs : (d.evalDagNode M nid env).1 = .bv w :=
    (dag_evalDagNode_sort_all hwf M nid env).trans (smtSort_bv_of_width hw hbw)
  rcases hev : d.evalDagNode M nid env with ⟨σ, x⟩
  rw [hev] at hs; cases hs; exact ⟨x, rfl⟩

private theorem smtSort_bool_of_tag {s : SmtSort} (h : sortTagOfSmtSort s = .bool) :
    s = .bool := by cases s <;> first | rfl | cases h

private theorem smtSort_int_of_tag {s : SmtSort} (h : sortTagOfSmtSort s = .int) :
    s = .int := by cases s <;> first | rfl | cases h

private theorem smtSort_real_of_tag {s : SmtSort} (h : sortTagOfSmtSort s = .real) :
    s = .real := by cases s <;> first | rfl | cases h

private theorem smtSort_seq_of_tag {s : SmtSort} (h : sortTagOfSmtSort s = .seq) :
    ∃ elem, s = .seq elem := by cases s <;> first | exact ⟨_, rfl⟩ | cases h

private theorem effectiveSort_eq_sortTag (d : Dag.DagView) (x : Nat) :
    (toRareDagView d).effectiveSort x = sortTagOfSmtSort (d.nodeSort x) := by
  dsimp only [DagView.effectiveSort, toRareDagView]
  by_cases hw : d.nodeBitWidth x > 0
  · rw [ite_eq_left hw]
    rw [smtSort_bv_of_width hw (rfl : smtBvWidth (d.nodeSort x) = d.nodeBitWidth x)]; rfl
  · rw [ite_eq_right hw]

private theorem toSemInst_terms_some {d : Dag.DagView} {M : Model d.sig} {σ : Subst}
    {env : VarEnv M.R M.U M.D} {r t : Nat} (ht : σ.terms r = some t) :
    (σ.toSemInst d M env).terms r = some (d.evalDagNode M t env) := by
  dsimp only [Subst.toSemInst]; rw [ht]; rfl

public theorem guardEval_imp_semGuardHolds {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} {env : VarEnv M.R M.U M.D} {g : Guard}
    (hg : guardEval (toRareDagView d) σ g = true) :
    SemGuardHolds (toTheoryModel M) (σ.toSemInst d M env) g := by
  cases g with
  | sort r kind =>
    dsimp only [guardEval] at hg
    generalize ht : σ.terms r = ot at hg
    cases ot with
    | none => exact (false_ne_true hg).elim
    | some t =>
      refine ⟨d.evalDagNode M t env, toSemInst_terms_some ht, ?_⟩
      have hsort := dag_evalDagNode_sort_all hwf M t env
      cases kind with
      | bool =>
        have htag := beq_iff_eq.mp (bool_and_elim hg).1
        rw [effectiveSort_eq_sortTag] at htag; exact hsort.trans (smtSort_bool_of_tag htag)
      | int =>
        have htag := beq_iff_eq.mp (bool_and_elim hg).1
        rw [effectiveSort_eq_sortTag] at htag; exact hsort.trans (smtSort_int_of_tag htag)
      | real =>
        have htag := beq_iff_eq.mp (bool_and_elim hg).1
        rw [effectiveSort_eq_sortTag] at htag; exact hsort.trans (smtSort_real_of_tag htag)
      | seq =>
        have htag := beq_iff_eq.mp (bool_and_elim hg).1
        rw [effectiveSort_eq_sortTag] at htag
        rcases smtSort_seq_of_tag htag with ⟨elem, hs⟩; exact ⟨elem, hsort.trans hs⟩
      | bv rw =>
        dsimp only at hg
        generalize hw : σ.nums rw = ow at hg
        cases ow with
        | none => exact (false_ne_true hg).elim
        | some w =>
          rcases bool_and_elim hg with ⟨h1, hbwW⟩
          rcases bool_and_elim h1 with ⟨h2, hwLt⟩
          have hwPos : 0 < w := of_decide_eq_true (bool_and_elim h2).2
          rcases evalDagNode_sort_bv_of_width hwf M hwPos (beq_iff_eq.mp hbwW) env with ⟨x, hx⟩
          exact ⟨w, hw, hwPos, of_decide_eq_true hwLt, by dsimp only [toTheoryModel]; rw [hx]⟩
      | same r2 =>
        dsimp only at hg
        generalize ht2 : σ.terms r2 = ot2 at hg
        cases ot2 with
        | none => exact (false_ne_true hg).elim
        | some t2 =>
          rcases bool_and_elim (bool_and_elim hg).1 with ⟨heff, hbwS⟩
          refine ⟨d.evalDagNode M t2 env, toSemInst_terms_some ht2, ?_⟩
          rw [hsort, dag_evalDagNode_sort_all hwf M t2 env]
          exact ⟨by rw [← effectiveSort_eq_sortTag, ← effectiveSort_eq_sortTag]
                    exact beq_iff_eq.mp heff,
            beq_iff_eq.mp hbwS⟩
  | numv rn r =>
    dsimp only [guardEval] at hg
    generalize ht : σ.terms r = ot at hg
    generalize hn : σ.nums rn = on at hg
    cases ot with
    | none => exact (false_ne_true hg).elim
    | some t =>
      cases on with
      | none => exact (false_ne_true hg).elim
      | some n =>
        rcases bool_and_elim hg with ⟨h1, hconst⟩
        refine ⟨d.evalDagNode M t env, n, toSemInst_terms_some ht, hn,
          of_decide_eq_true (bool_and_elim h1).2, ?_⟩
        dsimp only [toTheoryModel]
        exact (rareNodeConst_evalDagNode M (beq_iff_eq.mp hconst) env).elim
          (fun h => Or.inl h.2.2)
          (fun h => h.elim fun w hb => Or.inr ⟨w, hb.1, Int.ofNat_lt.mp hb.2.2.1, hb.2.2.2.2.2⟩)
  | width rn r =>
    dsimp only [guardEval] at hg
    generalize ht : σ.terms r = ot at hg
    generalize hn : σ.nums rn = on at hg
    cases ot with
    | none => exact (false_ne_true hg).elim
    | some t =>
      cases on with
      | none => exact (false_ne_true hg).elim
      | some w =>
        rcases bool_and_elim hg with ⟨h1, hbwW⟩
        rcases bool_and_elim h1 with ⟨hwPos, hwLt⟩
        have hPos : 0 < w := of_decide_eq_true hwPos
        rcases evalDagNode_sort_bv_of_width hwf M hPos (beq_iff_eq.mp hbwW) env with ⟨x, hx⟩
        exact ⟨w, x, (toSemInst_terms_some ht).trans (congrArg some hx),
          hn, hPos, of_decide_eq_true hwLt⟩
  | gnum rel e1 e2 =>
    dsimp only [guardEval] at hg
    generalize h1 : evalExpr σ.nums e1 = o1 at hg
    generalize h2 : evalExpr σ.nums e2 = o2 at hg
    cases o1 with
    | none => exact (false_ne_true hg).elim
    | some v1 =>
      cases o2 with
      | none => exact (false_ne_true hg).elim
      | some v2 => exact ⟨v1, v2, h1, h2, hg⟩
  | glit pred r e =>
    dsimp only [guardEval] at hg
    generalize ht : σ.terms r = ot at hg
    cases ot with
    | none => exact (false_ne_true hg).elim
    | some t =>
      have hg2 := (bool_and_elim hg).2
      dsimp only [toRareDagView] at hg2
      generalize hc : rareNodeConst d t = oc at hg2
      cases oc with
      | none => exact (false_ne_true hg2).elim
      | some z =>
        refine ⟨d.evalDagNode M t env, d.nodeBitWidth t, z, toSemInst_terms_some ht, ?_,
          (bool_and_elim hg2).2⟩
        dsimp only [toTheoryModel]
        by_cases hw0 : d.nodeBitWidth t = 0
        · exact Or.inl ⟨hw0, rareNodeConst_int_of_bw_zero M hw0 hc env⟩
        · have hwPos : 0 < d.nodeBitWidth t := Nat.pos_of_ne_zero hw0
          rcases rareNodeConst_bv_of_bw_pos M hwPos rfl hc env with ⟨h0', hlt', hev⟩
          exact Or.inr ⟨hwPos, h0', hlt', hev⟩

/-! ## 2. End-to-End Instantiation & VM Soundness (`patMatch_patDenotes`, `rareVmExec`) -/

private theorem evalBvx_width_pos {nums : Nat → Option Nat} {k : BvxKind}
    {e1 e2 : List ExprOp} {w : Nat} {z : Int}
    (h : evalBvx nums k e1 e2 = some (w, z)) : 0 < w := by
  dsimp only [evalBvx] at h
  generalize evalExpr nums e2 = oe2 at h
  cases oe2 with
  | none => cases h
  | some w' =>
    dsimp only at h
    by_cases hw : 0 < w'
    · rw [ite_eq_left hw] at h
      cases k with
      | zero | ones => rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; exact hw
      | val | pow2 | negpow2 =>
        generalize evalExpr nums e1 = oe1 at h
        cases oe1 with
        | none => cases h
        | some v => rcases Prod.mk.inj (Wire.ite_some_elim h).2 with ⟨rfl, _⟩; exact hw
    · rw [ite_eq_right hw] at h; cases h

private theorem pat_eq_list_or_ne (p : Pat) : (∃ l, p = .list l) ∨ (∀ l, p ≠ .list l) := by
  cases p with
  | list l => exact Or.inl ⟨l, rfl⟩
  | _ => exact Or.inr (fun _ h => by cases h)

private theorem appvItemsMatch_nonList_elim {dag : DagView} {σ : Subst}
    {p : Pat} (hnon : ∀ l, p ≠ .list l) {rest : List Pat} {cs : List Nat}
    (h : AppvItemsMatch dag σ (p :: rest) cs) :
    ∃ c tail, cs = c :: tail ∧ PatMatch dag σ p c ∧ AppvItemsMatch dag σ rest tail := by
  cases p with
  | list l => exact (hnon l rfl).elim
  | _ => exact h

private theorem appvItemsDenotes_nonList_cons {tm : TheoryModel} {si : SemInst tm}
    {p : Pat} (hnon : ∀ l, p ≠ .list l) {rest : List Pat}
    {dv : DynVal tm.R tm.U tm.D} {tail : List (DynVal tm.R tm.U tm.D)}
    (hp : PatDenotes tm si p dv) (hrest : AppvItemsDenotes tm si rest tail) :
    AppvItemsDenotes tm si (p :: rest) (dv :: tail) := by
  cases p with
  | list l => exact (hnon l rfl).elim
  | _ => exact ⟨dv, tail, rfl, hp, hrest⟩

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
  | .var r, cur, _, _, hm => toSemInst_terms_some hm
  | .wild w, cur, _, _, hm => by
    dsimp only [PatMatch] at hm; dsimp only [PatDenotes, Subst.toSemInst]; rw [hm]; rfl
  | .const c, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨_, hcode, hsz⟩
    rw [patTheoryWf_const] at hwfP
    generalize hdec : NodeOp.ofUInt16? c = oc at hwfP
    cases oc with
    | none => cases hwfP
    | some sop =>
      have hop := dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
      have hpure := isRarePureOp_of_isRareConstOp hwfP
      rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with ⟨cs, hcs, _, hev⟩
      have hcsNil : cs = [] := by
        dsimp only [toRareDagView] at hsz; rw [hcs] at hsz
        cases cs with | nil => rfl | cons _ _ => cases hsz
      subst hcsNil
      exact ⟨sop, hdec, hwfP, evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev⟩
  | .num r, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm
    exact hm.2.2.1.elim fun z hc =>
      ⟨z, rareNodeConst_int_of_bw_zero M hm.1 hc env, toSemInst_terms_some hm.2.2.2⟩
  | .numx e, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm
    exact hm.elim fun v h => ⟨v, h.1, rareNodeConst_int_of_bw_zero M h.2.1 h.2.2.2 env⟩
  | .bvlit rv rw, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm
    exact hm.elim fun w e1 => e1.elim fun z h => by
      have hb := rareNodeConst_bv_of_bw_pos M h.1 h.2.2.2.2.1 h.2.2.2.2.2.2.1 env
      exact ⟨w, z, h.1, h.2.1, hb.1, hb.2.1, hb.2.2,
        toSemInst_terms_some h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  | .bvx k e1 e2, cur, _, _, hm => by
    dsimp only [PatMatch, toRareDagView] at hm
    exact hm.elim fun w e1' => e1'.elim fun z h =>
      ⟨w, z, h.1, (rareNodeConst_bv_of_bw_pos M (evalBvx_width_pos h.1) h.2.1 h.2.2.2 env).2.2⟩
  | .withGuard g body, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rw [patTheoryWf_withGuard] at hwfP
    exact ⟨guardEval_imp_semGuardHolds hwf M hm.1,
      patMatch_patDenotes hwf M env body cur hcur hwfP hm.2⟩
  | .list _, _, _, _, hm => hm
  | .app opCode args, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨_, hcode, hmList⟩
    rw [patTheoryWf_app] at hwfP
    rcases bool_and_elim hwfP with ⟨hwfOp, hwfArgs⟩
    generalize hdec : NodeOp.ofUInt16? opCode = oc at hwfOp
    cases oc with
    | none => cases hwfOp
    | some sop =>
      have hop := dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
      rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hwfOp env with ⟨cs, hcs, hcsLt, hev⟩
      dsimp only [toRareDagView] at hmList; rw [hcs] at hmList
      exact ⟨sop, cs.map (fun c => d.evalDagNode M c env), hdec, hwfOp,
        patListMatch_patListDenotes hwf M env args cs
          (fun c hc => Nat.lt_trans (hcsLt c hc) hcur) hwfArgs hmList,
        evalPatPureOp?_eq_of_evalDagPureOp? M hwfOp hev⟩
  | .appv opCode se items, cur, hcur, hwfP, hm => by
    dsimp only [PatMatch] at hm; rcases hm with ⟨children, hdecmp, hitems⟩
    rw [patTheoryWf_appv] at hwfP
    rcases bool_and_elim hwfP with ⟨hwfOp, hwfItems⟩
    generalize hdec : NodeOp.ofUInt16? opCode = oc at hwfOp
    cases oc with
    | none => cases hwfOp
    | some sop =>
      have htoCode : sop.toUInt16 = opCode := Dag.toUInt16_of_nodeOpOfUInt16? hdec
      dsimp only [AppvDecomp, toRareDagView] at hdecmp
      rcases hdecmp with ⟨rfl, hnil⟩ | ⟨rfl, rfl⟩ | ⟨hlen, _, hcode, hargs⟩
      · have hnil' : rareNodeIsNil d sop.toUInt16 cur = true := by rw [htoCode]; exact hnil
        exact ⟨sop, [], hdec, hwfOp,
          appvItemsMatch_appvItemsDenotes hwf M env items []
            (fun _ hc => (List.not_mem_nil hc).elim) hwfItems hitems,
          Or.inl ⟨rfl, rareNodeIsNil_evalDagNode M hwfOp hnil' env⟩⟩
      · exact ⟨sop, [d.evalDagNode M cur env], hdec, hwfOp,
          appvItemsMatch_appvItemsDenotes hwf M env items [cur]
            (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hcur) hwfItems hitems,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hpure := isRarePureOp_of_isVariadicOp hwfOp
        have hop := dag_nodeOp?_of_nodeOpCode hwf hcur hdec hcode
        rcases dag_evalDagNode_pureOp_of_wf hwf M hcur hop hpure env with ⟨cs, hcs, hcsLt, hev⟩
        obtain rfl : children = cs := by rw [← hargs, hcs]
        have hevPat := evalPatPureOp?_eq_of_evalDagPureOp? M hpure hev
        rw [evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hwfOp)
          .bool hpure] at hevPat
        have hlenPos : 1 ≤ (children.map (fun c => d.evalDagNode M c env)).length := by
          rw [List.length_map]
          exact hlen.elim (fun h2 => Nat.le_trans (Nat.le_succ 1) h2)
            (fun h1 => Nat.le_of_eq h1.1.symm)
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
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hm => hm.elim
  | _ :: _, [], _, _, hm => hm.elim
  | p :: ps, c :: rest, hcs, hwfPs, hm => by
    rcases bool_and_elim hwfPs with ⟨hwfP, hwfRest⟩
    exact ⟨d.evalDagNode M c env, rest.map (fun x => d.evalDagNode M x env), rfl,
      patMatch_patDenotes hwf M env p c (hcs c (List.mem_cons_self ..)) hwfP hm.1,
      patListMatch_patListDenotes hwf M env ps rest
        (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')) hwfRest hm.2⟩

/-- Variadic pattern item list soundness (`AppvItemsMatch → AppvItemsDenotes`). -/
public theorem appvItemsMatch_appvItemsDenotes {d : Dag.DagView} (hwf : d.Wf) (M : Model d.sig)
    {σ : Subst} (env : VarEnv M.R M.U M.D) :
    ∀ (items : List Pat) (cs : List Nat),
      (∀ c ∈ cs, c < d.nNodes) → items.all Pat.theoryWf = true →
      AppvItemsMatch (toRareDagView d) σ items cs →
      AppvItemsDenotes (toTheoryModel M) (σ.toSemInst d M env) items
        (cs.map fun c => d.evalDagNode M c env)
  | [], cs, _, _, hm => by cases hm; rfl
  | p :: rest, cs, hcs, hwfItems, hm => by
    rcases bool_and_elim hwfItems with ⟨hwfP, hwfRest⟩
    rcases pat_eq_list_or_ne p with ⟨l, rfl⟩ | hnon
    · rcases hm with ⟨slice, tail, rfl, hsl, htail⟩
      exact ⟨slice.map (fun c => d.evalDagNode M c env),
        tail.map (fun c => d.evalDagNode M c env), List.map_append ..,
        by dsimp only [Subst.toSemInst]; rw [hsl]; rfl,
        appvItemsMatch_appvItemsDenotes hwf M env rest tail
          (fun c hc => hcs c (List.mem_append_right slice hc)) hwfRest htail⟩
    · rcases appvItemsMatch_nonList_elim hnon hm with ⟨c, tail, rfl, hpMatch, htail⟩
      exact appvItemsDenotes_nonList_cons hnon
        (patMatch_patDenotes hwf M env p c (hcs c (List.mem_cons_self ..)) hwfP hpMatch)
        (appvItemsMatch_appvItemsDenotes hwf M env rest tail
          (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')) hwfRest htail)

end

private theorem patListDenotes_all_prems {d : Dag.DagView} (M : Model d.sig)
    {si : SemInst (toTheoryModel M)} (env : VarEnv M.R M.U M.D)
    {ps : List Pat} {cids : List Nat}
    (hden : PatListDenotes (toTheoryModel M) si ps (cids.map fun c => d.evalDagNode M c env))
    (hholds : ∀ c ∈ cids, d.holdsNode M c env) :
    ∀ p ∈ ps, ∃ vp, PatDenotes (toTheoryModel M) si p vp ∧ dynHolds vp := by
  induction ps generalizing cids with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
    intro q hq
    cases cids with
    | nil => rcases hden with ⟨_, _, heq, _⟩; cases heq
    | cons c rest =>
      rcases hden with ⟨dv, dvRest, heq, hpDen, hpsDen⟩
      rcases List.cons.inj heq with ⟨hdvEq, hrestEq⟩
      rw [← hdvEq] at hpDen; rw [← hrestEq] at hpsDen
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
  rcases bool_and_elim htwf with ⟨htwfC, htwfP⟩
  exact hsound (toTheoryModel M) (σ.toSemInst d M env)
    (fun g hg => guardEval_imp_semGuardHolds hwf M (hguards g hg))
    (patListDenotes_all_prems M env
      (patListMatch_patListDenotes hwf M env r.prems prems hpremsLt htwfP hpremsMatch) hpremsHold)
    (d.evalDagNode M concl env)
    (patMatch_patDenotes hwf M env r.concl concl hconclLt htwfC hconclMatch)

/-- A semantically sound `RewriteRule` (`rr.Sound`) immediately yields a sound `Rule` when
lowered to `(rr.toRule NodeOp.eq.toUInt16)`. -/
public theorem RewriteRule.sound_toRule {rr : RewriteRule} (hs : rr.Sound) :
    (rr.toRule NodeOp.eq.toUInt16).Sound := by
  intro tm si hg hp vc hconcl
  rcases hconcl with ⟨sop, childDvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16] at hdec
  rcases Option.some.inj hdec with rfl
  rcases hlist with ⟨vL, r1, rfl, hL, vR, r2, rfl, hR, hnil⟩
  rcases (hnil : r2 = []) with rfl
  rcases evalPatPureOp?_eq_pair_iff.mp hev with ⟨σ, a, b, rfl, rfl, rfl⟩
  exact eq_of_heq (Sigma.mk.inj (hs tm si hg hp ⟨σ, a⟩ ⟨σ, b⟩ hL hR rfl)).2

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
  rcases Option.some.inj (hdec'.symm.trans hdec) with rfl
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
    dsimp only [decodeRomRule] at hdec hdec'; rw [hlu] at hdec hdec'
    rcases Option.some.inj (hdec.symm.trans hdec') with rfl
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
  exact (rareVmExec_match_sound hexec).elim fun patL e1 =>
    e1.elim fun patR e2 => e2.elim fun premsPat e3 => e3.elim fun guards e4 =>
    e4.elim fun σ h => by
      cases Option.some.inj (h.1.symm.trans hdec)
      rcases bool_and_elim htwf with ⟨htwfLR, htwfP⟩
      rcases bool_and_elim htwfLR with ⟨htwfL, htwfR⟩
      have hsEq : (d.evalDagNode M lhs env).1 = (d.evalDagNode M rhs env).1 := by
        rw [dag_evalDagNode_sort_all hwf M lhs env, dag_evalDagNode_sort_all hwf M rhs env, hsortEq]
      exact hsound (toTheoryModel M) (σ.toSemInst d M env)
        (fun g hg => guardEval_imp_semGuardHolds hwf M (h.2.2.2.2 g hg))
        (patListDenotes_all_prems M env
          (patListMatch_patListDenotes hwf M env rr.prems prems.toList hpremsLt htwfP h.2.2.2.1)
          hpremsHold)
        (d.evalDagNode M lhs env) (d.evalDagNode M rhs env)
        (patMatch_patDenotes hwf M env rr.lhs lhs hlhsLt htwfL h.2.1)
        (patMatch_patDenotes hwf M env rr.rhs rhs hrhsLt htwfR h.2.2.1) hsEq

end LeanQbe.T.Examples.Cpc.Rare
