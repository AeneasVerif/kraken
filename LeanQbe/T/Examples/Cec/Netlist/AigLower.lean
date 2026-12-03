/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Netlist.Cells

/-!
# Elaborated Netlist IR, Direct Semantics & AIG Lowering (`Cec.Netlist.AigLower`)

Defines the flat numeric-ID netlist IR (`ElabNetlist`), direct gate-by-gate evaluation
(`evalDrivers`, `evalFlopNext`, `evalNetlistNext`, `evalNetlistOut`), topological fixpoint
soundness (`evalDrivers_fixpoint`), and verified AIG lowering (`lowerElabToAig`,
`lowerElabToAig_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Net-ID Elaboration IR & Direct Gate-by-Gate Semantics -/

/-- Canonical numeric net identifier assigned during elaboration. -/
abbrev NetId := Nat

/-- Numeric-ID bit signal. -/
inductive NetSig where
  | const (val : Bool)
  | net (id : NetId)
  deriving DecidableEq, Repr, Inhabited

namespace NetSig

/-- Evaluate a `NetSig` under net valuation `env`. -/
def eval (env : NetId → Bool) : NetSig → Bool
  | .const v => v
  | .net id => env id

/-- Net IDs referenced by a `NetSig`. -/
def deps : NetSig → List NetId
  | .const _ => []
  | .net id => [id]

end NetSig

/-- Numeric-ID combinational Boolean expression. -/
inductive CombNetExpr where
  | const (val : Bool)
  | net (id : NetId)
  | not (e : CombNetExpr)
  | and (a b : CombNetExpr)
  | or (a b : CombNetExpr)
  | xor (a b : CombNetExpr)
  | ite (cond t f : CombNetExpr)
  deriving DecidableEq, Repr, Inhabited

namespace CombNetExpr

/-- Evaluate a `CombNetExpr` under net valuation `env`. -/
def eval (env : NetId → Bool) : CombNetExpr → Bool
  | .const v => v
  | .net id => env id
  | .not e => !(eval env e)
  | .and a b => eval env a && eval env b
  | .or a b => eval env a || eval env b
  | .xor a b => eval env a ^^ eval env b
  | .ite c t f => if eval env c then eval env t else eval env f

/-- Collect all `NetId`s read by a `CombNetExpr`. -/
def deps : CombNetExpr → List NetId
  | .const _ => []
  | .net id => [id]
  | .not e => e.deps
  | .and a b => a.deps ++ b.deps
  | .or a b => a.deps ++ b.deps
  | .xor a b => a.deps ++ b.deps
  | .ite c t f => c.deps ++ t.deps ++ f.deps

end CombNetExpr

/-- Single combinational gate or `assign` driver writing `outId := expr`. -/
structure CombNetDriver where
  outId : NetId
  expr : CombNetExpr
  deriving DecidableEq, Repr, Inhabited

/-- Elaborated enable condition `(enSig == enActive) || teSig?`. -/
structure ElabEnable where
  enSig : NetSig
  enActive : Bool
  teSig? : Option NetSig := none
  deriving DecidableEq, Repr, Inhabited

namespace ElabEnable

/-- Evaluate a clock/flop enable condition under `env`. -/
def eval (env : NetId → Bool) (e : ElabEnable) : Bool :=
  let mainEn := e.enSig.eval env == e.enActive
  let testEn := match e.teSig? with
    | none => false
    | some ts => ts.eval env
  mainEn || testEn

/-- Net IDs referenced by an `ElabEnable`. -/
def deps (e : ElabEnable) : List NetId :=
  e.enSig.deps ++ (match e.teSig? with | none => [] | some ts => ts.deps)

end ElabEnable

/-- Elaborated reset/preset specification for one unbanked 1-bit flop. -/
structure ElabReset where
  kind : ResetKind := .none
  sig? : Option NetSig := none
  active : Bool := true
  resetVal : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace ElabReset

/-- Net IDs referenced by an `ElabReset`. -/
def deps (r : ElabReset) : List NetId :=
  match r.sig? with
  | none => []
  | some s => s.deps

end ElabReset

/-- Elaborated unbanked 1-bit flip-flop with traced clock enables and reset kind. -/
structure ElabFlop where
  instName : String
  laneIdx : Nat
  qId : NetId
  dSig : NetSig
  enConds : List ElabEnable
  rst : ElabReset
  rootClock : NetSig
  clkPol : ClockPolarity
  deriving DecidableEq, Repr, Inhabited

/-- Fully elaborated flat bit-level netlist ready for simulation or AIG lowering. -/
structure ElabNetlist where
  numNets : Nat
  piIds : Array NetId
  poSigs : Array NetSig
  flops : Array ElabFlop
  drivers : List CombNetDriver
  blackboxes : List BlackboxIface := []
  deriving Repr, Inhabited

/-- Initial net valuation mapping primary inputs (`inp`) and flop `Q` outputs (`st`). -/
def initEnv (nl : ElabNetlist) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (id : NetId) : Bool :=
  match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i => inp i
  | none =>
    match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j => st j
    | none => false

/-- Update net valuation across one combinational driver. -/
def evalDriver (env : NetId → Bool) (d : CombNetDriver) : NetId → Bool :=
  fun k => if k == d.outId then d.expr.eval env else env k

/-- Gate-by-gate sequential fold of combinational drivers in topological order. -/
def evalDrivers (env : NetId → Bool) (ds : List CombNetDriver) : NetId → Bool :=
  ds.foldl evalDriver env

/-- Next-state semantics of a single 1-bit flop lane parameterized by `clkActive`:
- `.none`: updates to `D` when `clkActive && effEn`, else holds `curQ`
- `.sync`: synchronous reset only fires when `clkActive && effEn`
- `.async`: asynchronous reset fires immediately regardless of `clkActive` or `effEn` -/
def evalFlopNext (clkActive : Bool) (env : NetId → Bool) (f : ElabFlop)
    (curQ : Bool) : Bool :=
  let effEn := f.enConds.all (ElabEnable.eval env)
  let rstActive := match f.rst.sig? with
    | none => false
    | some rs => rs.eval env == f.rst.active
  match f.rst.kind with
  | .none => if clkActive && effEn then f.dSig.eval env else curQ
  | .sync =>
    if clkActive && effEn then
      if rstActive then f.rst.resetVal else f.dSig.eval env
    else curQ
  | .async =>
    if rstActive then f.rst.resetVal
    else if clkActive && effEn then f.dSig.eval env
    else curQ

/-- Direct netlist next-state evaluation across all unbanked flip-flops. -/
def evalNetlistNext (clkActive : Bool) (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) : Bits nl.flops.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun j => evalFlopNext clkActive env nl.flops[j] (st j)

/-- Direct netlist primary-output evaluation. -/
def evalNetlistOut (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) : Bits nl.poSigs.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun k => nl.poSigs[k].eval env

/-! ## 2. Topological Order Check & Fixpoint Soundness -/

/-- Decidable check that `ds` is in valid topological order with unique `outId`s
and no backward/self dependencies. -/
def isTopoDrivers : List CombNetDriver → Bool
  | [] => true
  | d :: ds =>
    !(ds.any (fun d' => d'.outId == d.outId)) &&
      d.expr.deps.all (fun dep =>
        dep != d.outId && !(ds.any (fun d' => d'.outId == dep))) &&
      isTopoDrivers ds

/-- Check that `piIds` and `flops.map qId` are pairwise disjoint and duplicate-free,
and that no combinational driver overwrites a primary input or flop `Q` net. -/
def checkSourcesWf (nl : ElabNetlist) : Bool :=
  let piList := nl.piIds.toList
  let qList := nl.flops.toList.map (·.qId)
  let piNodup := piList.Nodup
  let qNodup := qList.Nodup
  let disj := piList.all (fun p => !(qList.contains p))
  let drvDisj := nl.drivers.all fun d =>
    !(piList.contains d.outId) && !(qList.contains d.outId)
  piNodup && qNodup && disj && drvDisj

/-- Decidable well-formedness check for `ElabNetlist` net bounds, disjointness, and
topological order. -/
def checkElabWf (nl : ElabNetlist) : Bool :=
  let piOk := nl.piIds.toList.all (fun id => decide (id < nl.numNets))
  let poOk := nl.poSigs.toList.all (fun s => s.deps.all (fun id => decide (id < nl.numNets)))
  let flOk := nl.flops.toList.all fun f =>
    decide (f.qId < nl.numNets) &&
      f.dSig.deps.all (fun id => decide (id < nl.numNets)) &&
      f.enConds.all (fun e => e.deps.all (fun id => decide (id < nl.numNets))) &&
      f.rst.deps.all (fun id => decide (id < nl.numNets))
  let drvOk := nl.drivers.all fun d =>
    decide (d.outId < nl.numNets) && d.expr.deps.all (fun id => decide (id < nl.numNets))
  piOk && poOk && flOk && drvOk && checkSourcesWf nl && isTopoDrivers nl.drivers

private theorem combNetExpr_eval_congr (e : CombNetExpr) (env1 env2 : NetId → Bool)
    (h : ∀ id ∈ e.deps, env1 id = env2 id) : e.eval env1 = e.eval env2 := by
  induction e with
  | const v => rfl
  | net id => exact h id (by simp [CombNetExpr.deps])
  | not e ih =>
    simp only [CombNetExpr.eval]
    congr 1
    exact ih (fun id hid => h id (by simpa [CombNetExpr.deps] using hid))
  | and a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | or a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | xor a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | ite c t f ihc iht ihf =>
    simp only [CombNetExpr.eval]
    rw [ihc (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        iht (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihf (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]

theorem evalDrivers_preserves (env : NetId → Bool) (ds : List CombNetDriver)
    (k : NetId) (hk : !(ds.any (fun d => d.outId == k)) = true) :
    evalDrivers env ds k = env k := by
  induction ds generalizing env with
  | nil => rfl
  | cons d ds ih =>
    have hk' : (d.outId == k) = false ∧ (ds.any (fun d => d.outId == k)) = false := by
      simpa [List.any_cons] using hk
    have hne : k ≠ d.outId := by
      intro heq
      subst heq
      simp at hk'
    have hstep : evalDriver env d k = env k := by simp [evalDriver, hne]
    simpa [evalDrivers, List.foldl_cons, hstep] using ih (evalDriver env d) (by simp [hk'.2])

/-- Topologically ordered `evalDrivers` satisfies every gate equation simultaneously. -/
theorem evalDrivers_fixpoint (env : NetId → Bool) (ds : List CombNetDriver)
    (htopo : isTopoDrivers ds = true) :
    ∀ d ∈ ds, evalDrivers env ds d.outId = d.expr.eval (evalDrivers env ds) := by
  induction ds generalizing env with
  | nil => intro d hd; cases hd
  | cons d0 ds ih =>
    simp only [isTopoDrivers, Bool.and_eq_true] at htopo
    rcases htopo with ⟨⟨hNoDup, hDeps⟩, hTail⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · have hOut : evalDrivers (evalDriver env d) ds d.outId = d.expr.eval env := by
        rw [evalDrivers_preserves (evalDriver env d) ds d.outId hNoDup]
        simp [evalDriver]
      have hExpr : d.expr.eval (evalDrivers (evalDriver env d) ds) = d.expr.eval env := by
        apply combNetExpr_eval_congr
        intro id hid
        have hDep := List.all_eq_true.mp hDeps id hid
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hDep
        rw [evalDrivers_preserves (evalDriver env d) ds id (by simp [hDep.2])]
        simp [evalDriver, hDep.1]
      dsimp only [evalDrivers, List.foldl_cons] at hOut hExpr ⊢
      rw [hOut, hExpr]
    · exact ih (evalDriver env d0) hTail d hmem

/-! ## 3. AIG Constructors & Soundness -/

/-- Bounded AIG AND constructor with constant folding and 32-bit literal capacity check. -/
def emitAnd (g : Aig) (lhs rhs : UInt32) : Except String (Aig × UInt32) :=
  if lhs == 0 || rhs == 0 then .ok (g, 0)
  else if lhs == 1 then .ok (g, rhs)
  else if rhs == 1 then .ok (g, lhs)
  else if lhs == rhs then .ok (g, lhs)
  else if lhs == (rhs ^^^ 1) then .ok (g, 0)
  else if 2 * (g.A + 1 + g.nodes.size) < 4294967296 then
    .ok (g.pushNode lhs rhs)
  else
    .error "AIG node capacity exceeded during netlist lowering"

/-- AIG OR constructor built from `emitAnd`. -/
def emitOr (g : Aig) (a b : UInt32) : Except String (Aig × UInt32) := do
  let (g1, nand) ← emitAnd g (a ^^^ 1) (b ^^^ 1)
  .ok (g1, nand ^^^ 1)

/-- AIG XOR constructor built from `emitAnd`. -/
def emitXor (g : Aig) (a b : UInt32) : Except String (Aig × UInt32) := do
  let (g1, nab) ← emitAnd g a b
  let (g2, nanb) ← emitAnd g1 (a ^^^ 1) (b ^^^ 1)
  emitAnd g2 (nab ^^^ 1) (nanb ^^^ 1)

/-- AIG ITE (`if c then t else f`) constructor built from `emitAnd` and `emitOr`. -/
def emitIte (g : Aig) (c t f : UInt32) : Except String (Aig × UInt32) := do
  let (g1, ct) ← emitAnd g c t
  let (g2, ncf) ← emitAnd g1 (c ^^^ 1) f
  emitOr g2 ct ncf

private theorem lsr1_xor_one_lt {g : Aig} {l : UInt32}
    (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    ((l ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
  have h : (l ^^^ 1) >>> 1 = l >>> 1 := by
    have hbv : ((l ^^^ 1) >>> 1).toBitVec = (l >>> 1).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat
      rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_xor]
      rw [show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by decide : 1 < 32)]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
      have hk : (1 : Nat).testBit (k + 1) = false := by
        have hpow : 1 < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
        decide
      rw [Nat.add_comm 1 k, hk, Bool.xor_false]
    exact congrArg UInt32.ofBitVec hbv
  simpa [h] using hl

private theorem emitAnd_spec {g g' : Aig} {lhs rhs out : UInt32}
    (hwf : g.Wf)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitAnd g lhs rhs = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
  unfold emitAnd at h
  split at h
  · next hc =>
    simp at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hwf, by simp; omega, fun ρ => ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp hc with hl0 | hr0
    · have : lhs = 0 := beq_iff_eq.mp hl0; subst this; simp
    · have : rhs = 0 := beq_iff_eq.mp hr0; subst this; simp
  · split at h
    · next hl1 =>
      simp at h; rcases h with ⟨rfl, rfl⟩
      have : lhs = 1 := beq_iff_eq.mp hl1; subst this
      exact ⟨Aig.extends_rfl g, hwf, hr, fun ρ => by simp⟩
    · split at h
      · next hr1 =>
        simp at h; rcases h with ⟨rfl, rfl⟩
        have : rhs = 1 := beq_iff_eq.mp hr1; subst this
        exact ⟨Aig.extends_rfl g, hwf, hl, fun ρ => by simp⟩
      · split at h
        · next heq =>
          simp at h; rcases h with ⟨rfl, rfl⟩
          have : lhs = rhs := beq_iff_eq.mp heq; subst this
          exact ⟨Aig.extends_rfl g, hwf, hl, fun ρ => by simp⟩
        · split at h
          · next hinv =>
            simp at h; rcases h with ⟨rfl, rfl⟩
            have : lhs = rhs ^^^ 1 := beq_iff_eq.mp hinv; subst this
            refine ⟨Aig.extends_rfl g, hwf, by simp; omega, fun ρ => ?_⟩
            rw [Aig.evalLit_zero, Aig.evalLit_xor_one]
            cases g.evalLit ρ rhs <;> rfl
          · split at h
            · next hbound =>
              simp at h; rcases h with ⟨rfl, rfl⟩
              have hext := Aig.pushNode_extends g lhs rhs
              have hwf' := Aig.pushNode_wf hwf hl hr
              have h2 : (g.pushNode lhs rhs).2.toNat = 2 * (g.A + 1 + g.nodes.size) := by
                simp [Aig.pushNode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbound]
              have hlsr : ((g.pushNode lhs rhs).2 >>> 1).toNat = g.A + 1 + g.nodes.size := by
                rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl]
                rw [show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                omega
              have hnode : ((g.pushNode lhs rhs).2 >>> 1).toNat <
                  (g.pushNode lhs rhs).1.A + 1 + (g.pushNode lhs rhs).1.nodes.size := by
                rw [hlsr]; simp [Aig.pushNode]
              exact ⟨hext, hwf', hnode, fun ρ => Aig.pushNode_evalLit hwf ρ hl hr hbound⟩
            · simp at h

private theorem emitOr_spec {g g' : Aig} {a b out : UInt32}
    (hwf : g.Wf)
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitOr g a b = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold emitOr at h
  cases h1 : emitAnd g (a ^^^ 1) (b ^^^ 1) with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp [h1, bind, Except.bind] at h
    rcases h with ⟨rfl, rfl⟩
    have hs1 := emitAnd_spec hwf (lsr1_xor_one_lt ha) (lsr1_xor_one_lt hb) h1
    refine ⟨hs1.1, hs1.2.1, lsr1_xor_one_lt hs1.2.2.1, fun ρ => ?_⟩
    rw [Aig.evalLit_xor_one, hs1.2.2.2 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one]
    cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

private theorem emitXor_spec {g g' : Aig} {a b out : UInt32}
    (hwf : g.Wf)
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitXor g a b = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a ^^ g.evalLit ρ b) := by
  unfold emitXor at h
  cases h1 : emitAnd g a b with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hs1 := emitAnd_spec hwf ha hb h1
    have ha1 : (a >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hs1.1.1; have := hs1.1.2.1; omega
    have hb1 : (b >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hs1.1.1; have := hs1.1.2.1; omega
    cases h2 : emitAnd p1.1 (a ^^^ 1) (b ^^^ 1) with
    | error e => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hs2 := emitAnd_spec hs1.2.1 (lsr1_xor_one_lt ha1) (lsr1_xor_one_lt hb1) h2
      have hnab2 : (p1.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
        have := hs2.1.1; have := hs2.1.2.1; have := hs1.2.2.1; omega
      have hs3 := emitAnd_spec hs2.2.1 (lsr1_xor_one_lt hnab2) (lsr1_xor_one_lt hs2.2.2.1) h
      refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1,
        fun ρ => ?_⟩
      rw [hs3.2.2.2 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
        Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2 ρ, hs2.2.2.2 ρ,
        Aig.evalLit_xor_one, Aig.evalLit_xor_one,
        Aig.evalLit_extend_node hs1.1 ha, Aig.evalLit_extend_node hs1.1 hb]
      cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

private theorem emitIte_spec {g g' : Aig} {c t f out : UInt32}
    (hwf : g.Wf)
    (hc : (c >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ht : (t >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hf : (f >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitIte g c t f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f) := by
  unfold emitIte at h
  cases h1 : emitAnd g c t with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hs1 := emitAnd_spec hwf hc ht h1
    have hc1 : (c >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hs1.1.1; have := hs1.1.2.1; omega
    have hf1 : (f >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hs1.1.1; have := hs1.1.2.1; omega
    cases h2 : emitAnd p1.1 (c ^^^ 1) f with
    | error e => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hs2 := emitAnd_spec hs1.2.1 (lsr1_xor_one_lt hc1) hf1 h2
      have hct2 : (p1.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
        have := hs2.1.1; have := hs2.1.2.1; have := hs1.2.2.1; omega
      have hs3 := emitOr_spec hs2.2.1 hct2 hs2.2.2.1 h
      refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1,
        fun ρ => ?_⟩
      rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2 ρ, hs2.2.2.2 ρ,
        Aig.evalLit_xor_one, Aig.evalLit_extend_node hs1.1 hc, Aig.evalLit_extend_node hs1.1 hf]
      cases g.evalLit ρ c <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

/-! ## 4. Netlist-to-AIG Lowering & Soundness -/

/-- Primary-input and flip-flop atom valuation matching `Aig` atom indices `1 .. nIn + nReg`. -/
def encodeEnv (nl : ElabNetlist) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Nat → Bool :=
  fun n =>
    if n == 0 then false
    else if h1 : n - 1 < nl.piIds.size then inp ⟨n - 1, h1⟩
    else if h2 : n - 1 - nl.piIds.size < nl.flops.size then
      st ⟨n - 1 - nl.piIds.size, h2⟩
    else false

/-- Initial `NetId → UInt32` AIG literal map assigning PI atoms, flop `Q` atoms, and `0`. -/
def initLitMap (nl : ElabNetlist) : Array UInt32 :=
  Array.ofFn (n := nl.numNets) fun id =>
    match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id.val) with
    | some i => UInt32.ofNat (2 * (i.val + 1))
    | none =>
      match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id.val) with
      | some j => UInt32.ofNat (2 * (nl.piIds.size + j.val + 1))
      | none => 0

/-- Lower a `NetSig` using the current `litMap`. -/
def lowerNetSig (litMap : Array UInt32) : NetSig → UInt32
  | .const false => 0
  | .const true => 1
  | .net id => litMap.getD id 0

/-- Lower a `CombNetExpr` into `g`, extending `g` monotonically. -/
def lowerCombExpr (g : Aig) (litMap : Array UInt32) :
    CombNetExpr → Except String (Aig × UInt32)
  | .const false => .ok (g, 0)
  | .const true => .ok (g, 1)
  | .net id => .ok (g, litMap.getD id 0)
  | .not e => do
    let (g1, l) ← lowerCombExpr g litMap e
    .ok (g1, l ^^^ 1)
  | .and a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitAnd g2 la lb
  | .or a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitOr g2 la lb
  | .xor a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitXor g2 la lb
  | .ite c t f => do
    let (g1, lc) ← lowerCombExpr g litMap c
    let (g2, lt) ← lowerCombExpr g1 litMap t
    let (g3, lf) ← lowerCombExpr g2 litMap f
    emitIte g3 lc lt lf

/-- Lower a list of combinational drivers into `g`, updating `litMap` in topological order. -/
def lowerDrivers (g : Aig) (litMap : Array UInt32) :
    List CombNetDriver → Except String (Aig × Array UInt32)
  | [] => .ok (g, litMap)
  | d :: ds => do
    let (g1, outLit) ← lowerCombExpr g litMap d.expr
    let litMap1 :=
      if h : d.outId < litMap.size then litMap.set d.outId outLit h
      else litMap
    lowerDrivers g1 litMap1 ds

/-- Lower an `ElabEnable` condition `(en == active) || te?` into `g`. -/
def lowerEnable (g : Aig) (litMap : Array UInt32) (e : ElabEnable) :
    Except String (Aig × UInt32) := do
  let enLit := lowerNetSig litMap e.enSig
  let mainLit := if e.enActive then enLit else enLit ^^^ 1
  match e.teSig? with
  | none => .ok (g, mainLit)
  | some ts => emitOr g mainLit (lowerNetSig litMap ts)

/-- Conjoin a list of enable conditions into a single AIG literal (`1` if empty). -/
def lowerEnableList (g : Aig) (litMap : Array UInt32) :
    List ElabEnable → Except String (Aig × UInt32)
  | [] => .ok (g, 1)
  | e :: es => do
    let (g1, le) ← lowerEnable g litMap e
    let (g2, les) ← lowerEnableList g1 litMap es
    emitAnd g2 le les

/-- Lower one flip-flop lane's next-state function (under active root clock tick). -/
def lowerFlopNext (g : Aig) (litMap : Array UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ← lowerEnableList g litMap f.enConds
  let rstActiveLit : UInt32 :=
    match f.rst.sig? with
    | none => 0
    | some rs =>
      let rLit := lowerNetSig litMap rs
      if f.rst.active then rLit else rLit ^^^ 1
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  match f.rst.kind with
  | .none => emitIte g1 effEnLit dLit curLit
  | .sync => do
    let (g2, dOrRst) ← emitIte g1 rstActiveLit rstValLit dLit
    emitIte g2 effEnLit dOrRst curLit
  | .async => do
    let (g2, enBranch) ← emitIte g1 effEnLit dLit curLit
    emitIte g2 rstActiveLit rstValLit enBranch

/-- Lower a list of flip-flops into an array of next-state AIG literals. -/
def lowerFlopsAux (g : Aig) (litMap : Array UInt32) (acc : Array UInt32) :
    List ElabFlop → Except String (Aig × Array UInt32)
  | [] => .ok (g, acc)
  | f :: fs => do
    let (g1, nl) ← lowerFlopNext g litMap f
    lowerFlopsAux g1 litMap (acc.push nl) fs

/-- Lower an entire `ElabNetlist` to a well-formed `Aig`, `nextLits`, and `outLits`. -/
def lowerElabToAig (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMap nl
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsAux g1 lm1 #[] nl.flops.toList
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

private def LitMapMatches (g : Aig) (lm : Array UInt32) (numNets : Nat)
    (env : NetId → Bool) (ρ : Nat → Bool) : Prop :=
  g.Wf ∧ lm.size = numNets ∧
    ∀ id : NetId, id < numNets →
      ((lm.getD id 0) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
        g.evalLit ρ (lm.getD id 0) = env id

private theorem evalLit_atom_u32 (g : Aig) (ρ : Nat → Bool) {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ g.A) (hb : 2 * k < 4294967296) :
    ((UInt32.ofNat (2 * k) >>> 1).toNat = k) ∧
      g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  have h2k : (UInt32.ofNat (2 * k)).toNat = 2 * k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hlsr : (UInt32.ofNat (2 * k) >>> 1).toNat = k := by
    rw [UInt32.toNat_shiftRight, h2k, show (1 : UInt32).toNat = 1 from rfl]
    rw [show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  have hand : (UInt32.ofNat (2 * k) &&& 1) = 0 := by
    have hbv : (UInt32.ofNat (2 * k) &&& 1).toBitVec = (0 : UInt32).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change (UInt32.ofNat (2 * k) &&& 1).toNat = (0 : UInt32).toNat
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
        show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod, h2k]
      omega
    exact congrArg UInt32.ofBitVec hbv
  refine ⟨hlsr, ?_⟩
  unfold Aig.evalLit
  rw [hlsr, hand, Aig.evalNode_atom g ρ hk1 hk2]
  simp

private theorem initLitMap_matches (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (hb : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) :
    let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
    LitMapMatches g0 (initLitMap nl) nl.numNets (initEnv nl inp st) (encodeEnv nl inp st) := by
  intro g0
  refine ⟨fun i hi => by simp [g0] at hi, by simp [initLitMap], fun id hid => ?_⟩
  have hidLm : id < (initLitMap nl).size := by simp [initLitMap, hid]
  unfold initLitMap initEnv
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by simp; exact hid)]
  simp only [Option.getD_some, Array.getElem_ofFn]
  cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i =>
    have hbd : 2 * (i.val + 1) < 4294967296 := by have := i.isLt; omega
    have ha := evalLit_atom_u32 g0 (encodeEnv nl inp st) (k := i.val + 1)
      (by omega) (by simp [g0]; omega) hbd
    refine ⟨by rw [ha.1]; simp [g0]; omega, ?_⟩
    rw [ha.2]
    simp [encodeEnv, i.isLt]
  | none =>
    cases hfl : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j =>
      have hbd : 2 * (nl.piIds.size + j.val + 1) < 4294967296 := by have := j.isLt; omega
      have ha := evalLit_atom_u32 g0 (encodeEnv nl inp st) (k := nl.piIds.size + j.val + 1)
        (by omega) (by simp [g0]; omega) hbd
      refine ⟨by rw [ha.1]; simp [g0], ?_⟩
      rw [ha.2]
      have hnot : ¬ (nl.piIds.size + j.val < nl.piIds.size) := by omega
      have hsub : nl.piIds.size + j.val - nl.piIds.size = j.val := by omega
      simp [encodeEnv, hnot, hsub, j.isLt]
    | none =>
      simp [g0]

private theorem litMap_getD_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) {id : NetId} (hid : id < numNets) :
    ((lm.getD id 0) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (lm.getD id 0) = env id :=
  hm.2.2 id hid

private theorem lowerNetSig_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) (s : NetSig)
    (hs : ∀ id ∈ s.deps, id < numNets) :
    ((lowerNetSig lm s) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (lowerNetSig lm s) = s.eval env := by
  cases s with
  | const b => cases b <;> simp [lowerNetSig, NetSig.eval] <;> omega
  | net id =>
    have hid : id < numNets := hs id (by simp [NetSig.deps])
    simpa [lowerNetSig, NetSig.eval] using litMap_getD_spec hm hid

private theorem litMapMatches_extend {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hext : g ≤ g') (hwf' : g'.Wf) (hm : LitMapMatches g lm numNets env ρ) :
    LitMapMatches g' lm numNets env ρ := by
  refine ⟨hwf', hm.2.1, fun id hid => ?_⟩
  have h1 := hm.2.2 id hid
  refine ⟨by have := hext.1; have := hext.2.1; omega, ?_⟩
  rw [Aig.evalLit_extend_node hext h1.1, h1.2]

private theorem lowerCombBin_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {a b : CombNetExpr} {out : UInt32}
    {opAig : Aig → UInt32 → UInt32 → Except String (Aig × UInt32)}
    {opBool : Bool → Bool → Bool}
    (hm : LitMapMatches g lm numNets env ρ)
    (hop : ∀ {ga gb : Aig} {la lb lout : UInt32},
      ga.Wf → (la >>> 1).toNat < ga.A + 1 + ga.nodes.size →
      (lb >>> 1).toNat < ga.A + 1 + ga.nodes.size →
      opAig ga la lb = .ok (gb, lout) →
      ga ≤ gb ∧ gb.Wf ∧ (lout >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        ∀ r, gb.evalLit r lout = opBool (ga.evalLit r la) (ga.evalLit r lb))
    (ha : ∀ {ga gb : Aig} {outA : UInt32},
      LitMapMatches ga lm numNets env ρ → lowerCombExpr ga lm a = .ok (gb, outA) →
      ga ≤ gb ∧ gb.Wf ∧ (outA >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        gb.evalLit ρ outA = a.eval env)
    (hb : ∀ {ga gb : Aig} {outB : UInt32},
      LitMapMatches ga lm numNets env ρ → lowerCombExpr ga lm b = .ok (gb, outB) →
      ga ≤ gb ∧ gb.Wf ∧ (outB >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        gb.evalLit ρ outB = b.eval env)
    (h : (do
      let (g1, la) ← lowerCombExpr g lm a
      let (g2, lb) ← lowerCombExpr g1 lm b
      opAig g2 la lb) = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = opBool (a.eval env) (b.eval env) := by
  cases h1 : lowerCombExpr g lm a with
  | error err => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hsa := ha hm h1
    have hm1 := litMapMatches_extend hsa.1 hsa.2.1 hm
    cases h2 : lowerCombExpr p1.1 lm b with
    | error err => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hsb := hb hm1 h2
      have hla2 : (p1.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
        have := hsb.1.1; have := hsb.1.2.1; have := hsa.2.2.1; omega
      have hsc := hop hsb.2.1 hla2 hsb.2.2.1 h
      refine ⟨Aig.extends_trans hsa.1 (Aig.extends_trans hsb.1 hsc.1), hsc.2.1, hsc.2.2.1, ?_⟩
      rw [hsc.2.2.2 ρ, Aig.evalLit_extend_node hsb.1 hsa.2.2.1, hsa.2.2.2, hsb.2.2.2]

private theorem lowerCombExpr_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {e : CombNetExpr} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (he : ∀ id ∈ e.deps, id < numNets)
    (h : lowerCombExpr g lm e = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = e.eval env := by
  induction e generalizing g g' out with
  | const v =>
    cases v <;> simp [lowerCombExpr, CombNetExpr.eval] at h ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ <;> exact ⟨Aig.extends_rfl g, hm.1, by simp; omega⟩
  | net id =>
    unfold lowerCombExpr at h
    rcases h with ⟨rfl, rfl⟩
    have hg := litMap_getD_spec hm (he id (by simp [CombNetExpr.deps]))
    exact ⟨Aig.extends_rfl g, hm.1, hg.1, by simpa [CombNetExpr.eval] using hg.2⟩
  | not e ih =>
    unfold lowerCombExpr at h
    cases h1 : lowerCombExpr g lm e with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp [h1, bind, Except.bind] at h
      rcases h with ⟨rfl, rfl⟩
      have hs := ih hm (fun id hid => he id (by simpa [CombNetExpr.deps] using hid)) h1
      refine ⟨hs.1, hs.2.1, lsr1_xor_one_lt hs.2.2.1, ?_⟩
      rw [Aig.evalLit_xor_one, hs.2.2.2]; rfl
  | and a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitAnd_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid])))
      (fun hm' => ihb hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid]))) h
  | or a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitOr_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid])))
      (fun hm' => ihb hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid]))) h
  | xor a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitXor_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid])))
      (fun hm' => ihb hm' (fun id hid => he id (by simp [CombNetExpr.deps, hid]))) h
  | ite c t f ihc iht ihf =>
    unfold lowerCombExpr at h
    cases h1 : lowerCombExpr g lm c with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      have hsc := ihc hm (fun id hid => he id (by simp [CombNetExpr.deps, hid])) h1
      have hm1 := litMapMatches_extend hsc.1 hsc.2.1 hm
      cases h2 : lowerCombExpr p1.1 lm t with
      | error err => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        have hst := iht hm1 (fun id hid => he id (by simp [CombNetExpr.deps, hid])) h2
        have hm2 := litMapMatches_extend hst.1 hst.2.1 hm1
        cases h3 : lowerCombExpr p2.1 lm f with
        | error err => simp [h3] at h
        | ok p3 =>
          simp only [h3] at h
          have hsf := ihf hm2 (fun id hid => he id (by simp [CombNetExpr.deps, hid])) h3
          have hlc3 : (p1.2 >>> 1).toNat < p3.1.A + 1 + p3.1.nodes.size := by
            have := hst.1.1; have := hst.1.2.1
            have := hsf.1.1; have := hsf.1.2.1
            have := hsc.2.2.1; omega
          have hlt3 : (p2.2 >>> 1).toNat < p3.1.A + 1 + p3.1.nodes.size := by
            have := hsf.1.1; have := hsf.1.2.1; have := hst.2.2.1; omega
          have hsi := emitIte_spec hsf.2.1 hlc3 hlt3 hsf.2.2.1 h
          refine ⟨Aig.extends_trans hsc.1 (Aig.extends_trans hst.1
            (Aig.extends_trans hsf.1 hsi.1)), hsi.2.1, hsi.2.2.1, ?_⟩
          have hExt23 : p1.1 ≤ p3.1 := Aig.extends_trans hst.1 hsf.1
          rw [hsi.2.2.2 ρ, Aig.evalLit_extend_node hExt23 hsc.2.2.1,
            Aig.evalLit_extend_node hsf.1 hst.2.2.1, hsc.2.2.2, hst.2.2.2, hsf.2.2.2]
          rfl

private theorem lowerDrivers_spec {g g' : Aig} {lm lm' : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {ds : List CombNetDriver}
    (hm : LitMapMatches g lm numNets env ρ)
    (hbounds : ∀ d ∈ ds, d.outId < numNets ∧ ∀ id ∈ d.expr.deps, id < numNets)
    (h : lowerDrivers g lm ds = .ok (g', lm')) :
    g ≤ g' ∧ LitMapMatches g' lm' numNets (evalDrivers env ds) ρ := by
  induction ds generalizing g lm env with
  | nil =>
    simp [lowerDrivers] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm⟩
  | cons d ds ih =>
    unfold lowerDrivers at h
    cases h1 : lowerCombExpr g lm d.expr with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      have hdB := hbounds d List.mem_cons_self
      have hce := lowerCombExpr_spec hm hdB.2 h1
      have hOutLm : d.outId < lm.size := by rw [hm.2.1]; exact hdB.1
      simp only [hOutLm, ↓reduceDIte] at h
      have hm1 : LitMapMatches p1.1 (lm.set d.outId p1.2 hOutLm) numNets
          (evalDriver env d) ρ := by
        refine ⟨hce.2.1, by simp [hm.2.1], fun id hid => ?_⟩
        have hidSet : id < (lm.set d.outId p1.2 hOutLm).size := by
          simp [hm.2.1, hid]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidSet,
          Option.getD_some]
        by_cases heq : id = d.outId
        · subst heq
          simp only [Array.getElem_set_self, evalDriver, beq_self_eq_true, ↓reduceIte]
          exact ⟨hce.2.2.1, hce.2.2.2⟩
        · have hne : (id == d.outId) = false := beq_false_of_ne heq
          have hne' : d.outId ≠ id := Ne.symm heq
          simp only [evalDriver, hne, Bool.false_eq_true, ↓reduceIte]
          have hidLm : id < lm.size := by rw [hm.2.1]; exact hid
          rw [Array.getElem_set_ne hOutLm hidLm hne']
          have hOld := hm.2.2 id hid
          have hGetD : lm[id] = lm.getD id 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidLm]
          rw [hGetD]
          refine ⟨by have := hce.1.1; have := hce.1.2.1; omega, ?_⟩
          rw [Aig.evalLit_extend_node hce.1 hOld.1, hOld.2]
      have htail := ih hm1 (fun d' hd' => hbounds d' (List.mem_cons_of_mem d hd')) h
      exact ⟨Aig.extends_trans hce.1 htail.1, htail.2⟩

private theorem lowerEnable_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {e : ElabEnable} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (he : ∀ id ∈ e.deps, id < numNets)
    (h : lowerEnable g lm e = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = e.eval env := by
  unfold lowerEnable at h
  have hsMain := lowerNetSig_spec hm e.enSig
    (fun id hid => he id (by simp [ElabEnable.deps, hid]))
  have hMainNode : ((if e.enActive then lowerNetSig lm e.enSig else lowerNetSig lm e.enSig ^^^ 1)
      >>> 1).toNat < g.A + 1 + g.nodes.size := by
    cases e.enActive
    · exact lsr1_xor_one_lt hsMain.1
    · exact hsMain.1
  have hMainVal : g.evalLit ρ (if e.enActive then lowerNetSig lm e.enSig
      else lowerNetSig lm e.enSig ^^^ 1) = (e.enSig.eval env == e.enActive) := by
    cases e.enActive
    · simp [Aig.evalLit_xor_one, hsMain.2]
    · simp [hsMain.2]
  cases hte : e.teSig? with
  | none =>
    simp [hte] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hm.1, hMainNode, ?_⟩
    simpa [ElabEnable.eval, hte] using hMainVal
  | some ts =>
    simp [hte] at h
    have hsTe := lowerNetSig_spec hm ts
      (fun id hid => he id (by simp [ElabEnable.deps, hte, hid]))
    have hsOr := emitOr_spec hm.1 hMainNode hsTe.1 h
    refine ⟨hsOr.1, hsOr.2.1, hsOr.2.2.1, ?_⟩
    rw [hsOr.2.2.2 ρ, hMainVal, hsTe.2]
    simp [ElabEnable.eval, hte]

private theorem lowerEnableList_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {es : List ElabEnable} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hes : ∀ e ∈ es, ∀ id ∈ e.deps, id < numNets)
    (h : lowerEnableList g lm es = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = es.all (ElabEnable.eval env) := by
  induction es generalizing g g' out with
  | nil =>
    simp [lowerEnableList] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm.1, by simp; omega, by simp⟩
  | cons e es ih =>
    unfold lowerEnableList at h
    cases h1 : lowerEnable g lm e with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      have hs1 := lowerEnable_spec hm (hes e List.mem_cons_self) h1
      have hm1 := litMapMatches_extend hs1.1 hs1.2.1 hm
      cases h2 : lowerEnableList p1.1 lm es with
      | error err => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        have hs2 := ih hm1 (fun e' he' => hes e' (List.mem_cons_of_mem e he')) h2
        have hle2 : (p1.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
          have := hs2.1.1; have := hs2.1.2.1; have := hs1.2.2.1; omega
        have hs3 := emitAnd_spec hs2.2.1 hle2 hs2.2.2.1 h
        refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1, ?_⟩
        rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2, hs2.2.2.2]
        simp

private theorem lowerFlopNext_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {f : ElabFlop} {curQ : Bool} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets)
    (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : lowerFlopNext g lm f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNext true env f curQ := by
  unfold lowerFlopNext at h
  have hsQ := litMap_getD_spec hm hcur
  have hsD := lowerNetSig_spec hm f.dSig hd
  cases hEn : lowerEnableList g lm f.enConds with
  | error err => simp [hEn, bind, Except.bind] at h
  | ok p1 =>
    simp only [hEn, bind, Except.bind] at h
    have hsEn := lowerEnableList_spec hm hen hEn
    have hQ1 : ((lm.getD f.qId 0) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hsEn.1.1; have := hsEn.1.2.1; omega
    have hD1 : ((lowerNetSig lm f.dSig) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hsEn.1.1; have := hsEn.1.2.1; omega
    have hQval1 : p1.1.evalLit ρ (lm.getD f.qId 0) = curQ := by
      rw [Aig.evalLit_extend_node hsEn.1 hsQ.1, hsQ.2, hqEq]
    have hDval1 : p1.1.evalLit ρ (lowerNetSig lm f.dSig) = f.dSig.eval env := by
      rw [Aig.evalLit_extend_node hsEn.1 hsD.1, hsD.2]
    let rLitRaw : UInt32 := match f.rst.sig? with
      | none => 0
      | some rs => if f.rst.active then lowerNetSig lm rs else lowerNetSig lm rs ^^^ 1
    have hRstNode : (rLitRaw >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      cases hrs : f.rst.sig? with
      | none =>
        have := hsEn.1.1; have := hsEn.1.2.1
        dsimp only [rLitRaw]; rw [hrs]; simp; omega
      | some rs =>
        have hsR := lowerNetSig_spec hm rs
          (fun id hid => hrst id (by simp [ElabReset.deps, hrs, hid]))
        cases ha : f.rst.active
        · have := hsEn.1.1; have := hsEn.1.2.1
          have hInv := lsr1_xor_one_lt hsR.1
          dsimp only [rLitRaw]; rw [hrs, ha]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have := hsEn.1.1; have := hsEn.1.2.1
          dsimp only [rLitRaw]; rw [hrs, ha]
          simp only [↓reduceIte]; omega
    have hRstVal1 : p1.1.evalLit ρ rLitRaw =
        (match f.rst.sig? with | none => false | some rs => rs.eval env == f.rst.active) := by
      cases hrs : f.rst.sig? with
      | none => dsimp only [rLitRaw]; rw [hrs]; simp
      | some rs =>
        have hsR := lowerNetSig_spec hm rs
          (fun id hid => hrst id (by simp [ElabReset.deps, hrs, hid]))
        cases ha : f.rst.active
        · dsimp only [rLitRaw]; rw [hrs, ha]
          simp [Aig.evalLit_xor_one, Aig.evalLit_extend_node hsEn.1 hsR.1, hsR.2]
        · dsimp only [rLitRaw]; rw [hrs, ha]
          simp [Aig.evalLit_extend_node hsEn.1 hsR.1, hsR.2]
    let rvLit : UInt32 := if f.rst.resetVal then 1 else 0
    have hRstValNode : (rvLit >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      have := hsEn.1.1; have := hsEn.1.2.1
      cases hrv : f.rst.resetVal <;> simp [rvLit, hrv] <;> omega
    have hRstValLit : p1.1.evalLit ρ rvLit = f.rst.resetVal := by
      cases hrv : f.rst.resetVal <;> simp [rvLit, hrv]
    cases hkind : f.rst.kind with
    | none =>
      simp only [hkind] at h
      have hsi := emitIte_spec hsEn.2.1 hsEn.2.2.1 hD1 hQ1 h
      refine ⟨Aig.extends_trans hsEn.1 hsi.1, hsi.2.1, hsi.2.2.1, ?_⟩
      rw [hsi.2.2.2 ρ, hsEn.2.2.2, hDval1, hQval1]
      simp [evalFlopNext, hkind]
    | sync =>
      simp only [hkind] at h
      change (do let (g2, dOrRst) ← emitIte p1.1 rLitRaw rvLit (lowerNetSig lm f.dSig)
                 emitIte g2 p1.2 dOrRst (lm.getD f.qId 0)) = .ok (g', out) at h
      cases h2 : emitIte p1.1 rLitRaw rvLit (lowerNetSig lm f.dSig) with
      | error err => simp [h2, bind, Except.bind] at h
      | ok p2 =>
        simp only [h2, bind, Except.bind] at h
        have hs2 := emitIte_spec hsEn.2.1 hRstNode hRstValNode hD1 h2
        have hEn2 : (p1.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
          have := hs2.1.1; have := hs2.1.2.1; have := hsEn.2.2.1; omega
        have hQ2 : ((lm.getD f.qId 0) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
          have := hs2.1.1; have := hs2.1.2.1; omega
        have hs3 := emitIte_spec hs2.2.1 hEn2 hs2.2.2.1 hQ2 h
        refine ⟨Aig.extends_trans hsEn.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1, ?_⟩
        rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hsEn.2.2.1, hsEn.2.2.2,
          hs2.2.2.2 ρ, hRstVal1, hRstValLit, hDval1,
          Aig.evalLit_extend_node hs2.1 hQ1, hQval1]
        simp [evalFlopNext, hkind]
    | async =>
      simp only [hkind] at h
      cases h2 : emitIte p1.1 p1.2 (lowerNetSig lm f.dSig) (lm.getD f.qId 0) with
      | error err => rw [h2] at h; simp at h
      | ok p2 =>
        rw [h2] at h
        dsimp only at h
        have hs2 := emitIte_spec hsEn.2.1 hsEn.2.2.1 hD1 hQ1 h2
        have hRst2 : (rLitRaw >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
          have := hs2.1.1; have := hs2.1.2.1; omega
        have hRV2 : (rvLit >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
          have := hs2.1.1; have := hs2.1.2.1; omega
        have hs3 := emitIte_spec hs2.2.1 hRst2 hRV2 hs2.2.2.1 h
        refine ⟨Aig.extends_trans hsEn.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1, ?_⟩
        rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hRstNode, hRstVal1,
          Aig.evalLit_extend_node hs2.1 hRstValNode, hRstValLit,
          hs2.2.2.2 ρ, hsEn.2.2.2, hDval1, hQval1]
        simp [evalFlopNext, hkind]

private theorem lowerFlopsAux_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hm : LitMapMatches g lm numNets env ρ)
    (hacc : ∀ (k : Nat), k < acc.size →
      ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hfs : ∀ f ∈ fs,
      f.qId < numNets ∧
      (∀ id ∈ f.dSig.deps, id < numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets) ∧
      (∀ id ∈ f.rst.deps, id < numNets))
    (h : lowerFlopsAux g lm acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) =
          evalFlopNext true env fs[k] (env fs[k].qId)) := by
  induction fs generalizing g acc with
  | nil =>
    simp [lowerFlopsAux] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hm.1, by simp, fun k hk => ⟨rfl, rfl⟩, fun k hk => by simp at hk⟩
  | cons f fs ih =>
    unfold lowerFlopsAux at h
    cases h1 : lowerFlopNext g lm f with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      have hfB := hfs f List.mem_cons_self
      have hfn := lowerFlopNext_spec hm hfB.1 rfl hfB.2.1 hfB.2.2.1 hfB.2.2.2 h1
      have hm1 := litMapMatches_extend hfn.1 hfn.2.1 hm
      have hacc1 : ∀ (k : Nat), k < (acc.push p1.2).size →
          (((acc.push p1.2).getD k 0) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
        intro k hk
        simp only [Array.size_push] at hk
        by_cases hlt : k < acc.size
        · have hPushGet : (acc.push p1.2).getD k 0 = acc.getD k 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by simp; omega),
              Array.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some,
              Array.getElem_push_lt hlt]
          rw [hPushGet]
          have := hacc k hlt
          have := hfn.1.1; have := hfn.1.2.1; omega
        · have heq : k = acc.size := by omega
          subst heq
          have hPushAt : (acc.push p1.2).getD acc.size 0 = p1.2 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp),
              Option.getD_some, Array.getElem_push_eq]
          rw [hPushAt]
          exact hfn.2.2.1
      have htail := ih hm1 hacc1 (fun f' hf' => hfs f' (List.mem_cons_of_mem f hf')) h
      refine ⟨Aig.extends_trans hfn.1 htail.1, htail.2.1, ?_, ?_, ?_⟩
      · simp [htail.2.2.1]; omega
      · intro k hk
        have hkPush : k < (acc.push p1.2).size := by simp; omega
        have ht := htail.2.2.2.1 k hkPush
        have hPushGet : (acc.push p1.2).getD k 0 = acc.getD k 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp; omega),
            Array.getElem?_eq_getElem hk, Option.getD_some, Option.getD_some,
            Array.getElem_push_lt hk]
        rw [hPushGet] at ht
        refine ⟨ht.1, ?_⟩
        rw [Aig.evalLit_extend_node (Aig.extends_trans hfn.1 htail.1) (hacc k hk)]
      · intro k hk
        cases k with
        | zero =>
          have hk0 : acc.size < (acc.push p1.2).size := by simp
          have ht := htail.2.2.2.1 acc.size hk0
          have hPushAt : (acc.push p1.2).getD acc.size 0 = p1.2 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp),
              Option.getD_some, Array.getElem_push_eq]
          rw [hPushAt] at ht
          have hNode0 : (p1.2 >>> 1).toNat < g'.A + 1 + g'.nodes.size := by
            have := htail.1.1; have := htail.1.2.1; have := hfn.2.2.1; omega
          refine ⟨by simpa [ht.1] using hNode0, ?_⟩
          rw [Nat.add_zero, ht.1, Aig.evalLit_extend_node htail.1 hfn.2.2.1, hfn.2.2.2]
          rfl
        | succ k' =>
          have hk' : k' < fs.length := by simpa using hk
          have ht := htail.2.2.2.2 k' hk'
          have hIdx : (acc.push p1.2).size + k' = acc.size + (k' + 1) := by simp; omega
          rw [hIdx] at ht
          exact ht

theorem checkElabWf_parts {nl : ElabNetlist} (h : checkElabWf nl = true) :
    (∀ id ∈ nl.piIds.toList, id < nl.numNets) ∧
    (∀ s ∈ nl.poSigs.toList, ∀ id ∈ s.deps, id < nl.numNets) ∧
    (∀ f ∈ nl.flops.toList,
      f.qId < nl.numNets ∧
      (∀ id ∈ f.dSig.deps, id < nl.numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < nl.numNets) ∧
      (∀ id ∈ f.rst.deps, id < nl.numNets)) ∧
    (∀ d ∈ nl.drivers, d.outId < nl.numNets ∧ ∀ id ∈ d.expr.deps, id < nl.numNets) ∧
    checkSourcesWf nl = true ∧
    isTopoDrivers nl.drivers = true := by
  unfold checkElabWf at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hpi, hpo⟩, hfl⟩, hdrv⟩, hsrc⟩, htopo⟩
  refine ⟨?_, ?_, ?_, ?_, hsrc, htopo⟩
  · intro id hid
    exact of_decide_eq_true (List.all_eq_true.mp hpi id hid)
  · intro s hs id hid
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpo s hs) id hid)
  · intro f hf
    have hf' := List.all_eq_true.mp hfl f hf
    simp only [Bool.and_eq_true] at hf'
    refine ⟨of_decide_eq_true hf'.1.1.1,
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hf'.1.1.2 id hid),
      fun e he id hid => of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hf'.1.2 e he) id hid),
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hf'.2 id hid)⟩
  · intro d hd
    have hd' := List.all_eq_true.mp hdrv d hd
    simp only [Bool.and_eq_true] at hd'
    exact ⟨of_decide_eq_true hd'.1,
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hd'.2 id hid)⟩

private theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exfalso
      have hj' : j < xs.length := by simpa using hj
      have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
      have hxeq : x = xs[j]'hj' := by simpa using heq
      exact h.1 (hxeq ▸ hmem)
    · exfalso
      have hi' : i < xs.length := by simpa using hi
      have hmem : xs[i]'hi' ∈ xs := List.getElem_mem hi'
      have hxeq : xs[i]'hi' = x := by simpa using heq
      exact h.1 (hxeq ▸ hmem)
    · have hij := ih h.2 (by simpa using hi) (by simpa using hj) (by simpa using heq)
      omega

theorem initEnv_flop_qId {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (j : Fin nl.flops.size) :
    evalDrivers (initEnv nl inp st) nl.drivers nl.flops[j].qId = st j := by
  unfold checkSourcesWf at hsrc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc
  rcases hsrc with ⟨⟨⟨_, hqNodup⟩, hdisj⟩, hdrvDisj⟩
  have hqMem : nl.flops[j].qId ∈ nl.flops.toList.map (·.qId) :=
    List.mem_map.mpr ⟨nl.flops[j], Array.getElem_mem_toList j.isLt, rfl⟩
  have hNotDrv : !(nl.drivers.any (fun d => d.outId == nl.flops[j].qId)) = true := by
    rw [Bool.not_eq_true']
    simp only [decide_eq_false_iff_not, List.any_eq_true, not_exists, not_and]
    intro d hd
    have hd' := List.all_eq_true.mp hdrvDisj d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd'
    intro heq
    have : d.outId ∈ nl.flops.toList.map (·.qId) := by rw [beq_iff_eq.mp heq]; exact hqMem
    have : (nl.flops.toList.map (·.qId)).contains d.outId = true :=
      List.contains_iff_mem.mpr this
    simp_all
  rw [evalDrivers_preserves (initEnv nl inp st) nl.drivers nl.flops[j].qId hNotDrv]
  unfold initEnv
  have hNoPi : (List.finRange nl.piIds.size).find?
      (fun i => nl.piIds[i] == nl.flops[j].qId) = none := by
    apply List.find?_eq_none.mpr
    intro i _
    have hiMem : nl.piIds[i] ∈ nl.piIds.toList := Array.getElem_mem_toList i.isLt
    have hnd := List.all_eq_true.mp hdisj nl.piIds[i] hiMem
    simp only [Bool.not_eq_true'] at hnd
    intro heq
    have heq' : nl.piIds[i] = nl.flops[j].qId := beq_iff_eq.mp heq
    have hcont : (nl.flops.toList.map (·.qId)).contains nl.piIds[i] = true :=
      List.contains_iff_mem.mpr (by rw [heq']; exact hqMem)
    simp_all
  rw [hNoPi]
  cases hFind : (List.finRange nl.flops.size).find?
      (fun j' => nl.flops[j'].qId == nl.flops[j].qId) with
  | none =>
    have hFalse := List.find?_eq_none.mp hFind j (List.mem_finRange j)
    simp at hFalse
  | some j' =>
    have hEq := List.find?_some hFind
    have hqEq : nl.flops[j'].qId = nl.flops[j].qId := beq_iff_eq.mp (by simpa using hEq)
    have hjEq : j'.val = j.val := by
      have hList : (nl.flops.toList.map (·.qId))[j'.val]'(by simp) =
          (nl.flops.toList.map (·.qId))[j.val]'(by simp) := by
        simpa using hqEq
      exact nodup_getElem_inj hqNodup (by simp) (by simp) hList
    have : j' = j := Fin.ext hjEq
    subst this
    rfl

/-- Soundness of `lowerElabToAig` for any well-formed `ElabNetlist`. -/
theorem lowerElabToAig_sound {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    aig.Wf ∧
    (∀ inp st (i : Fin nl.flops.size),
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) =
        evalNetlistNext true nl inp st i) ∧
    (∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  unfold lowerElabToAig at h
  split at h
  · simp [bind, Except.bind] at h
  · next hnot =>
    have hcap : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296 := by simpa using hnot
    simp only [bind, Except.bind] at h
    cases hdrv : lowerDrivers { A := nl.piIds.size + nl.flops.size, nodes := #[] }
        (initLitMap nl) nl.drivers with
    | error e => simp [hdrv] at h
    | ok p1 =>
      simp only [hdrv] at h
      cases hfl : lowerFlopsAux p1.1 p1.2 #[] nl.flops.toList with
      | error e => simp [hfl] at h
      | ok p2 =>
        simp only [hfl, Except.ok.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hParts := checkElabWf_parts hwf
        have hStep := fun (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) =>
          let hm0 := initLitMap_matches nl inp st hcap
          let hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
          let hfSpec := lowerFlopsAux_spec hdSpec.2
            (fun k hk => by simp at hk) hParts.2.2.1 hfl
          And.intro hdSpec hfSpec
        have hWf : p2.1.Wf := by
          let inp0 : Bits nl.piIds.size := fun _ => false
          let st0 : Bits nl.flops.size := fun _ => false
          exact (hStep inp0 st0).2.2.1
        refine ⟨hWf, ?_, ?_⟩
        · intro inp st i
          have hfSpec := (hStep inp st).2
          have hi : i.val < nl.flops.toList.length := by simp
          have hGet := hfSpec.2.2.2.2 i.val hi
          simp only [Array.size_empty, Nat.zero_add] at hGet
          dsimp only [evalNetlistNext]
          have hq := initEnv_flop_qId hParts.2.2.2.2.1 inp st i
          simp only [Array.getElem_toList] at hGet ⊢
          rw [hGet.2]
          congr 1
        · intro inp st j
          have hs := hStep inp st
          have hdSpec := hs.1
          have hfSpec := hs.2
          have hj : j.val < nl.poSigs.size := j.isLt
          have hjMem : nl.poSigs[j.val] ∈ nl.poSigs.toList := Array.getElem_mem_toList hj
          have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j.val] (hParts.2.1 _ hjMem)
          have hMapSz : j.val < (nl.poSigs.map (lowerNetSig p1.2)).size := by simp
          dsimp only [evalNetlistOut]
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hMapSz,
            Option.getD_some, Array.getElem_map]
          rw [Aig.evalLit_extend_node hfSpec.1 hSig.1, hSig.2]
          rfl

end

end LeanQbe.T.Examples.Cec.Netlist
