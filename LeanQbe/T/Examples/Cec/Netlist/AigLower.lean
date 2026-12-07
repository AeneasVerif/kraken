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

/-- Elaborated reset and optional secondary preset specification for one unbanked 1-bit flop. -/
structure ElabReset where
  kind : ResetKind := .none
  sig? : Option NetSig := none
  active : Bool := true
  resetVal : Bool := false
  setKind : ResetKind := .none
  setSig? : Option NetSig := none
  setActive : Bool := true
  setVal : Bool := true
  deriving DecidableEq, Repr, Inhabited

namespace ElabReset

/-- Net IDs referenced by an `ElabReset` (both primary reset and optional preset). -/
def deps (r : ElabReset) : List NetId :=
  (match r.sig? with | none => [] | some s => s.deps) ++
  (match r.setSig? with | none => [] | some s => s.deps)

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
- `.sync`: synchronous reset/preset fires only when `clkActive && effEn` (`rst` beats `preset`)
- `.async`: asynchronous reset/preset fires immediately regardless of `clkActive` or `effEn`
  (`rst` beats `preset`, and async overrides sync/clocked updates). -/
def evalFlopNext (clkActive : Bool) (env : NetId → Bool) (f : ElabFlop)
    (curQ : Bool) : Bool :=
  let effEn := f.enConds.all (ElabEnable.eval env)
  let rstActive := match f.rst.sig? with
    | none => false
    | some rs => rs.eval env == f.rst.active
  let setActive := match f.rst.setSig? with
    | none => false
    | some ss => ss.eval env == f.rst.setActive
  let d1 := match f.rst.setKind with
    | .sync => if setActive then f.rst.setVal else f.dSig.eval env
    | _ => f.dSig.eval env
  let syncVal := match f.rst.kind with
    | .sync => if rstActive then f.rst.resetVal else d1
    | _ => d1
  let clkVal := if clkActive && effEn then syncVal else curQ
  let afterAsyncSet := match f.rst.setKind with
    | .async => if setActive then f.rst.setVal else clkVal
    | _ => clkVal
  match f.rst.kind with
  | .async => if rstActive then f.rst.resetVal else afterAsyncSet
  | _ => afterAsyncSet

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

/-- Lower an optional active-high/active-low `NetSig` into its active-condition AIG literal. -/
def sigActiveLit (lm : Array UInt32) (sig? : Option NetSig) (active : Bool) : UInt32 :=
  match sig? with
  | none => 0
  | some s => if active then lowerNetSig lm s else lowerNetSig lm s ^^^ 1

/-- Conditionally emit an AIG override mux when `kind == target`, else return `fallLit`. -/
def emitOptOverride (kind target : ResetKind) (g : Aig)
    (condLit valLit fallLit : UInt32) : Except String (Aig × UInt32) :=
  if kind == target then emitIte g condLit valLit fallLit else .ok (g, fallLit)

/-- Lower one flip-flop lane's next-state function (under active root clock tick). -/
def lowerFlopNext (g : Aig) (litMap : Array UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ← lowerEnableList g litMap f.enConds
  let rstActiveLit : UInt32 := sigActiveLit litMap f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := sigActiveLit litMap f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1 setActiveLit setValLit dLit
  let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
  let (g4, clkLit) ← emitIte g3 effEnLit syncLit curLit
  let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit clkLit
  emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet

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

private theorem lowerOptOverride_spec {g g' : Aig} {ρ : Nat → Bool}
    {target kind : ResetKind} {condLit valLit fallLit out : UInt32}
    {condVal valBool fallVal : Bool}
    (hwf : g.Wf)
    (hC : (condLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hV : (valLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hF : (fallLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hCval : g.evalLit ρ condLit = condVal)
    (hVval : g.evalLit ρ valLit = valBool)
    (hFval : g.evalLit ρ fallLit = fallVal)
    (h : emitOptOverride kind target g condLit valLit fallLit = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out =
        (if kind == target then (if condVal then valBool else fallVal) else fallVal) := by
  unfold emitOptOverride at h
  by_cases hk : (kind == target) = true
  · simp only [hk, ↓reduceIte] at h ⊢
    have hs := emitIte_spec hwf hC hV hF h
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    rw [hs.2.2.2 ρ, hCval, hVval, hFval]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hwf, hF, hFval⟩

private theorem lit_lt_ext {g g' : Aig} {l : UInt32} (hext : g ≤ g')
    (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (l >>> 1).toNat < g'.A + 1 + g'.nodes.size := by
  have := hext.1; have := hext.2.1; omega

private def evalOptActive (env : NetId → Bool) (sig? : Option NetSig) (active : Bool) : Bool :=
  match sig? with
  | none => false
  | some s => s.eval env == active

private theorem lowerSigActive_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) (sig? : Option NetSig) (active : Bool)
    (hdeps : ∀ id ∈ (match sig? with | none => [] | some s => s.deps), id < numNets) :
    (sigActiveLit lm sig? active >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (sigActiveLit lm sig? active) = evalOptActive env sig? active := by
  cases sig? with
  | none =>
    exact ⟨by simp [sigActiveLit]; omega, by simp [sigActiveLit, evalOptActive]⟩
  | some s =>
    have hs := lowerNetSig_spec hm s hdeps
    cases active with
    | false =>
      exact ⟨lsr1_xor_one_lt hs.1, by simp [sigActiveLit, evalOptActive, Aig.evalLit_xor_one, hs.2]⟩
    | true =>
      exact ⟨hs.1, by simp [sigActiveLit, evalOptActive, hs.2]⟩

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
  have hsR0 := lowerSigActive_spec hm f.rst.sig? f.rst.active
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  have hsS0 := lowerSigActive_spec hm f.rst.setSig? f.rst.setActive
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  cases hEn : lowerEnableList g lm f.enConds with
  | error err => simp [hEn, bind, Except.bind] at h
  | ok p1 =>
    simp only [hEn, bind, Except.bind] at h
    have hsEn := lowerEnableList_spec hm hen hEn
    let rLit : UInt32 := sigActiveLit lm f.rst.sig? f.rst.active
    let sLit : UInt32 := sigActiveLit lm f.rst.setSig? f.rst.setActive
    let rvLit : UInt32 := if f.rst.resetVal then 1 else 0
    let svLit : UInt32 := if f.rst.setVal then 1 else 0
    have hQ1 := lit_lt_ext hsEn.1 hsQ.1
    have hD1 := lit_lt_ext hsEn.1 hsD.1
    have hR1 := lit_lt_ext hsEn.1 hsR0.1
    have hS1 := lit_lt_ext hsEn.1 hsS0.1
    have hRV1 : (rvLit >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      cases hrv : f.rst.resetVal <;> simp [rvLit, hrv] <;> omega
    have hSV1 : (svLit >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
      cases hsv : f.rst.setVal <;> simp [svLit, hsv] <;> omega
    have hQval1 : p1.1.evalLit ρ (lm.getD f.qId 0) = curQ := by
      rw [Aig.evalLit_extend_node hsEn.1 hsQ.1, hsQ.2, hqEq]
    have hDval1 : p1.1.evalLit ρ (lowerNetSig lm f.dSig) = f.dSig.eval env := by
      rw [Aig.evalLit_extend_node hsEn.1 hsD.1, hsD.2]
    have hRval1 : p1.1.evalLit ρ rLit = evalOptActive env f.rst.sig? f.rst.active := by
      dsimp only [rLit]; rw [Aig.evalLit_extend_node hsEn.1 hsR0.1]; exact hsR0.2
    have hSval1 : p1.1.evalLit ρ sLit = evalOptActive env f.rst.setSig? f.rst.setActive := by
      dsimp only [sLit]; rw [Aig.evalLit_extend_node hsEn.1 hsS0.1]; exact hsS0.2
    have hRVval1 : p1.1.evalLit ρ rvLit = f.rst.resetVal := by
      cases hrv : f.rst.resetVal <;> simp [rvLit, hrv]
    have hSVval1 : p1.1.evalLit ρ svLit = f.rst.setVal := by
      cases hsv : f.rst.setVal <;> simp [svLit, hsv]
    cases h2 : emitOptOverride f.rst.setKind .sync p1.1
        (sigActiveLit lm f.rst.setSig? f.rst.setActive) (if f.rst.setVal then 1 else 0)
        (lowerNetSig lm f.dSig) with
    | error err => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hs2 := lowerOptOverride_spec hsEn.2.1 hS1 hSV1 hD1 hSval1 hSVval1 hDval1 h2
      have hR2 := lit_lt_ext hs2.1 hR1
      have hRV2 := lit_lt_ext hs2.1 hRV1
      have hRval2 : p2.1.evalLit ρ rLit = evalOptActive env f.rst.sig? f.rst.active :=
        (Aig.evalLit_extend_node hs2.1 hR1).trans hRval1
      have hRVval2 : p2.1.evalLit ρ rvLit = f.rst.resetVal :=
        (Aig.evalLit_extend_node hs2.1 hRV1).trans hRVval1
      cases h3 : emitOptOverride f.rst.kind .sync p2.1
          (sigActiveLit lm f.rst.sig? f.rst.active) (if f.rst.resetVal then 1 else 0) p2.2 with
      | error err => simp [h3] at h
      | ok p3 =>
        simp only [h3] at h
        have hs3 := lowerOptOverride_spec hs2.2.1 hR2 hRV2 hs2.2.2.1 hRval2 hRVval2 hs2.2.2.2 h3
        have h13 : p1.1 ≤ p3.1 := Aig.extends_trans hs2.1 hs3.1
        have hEn3 := lit_lt_ext h13 hsEn.2.2.1
        have hQ3 := lit_lt_ext h13 hQ1
        cases h4 : emitIte p3.1 p1.2 p3.2 (lm.getD f.qId 0) with
        | error err => rw [h4] at h; cases h
        | ok p4 =>
          rw [h4] at h
          dsimp only at h
          have hs4 := emitIte_spec hs3.2.1 hEn3 hs3.2.2.1 hQ3 h4
          have h14 : p1.1 ≤ p4.1 := Aig.extends_trans h13 hs4.1
          have hS4 := lit_lt_ext h14 hS1
          have hSV4 := lit_lt_ext h14 hSV1
          have hSval4 : p4.1.evalLit ρ sLit = evalOptActive env f.rst.setSig? f.rst.setActive :=
            (Aig.evalLit_extend_node h14 hS1).trans hSval1
          have hSVval4 : p4.1.evalLit ρ svLit = f.rst.setVal :=
            (Aig.evalLit_extend_node h14 hSV1).trans hSVval1
          have hClkVal4 : p4.1.evalLit ρ p4.2 =
              (if f.enConds.all (ElabEnable.eval env) then p3.1.evalLit ρ p3.2 else curQ) := by
            rw [hs4.2.2.2 ρ, Aig.evalLit_extend_node h13 hsEn.2.2.1, hsEn.2.2.2,
              Aig.evalLit_extend_node h13 hQ1, hQval1]
          cases h5 : emitOptOverride f.rst.setKind .async p4.1
              (sigActiveLit lm f.rst.setSig? f.rst.setActive)
              (if f.rst.setVal then 1 else 0) p4.2 with
          | error err => simp [h5] at h
          | ok p5 =>
            simp only [h5] at h
            have hs5 := lowerOptOverride_spec hs4.2.1 hS4 hSV4 hs4.2.2.1
              hSval4 hSVval4 hClkVal4 h5
            have h15 : p1.1 ≤ p5.1 := Aig.extends_trans h14 hs5.1
            have hR5 := lit_lt_ext h15 hR1
            have hRV5 := lit_lt_ext h15 hRV1
            have hRval5 : p5.1.evalLit ρ rLit = evalOptActive env f.rst.sig? f.rst.active :=
              (Aig.evalLit_extend_node h15 hR1).trans hRval1
            have hRVval5 : p5.1.evalLit ρ rvLit = f.rst.resetVal :=
              (Aig.evalLit_extend_node h15 hRV1).trans hRVval1
            have hs6 := lowerOptOverride_spec hs5.2.1 hR5 hRV5 hs5.2.2.1
              hRval5 hRVval5 hs5.2.2.2 h
            refine ⟨Aig.extends_trans hsEn.1 (Aig.extends_trans h15 hs6.1),
              hs6.2.1, hs6.2.2.1, ?_⟩
            rw [hs6.2.2.2, hs3.2.2.2]
            unfold evalFlopNext evalOptActive
            cases f.rst.kind <;> cases f.rst.setKind <;> simp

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

/-- Exact array-size and literal-bound guarantees for `lowerElabToAig` (used for `Aiger19`
lowering and well-formedness proofs). -/
theorem lowerElabToAig_lits_wf {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    aig.A = nl.piIds.size + nl.flops.size ∧
    nextLits.size = nl.flops.size ∧
    outLits.size = nl.poSigs.size ∧
    (∀ i (_hi : i < nextLits.size), (nextLits[i] >>> 1).toNat < aig.A + 1 + aig.nodes.size) ∧
    (∀ j (_hj : j < outLits.size), (outLits[j] >>> 1).toNat < aig.A + 1 + aig.nodes.size) := by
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
        let inp0 : Bits nl.piIds.size := fun _ => false
        let st0 : Bits nl.flops.size := fun _ => false
        have hm0 := initLitMap_matches nl inp0 st0 hcap
        have hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
        have hfSpec := lowerFlopsAux_spec hdSpec.2
          (fun k hk => by simp at hk) hParts.2.2.1 hfl
        have hA : p2.1.A = nl.piIds.size + nl.flops.size := by
          have h1 := hdSpec.1.1; dsimp only at h1
          have h2 := hfSpec.1.1
          omega
        have hNextSz : p2.2.size = nl.flops.size := by simpa using hfSpec.2.2.1
        refine ⟨hA, hNextSz, by simp, ?_, ?_⟩
        · intro i hi
          have hiL : i < nl.flops.toList.length := by simpa [hNextSz] using hi
          have hGet := (hfSpec.2.2.2.2 i hiL).1
          simp only [Array.size_empty, Nat.zero_add, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hi, Option.getD_some] at hGet
          exact hGet
        · intro j hj
          have hjPo : j < nl.poSigs.size := by simpa using hj
          have hjMem : nl.poSigs[j] ∈ nl.poSigs.toList := Array.getElem_mem_toList hjPo
          have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j] (hParts.2.1 _ hjMem)
          simpa [Array.getElem_map] using lit_lt_ext hfSpec.1 hSig.1

/-! ## 5. Linear `O(N)` Rank-Witness Acyclicity, Source Disjointness & Fast AIG Lowering -/

/-- Build a 1-based position rank witness array (`ranks[d_i.outId] = i + 1`, non-drivers = `0`)
in `O(numNets + |ds|)` time (tail-recursive). -/
def computeDriverRanksAux (idx : Nat) (ranks : Array Nat) : List CombNetDriver → Array Nat
  | [] => ranks
  | d :: ds =>
    let ranks' := if h : d.outId < ranks.size then ranks.set d.outId (idx + 1) h else ranks
    computeDriverRanksAux (idx + 1) ranks' ds

/-- Build a topological rank witness array for `ds` over `0 .. numNets - 1`. -/
def computeDriverRanks (numNets : Nat) (ds : List CombNetDriver) : Array Nat :=
  computeDriverRanksAux 0 (Array.replicate numNets 0) ds

/-- Tail-recursive `O(|ds| + |edges|)` rank-witness acyclicity checker:
verifies that driver `d_i` has rank `idx + 1` and all its dependencies have rank `< idx + 1`. -/
def checkTopoRanksFrom (ranks : Array Nat) (idx : Nat) : List CombNetDriver → Bool
  | [] => true
  | d :: ds =>
    if ranks.getD d.outId 0 == idx + 1 &&
       d.expr.deps.all (fun dep => decide (ranks.getD dep 0 < idx + 1)) then
      checkTopoRanksFrom ranks (idx + 1) ds
    else
      false

/-- Linear-time topological order verifier backed by a rank witness array `ranks`. -/
def checkTopoRanks (ranks : Array Nat) (ds : List CombNetDriver) : Bool :=
  checkTopoRanksFrom ranks 0 ds

/-- Linear-time `O(numNets + |ds| + |edges|)` drop-in replacement for `isTopoDrivers`. -/
def isTopoDriversFast (numNets : Nat) (ds : List CombNetDriver) : Bool :=
  checkTopoRanks (computeDriverRanks numNets ds) ds

private theorem checkTopoRanksFrom_gt (ranks : Array Nat) (idx : Nat) (ds : List CombNetDriver)
    (h : checkTopoRanksFrom ranks idx ds = true) :
    ∀ d ∈ ds, idx < ranks.getD d.outId 0 := by
  induction ds generalizing idx with
  | nil => intro d hd; cases hd
  | cons d0 ds ih =>
    unfold checkTopoRanksFrom at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · have hgt := ih (idx + 1) h d hmem
        omega
    · simp at h

private theorem checkTopoRanksFrom_implies_isTopoDrivers (ranks : Array Nat) (idx : Nat)
    (ds : List CombNetDriver) (h : checkTopoRanksFrom ranks idx ds = true) :
    isTopoDrivers ds = true := by
  induction ds generalizing idx with
  | nil => rfl
  | cons d0 ds ih =>
    unfold checkTopoRanksFrom at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hGt := checkTopoRanksFrom_gt ranks (idx + 1) ds h
      have hNoDup : (!(ds.any (fun d' => d'.outId == d0.outId))) = true := by
        rw [Bool.not_eq_true', List.any_eq_false]
        intro d' hd' heq
        have hlt := hGt d' hd'
        rw [beq_iff_eq.mp heq, hcond.1] at hlt
        omega
      have hDeps : d0.expr.deps.all (fun dep =>
          dep != d0.outId && !(ds.any (fun d' => d'.outId == dep))) = true := by
        rw [List.all_eq_true]
        intro dep hdep
        have hltDep : ranks.getD dep 0 < idx + 1 :=
          of_decide_eq_true (List.all_eq_true.mp hcond.2 dep hdep)
        rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false]
        refine ⟨?_, ?_⟩
        · intro heq; rw [heq, hcond.1] at hltDep; omega
        · intro d' hd' heq
          have hgt' := hGt d' hd'
          rw [beq_iff_eq.mp heq] at hgt'
          omega
      simp only [isTopoDrivers, hNoDup, hDeps, ih (idx + 1) h, Bool.and_self]
    · simp at h

/-- Rank-witness acyclicity soundness: `checkTopoRanks ranks ds = true` implies `isTopoDrivers`. -/
theorem checkTopoRanks_implies_isTopoDrivers (ranks : Array Nat) (ds : List CombNetDriver)
    (h : checkTopoRanks ranks ds = true) : isTopoDrivers ds = true :=
  checkTopoRanksFrom_implies_isTopoDrivers ranks 0 ds h

/-- Soundness of `isTopoDriversFast`: linear-time check implies `isTopoDrivers`. -/
theorem isTopoDriversFast_implies_isTopoDrivers (numNets : Nat) (ds : List CombNetDriver)
    (h : isTopoDriversFast numNets ds = true) : isTopoDrivers ds = true :=
  checkTopoRanks_implies_isTopoDrivers _ ds h

/-- Direct topological fixpoint soundness from an `O(N)` rank witness `ranks`. -/
theorem evalDrivers_fixpoint_of_ranks (env : NetId → Bool) (ds : List CombNetDriver)
    (ranks : Array Nat) (h : checkTopoRanks ranks ds = true) :
    ∀ d ∈ ds, evalDrivers env ds d.outId = d.expr.eval (evalDrivers env ds) :=
  evalDrivers_fixpoint env ds (checkTopoRanks_implies_isTopoDrivers ranks ds h)

/-- Fill primary-input source tags `tags[piIds[i]] = i + 1` in `O(I)` time. -/
def fillPiTags (piIds : Array NetId) (idx : Nat) (tags : Array Nat) : Array Nat :=
  if h : idx < piIds.size then
    let id := piIds[idx]
    let tags' := if h2 : id < tags.size then tags.set id (idx + 1) h2 else tags
    fillPiTags piIds (idx + 1) tags'
  else tags
termination_by piIds.size - idx

/-- Fill flop-`Q` source tags `tags[flops[j].qId] = base + j + 1` in `O(L)` time. -/
def fillFlopTags (flops : Array ElabFlop) (base idx : Nat) (tags : Array Nat) : Array Nat :=
  if h : idx < flops.size then
    let id := flops[idx].qId
    let tags' := if h2 : id < tags.size then tags.set id (base + idx + 1) h2 else tags
    fillFlopTags flops base (idx + 1) tags'
  else tags
termination_by flops.size - idx

/-- Compute source ownership tag witness array in `O(numNets + I + L)` time. -/
def computeSourceTags (nl : ElabNetlist) : Array Nat :=
  let t0 := Array.replicate nl.numNets 0
  let t1 := fillPiTags nl.piIds 0 t0
  fillFlopTags nl.flops nl.piIds.size 0 t1

/-- Verify primary-input tags `tags[piIds[i]] == i + 1` in `O(I)` time. -/
def checkPiTagsFrom (tags : Array Nat) (piIds : Array NetId) (idx : Nat) : Bool :=
  if h : idx < piIds.size then
    if tags.getD piIds[idx] 0 == idx + 1 then
      checkPiTagsFrom tags piIds (idx + 1)
    else false
  else true
termination_by piIds.size - idx

/-- Verify flop-`Q` tags `tags[flops[j].qId] == base + j + 1` in `O(L)` time. -/
def checkFlopTagsFrom (tags : Array Nat) (base : Nat) (flops : Array ElabFlop)
    (idx : Nat) : Bool :=
  if h : idx < flops.size then
    if tags.getD flops[idx].qId 0 == base + idx + 1 then
      checkFlopTagsFrom tags base flops (idx + 1)
    else false
  else true
termination_by flops.size - idx

/-- Linear-time `O(I + L + |ds|)` source-disjointness & duplicate-freedom verifier using
ownership witness `tags`. -/
def checkSourceTags (tags : Array Nat) (nl : ElabNetlist) : Bool :=
  checkPiTagsFrom tags nl.piIds 0 &&
  checkFlopTagsFrom tags nl.piIds.size nl.flops 0 &&
  nl.drivers.all (fun d => tags.getD d.outId 0 == 0)

/-- Linear-time `O(numNets + I + L + |ds|)` drop-in replacement for `checkSourcesWf`. -/
def checkSourcesWfFast (nl : ElabNetlist) : Bool :=
  checkSourceTags (computeSourceTags nl) nl

private theorem checkPiTagsFrom_spec (tags : Array Nat) (piIds : Array NetId) (idx : Nat)
    (h : checkPiTagsFrom tags piIds idx = true) :
    ∀ i (hi : i < piIds.size), idx ≤ i → tags.getD piIds[i] 0 = i + 1 := by
  unfold checkPiTagsFrom at h
  split at h
  · next hlt =>
    split at h
    · next hEq =>
      intro i hi hge
      by_cases he : i = idx
      · subst he; exact beq_iff_eq.mp hEq
      · exact checkPiTagsFrom_spec tags piIds (idx + 1) h i hi (by omega)
    · simp at h
  · next hge =>
    intro i hi hle; omega
termination_by piIds.size - idx

private theorem checkFlopTagsFrom_spec (tags : Array Nat) (base : Nat) (flops : Array ElabFlop)
    (idx : Nat) (h : checkFlopTagsFrom tags base flops idx = true) :
    ∀ j (hj : j < flops.size), idx ≤ j → tags.getD flops[j].qId 0 = base + j + 1 := by
  unfold checkFlopTagsFrom at h
  split at h
  · next hlt =>
    split at h
    · next hEq =>
      intro j hj hge
      by_cases he : j = idx
      · subst he; exact beq_iff_eq.mp hEq
      · exact checkFlopTagsFrom_spec tags base flops (idx + 1) h j hj (by omega)
    · simp at h
  · next hge =>
    intro j hj hle; omega
termination_by flops.size - idx

private theorem nodup_of_getElem_inj {l : List Nat}
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) : l.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij hEq
  exact Nat.ne_of_lt hij (hinj i j hi hj hEq)

/-- Source-tag witness soundness: `checkSourceTags tags nl = true` implies `checkSourcesWf nl`. -/
theorem checkSourceTags_implies_checkSourcesWf (tags : Array Nat) (nl : ElabNetlist)
    (h : checkSourceTags tags nl = true) : checkSourcesWf nl = true := by
  unfold checkSourceTags at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hPi, hFl⟩, hDrv⟩
  have hPiT := checkPiTagsFrom_spec tags nl.piIds 0 hPi
  have hFlT := checkFlopTagsFrom_spec tags nl.piIds.size nl.flops 0 hFl
  have hPiNodup : nl.piIds.toList.Nodup := by
    apply nodup_of_getElem_inj
    intro i j hi hj hEq
    have hi' : i < nl.piIds.size := by simpa using hi
    have hj' : j < nl.piIds.size := by simpa using hj
    have hPiEq : nl.piIds[i]'hi' = nl.piIds[j]'hj' := by simpa using hEq
    have t1 := hPiT i hi' (Nat.zero_le i)
    have t2 := hPiT j hj' (Nat.zero_le j)
    rw [hPiEq] at t1; omega
  have hQNodup : (nl.flops.toList.map (·.qId)).Nodup := by
    apply nodup_of_getElem_inj
    intro i j hi hj hEq
    have hi' : i < nl.flops.size := by simpa using hi
    have hj' : j < nl.flops.size := by simpa using hj
    have hQEq : (nl.flops[i]'hi').qId = (nl.flops[j]'hj').qId := by simpa using hEq
    have t1 := hFlT i hi' (Nat.zero_le i)
    have t2 := hFlT j hj' (Nat.zero_le j)
    rw [hQEq] at t1; omega
  have hDisj : nl.piIds.toList.all
      (fun p => !((nl.flops.toList.map (·.qId)).contains p)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [Bool.not_eq_true']
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]
    intro hq
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hq with ⟨f, hf, hfq⟩
    rcases List.getElem_of_mem hf with ⟨j, hj, rfl⟩
    have hi' : i < nl.piIds.size := by simpa using hi
    have hj' : j < nl.flops.size := by simpa using hj
    have t1 := hPiT i hi' (Nat.zero_le i)
    have t2 := hFlT j hj' (Nat.zero_le j)
    have hEq : (nl.flops[j]'hj').qId = nl.piIds[i]'hi' := by simpa using hfq
    rw [hEq] at t2; omega
  have hDrvDisj : nl.drivers.all (fun d =>
      !(nl.piIds.toList.contains d.outId) &&
      !((nl.flops.toList.map (·.qId)).contains d.outId)) = true := by
    rw [List.all_eq_true]
    intro d hd
    have hd0 : tags.getD d.outId 0 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hDrv d hd)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨i, hi, hEq⟩
      have hi' : i < nl.piIds.size := by simpa using hi
      have t1 := hPiT i hi' (Nat.zero_le i)
      have hEq' : nl.piIds[i]'hi' = d.outId := by simpa using hEq
      rw [hEq'] at t1; omega
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨f, hf, hfq⟩
      rcases List.getElem_of_mem hf with ⟨j, hj, rfl⟩
      have hj' : j < nl.flops.size := by simpa using hj
      have t2 := hFlT j hj' (Nat.zero_le j)
      have hEq' : (nl.flops[j]'hj').qId = d.outId := by simpa using hfq
      rw [hEq'] at t2; omega
  unfold checkSourcesWf
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hPiNodup, hQNodup⟩, hDisj⟩, hDrvDisj⟩

/-- Soundness of `checkSourcesWfFast`: linear-time check implies `checkSourcesWf`. -/
theorem checkSourcesWfFast_implies_checkSourcesWf (nl : ElabNetlist)
    (h : checkSourcesWfFast nl = true) : checkSourcesWf nl = true :=
  checkSourceTags_implies_checkSourcesWf _ nl h

/-- Tail-recursive `O(arr.size)` array universal check without allocating `arr.toList`. -/
def checkArrAllFrom {α : Type} (arr : Array α) (p : α → Bool) (idx : Nat) : Bool :=
  if h : idx < arr.size then
    if p arr[idx] then checkArrAllFrom arr p (idx + 1) else false
  else true
termination_by arr.size - idx

private theorem checkArrAllFrom_spec {α : Type} (arr : Array α) (p : α → Bool) (idx : Nat)
    (h : checkArrAllFrom arr p idx = true) :
    ∀ i (hi : i < arr.size), idx ≤ i → p arr[i] = true := by
  unfold checkArrAllFrom at h
  split at h
  · next hlt =>
    split at h
    · next hp =>
      intro i hi hge
      by_cases he : i = idx
      · subst he; exact hp
      · exact checkArrAllFrom_spec arr p (idx + 1) h i hi (by omega)
    · simp at h
  · next hge =>
    intro i hi hle; omega
termination_by arr.size - idx

private theorem checkArrAllFrom_zero_implies_list_all {α : Type} (arr : Array α) (p : α → Bool)
    (h : checkArrAllFrom arr p 0 = true) : arr.toList.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hi' : i < arr.size := by simpa using hi
  simpa using checkArrAllFrom_spec arr p 0 h i hi' (Nat.zero_le i)

/-- Linear-time `O(numNets + I + L + |ds| + |edges|)` well-formedness verifier taking
explicit source-tag and topological-rank witness arrays. -/
def checkElabWfWithWitness (nl : ElabNetlist) (tags ranks : Array Nat) : Bool :=
  let piOk := checkArrAllFrom nl.piIds (fun id => decide (id < nl.numNets)) 0
  let poOk := checkArrAllFrom nl.poSigs
    (fun s => s.deps.all (fun id => decide (id < nl.numNets))) 0
  let flOk := checkArrAllFrom nl.flops (fun f =>
    decide (f.qId < nl.numNets) &&
      f.dSig.deps.all (fun id => decide (id < nl.numNets)) &&
      f.enConds.all (fun e => e.deps.all (fun id => decide (id < nl.numNets))) &&
      f.rst.deps.all (fun id => decide (id < nl.numNets))) 0
  let drvOk := nl.drivers.all fun d =>
    decide (d.outId < nl.numNets) && d.expr.deps.all (fun id => decide (id < nl.numNets))
  piOk && poOk && flOk && drvOk && checkSourceTags tags nl && checkTopoRanks ranks nl.drivers

/-- Linear-time `O(numNets + I + L + |ds| + |edges|)` structural well-formedness check. -/
def checkElabWfFast (nl : ElabNetlist) : Bool :=
  checkElabWfWithWitness nl (computeSourceTags nl) (computeDriverRanks nl.numNets nl.drivers)

/-- Witness-backed linear check implies `checkElabWf nl = true`. -/
theorem checkElabWfWithWitness_implies_checkElabWf (nl : ElabNetlist) (tags ranks : Array Nat)
    (h : checkElabWfWithWitness nl tags ranks = true) : checkElabWf nl = true := by
  unfold checkElabWfWithWitness at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hPi, hPo⟩, hFl⟩, hDrv⟩, hSrc⟩, hTopo⟩
  unfold checkElabWf
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨checkArrAllFrom_zero_implies_list_all _ _ hPi,
    checkArrAllFrom_zero_implies_list_all _ _ hPo⟩,
    checkArrAllFrom_zero_implies_list_all _ _ hFl⟩, hDrv⟩,
    checkSourceTags_implies_checkSourcesWf tags nl hSrc⟩,
    checkTopoRanks_implies_isTopoDrivers ranks nl.drivers hTopo⟩

/-- Soundness of `checkElabWfFast`: linear-time check implies `checkElabWf nl = true`. -/
theorem checkElabWfFast_implies_checkElabWf (nl : ElabNetlist)
    (h : checkElabWfFast nl = true) : checkElabWf nl = true :=
  checkElabWfWithWitness_implies_checkElabWf nl _ _ h

/-- Tail-recursive `O(k)` reverse-scatter helper assigning `acc[f i |>.1] := (f i).2` from
`k - 1` down to `0` so the smallest matching index wins (matching `List.find?`). -/
def scatterRevAux (f : Nat → Nat × UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | k + 1, acc =>
    let (id, lit) := f k
    let acc' := if h : id < acc.size then acc.set id lit h else acc
    scatterRevAux f k acc'

/-- Linear-time `O(numNets + I + L)` `NetId → UInt32` initial AIG literal map, proved
unconditionally equal to `initLitMap`. -/
def initLitMapFast (nl : ElabNetlist) : Array UInt32 :=
  let a0 := Array.replicate nl.numNets (0 : UInt32)
  let a1 := scatterRevAux
    (fun k =>
      let qId := (nl.flops.getD k default).qId
      (qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
    nl.flops.size a0
  scatterRevAux
    (fun k => (nl.piIds.getD k 0, UInt32.ofNat (2 * (k + 1))))
    nl.piIds.size a1

private theorem scatterRevAux_size (f : Nat → Nat × UInt32) (k : Nat) (acc : Array UInt32) :
    (scatterRevAux f k acc).size = acc.size := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    unfold scatterRevAux
    rw [ih]
    split <;> simp

private theorem finRange_succ_find? {n : Nat} (p : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).find? p =
      match (List.finRange n).find? (fun i => p ⟨i.val, by omega⟩) with
      | some i => some ⟨i.val, by omega⟩
      | none => if p ⟨n, Nat.lt_succ_self n⟩ then some ⟨n, Nat.lt_succ_self n⟩ else none := by
  have hRange : List.finRange (n + 1) =
      (List.finRange n).map (fun i => ⟨i.val, by omega⟩) ++ [⟨n, Nat.lt_succ_self n⟩] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_finRange]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_finRange]
        ext; simp
      · have heq : i = n := by simp at hi1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [hRange, List.find?_append, List.find?_map]
  cases h : (List.finRange n).find? (p ∘ fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + 1))) with
  | some i =>
    have h' : (List.finRange n).find? (fun i : Fin n => p ⟨i.val, by omega⟩) = some i := h
    simp [h']
  | none =>
    have h' : (List.finRange n).find? (fun i : Fin n => p ⟨i.val, by omega⟩) = none := h
    simp [h']

private theorem scatterRevAux_getElem (f : Nat → Nat × UInt32) (k : Nat) (acc : Array UInt32)
    (id : Nat) (hid : id < acc.size) :
    (scatterRevAux f k acc)[id]'(by rw [scatterRevAux_size]; exact hid) =
      match (List.finRange k).find? (fun i => (f i.val).1 == id) with
      | some i => (f i.val).2
      | none => acc[id]'hid := by
  induction k generalizing acc with
  | zero => simp [scatterRevAux]
  | succ k ih =>
    unfold scatterRevAux
    let acc' := if h : (f k).1 < acc.size then acc.set (f k).1 (f k).2 h else acc
    have hsz' : acc'.size = acc.size := by dsimp only [acc']; split <;> simp
    have hid' : id < acc'.size := by rw [hsz']; exact hid
    have hstep := ih acc' hid'
    rw [finRange_succ_find?]
    cases hfind : (List.finRange k).find? (fun i => (f i.val).1 == id) with
    | some i =>
      simp only [hfind] at hstep ⊢
      exact hstep
    | none =>
      simp only [hfind] at hstep ⊢
      rw [hstep]
      by_cases hmatch : (f k).1 = id
      · have hb : ((f k).1 == id) = true := beq_iff_eq.mpr hmatch
        have hlt : (f k).1 < acc.size := by rw [hmatch]; exact hid
        simp only [hb, ↓reduceIte, acc', hlt, ↓reduceDIte]
        simp [hmatch]
      · have hb : ((f k).1 == id) = false := beq_false_of_ne hmatch
        simp only [hb, Bool.false_eq_true, ↓reduceIte, acc']
        split
        · next hlt => exact Array.getElem_set_ne hlt hid hmatch
        · rfl

/-- Unconditional equality between linear-time `initLitMapFast` and specification `initLitMap`. -/
theorem initLitMapFast_eq (nl : ElabNetlist) : initLitMapFast nl = initLitMap nl := by
  apply Array.ext
  · simp [initLitMapFast, initLitMap, scatterRevAux_size]
  · intro id h1 h2
    have hid : id < nl.numNets := by simpa [initLitMap] using h2
    dsimp only [initLitMapFast, initLitMap] at h1 h2 ⊢
    rw [Array.getElem_ofFn]
    have hsz1 : (scatterRevAux
        (fun k => ((nl.flops.getD k default).qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
        nl.flops.size (Array.replicate nl.numNets (0 : UInt32))).size = nl.numNets := by
      simp [scatterRevAux_size]
    have hpi := scatterRevAux_getElem
      (fun k => (nl.piIds.getD k 0, UInt32.ofNat (2 * (k + 1))))
      nl.piIds.size _ id (by rw [hsz1]; exact hid)
    rw [hpi]
    have hpiPred : (fun i : Fin nl.piIds.size => (nl.piIds.getD i.val 0 == id)) =
        (fun i : Fin nl.piIds.size => (nl.piIds[i] == id)) := by
      funext i
      simp [Array.getD_eq_getD_getElem?]
    rw [hpiPred]
    cases (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
    | some i => rfl
    | none =>
      have hfl := scatterRevAux_getElem
        (fun k => ((nl.flops.getD k default).qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
        nl.flops.size (Array.replicate nl.numNets (0 : UInt32)) id (by simp [hid])
      rw [hfl]
      have hflPred : (fun j : Fin nl.flops.size => ((nl.flops.getD j.val default).qId == id)) =
          (fun j : Fin nl.flops.size => (nl.flops[j].qId == id)) := by
        funext j
        simp [Array.getD_eq_getD_getElem?]
      rw [hflPred]
      cases (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
      | some j => rfl
      | none => simp

@[csimp] theorem initLitMap_csimp : @initLitMap = @initLitMapFast :=
  funext fun nl => (initLitMapFast_eq nl).symm

/-- Tail-recursive array-indexed flop lowering avoiding `nl.flops.toList` allocation. -/
def lowerFlopsArrAux (g : Aig) (litMap : Array UInt32) (flops : Array ElabFlop)
    (idx : Nat) (acc : Array UInt32) : Except String (Aig × Array UInt32) :=
  if h : idx < flops.size then do
    let (g1, nl) ← lowerFlopNext g litMap flops[idx]
    lowerFlopsArrAux g1 litMap flops (idx + 1) (acc.push nl)
  else
    .ok (g, acc)
termination_by flops.size - idx

private theorem lowerFlopsArrAux_eq (g : Aig) (litMap : Array UInt32) (flops : Array ElabFlop)
    (idx : Nat) (acc : Array UInt32) :
    lowerFlopsArrAux g litMap flops idx acc =
      lowerFlopsAux g litMap acc (flops.toList.drop idx) := by
  unfold lowerFlopsArrAux
  split
  · next hlt =>
    have hdrop : flops.toList.drop idx = flops[idx] :: flops.toList.drop (idx + 1) := by
      have hi : idx < flops.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi]
      rfl
    rw [hdrop]
    unfold lowerFlopsAux
    cases lowerFlopNext g litMap flops[idx] with
    | error e => rfl
    | ok p1 => exact lowerFlopsArrAux_eq p1.1 litMap flops (idx + 1) (acc.push p1.2)
  · next hge =>
    have hdrop : flops.toList.drop idx = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
termination_by flops.size - idx

/-- Linear-time `O(numNets + I + L + |drivers|)` AIG lowering, proved equal to
`lowerElabToAig`. -/
def lowerElabToAigFast (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMapFast nl
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsArrAux g1 lm1 nl.flops 0 #[]
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

/-- Exact equality between linear-time `lowerElabToAigFast` and `lowerElabToAig`. -/
theorem lowerElabToAigFast_eq (nl : ElabNetlist) :
    lowerElabToAigFast nl = lowerElabToAig nl := by
  unfold lowerElabToAigFast lowerElabToAig
  rw [initLitMapFast_eq nl]
  simp only [lowerFlopsArrAux_eq, List.drop_zero]

/-! ## 6. Scan-Mux (`se = false`), `QN` Inversion, Dual Clear/Set & Lockup-Latch Soundness -/

/-- When a scan-mux driver `muxId := ite seExpr siExpr dExpr` feeds flop `f.dSig = .net muxId`
and scan-enable is tied off (`seExpr.eval env = false`), the flop's next state equals the
non-scan flop reading `dExpr` directly, completely independent of `siExpr` (and any upstream
scan chain or lockup latch). -/
theorem evalFlopNext_scanMux_se_off (clkActive : Bool) (nl : ElabNetlist)
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (muxId : NetId) (seExpr siExpr : CombNetExpr) (dSig : NetSig)
    (f : ElabFlop) (curQ : Bool)
    (hd : f.dSig = .net muxId)
    (hDrv :
      { outId := muxId
      , expr := .ite seExpr siExpr
          (match dSig with | .const b => .const b | .net id => .net id)
      } ∈ nl.drivers)
    (hSeOff : seExpr.eval (evalDrivers (initEnv nl inp st) nl.drivers) = false) :
    evalFlopNext clkActive (evalDrivers (initEnv nl inp st) nl.drivers) f curQ =
      evalFlopNext clkActive (evalDrivers (initEnv nl inp st) nl.drivers)
        { f with dSig := dSig } curQ := by
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  have hFix := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv
  have hMux : env muxId = dSig.eval env := by
    change env muxId = _ at hFix
    rw [hFix]
    simp only [CombNetExpr.eval, hSeOff, Bool.false_eq_true, ↓reduceIte]
    cases dSig <;> rfl
  have hDEq : f.dSig.eval env = dSig.eval env := by
    rw [hd]; exact hMux
  unfold evalFlopNext
  dsimp only [env] at hDEq
  simp only [hDEq]

/-- Under a topologically valid netlist, an inverted flop output driver `qnId := !qId` evaluates
to the exact Boolean negation `!(st j)` of flop `j`'s current state. -/
theorem evalDrivers_qn_not_q {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (j : Fin nl.flops.size) (qnId : NetId)
    (hDrv : { outId := qnId, expr := .not (.net nl.flops[j].qId) } ∈ nl.drivers) :
    evalDrivers (initEnv nl inp st) nl.drivers qnId = !(st j) := by
  have hFix := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv
  have hQ := initEnv_flop_qId hsrc inp st j
  dsimp only [CombNetExpr.eval] at hFix
  rw [hFix]
  exact congrArg (!·) hQ

/-- Under a topologically valid netlist, a transparent lockup-latch pass-through driver
`qId := dExpr` (and optional `qnId := !dExpr`) evaluates transparently to `dExpr.eval env`
(and `!(dExpr.eval env)`). -/
theorem evalDrivers_lockup_transparent {nl : ElabNetlist}
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (qId : NetId) (dExpr : CombNetExpr)
    (hDrv : { outId := qId, expr := dExpr } ∈ nl.drivers) :
    evalDrivers (initEnv nl inp st) nl.drivers qId =
      dExpr.eval (evalDrivers (initEnv nl inp st) nl.drivers) :=
  evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv

/-- Dual async clear + async preset precedence: when both are active, primary clear (`rst`)
takes priority over secondary preset (`preset`), and async preset overrides clock-gating. -/
theorem evalFlopNext_dual_async_clear_over_preset (clkActive : Bool) (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (rSig sSig : NetSig)
    (hRK : f.rst.kind = .async) (hRS : f.rst.sig? = some rSig)
    (hSK : f.rst.setKind = .async) (hSS : f.rst.setSig? = some sSig) :
    (rSig.eval env = f.rst.active → evalFlopNext clkActive env f curQ = f.rst.resetVal) ∧
    (rSig.eval env ≠ f.rst.active → sSig.eval env = f.rst.setActive →
      evalFlopNext clkActive env f curQ = f.rst.setVal) := by
  constructor
  · intro hr
    simp [evalFlopNext, hRK, hRS, hr]
  · intro hr hs
    have hne : (rSig.eval env == f.rst.active) = false := beq_false_of_ne hr
    simp [evalFlopNext, hRK, hRS, hSK, hSS, hne, hs]

/-- Dual sync clear + sync preset precedence: both fire only when `clkActive && effEn`, with
primary clear (`rst`) beating secondary preset (`preset`). -/
theorem evalFlopNext_dual_sync_clear_over_preset (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (rSig sSig : NetSig)
    (hRK : f.rst.kind = .sync) (hRS : f.rst.sig? = some rSig)
    (hSK : f.rst.setKind = .sync) (hSS : f.rst.setSig? = some sSig) :
    evalFlopNext false env f curQ = curQ ∧
    (f.enConds.all (ElabEnable.eval env) = true →
      (rSig.eval env = f.rst.active → evalFlopNext true env f curQ = f.rst.resetVal) ∧
      (rSig.eval env ≠ f.rst.active → sSig.eval env = f.rst.setActive →
        evalFlopNext true env f curQ = f.rst.setVal)) := by
  refine ⟨by simp [evalFlopNext, hRK, hSK], fun hen => ⟨?_, ?_⟩⟩
  · intro hr
    simp [evalFlopNext, hRK, hRS, hSK, hen, hr]
  · intro hr hs
    have hne : (rSig.eval env == f.rst.active) = false := beq_false_of_ne hr
    simp [evalFlopNext, hRK, hRS, hSK, hSS, hen, hne, hs]

/-! ## 7. Multi-Clock Domain Tick-Vector Semantics & Verified Lowering -/

/-- Canonical clock domain identified by `(rootClock, clkPol)`. -/
structure ClockDomain where
  rootClock : NetSig
  clkPol : ClockPolarity
  deriving DecidableEq, Repr, Inhabited

/-- Collect distinct `(rootClock, clkPol)` clock domains across all flops in first-seen order. -/
def ElabNetlist.clockDomains (nl : ElabNetlist) : Array ClockDomain :=
  nl.flops.foldl (fun acc f =>
    let dom : ClockDomain := { rootClock := f.rootClock, clkPol := f.clkPol }
    if acc.contains dom then acc else acc.push dom) #[]

/-- Look up the domain index of flop `f` inside `domains` (`domains.size` if absent). -/
def ElabNetlist.flopDomainIdx (domains : Array ClockDomain) (f : ElabFlop) : Nat :=
  let dom : ClockDomain := { rootClock := f.rootClock, clkPol := f.clkPol }
  match (List.finRange domains.size).find? (fun d => domains[d] == dom) with
  | some d => d.val
  | none => domains.size

/-- Multi-clock next-state evaluation parameterized by per-domain clock ticks
`clkTicks : Bits domains.size`. Each flop `j` ticks iff its `(rootClock, clkPol)` domain
is active in `clkTicks` (and its ICG/enable chain holds), while async resets fire regardless. -/
def evalNetlistNextDomains (nl : ElabNetlist) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Bits nl.flops.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun j =>
    let dIdx := ElabNetlist.flopDomainIdx domains nl.flops[j]
    let tick := if h : dIdx < domains.size then clkTicks ⟨dIdx, h⟩ else false
    evalFlopNext tick env nl.flops[j] (st j)

/-- Atom valuation for multi-clock AIG lowering:
- `1 .. nDomains`: clock-domain tick bits `clkTicks`
- `nDomains + 1 .. nDomains + I`: primary inputs `inp`
- `nDomains + I + 1 .. nDomains + I + L`: flop states `st`. -/
def encodeEnvDomains (nl : ElabNetlist) (nDomains : Nat) (clkTicks : Bits nDomains)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) : Nat → Bool :=
  fun n =>
    if n == 0 then false
    else if h0 : n - 1 < nDomains then clkTicks ⟨n - 1, h0⟩
    else if h1 : n - 1 - nDomains < nl.piIds.size then inp ⟨n - 1 - nDomains, h1⟩
    else if h2 : n - 1 - nDomains - nl.piIds.size < nl.flops.size then
      st ⟨n - 1 - nDomains - nl.piIds.size, h2⟩
    else false

/-- Initial `NetId → UInt32` literal map offset by `nDomains` clock-tick atoms. -/
def initLitMapDomains (nl : ElabNetlist) (nDomains : Nat) : Array UInt32 :=
  Array.ofFn (n := nl.numNets) fun id =>
    match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id.val) with
    | some i => UInt32.ofNat (2 * (nDomains + i.val + 1))
    | none =>
      match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id.val) with
      | some j => UInt32.ofNat (2 * (nDomains + nl.piIds.size + j.val + 1))
      | none => 0

/-- Lower one flip-flop lane parameterized by an explicit clock-tick AIG literal `clkLit`. -/
def lowerFlopNextWithClk (g : Aig) (litMap : Array UInt32) (clkLit : UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ← lowerEnableList g litMap f.enConds
  let (g1b, clkEnLit) ← emitAnd g1 clkLit effEnLit
  let rstActiveLit : UInt32 := sigActiveLit litMap f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := sigActiveLit litMap f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1b setActiveLit setValLit dLit
  let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
  let (g4, clkLitOut) ← emitIte g3 clkEnLit syncLit curLit
  let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit clkLitOut
  emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet

/-- Lower a list of flip-flops under multi-clock domain ticks `domains`. -/
def lowerFlopsDomainsAux (g : Aig) (litMap : Array UInt32) (domains : Array ClockDomain)
    (acc : Array UInt32) : List ElabFlop → Except String (Aig × Array UInt32)
  | [] => .ok (g, acc)
  | f :: fs => do
    let dIdx := ElabNetlist.flopDomainIdx domains f
    let clkLit : UInt32 :=
      if dIdx < domains.size then UInt32.ofNat (2 * (dIdx + 1)) else 0
    let (g1, nl) ← lowerFlopNextWithClk g litMap clkLit f
    lowerFlopsDomainsAux g1 litMap domains (acc.push nl) fs

/-- Lower an `ElabNetlist` with explicit per-domain clock-tick inputs `domains`. -/
def lowerElabToAigDomains (nl : ElabNetlist) (domains : Array ClockDomain) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (domains.size + nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := domains.size + nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMapDomains nl domains.size
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsDomainsAux g1 lm1 domains #[] nl.flops.toList
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

end

public section

/-- When there is a single clock domain `dom` matching every flop, `evalNetlistNextDomains`
reduces directly to `evalNetlistNext clkActive`! -/
theorem evalNetlistNextDomains_single_eq (nl : ElabNetlist) (dom : ClockDomain)
    (hAll : ∀ j : Fin nl.flops.size,
      nl.flops[j].rootClock = dom.rootClock ∧ nl.flops[j].clkPol = dom.clkPol)
    (clkActive : Bool) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    evalNetlistNextDomains nl #[dom] (fun _ => clkActive) inp st =
      evalNetlistNext clkActive nl inp st := by
  funext j
  rcases dom with ⟨rc, cp⟩
  obtain ⟨hrc, hpol⟩ := hAll j
  have hIdx : ElabNetlist.flopDomainIdx #[⟨rc, cp⟩] nl.flops[j] = 0 := by
    unfold ElabNetlist.flopDomainIdx
    dsimp only at hrc hpol
    rw [hrc, hpol]
    simp [List.finRange]
  simp only [evalNetlistNextDomains, evalNetlistNext, hIdx]
  simp

private theorem initLitMapDomains_matches (nl : ElabNetlist) (nDomains : Nat)
    (clkTicks : Bits nDomains) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (hb : 2 * (nDomains + nl.piIds.size + nl.flops.size + 1) < 4294967296) :
    let g0 : Aig := { A := nDomains + nl.piIds.size + nl.flops.size, nodes := #[] }
    LitMapMatches g0 (initLitMapDomains nl nDomains) nl.numNets (initEnv nl inp st)
      (encodeEnvDomains nl nDomains clkTicks inp st) := by
  intro g0
  refine ⟨fun i hi => by simp [g0] at hi, by simp [initLitMapDomains], fun id hid => ?_⟩
  unfold initLitMapDomains initEnv
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by simp; exact hid)]
  simp only [Option.getD_some, Array.getElem_ofFn]
  cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i =>
    have hbd : 2 * (nDomains + i.val + 1) < 4294967296 := by have := i.isLt; omega
    have ha := evalLit_atom_u32 g0 (encodeEnvDomains nl nDomains clkTicks inp st)
      (k := nDomains + i.val + 1) (by omega) (by simp [g0]; omega) hbd
    refine ⟨by rw [ha.1]; simp [g0]; omega, ?_⟩
    rw [ha.2]
    have hNotD : ¬ (nDomains + i.val < nDomains) := by omega
    have hSub : nDomains + i.val - nDomains = i.val := by omega
    simp [encodeEnvDomains, hNotD, hSub, i.isLt]
  | none =>
    cases hfl : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j =>
      have hbd : 2 * (nDomains + nl.piIds.size + j.val + 1) < 4294967296 := by
        have := j.isLt; omega
      have ha := evalLit_atom_u32 g0 (encodeEnvDomains nl nDomains clkTicks inp st)
        (k := nDomains + nl.piIds.size + j.val + 1) (by omega) (by simp [g0]; omega) hbd
      refine ⟨by rw [ha.1]; simp [g0], ?_⟩
      rw [ha.2]
      have hNotD : ¬ (nDomains + nl.piIds.size + j.val < nDomains) := by omega
      have hNotP : ¬ (nDomains + nl.piIds.size + j.val - nDomains < nl.piIds.size) := by omega
      have hSub : nDomains + nl.piIds.size + j.val - nDomains - nl.piIds.size = j.val := by omega
      simp [encodeEnvDomains, hNotD, hNotP, hSub, j.isLt]
    | none => simp [g0]

private theorem lowerFlopNextWithClk_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {clkLit : UInt32} {clkActive : Bool}
    {f : ElabFlop} {curQ : Bool} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hClkLt : (clkLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hClkVal : g.evalLit ρ clkLit = clkActive)
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets)
    (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : lowerFlopNextWithClk g lm clkLit f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNext clkActive env f curQ := by
  unfold lowerFlopNextWithClk at h
  have hsQ := litMap_getD_spec hm hcur
  have hsD := lowerNetSig_spec hm f.dSig hd
  have hsR0 := lowerSigActive_spec hm f.rst.sig? f.rst.active
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  have hsS0 := lowerSigActive_spec hm f.rst.setSig? f.rst.setActive
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  cases hEn : lowerEnableList g lm f.enConds with
  | error err => simp [hEn, bind, Except.bind] at h
  | ok p1 =>
    simp only [hEn, bind, Except.bind] at h
    have hsEn := lowerEnableList_spec hm hen hEn
    have hClk1 := lit_lt_ext hsEn.1 hClkLt
    cases hAnd : emitAnd p1.1 clkLit p1.2 with
    | error err => simp [hAnd] at h
    | ok p1b =>
      simp only [hAnd] at h
      have hsAnd := emitAnd_spec hsEn.2.1 hClk1 hsEn.2.2.1 hAnd
      have h01b : g ≤ p1b.1 := Aig.extends_trans hsEn.1 hsAnd.1
      have hClkEnVal : p1b.1.evalLit ρ p1b.2 =
          (clkActive && f.enConds.all (ElabEnable.eval env)) := by
        rw [hsAnd.2.2.2 ρ, Aig.evalLit_extend_node hsEn.1 hClkLt, hClkVal, hsEn.2.2.2]
      have hQ1 := lit_lt_ext h01b hsQ.1; have hD1 := lit_lt_ext h01b hsD.1
      have hR1 := lit_lt_ext h01b hsR0.1; have hS1 := lit_lt_ext h01b hsS0.1
      have hRV1 : ((if f.rst.resetVal then (1 : UInt32) else 0) >>> 1).toNat <
          p1b.1.A + 1 + p1b.1.nodes.size := by
        cases f.rst.resetVal <;> simp <;> omega
      have hSV1 : ((if f.rst.setVal then (1 : UInt32) else 0) >>> 1).toNat <
          p1b.1.A + 1 + p1b.1.nodes.size := by
        cases f.rst.setVal <;> simp <;> omega
      have hQval1 : p1b.1.evalLit ρ (lm.getD f.qId 0) = curQ := by
        rw [Aig.evalLit_extend_node h01b hsQ.1, hsQ.2, hqEq]
      have hDval1 : p1b.1.evalLit ρ (lowerNetSig lm f.dSig) = f.dSig.eval env := by
        rw [Aig.evalLit_extend_node h01b hsD.1, hsD.2]
      have hRval1 : p1b.1.evalLit ρ (sigActiveLit lm f.rst.sig? f.rst.active) =
          evalOptActive env f.rst.sig? f.rst.active := by
        rw [Aig.evalLit_extend_node h01b hsR0.1]; exact hsR0.2
      have hSval1 : p1b.1.evalLit ρ (sigActiveLit lm f.rst.setSig? f.rst.setActive) =
          evalOptActive env f.rst.setSig? f.rst.setActive := by
        rw [Aig.evalLit_extend_node h01b hsS0.1]; exact hsS0.2
      have hRVval1 : p1b.1.evalLit ρ (if f.rst.resetVal then 1 else 0) = f.rst.resetVal := by
        cases f.rst.resetVal <;> simp
      have hSVval1 : p1b.1.evalLit ρ (if f.rst.setVal then 1 else 0) = f.rst.setVal := by
        cases f.rst.setVal <;> simp
      cases h2 : emitOptOverride f.rst.setKind .sync p1b.1
          (sigActiveLit lm f.rst.setSig? f.rst.setActive) (if f.rst.setVal then 1 else 0)
          (lowerNetSig lm f.dSig) with
      | error err => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        have hs2 := lowerOptOverride_spec hsAnd.2.1 hS1 hSV1 hD1 hSval1 hSVval1 hDval1 h2
        cases h3 : emitOptOverride f.rst.kind .sync p2.1
            (sigActiveLit lm f.rst.sig? f.rst.active) (if f.rst.resetVal then 1 else 0) p2.2 with
        | error err => simp [h3] at h
        | ok p3 =>
          simp only [h3] at h
          have hs3 := lowerOptOverride_spec hs2.2.1 (lit_lt_ext hs2.1 hR1) (lit_lt_ext hs2.1 hRV1)
            hs2.2.2.1 ((Aig.evalLit_extend_node hs2.1 hR1).trans hRval1)
            ((Aig.evalLit_extend_node hs2.1 hRV1).trans hRVval1) hs2.2.2.2 h3
          have h13 : p1b.1 ≤ p3.1 := Aig.extends_trans hs2.1 hs3.1
          cases h4 : emitIte p3.1 p1b.2 p3.2 (lm.getD f.qId 0) with
          | error err => rw [h4] at h; cases h
          | ok p4 =>
            rw [h4] at h; dsimp only at h
            have hs4 := emitIte_spec hs3.2.1 (lit_lt_ext h13 hsAnd.2.2.1)
              hs3.2.2.1 (lit_lt_ext h13 hQ1) h4
            have h14 : p1b.1 ≤ p4.1 := Aig.extends_trans h13 hs4.1
            have hClkVal4 : p4.1.evalLit ρ p4.2 =
                (if clkActive && f.enConds.all (ElabEnable.eval env) then
                  p3.1.evalLit ρ p3.2 else curQ) := by
              rw [hs4.2.2.2 ρ, Aig.evalLit_extend_node h13 hsAnd.2.2.1, hClkEnVal,
                Aig.evalLit_extend_node h13 hQ1, hQval1]
            cases h5 : emitOptOverride f.rst.setKind .async p4.1
                (sigActiveLit lm f.rst.setSig? f.rst.setActive)
                (if f.rst.setVal then 1 else 0) p4.2 with
            | error err => simp [h5] at h
            | ok p5 =>
              simp only [h5] at h
              have hs5 := lowerOptOverride_spec hs4.2.1 (lit_lt_ext h14 hS1) (lit_lt_ext h14 hSV1)
                hs4.2.2.1 ((Aig.evalLit_extend_node h14 hS1).trans hSval1)
                ((Aig.evalLit_extend_node h14 hSV1).trans hSVval1) hClkVal4 h5
              have h15 : p1b.1 ≤ p5.1 := Aig.extends_trans h14 hs5.1
              have hs6 := lowerOptOverride_spec hs5.2.1 (lit_lt_ext h15 hR1) (lit_lt_ext h15 hRV1)
                hs5.2.2.1 ((Aig.evalLit_extend_node h15 hR1).trans hRval1)
                ((Aig.evalLit_extend_node h15 hRV1).trans hRVval1) hs5.2.2.2 h
              refine ⟨Aig.extends_trans h01b (Aig.extends_trans h15 hs6.1),
                hs6.2.1, hs6.2.2.1, ?_⟩
              rw [hs6.2.2.2, hs3.2.2.2]
              unfold evalFlopNext evalOptActive
              cases f.rst.kind <;> cases f.rst.setKind <;> simp

private theorem lowerFlopsDomainsAux_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {domains : Array ClockDomain}
    {clkTicks : Bits domains.size} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hm : LitMapMatches g lm numNets env ρ)
    (hDomBound : domains.size ≤ g.A ∧ 2 * (domains.size + 1) < 4294967296)
    (hDomEnv : ∀ d : Fin domains.size, ρ (d.val + 1) = clkTicks d)
    (hacc : ∀ k : Nat, k < acc.size → ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hfs : ∀ f ∈ fs,
      f.qId < numNets ∧
      (∀ id ∈ f.dSig.deps, id < numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets) ∧
      (∀ id ∈ f.rst.deps, id < numNets))
    (h : lowerFlopsDomainsAux g lm domains acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) =
          let dIdx := ElabNetlist.flopDomainIdx domains fs[k]
          let tick := if hd : dIdx < domains.size then clkTicks ⟨dIdx, hd⟩ else false
          evalFlopNext tick env fs[k] (env fs[k].qId)) := by
  induction fs generalizing g acc with
  | nil =>
    simp [lowerFlopsDomainsAux] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hm.1, by simp, fun _ _ => ⟨rfl, rfl⟩, fun _ hk => by simp at hk⟩
  | cons f fs ih =>
    unfold lowerFlopsDomainsAux at h
    let dIdx := ElabNetlist.flopDomainIdx domains f
    let tick : Bool := if hd : dIdx < domains.size then clkTicks ⟨dIdx, hd⟩ else false
    let clkLit : UInt32 := if dIdx < domains.size then UInt32.ofNat (2 * (dIdx + 1)) else 0
    have hClkSpec : (clkLit >>> 1).toNat < g.A + 1 + g.nodes.size ∧ g.evalLit ρ clkLit = tick := by
      dsimp only [clkLit, tick]
      by_cases hd : dIdx < domains.size
      · simp only [hd, ↓reduceIte, ↓reduceDIte]
        have ha := evalLit_atom_u32 g ρ (k := dIdx + 1) (by omega) (by omega) (by omega)
        refine ⟨by rw [ha.1]; omega, ?_⟩
        rw [ha.2, hDomEnv ⟨dIdx, hd⟩]
      · simp only [hd, ↓reduceIte, ↓reduceDIte]
        exact ⟨by simp; omega, by simp⟩
    have hfn_bind : (lowerFlopNextWithClk g lm clkLit f >>= fun p1 =>
        lowerFlopsDomainsAux p1.1 lm domains (acc.push p1.2) fs) = .ok (g', acc') := h
    cases h1 : lowerFlopNextWithClk g lm clkLit f with
    | error err => rw [h1] at hfn_bind; cases hfn_bind
    | ok p1 =>
      rw [h1] at hfn_bind
      have h : lowerFlopsDomainsAux p1.1 lm domains (acc.push p1.2) fs = .ok (g', acc') := hfn_bind
      have hfB := hfs f List.mem_cons_self
      have hfn := lowerFlopNextWithClk_spec hm hClkSpec.1 hClkSpec.2 hfB.1 rfl
        hfB.2.1 hfB.2.2.1 hfB.2.2.2 h1
      have hm1 := litMapMatches_extend hfn.1 hfn.2.1 hm
      have hDomBound1 : domains.size ≤ p1.1.A ∧ 2 * (domains.size + 1) < 4294967296 :=
        ⟨by rw [← hfn.1.1]; exact hDomBound.1, hDomBound.2⟩
      have hacc1 : ∀ k : Nat, k < (acc.push p1.2).size →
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
          have := hacc k hlt; have := hfn.1.1; have := hfn.1.2.1; omega
        · have heq : k = acc.size := by omega
          subst heq
          have hPushAt : (acc.push p1.2).getD acc.size 0 = p1.2 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp),
              Option.getD_some, Array.getElem_push_eq]
          rw [hPushAt]; exact hfn.2.2.1
      have htail := ih hm1 hDomBound1 hacc1 (fun f' hf' => hfs f' (List.mem_cons_of_mem f hf')) h
      refine ⟨Aig.extends_trans hfn.1 htail.1, htail.2.1, by simp [htail.2.2.1]; omega, ?_, ?_⟩
      · intro k hk
        have ht := htail.2.2.2.1 k (by simp; omega)
        have hPushGet : (acc.push p1.2).getD k 0 = acc.getD k 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp; omega),
            Array.getElem?_eq_getElem hk, Option.getD_some, Option.getD_some,
            Array.getElem_push_lt hk]
        rw [hPushGet] at ht
        exact ⟨ht.1, Aig.evalLit_extend_node (Aig.extends_trans hfn.1 htail.1) (hacc k hk)⟩
      · intro k hk
        cases k with
        | zero =>
          have ht := htail.2.2.2.1 acc.size (by simp)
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

/-- **Soundness of multi-clock domain AIG lowering (`<= std3`):**
whenever `checkElabWf nl = true` and `lowerElabToAigDomains nl domains = .ok (g, nL, oL)`,
the resulting `Aig` is well-formed and agrees bit-for-bit with `evalNetlistNextDomains` and
`evalNetlistOut` for all tick vectors `clkTicks`, primary inputs `inp`, and flop states `st`. -/
theorem lowerElabToAigDomains_sound {nl : ElabNetlist} {domains : Array ClockDomain}
    {g : Aig} {nextLits outLits : Array UInt32}
    (hwf : checkElabWf nl = true)
    (h : lowerElabToAigDomains nl domains = .ok (g, nextLits, outLits)) :
    g.Wf ∧
    (∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
        (i : Fin nl.flops.size),
      g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (nextLits.getD i.val 0) =
        evalNetlistNextDomains nl domains clkTicks inp st i) ∧
    (∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
        (j : Fin nl.poSigs.size),
      g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  have ⟨_, hPo, hFl, hDrv, hSrc, _⟩ := checkElabWf_parts hwf
  unfold lowerElabToAigDomains at h
  split at h
  · simp [bind, Except.bind] at h
  · next hCap =>
    have hCap' : 2 * (domains.size + nl.piIds.size + nl.flops.size + 1) < 4294967296 := by
      simpa using hCap
    cases hD : lowerDrivers
        ({ A := domains.size + nl.piIds.size + nl.flops.size, nodes := #[] } : Aig)
        (initLitMapDomains nl domains.size) nl.drivers with
    | error err => simp [hD, bind, Except.bind] at h
    | ok pD =>
      simp only [hD, bind, Except.bind] at h
      cases hF : lowerFlopsDomainsAux pD.1 pD.2 domains #[] nl.flops.toList with
      | error err => simp [hF] at h
      | ok pF =>
        simp only [hF, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hStep : ∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size)
            (st : Bits nl.flops.size),
            pF.1.Wf ∧
            (∀ i : Fin nl.flops.size,
              pF.1.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (pF.2.getD i.val 0) =
                evalNetlistNextDomains nl domains clkTicks inp st i) ∧
            (∀ j : Fin nl.poSigs.size,
              pF.1.evalLit (encodeEnvDomains nl domains.size clkTicks inp st)
                ((nl.poSigs.map (lowerNetSig pD.2)).getD j.val 0) =
                evalNetlistOut nl inp st j) := by
          intro clkTicks inp st
          have hm0 := initLitMapDomains_matches nl domains.size clkTicks inp st hCap'
          have hDs := lowerDrivers_spec hm0 hDrv hD
          have hDomB : domains.size ≤ pD.1.A ∧ 2 * (domains.size + 1) < 4294967296 :=
            ⟨by rw [← hDs.1.1]; simp; omega, by omega⟩
          have hDomE : ∀ d : Fin domains.size,
              encodeEnvDomains nl domains.size clkTicks inp st (d.val + 1) = clkTicks d := by
            intro d; simp [encodeEnvDomains, d.isLt]
          have hFs := lowerFlopsDomainsAux_spec hDs.2 hDomB hDomE
            (fun _ hk => by simp at hk) hFl hF
          refine ⟨hFs.2.1, fun i => ?_, fun j => ?_⟩
          · have hiL : i.val < nl.flops.toList.length := by simp
            have hEv := (hFs.2.2.2.2 i.val hiL).2
            simp only [Array.size_empty, Nat.zero_add] at hEv
            have hGetFl : nl.flops.toList[i.val]'hiL = nl.flops[i] := rfl
            rw [hGetFl, initEnv_flop_qId hSrc inp st i] at hEv
            exact hEv
          · have hPoMem : nl.poSigs[j] ∈ nl.poSigs.toList := by
              exact Array.getElem_mem_toList j.isLt
            have hPoS := lowerNetSig_spec hDs.2 nl.poSigs[j] (hPo nl.poSigs[j] hPoMem)
            have hGet : (nl.poSigs.map (lowerNetSig pD.2)).getD j.val 0 =
                lowerNetSig pD.2 nl.poSigs[j] := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [j.isLt]),
                Option.getD_some, Array.getElem_map]
              rfl
            rw [hGet, Aig.evalLit_extend_node hFs.1 hPoS.1, hPoS.2]
            rfl
        exact ⟨(hStep (Bits.zero _) (Bits.zero _) (Bits.zero _)).1,
          fun ct inp st i => (hStep ct inp st).2.1 i,
          fun ct inp st j => (hStep ct inp st).2.2 j⟩

end

end LeanQbe.T.Examples.Cec.Netlist
