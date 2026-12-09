/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs

/-!
# Alur–Henzinger Reactive-Modules Round Semantics for Gate-Level Netlists
(`LeanQbe.T.Examples.Cec.Netlist.ReactiveSemantics`)

Textbook relational **Reactive-Modules** round semantics directly over `ElabNetlist` (both
single-clock and multi-clock domain) and raw `NetlistModule + CellLib`, bridging directly to
`AigLowerCore`, `AigLower`, `Lower`, and `ClockTraceProofs` (`<= std3`, `0` `sorry`, `0` warnings):

1. **Order-Independent Reactive Rounds (`ElabReactiveRound`, `ElabDomainReactiveRound`):**
   A valuation `env : NetId → Bool`, next-state `st'`, and output observation `out` form a valid
   round iff external inputs (`pi_eq`), flop `Q` state reads (`state_eq`), all combinational
   `await` equations (`∀ d ∈ nl.drivers, env d.outId = d.expr.eval env`, independent of driver
   execution order), output observations (`out_eq`), and flop `update` atoms (`next_eq`) all hold
   simultaneously.
2. **Existence & Determinism (`elabReactiveRound_exists`, `elabReactiveRound_unique`,
   `elabReactiveRound_unique_allDriven`, and multi-clock `elabDomainReactiveRound_*`):**
   Every well-formed `ElabNetlist` admits a round, and when `checkAllNetsDriven nl = true` (as
   enforced by `elaborateModule` and `elaborateModuleMultiClock`), the round is **unique** on all
   in-bounds nets `< nl.numNets`, all outputs `out`, and all next states `st'` — proving that
   `ElabNetlist` is a deterministic, order-independent Reactive Module.
3. **AIG-Lowering Reactive Soundness (`lowerElabToAig_reactive_sound`,
   `lowerNetlist_reactive_sound`, `lowerElabToAigDomains_reactive_sound`,
   `lowerNetlistDomains_reactive_sound`):**
   Composes with `lowerElabToAig_sound` / `lowerNetlist_sound` / `lowerNetlistDomains_sound` so
   the lowered AIG agrees bit-for-bit with **every** (the unique) Reactive-Module round.
4. **Raw Gate-Level Reactive Round (`RawNetlistReactiveRound`):**
   Direct relational round semantics on raw `NetlistModule + CellLib`, enforcing `AssignStmt`
   wire equalities, combinational `CombExpr.eval`, and DFF lane updates via `ClockNetActive` and
   `ResetNetActive` (`ClockTraceProofs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Reactive-Modules Round Semantics for `ElabNetlist` -/

@[expose] public section

/-- A net `id` has an explicit source in `nl`: a primary input, a flop `Q` output, or a
combinational driver output. -/
def ElabNetlist.isDrivenNet (nl : ElabNetlist) (id : NetId) : Prop :=
  (∃ i : Fin nl.piIds.size, nl.piIds[i] = id) ∨
  (∃ j : Fin nl.flops.size, nl.flops[j].qId = id) ∨
  (∃ d ∈ nl.drivers, d.outId = id)

/-- Effective clock-tick bit of flop `f` under multi-clock domain vector `clkTicks`. -/
def ElabNetlist.domainTick (domains : Array ClockDomain) (clkTicks : Bits domains.size)
    (f : ElabFlop) : Bool :=
  let dIdx := ElabNetlist.flopDomainIdx domains f
  if h : dIdx < domains.size then clkTicks ⟨dIdx, h⟩ else false

/-- **Single-Clock Reactive-Module Round (`ElabReactiveRound`):**
`(env, st', out)` is a valid synchronous Reactive-Module round of `nl` under `(clkActive, inp, st)`
iff external input atoms, state-read atoms, order-independent combinational `await` equations,
output observations, and flop `update` atoms all hold simultaneously. -/
structure ElabReactiveRound (nl : ElabNetlist) (clkActive : Bool)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (env : NetId → Bool) (st' : Bits nl.flops.size) (out : Bits nl.poSigs.size) : Prop where
  pi_eq    : ∀ i : Fin nl.piIds.size, env nl.piIds[i] = inp i
  state_eq : ∀ j : Fin nl.flops.size, env nl.flops[j].qId = st j
  comb_eq  : ∀ d ∈ nl.drivers, env d.outId = d.expr.eval env
  out_eq   : ∀ k : Fin nl.poSigs.size, out k = nl.poSigs[k].eval env
  next_eq  : ∀ j : Fin nl.flops.size, st' j = evalFlopNext clkActive env nl.flops[j] (st j)

/-- **Multi-Clock Reactive-Module Round (`ElabDomainReactiveRound`):**
Identical to `ElabReactiveRound`, except each flop `j` uses its own `(rootClock, clkPol)` domain's
tick bit `ElabNetlist.domainTick domains clkTicks nl.flops[j]`. -/
structure ElabDomainReactiveRound (nl : ElabNetlist) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (env : NetId → Bool) (st' : Bits nl.flops.size) (out : Bits nl.poSigs.size) : Prop where
  pi_eq    : ∀ i : Fin nl.piIds.size, env nl.piIds[i] = inp i
  state_eq : ∀ j : Fin nl.flops.size, env nl.flops[j].qId = st j
  comb_eq  : ∀ d ∈ nl.drivers, env d.outId = d.expr.eval env
  out_eq   : ∀ k : Fin nl.poSigs.size, out k = nl.poSigs[k].eval env
  next_eq  : ∀ j : Fin nl.flops.size,
    st' j = evalFlopNext (ElabNetlist.domainTick domains clkTicks nl.flops[j])
              env nl.flops[j] (st j)

end

/-! ## 2. Existence, Topological Uniqueness & Determinism (`<= std3`) -/

public section

private theorem initEnv_piId {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (i : Fin nl.piIds.size) :
    evalDrivers (initEnv nl inp st) nl.drivers nl.piIds[i] = inp i := by
  unfold checkSourcesWf at hsrc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc
  rcases hsrc with ⟨⟨⟨hpiNodup, _⟩, _⟩, hdrvDisj⟩
  have hpiMem : nl.piIds[i] ∈ nl.piIds.toList := Array.getElem_mem_toList i.isLt
  have hNotDrv : !(nl.drivers.any (fun d => d.outId == nl.piIds[i])) = true := by
    rw [Bool.not_eq_true']
    simp only [decide_eq_false_iff_not, List.any_eq_true, not_exists, not_and]
    intro d hd heq
    have hd' := List.all_eq_true.mp hdrvDisj d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd'
    have hcont : nl.piIds.toList.contains d.outId = true :=
      List.contains_iff_mem.mpr (beq_iff_eq.mp heq ▸ hpiMem)
    simp_all
  rw [evalDrivers_preserves (initEnv nl inp st) nl.drivers nl.piIds[i] hNotDrv]
  dsimp only [initEnv]
  cases hFind : (List.finRange nl.piIds.size).find? (fun i' => nl.piIds[i'] == nl.piIds[i]) with
  | none =>
    have hFalse := List.find?_eq_none.mp hFind i (List.mem_finRange i)
    simp at hFalse
  | some i' =>
    have hEq : nl.piIds[i'] = nl.piIds[i] := beq_iff_eq.mp (by simpa using List.find?_some hFind)
    have hList : nl.piIds.toList[i'.val]'(by simp) = nl.piIds.toList[i.val]'(by simp) := by
      simpa using hEq
    have : i' = i := by
      have hPair := List.pairwise_iff_getElem.mp hpiNodup
      rcases Nat.lt_trichotomy i'.val i.val with hlt | heq | hgt
      · exact False.elim (hPair i'.val i.val (by simp) (by simp) hlt hList)
      · exact Fin.ext heq
      · exact False.elim (hPair i.val i'.val (by simp) (by simp) hgt hList.symm)
    subst this
    rfl

private theorem netSig_eval_congr {env₁ env₂ : NetId → Bool} (s : NetSig)
    (h : ∀ id ∈ s.deps, env₁ id = env₂ id) : s.eval env₁ = s.eval env₂ := by
  cases s with
  | const b => rfl
  | net id => exact h id (by simp [NetSig.deps])

private theorem combNetExpr_eval_congr {env₁ env₂ : NetId → Bool} (e : CombNetExpr)
    (h : ∀ id ∈ e.deps, env₁ id = env₂ id) : e.eval env₁ = e.eval env₂ := by
  induction e with
  | const _ => rfl
  | net id => exact h id (by simp [CombNetExpr.deps])
  | not a ih =>
    change (!a.eval env₁) = (!a.eval env₂)
    rw [ih (fun id hid => h id (by simpa [CombNetExpr.deps] using hid))]
  | and a b iha ihb =>
    change (a.eval env₁ && b.eval env₁) = (a.eval env₂ && b.eval env₂)
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | or a b iha ihb =>
    change (a.eval env₁ || b.eval env₁) = (a.eval env₂ || b.eval env₂)
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | xor a b iha ihb =>
    change (a.eval env₁ ^^ b.eval env₁) = (a.eval env₂ ^^ b.eval env₂)
    rw [iha (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihb (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]
  | ite c t f ihc iht ihf =>
    change (if c.eval env₁ then t.eval env₁ else f.eval env₁) =
           (if c.eval env₂ then t.eval env₂ else f.eval env₂)
    rw [ihc (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        iht (fun id hid => h id (by simp [CombNetExpr.deps, hid])),
        ihf (fun id hid => h id (by simp [CombNetExpr.deps, hid]))]

private theorem elabEnable_eval_congr {env₁ env₂ : NetId → Bool} (e : ElabEnable)
    (h : ∀ id ∈ e.deps, env₁ id = env₂ id) : e.eval env₁ = e.eval env₂ := by
  unfold ElabEnable.eval
  have hEn : e.enSig.eval env₁ = e.enSig.eval env₂ :=
    netSig_eval_congr e.enSig (fun id hid => h id (by simp [ElabEnable.deps, hid]))
  cases hte : e.teSig? with
  | none => simp only [hEn]
  | some ts =>
    have hTe : ts.eval env₁ = ts.eval env₂ :=
      netSig_eval_congr ts (fun id hid => h id (by simp [ElabEnable.deps, hte, hid]))
    simp only [hEn, hTe]

private theorem evalFlopNext_congr (clkActive : Bool) {env₁ env₂ : NetId → Bool} (f : ElabFlop)
    (curQ : Bool)
    (hd : ∀ id ∈ f.dSig.deps, env₁ id = env₂ id)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, env₁ id = env₂ id)
    (hrst : ∀ id ∈ f.rst.deps, env₁ id = env₂ id) :
    evalFlopNext clkActive env₁ f curQ = evalFlopNext clkActive env₂ f curQ := by
  unfold evalFlopNext
  have hD : f.dSig.eval env₁ = f.dSig.eval env₂ := netSig_eval_congr f.dSig hd
  have hEn : f.enConds.all (ElabEnable.eval env₁) = f.enConds.all (ElabEnable.eval env₂) := by
    have hAux : ∀ (es : List ElabEnable),
        (∀ e ∈ es, ∀ id ∈ e.deps, env₁ id = env₂ id) →
        es.all (ElabEnable.eval env₁) = es.all (ElabEnable.eval env₂) := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e tl ih =>
        simp only [List.all_cons]
        rw [elabEnable_eval_congr e (hes e List.mem_cons_self),
            ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))]
    exact hAux f.enConds hen
  cases hs : f.rst.sig? with
  | none =>
    cases hss : f.rst.setSig? with
    | none => simp only [hD, hEn]
    | some ss =>
      have hS : ss.eval env₁ = ss.eval env₂ :=
        netSig_eval_congr ss (fun id hid => hrst id (by simp [ElabReset.deps, hss, hid]))
      simp only [hD, hEn, hS]
  | some rs =>
    have hR : rs.eval env₁ = rs.eval env₂ :=
      netSig_eval_congr rs (fun id hid => hrst id (by simp [ElabReset.deps, hs, hid]))
    cases hss : f.rst.setSig? with
    | none => simp only [hD, hEn, hR]
    | some ss =>
      have hS : ss.eval env₁ = ss.eval env₂ :=
        netSig_eval_congr ss (fun id hid => hrst id (by simp [ElabReset.deps, hss, hid]))
      simp only [hD, hEn, hR, hS]

/-- **Existence of Single-Clock Reactive Round (`<= std3`):**
For any well-formed `ElabNetlist`, `(evalDrivers (initEnv nl inp st) nl.drivers,
evalNetlistNext clkActive nl inp st, evalNetlistOut nl inp st)` satisfies `ElabReactiveRound`. -/
theorem elabReactiveRound_exists {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (clkActive : Bool) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    ElabReactiveRound nl clkActive inp st
      (evalDrivers (initEnv nl inp st) nl.drivers)
      (evalNetlistNext clkActive nl inp st)
      (evalNetlistOut nl inp st) := by
  have hParts := checkElabWf_parts hwf
  exact
    { pi_eq    := initEnv_piId hParts.2.2.2.2.1 inp st
    , state_eq := initEnv_flop_qId hParts.2.2.2.2.1 inp st
    , comb_eq  := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers hParts.2.2.2.2.2
    , out_eq   := fun _ => rfl
    , next_eq  := fun _ => rfl }

/-- **Existence of Multi-Clock Domain Reactive Round (`<= std3`):**
For any well-formed `ElabNetlist`, `evalDrivers` + `evalNetlistNextDomains` + `evalNetlistOut`
satisfies `ElabDomainReactiveRound`. -/
theorem elabDomainReactiveRound_exists {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (domains : Array ClockDomain) (clkTicks : Bits domains.size)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    ElabDomainReactiveRound nl domains clkTicks inp st
      (evalDrivers (initEnv nl inp st) nl.drivers)
      (evalNetlistNextDomains nl domains clkTicks inp st)
      (evalNetlistOut nl inp st) := by
  have hParts := checkElabWf_parts hwf
  exact
    { pi_eq    := initEnv_piId hParts.2.2.2.2.1 inp st
    , state_eq := initEnv_flop_qId hParts.2.2.2.2.1 inp st
    , comb_eq  := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers hParts.2.2.2.2.2
    , out_eq   := fun _ => rfl
    , next_eq  := fun _ => rfl }

/-- **Topological Fixpoint Uniqueness (`<= std3`):**
Any two net valuations satisfying a topologically ordered list of combinational driver equations
and agreeing on all non-driver nets within a predicate `P` (closed under driver dependencies) agree
on every net satisfying `P`. -/
theorem drivers_fixpoint_unique {P : NetId → Prop} {env₁ env₂ : NetId → Bool}
    (ds : List CombNetDriver) (htopo : isTopoDrivers ds = true)
    (hClosed : ∀ d ∈ ds, ∀ dep ∈ d.expr.deps, P dep)
    (hFix₁ : ∀ d ∈ ds, env₁ d.outId = d.expr.eval env₁)
    (hFix₂ : ∀ d ∈ ds, env₂ d.outId = d.expr.eval env₂)
    (hBase : ∀ id, P id → (∀ d ∈ ds, d.outId ≠ id) → env₁ id = env₂ id) :
    ∀ id, P id → env₁ id = env₂ id := by
  induction ds with
  | nil =>
    intro id hP
    exact hBase id hP (fun _ hd => by cases hd)
  | cons d0 ds ih =>
    change ((!(ds.any fun d' => d'.outId == d0.outId) &&
      d0.expr.deps.all fun dep => dep != d0.outId && !(ds.any fun d' => d'.outId == dep)) &&
      isTopoDrivers ds) = true at htopo
    rw [Bool.and_eq_true, Bool.and_eq_true] at htopo
    rcases htopo with ⟨⟨_, hDeps⟩, hTail⟩
    have hD0Eq : env₁ d0.outId = env₂ d0.outId := by
      rw [hFix₁ d0 List.mem_cons_self, hFix₂ d0 List.mem_cons_self]
      apply combNetExpr_eval_congr
      intro dep hdep
      have hDepB := List.all_eq_true.mp hDeps dep hdep
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hDepB
      apply hBase dep (hClosed d0 List.mem_cons_self dep hdep)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact Ne.symm hDepB.1
      · intro heq
        have hT : ds.any (fun d' => d'.outId == dep) = true :=
          List.any_eq_true.mpr ⟨d, hmem, beq_iff_eq.mpr heq⟩
        rw [hDepB.2] at hT
        cases hT
    apply ih hTail (fun d hd => hClosed d (List.mem_cons_of_mem d0 hd))
      (fun d hd => hFix₁ d (List.mem_cons_of_mem d0 hd))
      (fun d hd => hFix₂ d (List.mem_cons_of_mem d0 hd))
    intro id hP hNotTail
    by_cases hId0 : id = d0.outId
    · rw [hId0]; exact hD0Eq
    · apply hBase id hP
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact Ne.symm hId0
      · exact hNotTail d hmem

/-- **Uniqueness of Single-Clock Reactive Round (`<= std3`):**
Any two Reactive-Module rounds of a well-formed `ElabNetlist` that agree on undriven nets are
identical on every net, every next flop state, and every primary output. -/
theorem elabReactiveRound_unique {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {clkActive : Bool} {inp : Bits nl.piIds.size} {st : Bits nl.flops.size}
    {env₁ env₂ : NetId → Bool} {st₁' st₂' : Bits nl.flops.size} {out₁ out₂ : Bits nl.poSigs.size}
    (h1 : ElabReactiveRound nl clkActive inp st env₁ st₁' out₁)
    (h2 : ElabReactiveRound nl clkActive inp st env₂ st₂' out₂)
    (hUndriven : ∀ id, ¬ nl.isDrivenNet id → env₁ id = env₂ id) :
    env₁ = env₂ ∧ st₁' = st₂' ∧ out₁ = out₂ := by
  have hParts := checkElabWf_parts hwf
  have hEnv : ∀ id, env₁ id = env₂ id := by
    intro id
    refine drivers_fixpoint_unique (P := fun _ => True) nl.drivers hParts.2.2.2.2.2
      (fun _ _ _ _ => trivial) h1.comb_eq h2.comb_eq ?_ id trivial
    intro k _ hNotDrv
    by_cases hDrv : nl.isDrivenNet k
    · rcases hDrv with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨d, hd, rfl⟩
      · rw [h1.pi_eq i, h2.pi_eq i]
      · rw [h1.state_eq j, h2.state_eq j]
      · exact False.elim (hNotDrv d hd rfl)
    · exact hUndriven k hDrv
  have hEnvEq : env₁ = env₂ := funext hEnv
  subst hEnvEq
  exact ⟨rfl, funext fun j => (h1.next_eq j).trans (h2.next_eq j).symm,
    funext fun k => (h1.out_eq k).trans (h2.out_eq k).symm⟩

private theorem isDrivenNet_of_checkAllNetsDriven {nl : ElabNetlist}
    (hAll : checkAllNetsDriven nl = true) {id : NetId} (hid : id < nl.numNets) :
    nl.isDrivenNet id := by
  unfold checkAllNetsDriven at hAll
  have hMem := List.all_eq_true.mp hAll id (List.mem_range.mpr hid)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hMem
  rcases hMem with (hPi | hQ) | hDrv
  · obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hPi
    have hk' : k < nl.piIds.size := by simpa using hk
    exact Or.inl ⟨⟨k, hk'⟩, by simpa using hEq⟩
  · obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hQ
    obtain ⟨k, hk, hF⟩ := List.mem_iff_getElem.mp hf
    have hk' : k < nl.flops.size := by simpa using hk
    exact Or.inr (Or.inl ⟨⟨k, hk'⟩, by simpa [← hF] using hEq⟩)
  · obtain ⟨d, hd, hEq⟩ := List.mem_map.mp hDrv
    exact Or.inr (Or.inr ⟨d, hd, hEq⟩)

/-- **Unconditional Determinism of All-Driven Single-Clock Reactive Rounds (`<= std3`):**
When `checkElabWf nl = true` and `checkAllNetsDriven nl = true` (as guaranteed by
`elaborateModule`), ANY two Reactive-Module rounds of `nl` agree unconditionally on every net
`< nl.numNets`, every next flop state `st'`, and every primary output `out` (zero hypothesis on
undriven nets). -/
theorem elabReactiveRound_unique_allDriven {nl : ElabNetlist}
    (hwf : checkElabWf nl = true) (hAll : checkAllNetsDriven nl = true)
    {clkActive : Bool} {inp : Bits nl.piIds.size} {st : Bits nl.flops.size}
    {env₁ env₂ : NetId → Bool} {st₁' st₂' : Bits nl.flops.size} {out₁ out₂ : Bits nl.poSigs.size}
    (h1 : ElabReactiveRound nl clkActive inp st env₁ st₁' out₁)
    (h2 : ElabReactiveRound nl clkActive inp st env₂ st₂' out₂) :
    (∀ id < nl.numNets, env₁ id = env₂ id) ∧ st₁' = st₂' ∧ out₁ = out₂ := by
  have ⟨_, hPo, hFl, hDrv, _, hTopo⟩ := checkElabWf_parts hwf
  have hEnv : ∀ id < nl.numNets, env₁ id = env₂ id := by
    refine drivers_fixpoint_unique (P := fun id => id < nl.numNets) nl.drivers hTopo
      (fun d hd dep hdep => (hDrv d hd).2 dep hdep) h1.comb_eq h2.comb_eq ?_
    intro k hk hNotDrv
    rcases isDrivenNet_of_checkAllNetsDriven hAll hk with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h1.pi_eq i, h2.pi_eq i]
    · rw [h1.state_eq j, h2.state_eq j]
    · exact False.elim (hNotDrv d hd rfl)
  refine ⟨hEnv, funext fun j => ?_, funext fun k => ?_⟩
  · have hFj := hFl nl.flops[j] (Array.getElem_mem_toList j.isLt)
    rw [h1.next_eq j, h2.next_eq j]
    exact evalFlopNext_congr clkActive nl.flops[j] (st j)
      (fun id hid => hEnv id (hFj.2.1 id hid))
      (fun e he id hid => hEnv id (hFj.2.2.1 e he id hid))
      (fun id hid => hEnv id (hFj.2.2.2 id hid))
  · have hPk := hPo nl.poSigs[k] (Array.getElem_mem_toList k.isLt)
    rw [h1.out_eq k, h2.out_eq k]
    exact netSig_eval_congr nl.poSigs[k] (fun id hid => hEnv id (hPk id hid))

/-- **Unconditional Determinism of All-Driven Multi-Clock Domain Reactive Rounds (`<= std3`):**
When `checkElabWf nl = true` and `checkAllNetsDriven nl = true` (as guaranteed by
`elaborateModuleMultiClock`), ANY two multi-clock Reactive-Module rounds agree on every net
`< nl.numNets`, every next flop state `st'`, and every primary output `out`. -/
theorem elabDomainReactiveRound_unique_allDriven {nl : ElabNetlist}
    (hwf : checkElabWf nl = true) (hAll : checkAllNetsDriven nl = true)
    {domains : Array ClockDomain} {clkTicks : Bits domains.size}
    {inp : Bits nl.piIds.size} {st : Bits nl.flops.size}
    {env₁ env₂ : NetId → Bool} {st₁' st₂' : Bits nl.flops.size} {out₁ out₂ : Bits nl.poSigs.size}
    (h1 : ElabDomainReactiveRound nl domains clkTicks inp st env₁ st₁' out₁)
    (h2 : ElabDomainReactiveRound nl domains clkTicks inp st env₂ st₂' out₂) :
    (∀ id < nl.numNets, env₁ id = env₂ id) ∧ st₁' = st₂' ∧ out₁ = out₂ := by
  have ⟨_, hPo, hFl, hDrv, _, hTopo⟩ := checkElabWf_parts hwf
  have hEnv : ∀ id < nl.numNets, env₁ id = env₂ id := by
    refine drivers_fixpoint_unique (P := fun id => id < nl.numNets) nl.drivers hTopo
      (fun d hd dep hdep => (hDrv d hd).2 dep hdep) h1.comb_eq h2.comb_eq ?_
    intro k hk hNotDrv
    rcases isDrivenNet_of_checkAllNetsDriven hAll hk with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h1.pi_eq i, h2.pi_eq i]
    · rw [h1.state_eq j, h2.state_eq j]
    · exact False.elim (hNotDrv d hd rfl)
  refine ⟨hEnv, funext fun j => ?_, funext fun k => ?_⟩
  · have hFj := hFl nl.flops[j] (Array.getElem_mem_toList j.isLt)
    rw [h1.next_eq j, h2.next_eq j]
    exact evalFlopNext_congr (ElabNetlist.domainTick domains clkTicks nl.flops[j])
      nl.flops[j] (st j)
      (fun id hid => hEnv id (hFj.2.1 id hid))
      (fun e he id hid => hEnv id (hFj.2.2.1 e he id hid))
      (fun id hid => hEnv id (hFj.2.2.2 id hid))
  · have hPk := hPo nl.poSigs[k] (Array.getElem_mem_toList k.isLt)
    rw [h1.out_eq k, h2.out_eq k]
    exact netSig_eval_congr nl.poSigs[k] (fun id hid => hEnv id (hPk id hid))

/-! ## 3. Direct Bridge from Lowered AIG Circuits to Reactive-Module Rounds (`<= std3`) -/

/-- **Single-Clock AIG Lowering Reactive Soundness (`<= std3`):**
Every lowered AIG produced by `lowerElabToAig` on a well-formed, all-driven `ElabNetlist` agrees
bit-for-bit with **every** (the unique) `ElabReactiveRound` of `nl` under `clkActive = true`. -/
theorem lowerElabToAig_reactive_sound {nl : ElabNetlist}
    (hwf : checkElabWf nl = true) (hAll : checkAllNetsDriven nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hLow : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    aig.Wf ∧
    ∀ (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
      (env : NetId → Bool) (st' : Bits nl.flops.size) (out : Bits nl.poSigs.size),
      ElabReactiveRound nl true inp st env st' out →
      (∀ i : Fin nl.flops.size,
        aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) = st' i) ∧
      (∀ j : Fin nl.poSigs.size,
        aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) = out j) := by
  have hs := lowerElabToAig_sound hwf hLow
  refine ⟨hs.1, fun inp st env st' out hRnd => ?_⟩
  have hEx := elabReactiveRound_exists hwf true inp st
  obtain ⟨_, hSt, hOut⟩ := elabReactiveRound_unique_allDriven hwf hAll hEx hRnd
  exact ⟨fun i => (hs.2.1 inp st i).trans (congrFun hSt i),
         fun j => (hs.2.2 inp st j).trans (congrFun hOut j)⟩

private theorem elaborateModule_wf_and_driven {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) :
    checkElabWf nl = true ∧ checkAllNetsDriven nl = true := by
  unfold elaborateModule at h
  cases hb : buildRawElab m lib with
  | error e => simp [hb] at h
  | ok p =>
    simp only [hb] at h
    split at h
    · next hwf =>
      simp only [Bool.and_eq_true] at hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨checkElabWfFast_implies_checkElabWf p.1 hwf.1,
             checkAllNetsDrivenFast_implies_checkAllNetsDriven p.1 hwf.2⟩
    · cases h

private theorem elaborateModuleMultiClock_wf_and_driven {m : NetlistModule} {lib : CellLib}
    {allowBB : Bool} {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModuleMultiClock m lib allowBB = .ok (nl, report)) :
    checkElabWf nl = true ∧ checkAllNetsDriven nl = true := by
  unfold elaborateModuleMultiClock at h
  cases hb : buildRawElabCore m lib allowBB true with
  | error e => simp [hb] at h
  | ok p =>
    simp only [hb] at h
    split at h
    · next hwf =>
      simp only [Bool.and_eq_true] at hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨checkElabWfFast_implies_checkElabWf p.1 hwf.1,
             checkAllNetsDrivenFast_implies_checkAllNetsDriven p.1 hwf.2⟩
    · cases h

/-- **End-to-End `lowerNetlist` Reactive Soundness (`<= std3`):**
Whenever `lowerNetlist m lib = .ok lc`, `lc.toSeqCircuit` agrees bit-for-bit with the unique
single-clock Reactive-Module round of `lc.elabNet` for every `(inp, st)`. -/
theorem lowerNetlist_reactive_sound (m : NetlistModule) (lib : CellLib) (lc : LoweredCircuit)
    (h : lowerNetlist m lib = .ok lc) :
    lc.aig.Wf ∧
    ∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
      (env : NetId → Bool) (st' : Bits lc.elabNet.flops.size) (out : Bits lc.elabNet.poSigs.size),
      ElabReactiveRound lc.elabNet true inp st env st' out →
      lc.toSeqCircuit.nextState inp st = st' ∧ lc.toSeqCircuit.outFn inp st = out := by
  have hs := lower_step_sound m lib lc h
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    cases hlow : lowerElabToAigFast er.1 with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      subst h
      obtain ⟨hwf, hAll⟩ := elaborateModule_wf_and_driven helab
      refine ⟨hs.1, fun inp st env st' out hRnd => ?_⟩
      have hEx := elabReactiveRound_exists hwf true inp st
      obtain ⟨_, hSt, hOut⟩ := elabReactiveRound_unique_allDriven hwf hAll hEx hRnd
      exact ⟨(hs.2.1 inp st).trans hSt, (hs.2.2 inp st).trans hOut⟩

/-- **Multi-Clock Domain AIG Lowering Reactive Soundness (`<= std3`):**
Every lowered multi-clock AIG produced by `lowerElabToAigDomains` on a well-formed, all-driven
`ElabNetlist` agrees bit-for-bit with **every** (the unique) `ElabDomainReactiveRound`. -/
theorem lowerElabToAigDomains_reactive_sound {nl : ElabNetlist} {domains : Array ClockDomain}
    (hwf : checkElabWf nl = true) (hAll : checkAllNetsDriven nl = true)
    {g : Aig} {nextLits outLits : Array UInt32}
    (hLow : lowerElabToAigDomains nl domains = .ok (g, nextLits, outLits)) :
    g.Wf ∧
    ∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
      (env : NetId → Bool) (st' : Bits nl.flops.size) (out : Bits nl.poSigs.size),
      ElabDomainReactiveRound nl domains clkTicks inp st env st' out →
      (∀ i : Fin nl.flops.size,
        g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (nextLits.getD i.val 0) =
          st' i) ∧
      (∀ j : Fin nl.poSigs.size,
        g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (outLits.getD j.val 0) =
          out j) := by
  have hs := lowerElabToAigDomains_sound hwf hLow
  refine ⟨hs.1, fun clkTicks inp st env st' out hRnd => ?_⟩
  have hEx := elabDomainReactiveRound_exists hwf domains clkTicks inp st
  obtain ⟨_, hSt, hOut⟩ := elabDomainReactiveRound_unique_allDriven hwf hAll hEx hRnd
  exact ⟨fun i => (hs.2.1 clkTicks inp st i).trans (congrFun hSt i),
         fun j => (hs.2.2 clkTicks inp st j).trans (congrFun hOut j)⟩

/-- **End-to-End Multi-Clock `lowerNetlistDomains` Reactive Soundness (`<= std3`):**
Whenever `lowerNetlistDomains m lib allowBB = .ok ldc`, `ldc.toSeqCircuit` agrees bit-for-bit with
the unique multi-clock Reactive-Module round of `ldc.elabNet` across all domain clock ticks
`clkTicks`, primary inputs `inp`, and flop states `st`. -/
theorem lowerNetlistDomains_reactive_sound (m : NetlistModule) (lib : CellLib) (allowBB : Bool)
    (ldc : LoweredDomainCircuit) (h : lowerNetlistDomains m lib allowBB = .ok ldc) :
    ldc.aig.Wf ∧
    ∀ (allIn : Bits (ldc.domains.size + ldc.elabNet.piIds.size))
      (st : Bits ldc.elabNet.flops.size)
      (env : NetId → Bool) (st' : Bits ldc.elabNet.flops.size)
      (out : Bits ldc.elabNet.poSigs.size),
      let (clkTicks, inp) := ldc.splitTicksIn allIn
      ElabDomainReactiveRound ldc.elabNet ldc.domains clkTicks inp st env st' out →
      ldc.toSeqCircuit.nextState allIn st = st' ∧ ldc.toSeqCircuit.outFn allIn st = out := by
  have hs := lowerNetlistDomains_sound m lib allowBB ldc h
  unfold lowerNetlistDomains at h
  cases helab : elaborateModuleMultiClock m lib allowBB with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    cases hlow : lowerElabToAigDomains er.1 er.1.clockDomains with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      subst h
      obtain ⟨hwf, hAll⟩ := elaborateModuleMultiClock_wf_and_driven helab
      refine ⟨hs.1, fun allIn st env st' out hRnd => ?_⟩
      let p := LoweredDomainCircuit.splitTicksIn _ allIn
      have hEx := elabDomainReactiveRound_exists hwf er.1.clockDomains p.1 p.2 st
      obtain ⟨_, hSt, hOut⟩ := elabDomainReactiveRound_unique_allDriven hwf hAll hEx hRnd
      exact ⟨(hs.2.1 allIn st).trans hSt, (hs.2.2 allIn st).trans hOut⟩

end

/-! ## 4. Direct Raw Gate-Level Reactive-Module Semantics (`RawNetlistReactiveRound`) -/

@[expose] public section

/-- Resolve a single-bit pin connection `pin` on cell instance `ci` to a `Signal`. -/
def connBitSignal? (dt : NetDeclTable) (ci : CellInst) (pin : String) (bitIdx : Nat := 0) :
    Option Signal :=
  match ci.conns.find? (·.port == pin) with
  | some { expr := some e, .. } =>
    match flattenExpr dt e with
    | .ok sigs => sigs[bitIdx]?
    | .error _ => none
  | _ => none

/-- Next-state transfer equation for one raw DFF lane given resolved un-folded gate-level
clock, enable, scan, reset, and preset activations. -/
def rawDffLaneNext (clkAct enAct seAct rstAct setAct : Bool)
    (dVal siVal curQ : Bool) (lane : DffLaneSpec) : Bool :=
  let dataIn := if seAct then siVal else dVal
  let d1 := match lane.preset.kind with
    | .sync => if setAct then lane.preset.resetVal else dataIn
    | _ => dataIn
  let syncVal := match lane.rst.kind with
    | .sync => if rstAct then lane.rst.resetVal else d1
    | _ => d1
  let clkVal := if clkAct && enAct then syncVal else curQ
  let afterAsyncSet := match lane.preset.kind with
    | .async => if setAct then lane.preset.resetVal else clkVal
    | _ => clkVal
  match lane.rst.kind with
  | .async => if rstAct then lane.rst.resetVal else afterAsyncSet
  | _ => afterAsyncSet

/-- **Raw Gate-Level Reactive-Module Round (`RawNetlistReactiveRound`):**
Direct, order-independent relational semantics over a raw structural Verilog `NetlistModule` +
`CellLib` + `drvMap` (with `env : NetBit → Bool` for current-round wires and
`nextQ : NetBit → Bool` for next-round flop outputs):
- `assign_eq`: every `AssignStmt` enforces bit-by-bit wire equality under `env`,
- `comb_eq`: every combinational `CellInst` enforces `CombExpr.eval` on every connected output pin,
- `dff_eq`: every DFF lane updates its `Q` (and optional `QN`) according to un-folded
  `ClockNetActive` and `ResetNetActive` (`ClockTraceProofs`). -/
structure RawNetlistReactiveRound (m : NetlistModule) (lib : CellLib)
    (drvMap : Std.HashMap NetBit TraceDriver)
    (rootClkActive : Signal → ClockPolarity → Bool)
    (env nextQ : NetBit → Bool) : Prop where
  assign_eq : ∀ a ∈ m.assigns,
    let dt := buildDeclTable m
    ∀ lhsSigs rhsSigs,
      flattenExpr dt a.lhs = .ok lhsSigs →
      flattenExpr dt a.rhs = .ok rhsSigs →
      lhsSigs.map (evalSignal env) = rhsSigs.map (evalSignal env)
  comb_eq : ∀ ci ∈ m.insts, ∀ spec,
    lib.lookup ci.cellType = some (.comb spec) →
    let dt := buildDeclTable m
    let pinEnv : String → Bool := fun p =>
      match connBitSignal? dt ci p 0 with
      | some s => evalSignal env s
      | none => false
    ∀ outPair ∈ spec.outputs, ∀ outSig,
      connBitSignal? dt ci outPair.1 0 = some outSig →
      evalSignal env outSig = outPair.2.eval pinEnv
  dff_eq : ∀ ci ∈ m.insts, ∀ spec,
    lib.lookup ci.cellType = some (.dff spec) →
    let dt := buildDeclTable m
    ∀ clkSig, connBitSignal? dt ci spec.clkPin 0 = some clkSig →
    ∀ lane ∈ spec.lanes, ∀ dSig qNb,
      connBitSignal? dt ci lane.dPin lane.dBit = some dSig →
      connBitSignal? dt ci lane.qPin lane.qBit = some (.net qNb) →
      ∃ clkAct seAct rstAct setAct : Bool,
        ClockNetActive drvMap rootClkActive env clkSig spec.clkPol clkAct ∧
        (match lane.scan with
         | none => seAct = false
         | some sc => ∃ seSig, connBitSignal? dt ci sc.sePin 0 = some seSig ∧
             ResetNetActive drvMap env seSig sc.sePol seAct) ∧
        (match lane.rst.pin with
         | none => rstAct = false
         | some rp => ∃ rSig, connBitSignal? dt ci rp 0 = some rSig ∧
             ResetNetActive drvMap env rSig lane.rst.pol rstAct) ∧
        (match lane.preset.pin with
         | none => setAct = false
         | some pp => ∃ pSig, connBitSignal? dt ci pp 0 = some pSig ∧
             ResetNetActive drvMap env pSig lane.preset.pol setAct) ∧
        let enAct := match lane.en with
          | none => true
          | some en => match connBitSignal? dt ci en.pin 0 with
            | some eSig => en.pol.isActive (evalSignal env eSig)
            | none => false
        let siVal := match lane.scan with
          | none => false
          | some sc => match connBitSignal? dt ci sc.siPin 0 with
            | some siSig => evalSignal env siSig
            | none => false
        nextQ qNb =
          rawDffLaneNext clkAct enAct seAct rstAct setAct
            (evalSignal env dSig) siVal (env qNb) lane

end

public section

/-- Determinism of raw DFF clock/reset/preset/scan-enable activations in any
`RawNetlistReactiveRound` (directly via `ClockNetActive.unique` and `ResetNetActive.unique`). -/
theorem rawNetlistReactiveRound_dff_unique {m : NetlistModule} {lib : CellLib}
    {drvMap : Std.HashMap NetBit TraceDriver}
    {rootClkActive : Signal → ClockPolarity → Bool}
    {env nextQ₁ nextQ₂ : NetBit → Bool}
    (h1 : RawNetlistReactiveRound m lib drvMap rootClkActive env nextQ₁)
    (h2 : RawNetlistReactiveRound m lib drvMap rootClkActive env nextQ₂)
    {ci : CellInst} (hci : ci ∈ m.insts) {spec : DffCellSpec}
    (hSpec : lib.lookup ci.cellType = some (.dff spec))
    {clkSig dSig : Signal} {lane : DffLaneSpec} {qNb : NetBit}
    (hClk : connBitSignal? (buildDeclTable m) ci spec.clkPin 0 = some clkSig)
    (hLane : lane ∈ spec.lanes)
    (hD : connBitSignal? (buildDeclTable m) ci lane.dPin lane.dBit = some dSig)
    (hQ : connBitSignal? (buildDeclTable m) ci lane.qPin lane.qBit = some (.net qNb)) :
    nextQ₁ qNb = nextQ₂ qNb := by
  obtain ⟨c1, se1, r1, p1, hc1, hse1, hr1, hp1, hq1⟩ :=
    h1.dff_eq ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
  obtain ⟨c2, se2, r2, p2, hc2, hse2, hr2, hp2, hq2⟩ :=
    h2.dff_eq ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
  have hC : c1 = c2 := ClockNetActive.unique hc1 hc2
  have hSe : se1 = se2 := by
    cases hSc : lane.scan with
    | none => simp [hSc] at hse1 hse2; rw [hse1, hse2]
    | some sc =>
      simp only [hSc] at hse1 hse2
      obtain ⟨s1, hs1, ha1⟩ := hse1
      obtain ⟨s2, hs2, ha2⟩ := hse2
      rw [hs1, Option.some.injEq] at hs2
      subst hs2
      exact ResetNetActive.unique ha1 ha2
  have hR : r1 = r2 := by
    cases hRp : lane.rst.pin with
    | none => simp [hRp] at hr1 hr2; rw [hr1, hr2]
    | some rp =>
      simp only [hRp] at hr1 hr2
      obtain ⟨s1, hs1, ha1⟩ := hr1
      obtain ⟨s2, hs2, ha2⟩ := hr2
      rw [hs1, Option.some.injEq] at hs2
      subst hs2
      exact ResetNetActive.unique ha1 ha2
  have hP : p1 = p2 := by
    cases hPp : lane.preset.pin with
    | none => simp [hPp] at hp1 hp2; rw [hp1, hp2]
    | some pp =>
      simp only [hPp] at hp1 hp2
      obtain ⟨s1, hs1, ha1⟩ := hp1
      obtain ⟨s2, hs2, ha2⟩ := hp2
      rw [hs1, Option.some.injEq] at hs2
      subst hs2
      exact ResetNetActive.unique ha1 ha2
  rw [hq1, hq2, hC, hSe, hR, hP]

/-! ## 5. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.elabReactiveRound_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabReactiveRound_exists

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.elabReactiveRound_unique_allDriven' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabReactiveRound_unique_allDriven

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.elabDomainReactiveRound_unique_allDriven' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabDomainReactiveRound_unique_allDriven

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.lowerElabToAig_reactive_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerElabToAig_reactive_sound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.lowerNetlistDomains_reactive_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerNetlistDomains_reactive_sound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.rawNetlistReactiveRound_dff_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rawNetlistReactiveRound_dff_unique

end

end LeanQbe.T.Examples.Cec.Netlist
