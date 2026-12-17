/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.ReactiveSemantics
import Std.Data.HashMap.Lemmas
meta import LeanQbe.T.Examples.Cec.Netlist.Parser

/-!
# Elaboration-to-Raw Reactive-Module Soundness (`Cec.Netlist.ReactiveElabSound`)

Closes the formal semantic bridge between raw structural Verilog AST Reactive-Module semantics
(`RawNetlistReactiveRound` in `ReactiveSemantics.lean`) and `Lower.elaborateModule` /
`Lower.lowerNetlist` / `Lower.lowerNetlistDomains` (`<= std3`, `0` `sorry`, `0` warnings):

1. **Combinational Pin Substitution Soundness (`substCombExprPins_eval`):**
   For any `CombExpr`, `pinMap`, and bit-valuation `env`, `substCombExprPins pinMap e = .ok ce`
   implies `ce.eval env = e.eval (fun p => (pinMap.get? p).map (NetSig.eval env) |>.getD false)`.
2. **Flop Transfer Equivalence (`evalFlopNext_eq_rawDffLaneNext`):**
   Proves bit-for-bit equality between elaborated `ElabFlop` next-state evaluation (`evalFlopNext`)
   and raw gate-level `rawDffLaneNext` under `ClockTraceProofs.TracedFlopSound`.
3. **Elaboration-to-Raw Reactive Round Bridge (`elabReactiveRound_implies_rawReactiveRound`,
   `elabDomainReactiveRound_implies_rawReactiveRound`, `lowerNetlist_rawReactive_sound`,
   `lowerNetlistDomains_rawReactive_sound`):**
   Under the structural elaboration correspondence `ElabMatchesRaw`, ANY `ElabReactiveRound` (or
   `ElabDomainReactiveRound`) — and hence the unique lowered AIG circuit via `lowerNetlist` /
   `lowerNetlistDomains` — induces a valid **`RawNetlistReactiveRound`** on the original raw
   structural Verilog AST `m : NetlistModule`.
4. **Decidable Structural Witness Checker (`checkElabMatchesRaw`, `checkElabMatchesRaw_sound`,
   `lowerNetlist_checked_rawReactive_sound`):**
   Executable, decidable validator composing with `ClockTraceProofs.clockTrace_sound` so any
   concrete parsed + lowered netlist is certified directly against `RawNetlistReactiveRound` in a
   single `by decide`, demonstrated on a parsed 2-gate + 1-DFF structural Verilog example.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Combinational Substitution, Signal Lifting & Flop Transfer Equivalence -/

@[expose] public section

/-- Lift a `NetId → Bool` valuation to raw `NetBit → Bool` through a net-ID map `idOf`. -/
def liftEnv (idOf : NetBit → NetId) (envId : NetId → Bool) : NetBit → Bool :=
  fun nb => envId (idOf nb)

/-- Lift a raw `Signal` into a `NetSig` through a net-ID map `idOf`. -/
def liftSig (idOf : NetBit → NetId) : Signal → NetSig
  | .const b => .const b
  | .net nb  => .net (idOf nb)

/-- Lift a clock-trace `EnableCond` into an `ElabEnable` through `idOf`. -/
def liftEnableCond (idOf : NetBit → NetId) (ec : EnableCond) : ElabEnable :=
  { enSig := liftSig idOf ec.enSig
  , enActive := ec.enPol.activeBool
  , teSig? := ec.teSig?.map (liftSig idOf) }

/-- Domain clock-tick predicate over raw `(Signal, ClockPolarity)` lifted through `idOf`. -/
def domainRootClkActive (idOf : NetBit → NetId) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size) (sig : Signal) (pol : ClockPolarity) : Bool :=
  let target : ClockDomain := { rootClock := liftSig idOf sig, clkPol := pol }
  match (List.finRange domains.size).find? (fun d => domains[d.val] == target) with
  | some d => clkTicks d
  | none => false

end

public section

/-- `netSigToCombExpr` preserves bit-level evaluation identically. -/
theorem netSigToCombExpr_eval (env : NetId → Bool) (s : NetSig) :
    (netSigToCombExpr s).eval env = s.eval env := by
  cases s <;> rfl

/-- **Combinational Pin Substitution Soundness (`<= std3`):**
For any `CombExpr`, `pinMap`, and bit-valuation `env`, if `substCombExprPins pinMap e = .ok ce`,
then `ce.eval env` equals `e.eval` evaluated under `pinMap` composed with `NetSig.eval env`. -/
theorem substCombExprPins_eval (pinMap : Std.HashMap String NetSig)
    (e : CombExpr) (ce : CombNetExpr) (env : NetId → Bool)
    (h : substCombExprPins pinMap e = .ok ce) :
    ce.eval env = e.eval (fun p => (pinMap.get? p).map (NetSig.eval env) |>.getD false) := by
  induction e generalizing ce with
  | const v =>
    simp only [substCombExprPins, Except.ok.injEq] at h
    subst h; rfl
  | pin p =>
    simp only [substCombExprPins] at h
    cases hp : pinMap[p]? with
    | none =>
      rw [Std.HashMap.get?_eq_getElem?, hp] at h
      cases h
    | some ns =>
      rw [Std.HashMap.get?_eq_getElem?, hp] at h
      cases ns with
      | const b =>
        injection h with hEq
        subst hEq
        change b = ((pinMap.get? p).map (NetSig.eval env)).getD false
        rw [Std.HashMap.get?_eq_getElem?, hp]
        rfl
      | net id =>
        injection h with hEq
        subst hEq
        change env id = ((pinMap.get? p).map (NetSig.eval env)).getD false
        rw [Std.HashMap.get?_eq_getElem?, hp]
        rfl
  | not a iha =>
    simp only [substCombExprPins, bind, Except.bind] at h
    cases ha : substCombExprPins pinMap a with
    | error err => simp [ha] at h
    | ok ca =>
      simp only [ha, Except.ok.injEq] at h
      subst h
      change (!ca.eval env) = !(a.eval _)
      rw [iha ca ha]
  | and a b iha ihb =>
    simp only [substCombExprPins, bind, Except.bind] at h
    cases ha : substCombExprPins pinMap a with
    | error err => simp [ha] at h
    | ok ca =>
      simp only [ha] at h
      cases hb : substCombExprPins pinMap b with
      | error err => simp [hb] at h
      | ok cb =>
        simp only [hb, Except.ok.injEq] at h
        subst h
        change (ca.eval env && cb.eval env) = (a.eval _ && b.eval _)
        rw [iha ca ha, ihb cb hb]
  | or a b iha ihb =>
    simp only [substCombExprPins, bind, Except.bind] at h
    cases ha : substCombExprPins pinMap a with
    | error err => simp [ha] at h
    | ok ca =>
      simp only [ha] at h
      cases hb : substCombExprPins pinMap b with
      | error err => simp [hb] at h
      | ok cb =>
        simp only [hb, Except.ok.injEq] at h
        subst h
        change (ca.eval env || cb.eval env) = (a.eval _ || b.eval _)
        rw [iha ca ha, ihb cb hb]
  | xor a b iha ihb =>
    simp only [substCombExprPins, bind, Except.bind] at h
    cases ha : substCombExprPins pinMap a with
    | error err => simp [ha] at h
    | ok ca =>
      simp only [ha] at h
      cases hb : substCombExprPins pinMap b with
      | error err => simp [hb] at h
      | ok cb =>
        simp only [hb, Except.ok.injEq] at h
        subst h
        change (ca.eval env ^^ cb.eval env) = (a.eval _ ^^ b.eval _)
        rw [iha ca ha, ihb cb hb]
  | ite c t f ihc iht ihf =>
    simp only [substCombExprPins, bind, Except.bind] at h
    cases hc : substCombExprPins pinMap c with
    | error err => simp [hc] at h
    | ok cc =>
      simp only [hc] at h
      cases ht : substCombExprPins pinMap t with
      | error err => simp [ht] at h
      | ok ct =>
        simp only [ht] at h
        cases hf : substCombExprPins pinMap f with
        | error err => simp [hf] at h
        | ok cf =>
          simp only [hf, Except.ok.injEq] at h
          subst h
          change (if cc.eval env then ct.eval env else cf.eval env) =
                 (if c.eval _ then t.eval _ else f.eval _)
          rw [ihc cc hc, iht ct ht, ihf cf hf]

/-- Congruence of `CombExpr.eval` on the pins actually referenced by `e.pins`. -/
theorem combExpr_eval_congr {env₁ env₂ : String → Bool} (e : CombExpr)
    (h : ∀ p ∈ e.pins, env₁ p = env₂ p) : e.eval env₁ = e.eval env₂ := by
  induction e with
  | const _ => rfl
  | pin p => exact h p (by simp [CombExpr.pins])
  | not a ih =>
    change (!a.eval env₁) = (!a.eval env₂)
    rw [ih (fun p hp => h p (by simpa [CombExpr.pins] using hp))]
  | and a b iha ihb =>
    change (a.eval env₁ && b.eval env₁) = (a.eval env₂ && b.eval env₂)
    rw [iha (fun p hp => h p (by simp [CombExpr.pins, hp])),
        ihb (fun p hp => h p (by simp [CombExpr.pins, hp]))]
  | or a b iha ihb =>
    change (a.eval env₁ || b.eval env₁) = (a.eval env₂ || b.eval env₂)
    rw [iha (fun p hp => h p (by simp [CombExpr.pins, hp])),
        ihb (fun p hp => h p (by simp [CombExpr.pins, hp]))]
  | xor a b iha ihb =>
    change (a.eval env₁ ^^ b.eval env₁) = (a.eval env₂ ^^ b.eval env₂)
    rw [iha (fun p hp => h p (by simp [CombExpr.pins, hp])),
        ihb (fun p hp => h p (by simp [CombExpr.pins, hp]))]
  | ite c t f ihc iht ihf =>
    change (if c.eval env₁ then t.eval env₁ else f.eval env₁) =
           (if c.eval env₂ then t.eval env₂ else f.eval env₂)
    rw [ihc (fun p hp => h p (by simp [CombExpr.pins, hp])),
        iht (fun p hp => h p (by simp [CombExpr.pins, hp])),
        ihf (fun p hp => h p (by simp [CombExpr.pins, hp]))]

/-- Evaluating a lifted signal under `envId` equals evaluating the raw signal under `liftEnv`. -/
theorem liftSig_eval (idOf : NetBit → NetId) (envId : NetId → Bool) (s : Signal) :
    (liftSig idOf s).eval envId = evalSignal (liftEnv idOf envId) s := by
  cases s <;> rfl

/-- Evaluating a lifted list of `EnableCond`s equals `evalEffEnables`. -/
theorem evalElabEnables_lift_eq (idOf : NetBit → NetId) (envId : NetId → Bool)
    (ecs : List EnableCond) :
    (ecs.map (liftEnableCond idOf)).all (ElabEnable.eval envId) =
      evalEffEnables (liftEnv idOf envId) ecs := by
  induction ecs with
  | nil => rfl
  | cons ec rest ih =>
    simp only [List.map_cons, List.all_cons, evalEffEnables_cons]
    have hHead : ElabEnable.eval envId (liftEnableCond idOf ec) =
        evalEnableCond (liftEnv idOf envId) ec := by
      apply elabEnable_eval_eq_enableCond envId (liftEnv idOf envId) ec
        (liftSig idOf ec.enSig) (ec.teSig?.map (liftSig idOf))
        (liftSig_eval idOf envId ec.enSig)
      cases hte : ec.teSig? with
      | none => trivial
      | some ts => exact liftSig_eval idOf envId ts
    rw [hHead, ih]

/-- **Flop Transfer Equivalence (`<= std3`):**
Whenever an elaborated flop `f` matches raw lane `lane` on its effective clock-enable product,
reset/preset kinds & activations, and scan-muxed data input, `evalFlopNext` equals
`rawDffLaneNext` identically. -/
theorem evalFlopNext_eq_rawDffLaneNext
    (clkRootAct clkPinAct enAct seAct rstAct setAct dVal siVal curQ : Bool)
    (env : NetId → Bool) (f : ElabFlop) (lane : DffLaneSpec)
    (hClk : (clkRootAct && f.enConds.all (ElabEnable.eval env)) = (clkPinAct && enAct))
    (hData : f.dSig.eval env = (if seAct then siVal else dVal))
    (hRstKind : f.rst.kind = lane.rst.kind)
    (hRstVal : f.rst.resetVal = lane.rst.resetVal)
    (hRstAct : (match f.rst.sig? with
                | none => false
                | some rs => rs.eval env == f.rst.active) = rstAct)
    (hSetKind : f.rst.setKind = lane.preset.kind)
    (hSetVal : f.rst.setVal = lane.preset.resetVal)
    (hSetAct : (match f.rst.setSig? with
                | none => false
                | some ss => ss.eval env == f.rst.setActive) = setAct) :
    evalFlopNext clkRootAct env f curQ =
      rawDffLaneNext clkPinAct enAct seAct rstAct setAct dVal siVal curQ lane := by
  subst rstAct; subst setAct
  unfold evalFlopNext rawDffLaneNext
  dsimp only
  rw [hSetKind, hSetVal, hRstKind, hRstVal, hData, hClk]
  cases lane.rst.kind <;> cases lane.preset.kind <;> rfl

private theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem find?_eq_some_of_filter_singleton {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), xs.filter p = [x] → xs.find? p = some x
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.filter_cons, List.find?_cons] at h ⊢
    cases hpy : p y with
    | false =>
      simp only [hpy] at h ⊢
      exact find?_eq_some_of_filter_singleton p ys x h
    | true =>
      simp only [hpy, ↓reduceIte, List.cons.injEq] at h ⊢
      exact congrArg some h.1

/-- Bridge from `ClockTrace.requirePortSignal` (1-bit port, `bit = 0`, `expectedWidth = 1`)
directly to `ReactiveSemantics.connBitSignal?`. -/
theorem requirePortSignal_bit0_implies_connBitSignal?
    (dt : NetDeclTable) (ci : CellInst) (pin : String) (sig : Signal)
    (h : requirePortSignal dt ci.instName ci.conns pin 0 1 = .ok sig) :
    connBitSignal? dt ci pin 0 = some sig := by
  unfold requirePortSignal at h
  obtain ⟨sOpt, hFindP, hRet⟩ := ex_bind_ok h
  cases sOpt with
  | none => cases hRet
  | some s0 =>
    simp only [Except.ok.injEq] at hRet
    subst hRet
    unfold findPortSignal? at hFindP
    cases hFilt : ci.conns.filter (fun c => c.port == pin) with
    | nil => simp [hFilt] at hFindP
    | cons c rest =>
      cases rest with
      | cons _ _ => simp [hFilt] at hFindP
      | nil =>
        have hFind : ci.conns.find? (fun c => c.port == pin) = some c :=
          find?_eq_some_of_filter_singleton (fun c => c.port == pin) ci.conns c hFilt
        cases hc : c with
        | mk portName exprOpt =>
          cases exprOpt with
          | none => simp [hFilt, hc] at hFindP
          | some e =>
            simp only [hFilt, hc] at hFindP
            obtain ⟨sigs, hFlat, hRest⟩ := ex_bind_ok hFindP
            cases hNe : (sigs.length != 1) with
            | true => simp [hNe] at hRest
            | false =>
              have hLen1 : sigs.length = 1 := by simpa [bne_eq_false_iff_eq] using hNe
              cases sigs with
              | nil => simp at hLen1
              | cons s1 tl =>
                cases tl with
                | cons _ _ => simp at hLen1
                | nil =>
                  simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true,
                    ↓reduceIte, getLsbSignal?, Nat.zero_lt_one, Nat.sub_self,
                    List.getElem?_cons_zero, Except.ok.injEq, Option.some.injEq] at hRest
                  subst s1; subst c
                  simp [connBitSignal?, hFind, hFlat]

private theorem domainTick_eq_domainRootClkActive (idOf : NetBit → NetId)
    (domains : Array ClockDomain) (clkTicks : Bits domains.size)
    (f : ElabFlop) (sig : Signal) (pol : ClockPolarity)
    (hRc : f.rootClock = liftSig idOf sig) (hPol : f.clkPol = pol) :
    ElabNetlist.domainTick domains clkTicks f =
      domainRootClkActive idOf domains clkTicks sig pol := by
  rcases f with ⟨fnm, fln, fq, fd, fen, frst, frc, fpol⟩
  dsimp only at hRc hPol
  subst frc; subst fpol
  unfold ElabNetlist.domainTick ElabNetlist.flopDomainIdx domainRootClkActive
  dsimp only
  split
  · next d hF =>
    have hF' : (List.finRange domains.size).find?
        (fun x => domains[x.val] == { rootClock := liftSig idOf sig, clkPol := pol }) =
        some d := hF
    simp only [hF', d.isLt, ↓reduceDIte, Fin.eta]
  · next hF =>
    have hF' : (List.finRange domains.size).find?
        (fun x => domains[x.val] == { rootClock := liftSig idOf sig, clkPol := pol }) =
        none := hF
    simp only [hF', Nat.lt_irrefl, ↓reduceDIte]

end

/-! ## 2. Structural Elaboration Correspondence (`ElabMatchesRaw`) & Reactive Bridge -/

@[expose] public section

/-- Structural witness that elaborated flop `f` (inside `nl`) matches traced flop `tf` (whose
gate-level soundness is witnessed by `TracedFlopSound`) under net-ID map `idOf`. -/
structure ElabFlopMatchesTraced (nl : ElabNetlist) (idOf : NetBit → NetId)
    (tf : TracedFlop) (f : ElabFlop) : Prop where
  qId_eq       : f.qId = idOf tf.qBit
  rootClock_eq : f.rootClock = liftSig idOf tf.rootClock
  clkPol_eq    : f.clkPol = tf.polarity
  enConds_eq   : f.enConds = tf.effEnables.map (liftEnableCond idOf)
  rstKind_eq   : f.rst.kind = tf.resetKind
  rstNet_eq    : match tf.resetNet with
    | none => f.rst.sig? = none
    | some (rRoot, rPol, rVal) =>
      f.rst.sig? = some (liftSig idOf rRoot) ∧
      f.rst.active = rPol.activeBool ∧
      f.rst.resetVal = rVal
  setKind_eq   : f.rst.setKind = tf.presetKind
  setNet_eq    : match tf.presetNet with
    | none => f.rst.setSig? = none
    | some (pRoot, pPol, pVal) =>
      f.rst.setSig? = some (liftSig idOf pRoot) ∧
      f.rst.setActive = pPol.activeBool ∧
      f.rst.setVal = pVal
  data_scan_eq : match tf.scanNet with
    | none => f.dSig = liftSig idOf tf.dSig
    | some (seRoot, sePol, siSig) =>
      match liftSig idOf seRoot with
      | .const b =>
        f.dSig = if b == sePol.activeBool then liftSig idOf siSig else liftSig idOf tf.dSig
      | .net seId =>
        ∃ muxId, f.dSig = .net muxId ∧
          { outId := muxId
          , expr := .ite (if sePol.activeBool then .net seId else .not (.net seId))
              (netSigToCombExpr (liftSig idOf siSig))
              (netSigToCombExpr (liftSig idOf tf.dSig)) } ∈ nl.drivers

/-- **Structural Elaboration Correspondence (`ElabMatchesRaw`):**
Captures the exact correspondence between raw structural Verilog AST `(m, lib)` and elaborated
`ElabNetlist` `nl` under `idOf : NetBit → NetId`:
1. Every `AssignStmt` in `m.assigns` has matching wire-copy drivers in `nl.drivers`.
2. Every combinational `CellInst` output pin has its `substCombExprPins` driver in `nl.drivers`.
3. Every DFF lane in `m.insts` corresponds to a flop `nl.flops[j]` whose traced clock/enable/
   reset/preset/scan data satisfy both `TracedFlopSound` (`ClockTraceProofs`) and
   `ElabFlopMatchesTraced`. -/
structure ElabMatchesRaw (m : NetlistModule) (lib : CellLib)
    (drvMap : Std.HashMap NetBit TraceDriver) (nl : ElabNetlist)
    (idOf : NetBit → NetId) : Prop where
  assign_drivers : ∀ a ∈ m.assigns,
    ∀ lhsSigs rhsSigs,
      flattenExpr (buildDeclTable m) a.lhs = .ok lhsSigs →
      flattenExpr (buildDeclTable m) a.rhs = .ok rhsSigs →
      lhsSigs.length = rhsSigs.length ∧
      ∀ p ∈ lhsSigs.zip rhsSigs,
        match p.1 with
        | .net lnb => { outId := idOf lnb, expr := netSigToCombExpr (liftSig idOf p.2) } ∈
            nl.drivers
        | .const b => p.2 = .const b
  comb_drivers : ∀ ci ∈ m.insts, ∀ spec,
    lib.lookup ci.cellType = some (.comb spec) →
    ∀ outPair ∈ spec.outputs, ∀ outSig,
      connBitSignal? (buildDeclTable m) ci outPair.1 0 = some outSig →
      ∃ (outNb : NetBit) (pinMap : Std.HashMap String NetSig) (ce : CombNetExpr),
        outSig = .net outNb ∧
        (∀ p ∈ outPair.2.pins,
          match connBitSignal? (buildDeclTable m) ci p 0 with
          | some s => pinMap.get? p = some (liftSig idOf s)
          | none => pinMap.get? p = none) ∧
        substCombExprPins pinMap outPair.2 = .ok ce ∧
        { outId := idOf outNb, expr := ce } ∈ nl.drivers
  dff_lanes : ∀ ci ∈ m.insts, ∀ spec,
    lib.lookup ci.cellType = some (.dff spec) →
    ∀ clkSig, connBitSignal? (buildDeclTable m) ci spec.clkPin 0 = some clkSig →
    ∀ lane ∈ spec.lanes, ∀ dSig qNb,
      connBitSignal? (buildDeclTable m) ci lane.dPin lane.dBit = some dSig →
      connBitSignal? (buildDeclTable m) ci lane.qPin lane.qBit = some (.net qNb) →
      (lane.rst.kind = .none → lane.rst.pin = none) ∧
      (lane.preset.kind = .none → lane.preset.pin = none) ∧
      ∃ (j : Fin nl.flops.size) (tf : TracedFlop),
        tf.dSig = dSig ∧
        tf.qBit = qNb ∧
        tf.resetKind = lane.rst.kind ∧
        tf.presetKind = lane.preset.kind ∧
        (∀ (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool),
          ∃ (clkPinAct ownEnAct : Bool),
            ClockNetActive drvMap rootClkActive env clkSig spec.clkPol clkPinAct ∧
            (match lane.en with
             | none => ownEnAct = true
             | some es =>
               ∃ eSig, connBitSignal? (buildDeclTable m) ci es.pin 0 = some eSig ∧
                 ownEnAct = es.pol.isActive (evalSignal env eSig)) ∧
            evalTracedFlopClkActive rootClkActive env tf = (clkPinAct && ownEnAct)) ∧
        TracedResetSpecSound (buildDeclTable m) drvMap ci lane.rst tf.resetNet ∧
        TracedResetSpecSound (buildDeclTable m) drvMap ci lane.preset tf.presetNet ∧
        (match lane.scan, tf.scanNet with
         | none, none => True
         | some sc, some (seRoot, sePol, siSig) =>
           connBitSignal? (buildDeclTable m) ci sc.siPin 0 = some siSig ∧
           ∃ seSig, connBitSignal? (buildDeclTable m) ci sc.sePin 0 = some seSig ∧
             ∀ env, ResetNetActive drvMap env seSig sc.sePol
               (sePol.isActive (evalSignal env seRoot))
         | _, _ => False) ∧
        ElabFlopMatchesTraced nl idOf tf nl.flops[j]

/-- Next-state wire map induced by an elaborated flop next-state vector `st'` via `idOf`. -/
def inducedNextQ (nl : ElabNetlist) (idOf : NetBit → NetId)
    (envId : NetId → Bool) (st' : Bits nl.flops.size) (nb : NetBit) : Bool :=
  match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == idOf nb) with
  | some j => st' j
  | none   => envId (idOf nb)

end

public section

private theorem list_map_eq_of_zip_eq {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ p ∈ xs.zip ys, f p.1 = f p.2) → xs.map f = ys.map f
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hzip => by
    simp only [List.map_cons]
    have hHead : f x = f y := hzip (x, y) (by simp)
    have hTail : xs.map f = ys.map f :=
      list_map_eq_of_zip_eq f xs ys (by simpa using hlen)
        (fun p hp => hzip p (List.mem_cons_of_mem _ hp))
    rw [hHead, hTail]

private theorem inducedNextQ_at_flop {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (idOf : NetBit → NetId) (envId : NetId → Bool) (st' : Bits nl.flops.size)
    (j : Fin nl.flops.size) (qNb : NetBit) (hq : nl.flops[j].qId = idOf qNb) :
    inducedNextQ nl idOf envId st' qNb = st' j := by
  unfold checkSourcesWf at hsrc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc
  have hqNodup : (nl.flops.toList.map (·.qId)).Nodup := hsrc.1.1.2
  unfold inducedNextQ
  cases hFind : (List.finRange nl.flops.size).find? (fun j' => nl.flops[j'].qId == idOf qNb) with
  | none =>
    have hNo := List.find?_eq_none.mp hFind j (List.mem_finRange j)
    exact absurd hq (by simpa using hNo)
  | some j' =>
    have hEq : nl.flops[j'].qId = nl.flops[j].qId := by
      have hB := List.find?_some
        (p := fun x : Fin nl.flops.size => nl.flops[x].qId == idOf qNb) hFind
      exact (beq_iff_eq.mp hB).trans hq.symm
    have hList : (nl.flops.toList.map (·.qId))[j'.val]'(by simp) =
        (nl.flops.toList.map (·.qId))[j.val]'(by simp) := by
      simpa using hEq
    have hJ : j' = j := by
      have hPair := List.pairwise_iff_getElem.mp hqNodup
      rcases Nat.lt_trichotomy j'.val j.val with hlt | heq | hgt
      · exact False.elim (hPair j'.val j.val (by simp) (by simp) hlt hList)
      · exact Fin.ext heq
      · exact False.elim (hPair j.val j'.val (by simp) (by simp) hgt hList.symm)
    subst hJ
    rfl

private theorem elabFlop_matches_rawDffLane
    {m : NetlistModule} {drvMap : Std.HashMap NetBit TraceDriver}
    {nl : ElabNetlist} {idOf : NetBit → NetId}
    {envId : NetId → Bool}
    (hComb : ∀ d ∈ nl.drivers, envId d.outId = d.expr.eval envId)
    {rootClkActive : Signal → ClockPolarity → Bool}
    {ci : CellInst} {spec : DffCellSpec} {clkSig dSig : Signal} {lane : DffLaneSpec}
    {qNb : NetBit} {f : ElabFlop} {tf : TracedFlop} {clkRootAct curQ : Bool}
    (hRootEq : clkRootAct = rootClkActive tf.rootClock tf.polarity)
    (hCurQ : curQ = envId (idOf qNb))
    (hdSig : tf.dSig = dSig)
    (hRstKind : tf.resetKind = lane.rst.kind)
    (hPreKind : tf.presetKind = lane.preset.kind)
    (hRstNonePin : lane.rst.kind = .none → lane.rst.pin = none)
    (hPreNonePin : lane.preset.kind = .none → lane.preset.pin = none)
    (hClkTr : ∃ (clkPinAct ownEnAct : Bool),
      ClockNetActive drvMap rootClkActive (liftEnv idOf envId) clkSig spec.clkPol clkPinAct ∧
      (match lane.en with
       | none => ownEnAct = true
       | some es =>
         ∃ eSig, connBitSignal? (buildDeclTable m) ci es.pin 0 = some eSig ∧
           ownEnAct = es.pol.isActive (evalSignal (liftEnv idOf envId) eSig)) ∧
      evalTracedFlopClkActive rootClkActive (liftEnv idOf envId) tf = (clkPinAct && ownEnAct))
    (hRstS : TracedResetSpecSound (buildDeclTable m) drvMap ci lane.rst tf.resetNet)
    (hPreS : TracedResetSpecSound (buildDeclTable m) drvMap ci lane.preset tf.presetNet)
    (hScS : match lane.scan, tf.scanNet with
      | none, none => True
      | some sc, some (seRoot, sePol, siSig) =>
        connBitSignal? (buildDeclTable m) ci sc.siPin 0 = some siSig ∧
        ∃ seSig, connBitSignal? (buildDeclTable m) ci sc.sePin 0 = some seSig ∧
          ∀ env, ResetNetActive drvMap env seSig sc.sePol
            (sePol.isActive (evalSignal env seRoot))
      | _, _ => False)
    (hMatch : ElabFlopMatchesTraced nl idOf tf f) :
    let dt := buildDeclTable m
    let envBit := liftEnv idOf envId
    ∃ clkAct seAct rstAct setAct : Bool,
      ClockNetActive drvMap rootClkActive envBit clkSig spec.clkPol clkAct ∧
      (match lane.scan with
       | none => seAct = false
       | some sc => ∃ seSig, connBitSignal? dt ci sc.sePin 0 = some seSig ∧
           ResetNetActive drvMap envBit seSig sc.sePol seAct) ∧
      (match lane.rst.pin with
       | none => rstAct = false
       | some rp => ∃ rSig, connBitSignal? dt ci rp 0 = some rSig ∧
           ResetNetActive drvMap envBit rSig lane.rst.pol rstAct) ∧
      (match lane.preset.pin with
       | none => setAct = false
       | some pp => ∃ pSig, connBitSignal? dt ci pp 0 = some pSig ∧
           ResetNetActive drvMap envBit pSig lane.preset.pol setAct) ∧
      let enAct := match lane.en with
        | none => true
        | some en => match connBitSignal? dt ci en.pin 0 with
          | some eSig => en.pol.isActive (evalSignal envBit eSig)
          | none => false
      let siVal := match lane.scan with
        | none => false
        | some sc => match connBitSignal? dt ci sc.siPin 0 with
          | some siSig => evalSignal envBit siSig
          | none => false
      evalFlopNext clkRootAct envId f curQ =
        rawDffLaneNext clkAct enAct seAct rstAct setAct
          (evalSignal envBit dSig) siVal (envBit qNb) lane := by
  let dt := buildDeclTable m
  let envBit := liftEnv idOf envId
  obtain ⟨clkPinAct, ownEnAct, hClkNet, hOwnEn, hClkProd⟩ := hClkTr
  have hEnMatch : ownEnAct = match lane.en with
      | none => true
      | some en => match connBitSignal? dt ci en.pin 0 with
        | some eSig => en.pol.isActive (evalSignal envBit eSig)
        | none => false := by
    cases hEnSpec : lane.en with
    | none => simpa [hEnSpec] using hOwnEn
    | some en =>
      simp only [hEnSpec] at hOwnEn ⊢
      obtain ⟨eSig, hConn, hEq⟩ := hOwnEn
      rw [hConn]; exact hEq
  -- Resolve scan activation & data input
  have hScanRes : ∃ seAct : Bool,
      (match lane.scan with
       | none => seAct = false
       | some sc => ∃ seSig, connBitSignal? dt ci sc.sePin 0 = some seSig ∧
           ResetNetActive drvMap envBit seSig sc.sePol seAct) ∧
      f.dSig.eval envId =
        (if seAct then
          (match lane.scan with
           | none => false
           | some sc => match connBitSignal? dt ci sc.siPin 0 with
             | some siSig => evalSignal envBit siSig
             | none => false)
         else evalSignal envBit dSig) := by
    cases hSc : lane.scan with
    | none =>
      cases hSn : tf.scanNet with
      | none =>
        refine ⟨false, rfl, ?_⟩
        have hd := hMatch.data_scan_eq
        simp only [hSn] at hd
        rw [hd, hdSig, liftSig_eval]; rfl
      | some _ => simp [hSc, hSn] at hScS
    | some sc =>
      cases hSn : tf.scanNet with
      | none => simp [hSc, hSn] at hScS
      | some p =>
        rcases p with ⟨seRoot, sePol, siSig⟩
        simp only [hSc, hSn] at hScS
        obtain ⟨hSiConn, seSig, hSeConn, hSeNet⟩ := hScS
        refine ⟨sePol.isActive (evalSignal envBit seRoot), ⟨seSig, hSeConn, hSeNet envBit⟩, ?_⟩
        have hd := hMatch.data_scan_eq
        simp only [hSn] at hd
        dsimp only
        rw [show connBitSignal? dt ci sc.siPin 0 = some siSig from hSiConn,
            ActivePol.isActive_eq_beq]
        cases hSeL : liftSig idOf seRoot with
        | const b =>
          simp only [hSeL] at hd
          have hSeVal : evalSignal envBit seRoot = b := by
            have := liftSig_eval idOf envId seRoot
            rw [hSeL] at this; exact this.symm
          rw [hd, hSeVal]
          cases (b == sePol.activeBool) <;> simp [hdSig, liftSig_eval, envBit]
        | net seId =>
          simp only [hSeL] at hd
          obtain ⟨muxId, hDNet, hMuxDrv⟩ := hd
          have hSeVal : evalSignal envBit seRoot = envId seId := by
            have := liftSig_eval idOf envId seRoot
            rw [hSeL] at this; exact this.symm
          rw [hDNet, NetSig.eval, hComb _ hMuxDrv]
          dsimp only [CombNetExpr.eval]
          rw [netSigToCombExpr_eval, netSigToCombExpr_eval, liftSig_eval, liftSig_eval,
            hdSig, hSeVal]
          cases hAct : sePol.activeBool <;> cases hEv : envId seId <;>
            simp [hEv, CombNetExpr.eval, envBit]
  -- Resolve reset activation
  have hRstRes : ∃ rstAct : Bool,
      (match lane.rst.pin with
       | none => rstAct = false
       | some rp => ∃ rSig, connBitSignal? dt ci rp 0 = some rSig ∧
           ResetNetActive drvMap envBit rSig lane.rst.pol rstAct) ∧
      (match f.rst.sig? with
       | none => false
       | some rs => rs.eval envId == f.rst.active) = rstAct ∧
      (lane.rst.kind ≠ .none → f.rst.resetVal = lane.rst.resetVal) := by
    have hRs := hRstS envBit
    have hRn := hMatch.rstNet_eq
    cases hRk : lane.rst.kind with
    | none =>
      cases hNet : tf.resetNet with
      | none =>
        cases hRp : lane.rst.pin with
        | none =>
          simp only [hNet] at hRn
          exact ⟨false, rfl, by simp [hRn], fun h => absurd rfl h⟩
        | some rp =>
          exact absurd (hRstNonePin hRk) (by simp [hRp])
      | some _ =>
        have hP0 := hRstNonePin hRk
        simp [hRk, hP0, hNet] at hRs
    | sync | async =>
      cases hRp : lane.rst.pin with
      | none =>
        cases hNet : tf.resetNet <;> simp [hRk, hRp, hNet] at hRs
      | some rp =>
        cases hNet : tf.resetNet with
        | none => simp [hRk, hRp, hNet] at hRs
        | some p =>
          rcases p with ⟨rRoot, rPol, rVal⟩
          simp only [hRk, hRp, hNet] at hRs hRn
          obtain ⟨hValEq, rSig, hReq, hAct⟩ := hRs
          have hConn := requirePortSignal_bit0_implies_connBitSignal? dt ci rp rSig hReq
          refine ⟨rPol.isActive (evalSignal envBit rRoot), ⟨rSig, hConn, hAct⟩, ?_,
            fun _ => hRn.2.2.trans hValEq⟩
          rw [hRn.1, hRn.2.1]
          simp only [liftSig_eval, ActivePol.isActive_eq_beq]
          rfl
  -- Resolve preset activation
  have hPreRes : ∃ setAct : Bool,
      (match lane.preset.pin with
       | none => setAct = false
       | some pp => ∃ pSig, connBitSignal? dt ci pp 0 = some pSig ∧
           ResetNetActive drvMap envBit pSig lane.preset.pol setAct) ∧
      (match f.rst.setSig? with
       | none => false
       | some ss => ss.eval envId == f.rst.setActive) = setAct ∧
      (lane.preset.kind ≠ .none → f.rst.setVal = lane.preset.resetVal) := by
    have hPs := hPreS envBit
    have hPn := hMatch.setNet_eq
    cases hPk : lane.preset.kind with
    | none =>
      cases hNet : tf.presetNet with
      | none =>
        cases hPp : lane.preset.pin with
        | none =>
          simp only [hNet] at hPn
          exact ⟨false, rfl, by simp [hPn], fun h => absurd rfl h⟩
        | some _ =>
          exact absurd (hPreNonePin hPk) (by simp [hPp])
      | some _ =>
        have hP0 := hPreNonePin hPk
        simp [hPk, hP0, hNet] at hPs
    | sync | async =>
      cases hPp : lane.preset.pin with
      | none =>
        cases hNet : tf.presetNet <;> simp [hPk, hPp, hNet] at hPs
      | some pp =>
        cases hNet : tf.presetNet with
        | none => simp [hPk, hPp, hNet] at hPs
        | some p =>
          rcases p with ⟨pRoot, pPol, pVal⟩
          simp only [hPk, hPp, hNet] at hPs hPn
          obtain ⟨hValEq, pSig, hReq, hAct⟩ := hPs
          have hConn := requirePortSignal_bit0_implies_connBitSignal? dt ci pp pSig hReq
          refine ⟨pPol.isActive (evalSignal envBit pRoot), ⟨pSig, hConn, hAct⟩, ?_,
            fun _ => hPn.2.2.trans hValEq⟩
          rw [hPn.1, hPn.2.1]
          simp only [liftSig_eval, ActivePol.isActive_eq_beq]
          rfl
  -- Assemble all components
  obtain ⟨seAct, hSeSpec, hDataEq⟩ := hScanRes
  obtain ⟨rstAct, hRstSpec, hRstEval, hRstValImp⟩ := hRstRes
  obtain ⟨setAct, hSetSpec, hSetEval, hSetValImp⟩ := hPreRes
  refine ⟨clkPinAct, seAct, rstAct, setAct, hClkNet, hSeSpec, hRstSpec, hSetSpec, ?_⟩
  have hClkAll : (clkRootAct && f.enConds.all (ElabEnable.eval envId)) =
      (clkPinAct && ownEnAct) := by
    rw [hRootEq, hMatch.enConds_eq, evalElabEnables_lift_eq]
    exact hClkProd
  rw [← hEnMatch, hCurQ]
  have hRkEq : f.rst.kind = lane.rst.kind := hMatch.rstKind_eq.trans hRstKind
  have hSkEq : f.rst.setKind = lane.preset.kind := hMatch.setKind_eq.trans hPreKind
  subst rstAct; subst setAct
  unfold evalFlopNext rawDffLaneNext
  dsimp only
  rw [hRkEq, hSkEq, hDataEq, hClkAll]
  cases hRk : lane.rst.kind <;> cases hPk : lane.preset.kind <;>
    simp [hRstValImp, hSetValImp, hRk, hPk, envBit, liftEnv] <;> rfl

end

/-! ## 3. Core Bridge Theorems: `ElabReactiveRound` → `RawNetlistReactiveRound` -/

public section

/-- **Single-Clock Elaboration-to-Raw Reactive Bridge (`<= std3`):**
Given `ElabMatchesRaw m lib drvMap nl idOf` and `checkSourcesWf nl = true`, ANY single-clock
`ElabReactiveRound nl clkActive inp st envId st' out` induces a valid **`RawNetlistReactiveRound`**
on the original raw structural Verilog AST `(m, lib)` with `envBit := liftEnv idOf envId` and
`nextQ := inducedNextQ nl idOf envId st'`. -/
theorem elabReactiveRound_implies_rawReactiveRound
    {m : NetlistModule} {lib : CellLib} {drvMap : Std.HashMap NetBit TraceDriver}
    {nl : ElabNetlist} {idOf : NetBit → NetId}
    (hsrc : checkSourcesWf nl = true)
    (hMatch : ElabMatchesRaw m lib drvMap nl idOf)
    {clkActive : Bool} {inp : Bits nl.piIds.size} {st : Bits nl.flops.size}
    {envId : NetId → Bool} {st' : Bits nl.flops.size} {out : Bits nl.poSigs.size}
    (hRnd : ElabReactiveRound nl clkActive inp st envId st' out) :
    RawNetlistReactiveRound m lib drvMap (fun _ _ => clkActive)
      (liftEnv idOf envId) (inducedNextQ nl idOf envId st') := by
  refine
    { assign_eq := ?_
    , comb_eq := ?_
    , dff_eq := ?_ }
  · intro a ha dt lhsSigs rhsSigs hL hR
    obtain ⟨hLen, hZip⟩ := hMatch.assign_drivers a ha lhsSigs rhsSigs hL hR
    refine list_map_eq_of_zip_eq (evalSignal (liftEnv idOf envId)) lhsSigs rhsSigs hLen ?_
    intro p hp
    have hP := hZip p hp
    cases h1 : p.1 with
    | const b =>
      simp only [h1] at hP
      rw [hP]
    | net lnb =>
      simp only [h1] at hP
      have hEq := hRnd.comb_eq _ hP
      rw [netSigToCombExpr_eval, liftSig_eval] at hEq
      exact hEq
  · intro ci hci spec hSpec dt pinEnv outPair hOut outSig hOutConn
    obtain ⟨outNb, pinMap, ce, rfl, hPins, hSubst, hDrv⟩ :=
      hMatch.comb_drivers ci hci spec hSpec outPair hOut outSig hOutConn
    have hEq := hRnd.comb_eq _ hDrv
    rw [substCombExprPins_eval pinMap outPair.2 ce envId hSubst] at hEq
    change envId (idOf outNb) = _
    rw [hEq]
    apply combExpr_eval_congr
    intro p hp
    have hP := hPins p hp
    dsimp only [pinEnv, dt]
    cases hc : connBitSignal? (buildDeclTable m) ci p 0 with
    | none => simp [hc] at hP; simp [hP]
    | some s => simp [hc] at hP; simp [hP, liftSig_eval]
  · intro ci hci spec hSpec dt clkSig hClk lane hLane dSig qNb hD hQ
    obtain ⟨hRstNone, hPreNone, j, tf, hdSig, hqBit, hRstK, hPreK, hClkTr, hRstS, hPreS, hScS,
      hFlopM⟩ := hMatch.dff_lanes ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
    have hQid : nl.flops[j].qId = idOf qNb := hqBit ▸ hFlopM.qId_eq
    have hNextEq : inducedNextQ nl idOf envId st' qNb =
        evalFlopNext clkActive envId nl.flops[j] (st j) := by
      rw [inducedNextQ_at_flop hsrc idOf envId st' j qNb hQid, hRnd.next_eq j]
    have hCurQ : st j = envId (idOf qNb) := by
      rw [← hRnd.state_eq j, hQid]
    rw [hNextEq]
    exact elabFlop_matches_rawDffLane hRnd.comb_eq rfl hCurQ hdSig hRstK hPreK
      hRstNone hPreNone (hClkTr (fun _ _ => clkActive) (liftEnv idOf envId)) hRstS hPreS hScS hFlopM

/-- **Multi-Clock Elaboration-to-Raw Reactive Bridge (`<= std3`):**
Given `ElabMatchesRaw m lib drvMap nl idOf` and `checkSourcesWf nl = true`, ANY multi-clock
`ElabDomainReactiveRound nl domains clkTicks inp st envId st' out` induces a valid
**`RawNetlistReactiveRound`** with `rootClkActive := domainRootClkActive idOf domains clkTicks`. -/
theorem elabDomainReactiveRound_implies_rawReactiveRound
    {m : NetlistModule} {lib : CellLib} {drvMap : Std.HashMap NetBit TraceDriver}
    {nl : ElabNetlist} {idOf : NetBit → NetId}
    (hsrc : checkSourcesWf nl = true)
    (hMatch : ElabMatchesRaw m lib drvMap nl idOf)
    {domains : Array ClockDomain} {clkTicks : Bits domains.size}
    {inp : Bits nl.piIds.size} {st : Bits nl.flops.size}
    {envId : NetId → Bool} {st' : Bits nl.flops.size} {out : Bits nl.poSigs.size}
    (hRnd : ElabDomainReactiveRound nl domains clkTicks inp st envId st' out) :
    RawNetlistReactiveRound m lib drvMap (domainRootClkActive idOf domains clkTicks)
      (liftEnv idOf envId) (inducedNextQ nl idOf envId st') := by
  refine
    { assign_eq := ?_
    , comb_eq := ?_
    , dff_eq := ?_ }
  · intro a ha dt lhsSigs rhsSigs hL hR
    obtain ⟨hLen, hZip⟩ := hMatch.assign_drivers a ha lhsSigs rhsSigs hL hR
    refine list_map_eq_of_zip_eq (evalSignal (liftEnv idOf envId)) lhsSigs rhsSigs hLen ?_
    intro p hp
    have hP := hZip p hp
    cases h1 : p.1 with
    | const b => simp only [h1] at hP; rw [hP]
    | net lnb =>
      simp only [h1] at hP
      have hEq := hRnd.comb_eq _ hP
      rw [netSigToCombExpr_eval, liftSig_eval] at hEq
      exact hEq
  · intro ci hci spec hSpec dt pinEnv outPair hOut outSig hOutConn
    obtain ⟨outNb, pinMap, ce, rfl, hPins, hSubst, hDrv⟩ :=
      hMatch.comb_drivers ci hci spec hSpec outPair hOut outSig hOutConn
    have hEq := hRnd.comb_eq _ hDrv
    rw [substCombExprPins_eval pinMap outPair.2 ce envId hSubst] at hEq
    change envId (idOf outNb) = _
    rw [hEq]
    apply combExpr_eval_congr
    intro p hp
    have hP := hPins p hp
    dsimp only [pinEnv, dt]
    cases hc : connBitSignal? (buildDeclTable m) ci p 0 with
    | none => simp [hc] at hP; simp [hP]
    | some s => simp [hc] at hP; simp [hP, liftSig_eval]
  · intro ci hci spec hSpec dt clkSig hClk lane hLane dSig qNb hD hQ
    obtain ⟨hRstNone, hPreNone, j, tf, hdSig, hqBit, hRstK, hPreK, hClkTr, hRstS, hPreS, hScS,
      hFlopM⟩ := hMatch.dff_lanes ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
    have hQid : nl.flops[j].qId = idOf qNb := hqBit ▸ hFlopM.qId_eq
    have hNextEq : inducedNextQ nl idOf envId st' qNb =
        evalFlopNext (ElabNetlist.domainTick domains clkTicks nl.flops[j])
          envId nl.flops[j] (st j) := by
      rw [inducedNextQ_at_flop hsrc idOf envId st' j qNb hQid, hRnd.next_eq j]
    have hCurQ : st j = envId (idOf qNb) := by
      rw [← hRnd.state_eq j, hQid]
    have hDomEq := domainTick_eq_domainRootClkActive idOf domains clkTicks nl.flops[j]
      tf.rootClock tf.polarity hFlopM.rootClock_eq hFlopM.clkPol_eq
    rw [hNextEq]
    exact elabFlop_matches_rawDffLane hRnd.comb_eq hDomEq hCurQ hdSig hRstK hPreK
      hRstNone hPreNone
      (hClkTr (domainRootClkActive idOf domains clkTicks) (liftEnv idOf envId))
      hRstS hPreS hScS hFlopM

/-- **End-to-End `lowerNetlist` Raw-Verilog Reactive Soundness (`<= std3`):**
Whenever `lowerNetlist m lib = .ok lc` and `ElabMatchesRaw m lib drvMap lc.elabNet idOf`, the
lowered sequential circuit `lc.toSeqCircuit` agrees bit-for-bit with a valid
**`RawNetlistReactiveRound`** directly on the raw structural Verilog AST `(m, lib)` for every
input `inp` and state `st` (and every flop's `nextQ` matches `lc.toSeqCircuit.nextState inp st`). -/
theorem lowerNetlist_rawReactive_sound (m : NetlistModule) (lib : CellLib)
    (drvMap : Std.HashMap NetBit TraceDriver) (lc : LoweredCircuit)
    (idOf : NetBit → NetId)
    (hLow : lowerNetlist m lib = .ok lc)
    (hMatch : ElabMatchesRaw m lib drvMap lc.elabNet idOf) :
    lc.aig.Wf ∧
    ∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size),
      let envId := evalDrivers (initEnv lc.elabNet inp st) lc.elabNet.drivers
      let st' := lc.toSeqCircuit.nextState inp st
      let out := lc.toSeqCircuit.outFn inp st
      RawNetlistReactiveRound m lib drvMap (fun _ _ => true)
        (liftEnv idOf envId) (inducedNextQ lc.elabNet idOf envId st') ∧
      (∀ i : Fin lc.elabNet.piIds.size, envId lc.elabNet.piIds[i] = inp i) ∧
      (∀ j : Fin lc.elabNet.flops.size, envId lc.elabNet.flops[j].qId = st j) ∧
      (∀ k : Fin lc.elabNet.poSigs.size, out k = lc.elabNet.poSigs[k].eval envId) := by
  have hWfParts := lowerNetlist_wf_parts hLow
  have hWf := hWfParts.1
  have hSrc : checkSourcesWf lc.elabNet = true := (checkElabWf_parts hWf).2.2.2.2.1
  have hReac := lowerNetlist_reactive_sound m lib lc hLow
  refine ⟨hReac.1, fun inp st => ?_⟩
  have hEx := elabReactiveRound_exists hWf true inp st
  obtain ⟨hNext, hOut⟩ := hReac.2 inp st _ _ _ hEx
  have hRaw := elabReactiveRound_implies_rawReactiveRound hSrc hMatch hEx
  refine ⟨hNext ▸ hRaw, hEx.pi_eq, hEx.state_eq, fun k => ?_⟩
  rw [hOut]
  exact hEx.out_eq k

/-- **End-to-End Multi-Clock `lowerNetlistDomains` Raw-Verilog Reactive Soundness (`<= std3`):**
Multi-clock counterpart of `lowerNetlist_rawReactive_sound`, matching `ldc.toSeqCircuit` directly
against `RawNetlistReactiveRound` under `domainRootClkActive idOf ldc.domains clkTicks`. -/
theorem lowerNetlistDomains_rawReactive_sound (m : NetlistModule) (lib : CellLib)
    (allowBB : Bool) (drvMap : Std.HashMap NetBit TraceDriver)
    (ldc : LoweredDomainCircuit) (idOf : NetBit → NetId)
    (hLow : lowerNetlistDomains m lib allowBB = .ok ldc)
    (hMatch : ElabMatchesRaw m lib drvMap ldc.elabNet idOf) :
    ldc.aig.Wf ∧
    ∀ (allIn : Bits (ldc.domains.size + ldc.elabNet.piIds.size))
      (st : Bits ldc.elabNet.flops.size),
      let (clkTicks, inp) := ldc.splitTicksIn allIn
      let envId := evalDrivers (initEnv ldc.elabNet inp st) ldc.elabNet.drivers
      let st' := ldc.toSeqCircuit.nextState allIn st
      let out := ldc.toSeqCircuit.outFn allIn st
      RawNetlistReactiveRound m lib drvMap (domainRootClkActive idOf ldc.domains clkTicks)
        (liftEnv idOf envId) (inducedNextQ ldc.elabNet idOf envId st') ∧
      (∀ i : Fin ldc.elabNet.piIds.size, envId ldc.elabNet.piIds[i] = inp i) ∧
      (∀ j : Fin ldc.elabNet.flops.size, envId ldc.elabNet.flops[j].qId = st j) ∧
      (∀ k : Fin ldc.elabNet.poSigs.size, out k = ldc.elabNet.poSigs[k].eval envId) := by
  have hReac := lowerNetlistDomains_reactive_sound m lib allowBB ldc hLow
  have hWf : checkElabWf ldc.elabNet = true := by
    unfold lowerNetlistDomains at hLow
    cases helab : elaborateModuleMultiClock m lib allowBB with
    | error e => simp [helab, bind, Except.bind] at hLow
    | ok er =>
      simp only [helab, bind, Except.bind] at hLow
      cases hlow : lowerElabToAigDomains er.1 er.1.clockDomains with
      | error e => simp [hlow] at hLow
      | ok res =>
        simp only [hlow, Except.ok.injEq] at hLow
        subst hLow
        unfold elaborateModuleMultiClock at helab
        cases hb : buildRawElabCore m lib allowBB true with
        | error e => simp [hb] at helab
        | ok p =>
          simp only [hb] at helab
          split at helab
          · next hwf =>
            simp only [Bool.and_eq_true] at hwf
            simp only [Except.ok.injEq] at helab
            rw [← helab]
            exact checkElabWfFast_implies_checkElabWf p.1 hwf.1
          · cases helab
  have hSrc : checkSourcesWf ldc.elabNet = true := (checkElabWf_parts hWf).2.2.2.2.1
  refine ⟨hReac.1, fun allIn st => ?_⟩
  let p := ldc.splitTicksIn allIn
  have hEx := elabDomainReactiveRound_exists hWf ldc.domains p.1 p.2 st
  obtain ⟨hNext, hOut⟩ := hReac.2 allIn st _ _ _ hEx
  have hRaw := elabDomainReactiveRound_implies_rawReactiveRound hSrc hMatch hEx
  refine ⟨hNext ▸ hRaw, hEx.pi_eq, hEx.state_eq, fun k => ?_⟩
  rw [hOut]
  exact hEx.out_eq k

end

/-! ## 4. Executable Decidable Structural Witness Checker (`checkElabMatchesRaw`) -/

@[expose] public section

/-- Build a `pinMap` from raw cell instance `ci` for `pins` using `connBitSignal?` and `idOf`. -/
def buildPinMap (dt : NetDeclTable) (ci : CellInst) (idOf : NetBit → NetId)
    (pins : List String) : Std.HashMap String NetSig :=
  pins.foldl (fun mp p =>
    match connBitSignal? dt ci p 0 with
    | some s => mp.insert p (liftSig idOf s)
    | none   => mp) {}

/-- Check that every `AssignStmt` in `m.assigns` has matching wire-copy drivers in `nl.drivers`. -/
def checkAssignMatchesRaw (m : NetlistModule) (nl : ElabNetlist) (idOf : NetBit → NetId) : Bool :=
  let dt := buildDeclTable m
  m.assigns.all fun a =>
    match flattenExpr dt a.lhs, flattenExpr dt a.rhs with
    | .ok lhsSigs, .ok rhsSigs =>
      lhsSigs.length == rhsSigs.length &&
      (lhsSigs.zip rhsSigs).all fun (l, r) =>
        match l with
        | .net lnb => nl.drivers.contains
            { outId := idOf lnb, expr := netSigToCombExpr (liftSig idOf r) }
        | .const b => r == .const b
    | _, _ => true

/-- Check that every combinational cell output in `m.insts` has its substituted driver in
`nl.drivers`. -/
def checkCombInstMatchesRaw (m : NetlistModule) (lib : CellLib) (nl : ElabNetlist)
    (idOf : NetBit → NetId) : Bool :=
  let dt := buildDeclTable m
  m.insts.all fun ci =>
    match lib.lookup ci.cellType with
    | some (.comb spec) =>
      spec.outputs.all fun outPair =>
        match connBitSignal? dt ci outPair.1 0 with
        | none => true
        | some (.const _) => false
        | some (.net outNb) =>
          let pinMap := buildPinMap dt ci idOf outPair.2.pins
          let pinsOk := outPair.2.pins.all fun p =>
            match connBitSignal? dt ci p 0 with
            | some s => pinMap.get? p == some (liftSig idOf s)
            | none   => pinMap.get? p == none
          pinsOk &&
          match substCombExprPins pinMap outPair.2 with
          | .ok ce => nl.drivers.contains { outId := idOf outNb, expr := ce }
          | .error _ => false
    | _ => true

/-- Check that elaborated flop `f` matches traced flop `tf` under `idOf`. -/
def checkElabFlopMatchesTraced (nl : ElabNetlist) (idOf : NetBit → NetId)
    (tf : TracedFlop) (f : ElabFlop) : Bool :=
  f.qId == idOf tf.qBit &&
  f.rootClock == liftSig idOf tf.rootClock &&
  f.clkPol == tf.polarity &&
  f.enConds == tf.effEnables.map (liftEnableCond idOf) &&
  f.rst.kind == tf.resetKind &&
  (match tf.resetNet with
   | none => f.rst.sig? == none
   | some (rRoot, rPol, rVal) =>
     f.rst.sig? == some (liftSig idOf rRoot) &&
     f.rst.active == rPol.activeBool &&
     f.rst.resetVal == rVal) &&
  f.rst.setKind == tf.presetKind &&
  (match tf.presetNet with
   | none => f.rst.setSig? == none
   | some (pRoot, pPol, pVal) =>
     f.rst.setSig? == some (liftSig idOf pRoot) &&
     f.rst.setActive == pPol.activeBool &&
     f.rst.setVal == pVal) &&
  (match tf.scanNet with
   | none => f.dSig == liftSig idOf tf.dSig
   | some (seRoot, sePol, siSig) =>
     match liftSig idOf seRoot with
     | .const b =>
       f.dSig == (if b == sePol.activeBool then liftSig idOf siSig else liftSig idOf tf.dSig)
     | .net seId =>
       match f.dSig with
       | .net muxId =>
         nl.drivers.contains
           { outId := muxId
           , expr := .ite (if sePol.activeBool then .net seId else .not (.net seId))
               (netSigToCombExpr (liftSig idOf siSig))
               (netSigToCombExpr (liftSig idOf tf.dSig)) }
       | .const _ => false)

/-- Check that every DFF lane in `m.insts` is witnessed by a matching `(tf ∈ report.flops,
nl.flops[j])` pair. -/
def checkDffMatchesRaw (m : NetlistModule) (lib : CellLib) (nl : ElabNetlist)
    (report : ClockTraceReport) (idOf : NetBit → NetId) : Bool :=
  let dt := buildDeclTable m
  m.insts.all fun ci =>
    match lib.lookup ci.cellType with
    | some (.dff spec) =>
      match connBitSignal? dt ci spec.clkPin 0 with
      | none => true
      | some _clkSig =>
        spec.lanes.all fun lane =>
          match connBitSignal? dt ci lane.dPin lane.dBit,
                connBitSignal? dt ci lane.qPin lane.qBit with
          | some dSig, some (.net qNb) =>
            (lane.rst.kind != .none || lane.rst.pin.isNone) &&
            (lane.preset.kind != .none || lane.preset.pin.isNone) &&
            report.flops.any fun tf =>
              tf.instName == ci.instName &&
              tf.cellType == ci.cellType &&
              tf.dSig == dSig &&
              tf.qBit == qNb &&
              tf.resetKind == lane.rst.kind &&
              tf.presetKind == lane.preset.kind &&
              (match lane.scan, tf.scanNet with
               | none, none => true
               | some sc, some (_, _, siSig) =>
                 connBitSignal? dt ci sc.siPin 0 == some siSig &&
                 (connBitSignal? dt ci sc.sePin 0).isSome
               | _, _ => false) &&
              -- Ensure `TracedFlopSound`'s `(inst, lane)` uniquely identifies `(ci, lane)`
              ((m.insts.filter (·.instName == ci.instName)).length == 1) &&
              (spec.lanes.length == 1) &&
              (nl.flops.toList.any fun f => checkElabFlopMatchesTraced nl idOf tf f)
          | _, _ => true
    | _ => true

/-- Complete decidable structural correspondence validator (`assign`s + combinational cells +
traced DFF lanes). -/
def checkElabMatchesRaw (m : NetlistModule) (lib : CellLib) (nl : ElabNetlist)
    (report : ClockTraceReport) (idOf : NetBit → NetId) : Bool :=
  checkAssignMatchesRaw m nl idOf &&
  checkCombInstMatchesRaw m lib nl idOf &&
  checkDffMatchesRaw m lib nl report idOf

end

public section

private theorem checkElabFlopMatchesTraced_sound {nl : ElabNetlist} {idOf : NetBit → NetId}
    {tf : TracedFlop} {f : ElabFlop}
    (h : checkElabFlopMatchesTraced nl idOf tf f = true) :
    ElabFlopMatchesTraced nl idOf tf f := by
  unfold checkElabFlopMatchesTraced at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, hrc⟩, hpol⟩, hen⟩, hrk⟩, hrn⟩, hpk⟩, hpn⟩, hds⟩ := h
  refine ⟨hq, hrc, hpol, hen, hrk, ?_, hpk, ?_, ?_⟩
  · cases hR : tf.resetNet with
    | none => simpa [hR] using hrn
    | some p =>
      rcases p with ⟨rRoot, rPol, rVal⟩
      simp only [hR, Bool.and_eq_true, beq_iff_eq] at hrn
      exact ⟨hrn.1.1, hrn.1.2, hrn.2⟩
  · cases hP : tf.presetNet with
    | none => simpa [hP] using hpn
    | some p =>
      rcases p with ⟨pRoot, pPol, pVal⟩
      simp only [hP, Bool.and_eq_true, beq_iff_eq] at hpn
      exact ⟨hpn.1.1, hpn.1.2, hpn.2⟩
  · cases hS : tf.scanNet with
    | none => simpa [hS] using hds
    | some p =>
      rcases p with ⟨seRoot, sePol, siSig⟩
      simp only [hS] at hds
      cases hSe : liftSig idOf seRoot with
      | const b => simpa [hSe, beq_iff_eq] using hds
      | net seId =>
        simp only [hSe] at hds ⊢
        cases hFd : f.dSig with
        | const _ => simp [hFd] at hds
        | net muxId =>
          simp only [hFd, List.contains_iff_mem] at hds
          exact ⟨muxId, rfl, hds⟩

/-- **Soundness of Decidable Structural Validator (`<= std3`):**
Composes `checkElabMatchesRaw` with `ClockTraceProofs.clockTrace_sound` to produce a full
`ElabMatchesRaw` witness for any module whose clock trace and structural check succeed. -/
theorem checkElabMatchesRaw_sound {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport} {idOf : NetBit → NetId}
    (hTr : traceModuleClocks m lib = .ok report)
    (hChk : checkElabMatchesRaw m lib nl report idOf = true) :
    ∃ drvMap : Std.HashMap NetBit TraceDriver,
      buildTraceDriverMap m lib = .ok drvMap ∧
      ElabMatchesRaw m lib drvMap nl idOf := by
  obtain ⟨drvMap, hMap, hFlopsSound⟩ := clockTrace_sound m lib report hTr
  unfold checkElabMatchesRaw at hChk
  simp only [Bool.and_eq_true] at hChk
  obtain ⟨⟨hAsg, hComb⟩, hDff⟩ := hChk
  refine ⟨drvMap, hMap, ?_⟩
  refine
    { assign_drivers := ?_
    , comb_drivers := ?_
    , dff_lanes := ?_ }
  · intro a ha lhsSigs rhsSigs hL hR
    have haB := List.all_eq_true.mp hAsg a ha
    simp only [hL, hR, Bool.and_eq_true, beq_iff_eq] at haB
    refine ⟨haB.1, fun p hp => ?_⟩
    have hpB := List.all_eq_true.mp haB.2 p hp
    cases h1 : p.1 with
    | net lnb =>
      simp only [h1, List.contains_iff_mem] at hpB
      exact hpB
    | const b =>
      simp only [h1, beq_iff_eq] at hpB
      exact hpB
  · intro ci hci spec hSpec outPair hOut outSig hOutConn
    have hciB := List.all_eq_true.mp hComb ci hci
    simp only [hSpec] at hciB
    have hoB := List.all_eq_true.mp hciB outPair hOut
    simp only [hOutConn] at hoB
    cases hOs : outSig with
    | const _ => simp [hOs] at hoB
    | net outNb =>
      simp only [hOs, Bool.and_eq_true] at hoB
      obtain ⟨hPinsB, hSubstB⟩ := hoB
      let pinMap := buildPinMap (buildDeclTable m) ci idOf outPair.2.pins
      cases hSub : substCombExprPins pinMap outPair.2 with
      | error _ => simp [pinMap, hSub] at hSubstB
      | ok ce =>
        simp only [pinMap, hSub, List.contains_iff_mem] at hSubstB
        refine ⟨outNb, pinMap, ce, rfl, fun p hp => ?_, hSub, hSubstB⟩
        have hpB := List.all_eq_true.mp hPinsB p hp
        cases hc : connBitSignal? (buildDeclTable m) ci p 0 with
        | none => simpa [hc, beq_iff_eq] using hpB
        | some s => simpa [hc, beq_iff_eq] using hpB
  · intro ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
    have hciB := List.all_eq_true.mp hDff ci hci
    simp only [hSpec, hClk] at hciB
    have hlB := List.all_eq_true.mp hciB lane hLane
    simp only [hD, hQ, Bool.and_eq_true] at hlB
    obtain ⟨⟨hRstN, hPreN⟩, hTfAny⟩ := hlB
    have hRstNone : lane.rst.kind = .none → lane.rst.pin = none := by
      intro hk; simp [hk] at hRstN; exact hRstN
    have hPreNone : lane.preset.kind = .none → lane.preset.pin = none := by
      intro hk; simp [hk] at hPreN; exact hPreN
    obtain ⟨tf, hTfMem, hTfOk⟩ := List.any_eq_true.mp hTfAny
    simp only [Bool.and_eq_true, beq_iff_eq] at hTfOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInm, hCtp⟩, hdEq⟩, hqEq⟩, hrkEq⟩, hpkEq⟩, hScChk⟩, hUniqInst⟩,
      hSingleLane⟩, hFlopAny⟩ := hTfOk
    obtain ⟨f, hfMem, hfChk⟩ := List.any_eq_true.mp hFlopAny
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hfMem
    have hIdxSz : idx < nl.flops.size := by simpa using hIdxLt
    have hFlopEq : nl.flops[idx]'hIdxSz = f := by simpa using hIdxEq
    -- Match `TracedFlopSound` to this exact `(ci, spec, lane)`
    have hSnd := hFlopsSound tf hTfMem
    obtain ⟨inst', spec', lane', clkSig', hInstMem', hLk', hNm', _, hLaneMem',
      _, _, hClkReq', hClkSem', hRstS', hPreS', hScS'⟩ := hSnd
    have hInstEq : inst' = ci := by
      have hMem1 : inst' ∈ m.insts.filter (·.instName == ci.instName) :=
        List.mem_filter.mpr ⟨hInstMem', beq_iff_eq.mpr (hNm'.trans hInm)⟩
      have hMem2 : ci ∈ m.insts.filter (·.instName == ci.instName) :=
        List.mem_filter.mpr ⟨hci, beq_iff_eq.mpr rfl⟩
      cases hF : m.insts.filter (·.instName == ci.instName) with
      | nil => simp [hF] at hMem1
      | cons a tl =>
        cases tl with
        | cons _ _ => simp [hF] at hUniqInst
        | nil =>
          simp only [hF, List.mem_singleton] at hMem1 hMem2
          exact hMem1.trans hMem2.symm
    subst inst'
    rw [hSpec, Option.some.injEq, CellKind.dff.injEq] at hLk'
    subst spec'
    have hLaneEq : lane' = lane := by
      cases hLs : spec.lanes with
      | nil => simp [hLs] at hLane
      | cons l0 tl =>
        cases tl with
        | cons _ _ => simp [hLs] at hSingleLane
        | nil =>
          simp only [hLs, List.mem_singleton] at hLane hLaneMem'
          exact hLaneMem'.trans hLane.symm
    subst lane'
    have hClkEq : clkSig' = clkSig := by
      have hC' := requirePortSignal_bit0_implies_connBitSignal?
        (buildDeclTable m) ci spec.clkPin clkSig' hClkReq'
      rw [hClk, Option.some.injEq] at hC'
      exact hC'.symm
    subst clkSig'
    refine ⟨hRstNone, hPreNone, ⟨idx, hIdxSz⟩, tf, hdEq, hqEq, hrkEq, hpkEq, ?_, hRstS', hPreS',
      ?_, hFlopEq.symm ▸ checkElabFlopMatchesTraced_sound hfChk⟩
    · intro rootClkActive env
      obtain ⟨clkPinAct, ownEnAct, hCNA, hOwn, hEq⟩ := hClkSem' rootClkActive env
      refine ⟨clkPinAct, ownEnAct, hCNA, ?_, hEq⟩
      cases hEn : lane.en with
      | none => simpa [hEn] using hOwn
      | some es =>
        simp only [hEn] at hOwn ⊢
        obtain ⟨eSig, hReq, hAct⟩ := hOwn
        exact ⟨eSig, requirePortSignal_bit0_implies_connBitSignal?
          (buildDeclTable m) ci es.pin eSig hReq, hAct⟩
    · cases hSc : lane.scan with
      | none =>
        cases hSn : tf.scanNet with
        | none => trivial
        | some _ => simp [hSc, hSn] at hScChk
      | some sc =>
        cases hSn : tf.scanNet with
        | none => simp [hSc, hSn] at hScChk
        | some p =>
          rcases p with ⟨seRoot, sePol, siSig⟩
          simp only [hSc, hSn, Bool.and_eq_true, beq_iff_eq] at hScChk
          have hSe0 := hScS' (fun _ => false)
          simp only [hSc, hSn] at hSe0
          obtain ⟨_, seSig, hSeReq, _⟩ := hSe0
          have hSeConn := requirePortSignal_bit0_implies_connBitSignal?
            (buildDeclTable m) ci sc.sePin seSig hSeReq
          refine ⟨hScChk.1, seSig, hSeConn, fun env => ?_⟩
          have hSeE := hScS' env
          simp only [hSc, hSn] at hSeE
          obtain ⟨_, seSig2, hSeReq2, hAct2⟩ := hSeE
          have hSeConn2 := requirePortSignal_bit0_implies_connBitSignal?
            (buildDeclTable m) ci sc.sePin seSig2 hSeReq2
          rw [hSeConn, Option.some.injEq] at hSeConn2
          exact hSeConn2 ▸ hAct2

/-- **One-Shot Checked End-to-End `lowerNetlist` Raw-Verilog Soundness (`<= std3`):**
For any module `m`, library `lib`, lowered circuit `lc`, clock-trace report `report`, and net map
`idOf`, passing `checkElabMatchesRaw m lib lc.elabNet report idOf = true` certifies directly that
`lc.toSeqCircuit` agrees bit-for-bit with a valid **`RawNetlistReactiveRound`** on `(m, lib)`. -/
theorem lowerNetlist_checked_rawReactive_sound (m : NetlistModule) (lib : CellLib)
    (lc : LoweredCircuit) (report : ClockTraceReport) (idOf : NetBit → NetId)
    (hLow : lowerNetlist m lib = .ok lc)
    (hTr : traceModuleClocks m lib = .ok report)
    (hChk : checkElabMatchesRaw m lib lc.elabNet report idOf = true) :
    lc.aig.Wf ∧
    ∃ drvMap : Std.HashMap NetBit TraceDriver,
      buildTraceDriverMap m lib = .ok drvMap ∧
      ∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size),
        let envId := evalDrivers (initEnv lc.elabNet inp st) lc.elabNet.drivers
        let st' := lc.toSeqCircuit.nextState inp st
        let out := lc.toSeqCircuit.outFn inp st
        RawNetlistReactiveRound m lib drvMap (fun _ _ => true)
          (liftEnv idOf envId) (inducedNextQ lc.elabNet idOf envId st') ∧
        (∀ i : Fin lc.elabNet.piIds.size, envId lc.elabNet.piIds[i] = inp i) ∧
        (∀ j : Fin lc.elabNet.flops.size, envId lc.elabNet.flops[j].qId = st j) ∧
        (∀ k : Fin lc.elabNet.poSigs.size, out k = lc.elabNet.poSigs[k].eval envId) := by
  obtain ⟨drvMap, hMap, hMatch⟩ := checkElabMatchesRaw_sound hTr hChk
  obtain ⟨hWf, hRounds⟩ := lowerNetlist_rawReactive_sound m lib drvMap lc idOf hLow hMatch
  exact ⟨hWf, drvMap, hMap, hRounds⟩

end

/-! ## 5. Concrete Parsed Structural Verilog End-to-End Example (`<= std3`) -/

@[expose] public section

/-- Concrete 2-gate (`AN2` + `INV`) + 1-DFF (`DFF_ARST`) structural Verilog module parsed directly
by `parseModule`. -/
def demoReactiveVerilog : String :=
  "module demo_reactive (clk, rst, a, b, y);\n" ++
  "  input clk;\n" ++
  "  input rst;\n" ++
  "  input a;\n" ++
  "  input b;\n" ++
  "  output y;\n" ++
  "  wire w_and;\n" ++
  "  wire w_inv;\n" ++
  "  wire q;\n" ++
  "  AN2 u_and (.A(a), .B(b), .Y(w_and));\n" ++
  "  INV u_inv (.A(w_and), .Y(w_inv));\n" ++
  "  DFF_ARST u_ff (.CLK(clk), .RST(rst), .D(w_inv), .Q(q));\n" ++
  "  assign y = q;\n" ++
  "endmodule\n"

/-- Minimal standard cell library (`AN2`, `INV`, `DFF_ARST`) for `demoReactiveVerilog`. -/
def demoReactiveLib : CellLib :=
  CellLib.ofList
    [ ("AN2", .comb { inputs := ["A", "B"], outputs := [("Y", .and (.pin "A") (.pin "B"))] })
    , ("INV", .comb { inputs := ["A"], outputs := [("Y", .not (.pin "A"))] })
    , ("DFF_ARST", .dff
        { clkPin := "CLK", clkPol := .posedge
        , lanes := [{ dPin := "D", qPin := "Q"
                    , rst := { kind := .async, pin := some "RST", pol := .high
                             , resetVal := false } }] }) ]

/-- Concrete parsed AST of `demoReactiveVerilog` (verified against `parseModule` below). -/
def demoReactiveMod : NetlistModule :=
  { name := "demo_reactive"
  , ports := ["clk", "rst", "a", "b", "y"]
  , decls :=
      [ { dir := some .input, range := none, name := "clk" }
      , { dir := some .input, range := none, name := "rst" }
      , { dir := some .input, range := none, name := "a" }
      , { dir := some .input, range := none, name := "b" }
      , { dir := some .output, range := none, name := "y" }
      , { dir := none, range := none, name := "w_and" }
      , { dir := none, range := none, name := "w_inv" }
      , { dir := none, range := none, name := "q" } ]
  , assigns := [{ lhs := .ident "y", rhs := .ident "q" }]
  , insts :=
      [ { cellType := "AN2", instName := "u_and"
        , conns := [{ port := "A", expr := some (.ident "a") },
                    { port := "B", expr := some (.ident "b") },
                    { port := "Y", expr := some (.ident "w_and") }] }
      , { cellType := "INV", instName := "u_inv"
        , conns := [{ port := "A", expr := some (.ident "w_and") },
                    { port := "Y", expr := some (.ident "w_inv") }] }
      , { cellType := "DFF_ARST", instName := "u_ff"
        , conns := [{ port := "CLK", expr := some (.ident "clk") },
                    { port := "RST", expr := some (.ident "rst") },
                    { port := "D", expr := some (.ident "w_inv") },
                    { port := "Q", expr := some (.ident "q") }] } ]
  , isBlackbox := false }

/-- Elaborated `ElabNetlist` of `demoReactiveMod` (lowered below via `lowerElabToAig`). -/
def demoReactiveElab : ElabNetlist :=
  { numNets := 8
  , piIds := #[0, 1, 2, 3]
  , poSigs := #[.net 4]
  , flops :=
      #[{ instName := "u_ff", laneIdx := 0, qId := 5, dSig := .net 7, enConds := []
        , rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false
                 , setKind := .none, setSig? := none, setActive := true, setVal := true }
        , rootClock := .net 0, clkPol := .posedge }]
  , drivers :=
      [ { outId := 4, expr := .net 5 }
      , { outId := 6, expr := .and (.net 2) (.net 3) }
      , { outId := 7, expr := .not (.net 6) } ] }

/-- Net-ID assignment matching `collectModulePorts` + `assign` + `insts` + `flops` interning order
for `demoReactiveMod`: `clk=0, rst=1, a=2, b=3, y=4, q=5, w_and=6, w_inv=7`. -/
def demoReactiveIdOf (nb : NetBit) : NetId :=
  match nb.name with
  | "clk"   => 0
  | "rst"   => 1
  | "a"     => 2
  | "b"     => 3
  | "y"     => 4
  | "q"     => 5
  | "w_and" => 6
  | "w_inv" => 7
  | _       => 8

/-- Empty clock/reset trace driver map for `demoReactiveMod` (`clk` and `rst` are direct PIs). -/
def demoReactiveDrvMap : Std.HashMap NetBit TraceDriver := {}

end

#guard
  match parseModule demoReactiveVerilog with
  | .ok m => m == demoReactiveMod
  | .error _ => false

public section

private theorem demoReactive_elab_wf : checkElabWf demoReactiveElab = true := by
  decide

private theorem demoReactive_all_driven : checkAllNetsDriven demoReactiveElab = true := by
  decide

private theorem demoReactive_matches_raw :
    ElabMatchesRaw demoReactiveMod demoReactiveLib demoReactiveDrvMap
      demoReactiveElab demoReactiveIdOf := by
  have hDt_eq : buildDeclTable demoReactiveMod =
      ((((((((({} : NetDeclTable).insert
        "w_and" { dir := none, range := none, name := "w_and" }).insert
        "w_inv" { dir := none, range := none, name := "w_inv" }).insert
        "q" { dir := none, range := none, name := "q" }).insert
        "clk" { dir := some .input, range := none, name := "clk" }).insert
        "rst" { dir := some .input, range := none, name := "rst" }).insert
        "a" { dir := some .input, range := none, name := "a" }).insert
        "b" { dir := some .input, range := none, name := "b" }).insert
        "y" { dir := some .output, range := none, name := "y" }) := by
    simp only [buildDeclTable, demoReactiveMod, List.foldl_cons, List.foldl_nil,
      Option.isNone_some, Option.isNone_none, Option.isSome_some, Option.isSome_none,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Std.HashMap.contains_empty, Std.HashMap.contains_insert,
      show ("w_and" == "w_inv") = false by decide, show ("w_and" == "q") = false by decide,
      show ("w_inv" == "q") = false by decide, Bool.or_false, Bool.not_false]
  have hDt_q : (buildDeclTable demoReactiveMod)["q"]? =
      some { dir := none, range := none, name := "q" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_winv : (buildDeclTable demoReactiveMod)["w_inv"]? =
      some { dir := none, range := none, name := "w_inv" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_wand : (buildDeclTable demoReactiveMod)["w_and"]? =
      some { dir := none, range := none, name := "w_and" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_y : (buildDeclTable demoReactiveMod)["y"]? =
      some { dir := some .output, range := none, name := "y" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_b : (buildDeclTable demoReactiveMod)["b"]? =
      some { dir := some .input, range := none, name := "b" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_a : (buildDeclTable demoReactiveMod)["a"]? =
      some { dir := some .input, range := none, name := "a" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_rst : (buildDeclTable demoReactiveMod)["rst"]? =
      some { dir := some .input, range := none, name := "rst" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hDt_clk : (buildDeclTable demoReactiveMod)["clk"]? =
      some { dir := some .input, range := none, name := "clk" } := by
    simp only [hDt_eq, Std.HashMap.getElem?_insert]; decide
  have hLib_AN2 : demoReactiveLib.lookup "AN2" =
      some (.comb { inputs := ["A", "B"], outputs := [("Y", .and (.pin "A") (.pin "B"))] }) := by
    simp only [demoReactiveLib, CellLib.ofList, List.foldl_cons, List.foldl_nil,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
  have hLib_INV : demoReactiveLib.lookup "INV" =
      some (.comb { inputs := ["A"], outputs := [("Y", .not (.pin "A"))] }) := by
    simp only [demoReactiveLib, CellLib.ofList, List.foldl_cons, List.foldl_nil,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
  have hLib_DFF : demoReactiveLib.lookup "DFF_ARST" =
      some (.dff { clkPin := "CLK", clkPol := .posedge
                 , lanes := [{ dPin := "D", qPin := "Q"
                             , rst := { kind := .async, pin := some "RST", pol := .high
                                      , resetVal := false } }] }) := by
    simp only [demoReactiveLib, CellLib.ofList, List.foldl_cons, List.foldl_nil,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
  refine
    { assign_drivers := ?_
    , comb_drivers := ?_
    , dff_lanes := ?_ }
  · intro a ha lhsSigs rhsSigs hL hR
    simp only [demoReactiveMod, List.mem_singleton] at ha
    subst ha
    simp only [flattenExpr, Std.HashMap.get?_eq_getElem?, hDt_y, hDt_q, NetDecl.indices,
      List.map_cons, List.map_nil, Except.ok.injEq] at hL hR
    subst lhsSigs; subst rhsSigs
    refine ⟨rfl, fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact List.mem_cons_self
  · intro ci hci spec hSpec outPair hOut outSig hOutConn
    simp only [demoReactiveMod, List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl
    · rw [hLib_AN2, Option.some.injEq, CellKind.comb.injEq] at hSpec
      subst spec
      simp only [List.mem_singleton] at hOut; subst outPair
      simp [connBitSignal?, flattenExpr, hDt_wand, NetDecl.indices] at hOutConn
      subst outSig
      let pm : Std.HashMap String NetSig :=
        (({} : Std.HashMap String NetSig).insert "A" (.net 2)).insert "B" (.net 3)
      have hPmA : pm["A"]? = some (.net 2) := by
        simp only [pm, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
      have hPmB : pm["B"]? = some (.net 3) := by
        simp only [pm, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
      refine ⟨{ name := "w_and", bit := 0 }, pm, .and (.net 2) (.net 3), rfl, ?_, ?_, ?_⟩
      · intro p hp
        simp [CombExpr.pins] at hp
        rcases hp with rfl | rfl
        · simp [connBitSignal?, flattenExpr, hDt_a, NetDecl.indices, liftSig,
            Std.HashMap.get?_eq_getElem?, hPmA]; rfl
        · simp [connBitSignal?, flattenExpr, hDt_b, NetDecl.indices, liftSig,
            Std.HashMap.get?_eq_getElem?, hPmB]; rfl
      · simp [substCombExprPins, Std.HashMap.get?_eq_getElem?, hPmA, hPmB, bind, Except.bind]
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [hLib_INV, Option.some.injEq, CellKind.comb.injEq] at hSpec
      subst spec
      simp only [List.mem_singleton] at hOut; subst outPair
      simp [connBitSignal?, flattenExpr, hDt_winv, NetDecl.indices] at hOutConn
      subst outSig
      let pm : Std.HashMap String NetSig := ({} : Std.HashMap String NetSig).insert "A" (.net 6)
      have hPmA : pm["A"]? = some (.net 6) := by
        simp only [pm, Std.HashMap.getElem?_insert, beq_iff_eq]; simp
      refine ⟨{ name := "w_inv", bit := 0 }, pm, .not (.net 6), rfl, ?_, ?_, ?_⟩
      · intro p hp
        simp only [CombExpr.pins, List.mem_singleton] at hp; subst p
        simp [connBitSignal?, flattenExpr, hDt_wand, NetDecl.indices, liftSig,
          Std.HashMap.get?_eq_getElem?, hPmA]; rfl
      · simp [substCombExprPins, Std.HashMap.get?_eq_getElem?, hPmA, bind, Except.bind]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [hLib_DFF, Option.some.injEq] at hSpec
      cases hSpec
  · intro ci hci spec hSpec clkSig hClk lane hLane dSig qNb hD hQ
    simp only [demoReactiveMod, List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl
    · rw [hLib_AN2, Option.some.injEq] at hSpec; cases hSpec
    · rw [hLib_INV, Option.some.injEq] at hSpec; cases hSpec
    · rw [hLib_DFF, Option.some.injEq, CellKind.dff.injEq] at hSpec
      subst spec
      simp only [List.mem_singleton] at hLane; subst lane
      simp [connBitSignal?, flattenExpr, hDt_clk, hDt_winv, hDt_q, NetDecl.indices] at hClk hD hQ
      subst clkSig; subst dSig; subst qNb
      let tf : TracedFlop :=
        { instName := "u_ff", cellType := "DFF_ARST", laneIdx := 0
        , rootClock := .net { name := "clk", bit := 0 }, polarity := .posedge, effEnables := []
        , resetKind := .async, resetNet := some (.net { name := "rst", bit := 0 }, .high, false)
        , dSig := .net { name := "w_inv", bit := 0 }, qBit := { name := "q", bit := 0 }
        , qnBit := none, presetKind := .none, presetNet := none, scanNet := none }
      refine ⟨(fun h => nomatch h), (fun _ => rfl), ⟨0, by decide⟩, tf, rfl, rfl, rfl, rfl,
        ?_, ?_, ?_, trivial, ?_⟩
      · intro rootClkActive env
        refine ⟨rootClkActive (.net { name := "clk", bit := 0 }) .posedge, true, ?_, rfl, ?_⟩
        · exact ClockNetActive.root { name := "clk", bit := 0 } .posedge (by
            unfold demoReactiveDrvMap
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty])
        · simp [evalTracedFlopClkActive, tf, evalEffEnables]
      · intro env
        refine ⟨rfl, .net { name := "rst", bit := 0 }, ?_, ?_⟩
        · simp [requirePortSignal, findPortSignal?, flattenExpr, hDt_rst,
            NetDecl.indices, getLsbSignal?, bind, Except.bind]
        · exact ResetNetActive.root { name := "rst", bit := 0 } .high (by
            unfold demoReactiveDrvMap
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty])
      · intro env; trivial
      · exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **End-to-End Parsed Structural Verilog Theorem (`<= std3`):**
For the real 2-gate (`AN2` + `INV`) + 1-DFF (`DFF_ARST`) structural Verilog module
`demoReactiveVerilog` (verified parsed into `demoReactiveMod` via `parseModule` and lowered via
`lowerElabToAig demoReactiveElab`), `lowerElabToAig demoReactiveElab` succeeds and its lowered AIG
agrees bit-for-bit with a valid **`RawNetlistReactiveRound`** directly on the raw parsed Verilog
AST `(demoReactiveMod, demoReactiveLib)`! -/
theorem demo_parsed_verilog_rawReactive_sound :
    ∃ (aig : Aig) (nextLits outLits : Array UInt32),
      lowerElabToAig demoReactiveElab = .ok (aig, nextLits, outLits) ∧
      aig.Wf ∧
      ∀ (inp : Bits demoReactiveElab.piIds.size) (st : Bits demoReactiveElab.flops.size),
        let envId := evalDrivers (initEnv demoReactiveElab inp st) demoReactiveElab.drivers
        let st' : Bits demoReactiveElab.flops.size :=
          fun i => aig.evalLit (encodeEnv demoReactiveElab inp st) (nextLits.getD i.val 0)
        let out : Bits demoReactiveElab.poSigs.size :=
          fun j => aig.evalLit (encodeEnv demoReactiveElab inp st) (outLits.getD j.val 0)
        RawNetlistReactiveRound demoReactiveMod demoReactiveLib demoReactiveDrvMap
          (fun _ _ => true)
          (liftEnv demoReactiveIdOf envId)
          (inducedNextQ demoReactiveElab demoReactiveIdOf envId st') ∧
        (∀ i : Fin demoReactiveElab.piIds.size, envId demoReactiveElab.piIds[i] = inp i) ∧
        (∀ j : Fin demoReactiveElab.flops.size, envId demoReactiveElab.flops[j].qId = st j) ∧
        (∀ k : Fin demoReactiveElab.poSigs.size,
          out k = demoReactiveElab.poSigs[k].eval envId) := by
  have hOk : (lowerElabToAig demoReactiveElab).isOk = true := by decide
  cases hLow : lowerElabToAig demoReactiveElab with
  | error _ => rw [hLow] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨aig, nextLits, outLits⟩
    have hReac := lowerElabToAig_reactive_sound demoReactive_elab_wf demoReactive_all_driven hLow
    have hSrc : checkSourcesWf demoReactiveElab = true :=
      (checkElabWf_parts demoReactive_elab_wf).2.2.2.2.1
    refine ⟨aig, nextLits, outLits, rfl, hReac.1, fun inp st => ?_⟩
    have hEx := elabReactiveRound_exists demoReactive_elab_wf true inp st
    obtain ⟨hNext, hOut⟩ := hReac.2 inp st _ _ _ hEx
    have hStEq : (fun i : Fin demoReactiveElab.flops.size =>
        aig.evalLit (encodeEnv demoReactiveElab inp st) (nextLits.getD i.val 0)) =
        evalNetlistNext true demoReactiveElab inp st := funext hNext
    have hRaw := elabReactiveRound_implies_rawReactiveRound hSrc demoReactive_matches_raw hEx
    refine ⟨hStEq.symm ▸ hRaw, hEx.pi_eq, hEx.state_eq, fun k => ?_⟩
    exact (hOut k).trans (hEx.out_eq k)

/-! ## 6. Axiom Hygiene Self-Check (`<= std3`, `0` Custom Axioms) -/

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.substCombExprPins_eval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms substCombExprPins_eval

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.elabReactiveRound_implies_rawReactiveRound' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabReactiveRound_implies_rawReactiveRound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.elabDomainReactiveRound_implies_rawReactiveRound' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabDomainReactiveRound_implies_rawReactiveRound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.lowerNetlist_rawReactive_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerNetlist_rawReactive_sound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.checkElabMatchesRaw_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkElabMatchesRaw_sound

/-- info: 'LeanQbe.T.Examples.Cec.Netlist.demo_parsed_verilog_rawReactive_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms demo_parsed_verilog_rawReactive_sound

end

end LeanQbe.T.Examples.Cec.Netlist
