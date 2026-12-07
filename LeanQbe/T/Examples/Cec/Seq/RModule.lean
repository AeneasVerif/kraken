/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Compose
public import LeanQbe.T.Examples.Cec.Seq.FieldCompose
public import LeanQbe.T.Examples.Cec.Seq.TernaryLogic
public import LeanQbe.T.Examples.Cec.Seq.TernaryX

/-!
# Lightweight Reactive-Modules Compositional Shell (`Cec.Seq.RModule`)

Option-C hybrid Reactive-Modules compositional shell layered above deterministic leaf circuits
(`SeqCircuit`, `HierSystem`, `Quartz`) and nondeterministic/3-valued specs (`TernaryCircuit`,
blackbox macros), keeping all leaf AIGER/CEC/PDR/SelfComp backends untouched (`<= std3`):
- `RModule`: port layouts (`FieldCompose.PortLayout`), field-level combinational `awaitDep`
  matrix, sub-round causal extensibility (`causalExtend`), receptiveness (`receptive`), and
  relational `initOk` / `assume` / `guarantee` / `stepRel`.
- Embeddings: `RModule.ofSeqCircuit`, `RModule.ofTernary`, `RModule.ofBlackbox`,
  `RModule.ofOracleBlackbox`, `RModule.ofHierSystem`.
- Symmetric, associative binary parallel composition `RModule.par` supporting arbitrary nesting
  depth `(A ‖ B) ‖ C` with bidirectional `valid`/`ready` false cycles via well-founded sub-round
  recursion on `ranks` (`checkFieldAcyclic`).
- Selective interface hiding `RModule.hide`.
- Trace refinement preorder `RModule.Refines` (`P ⊑ Q`, reducing to `TraceEquiv` for
  deterministic circuits and `TernaryTraceRefines` for ternary specs) + congruence
  (`par_refines_congr`, `hide_refines_congr`, `par_comm_refines`, `par_assoc_refines`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Core `RModule` Structure & Execution Semantics -/

/-- Lightweight Alur–Henzinger Reactive Module with `PortLayout`-grouped interface fields,
per-field combinational `awaitDep`, relational step semantics `stepRel`, sub-round causal
extensibility (`causalExtend`), and receptiveness (`receptive`). -/
structure RModule where
  nIn : Nat
  nOut : Nat
  inLayout : PortLayout nIn
  outLayout : PortLayout nOut
  State : Type
  /-- Field-level combinational `await` matrix: `awaitDep g f = true` permits output field `g`
  to depend combinationally on input field `f` within the same synchronous round. -/
  awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool
  /-- Admissible initial states. -/
  initOk : State → Prop
  /-- Environment assumption predicate (used by Assume-Guarantee rules in `RModuleAg`). -/
  assume : Bits nIn → State → Prop
  /-- Interface output guarantee predicate (used by Assume-Guarantee rules in `RModuleAg`). -/
  guarantee : Bits nIn → State → Bits nOut → Prop
  /-- Single synchronous-round transition relation `(inp, st, st', out)`. -/
  stepRel : Bits nIn → State → State → Bits nOut → Prop
  /-- Sub-round causal extensibility (`RespectsAwait`): for any subset `S` of output fields,
  changing `inp₁` to `inp₂` outside the input fields awaited by `S` admits a valid step on
  `inp₂` preserving `out₁` on every field in `S`. -/
  causalExtend :
    ∀ (S : Fin outLayout.fields.size → Bool)
      (inp₁ inp₂ : Bits nIn) (st st₁' : State) (out₁ : Bits nOut),
      stepRel inp₁ st st₁' out₁ →
      (∀ g, S g = true → ∀ f, awaitDep g f = true →
        AgreeOnField (inLayout.fields[f]) inp₁ inp₂) →
      ∃ st₂' out₂, stepRel inp₂ st st₂' out₂ ∧
        ∀ g, S g = true → AgreeOnField (outLayout.fields[g]) out₁ out₂
  /-- Receptiveness (input-enabledness / deadlock freedom): every state & input has a step. -/
  receptive : ∀ (inp : Bits nIn) (st : State), ∃ st' out, stepRel inp st st' out

namespace RModule

/-- Infinite execution of `M` witnessed by state trace `trSt`. -/
def Exec (M : RModule) (trIn : Nat → Bits M.nIn) (trOut : Nat → Bits M.nOut)
    (trSt : Nat → M.State) : Prop :=
  M.initOk (trSt 0) ∧ ∀ t : Nat, M.stepRel (trIn t) (trSt t) (trSt (t + 1)) (trOut t)

/-- Observable infinite input-output trace of `M`. -/
def ExecTrace (M : RModule) (trIn : Nat → Bits M.nIn) (trOut : Nat → Bits M.nOut) : Prop :=
  ∃ trSt : Nat → M.State, M.Exec trIn trOut trSt

/-- Trace-refinement preorder `P ⊑ Q`: every observable infinite trace of `P` is also a trace
of `Q` (modulo bit-width casts `hIn`, `hOut`). -/
def Refines (P Q : RModule) (hIn : P.nIn = Q.nIn) (hOut : P.nOut = Q.nOut) : Prop :=
  ∀ (trIn : Nat → Bits P.nIn) (trOut : Nat → Bits P.nOut),
    P.ExecTrace trIn trOut →
    Q.ExecTrace (fun t => Bits.cast hIn (trIn t)) (fun t => Bits.cast hOut (trOut t))

/-- Deterministic `RModule`: `stepRel` uniquely determines `(st', out)` from `(inp, st)`. -/
def Deterministic (M : RModule) : Prop :=
  ∀ inp st st₁' out₁ st₂' out₂,
    M.stepRel inp st st₁' out₁ → M.stepRel inp st st₂' out₂ → st₁' = st₂' ∧ out₁ = out₂

/-! ## 2. Embeddings (`ofSeqCircuit`, `ofTernary`, `ofBlackbox`, `ofHierSystem`) -/

/-- Default conservative `PortLayout` for an `n`-bit port: `empty` if `n = 0`, else `single n`. -/
def defaultLayout (n : Nat) : PortLayout n :=
  if h : 0 < n then PortLayout.single n h
  else
    have h0 : n = 0 := by omega
    h0 ▸ PortLayout.empty

/-- Embed a deterministic `SeqCircuit` into `RModule` with verified `PortLayout`s and
`RespectsFieldOutDeps` proof (e.g., from `Hier.subFieldMasks_respectsField`). -/
def ofSeqCircuit (c : SeqCircuit) (inLayout : PortLayout c.nIn) (outLayout : PortLayout c.nOut)
    (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool)
    (hResp : RespectsFieldOutDeps c (iface := ⟨c.nIn, c.nOut⟩) rfl rfl inLayout outLayout awaitDep)
    (guarantee : Bits c.nIn → Bits c.nReg → Bits c.nOut → Prop := fun _ _ _ => True) :
    RModule where
  nIn := c.nIn
  nOut := c.nOut
  inLayout := inLayout
  outLayout := outLayout
  State := Bits c.nReg
  awaitDep := awaitDep
  initOk := c.initOk
  assume := c.assume
  guarantee := guarantee
  stepRel := fun inp st st' out => st' = c.nextState inp st ∧ out = c.outFn inp st
  causalExtend := fun S inp₁ inp₂ st _ out₁ hStep hAgree => by
    rcases hStep with ⟨_, rfl⟩
    refine ⟨c.nextState inp₂ st, c.outFn inp₂ st, ⟨rfl, rfl⟩, fun g hSg => ?_⟩
    simpa [Bits.cast_rfl] using hResp g inp₁ inp₂ st (hAgree g hSg)
  receptive := fun inp st => ⟨c.nextState inp st, c.outFn inp st, rfl, rfl⟩

/-- Embed a `SeqCircuit` with conservative full `awaitDep` (`fun _ _ => true`). -/
def ofSeqCircuitFull (c : SeqCircuit) (inLayout : PortLayout c.nIn := defaultLayout c.nIn)
    (outLayout : PortLayout c.nOut := defaultLayout c.nOut)
    (guarantee : Bits c.nIn → Bits c.nReg → Bits c.nOut → Prop := fun _ _ _ => True) :
    RModule :=
  ofSeqCircuit c inLayout outLayout (fun _ _ => true)
    (fun _ inp₁ inp₂ st hAg j _ => by
      have hEq : inp₁ = inp₂ := by
        funext i
        exact hAg (ownerField inLayout i) rfl i (ownerField_contains inLayout i)
      simp [Bits.cast_rfl, hEq])
    guarantee

/-- Default concrete Boolean refinement of a `Tri` value (`.true ↦ true`, `.false/.x ↦ false`). -/
def triDefaultBit : Tri → Bool
  | .true => true
  | .false => false
  | .x => false

/-- Field-level combinational non-interference for a `TernaryCircuit` on definite inputs. -/
def RespectsTriFieldOutDeps (c : TernaryCircuit) (inLayout : PortLayout c.nIn)
    (outLayout : PortLayout c.nOut)
    (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool) : Prop :=
  ∀ (g : Fin outLayout.fields.size) (inp₁ inp₂ : Bits c.nIn) (st : TriBits c.nReg),
    (∀ f, awaitDep g f = true → AgreeOnField (inLayout.fields[f]) inp₁ inp₂) →
    ∀ j : Fin c.nOut, (outLayout.fields[g]).contains j.val = true →
      c.outFn (TriBits.ofBits inp₁) st j = c.outFn (TriBits.ofBits inp₂) st j

/-- Embed a 3-valued `TernaryCircuit` into `RModule`: `.x` outputs allow either `false` or
`true`, so `RModule.Refines (ofSeqCircuit impl) (ofTernary spec)` captures `TernaryTraceRefines`! -/
def ofTernary (c : TernaryCircuit) (inLayout : PortLayout c.nIn) (outLayout : PortLayout c.nOut)
    (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool)
    (hResp : RespectsTriFieldOutDeps c inLayout outLayout awaitDep)
    (guarantee : Bits c.nIn → TriBits c.nReg → Bits c.nOut → Prop := fun _ _ _ => True) :
    RModule where
  nIn := c.nIn
  nOut := c.nOut
  inLayout := inLayout
  outLayout := outLayout
  State := TriBits c.nReg
  awaitDep := awaitDep
  initOk := c.initOk
  assume := fun inp st => c.assume (TriBits.ofBits inp) st
  guarantee := guarantee
  stepRel := fun inp st st' out =>
    st' = c.nextState (TriBits.ofBits inp) st ∧
    ∀ j : Fin c.nOut, TriRefines (c.outFn (TriBits.ofBits inp) st j) (Tri.ofBool (out j))
  causalExtend := fun S inp₁ inp₂ st _ out₁ hStep hAgree => by
    rcases hStep with ⟨_, hOut₁⟩
    let out₂ : Bits c.nOut := fun j =>
      if S (ownerField outLayout j) then out₁ j
      else triDefaultBit (c.outFn (TriBits.ofBits inp₂) st j)
    refine ⟨c.nextState (TriBits.ofBits inp₂) st, out₂, ⟨rfl, fun j => ?_⟩, fun g hSg j hj => ?_⟩
    · dsimp only [out₂]
      cases hS : S (ownerField outLayout j) with
      | true =>
        simp only [↓reduceIte]
        have hEq := hResp (ownerField outLayout j) inp₁ inp₂ st
          (hAgree (ownerField outLayout j) hS) j (ownerField_contains outLayout j)
        rw [← hEq]
        exact hOut₁ j
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases c.outFn (TriBits.ofBits inp₂) st j <;> simp [TriRefines, Tri.ofBool, triDefaultBit]
    · dsimp only [out₂]
      rw [ownerField_unique outLayout hj, hSg]
      rfl
  receptive := fun inp st =>
    ⟨c.nextState (TriBits.ofBits inp) st,
     fun j => triDefaultBit (c.outFn (TriBits.ofBits inp) st j),
     rfl, fun j => by
       dsimp only
       cases c.outFn (TriBits.ofBits inp) st j <;> simp [TriRefines, Tri.ofBool, triDefaultBit]⟩

/-- Embed a nondeterministic / relational blackbox macro (`SRAM`, `PLL`, crypto contract)
with per-field output contracts `outFieldRel` respecting `awaitDep` into `RModule`. -/
def ofBlackbox {nIn nOut : Nat} (inLayout : PortLayout nIn) (outLayout : PortLayout nOut)
    (State : Type) (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool)
    (initOk : State → Prop) (assume : Bits nIn → State → Prop)
    (guarantee : Bits nIn → State → Bits nOut → Prop)
    (nextRel : Bits nIn → State → State → Prop)
    (outFieldRel : Fin outLayout.fields.size → Bits nIn → State → Bits nOut → Prop)
    (hFieldLocal : ∀ g inp st out₁ out₂,
      AgreeOnField (outLayout.fields[g]) out₁ out₂ →
      outFieldRel g inp st out₁ → outFieldRel g inp st out₂)
    (hFieldAwait : ∀ g inp₁ inp₂ st out,
      (∀ f, awaitDep g f = true → AgreeOnField (inLayout.fields[f]) inp₁ inp₂) →
      outFieldRel g inp₁ st out → outFieldRel g inp₂ st out)
    (hNextRec : ∀ inp st, ∃ st', nextRel inp st st')
    (hOutRec : ∀ g inp st, ∃ out, outFieldRel g inp st out) : RModule where
  nIn := nIn
  nOut := nOut
  inLayout := inLayout
  outLayout := outLayout
  State := State
  awaitDep := awaitDep
  initOk := initOk
  assume := assume
  guarantee := guarantee
  stepRel := fun inp st st' out => nextRel inp st st' ∧ ∀ g, outFieldRel g inp st out
  causalExtend := fun S inp₁ inp₂ st _ out₁ hStep hAgree => by
    obtain ⟨st₂', hNxt⟩ := hNextRec inp₂ st
    have hWit : ∀ g : Fin outLayout.fields.size, ∃ outG, outFieldRel g inp₂ st outG :=
      fun g => hOutRec g inp₂ st
    let pickG : Fin outLayout.fields.size → Bits nOut := fun g =>
      if S g then out₁ else Classical.choose (hWit g)
    let out₂ : Bits nOut := fun j => pickG (ownerField outLayout j) j
    refine ⟨st₂', out₂, ⟨hNxt, fun g => ?_⟩, fun g hSg j hj => ?_⟩
    · have hLoc : AgreeOnField (outLayout.fields[g]) (pickG g) out₂ := by
        intro j hj
        dsimp only [out₂]
        rw [ownerField_unique outLayout hj]
      apply hFieldLocal g inp₂ st (pickG g) out₂ hLoc
      dsimp only [pickG]
      cases hSg : S g with
      | true =>
        simp only [↓reduceIte]
        exact hFieldAwait g inp₁ inp₂ st out₁ (hAgree g hSg) (hStep.2 g)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Classical.choose_spec (hWit g)
    · dsimp only [out₂, pickG]
      rw [ownerField_unique outLayout hj, hSg]
      rfl
  receptive := fun inp st => by
    obtain ⟨st', hNxt⟩ := hNextRec inp st
    have hWit : ∀ g : Fin outLayout.fields.size, ∃ outG, outFieldRel g inp st outG :=
      fun g => hOutRec g inp st
    let out : Bits nOut := fun j => Classical.choose (hWit (ownerField outLayout j)) j
    refine ⟨st', out, hNxt, fun g => ?_⟩
    apply hFieldLocal g inp st (Classical.choose (hWit g)) out
    · intro j hj
      dsimp only [out]
      rw [ownerField_unique outLayout hj]
    · exact Classical.choose_spec (hWit g)

/-- Convenience constructor for a completely unconstrained stateless blackbox oracle
(with `awaitDep = fun _ _ => false`, allowing arbitrary nondeterministic outputs). -/
def ofOracleBlackbox {nIn nOut : Nat} (inLayout : PortLayout nIn) (outLayout : PortLayout nOut)
    (assume : Bits nIn → Unit → Prop := fun _ _ => True)
    (guarantee : Bits nIn → Unit → Bits nOut → Prop := fun _ _ _ => True) : RModule :=
  ofBlackbox inLayout outLayout Unit (fun _ _ => false) (fun _ => True) assume guarantee
    (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => ⟨(), trivial⟩) (fun _ _ _ => ⟨Bits.zero nOut, trivial⟩)

/-- Embed any existing star-shaped `Compose.HierSystem` into `RModule` via `composeCircuit`. -/
def ofHierSystem {k : Nat} {ifaces : Fin k → BlackboxIface} (sys : HierSystem k ifaces)
    (inLayout : PortLayout sys.glue.nIn := defaultLayout sys.glue.nIn)
    (outLayout : PortLayout sys.glue.nOut := defaultLayout sys.glue.nOut)
    (guarantee : Bits sys.glue.nIn → Bits (composeCircuit sys).nReg → Bits sys.glue.nOut → Prop :=
      fun _ _ _ => True) : RModule :=
  ofSeqCircuitFull (composeCircuit sys) inLayout outLayout guarantee

/-! ## 3. Field-Level Wiring & Associative Binary Parallel Composition (`RModule.par`) -/

/-- Source of one input field of a component inside `P ‖ Q`: either external input `e`
or peer output field `g`. -/
inductive ParInSrc (nExtIn nPeerOut : Nat) where
  | ext (e : Fin nExtIn)
  | peer (g : Fin nPeerOut)
  deriving DecidableEq, Repr

/-- Source of one external output field of `P ‖ Q`: output field of `P` or `Q`. -/
inductive ParOutSrc (nOutP nOutQ : Nat) where
  | left (gP : Fin nOutP)
  | right (gQ : Fin nOutQ)
  deriving DecidableEq, Repr

/-- Field-level wiring connecting `P` and `Q` into `P ‖ Q` with width-matched fields. -/
structure ParWireMap (P Q : RModule) where
  extNIn : Nat
  extNOut : Nat
  extInLayout : PortLayout extNIn
  extOutLayout : PortLayout extNOut
  inP : Fin P.inLayout.fields.size → ParInSrc extInLayout.fields.size Q.outLayout.fields.size
  inQ : Fin Q.inLayout.fields.size → ParInSrc extInLayout.fields.size P.outLayout.fields.size
  extOut : Fin extOutLayout.fields.size →
    ParOutSrc P.outLayout.fields.size Q.outLayout.fields.size
  inP_width : ∀ fP,
    (match inP fP with
     | .ext e => extInLayout.fields[e].width
     | .peer gQ => Q.outLayout.fields[gQ].width) = P.inLayout.fields[fP].width
  inQ_width : ∀ fQ,
    (match inQ fQ with
     | .ext e => extInLayout.fields[e].width
     | .peer gP => P.outLayout.fields[gP].width) = Q.inLayout.fields[fQ].width
  extOut_width : ∀ eOut,
    (match extOut eOut with
     | .left gP => P.outLayout.fields[gP].width
     | .right gQ => Q.outLayout.fields[gQ].width) = extOutLayout.fields[eOut].width

/-- Copy one bit from source field `spSrc` in `src` corresponding to bit `i` of `spDst`. -/
def readMappedFieldBit {nSrc nDst : Nat} (spSrc spDst : FieldSpan) (hw : spSrc.width = spDst.width)
    (hBd : spSrc.offset + spSrc.width ≤ nSrc) (src : Bits nSrc)
    (i : Fin nDst) (hCont : spDst.contains i.val = true) : Bool :=
  let off := i.val - spDst.offset
  have hlt : spSrc.offset + off < nSrc := by
    have hc := (FieldSpan.contains_iff spDst i.val).mp hCont
    omega
  src ⟨spSrc.offset + off, hlt⟩

/-- Route one input bit `i` of `P` from `(extIn, outQ)` using its owning field `fP`. -/
def wireInPAt {P Q : RModule} (wm : ParWireMap P Q) (extIn : Bits wm.extNIn) (outQ : Bits Q.nOut)
    (i : Fin P.nIn) (fP : Fin P.inLayout.fields.size)
    (hCont : P.inLayout.fields[fP].contains i.val = true) : Bool :=
  match hSrc : wm.inP fP with
  | .ext e =>
    have hw : wm.extInLayout.fields[e].width = P.inLayout.fields[fP].width := by
      simpa [hSrc] using wm.inP_width fP
    readMappedFieldBit wm.extInLayout.fields[e] P.inLayout.fields[fP] hw
      (wm.extInLayout.fields_bounds e).2 extIn i hCont
  | .peer gQ =>
    have hw : Q.outLayout.fields[gQ].width = P.inLayout.fields[fP].width := by
      simpa [hSrc] using wm.inP_width fP
    readMappedFieldBit Q.outLayout.fields[gQ] P.inLayout.fields[fP] hw
      (Q.outLayout.fields_bounds gQ).2 outQ i hCont

/-- Route `(extIn, outQ)` into `P`'s input vector according to `wm.inP`. -/
def wireInP {P Q : RModule} (wm : ParWireMap P Q)
    (extIn : Bits wm.extNIn) (outQ : Bits Q.nOut) : Bits P.nIn :=
  fun i => wireInPAt wm extIn outQ i (ownerField P.inLayout i) (ownerField_contains P.inLayout i)

/-- Route one input bit `i` of `Q` from `(extIn, outP)` using its owning field `fQ`. -/
def wireInQAt {P Q : RModule} (wm : ParWireMap P Q) (extIn : Bits wm.extNIn) (outP : Bits P.nOut)
    (i : Fin Q.nIn) (fQ : Fin Q.inLayout.fields.size)
    (hCont : Q.inLayout.fields[fQ].contains i.val = true) : Bool :=
  match hSrc : wm.inQ fQ with
  | .ext e =>
    have hw : wm.extInLayout.fields[e].width = Q.inLayout.fields[fQ].width := by
      simpa [hSrc] using wm.inQ_width fQ
    readMappedFieldBit wm.extInLayout.fields[e] Q.inLayout.fields[fQ] hw
      (wm.extInLayout.fields_bounds e).2 extIn i hCont
  | .peer gP =>
    have hw : P.outLayout.fields[gP].width = Q.inLayout.fields[fQ].width := by
      simpa [hSrc] using wm.inQ_width fQ
    readMappedFieldBit P.outLayout.fields[gP] Q.inLayout.fields[fQ] hw
      (P.outLayout.fields_bounds gP).2 outP i hCont

/-- Route `(extIn, outP)` into `Q`'s input vector according to `wm.inQ`. -/
def wireInQ {P Q : RModule} (wm : ParWireMap P Q)
    (extIn : Bits wm.extNIn) (outP : Bits P.nOut) : Bits Q.nIn :=
  fun i => wireInQAt wm extIn outP i (ownerField Q.inLayout i) (ownerField_contains Q.inLayout i)

/-- Route one external output bit `i` from `(outP, outQ)` using its owning field `eOut`. -/
def wireExtOutAt {P Q : RModule} (wm : ParWireMap P Q) (outP : Bits P.nOut) (outQ : Bits Q.nOut)
    (i : Fin wm.extNOut) (eOut : Fin wm.extOutLayout.fields.size)
    (hCont : wm.extOutLayout.fields[eOut].contains i.val = true) : Bool :=
  match hSrc : wm.extOut eOut with
  | .left gP =>
    have hw : P.outLayout.fields[gP].width = wm.extOutLayout.fields[eOut].width := by
      simpa [hSrc] using wm.extOut_width eOut
    readMappedFieldBit P.outLayout.fields[gP] wm.extOutLayout.fields[eOut] hw
      (P.outLayout.fields_bounds gP).2 outP i hCont
  | .right gQ =>
    have hw : Q.outLayout.fields[gQ].width = wm.extOutLayout.fields[eOut].width := by
      simpa [hSrc] using wm.extOut_width eOut
    readMappedFieldBit Q.outLayout.fields[gQ] wm.extOutLayout.fields[eOut] hw
      (Q.outLayout.fields_bounds gQ).2 outQ i hCont

/-- Route `(outP, outQ)` into `P ‖ Q`'s external output vector according to `wm.extOut`. -/
def wireExtOut {P Q : RModule} (wm : ParWireMap P Q)
    (outP : Bits P.nOut) (outQ : Bits Q.nOut) : Bits wm.extNOut :=
  fun i => wireExtOutAt wm outP outQ i (ownerField wm.extOutLayout i)
    (ownerField_contains wm.extOutLayout i)

/-- Flat internal node ID for output field `gP` of `P` in `P ‖ Q`. -/
def parLeftId (P : RModule) (gP : Fin P.outLayout.fields.size) : Nat := gP.val

/-- Flat internal node ID for output field `gQ` of `Q` in `P ‖ Q`. -/
def parRightId (P : RModule) {Q : RModule} (gQ : Fin Q.outLayout.fields.size) : Nat :=
  P.outLayout.fields.size + gQ.val

/-- Internal node identifier (`Sum` of `P`'s output fields and `Q`'s output fields). -/
abbrev ParNode (P Q : RModule) : Type :=
  Fin P.outLayout.fields.size ⊕ Fin Q.outLayout.fields.size

/-- Flat node ID of a `ParNode`. -/
def parNodeId {P Q : RModule} : ParNode P Q → Nat
  | .inl gP => parLeftId P gP
  | .inr gQ => parRightId P gQ

/-- Rank of a `ParNode` read from a flat topological rank array `ranks`. -/
def parNodeRank {P Q : RModule} (ranks : Array Nat) (u : ParNode P Q) : Nat :=
  ranks.getD (parNodeId u) 0

/-- Collect all internal combinational `await` edges between `P`'s and `Q`'s output fields
(excluding external input edges, which have no predecessors). -/
def parInternalEdges (P Q : RModule) (wm : ParWireMap P Q) : Array FieldEdge :=
  let eP := (List.finRange P.outLayout.fields.size).foldl (fun acc gP =>
    (List.finRange P.inLayout.fields.size).foldl (fun acc fP =>
      if P.awaitDep gP fP then
        match wm.inP fP with
        | .peer gQ => acc.push ⟨parRightId P gQ, parLeftId P gP⟩
        | .ext _ => acc
      else acc) acc) #[]
  (List.finRange Q.outLayout.fields.size).foldl (fun acc gQ =>
    (List.finRange Q.inLayout.fields.size).foldl (fun acc fQ =>
      if Q.awaitDep gQ fQ then
        match wm.inQ fQ with
        | .peer gP => acc.push ⟨parLeftId P gP, parRightId P gQ⟩
        | .ext _ => acc
      else acc) acc) eP

/-- Maximum rank occurring across all `ParNode`s of `P ‖ Q` (plus `1`). -/
def parMaxRank (P Q : RModule) (ranks : Array Nat) : Nat :=
  let mP := (List.finRange P.outLayout.fields.size).foldl
    (fun acc gP => Nat.max acc (parNodeRank (P := P) (Q := Q) ranks (.inl gP))) 0
  let mQ := (List.finRange Q.outLayout.fields.size).foldl
    (fun acc gQ => Nat.max acc (parNodeRank (P := P) (Q := Q) ranks (.inr gQ))) mP
  mQ + 1

private theorem mem_foldl_edge_mono {α : Type} {f : Array FieldEdge → α → Array FieldEdge}
    (hMono : ∀ acc a, ∀ e ∈ acc, e ∈ f acc a)
    {xs : List α} {acc : Array FieldEdge} {e : FieldEdge} (he : e ∈ acc) :
    e ∈ xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => exact he
  | cons x xs ih => exact ih (hMono acc x e he)

private theorem mem_foldl_edge_mem {α : Type} {f : Array FieldEdge → α → Array FieldEdge}
    (hMono : ∀ acc a, ∀ e ∈ acc, e ∈ f acc a)
    {xs : List α} {x : α} (hx : x ∈ xs) {e : FieldEdge}
    (hHere : ∀ acc, e ∈ f acc x) (acc : Array FieldEdge) :
    e ∈ xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact mem_foldl_edge_mono hMono (hHere acc)
    · exact ih hmem (f acc y)

/-- Rank decrease along a `Q → P` peer `await` edge under `checkFieldAcyclic`. -/
theorem parAcyclic_right_to_left {P Q : RModule} {wm : ParWireMap P Q} {ranks : Array Nat}
    (hAcyc : checkFieldAcyclic (parInternalEdges P Q wm) ranks = true)
    {gP : Fin P.outLayout.fields.size} {fP : Fin P.inLayout.fields.size}
    {gQ : Fin Q.outLayout.fields.size}
    (hDep : P.awaitDep gP fP = true) (hSrc : wm.inP fP = .peer gQ) :
    parNodeRank (P := P) (Q := Q) ranks (.inr gQ) <
      parNodeRank (P := P) (Q := Q) ranks (.inl gP) := by
  have hMem : (⟨parRightId P gQ, parLeftId P gP⟩ : FieldEdge) ∈ parInternalEdges P Q wm := by
    unfold parInternalEdges
    have hInP : ∀ (acc : Array FieldEdge) (g : Fin P.outLayout.fields.size), ∀ e ∈ acc,
        e ∈ (List.finRange P.inLayout.fields.size).foldl (fun acc f =>
          if P.awaitDep g f then
            match wm.inP f with
            | .peer gQ' => acc.push ⟨parRightId P gQ', parLeftId P g⟩
            | .ext _ => acc
          else acc) acc := by
      intro acc g e he
      apply mem_foldl_edge_mono _ he
      intro a f e' he'
      split
      · split
        · exact Array.mem_push.mpr (Or.inl he')
        · exact he'
      · exact he'
    have hE1 : (⟨parRightId P gQ, parLeftId P gP⟩ : FieldEdge) ∈
        (List.finRange P.outLayout.fields.size).foldl (fun acc g =>
          (List.finRange P.inLayout.fields.size).foldl (fun acc f =>
            if P.awaitDep g f then
              match wm.inP f with
              | .peer gQ' => acc.push ⟨parRightId P gQ', parLeftId P g⟩
              | .ext _ => acc
            else acc) acc) #[] := by
      apply mem_foldl_edge_mem hInP (List.mem_finRange gP)
      intro acc
      apply mem_foldl_edge_mem _ (List.mem_finRange fP)
      · intro a
        simp only [hDep, ↓reduceIte, hSrc]
        exact Array.mem_push.mpr (Or.inr rfl)
      · intro a f e' he'
        split
        · split
          · exact Array.mem_push.mpr (Or.inl he')
          · exact he'
        · exact he'
    apply mem_foldl_edge_mono _ hE1
    intro acc g e he
    apply mem_foldl_edge_mono _ he
    intro a f e' he'
    split
    · split
      · exact Array.mem_push.mpr (Or.inl he')
      · exact he'
    · exact he'
  obtain ⟨hs, hd, hlt⟩ := checkFieldAcyclic_sound hAcyc _ hMem
  dsimp only [parNodeRank, parNodeId, Array.getD] at hs hd ⊢
  simp only [hs, hd, ↓reduceDIte]
  exact hlt

/-- Rank decrease along a `P → Q` peer `await` edge under `checkFieldAcyclic`. -/
theorem parAcyclic_left_to_right {P Q : RModule} {wm : ParWireMap P Q} {ranks : Array Nat}
    (hAcyc : checkFieldAcyclic (parInternalEdges P Q wm) ranks = true)
    {gQ : Fin Q.outLayout.fields.size} {fQ : Fin Q.inLayout.fields.size}
    {gP : Fin P.outLayout.fields.size}
    (hDep : Q.awaitDep gQ fQ = true) (hSrc : wm.inQ fQ = .peer gP) :
    parNodeRank (P := P) (Q := Q) ranks (.inl gP) <
      parNodeRank (P := P) (Q := Q) ranks (.inr gQ) := by
  have hMem : (⟨parLeftId P gP, parRightId P gQ⟩ : FieldEdge) ∈ parInternalEdges P Q wm := by
    unfold parInternalEdges
    have hInQ : ∀ (acc : Array FieldEdge) (g : Fin Q.outLayout.fields.size), ∀ e ∈ acc,
        e ∈ (List.finRange Q.inLayout.fields.size).foldl (fun acc f =>
          if Q.awaitDep g f then
            match wm.inQ f with
            | .peer gP' => acc.push ⟨parLeftId P gP', parRightId P g⟩
            | .ext _ => acc
          else acc) acc := by
      intro acc g e he
      apply mem_foldl_edge_mono _ he
      intro a f e' he'
      split
      · split
        · exact Array.mem_push.mpr (Or.inl he')
        · exact he'
      · exact he'
    apply mem_foldl_edge_mem hInQ (List.mem_finRange gQ)
    intro acc
    apply mem_foldl_edge_mem _ (List.mem_finRange fQ)
    · intro a
      simp only [hDep, ↓reduceIte, hSrc]
      exact Array.mem_push.mpr (Or.inr rfl)
    · intro a f e' he'
      split
      · split
        · exact Array.mem_push.mpr (Or.inl he')
        · exact he'
      · exact he'
  obtain ⟨hs, hd, hlt⟩ := checkFieldAcyclic_sound hAcyc _ hMem
  dsimp only [parNodeRank, parNodeId, Array.getD] at hs hd ⊢
  simp only [hs, hd, ↓reduceDIte]
  exact hlt

/-- Fuel-bounded structurally recursive transitive external-input `await` dependencies of
`u : ParNode P Q` (kernel-reducible by `decide` for arbitrary nesting depth `(A ‖ B) ‖ C`). -/
def parNodeExtDepsFuel (P Q : RModule) (wm : ParWireMap P Q) :
    Nat → ParNode P Q → Fin wm.extInLayout.fields.size → Bool
  | 0, _, _ => false
  | fuel + 1, .inl gP, e =>
    (List.finRange P.inLayout.fields.size).any fun fP =>
      if P.awaitDep gP fP then
        match wm.inP fP with
        | .ext e' => e' == e
        | .peer gQ => parNodeExtDepsFuel P Q wm fuel (.inr gQ) e
      else false
  | fuel + 1, .inr gQ, e =>
    (List.finRange Q.inLayout.fields.size).any fun fQ =>
      if Q.awaitDep gQ fQ then
        match wm.inQ fQ with
        | .ext e' => e' == e
        | .peer gP => parNodeExtDepsFuel P Q wm fuel (.inl gP) e
      else false

/-- Exact transitive external-input `await` dependencies of an internal node `u` of `P ‖ Q`,
using `parNodeRank ranks u + 1` as structural fuel. -/
def parNodeExtDeps (P Q : RModule) (wm : ParWireMap P Q) (ranks : Array Nat)
    (u : ParNode P Q) (e : Fin wm.extInLayout.fields.size) : Bool :=
  parNodeExtDepsFuel P Q wm (parNodeRank ranks u + 1) u e

/-- External `awaitDep` matrix of `P ‖ Q` derived from `parNodeExtDeps`. -/
def parAwaitDep (P Q : RModule) (wm : ParWireMap P Q) (ranks : Array Nat)
    (eOut : Fin wm.extOutLayout.fields.size) (e : Fin wm.extInLayout.fields.size) : Bool :=
  match wm.extOut eOut with
  | .left gP => parNodeExtDeps P Q wm ranks (.inl gP) e
  | .right gQ => parNodeExtDeps P Q wm ranks (.inr gQ) e

private theorem parNodeExtDepsFuel_mono (P Q : RModule) (wm : ParWireMap P Q) :
    ∀ {n m : Nat}, n ≤ m → ∀ (u : ParNode P Q) (e : Fin wm.extInLayout.fields.size),
      parNodeExtDepsFuel P Q wm n u e = true → parNodeExtDepsFuel P Q wm m u e = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro m hle u e h
    cases m with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := by omega
      cases u with
      | inl gP =>
        unfold parNodeExtDepsFuel at h ⊢
        rw [List.any_eq_true] at h ⊢
        rcases h with ⟨fP, hfP, hval⟩
        refine ⟨fP, hfP, ?_⟩
        cases hDep : P.awaitDep gP fP with
        | false => simp [hDep] at hval
        | true =>
          simp only [hDep, ↓reduceIte] at hval ⊢
          cases hSrc : wm.inP fP with
          | ext e' => simpa [hSrc] using hval
          | peer gQ =>
            simp only [hSrc] at hval ⊢
            exact ih hnm (.inr gQ) e hval
      | inr gQ =>
        unfold parNodeExtDepsFuel at h ⊢
        rw [List.any_eq_true] at h ⊢
        rcases h with ⟨fQ, hfQ, hval⟩
        refine ⟨fQ, hfQ, ?_⟩
        cases hDep : Q.awaitDep gQ fQ with
        | false => simp [hDep] at hval
        | true =>
          simp only [hDep, ↓reduceIte] at hval ⊢
          cases hSrc : wm.inQ fQ with
          | ext e' => simpa [hSrc] using hval
          | peer gP =>
            simp only [hSrc] at hval ⊢
            exact ih hnm (.inl gP) e hval

/-- Single synchronous-round transition relation of `P ‖ Q`. -/
def parStepRel (P Q : RModule) (wm : ParWireMap P Q)
    (extIn : Bits wm.extNIn) (st st' : P.State × Q.State) (extOut : Bits wm.extNOut) : Prop :=
  ∃ (outP : Bits P.nOut) (outQ : Bits Q.nOut),
    P.stepRel (wireInP wm extIn outQ) st.1 st'.1 outP ∧
    Q.stepRel (wireInQ wm extIn outP) st.2 st'.2 outQ ∧
    extOut = wireExtOut wm outP outQ

theorem wireInP_eq_at {P Q : RModule} (wm : ParWireMap P Q)
    (extIn : Bits wm.extNIn) (outQ : Bits Q.nOut) (i : Fin P.nIn)
    (fP : Fin P.inLayout.fields.size) (hCont : P.inLayout.fields[fP].contains i.val = true) :
    wireInP wm extIn outQ i = wireInPAt wm extIn outQ i fP hCont := by
  unfold wireInP
  have hf : ownerField P.inLayout i = fP := ownerField_unique P.inLayout hCont
  cases hf
  rfl

theorem wireInQ_eq_at {P Q : RModule} (wm : ParWireMap P Q)
    (extIn : Bits wm.extNIn) (outP : Bits P.nOut) (i : Fin Q.nIn)
    (fQ : Fin Q.inLayout.fields.size) (hCont : Q.inLayout.fields[fQ].contains i.val = true) :
    wireInQ wm extIn outP i = wireInQAt wm extIn outP i fQ hCont := by
  unfold wireInQ
  have hf : ownerField Q.inLayout i = fQ := ownerField_unique Q.inLayout hCont
  cases hf
  rfl

theorem wireExtOut_eq_at {P Q : RModule} (wm : ParWireMap P Q)
    (outP : Bits P.nOut) (outQ : Bits Q.nOut) (i : Fin wm.extNOut)
    (eOut : Fin wm.extOutLayout.fields.size)
    (hCont : wm.extOutLayout.fields[eOut].contains i.val = true) :
    wireExtOut wm outP outQ i = wireExtOutAt wm outP outQ i eOut hCont := by
  unfold wireExtOut
  have hf : ownerField wm.extOutLayout i = eOut := ownerField_unique wm.extOutLayout hCont
  cases hf
  rfl

/-- Helper: agree-on-field across `wireInP` for external input source. -/
theorem wireInP_agree_ext {P Q : RModule} (wm : ParWireMap P Q)
    {extIn₁ extIn₂ : Bits wm.extNIn} {outQ₁ outQ₂ : Bits Q.nOut}
    {fP : Fin P.inLayout.fields.size} {e : Fin wm.extInLayout.fields.size}
    (hSrc : wm.inP fP = .ext e)
    (hAg : AgreeOnField wm.extInLayout.fields[e] extIn₁ extIn₂) :
    AgreeOnField P.inLayout.fields[fP] (wireInP wm extIn₁ outQ₁) (wireInP wm extIn₂ outQ₂) := by
  intro i hi
  rw [wireInP_eq_at wm extIn₁ outQ₁ i fP hi, wireInP_eq_at wm extIn₂ outQ₂ i fP hi]
  unfold wireInPAt
  split
  · next e' he' =>
    rw [hSrc] at he'; cases he'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff P.inLayout.fields[fP] i.val).mp hi
    have hw : wm.extInLayout.fields[e].width = P.inLayout.fields[fP].width := by
      simpa [hSrc] using wm.inP_width fP
    dsimp only; omega
  · next gQ hg => rw [hSrc] at hg; cases hg

/-- Helper: agree-on-field across `wireInP` for peer output source. -/
theorem wireInP_agree_peer {P Q : RModule} (wm : ParWireMap P Q)
    {extIn₁ extIn₂ : Bits wm.extNIn} {outQ₁ outQ₂ : Bits Q.nOut}
    {fP : Fin P.inLayout.fields.size} {gQ : Fin Q.outLayout.fields.size}
    (hSrc : wm.inP fP = .peer gQ)
    (hAg : AgreeOnField Q.outLayout.fields[gQ] outQ₁ outQ₂) :
    AgreeOnField P.inLayout.fields[fP] (wireInP wm extIn₁ outQ₁) (wireInP wm extIn₂ outQ₂) := by
  intro i hi
  rw [wireInP_eq_at wm extIn₁ outQ₁ i fP hi, wireInP_eq_at wm extIn₂ outQ₂ i fP hi]
  unfold wireInPAt
  split
  · next e he => rw [hSrc] at he; cases he
  · next gQ' hg' =>
    rw [hSrc] at hg'; cases hg'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff P.inLayout.fields[fP] i.val).mp hi
    have hw : Q.outLayout.fields[gQ].width = P.inLayout.fields[fP].width := by
      simpa [hSrc] using wm.inP_width fP
    dsimp only; omega

/-- Helper: agree-on-field across `wireInQ` for external input source. -/
theorem wireInQ_agree_ext {P Q : RModule} (wm : ParWireMap P Q)
    {extIn₁ extIn₂ : Bits wm.extNIn} {outP₁ outP₂ : Bits P.nOut}
    {fQ : Fin Q.inLayout.fields.size} {e : Fin wm.extInLayout.fields.size}
    (hSrc : wm.inQ fQ = .ext e)
    (hAg : AgreeOnField wm.extInLayout.fields[e] extIn₁ extIn₂) :
    AgreeOnField Q.inLayout.fields[fQ] (wireInQ wm extIn₁ outP₁) (wireInQ wm extIn₂ outP₂) := by
  intro i hi
  rw [wireInQ_eq_at wm extIn₁ outP₁ i fQ hi, wireInQ_eq_at wm extIn₂ outP₂ i fQ hi]
  unfold wireInQAt
  split
  · next e' he' =>
    rw [hSrc] at he'; cases he'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff Q.inLayout.fields[fQ] i.val).mp hi
    have hw : wm.extInLayout.fields[e].width = Q.inLayout.fields[fQ].width := by
      simpa [hSrc] using wm.inQ_width fQ
    dsimp only; omega
  · next gP hg => rw [hSrc] at hg; cases hg

/-- Helper: agree-on-field across `wireInQ` for peer output source. -/
theorem wireInQ_agree_peer {P Q : RModule} (wm : ParWireMap P Q)
    {extIn₁ extIn₂ : Bits wm.extNIn} {outP₁ outP₂ : Bits P.nOut}
    {fQ : Fin Q.inLayout.fields.size} {gP : Fin P.outLayout.fields.size}
    (hSrc : wm.inQ fQ = .peer gP)
    (hAg : AgreeOnField P.outLayout.fields[gP] outP₁ outP₂) :
    AgreeOnField Q.inLayout.fields[fQ] (wireInQ wm extIn₁ outP₁) (wireInQ wm extIn₂ outP₂) := by
  intro i hi
  rw [wireInQ_eq_at wm extIn₁ outP₁ i fQ hi, wireInQ_eq_at wm extIn₂ outP₂ i fQ hi]
  unfold wireInQAt
  split
  · next e he => rw [hSrc] at he; cases he
  · next gP' hg' =>
    rw [hSrc] at hg'; cases hg'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff Q.inLayout.fields[fQ] i.val).mp hi
    have hw : P.outLayout.fields[gP].width = Q.inLayout.fields[fQ].width := by
      simpa [hSrc] using wm.inQ_width fQ
    dsimp only; omega

/-- Helper: agree-on-field across `wireExtOut` for `.left` output source. -/
theorem wireExtOut_agree_left {P Q : RModule} (wm : ParWireMap P Q)
    {outP₁ outP₂ : Bits P.nOut} {outQ₁ outQ₂ : Bits Q.nOut}
    {eOut : Fin wm.extOutLayout.fields.size} {gP : Fin P.outLayout.fields.size}
    (hSrc : wm.extOut eOut = .left gP)
    (hAg : AgreeOnField P.outLayout.fields[gP] outP₁ outP₂) :
    AgreeOnField wm.extOutLayout.fields[eOut]
      (wireExtOut wm outP₁ outQ₁) (wireExtOut wm outP₂ outQ₂) := by
  intro i hi
  rw [wireExtOut_eq_at wm outP₁ outQ₁ i eOut hi, wireExtOut_eq_at wm outP₂ outQ₂ i eOut hi]
  unfold wireExtOutAt
  split
  · next gP' hg' =>
    rw [hSrc] at hg'; cases hg'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff wm.extOutLayout.fields[eOut] i.val).mp hi
    have hw : P.outLayout.fields[gP].width = wm.extOutLayout.fields[eOut].width := by
      simpa [hSrc] using wm.extOut_width eOut
    dsimp only; omega
  · next gQ hg => rw [hSrc] at hg; cases hg

/-- Helper: agree-on-field across `wireExtOut` for `.right` output source. -/
theorem wireExtOut_agree_right {P Q : RModule} (wm : ParWireMap P Q)
    {outP₁ outP₂ : Bits P.nOut} {outQ₁ outQ₂ : Bits Q.nOut}
    {eOut : Fin wm.extOutLayout.fields.size} {gQ : Fin Q.outLayout.fields.size}
    (hSrc : wm.extOut eOut = .right gQ)
    (hAg : AgreeOnField Q.outLayout.fields[gQ] outQ₁ outQ₂) :
    AgreeOnField wm.extOutLayout.fields[eOut]
      (wireExtOut wm outP₁ outQ₁) (wireExtOut wm outP₂ outQ₂) := by
  intro i hi
  rw [wireExtOut_eq_at wm outP₁ outQ₁ i eOut hi, wireExtOut_eq_at wm outP₂ outQ₂ i eOut hi]
  unfold wireExtOutAt
  split
  · next gP hg => rw [hSrc] at hg; cases hg
  · next gQ' hg' =>
    rw [hSrc] at hg'; cases hg'
    simp only [readMappedFieldBit]
    apply hAg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff wm.extOutLayout.fields[eOut] i.val).mp hi
    have hw : Q.outLayout.fields[gQ].width = wm.extOutLayout.fields[eOut].width := by
      simpa [hSrc] using wm.extOut_width eOut
    dsimp only; omega

/-- Well-founded sub-round fixpoint builder for `P ‖ Q`: given any downward-closed sets
`coneP`, `coneQ` of internal output fields on which `(baseP, baseQ)` already have valid
`P`/`Q` extensions under `extIn`, builds a full consistent synchronous round `(stP', stQ', oP, oQ)`
preserving `(baseP, baseQ)` on `coneP` and `coneQ`! -/
theorem par_subround_fixpoint (P Q : RModule) (wm : ParWireMap P Q) (ranks : Array Nat)
    (hAcyc : checkFieldAcyclic (parInternalEdges P Q wm) ranks = true)
    (extIn : Bits wm.extNIn) (stP : P.State) (stQ : Q.State)
    (coneP : Fin P.outLayout.fields.size → Bool) (coneQ : Fin Q.outLayout.fields.size → Bool)
    (hConeP : ∀ gP fP gQ, coneP gP = true → P.awaitDep gP fP = true → wm.inP fP = .peer gQ →
      coneQ gQ = true)
    (hConeQ : ∀ gQ fQ gP, coneQ gQ = true → Q.awaitDep gQ fQ = true → wm.inQ fQ = .peer gP →
      coneP gP = true)
    (baseP : Bits P.nOut) (baseQ : Bits Q.nOut)
    (hInitP : ∃ stP' outP', P.stepRel (wireInP wm extIn baseQ) stP stP' outP' ∧
      ∀ gP, coneP gP = true → AgreeOnField P.outLayout.fields[gP] baseP outP')
    (hInitQ : ∃ stQ' outQ', Q.stepRel (wireInQ wm extIn baseP) stQ stQ' outQ' ∧
      ∀ gQ, coneQ gQ = true → AgreeOnField Q.outLayout.fields[gQ] baseQ outQ') :
    ∃ stP' stQ' outP outQ,
      P.stepRel (wireInP wm extIn outQ) stP stP' outP ∧
      Q.stepRel (wireInQ wm extIn outP) stQ stQ' outQ ∧
      (∀ gP, coneP gP = true → AgreeOnField P.outLayout.fields[gP] baseP outP) ∧
      (∀ gQ, coneQ gQ = true → AgreeOnField Q.outLayout.fields[gQ] baseQ outQ) := by
  have hStep : ∀ r : Nat, ∃ curP curQ stP' outP' stQ' outQ',
      (∀ gP, coneP gP = true → AgreeOnField P.outLayout.fields[gP] baseP curP) ∧
      (∀ gQ, coneQ gQ = true → AgreeOnField Q.outLayout.fields[gQ] baseQ curQ) ∧
      P.stepRel (wireInP wm extIn curQ) stP stP' outP' ∧
      Q.stepRel (wireInQ wm extIn curP) stQ stQ' outQ' ∧
      (∀ gP, (coneP gP || decide (parNodeRank (P := P) (Q := Q) ranks (.inl gP) < r)) = true →
        AgreeOnField P.outLayout.fields[gP] curP outP') ∧
      (∀ gQ, (coneQ gQ || decide (parNodeRank (P := P) (Q := Q) ranks (.inr gQ) < r)) = true →
        AgreeOnField Q.outLayout.fields[gQ] curQ outQ') := by
    intro r
    induction r with
    | zero =>
      obtain ⟨stP', outP', hSP, hAgP⟩ := hInitP
      obtain ⟨stQ', outQ', hSQ, hAgQ⟩ := hInitQ
      refine ⟨baseP, baseQ, stP', outP', stQ', outQ',
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, hSP, hSQ, ?_, ?_⟩
      · intro gP h; simp only [Nat.not_lt_zero, decide_false, Bool.or_false] at h; exact hAgP gP h
      · intro gQ h; simp only [Nat.not_lt_zero, decide_false, Bool.or_false] at h; exact hAgQ gQ h
    | succ r ih =>
      obtain ⟨curP, curQ, stP', outP', stQ', outQ', hBP, hBQ, hSP, hSQ, hCP, hCQ⟩ := ih
      let nextP : Bits P.nOut := fun j =>
        let gP := ownerField P.outLayout j
        if parNodeRank (P := P) (Q := Q) ranks (.inl gP) ≤ r then outP' j else curP j
      let nextQ : Bits Q.nOut := fun j =>
        let gQ := ownerField Q.outLayout j
        if parNodeRank (P := P) (Q := Q) ranks (.inr gQ) ≤ r then outQ' j else curQ j
      have hNextPAgOut : ∀ gP,
          (coneP gP || decide (parNodeRank (P := P) (Q := Q) ranks (.inl gP) < r + 1)) = true →
          AgreeOnField P.outLayout.fields[gP] nextP outP' := by
        intro gP hg j hj
        dsimp only [nextP]
        rw [ownerField_unique P.outLayout hj]
        by_cases hle : parNodeRank (P := P) (Q := Q) ranks (.inl gP) ≤ r
        · simp [hle]
        · simp only [hle, ↓reduceIte]
          have hC : coneP gP = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
            rcases hg with hc | hlt
            · exact hc
            · omega
          exact hCP gP (by simp [hC]) j hj
      have hNextQAgOut : ∀ gQ,
          (coneQ gQ || decide (parNodeRank (P := P) (Q := Q) ranks (.inr gQ) < r + 1)) = true →
          AgreeOnField Q.outLayout.fields[gQ] nextQ outQ' := by
        intro gQ hg j hj
        dsimp only [nextQ]
        rw [ownerField_unique Q.outLayout hj]
        by_cases hle : parNodeRank (P := P) (Q := Q) ranks (.inr gQ) ≤ r
        · simp [hle]
        · simp only [hle, ↓reduceIte]
          have hC : coneQ gQ = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
            rcases hg with hc | hlt
            · exact hc
            · omega
          exact hCQ gQ (by simp [hC]) j hj
      have hNextPAgCur : ∀ gP,
          (coneP gP || decide (parNodeRank (P := P) (Q := Q) ranks (.inl gP) < r)) = true →
          AgreeOnField P.outLayout.fields[gP] curP nextP := by
        intro gP hg j hj
        dsimp only [nextP]
        rw [ownerField_unique P.outLayout hj]
        by_cases hle : parNodeRank (P := P) (Q := Q) ranks (.inl gP) ≤ r
        · simp only [hle, ↓reduceIte]; exact hCP gP hg j hj
        · simp [hle]
      have hNextQAgCur : ∀ gQ,
          (coneQ gQ || decide (parNodeRank (P := P) (Q := Q) ranks (.inr gQ) < r)) = true →
          AgreeOnField Q.outLayout.fields[gQ] curQ nextQ := by
        intro gQ hg j hj
        dsimp only [nextQ]
        rw [ownerField_unique Q.outLayout hj]
        by_cases hle : parNodeRank (P := P) (Q := Q) ranks (.inr gQ) ≤ r
        · simp only [hle, ↓reduceIte]; exact hCQ gQ hg j hj
        · simp [hle]
      let SP := fun gP => coneP gP || decide (parNodeRank (P := P) (Q := Q) ranks (.inl gP) < r + 1)
      let SQ := fun gQ => coneQ gQ || decide (parNodeRank (P := P) (Q := Q) ranks (.inr gQ) < r + 1)
      obtain ⟨stP'', outP'', hSP'', hAgP''⟩ :=
        P.causalExtend SP (wireInP wm extIn curQ) (wireInP wm extIn nextQ) stP stP' outP' hSP
          (fun gP hSg fP hDep => by
            cases hSrc : wm.inP fP with
            | ext e => exact wireInP_agree_ext wm hSrc (fun _ _ => rfl)
            | peer gQ =>
              apply wireInP_agree_peer wm hSrc
              apply hNextQAgCur gQ
              simp only [SP, Bool.or_eq_true, decide_eq_true_eq] at hSg ⊢
              rcases hSg with hc | hlt
              · exact Or.inl (hConeP gP fP gQ hc hDep hSrc)
              · have hRank := parAcyclic_right_to_left hAcyc hDep hSrc
                exact Or.inr (by omega))
      obtain ⟨stQ'', outQ'', hSQ'', hAgQ''⟩ :=
        Q.causalExtend SQ (wireInQ wm extIn curP) (wireInQ wm extIn nextP) stQ stQ' outQ' hSQ
          (fun gQ hSg fQ hDep => by
            cases hSrc : wm.inQ fQ with
            | ext e => exact wireInQ_agree_ext wm hSrc (fun _ _ => rfl)
            | peer gP =>
              apply wireInQ_agree_peer wm hSrc
              apply hNextPAgCur gP
              simp only [SQ, Bool.or_eq_true, decide_eq_true_eq] at hSg ⊢
              rcases hSg with hc | hlt
              · exact Or.inl (hConeQ gQ fQ gP hc hDep hSrc)
              · have hRank := parAcyclic_left_to_right hAcyc hDep hSrc
                exact Or.inr (by omega))
      refine ⟨nextP, nextQ, stP'', outP'', stQ'', outQ'', ?_, ?_, hSP'', hSQ'', ?_, ?_⟩
      · intro gP hc j hj
        exact (hBP gP hc j hj).trans (hNextPAgCur gP (by simp [hc]) j hj)
      · intro gQ hc j hj
        exact (hBQ gQ hc j hj).trans (hNextQAgCur gQ (by simp [hc]) j hj)
      · intro gP hg j hj
        exact (hNextPAgOut gP hg j hj).trans (hAgP'' gP hg j hj)
      · intro gQ hg j hj
        exact (hNextQAgOut gQ hg j hj).trans (hAgQ'' gQ hg j hj)
  have hBound : ∀ (u : ParNode P Q), parNodeRank ranks u < parMaxRank P Q ranks := by
    have hFoldMax : ∀ {α : Type} (xs : List α) (f : α → Nat) (init : Nat),
        init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init ∧
        ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init := by
      intro α xs f init
      induction xs generalizing init with
      | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons y ys ih =>
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (Nat.max init (f y))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hm
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 x hm
    intro u
    unfold parMaxRank
    have hP := hFoldMax (List.finRange P.outLayout.fields.size)
      (fun gP => parNodeRank (P := P) (Q := Q) ranks (.inl gP)) 0
    have hQ := hFoldMax (List.finRange Q.outLayout.fields.size)
      (fun gQ => parNodeRank (P := P) (Q := Q) ranks (.inr gQ))
      ((List.finRange P.outLayout.fields.size).foldl
        (fun acc gP => Nat.max acc (parNodeRank (P := P) (Q := Q) ranks (.inl gP))) 0)
    cases u with
    | inl gP =>
      exact Nat.lt_succ_of_le (Nat.le_trans (hP.2 gP (List.mem_finRange gP)) hQ.1)
    | inr gQ =>
      exact Nat.lt_succ_of_le (hQ.2 gQ (List.mem_finRange gQ))
  obtain ⟨curP, curQ, stP', outP', stQ', outQ', hBP, hBQ, hSP, hSQ, hCP, hCQ⟩ :=
    hStep (parMaxRank P Q ranks)
  have hEqP : curP = outP' := by
    funext j
    let gP := ownerField P.outLayout j
    have hLt : parNodeRank (P := P) (Q := Q) ranks (.inl gP) < parMaxRank P Q ranks :=
      hBound (.inl gP)
    exact hCP gP (by simp [hLt]) j (ownerField_contains P.outLayout j)
  have hEqQ : curQ = outQ' := by
    funext j
    let gQ := ownerField Q.outLayout j
    have hLt : parNodeRank (P := P) (Q := Q) ranks (.inr gQ) < parMaxRank P Q ranks :=
      hBound (.inr gQ)
    exact hCQ gQ (by simp [hLt]) j (ownerField_contains Q.outLayout j)
  rw [← hEqP] at hSP
  rw [← hEqQ] at hSQ
  exact ⟨stP', stQ', curP, curQ, hSP, hSQ, hBP, hBQ⟩

/-- Symmetric, associative binary parallel composition `P ‖ Q` with acyclic peer `await` graph
witnessed by `checkFieldAcyclic (parInternalEdges P Q wm) ranks = true`. Supports arbitrary
nesting depth `(A ‖ B) ‖ C` with bidirectional `valid`/`ready` false cycles! -/
def par (P Q : RModule) (wm : ParWireMap P Q) (ranks : Array Nat)
    (hAcyc : checkFieldAcyclic (parInternalEdges P Q wm) ranks = true)
    (extAssume : Bits wm.extNIn → P.State × Q.State → Prop := fun _ _ => True)
    (extGuarantee : Bits wm.extNIn → P.State × Q.State → Bits wm.extNOut → Prop :=
      fun _ _ _ => True) : RModule where
  nIn := wm.extNIn
  nOut := wm.extNOut
  inLayout := wm.extInLayout
  outLayout := wm.extOutLayout
  State := P.State × Q.State
  awaitDep := parAwaitDep P Q wm ranks
  initOk := fun st => P.initOk st.1 ∧ Q.initOk st.2
  assume := extAssume
  guarantee := extGuarantee
  stepRel := parStepRel P Q wm
  causalExtend := fun S extIn₁ extIn₂ st st₁' extOut₁ hStep hAgree => by
    rcases hStep with ⟨outP₁, outQ₁, hSP₁, hSQ₁, rfl⟩
    open Classical in
    let coneP : Fin P.outLayout.fields.size → Bool := fun gP =>
      decide (∀ e, parNodeExtDeps P Q wm ranks (.inl gP) e = true →
        AgreeOnField wm.extInLayout.fields[e] extIn₁ extIn₂)
    let coneQ : Fin Q.outLayout.fields.size → Bool := fun gQ =>
      decide (∀ e, parNodeExtDeps P Q wm ranks (.inr gQ) e = true →
        AgreeOnField wm.extInLayout.fields[e] extIn₁ extIn₂)
    have hExtP : ∀ gP fP e, P.awaitDep gP fP = true → wm.inP fP = .ext e →
        parNodeExtDeps P Q wm ranks (.inl gP) e = true := by
      intro gP fP e hDep hSrc
      unfold parNodeExtDeps parNodeExtDepsFuel
      rw [List.any_eq_true]
      exact ⟨fP, List.mem_finRange fP, by simp [hDep, hSrc]⟩
    have hPeerP : ∀ gP fP gQ e, P.awaitDep gP fP = true → wm.inP fP = .peer gQ →
        parNodeExtDeps P Q wm ranks (.inr gQ) e = true →
        parNodeExtDeps P Q wm ranks (.inl gP) e = true := by
      intro gP fP gQ e hDep hSrc hRec
      have hRank := parAcyclic_right_to_left hAcyc hDep hSrc
      have hMono := parNodeExtDepsFuel_mono P Q wm hRank (.inr gQ) e hRec
      unfold parNodeExtDeps parNodeExtDepsFuel
      rw [List.any_eq_true]
      exact ⟨fP, List.mem_finRange fP, by simp [hDep, hSrc, hMono]⟩
    have hExtQ : ∀ gQ fQ e, Q.awaitDep gQ fQ = true → wm.inQ fQ = .ext e →
        parNodeExtDeps P Q wm ranks (.inr gQ) e = true := by
      intro gQ fQ e hDep hSrc
      unfold parNodeExtDeps parNodeExtDepsFuel
      rw [List.any_eq_true]
      exact ⟨fQ, List.mem_finRange fQ, by simp [hDep, hSrc]⟩
    have hPeerQ : ∀ gQ fQ gP e, Q.awaitDep gQ fQ = true → wm.inQ fQ = .peer gP →
        parNodeExtDeps P Q wm ranks (.inl gP) e = true →
        parNodeExtDeps P Q wm ranks (.inr gQ) e = true := by
      intro gQ fQ gP e hDep hSrc hRec
      have hRank := parAcyclic_left_to_right hAcyc hDep hSrc
      have hMono := parNodeExtDepsFuel_mono P Q wm hRank (.inl gP) e hRec
      unfold parNodeExtDeps parNodeExtDepsFuel
      rw [List.any_eq_true]
      exact ⟨fQ, List.mem_finRange fQ, by simp [hDep, hSrc, hMono]⟩
    have hInitP := P.causalExtend coneP (wireInP wm extIn₁ outQ₁) (wireInP wm extIn₂ outQ₁)
      st.1 st₁'.1 outP₁ hSP₁ (fun gP hCP fP hDep => by
        have hAll := of_decide_eq_true hCP
        cases hSrc : wm.inP fP with
        | ext e => exact wireInP_agree_ext wm hSrc (hAll e (hExtP gP fP e hDep hSrc))
        | peer gQ => exact wireInP_agree_peer wm hSrc (fun _ _ => rfl))
    have hInitQ := Q.causalExtend coneQ (wireInQ wm extIn₁ outP₁) (wireInQ wm extIn₂ outP₁)
      st.2 st₁'.2 outQ₁ hSQ₁ (fun gQ hCQ fQ hDep => by
        have hAll := of_decide_eq_true hCQ
        cases hSrc : wm.inQ fQ with
        | ext e => exact wireInQ_agree_ext wm hSrc (hAll e (hExtQ gQ fQ e hDep hSrc))
        | peer gP => exact wireInQ_agree_peer wm hSrc (fun _ _ => rfl))
    obtain ⟨stP₂', stQ₂', outP₂, outQ₂, hSP₂, hSQ₂, hAgP, hAgQ⟩ :=
      par_subround_fixpoint P Q wm ranks hAcyc extIn₂ st.1 st.2 coneP coneQ
        (fun gP fP gQ hCP hDep hSrc =>
          decide_eq_true fun e he => (of_decide_eq_true hCP) e (hPeerP gP fP gQ e hDep hSrc he))
        (fun gQ fQ gP hCQ hDep hSrc =>
          decide_eq_true fun e he => (of_decide_eq_true hCQ) e (hPeerQ gQ fQ gP e hDep hSrc he))
        outP₁ outQ₁ hInitP hInitQ
    refine ⟨(stP₂', stQ₂'), wireExtOut wm outP₂ outQ₂,
      ⟨outP₂, outQ₂, hSP₂, hSQ₂, rfl⟩, fun eOut hSe => ?_⟩
    cases hSrc : wm.extOut eOut with
    | left gP =>
      apply wireExtOut_agree_left wm hSrc
      apply hAgP gP
      refine decide_eq_true fun e he => hAgree eOut hSe e ?_
      simp [parAwaitDep, hSrc, he]
    | right gQ =>
      apply wireExtOut_agree_right wm hSrc
      apply hAgQ gQ
      refine decide_eq_true fun e he => hAgree eOut hSe e ?_
      simp [parAwaitDep, hSrc, he]
  receptive := fun extIn st => by
    obtain ⟨stP', stQ', outP, outQ, hSP, hSQ, _, _⟩ :=
      par_subround_fixpoint P Q wm ranks hAcyc extIn st.1 st.2
        (fun _ => false) (fun _ => false)
        (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (Bits.zero P.nOut) (Bits.zero Q.nOut)
        (by obtain ⟨s', o', h⟩ := P.receptive (wireInP wm extIn (Bits.zero Q.nOut)) st.1
            exact ⟨s', o', h, fun _ h' => by cases h'⟩)
        (by obtain ⟨s', o', h⟩ := Q.receptive (wireInQ wm extIn (Bits.zero P.nOut)) st.2
            exact ⟨s', o', h, fun _ h' => by cases h'⟩)
    exact ⟨(stP', stQ'), wireExtOut wm outP outQ, outP, outQ, hSP, hSQ, rfl⟩

/-! ## 4. Selective Interface Hiding (`RModule.hide`) -/

/-- List of bit widths of the kept output fields `keep`. -/
def keptFieldWidths {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) : List Nat :=
  keep.toList.map fun g => outLayout.fields[g].width

theorem keptFieldWidths_pos {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) :
    ∀ w ∈ keptFieldWidths outLayout keep, 0 < w := by
  intro w hw
  rcases List.mem_map.mp hw with ⟨g, _, rfl⟩
  exact (outLayout.fields_bounds g).1

/-- Output `PortLayout` for the kept output fields `keep`. -/
def hiddenOutLayout {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) :
    PortLayout (keptFieldWidths outLayout keep).sum :=
  PortLayout.ofWidths (keptFieldWidths outLayout keep) (keptFieldWidths_pos outLayout keep)

private theorem mkSpans_length (ws : List Nat) (pos : Nat) :
    (PortLayout.mkSpans ws pos).length = ws.length := by
  induction ws generalizing pos with
  | nil => rfl
  | cons _ _ ih => simp [PortLayout.mkSpans, ih]

private theorem mkSpans_getElem_width (ws : List Nat) (pos : Nat) (k : Nat) (hk : k < ws.length) :
    ((PortLayout.mkSpans ws pos)[k]'(by rw [mkSpans_length]; exact hk)).width = ws[k] := by
  induction ws generalizing pos k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (pos + w) k' (by simpa using hk)

theorem hiddenOutLayout_size {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) :
    (hiddenOutLayout outLayout keep).fields.size = keep.size := by
  simp [hiddenOutLayout, PortLayout.ofWidths, mkSpans_length, keptFieldWidths]

theorem hiddenOutLayout_width {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size))
    (k : Fin (hiddenOutLayout outLayout keep).fields.size) :
    let hk := Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size outLayout keep)
    outLayout.fields[keep[k.val]'hk].width = (hiddenOutLayout outLayout keep).fields[k].width := by
  have hkSz : k.val < keep.size := Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size outLayout keep)
  have hk' : k.val < (keptFieldWidths outLayout keep).length := by
    simpa [keptFieldWidths] using hkSz
  have hw := mkSpans_getElem_width (keptFieldWidths outLayout keep) 0 k.val hk'
  have hL : (keptFieldWidths outLayout keep)[k.val]'hk' =
      outLayout.fields[keep[k.val]'hkSz].width := by
    simp [keptFieldWidths]
  rw [hL] at hw
  exact hw.symm

/-- Project one bit of `fullOut : Bits nOut` at output field `k` of `hiddenOutLayout`. -/
def projectFieldsAt {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) (fullOut : Bits nOut)
    (i : Fin (keptFieldWidths outLayout keep).sum)
    (k : Fin (hiddenOutLayout outLayout keep).fields.size)
    (hCont : (hiddenOutLayout outLayout keep).fields[k].contains i.val = true) : Bool :=
  let g := keep[k.val]'(Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size outLayout keep))
  readMappedFieldBit outLayout.fields[g] (hiddenOutLayout outLayout keep).fields[k]
    (hiddenOutLayout_width outLayout keep k) (outLayout.fields_bounds g).2 fullOut i hCont

/-- Project `fullOut : Bits nOut` onto the kept output fields `keep`. -/
def projectFields {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) (fullOut : Bits nOut) :
    Bits (keptFieldWidths outLayout keep).sum :=
  let hLayout := hiddenOutLayout outLayout keep
  fun i => projectFieldsAt outLayout keep fullOut i (ownerField hLayout i)
    (ownerField_contains hLayout i)

private theorem projectFields_eq_at {nOut : Nat} (outLayout : PortLayout nOut)
    (keep : Array (Fin outLayout.fields.size)) (fullOut : Bits nOut)
    (i : Fin (keptFieldWidths outLayout keep).sum)
    (k : Fin (hiddenOutLayout outLayout keep).fields.size)
    (hCont : (hiddenOutLayout outLayout keep).fields[k].contains i.val = true) :
    projectFields outLayout keep fullOut i = projectFieldsAt outLayout keep fullOut i k hCont := by
  unfold projectFields
  have hk := ownerField_unique (hiddenOutLayout outLayout keep) hCont
  cases hk
  rfl

/-- Selective internal wire hiding (`hide`): exposes only the output fields listed in `keep`
while preserving `P`'s state space, transitions, `causalExtend`, and `receptive`. -/
def hide (P : RModule) (keep : Array (Fin P.outLayout.fields.size)) : RModule where
  nIn := P.nIn
  nOut := (keptFieldWidths P.outLayout keep).sum
  inLayout := P.inLayout
  outLayout := hiddenOutLayout P.outLayout keep
  State := P.State
  awaitDep := fun k f =>
    P.awaitDep (keep[k.val]'(Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size P.outLayout keep))) f
  initOk := P.initOk
  assume := P.assume
  guarantee := fun inp st out =>
    ∃ fullOut, P.guarantee inp st fullOut ∧ out = projectFields P.outLayout keep fullOut
  stepRel := fun inp st st' out =>
    ∃ fullOut, P.stepRel inp st st' fullOut ∧ out = projectFields P.outLayout keep fullOut
  causalExtend := fun S inp₁ inp₂ st st₁' out₁ hStep hAgree => by
    rcases hStep with ⟨fullOut₁, hP₁, rfl⟩
    let SP : Fin P.outLayout.fields.size → Bool := fun g =>
      (List.finRange (hiddenOutLayout P.outLayout keep).fields.size).any fun k =>
        let gK := keep[k.val]'(Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size P.outLayout keep))
        S k && (gK == g)
    obtain ⟨st₂', fullOut₂, hP₂, hAgFull⟩ := P.causalExtend SP inp₁ inp₂ st st₁' fullOut₁ hP₁
      (fun g hSg f hDep => by
        rw [List.any_eq_true] at hSg
        rcases hSg with ⟨k, _, hk⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with ⟨hSk, hEq⟩
        rw [← hEq] at hDep
        exact hAgree k hSk f hDep)
    refine ⟨st₂', projectFields P.outLayout keep fullOut₂, ⟨fullOut₂, hP₂, rfl⟩,
      fun k hSk i hi => ?_⟩
    rw [projectFields_eq_at P.outLayout keep fullOut₁ i k hi,
        projectFields_eq_at P.outLayout keep fullOut₂ i k hi]
    unfold projectFieldsAt
    simp only [readMappedFieldBit]
    let g := keep[k.val]'(Nat.lt_of_lt_of_eq k.isLt (hiddenOutLayout_size P.outLayout keep))
    have hSg : SP g = true := by
      rw [List.any_eq_true]
      exact ⟨k, List.mem_finRange k, by simp [hSk, g]⟩
    apply hAgFull g hSg
    rw [FieldSpan.contains_iff]
    have hc := (FieldSpan.contains_iff (hiddenOutLayout P.outLayout keep).fields[k] i.val).mp hi
    have hw := hiddenOutLayout_width P.outLayout keep k
    dsimp only [g] at hw ⊢
    omega
  receptive := fun inp st => by
    obtain ⟨st', fullOut, hP⟩ := P.receptive inp st
    exact ⟨st', projectFields P.outLayout keep fullOut, fullOut, hP, rfl⟩

/-- Swap left and right components of a `ParWireMap` (for commutativity of `par`). -/
def ParWireMap.swap {P Q : RModule} (wm : ParWireMap P Q) : ParWireMap Q P where
  extNIn := wm.extNIn
  extNOut := wm.extNOut
  extInLayout := wm.extInLayout
  extOutLayout := wm.extOutLayout
  inP := wm.inQ
  inQ := wm.inP
  extOut := fun eOut => match wm.extOut eOut with | .left gP => .right gP | .right gQ => .left gQ
  inP_width := wm.inQ_width
  inQ_width := wm.inP_width
  extOut_width := fun eOut => by
    have h := wm.extOut_width eOut
    cases hSrc : wm.extOut eOut <;> simpa [hSrc] using h

end RModule

end

public section

namespace RModule

/-! ## 5. Refinement Preorder, Congruence & Reduction Theorems (`<= std3`) -/

theorem Refines.refl (P : RModule) : Refines P P rfl rfl :=
  fun _ _ h => h

theorem Refines.trans {P Q R : RModule} {hIn1 : P.nIn = Q.nIn} {hOut1 : P.nOut = Q.nOut}
    {hIn2 : Q.nIn = R.nIn} {hOut2 : Q.nOut = R.nOut}
    (h1 : Refines P Q hIn1 hOut1) (h2 : Refines Q R hIn2 hOut2) :
    Refines P R (hIn1.trans hIn2) (hOut1.trans hOut2) := by
  intro trIn trOut hP
  have hQ := h1 trIn trOut hP
  have hR := h2 _ _ hQ
  simpa [Bits.cast_cast] using hR

/-- `ofSeqCircuit` is deterministic. -/
theorem ofSeqCircuit_deterministic (c : SeqCircuit) (inL : PortLayout c.nIn)
    (outL : PortLayout c.nOut) (dep : Fin outL.fields.size → Fin inL.fields.size → Bool)
    (hResp : RespectsFieldOutDeps c (iface := ⟨c.nIn, c.nOut⟩) rfl rfl inL outL dep)
    (guar : Bits c.nIn → Bits c.nReg → Bits c.nOut → Prop) :
    (ofSeqCircuit c inL outL dep hResp guar).Deterministic := by
  intro inp st st₁' out₁ st₂' out₂ h1 h2
  rcases h1 with ⟨rfl, rfl⟩
  rcases h2 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Exact characterization of `Exec` for `ofSeqCircuit`: state trace is `stateAt` and
output trace is `runTrace ... .2`. -/
theorem ofSeqCircuit_exec_iff (c : SeqCircuit) (inL : PortLayout c.nIn) (outL : PortLayout c.nOut)
    (dep : Fin outL.fields.size → Fin inL.fields.size → Bool)
    (hResp : RespectsFieldOutDeps c (iface := ⟨c.nIn, c.nOut⟩) rfl rfl inL outL dep)
    (guar : Bits c.nIn → Bits c.nReg → Bits c.nOut → Prop)
    (trIn : Nat → Bits c.nIn) (trOut : Nat → Bits c.nOut) (trSt : Nat → Bits c.nReg) :
    (ofSeqCircuit c inL outL dep hResp guar).Exec trIn trOut trSt ↔
      c.initOk (trSt 0) ∧
      (∀ t, trSt t = stateAt c (trSt 0) trIn t) ∧
      (∀ t, trOut t = (runTrace c (trSt 0) trIn t).2) := by
  constructor
  · rintro ⟨hInit, hStep⟩
    have hSt : ∀ t, trSt t = stateAt c (trSt 0) trIn t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih => rw [(hStep k).1, ih]; rfl
    exact ⟨hInit, hSt, fun t => by rw [(hStep t).2, hSt t]; rfl⟩
  · rintro ⟨hInit, hSt, hOut⟩
    refine ⟨hInit, fun t => ⟨?_, ?_⟩⟩
    · rw [hSt (t + 1), hSt t]; rfl
    · rw [hOut t, hSt t]; rfl

/-- Reduction from `Model.TraceEquiv` to `RModule.Refines` (for modules with `assume = True`
and total initial-state match `∀ sI0, impl.initOk sI0 → ∃ sG0, gold.initOk sG0 ∧ R0 sG0 sI0`). -/
theorem ofSeqCircuit_refines_of_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {R0 : Bits gold.nReg → Bits impl.nReg → Prop}
    (hTE : TraceEquiv gold impl hIn hOut R0)
    (hAssG : ∀ inp st, gold.assume inp st) (hAssI : ∀ inp st, impl.assume inp st)
    (hInitMatch : ∀ sI0, impl.initOk sI0 → ∃ sG0, gold.initOk sG0 ∧ R0 sG0 sI0)
    (inLI : PortLayout impl.nIn) (outLI : PortLayout impl.nOut)
    (depI : Fin outLI.fields.size → Fin inLI.fields.size → Bool)
    (hRespI : RespectsFieldOutDeps impl (iface := ⟨impl.nIn, impl.nOut⟩) rfl rfl inLI outLI depI)
    (inLG : PortLayout gold.nIn) (outLG : PortLayout gold.nOut)
    (depG : Fin outLG.fields.size → Fin inLG.fields.size → Bool)
    (hRespG : RespectsFieldOutDeps gold (iface := ⟨gold.nIn, gold.nOut⟩) rfl rfl inLG outLG depG) :
    Refines (ofSeqCircuit impl inLI outLI depI hRespI)
      (ofSeqCircuit gold inLG outLG depG hRespG) hIn hOut := by
  intro trIn trOut ⟨trStI, hExecI⟩
  obtain ⟨hInitI, _, hOutI⟩ :=
    (ofSeqCircuit_exec_iff impl inLI outLI depI hRespI _ _ _ _).mp hExecI
  obtain ⟨sG0, hInitG, hR0⟩ := hInitMatch (trStI 0) hInitI
  let trG : Nat → Bits gold.nIn := fun t => Bits.cast hIn (trIn t)
  have hTrCast : (fun t => Bits.cast hIn.symm (trG t)) = trIn := by
    funext t i; simp [trG, Bits.cast]
  have hEqOut := hTE sG0 (trStI 0) hInitG hInitI hR0 trG
    (fun t => hAssG _ _) (fun t => hAssI _ _)
  refine ⟨stateAt gold sG0 trG,
    (ofSeqCircuit_exec_iff gold inLG outLG depG hRespG _ _ _ _).mpr ⟨hInitG, fun _ => rfl, ?_⟩⟩
  intro t
  have ht := hEqOut t
  rw [hTrCast] at ht
  change Bits.cast hOut (trOut t) = (runTrace gold sG0 trG t).2
  rw [hOutI t, ht]

/-- Converse reduction: `RModule.Refines` between deterministic `ofSeqCircuit`s with unique
related initial states implies `Model.TraceEquiv`. -/
theorem ofSeqCircuit_traceEquiv_of_refines {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (inLI : PortLayout impl.nIn) (outLI : PortLayout impl.nOut)
    (depI : Fin outLI.fields.size → Fin inLI.fields.size → Bool)
    (hRespI : RespectsFieldOutDeps impl (iface := ⟨impl.nIn, impl.nOut⟩) rfl rfl inLI outLI depI)
    (inLG : PortLayout gold.nIn) (outLG : PortLayout gold.nOut)
    (depG : Fin outLG.fields.size → Fin inLG.fields.size → Bool)
    (hRespG : RespectsFieldOutDeps gold (iface := ⟨gold.nIn, gold.nOut⟩) rfl rfl inLG outLG depG)
    (hGoldDetInit : ∀ s₁ s₂, gold.initOk s₁ → gold.initOk s₂ → s₁ = s₂)
    (hRef : Refines (ofSeqCircuit impl inLI outLI depI hRespI)
      (ofSeqCircuit gold inLG outLG depG hRespG) hIn hOut) :
    TraceEquiv gold impl hIn hOut (fun _ _ => True) := by
  intro sG0 sI0 hInitG hInitI _ tr trI _ _ t
  let trOutI : Nat → Bits impl.nOut := fun k => (runTrace impl sI0 trI k).2
  have hExecI : (ofSeqCircuit impl inLI outLI depI hRespI).ExecTrace trI trOutI :=
    ⟨stateAt impl sI0 trI,
     (ofSeqCircuit_exec_iff impl inLI outLI depI hRespI _ _ _ _).mpr
       ⟨hInitI, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨trStG, hExecG⟩ := hRef trI trOutI hExecI
  obtain ⟨hInitG', _, hOutG⟩ :=
    (ofSeqCircuit_exec_iff gold inLG outLG depG hRespG _ _ _ _).mp hExecG
  have hsEq : trStG 0 = sG0 := hGoldDetInit (trStG 0) sG0 hInitG' hInitG
  have hTrEq : (fun k => Bits.cast hIn (trI k)) = tr := by
    funext k; simp [trI]
  have ht := hOutG t
  change Bits.cast hOut (trOutI t) =
    (runTrace gold (trStG 0) (fun k => Bits.cast hIn (trI k)) t).2 at ht
  rw [hsEq, hTrEq] at ht
  exact ht

/-- Reduction from `TernaryX.TernaryTraceRefines` to `RModule.Refines` against `ofTernary`. -/
theorem ofSeqCircuit_refines_ofTernary {spec : TernaryCircuit} {impl : SeqCircuit}
    {hIn : impl.nIn = spec.nIn} {hOut : impl.nOut = spec.nOut}
    (inLI : PortLayout impl.nIn) (outLI : PortLayout impl.nOut)
    (depI : Fin outLI.fields.size → Fin inLI.fields.size → Bool)
    (hRespI : RespectsFieldOutDeps impl (iface := ⟨impl.nIn, impl.nOut⟩) rfl rfl inLI outLI depI)
    (inLS : PortLayout spec.nIn) (outLS : PortLayout spec.nOut)
    (depS : Fin outLS.fields.size → Fin inLS.fields.size → Bool)
    (hRespS : RespectsTriFieldOutDeps spec inLS outLS depS)
    (hRef : ∀ (sI0 : Bits impl.nReg) (trIn : Nat → Bits impl.nIn),
      impl.initOk sI0 →
      ∃ sS0 : TriBits spec.nReg, spec.initOk sS0 ∧
        ∀ t j, TriRefines
          ((spec.runTrace sS0 (fun k => TriBits.ofBits (Bits.cast hIn (trIn k))) t).2 j)
          (Tri.ofBool (Bits.cast hOut (runTrace impl sI0 trIn t).2 j))) :
    Refines (ofSeqCircuit impl inLI outLI depI hRespI)
      (ofTernary spec inLS outLS depS hRespS) hIn hOut := by
  intro trIn trOut ⟨trStI, hExecI⟩
  obtain ⟨hInitI, _, hOutI⟩ := (ofSeqCircuit_exec_iff impl inLI outLI depI hRespI _ _ _ _).mp hExecI
  obtain ⟨sS0, hInitS, hTri⟩ := hRef (trStI 0) trIn hInitI
  let trS : Nat → TriBits spec.nIn := fun k => TriBits.ofBits (Bits.cast hIn (trIn k))
  refine ⟨spec.stateAt sS0 trS, hInitS, fun t => ⟨rfl, fun j => ?_⟩⟩
  have hj := hTri t j
  rw [← hOutI t] at hj
  exact hj

/-- **Compositional Congruence for Binary Parallel Composition (`par_refines_congr`, `<= std3`):**
if `P₁ ⊑ Q₁` and `P₂ ⊑ Q₂` with matching port layouts and wiring, then `P₁ ‖ P₂ ⊑ Q₁ ‖ Q₂`! -/
theorem par_refines_congr {P₁ P₂ Q₁ Q₂ : RModule}
    (wmP : ParWireMap P₁ P₂) (wmQ : ParWireMap Q₁ Q₂)
    {ranksP ranksQ : Array Nat}
    (hAcycP : checkFieldAcyclic (parInternalEdges P₁ P₂ wmP) ranksP = true)
    (hAcycQ : checkFieldAcyclic (parInternalEdges Q₁ Q₂ wmQ) ranksQ = true)
    (hIn1 : P₁.nIn = Q₁.nIn) (hOut1 : P₁.nOut = Q₁.nOut)
    (hIn2 : P₂.nIn = Q₂.nIn) (hOut2 : P₂.nOut = Q₂.nOut)
    (hExtIn : wmP.extNIn = wmQ.extNIn) (hExtOut : wmP.extNOut = wmQ.extNOut)
    (hWire1 : ∀ extIn out2,
      Bits.cast hIn1 (wireInP wmP extIn out2) =
        wireInP wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut2 out2))
    (hWire2 : ∀ extIn out1,
      Bits.cast hIn2 (wireInQ wmP extIn out1) =
        wireInQ wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut1 out1))
    (hWireOut : ∀ out1 out2,
      Bits.cast hExtOut (wireExtOut wmP out1 out2) =
        wireExtOut wmQ (Bits.cast hOut1 out1) (Bits.cast hOut2 out2))
    (hRef1 : Refines P₁ Q₁ hIn1 hOut1) (hRef2 : Refines P₂ Q₂ hIn2 hOut2) :
    Refines (par P₁ P₂ wmP ranksP hAcycP) (par Q₁ Q₂ wmQ ranksQ hAcycQ) hExtIn hExtOut := by
  intro trIn trOut ⟨trSt, hInit, hStep⟩
  have hWit : ∀ t, ∃ p : Bits P₁.nOut × Bits P₂.nOut,
      P₁.stepRel (wireInP wmP (trIn t) p.2) (trSt t).1 (trSt (t + 1)).1 p.1 ∧
      P₂.stepRel (wireInQ wmP (trIn t) p.1) (trSt t).2 (trSt (t + 1)).2 p.2 ∧
      trOut t = wireExtOut wmP p.1 p.2 := fun t => by
    rcases hStep t with ⟨o1, o2, h1, h2, h3⟩
    exact ⟨(o1, o2), h1, h2, h3⟩
  let out1 : Nat → Bits P₁.nOut := fun t => (Classical.choose (hWit t)).1
  let out2 : Nat → Bits P₂.nOut := fun t => (Classical.choose (hWit t)).2
  have hSpec : ∀ t,
      P₁.stepRel (wireInP wmP (trIn t) (out2 t)) (trSt t).1 (trSt (t + 1)).1 (out1 t) ∧
      P₂.stepRel (wireInQ wmP (trIn t) (out1 t)) (trSt t).2 (trSt (t + 1)).2 (out2 t) ∧
      trOut t = wireExtOut wmP (out1 t) (out2 t) := fun t => Classical.choose_spec (hWit t)
  have hTr1 : P₁.ExecTrace (fun t => wireInP wmP (trIn t) (out2 t)) out1 :=
    ⟨fun t => (trSt t).1, hInit.1, fun t => (hSpec t).1⟩
  have hTr2 : P₂.ExecTrace (fun t => wireInQ wmP (trIn t) (out1 t)) out2 :=
    ⟨fun t => (trSt t).2, hInit.2, fun t => (hSpec t).2.1⟩
  obtain ⟨trStQ1, hInitQ1, hStepQ1⟩ := hRef1 _ _ hTr1
  obtain ⟨trStQ2, hInitQ2, hStepQ2⟩ := hRef2 _ _ hTr2
  refine ⟨fun t => (trStQ1 t, trStQ2 t), ⟨hInitQ1, hInitQ2⟩, fun t => ?_⟩
  refine ⟨Bits.cast hOut1 (out1 t), Bits.cast hOut2 (out2 t), ?_, ?_, ?_⟩
  · have h1 := hStepQ1 t
    have hw1 := hWire1 (trIn t) (out2 t)
    change Q₁.stepRel (Bits.cast hIn1 (wireInP wmP (trIn t) (out2 t))) (trStQ1 t) (trStQ1 (t + 1))
      (Bits.cast hOut1 (out1 t)) at h1
    rw [hw1] at h1
    exact h1
  · have h2 := hStepQ2 t
    have hw2 := hWire2 (trIn t) (out1 t)
    change Q₂.stepRel (Bits.cast hIn2 (wireInQ wmP (trIn t) (out1 t))) (trStQ2 t) (trStQ2 (t + 1))
      (Bits.cast hOut2 (out2 t)) at h2
    rw [hw2] at h2
    exact h2
  · change Bits.cast hExtOut (trOut t) = _
    rw [(hSpec t).2.2, hWireOut]

/-- **Compositional Congruence for Hiding (`hide_refines_congr`, `<= std3`):**
if `P ⊑ Q` and `keepP`/`keepQ` project identical output bits, then `P.hide keepP ⊑ Q.hide keepQ`. -/
theorem hide_refines_congr {P Q : RModule}
    (keepP : Array (Fin P.outLayout.fields.size))
    (keepQ : Array (Fin Q.outLayout.fields.size))
    {hIn : P.nIn = Q.nIn} {hOut : P.nOut = Q.nOut}
    (hHideOut : (keptFieldWidths P.outLayout keepP).sum = (keptFieldWidths Q.outLayout keepQ).sum)
    (hProj : ∀ fullOut : Bits P.nOut,
      Bits.cast hHideOut (projectFields P.outLayout keepP fullOut) =
        projectFields Q.outLayout keepQ (Bits.cast hOut fullOut))
    (hRef : Refines P Q hIn hOut) :
    Refines (hide P keepP) (hide Q keepQ) hIn hHideOut := by
  intro trIn trOut ⟨trStP, hInitP, hStepP⟩
  let fullOut : Nat → Bits P.nOut := fun t => Classical.choose (hStepP t)
  have hFullSpec : ∀ t, P.stepRel (trIn t) (trStP t) (trStP (t + 1)) (fullOut t) ∧
      trOut t = projectFields P.outLayout keepP (fullOut t) :=
    fun t => Classical.choose_spec (hStepP t)
  obtain ⟨trStQ, hInitQ, hStepQ⟩ := hRef trIn fullOut ⟨trStP, hInitP, fun t => (hFullSpec t).1⟩
  refine ⟨trStQ, hInitQ, fun t => ⟨Bits.cast hOut (fullOut t), hStepQ t, ?_⟩⟩
  change Bits.cast hHideOut (trOut t) = _
  rw [(hFullSpec t).2, hProj]

/-- Symmetry / commutativity of `RModule.par`: `P ‖ Q ⊑ Q ‖ P` under `wm.swap`. -/
theorem par_comm_refines (P Q : RModule) (wm : ParWireMap P Q)
    {ranksPQ ranksQP : Array Nat}
    (hAcycPQ : checkFieldAcyclic (parInternalEdges P Q wm) ranksPQ = true)
    (hAcycQP : checkFieldAcyclic (parInternalEdges Q P wm.swap) ranksQP = true) :
    Refines (par P Q wm ranksPQ hAcycPQ) (par Q P wm.swap ranksQP hAcycQP) rfl rfl := by
  intro trIn trOut ⟨trSt, hInit, hStep⟩
  refine ⟨fun t => ((trSt t).2, (trSt t).1), ⟨hInit.2, hInit.1⟩, fun t => ?_⟩
  rcases hStep t with ⟨outP, outQ, hP, hQ, hOut⟩
  have hInQSwap : wireInP wm.swap (trIn t) outP = wireInQ wm (trIn t) outP := by
    funext i
    unfold wireInP wireInQ wireInPAt wireInQAt
    dsimp only [ParWireMap.swap]
    split <;> (next x hx => split <;> (next y hy => rw [hx] at hy; cases hy; try rfl))
  have hInPSwap : wireInQ wm.swap (trIn t) outQ = wireInP wm (trIn t) outQ := by
    funext i
    unfold wireInP wireInQ wireInPAt wireInQAt
    dsimp only [ParWireMap.swap]
    split <;> (next x hx => split <;> (next y hy => rw [hx] at hy; cases hy; try rfl))
  refine ⟨outQ, outP, ?_, ?_, ?_⟩
  · change Q.stepRel (wireInP wm.swap (trIn t) outP) (trSt t).2 (trSt (t + 1)).2 outQ
    rw [hInQSwap]; exact hQ
  · change P.stepRel (wireInQ wm.swap (trIn t) outQ) (trSt t).1 (trSt (t + 1)).1 outP
    rw [hInPSwap]; exact hP
  · change trOut t = wireExtOut wm.swap outQ outP
    rw [hOut]
    funext i
    unfold wireExtOut wireExtOutAt
    dsimp only [ParWireMap.swap]
    split
    · next gP hgP =>
      split
      · next gQ hgQ => rw [hgP] at hgQ; cases hgQ
      · next gP' hgP' => rw [hgP] at hgP'; cases hgP'; rfl
    · next gQ hgQ =>
      split
      · next gQ' hgQ' => rw [hgQ] at hgQ'; cases hgQ'; rfl
      · next gP hgP => rw [hgQ] at hgP; cases hgP

/-- Associativity of `RModule.par`: any two parenthesizations `(P ‖ Q) ‖ R` and `P ‖ (Q ‖ R)`
whose wire maps agree on component inputs and external outputs refine each other (`<= std3`). -/
theorem par_assoc_refines {P Q R : RModule}
    (wmPQ : ParWireMap P Q) (ranksPQ : Array Nat)
    (hAcycPQ : checkFieldAcyclic (parInternalEdges P Q wmPQ) ranksPQ = true)
    (wmPQR : ParWireMap (par P Q wmPQ ranksPQ hAcycPQ) R) (ranksPQR : Array Nat)
    (hAcycPQR :
      checkFieldAcyclic (parInternalEdges (par P Q wmPQ ranksPQ hAcycPQ) R wmPQR) ranksPQR = true)
    (wmQR : ParWireMap Q R) (ranksQR : Array Nat)
    (hAcycQR : checkFieldAcyclic (parInternalEdges Q R wmQR) ranksQR = true)
    (wmP_QR : ParWireMap P (par Q R wmQR ranksQR hAcycQR)) (ranksP_QR : Array Nat)
    (hAcycP_QR :
      checkFieldAcyclic (parInternalEdges P (par Q R wmQR ranksQR hAcycQR) wmP_QR) ranksP_QR =
        true)
    (hIn : wmPQR.extNIn = wmP_QR.extNIn) (hOut : wmPQR.extNOut = wmP_QR.extNOut)
    (hWireP : ∀ (extIn : Bits wmPQR.extNIn) (outQ : Bits Q.nOut) (outR : Bits R.nOut),
      wireInP wmPQ (wireInP wmPQR extIn outR) outQ =
        wireInP wmP_QR (Bits.cast hIn extIn) (wireExtOut wmQR outQ outR))
    (hWireQ : ∀ (extIn : Bits wmPQR.extNIn) (outP : Bits P.nOut) (outR : Bits R.nOut),
      wireInQ wmPQ (wireInP wmPQR extIn outR) outP =
        wireInP wmQR (wireInQ wmP_QR (Bits.cast hIn extIn) outP) outR)
    (hWireR : ∀ (extIn : Bits wmPQR.extNIn) (outP : Bits P.nOut) (outQ : Bits Q.nOut),
      wireInQ wmPQR extIn (wireExtOut wmPQ outP outQ) =
        wireInQ wmQR (wireInQ wmP_QR (Bits.cast hIn extIn) outP) outQ)
    (hWireOut : ∀ (outP : Bits P.nOut) (outQ : Bits Q.nOut) (outR : Bits R.nOut),
      Bits.cast hOut (wireExtOut wmPQR (wireExtOut wmPQ outP outQ) outR) =
        wireExtOut wmP_QR outP (wireExtOut wmQR outQ outR)) :
    Refines
      (par (par P Q wmPQ ranksPQ hAcycPQ) R wmPQR ranksPQR hAcycPQR)
      (par P (par Q R wmQR ranksQR hAcycQR) wmP_QR ranksP_QR hAcycP_QR)
      hIn hOut := by
  intro trIn trOut ⟨trSt, hInit, hStep⟩
  refine ⟨fun t => ((trSt t).1.1, ((trSt t).1.2, (trSt t).2)),
    ⟨hInit.1.1, ⟨hInit.1.2, hInit.2⟩⟩, fun t => ?_⟩
  rcases hStep t with ⟨outPQ, outR, ⟨outP, outQ, hP, hQ, rfl⟩, hR, hOutEq⟩
  refine ⟨outP, wireExtOut wmQR outQ outR, ?_, ⟨outQ, outR, ?_, ?_, rfl⟩, ?_⟩
  · change P.stepRel (wireInP wmP_QR (Bits.cast hIn (trIn t)) (wireExtOut wmQR outQ outR)) _ _ _
    rw [← hWireP (trIn t) outQ outR]; exact hP
  · change Q.stepRel (wireInP wmQR (wireInQ wmP_QR (Bits.cast hIn (trIn t)) outP) outR) _ _ _
    rw [← hWireQ (trIn t) outP outR]; exact hQ
  · change R.stepRel (wireInQ wmQR (wireInQ wmP_QR (Bits.cast hIn (trIn t)) outP) outQ) _ _ _
    rw [← hWireR (trIn t) outP outQ]; exact hR
  · change Bits.cast hOut (trOut t) = _
    rw [hOutEq, hWireOut]

end RModule

end

end LeanQbe.T.Examples.Cec.Seq
