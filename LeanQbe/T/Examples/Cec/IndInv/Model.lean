/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.AigerBmc
public import LeanQbe.T.Examples.Cec.Seq.KInductionCore

/-!
# Pure Inductive-Invariant Model & Unbounded Safety for AIGER 1.9 (`Cec.IndInv.Model`)

Defines the compact `INV1` CNF inductive-invariant representation over latch literals, exact
inductive-invariant semantics on `Aiger19`, the unbounded sequential safety theorem (`Safe`), the
deterministic single-step `CEC2` miter `indInvProb`, and its soundness bridge:
- `IndInv`, `parseIndInv`, `encodeIndInv`, `parseIndInv_encodeIndInv`.
- `evalLatchLit`, `evalClause`, `evalInv`, `IndInvInit`, `IndInvConsec`, `IndInvSafety`.
- Unbounded safety (`indInv_implies_safe`, `indInv_implies_forall_trace_safe`) and the
  `k = 1` strengthened `k`-induction bridge (`indInv_implies_kInduction_monitor`).
- Syntactic initiation check `checkInit` & soundness `checkInit_sound`.
- Deterministic single-step `CEC2` miter `indInvProb g inv` (`n_pi = I + L`, verbatim `A` gates,
  `Inv(s)`, `Cons(in, s)`, Safety output `(guard ∧ bad, 0)`, and per-clause Consecution outputs
  `(guard ∧ ¬C_r(s'), 0)`), `indInvProb_wf`, `parseCecProb_indInvEnc`, and
  `indInvProb_miterEquiv_implies_safe`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. `INV1` Wire Format & Parser/Encoder -/

/-- `INV1` binary inductive-invariant magic (`"INV1"` little-endian). -/
def indInvMagic : UInt32 := 0x31564E49
/-- `INV1` binary wire format version (`1`). -/
def indInvVersion : UInt32 := 1

/-- Pure CNF inductive invariant over 0-based latch literals (`lit = 2*j + pol`, `j < L`). -/
structure IndInv where
  prop : Nat
  clauses : List (List UInt32)
  deriving DecidableEq, Repr

namespace IndInv

/-- Total number of literals across all clauses in `cls`. -/
def totalLitsList : List (List UInt32) → Nat
  | [] => 0
  | cl :: cls => cl.length + totalLitsList cls

/-- Total number of literals across all clauses in `inv`. -/
def totalLits (inv : IndInv) : Nat :=
  totalLitsList inv.clauses

/-- Well-formedness of an invariant over `L` latches: every literal names a latch `< L`. -/
def Wf (L : Nat) (inv : IndInv) : Prop :=
  ∀ cl ∈ inv.clauses, ∀ l ∈ cl, (l >>> 1).toNat < L

end IndInv

/-- Parse `cnt` latch literals (`(lit >>> 1).toNat < L`) from `bs` at byte offset `pos`. -/
def parseInvLitsAux (bs : List UInt8) (L : Nat) :
    Nat → Nat → List UInt32 → Option (List UInt32 × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | none => none
    | some (lit, pos1) =>
      if (lit >>> 1).toNat < L then
        parseInvLitsAux bs L k pos1 (lit :: acc)
      else
        none

/-- Parse `cnt` length-prefixed clauses (`[len:u32, lit_0..lit_{len-1}]`) from `bs` at `pos`. -/
def parseInvClausesAux (bs : List UInt8) (L : Nat) :
    Nat → Nat → List (List UInt32) → Option (List (List UInt32) × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | k + 1, pos, acc =>
    match rd32LE bs pos with
    | none => none
    | some (len32, pos1) =>
      match parseInvLitsAux bs L len32.toNat pos1 [] with
      | none => none
      | some (cl, pos2) => parseInvClausesAux bs L k pos2 (cl :: acc)

/-- Parse an `INV1` binary inductive invariant over `L` latches (exact length match). -/
def parseIndInv (bs : List UInt8) (L : Nat) : Option IndInv :=
  match rd32List bs 4 0 #[] with
  | none => none
  | some (hdr, pos0) =>
    let magic := hdr.getD 0 0
    let ver := hdr.getD 1 0
    let prop := (hdr.getD 2 0).toNat
    let nCl := (hdr.getD 3 0).toNat
    if magic == indInvMagic && ver == indInvVersion then
      match parseInvClausesAux bs L nCl pos0 [] with
      | none => none
      | some (cls, posEnd) =>
        if posEnd == bs.length then some { prop := prop, clauses := cls } else none
    else
      none

/-- Encode a single `IndInv` clause as `[len:u32, lit_0..lit_{len-1}]`. -/
def encodeInvClause (cl : List UInt32) : List UInt8 :=
  u32LE cl.length ++ u32sLE (cl.map UInt32.toNat)

/-- Encode an `IndInv` into canonical `INV1` wire bytes. -/
def encodeIndInv (inv : IndInv) : List UInt8 :=
  u32sLE [indInvMagic.toNat, indInvVersion.toNat, inv.prop, inv.clauses.length] ++
    inv.clauses.flatMap encodeInvClause

/-! ## 2. Inductive Invariant Semantics & Unbounded Safety -/

/-- Evaluate 0-based latch literal `l` (`j = l >>> 1`, `pol = (l &&& 1) != 0`) on state `s`. -/
def evalLatchLit {L : Nat} (s : Bits L) (l : UInt32) : Bool :=
  let j := (l >>> 1).toNat
  if h : j < L then xor (s ⟨j, h⟩) ((l &&& 1) != 0) else false

/-- Evaluate a CNF clause (disjunction of latch literals) on state `s`. -/
def evalClause {L : Nat} (s : Bits L) (cl : List UInt32) : Bool :=
  cl.any (evalLatchLit s)

/-- Evaluate a CNF inductive invariant (conjunction of clauses) on state `s`. -/
def evalInv {L : Nat} (s : Bits L) (inv : IndInv) : Bool :=
  inv.clauses.all (evalClause s)

/-- Initiation: every reset-valid initial latch state satisfies `inv`. -/
def IndInvInit (g : Aiger19) (inv : IndInv) : Prop :=
  ∀ s0 : Bits g.base.L, (g.base.toSeqCircuit).initOk s0 → evalInv s0 inv = true

/-- Consecution: `inv` is preserved across every constrained transition step. -/
def IndInvConsec (g : Aiger19) (inv : IndInv) : Prop :=
  ∀ (inp : Bits g.base.I) (s : Bits g.base.L),
    evalInv s inv = true →
    g.consOk inp s = true →
    evalInv (g.base.toSeqCircuit.nextState inp s) inv = true

/-- Safety: no constrained state satisfying `inv` triggers `badLits[inv.prop]`. -/
def IndInvSafety (g : Aiger19) (inv : IndInv) : Prop :=
  ∀ (h : inv.prop < g.badLits.size) (inp : Bits g.base.I) (s : Bits g.base.L),
    evalInv s inv = true →
    g.consOk inp s = true →
    g.base.evalLit inp s (g.badLits[inv.prop]'h) = false

/-- Syntactic initiation check for one latch literal against `lrst`: `true` iff `l` is forced
`true` on every reset-valid initial state. -/
def litSatInit (lrst : Array LatchReset) (l : UInt32) : Bool :=
  let j := (l >>> 1).toNat
  let pol := (l &&& 1) != 0
  match lrst.getD j .undef with
  | .zero => pol
  | .one => !pol
  | .undef => false

/-- Syntactic initiation check for one clause: at least one literal is forced `true` at reset. -/
def clauseSatInit (lrst : Array LatchReset) (cl : List UInt32) : Bool :=
  cl.any (litSatInit lrst)

/-- Syntactic initiation check for an entire CNF invariant. -/
def checkInit (g : Aiger19) (inv : IndInv) : Bool :=
  inv.clauses.all (clauseSatInit g.base.latchReset)

/-! ## 3. Deterministic Single-Step `CEC2` Miter Construction -/

namespace IndInv

/-- Number of `CEC2` primary inputs: `I` circuit inputs + `L` current latches. -/
def nPi (g : Aiger19) : Nat := g.base.I + g.base.L

/-- Number of `CEC2` gates: `A` circuit ANDs + `(totalLits + nCl)` current `Inv(s)` +
`C` constraints + `1` bad gate + `totalLits` next-state violation gates. -/
def nGates (g : Aiger19) (inv : IndInv) : Nat :=
  g.base.A + g.cons.size + 1 + inv.clauses.length + 2 * inv.totalLits

/-- Number of `CEC2` output pairs: `1` safety output + `nCl` consecution outputs. -/
def nOut (inv : IndInv) : Nat := 1 + inv.clauses.length

/-- Guard mirroring C0 `ii_setup`: valid property, size caps, and syntactic initiation. -/
def ok (g : Aiger19) (inv : IndInv) : Bool :=
  decide (inv.prop < g.badLits.size) && decide (nOut inv ≤ cecMaxOut) &&
    decide (nPi g + 1 + nGates g inv < cecMaxNodes) && checkInit g inv

/-- Negated current-state literal for 0-based latch literal `l` (`I + 1 + j`, flipped sign). -/
def curClauseLit (I : Nat) (l : UInt32) : UInt32 :=
  UInt32.ofNat (2 * (I + 1 + (l >>> 1).toNat)) ^^^ ((l &&& 1) ^^^ 1)

/-- Running accumulator literal after `len` gates of a current-state clause starting at `nd`. -/
def curClauseEnd (nd len : Nat) : UInt32 :=
  if len = 0 then 1 else UInt32.ofNat (2 * (nd + len - 1))

/-- `cl.length` AND gates computing `¬evalClause s cl` starting at node `nd`. -/
def curClauseGates (I nd : Nat) (cl : List UInt32) : List (UInt32 × UInt32) :=
  (List.range cl.length).map fun j =>
    (curClauseEnd nd j, curClauseLit I (cl.getD j 0))

/-- Emit current-state `Inv(s)` gates across `cls` starting at node `nd` with running `inv`. -/
def curInvAux (I nd : Nat) (inv : UInt32) :
    List (List UInt32) → List (UInt32 × UInt32) × UInt32 × Nat
  | [] => ([], inv, nd)
  | cl :: cls =>
    let cg := curClauseGates I nd cl
    let neg := curClauseEnd nd cl.length
    let nd1 := nd + cl.length
    let inv' := UInt32.ofNat (2 * nd1)
    let (rest, invEnd, ndEnd) := curInvAux I (nd1 + 1) inv' cls
    (cg ++ (inv, neg ^^^ 1) :: rest, invEnd, ndEnd)

/-- Running guard literal after `k` constraint gates starting at node `nd`. -/
def consChainEnd (nd : Nat) (invCur : UInt32) (k : Nat) : UInt32 :=
  if k = 0 then invCur else UInt32.ofNat (2 * (nd + k - 1))

/-- `cons.size` AND gates conjoining `g.cons` onto `invCur` starting at node `nd`. -/
def consGates (nd : Nat) (invCur : UInt32) (cons : Array UInt32) : List (UInt32 × UInt32) :=
  (List.range cons.size).map fun j =>
    (consChainEnd nd invCur j, cons.getD j 0)

/-- Safety gate `(guard, bad_prop)`. -/
def badGate (nd : Nat) (invCur : UInt32) (cons : Array UInt32) (badLit : UInt32) :
    UInt32 × UInt32 :=
  (consChainEnd nd invCur cons.size, badLit)

/-- Negated next-state literal for 0-based latch literal `l` via `lnxt`. -/
def nxtClauseLit (lnxt : Array UInt32) (l : UInt32) : UInt32 :=
  lnxt.getD (l >>> 1).toNat 0 ^^^ ((l &&& 1) ^^^ 1)

/-- Running violation literal after `len` gates of a next-state clause starting at `nd`. -/
def nxtClauseEnd (nd : Nat) (guard : UInt32) (len : Nat) : UInt32 :=
  if len = 0 then guard else UInt32.ofNat (2 * (nd + len - 1))

/-- `cl.length` AND gates computing `guard ∧ ¬evalClause s' cl` starting at node `nd`. -/
def nxtClauseGates (lnxt : Array UInt32) (nd : Nat) (guard : UInt32) (cl : List UInt32) :
    List (UInt32 × UInt32) :=
  (List.range cl.length).map fun j =>
    (nxtClauseEnd nd guard j, nxtClauseLit lnxt (cl.getD j 0))

/-- Emit next-state consecution gates and output pairs `(viol_r, 0)` across `cls`. -/
def nxtInvAux (lnxt : Array UInt32) (nd : Nat) (guard : UInt32) :
    List (List UInt32) → List (UInt32 × UInt32) × List (UInt32 × UInt32)
  | [] => ([], [])
  | cl :: cls =>
    let ng := nxtClauseGates lnxt nd guard cl
    let viol := nxtClauseEnd nd guard cl.length
    let (restG, restO) := nxtInvAux lnxt (nd + cl.length) guard cls
    (ng ++ restG, (viol, 0) :: restO)

/-- All `CEC2` gates and output pairs of the single-step inductive-invariant miter. -/
def miterParts (g : Aiger19) (inv : IndInv) :
    List (UInt32 × UInt32) × List (UInt32 × UInt32) :=
  let nd0 := nPi g + 1 + g.base.A
  let (curGs, invCur, nd1) := curInvAux g.base.I nd0 1 inv.clauses
  let cGs := consGates nd1 invCur g.cons
  let bG := badGate nd1 invCur g.cons (g.badLits.getD inv.prop 0)
  let guard := consChainEnd nd1 invCur g.cons.size
  let badOut : UInt32 × UInt32 := (UInt32.ofNat (2 * (nd1 + g.cons.size)), 0)
  let nd2 := nd1 + g.cons.size + 1
  let (nxtGs, nxtOuts) := nxtInvAux g.base.latchNext nd2 guard inv.clauses
  (g.base.ands.toList ++ curGs ++ cGs ++ [bG] ++ nxtGs, badOut :: nxtOuts)

/-- Gate list of the single-step inductive-invariant `CEC2` miter. -/
def gates (g : Aiger19) (inv : IndInv) : List (UInt32 × UInt32) :=
  (miterParts g inv).1

/-- Output pairs of the single-step inductive-invariant `CEC2` miter. -/
def outs (g : Aiger19) (inv : IndInv) : List (UInt32 × UInt32) :=
  (miterParts g inv).2

/-- The single-step `CEC2` AIG for `(g, inv)`. -/
def aig (g : Aiger19) (inv : IndInv) : Aig :=
  { A := nPi g, nodes := (gates g inv).toArray }

end IndInv

/-- Deterministic single-step `CEC2` miter checking Consecution & Safety of `inv` on `g`
(`none` if `prop` is out of range, caps are exceeded, or syntactic Initiation fails). -/
def indInvProb (g : Aiger19) (inv : IndInv) : Option CecProb :=
  if IndInv.ok g inv then
    some { orig := IndInv.aig g inv, outs := IndInv.outs g inv }
  else
    none

/-- Canonical `CEC2` bytes of `indInvProb g inv`. -/
def indInvEnc (g : Aiger19) (inv : IndInv) : Option (List UInt8) :=
  (indInvProb g inv).map encodeCecProbOf

end

/-! ## 4. Unbounded Sequential Safety Theorems -/

/-- Main unbounded safety theorem on `Aiger19`: any inductive invariant satisfying Initiation,
Consecution, and Safety certifies `g.Safe inv.prop` (`∀ k : Nat, ¬ g.BadReachableAt inv.prop k`). -/
public theorem indInv_implies_safe {g : Aiger19} {inv : IndInv}
    (hInit : IndInvInit g inv)
    (hCons : IndInvConsec g inv)
    (hSafe : IndInvSafety g inv) :
    g.Safe inv.prop := by
  intro k hReach
  rcases hReach with ⟨hProp, s0, tr, hInit0, hConsTr, hBad⟩
  have hInvAt : ∀ t ≤ k, evalInv (stateAt g.base.toSeqCircuit s0 tr t) inv = true := by
    intro t
    induction t with
    | zero =>
      intro _
      exact hInit s0 hInit0
    | succ t ih =>
      intro htk
      have hInvT := ih (by omega)
      have hConsOkT : g.consOk (tr t) (stateAt g.base.toSeqCircuit s0 tr t) = true := by
        unfold Aiger19.consOk
        exact List.all_eq_true.mpr fun c hc => hConsTr t (by omega) c hc
      change evalInv (g.base.toSeqCircuit.nextState (tr t)
        (stateAt g.base.toSeqCircuit s0 tr t)) inv = true
      exact hCons (tr t) (stateAt g.base.toSeqCircuit s0 tr t) hInvT hConsOkT
  have hInvK := hInvAt k (Nat.le_refl k)
  have hConsOkK : g.consOk (tr k) (stateAt g.base.toSeqCircuit s0 tr k) = true := by
    unfold Aiger19.consOk
    exact List.all_eq_true.mpr fun c hc => hConsTr k (Nat.le_refl k) c hc
  have hNoBad := hSafe hProp (tr k) (stateAt g.base.toSeqCircuit s0 tr k) hInvK hConsOkK
  rw [hBad] at hNoBad
  cases hNoBad

/-- Explicit trace-level unbounded safety corollary: for EVERY clock cycle `k : Nat`, every
reset-valid initial state `s0`, and every constrained input trace `tr`, `badLits[inv.prop]`
evaluates to `false` at cycle `k`. -/
public theorem indInv_implies_forall_trace_safe {g : Aiger19} {inv : IndInv}
    (hInit : IndInvInit g inv)
    (hCons : IndInvConsec g inv)
    (hSafe : IndInvSafety g inv) :
    ∀ (k : Nat) (hProp : inv.prop < g.badLits.size) (s0 : Bits g.base.L)
      (tr : Nat → Bits g.base.I),
      (g.base.toSeqCircuit).initOk s0 →
      (∀ t ≤ k, ∀ c ∈ g.cons.toList,
        g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) →
      g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) (g.badLits[inv.prop]'hProp) =
        false := by
  intro k hProp s0 tr hInit0 hConsTr
  have hNot := indInv_implies_safe hInit hCons hSafe k
  cases hEq : g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k)
      (g.badLits[inv.prop]'hProp)
  · rfl
  · exact absurd ⟨hProp, s0, tr, hInit0, hConsTr, hEq⟩ hNot

/-- `k`-induction bridge (`k = 1` with strengthened state invariant `Inv`): Initiation,
Consecution, and Safety establish both `KIndBase` and `KIndStep` at `k = 1` for the safety
monitor `g.monitor inv.prop` against `zeroCirc g.base.I`, yielding unbounded `TraceEquiv`. -/
public theorem indInv_implies_kInduction_monitor {g : Aiger19} {inv : IndInv}
    (hProp : inv.prop < g.badLits.size)
    (hInit : IndInvInit g inv)
    (hCons : IndInvConsec g inv)
    (hSafe : IndInvSafety g inv) :
    let monInv : Bits (g.monitor inv.prop).nReg → Bits (zeroCirc g.base.I).nReg → Prop :=
      fun s _ => s (Fin.last g.base.L) = true → evalInv (fun j => s (Fin.castSucc j)) inv = true
    KIndBase (g.monitor inv.prop) (zeroCirc g.base.I) rfl rfl (fun _ _ => True) 1 monInv ∧
    KIndStep (g.monitor inv.prop) (zeroCirc g.base.I) rfl rfl 1 monInv ∧
    TraceEquiv (g.monitor inv.prop) (zeroCirc g.base.I) rfl rfl (fun _ _ => True) := by
  intro monInv
  have hOutFalse : ∀ (inp : Bits g.base.I) (s : Bits (g.monitor inv.prop).nReg),
      monInv s (Bits.zero 0) →
      (g.monitor inv.prop).outFn inp s = (zeroCirc g.base.I).outFn inp (Bits.zero 0) := by
    intro inp s hm
    funext _
    dsimp only [Aiger19.monitor, zeroCirc]
    cases hOk : s (Fin.last g.base.L)
    · simp
    · cases hC : g.consOk inp (fun j => s (Fin.castSucc j))
      · simp
      · have hI := hm hOk
        have hBad : g.base.evalLit inp (fun j => s (Fin.castSucc j))
            (g.badLits.getD inv.prop 0) = false := by
          simp only [Array.getD, hProp, ↓reduceDIte]
          exact hSafe hProp inp (fun j => s (Fin.castSucc j)) hI hC
        rw [hBad]; simp
  have hBase : KIndBase (g.monitor inv.prop) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
      1 monInv := by
    intro sG0 sI0 inps hInitG _ _ _ _ t
    have ht0 : t.val = 0 := by omega
    rw [ht0, stateAt_zero, runTrace, stateAt_zero]
    have hM0 : monInv sG0 (Bits.zero 0) := fun _ => hInit _ hInitG.1
    refine ⟨?_, fun hOk => hM0 hOk⟩
    have hEq := hOutFalse (padInputs inps 0) sG0 hM0
    funext o
    have ho := (congrFun hEq o).symm
    simpa [Bits.cast, runTrace, zeroCirc, padInputs] using ho
  have hStep : KIndStep (g.monitor inv.prop) (zeroCirc g.base.I) rfl rfl 1 monInv := by
    intro sG sI inps _ _ hPrev
    have hM0 := (hPrev ⟨0, by omega⟩).2
    have hM1 : monInv (stateAt (g.monitor inv.prop) sG (padInputs inps) 1) (Bits.zero 0) := by
      intro hOk1
      have hOk1' : (sG (Fin.last g.base.L) &&
          g.consOk (padInputs inps 0) (fun j => sG (Fin.castSucc j))) = true := by
        simpa [stateAt, Aiger19.monitor] using hOk1
      rw [Bool.and_eq_true] at hOk1'
      have hInv0 := hM0 hOk1'.1
      have hNxt : (fun j : Fin g.base.L =>
          stateAt (g.monitor inv.prop) sG (padInputs inps) 1 (Fin.castSucc j)) =
          g.base.toSeqCircuit.nextState (padInputs inps 0) (fun j => sG (Fin.castSucc j)) := by
        funext j
        simp only [stateAt, Aiger19.monitor, Fin.val_castSucc, j.isLt, ↓reduceDIte]
        rfl
      rw [hNxt]
      exact hCons (padInputs inps 0) (fun j => sG (Fin.castSucc j)) hInv0 hOk1'.2
    refine ⟨?_, fun hOk1 => hM1 hOk1⟩
    have hEq := hOutFalse (padInputs inps 1)
      (stateAt (g.monitor inv.prop) sG (padInputs inps) 1) hM1
    funext o
    have ho := (congrFun hEq o).symm
    simpa [Bits.cast, runTrace, zeroCirc, padInputs] using ho
  exact ⟨hBase, hStep, kInduction_with_inv monInv (Nat.le_refl 1) hBase hStep⟩

/-! ## 5. Parser & Syntactic Initiation Soundness -/

private theorem parseInvLitsAux_props {bs : List UInt8} {L : Nat} :
    ∀ cnt pos acc cl posEnd,
      parseInvLitsAux bs L cnt pos acc = some (cl, posEnd) →
      cl.length = acc.length + cnt ∧
      posEnd = pos + 4 * cnt ∧
      ((∀ l ∈ acc, (l >>> 1).toNat < L) →
        ∀ l ∈ cl, (l >>> 1).toNat < L) := by
  intro cnt
  induction cnt with
  | zero =>
    intro pos acc cl posEnd h
    simp only [parseInvLitsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp, by omega, fun hacc l hl => hacc l (List.mem_reverse.mp hl)⟩
  | succ k ih =>
    intro pos acc cl posEnd h
    unfold parseInvLitsAux at h
    rcases hr : rd32LE bs pos with _ | ⟨lit, pos1⟩
    · simp [hr] at h
    simp only [hr] at h
    split at h
    · next hlt =>
      have hp1 : pos1 = pos + 4 := by
        unfold rd32LE at hr; split at hr <;> simp at hr; exact hr.2.symm
      obtain ⟨hl, hp, hwf⟩ := ih pos1 (lit :: acc) cl posEnd h
      refine ⟨by simp at hl; omega, by omega, fun hacc => hwf fun l hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hlt
      · exact hacc l hrest
    · simp at h

private theorem parseInvClausesAux_props {bs : List UInt8} {L : Nat} :
    ∀ cnt pos acc cls posEnd,
      parseInvClausesAux bs L cnt pos acc = some (cls, posEnd) →
      cls.length = acc.length + cnt ∧
      ((∀ cl ∈ acc, ∀ l ∈ cl, (l >>> 1).toNat < L) →
        ∀ cl ∈ cls, ∀ l ∈ cl, (l >>> 1).toNat < L) := by
  intro cnt
  induction cnt with
  | zero =>
    intro pos acc cls posEnd h
    simp only [parseInvClausesAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun hacc cl hcl => hacc cl (List.mem_reverse.mp hcl)⟩
  | succ k ih =>
    intro pos acc cls posEnd h
    unfold parseInvClausesAux at h
    rcases hr : rd32LE bs pos with _ | ⟨len32, pos1⟩
    · simp [hr] at h
    simp only [hr] at h
    rcases hl : parseInvLitsAux bs L len32.toNat pos1 [] with _ | ⟨cl, pos2⟩
    · simp [hl] at h
    simp only [hl] at h
    have hclWf : ∀ l ∈ cl, (l >>> 1).toNat < L :=
      (parseInvLitsAux_props len32.toNat pos1 [] cl pos2 hl).2.2 (fun _ h0 => nomatch h0)
    obtain ⟨hlen, hwf⟩ := ih pos2 (cl :: acc) cls posEnd h
    refine ⟨by simp at hlen; omega, fun hacc => hwf fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact hclWf
    · exact hacc c hrest

/-- Every parsed `INV1` invariant satisfies `IndInv.Wf L`. -/
public theorem parseIndInv_wf {bs : List UInt8} {L : Nat} {inv : IndInv}
    (h : parseIndInv bs L = some inv) : inv.Wf L := by
  unfold parseIndInv at h
  rcases h4 : rd32List bs 4 0 #[] with _ | ⟨hdr, pos0⟩
  · simp [h4] at h
  simp only [h4] at h
  split at h
  · rcases hc : parseInvClausesAux bs L (hdr.getD 3 0).toNat pos0 [] with _ | ⟨cls, posEnd⟩
    · simp only [hc] at h; cases h
    simp only [hc] at h
    split at h
    · injection h with hEq; subst hEq
      exact (parseInvClausesAux_props _ _ _ _ _ hc).2 (fun _ h0 => nomatch h0)
    · cases h
  · cases h

/-- Soundness of syntactic initiation check `checkInit g inv = true → IndInvInit g inv`. -/
public theorem checkInit_sound {g : Aiger19} {inv : IndInv}
    (hWf : inv.Wf g.base.L) (hChk : checkInit g inv = true) : IndInvInit g inv := by
  intro s0 hInit0
  unfold evalInv
  refine List.all_eq_true.mpr fun cl hcl => ?_
  have hClSat : clauseSatInit g.base.latchReset cl = true := List.all_eq_true.mp hChk cl hcl
  obtain ⟨l, hlMem, hlSat⟩ := List.any_eq_true.mp hClSat
  unfold evalClause
  refine List.any_eq_true.mpr ⟨l, hlMem, ?_⟩
  have hj : (l >>> 1).toNat < g.base.L := hWf cl hcl l hlMem
  have hRst := hInit0 ⟨(l >>> 1).toNat, hj⟩
  unfold evalLatchLit
  simp only [hj, ↓reduceDIte]
  unfold litSatInit at hlSat
  dsimp only at hRst hlSat
  cases hD : g.base.latchReset.getD (l >>> 1).toNat .undef
  · rw [hD] at hRst hlSat; simp only [hRst, hlSat]; rfl
  · rw [hD] at hRst hlSat
    have hP : ((l &&& 1) != 0) = false := by
      cases hB : ((l &&& 1) != 0) <;> simp [hB] at hlSat ⊢
    simp only [hRst, hP]; rfl
  · rw [hD] at hlSat; cases hlSat

/-! ## 6. Single-Step `CEC2` Miter Structural & Evaluation Lemmas -/

namespace IndInv

private theorem u32_lsr1_toNat_local (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x.toBitVec >>> (1#32 % 32#32)).toNat = x.toBitVec.toNat / 2
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u32_and1_cases (l : UInt32) : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
  have h : (l &&& 1).toNat = l.toNat % 2 := by
    change (l.toBitVec &&& 1#32).toNat = l.toNat % 2
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have := Nat.and_two_pow_sub_one_eq_mod l.toNat 1
    simp [this]
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · left; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (l &&& 1).toNat = 0; omega
  · right; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (l &&& 1).toNat = 1; omega

private theorem u32_xor_and1_xor1_lsr1 (x l : UInt32) :
    ((x ^^^ ((l &&& 1) ^^^ 1)) >>> 1).toNat = (x >>> 1).toNat := by
  rcases u32_and1_cases l with h0 | h1
  · rw [h0, show ((0 : UInt32) ^^^ 1) = 1 from rfl, u32_xor1_lsr1]
  · rw [h1, show ((1 : UInt32) ^^^ 1) = 0 from rfl, UInt32.xor_zero]

private theorem u32_xor_and1_xor1_and1 (x l : UInt32) :
    (((x ^^^ ((l &&& 1) ^^^ 1)) &&& 1) != 0) = (((x &&& 1) != 0) ^^ !((l &&& 1) != 0)) := by
  rcases u32_and1_cases l with h0 | h1
  · rw [h0, show ((0 : UInt32) ^^^ 1) = 1 from rfl, u32_xor1_and1]
    simp
  · rw [h1, show ((1 : UInt32) ^^^ 1) = 0 from rfl, UInt32.xor_zero]
    simp

private theorem evalLit_xor_and1_xor1 (P : Aig) (ρ : Nat → Bool) (x l : UInt32) :
    P.evalLit ρ (x ^^^ ((l &&& 1) ^^^ 1)) = (P.evalLit ρ x ^^ !((l &&& 1) != 0)) := by
  unfold Aig.evalLit
  rw [u32_xor_and1_xor1_lsr1, u32_xor_and1_xor1_and1, Bool.xor_assoc]

private theorem evalLit_ofNat_two_mul_local (P : Aig) (ρ : Nat → Bool) {n : Nat}
    (hn : 2 * n < 2 ^ 32) : P.evalLit ρ (UInt32.ofNat (2 * n)) = P.evalNode ρ n := by
  unfold Aig.evalLit
  rw [u32_ofNat_two_mul_lsr1 hn, u32_ofNat_two_mul_and1 hn]
  simp

public theorem curClauseGates_length (I nd : Nat) (cl : List UInt32) :
    (curClauseGates I nd cl).length = cl.length := by
  simp [curClauseGates]

public theorem curInvAux_meta (I : Nat) :
    ∀ cls nd inv,
      (curInvAux I nd inv cls).1.length = cls.length + totalLitsList cls ∧
      (curInvAux I nd inv cls).2.2 = nd + cls.length + totalLitsList cls := by
  intro cls
  induction cls with
  | nil => intro nd inv; simp [curInvAux, totalLitsList]
  | cons cl cls ih =>
    intro nd inv
    unfold curInvAux totalLitsList
    dsimp only
    obtain ⟨hl, hn⟩ := ih (nd + cl.length + 1) (UInt32.ofNat (2 * (nd + cl.length)))
    simp only [List.length_append, List.length_cons, curClauseGates_length, hl, hn]
    omega

public theorem nxtClauseGates_length (lnxt : Array UInt32) (nd : Nat) (guard : UInt32)
    (cl : List UInt32) :
    (nxtClauseGates lnxt nd guard cl).length = cl.length := by
  simp [nxtClauseGates]

public theorem nxtInvAux_meta (lnxt : Array UInt32) :
    ∀ cls nd guard,
      (nxtInvAux lnxt nd guard cls).1.length = totalLitsList cls ∧
      (nxtInvAux lnxt nd guard cls).2.length = cls.length := by
  intro cls
  induction cls with
  | nil => intro nd guard; simp [nxtInvAux, totalLitsList]
  | cons cl cls ih =>
    intro nd guard
    unfold nxtInvAux totalLitsList
    dsimp only
    obtain ⟨hl, ho⟩ := ih (nd + cl.length) guard
    simp only [List.length_append, List.length_cons, nxtClauseGates_length, hl, ho, and_self]

public theorem gates_length {g : Aiger19} (hwf : g.Wf) (inv : IndInv) :
    (gates g inv).length = nGates g inv := by
  unfold gates miterParts nGates totalLits
  have h1 := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  have h2 := nxtInvAux_meta g.base.latchNext inv.clauses
    ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
    (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
  simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz, h1.1,
    consGates, List.length_map, List.length_range, List.length_singleton, h2.1]
  omega

public theorem outs_length (g : Aiger19) (inv : IndInv) :
    (outs g inv).length = nOut inv := by
  unfold outs miterParts nOut
  have h2 := nxtInvAux_meta g.base.latchNext inv.clauses
    ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
    (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
  simp only [List.length_cons, h2.2]
  omega

public theorem ok_iff {g : Aiger19} {inv : IndInv} :
    ok g inv = true ↔
      inv.prop < g.badLits.size ∧ nOut inv ≤ cecMaxOut ∧
      nPi g + 1 + nGates g inv < cecMaxNodes ∧ checkInit g inv = true := by
  simp [ok, and_assoc]

public theorem indInvProb_eq {g : Aiger19} {inv : IndInv} {p : CecProb}
    (hp : indInvProb g inv = some p) :
    ok g inv = true ∧ p = { orig := aig g inv, outs := outs g inv } := by
  unfold indInvProb at hp
  split at hp
  · exact ⟨by assumption, (Option.some.inj hp).symm⟩
  · exact absurd hp (by simp)

/-! ### Topological Well-Formedness of Each Gate Section -/

private theorem curClauseEnd_lsr_lt {nd len : Nat} (hnd : 0 < nd) (h32 : 2 * (nd + len) < 2 ^ 32) :
    (curClauseEnd nd len >>> 1).toNat < nd + len := by
  unfold curClauseEnd; split
  · show ((1 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat_local]; simp; omega
  · rw [u32_lsr1_toNat_local, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem curClauseLit_lsr_lt {I L nd : Nat} {l : UInt32} (hl : (l >>> 1).toNat < L)
    (hnd : I + L + 1 ≤ nd) (h32 : 2 * (I + L + 1) < 2 ^ 32) :
    (curClauseLit I l >>> 1).toNat < nd := by
  unfold curClauseLit
  rw [u32_xor_and1_xor1_lsr1, u32_lsr1_toNat_local, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  omega

private def GatesWfFrom (nd : Nat) (gs : List (UInt32 × UInt32)) : Prop :=
  ∀ j (_hj : j < gs.length),
    (gs[j].1 >>> 1).toNat < nd + j ∧ (gs[j].2 >>> 1).toNat < nd + j

private theorem gatesWfFrom_append {nd : Nat} {xs ys : List (UInt32 × UInt32)}
    (hX : GatesWfFrom nd xs) (hY : GatesWfFrom (nd + xs.length) ys) :
    GatesWfFrom nd (xs ++ ys) := by
  intro j hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]; exact hX j hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hjY : j - xs.length < ys.length := by
      rw [List.length_append] at hj; omega
    have hR := hY (j - xs.length) hjY
    rw [show nd + xs.length + (j - xs.length) = nd + j by omega] at hR
    exact hR

private theorem gatesWfFrom_cons {nd : Nat} {g : UInt32 × UInt32} {gs : List (UInt32 × UInt32)}
    (h1 : (g.1 >>> 1).toNat < nd) (h2 : (g.2 >>> 1).toNat < nd)
    (hGs : GatesWfFrom (nd + 1) gs) :
    GatesWfFrom nd (g :: gs) := by
  intro j hj
  cases j with
  | zero => exact ⟨h1, h2⟩
  | succ j =>
    have hj' : j < gs.length := Nat.lt_of_succ_lt_succ hj
    have hR := hGs j hj'
    simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using hR

private theorem gatesWfFrom_congr {nd1 nd2 : Nat} {gs : List (UInt32 × UInt32)}
    (hEq : nd1 = nd2) (h : GatesWfFrom nd1 gs) : GatesWfFrom nd2 gs :=
  hEq ▸ h

private theorem curClauseGates_wf {I L nd : Nat} {cl : List UInt32}
    (hWf : ∀ l ∈ cl, (l >>> 1).toNat < L) (hnd : I + L + 1 ≤ nd)
    (h32 : 2 * (nd + cl.length) < 2 ^ 32) :
    GatesWfFrom nd (curClauseGates I nd cl) := by
  intro j hj
  simp only [curClauseGates_length] at hj
  simp only [curClauseGates, List.getElem_map, List.getElem_range]
  have hlMem : cl.getD j 0 ∈ cl := by
    simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  exact ⟨curClauseEnd_lsr_lt (by omega) (by omega),
    Nat.lt_of_lt_of_le (curClauseLit_lsr_lt (hWf _ hlMem) hnd (by omega))
      (Nat.le_add_right _ _)⟩

private theorem curInvAux_wf {I L : Nat} :
    ∀ (cls : List (List UInt32)) (nd : Nat) (inv : UInt32),
      (∀ cl ∈ cls, ∀ l ∈ cl, (l >>> 1).toNat < L) →
      I + L + 1 ≤ nd →
      (inv >>> 1).toNat < nd →
      2 * (nd + cls.length + totalLitsList cls) < 2 ^ 32 →
      GatesWfFrom nd (curInvAux I nd inv cls).1 ∧
      ((curInvAux I nd inv cls).2.1 >>> 1).toNat < (curInvAux I nd inv cls).2.2 := by
  intro cls
  induction cls with
  | nil =>
    intro nd inv _ _ hInv _
    exact ⟨fun j hj => by simp [curInvAux] at hj, by simpa [curInvAux] using hInv⟩
  | cons cl cls ih =>
    intro nd inv hWf hnd hInv h32
    have hClWf : ∀ l ∈ cl, (l >>> 1).toNat < L := hWf cl List.mem_cons_self
    have hClsWf : ∀ c ∈ cls, ∀ l ∈ c, (l >>> 1).toNat < L :=
      fun c hc => hWf c (List.mem_cons_of_mem _ hc)
    have hLenS : (cl :: cls).length + totalLitsList (cl :: cls) =
        cl.length + 1 + cls.length + totalLitsList cls := by
      simp [totalLitsList]; omega
    have hInv' : (UInt32.ofNat (2 * (nd + cl.length)) >>> 1).toNat < nd + cl.length + 1 := by
      rw [u32_lsr1_toNat_local, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨hRestWf, hRestInv⟩ := ih (nd + cl.length + 1) (UInt32.ofNat (2 * (nd + cl.length)))
      hClsWf (by omega) hInv' (by omega)
    refine ⟨?_, hRestInv⟩
    unfold curInvAux; dsimp only
    have h1 := curClauseGates_wf hClWf hnd (by omega)
    refine gatesWfFrom_append h1 ?_
    rw [curClauseGates_length]
    exact gatesWfFrom_cons (Nat.lt_of_lt_of_le hInv (Nat.le_add_right _ _))
      (by rw [u32_xor1_lsr1]; exact curClauseEnd_lsr_lt (by omega) (by omega)) hRestWf

private theorem consChainEnd_lsr_lt {nd k : Nat} {invCur : UInt32}
    (hInv : (invCur >>> 1).toNat < nd) (h32 : 2 * (nd + k) < 2 ^ 32) :
    (consChainEnd nd invCur k >>> 1).toNat < nd + k := by
  unfold consChainEnd; split
  · omega
  · rw [u32_lsr1_toNat_local, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem nxtClauseEnd_lsr_lt {nd len : Nat} {guard : UInt32}
    (hg : (guard >>> 1).toNat < nd) (h32 : 2 * (nd + len) < 2 ^ 32) :
    (nxtClauseEnd nd guard len >>> 1).toNat < nd + len := by
  unfold nxtClauseEnd; split
  · omega
  · rw [u32_lsr1_toNat_local, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem nxtClauseLit_lsr_lt {g : Aiger19} (hwf : g.Wf) {nd : Nat} {l : UInt32}
    (hnd : g.base.M + 1 ≤ nd) :
    (nxtClauseLit g.base.latchNext l >>> 1).toNat < nd := by
  unfold nxtClauseLit
  rw [u32_xor_and1_xor1_lsr1, u32_lsr1_toNat_local]
  have hbd : (g.base.latchNext.getD (l >>> 1).toNat 0).toNat ≤ 2 * g.base.M + 1 := by
    unfold Array.getD; split
    · exact hwf.base_wf.latchNext_bd _ _
    · simp
  omega

private theorem nxtInvAux_wf {g : Aiger19} (hwf : g.Wf) :
    ∀ (cls : List (List UInt32)) (nd : Nat) (guard : UInt32),
      g.base.M + 1 ≤ nd →
      (guard >>> 1).toNat < nd →
      2 * (nd + totalLitsList cls) < 2 ^ 32 →
      GatesWfFrom nd (nxtInvAux g.base.latchNext nd guard cls).1 ∧
      (∀ p ∈ (nxtInvAux g.base.latchNext nd guard cls).2,
        (p.1 >>> 1).toNat < nd + totalLitsList cls ∧
        (p.2 >>> 1).toNat < nd + totalLitsList cls) := by
  intro cls
  induction cls with
  | nil =>
    intro nd guard _ _ _
    exact ⟨fun j hj => by simp [nxtInvAux] at hj, fun _ hp => by simp [nxtInvAux] at hp⟩
  | cons cl cls ih =>
    intro nd guard hnd hGuard h32
    have hTot : totalLitsList (cl :: cls) = cl.length + totalLitsList cls := rfl
    obtain ⟨hRWf, hROut⟩ := ih (nd + cl.length) guard (by omega) (by omega) (by omega)
    refine ⟨?_, fun p hp => ?_⟩
    · unfold nxtInvAux; dsimp only
      refine gatesWfFrom_append (fun j hj => ?_) ?_
      · rw [nxtClauseGates_length] at hj
        simp only [nxtClauseGates, List.getElem_map, List.getElem_range]
        exact ⟨nxtClauseEnd_lsr_lt hGuard (by omega),
          Nat.lt_of_lt_of_le (nxtClauseLit_lsr_lt hwf hnd) (Nat.le_add_right _ _)⟩
      · rw [nxtClauseGates_length]; exact hRWf
    · unfold nxtInvAux at hp; dsimp only at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · refine ⟨?_, ?_⟩
        · have hLe := nxtClauseEnd_lsr_lt (len := cl.length) hGuard (by rw [hTot] at h32; omega)
          dsimp only; rw [hTot]; omega
        · show ((0 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat_local]; simp; omega
      · have hR := hROut p hrest
        have h1 : (p.1 >>> 1).toNat < nd + cl.length + totalLitsList cls := hR.1
        have h2 : (p.2 >>> 1).toNat < nd + cl.length + totalLitsList cls := hR.2
        rw [hTot]; exact ⟨by omega, by omega⟩

private theorem getElem?_append_right_offset {α : Type} {xs ys : List α} {k j : Nat}
    (hk : k = xs.length) :
    (xs ++ ys)[k + j]? = ys[j]? := by
  subst hk
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem gates_wf_from_ok {g : Aiger19} {inv : IndInv}
    (hwf : g.Wf) (hInvWf : inv.Wf g.base.L)
    (hNodesLt : nPi g + 1 + nGates g inv < cecMaxNodes) :
    GatesWfFrom (nPi g + 1) (gates g inv) ∧
    (∀ p ∈ (nxtInvAux g.base.latchNext
        ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
        inv.clauses).2,
      (p.1 >>> 1).toNat < nPi g + 1 + nGates g inv ∧
      (p.2 >>> 1).toNat < nPi g + 1 + nGates g inv) ∧
    2 * ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size) < 2 ^ 32 ∧
    ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size <
      nPi g + 1 + nGates g inv) := by
  have hNodesLt' : g.base.I + g.base.L + 1 + (g.base.A + g.cons.size + 1 + inv.clauses.length +
      2 * totalLitsList inv.clauses) < 0x04000000 := by
    simpa only [nPi, nGates, totalLits, cecMaxNodes] using hNodesLt
  have hM : g.base.M = g.base.I + g.base.L + g.base.A := rfl
  have hA := hwf.base_wf.ands_sz
  have hCurM := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  have hCurWf := curInvAux_wf (I := g.base.I) inv.clauses (nPi g + 1 + g.base.A) 1 hInvWf
    (by change g.base.I + g.base.L + 1 ≤ nPi g + 1 + g.base.A; unfold nPi; omega)
    (by show ((1 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat_local]; simp; unfold nPi; omega)
    (by unfold nPi; omega)
  have hGuardLt : (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size >>> 1).toNat <
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1 :=
    Nat.lt_succ_of_lt (consChainEnd_lsr_lt (k := g.cons.size) hCurWf.2
      (by rw [hCurM.2]; unfold nPi; omega))
  have hNxtWf := nxtInvAux_wf hwf inv.clauses
    ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
    (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
    (by rw [hCurM.2]; unfold nPi; omega)
    hGuardLt (by rw [hCurM.2]; unfold nPi; omega)
  have hBaseWf : GatesWfFrom (nPi g + 1) g.base.ands.toList := by
    intro j hj
    have hw := hwf.base_wf.ands_wf j hj
    exact ⟨hw.1, hw.2.1⟩
  have hConsWf : GatesWfFrom ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2)
      (consGates (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons) := by
    intro j hj
    simp only [consGates, List.length_map, List.length_range] at hj
    simp only [consGates, List.getElem_map, List.getElem_range]
    refine ⟨consChainEnd_lsr_lt hCurWf.2 (by rw [hCurM.2]; unfold nPi; omega), ?_⟩
    have hbd := Bmc.cons_getD_bd hwf j
    rw [u32_lsr1_toNat_local, hCurM.2]; unfold nPi; omega
  have hBadWf : GatesWfFrom ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 +
      g.cons.size) [badGate (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons
      (g.badLits.getD inv.prop 0)] := by
    refine gatesWfFrom_cons (consChainEnd_lsr_lt hCurWf.2
      (by rw [hCurM.2]; unfold nPi; omega)) ?_ (fun j hj => by cases hj)
    have hbd := Bmc.badLits_getD_bd hwf inv.prop
    dsimp only [badGate]; rw [u32_lsr1_toNat_local, hCurM.2]; unfold nPi; omega
  have hLBase : nPi g + 1 + g.base.ands.toList.length = nPi g + 1 + g.base.A := by
    simp only [Array.length_toList, hA]
  have hLCur : nPi g + 1 + g.base.A +
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1.length =
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 := by
    rw [hCurM.1, hCurM.2]; omega
  have hLCons : (consGates (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons).length =
      g.cons.size := by
    simp only [consGates, List.length_map, List.length_range]
  have hNdEnd : (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1 +
      totalLitsList inv.clauses = nPi g + 1 + nGates g inv := by
    rw [hCurM.2]; unfold nGates totalLits; omega
  refine ⟨?_, ?_, by rw [hCurM.2]; unfold nPi; omega,
    by rw [hCurM.2]; unfold nGates totalLits nPi; omega⟩
  · unfold gates miterParts; dsimp only
    have h12 := gatesWfFrom_append hBaseWf (gatesWfFrom_congr hLBase.symm hCurWf.1)
    have hL12 : nPi g + 1 + (g.base.ands.toList ++
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1).length =
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 := by
      rw [List.length_append, ← Nat.add_assoc, hLBase, hLCur]
    have h123 := gatesWfFrom_append h12 (gatesWfFrom_congr hL12.symm hConsWf)
    have hL123 : nPi g + 1 + (g.base.ands.toList ++
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1 ++
        consGates (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons).length =
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size := by
      rw [List.length_append, ← Nat.add_assoc, hL12, hLCons]
    have h1234 := gatesWfFrom_append h123 (gatesWfFrom_congr hL123.symm hBadWf)
    have hL1234 : nPi g + 1 + (g.base.ands.toList ++
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1 ++
        consGates (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons ++
        [badGate (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons
          (g.badLits.getD inv.prop 0)]).length =
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1 := by
      rw [List.length_append, ← Nat.add_assoc, hL123, List.length_singleton]
    exact gatesWfFrom_append h1234 (gatesWfFrom_congr hL1234.symm hNxtWf.1)
  · intro p hp
    have hR := hNxtWf.2 p hp
    rwa [hNdEnd] at hR

/-- Every `indInvProb g inv = some p` satisfies `ProbWf p` (topological AIG, caps, outputs). -/
public theorem indInvProb_wf {g : Aiger19} {inv : IndInv} {p : CecProb}
    (hwf : g.Wf) (hInvWf : inv.Wf g.base.L) (hp : indInvProb g inv = some p) : ProbWf p := by
  obtain ⟨hok, rfl⟩ := indInvProb_eq hp
  obtain ⟨_, hOutLe, hNodesLt, _⟩ := ok_iff.mp hok
  have hGL := gates_length hwf inv
  have hOL := outs_length g inv
  obtain ⟨hGatesWf, hNxtOutBd, hMod, hBadBd⟩ := gates_wf_from_ok hwf hInvWf hNodesLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hGatesWf j (by simpa only [aig, List.size_toArray] using hj)
  · simpa only [aig, List.size_toArray, hGL] using hNodesLt
  · rw [hOL, nOut]; omega
  · rw [hOL]; exact hOutLe
  · intro q hq
    simp only [aig, List.size_toArray, hGL]
    unfold outs miterParts at hq; dsimp only at hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · refine ⟨?_, ?_⟩
      · rw [u32_lsr1_toNat_local, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hMod,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact hBadBd
      · show ((0 : UInt32) >>> 1).toNat < _; rw [u32_lsr1_toNat_local]; simp; omega
    · exact hNxtOutBd q hrest

/-- `CEC2` wire round-trip of `indInvEnc g inv`. -/
public theorem parseCecProb_indInvEnc {g : Aiger19} {inv : IndInv} {bs : List UInt8}
    (hwf : g.Wf) (hInvWf : inv.Wf g.base.L) (h : indInvEnc g inv = some bs) :
    parseCecProb bs = indInvProb g inv := by
  unfold indInvEnc at h
  rcases hp : indInvProb g inv with _ | p
  · simp [hp] at h
  · simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    exact parseCecProb_encodeCecProbOf (indInvProb_wf hwf hInvWf hp)

/-! ## 7. Evaluation Bridge: `MiterEquiv → Consecution ∧ Safety → Safe` -/

private theorem evalNode_of_getElem_local {P : Aig} (hwf : P.Wf) (ρ : Nat → Bool) {n : Nat}
    {a b : UInt32} (h : P.nodes[n]? = some (a, b)) :
    P.evalNode ρ (P.A + 1 + n) = (P.evalLit ρ a && P.evalLit ρ b) := by
  obtain ⟨hn, he⟩ := Array.getElem?_eq_some_iff.1 h
  rw [Aig.evalNode_gate hwf ρ hn, he]

private theorem eval_curClause {P : Aig} (hwf : P.Wf) {I L nd : Nat} {cl : List UInt32}
    (inp : Bits I) (s : Bits L) (hI : P.A = I + L)
    (hAtoms : ∀ j : Fin L, P.evalNode (AigerSeq.aigEnv inp s) (I + 1 + j.val) = s j)
    (hNd : P.A + 1 ≤ nd) (h32 : 2 * (nd + cl.length) < 2 ^ 32)
    (hWfCl : ∀ l ∈ cl, (l >>> 1).toNat < L)
    (hGates : ∀ j (_hj : j < cl.length),
      P.nodes[nd - (P.A + 1) + j]? = some (curClauseEnd nd j, curClauseLit I (cl.getD j 0))) :
    P.evalLit (AigerSeq.aigEnv inp s) (curClauseEnd nd cl.length) = !(evalClause s cl) := by
  have hStep : ∀ k ≤ cl.length,
      P.evalLit (AigerSeq.aigEnv inp s) (curClauseEnd nd k) =
        !((cl.take k).any (evalLatchLit s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [curClauseEnd, Aig.evalLit_one]
    | succ k ih =>
      intro hk
      have hkLt : k < cl.length := by omega
      have hPrev := ih (by omega)
      have hNode : P.A + 1 + (nd - (P.A + 1) + k) = nd + k := by omega
      have hG := evalNode_of_getElem_local hwf (AigerSeq.aigEnv inp s) (hGates k hkLt)
      rw [hNode] at hG
      have hEnd : curClauseEnd nd (k + 1) = UInt32.ofNat (2 * (nd + k)) := by
        simp [curClauseEnd]
      rw [hEnd, evalLit_ofNat_two_mul_local P _ (by omega), hG, hPrev]
      have hLitMem : cl.getD k 0 ∈ cl := by
        simp only [List.getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
        exact List.getElem_mem hkLt
      have hjL : ((cl.getD k 0) >>> 1).toNat < L := hWfCl _ hLitMem
      have hCur : P.evalLit (AigerSeq.aigEnv inp s) (curClauseLit I (cl.getD k 0)) =
          !(evalLatchLit s (cl.getD k 0)) := by
        unfold curClauseLit
        rw [evalLit_xor_and1_xor1, evalLit_ofNat_two_mul_local P _ (by omega),
          hAtoms ⟨((cl.getD k 0) >>> 1).toNat, hjL⟩]
        unfold evalLatchLit
        simp only [hjL, ↓reduceDIte]
        cases s ⟨((cl.getD k 0) >>> 1).toNat, hjL⟩ <;>
          cases ((cl.getD k 0 &&& 1) != 0) <;> rfl
      rw [hCur, List.take_succ_eq_append_getElem hkLt, List.any_append]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, List.getD,
        List.getElem?_eq_getElem hkLt, Option.getD_some]
  simpa [evalClause] using hStep cl.length (Nat.le_refl _)

private theorem eval_curInvAux {P : Aig} (hwf : P.Wf) {I L : Nat}
    (inp : Bits I) (s : Bits L) (hI : P.A = I + L)
    (hAtoms : ∀ j : Fin L, P.evalNode (AigerSeq.aigEnv inp s) (I + 1 + j.val) = s j) :
    ∀ (cls : List (List UInt32)) (nd : Nat) (invLit : UInt32),
      P.A + 1 ≤ nd →
      2 * (nd + cls.length + totalLitsList cls) < 2 ^ 32 →
      (∀ cl ∈ cls, ∀ l ∈ cl, (l >>> 1).toNat < L) →
      (∀ j (hj : j < (curInvAux I nd invLit cls).1.length),
        P.nodes[nd - (P.A + 1) + j]? = some ((curInvAux I nd invLit cls).1[j]'hj)) →
      P.evalLit (AigerSeq.aigEnv inp s) (curInvAux I nd invLit cls).2.1 =
        (P.evalLit (AigerSeq.aigEnv inp s) invLit && cls.all (evalClause s)) := by
  intro cls
  induction cls with
  | nil =>
    intro nd invLit _ _ _ _
    simp [curInvAux]
  | cons cl cls ih =>
    intro nd invLit hNd h32 hWf hGates
    have hClWf : ∀ l ∈ cl, (l >>> 1).toNat < L := hWf cl List.mem_cons_self
    have hClsWf : ∀ c ∈ cls, ∀ l ∈ c, (l >>> 1).toNat < L :=
      fun c hc => hWf c (List.mem_cons_of_mem _ hc)
    have hClG : ∀ j (hj : j < cl.length),
        P.nodes[nd - (P.A + 1) + j]? = some (curClauseEnd nd j, curClauseLit I (cl.getD j 0)) := by
      intro j hj
      have hjAll : j < (curInvAux I nd invLit (cl :: cls)).1.length := by
        unfold curInvAux; simp only [List.length_append, curClauseGates_length]; omega
      have hG := hGates j hjAll
      unfold curInvAux at hG
      dsimp only at hG
      rw [List.getElem_append_left (by rw [curClauseGates_length]; exact hj)] at hG
      simpa [curClauseGates] using hG
    have hEvalNeg := eval_curClause hwf inp s hI hAtoms hNd
      (by simp [totalLitsList] at h32; omega) hClWf hClG
    have hConjIdx : cl.length < (curInvAux I nd invLit (cl :: cls)).1.length := by
      unfold curInvAux; simp only [List.length_append, curClauseGates_length, List.length_cons]
      omega
    have hConjG : P.nodes[nd - (P.A + 1) + cl.length]? =
        some (invLit, curClauseEnd nd cl.length ^^^ 1) := by
      have hG := hGates cl.length hConjIdx
      rw [← List.getElem?_eq_getElem] at hG
      unfold curInvAux at hG
      dsimp only at hG
      rw [List.getElem?_append_right (by rw [curClauseGates_length]; exact Nat.le_refl _),
        curClauseGates_length, Nat.sub_self, List.getElem?_cons_zero] at hG
      exact hG
    have hConjNode := evalNode_of_getElem_local hwf (AigerSeq.aigEnv inp s) hConjG
    rw [show P.A + 1 + (nd - (P.A + 1) + cl.length) = nd + cl.length by omega] at hConjNode
    have hInv'Eval : P.evalLit (AigerSeq.aigEnv inp s) (UInt32.ofNat (2 * (nd + cl.length))) =
        (P.evalLit (AigerSeq.aigEnv inp s) invLit && evalClause s cl) := by
      rw [evalLit_ofNat_two_mul_local P _ (by simp [totalLitsList] at h32; omega),
        hConjNode, Aig.evalLit_xor_one, hEvalNeg, Bool.not_not]
    have hRestG : ∀ j (hj : j < (curInvAux I (nd + cl.length + 1)
        (UInt32.ofNat (2 * (nd + cl.length))) cls).1.length),
        P.nodes[nd + cl.length + 1 - (P.A + 1) + j]? =
          some ((curInvAux I (nd + cl.length + 1)
            (UInt32.ofNat (2 * (nd + cl.length))) cls).1[j]'hj) := by
      intro j hj
      have hjAll : cl.length + 1 + j < (curInvAux I nd invLit (cl :: cls)).1.length := by
        unfold curInvAux; simp only [List.length_append, curClauseGates_length, List.length_cons]
        omega
      have hG := hGates (cl.length + 1 + j) hjAll
      rw [← List.getElem?_eq_getElem] at hG
      unfold curInvAux at hG
      dsimp only at hG
      rw [List.getElem?_append_right (by rw [curClauseGates_length]; omega),
        curClauseGates_length] at hG
      have hSub : cl.length + 1 + j - cl.length = j + 1 := by omega
      rw [hSub, List.getElem?_cons_succ, List.getElem?_eq_getElem hj] at hG
      rw [show nd + cl.length + 1 - (P.A + 1) + j = nd - (P.A + 1) + (cl.length + 1 + j) by omega]
      exact hG
    have hRec := ih (nd + cl.length + 1) (UInt32.ofNat (2 * (nd + cl.length)))
      (by omega) (by simp [totalLitsList] at h32; omega) hClsWf hRestG
    unfold curInvAux
    dsimp only
    rw [hRec, hInv'Eval, List.all_cons, Bool.and_assoc]

private theorem eval_consChain {P : Aig} (hwf : P.Wf) {g : Aiger19}
    (inp : Bits g.base.I) (s : Bits g.base.L) {nd : Nat} {invCur : UInt32}
    (hNd : P.A + 1 ≤ nd) (h32 : 2 * (nd + g.cons.size) < 2 ^ 32)
    (hBaseEval : ∀ l : UInt32, (l >>> 1).toNat ≤ g.base.M →
      P.evalLit (AigerSeq.aigEnv inp s) l = g.base.evalLit inp s l)
    (hGwf : g.Wf)
    (hGates : ∀ j (_hj : j < g.cons.size),
      P.nodes[nd - (P.A + 1) + j]? = some (consChainEnd nd invCur j, g.cons.getD j 0)) :
    P.evalLit (AigerSeq.aigEnv inp s) (consChainEnd nd invCur g.cons.size) =
      (P.evalLit (AigerSeq.aigEnv inp s) invCur && g.consOk inp s) := by
  have hStep : ∀ k ≤ g.cons.size,
      P.evalLit (AigerSeq.aigEnv inp s) (consChainEnd nd invCur k) =
        (P.evalLit (AigerSeq.aigEnv inp s) invCur &&
          (g.cons.toList.take k).all fun c => g.base.evalLit inp s c) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [consChainEnd]
    | succ k ih =>
      intro hk
      have hkLt : k < g.cons.size := by omega
      have hPrev := ih (by omega)
      have hG := evalNode_of_getElem_local hwf (AigerSeq.aigEnv inp s) (hGates k hkLt)
      rw [show P.A + 1 + (nd - (P.A + 1) + k) = nd + k by omega] at hG
      have hEnd : consChainEnd nd invCur (k + 1) = UInt32.ofNat (2 * (nd + k)) := by
        simp [consChainEnd]
      rw [hEnd, evalLit_ofNat_two_mul_local P _ (by omega), hG, hPrev]
      have hbd : (g.cons.getD k 0 >>> 1).toNat ≤ g.base.M := by
        have := Bmc.cons_getD_bd hGwf k; rw [u32_lsr1_toNat_local]; omega
      rw [hBaseEval _ hbd, List.take_succ_eq_append_getElem (by simpa using hkLt), List.all_append]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, Array.getD, hkLt,
        ↓reduceDIte]
      rfl
  have hAll := hStep g.cons.size (Nat.le_refl _)
  rwa [show g.cons.toList.take g.cons.size = g.cons.toList from by
    rw [← Array.length_toList, List.take_length]] at hAll

private theorem eval_nxtClause {P : Aig} (hwf : P.Wf) {g : Aiger19} (hGwf : g.Wf)
    (inp : Bits g.base.I) (s : Bits g.base.L) {nd : Nat} {guard : UInt32} {cl : List UInt32}
    (hNd : P.A + 1 ≤ nd) (h32 : 2 * (nd + cl.length) < 2 ^ 32)
    (hWfCl : ∀ l ∈ cl, (l >>> 1).toNat < g.base.L)
    (hBaseEval : ∀ l : UInt32, (l >>> 1).toNat ≤ g.base.M →
      P.evalLit (AigerSeq.aigEnv inp s) l = g.base.evalLit inp s l)
    (hGates : ∀ j (_hj : j < cl.length),
      P.nodes[nd - (P.A + 1) + j]? =
        some (nxtClauseEnd nd guard j, nxtClauseLit g.base.latchNext (cl.getD j 0))) :
    P.evalLit (AigerSeq.aigEnv inp s) (nxtClauseEnd nd guard cl.length) =
      (P.evalLit (AigerSeq.aigEnv inp s) guard &&
        !(evalClause (g.base.toSeqCircuit.nextState inp s) cl)) := by
  have hStep : ∀ k ≤ cl.length,
      P.evalLit (AigerSeq.aigEnv inp s) (nxtClauseEnd nd guard k) =
        (P.evalLit (AigerSeq.aigEnv inp s) guard &&
          !((cl.take k).any (evalLatchLit (g.base.toSeqCircuit.nextState inp s)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [nxtClauseEnd]
    | succ k ih =>
      intro hk
      have hkLt : k < cl.length := by omega
      have hPrev := ih (by omega)
      have hG := evalNode_of_getElem_local hwf (AigerSeq.aigEnv inp s) (hGates k hkLt)
      rw [show P.A + 1 + (nd - (P.A + 1) + k) = nd + k by omega] at hG
      have hEnd : nxtClauseEnd nd guard (k + 1) = UInt32.ofNat (2 * (nd + k)) := by
        simp [nxtClauseEnd]
      rw [hEnd, evalLit_ofNat_two_mul_local P _ (by omega), hG, hPrev]
      have hLitMem : cl.getD k 0 ∈ cl := by
        simp only [List.getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
        exact List.getElem_mem hkLt
      have hjL : ((cl.getD k 0) >>> 1).toNat < g.base.L := hWfCl _ hLitMem
      have hbd : (g.base.latchNext.getD ((cl.getD k 0) >>> 1).toNat 0 >>> 1).toNat ≤ g.base.M := by
        rw [u32_lsr1_toNat_local]
        unfold Array.getD; split
        · next hSz =>
          have hB := hGwf.base_wf.latchNext_bd ((cl.getD k 0) >>> 1).toNat hSz
          change g.base.latchNext[(cl.getD k 0 >>> 1).toNat].toNat / 2 ≤ g.base.M
          omega
        · simp only [UInt32.toNat_zero]; omega
      have hNxt : P.evalLit (AigerSeq.aigEnv inp s) (nxtClauseLit g.base.latchNext (cl.getD k 0)) =
          !(evalLatchLit (g.base.toSeqCircuit.nextState inp s) (cl.getD k 0)) := by
        unfold nxtClauseLit
        rw [evalLit_xor_and1_xor1, hBaseEval _ hbd]
        unfold evalLatchLit AigerSeq.toSeqCircuit
        simp only [hjL, ↓reduceDIte]
        cases g.base.evalLit inp s (g.base.latchNext.getD (cl.getD k 0 >>> 1).toNat 0) <;>
          cases ((cl.getD k 0 &&& 1) != 0) <;> rfl
      rw [hNxt, List.take_succ_eq_append_getElem hkLt, List.any_append]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, Bool.and_assoc,
        List.getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
  simpa [evalClause] using hStep cl.length (Nat.le_refl _)

private theorem eval_nxtInvAux {P : Aig} (hwf : P.Wf) {g : Aiger19} (hGwf : g.Wf)
    (inp : Bits g.base.I) (s : Bits g.base.L)
    (hBaseEval : ∀ l : UInt32, (l >>> 1).toNat ≤ g.base.M →
      P.evalLit (AigerSeq.aigEnv inp s) l = g.base.evalLit inp s l) :
    ∀ (cls : List (List UInt32)) (nd : Nat) (guard : UInt32),
      P.A + 1 ≤ nd →
      2 * (nd + totalLitsList cls) < 2 ^ 32 →
      (∀ cl ∈ cls, ∀ l ∈ cl, (l >>> 1).toNat < g.base.L) →
      (∀ j (hj : j < (nxtInvAux g.base.latchNext nd guard cls).1.length),
        P.nodes[nd - (P.A + 1) + j]? = some ((nxtInvAux g.base.latchNext nd guard cls).1[j]'hj)) →
      (∀ q ∈ (nxtInvAux g.base.latchNext nd guard cls).2,
        P.evalLit (AigerSeq.aigEnv inp s) q.1 = P.evalLit (AigerSeq.aigEnv inp s) q.2) →
      P.evalLit (AigerSeq.aigEnv inp s) guard = true →
      cls.all (evalClause (g.base.toSeqCircuit.nextState inp s)) = true := by
  intro cls
  induction cls with
  | nil => intro _ _ _ _ _ _ _ _; rfl
  | cons cl cls ih =>
    intro nd guard hNd h32 hWf hGates hOuts hGuard
    have hClWf : ∀ l ∈ cl, (l >>> 1).toNat < g.base.L := hWf cl List.mem_cons_self
    have hClsWf : ∀ c ∈ cls, ∀ l ∈ c, (l >>> 1).toNat < g.base.L :=
      fun c hc => hWf c (List.mem_cons_of_mem _ hc)
    have hClG : ∀ j (hj : j < cl.length),
        P.nodes[nd - (P.A + 1) + j]? =
          some (nxtClauseEnd nd guard j, nxtClauseLit g.base.latchNext (cl.getD j 0)) := by
      intro j hj
      have hjAll : j < (nxtInvAux g.base.latchNext nd guard (cl :: cls)).1.length := by
        unfold nxtInvAux; simp only [List.length_append, nxtClauseGates_length]; omega
      have hG := hGates j hjAll
      unfold nxtInvAux at hG
      dsimp only at hG
      rw [List.getElem_append_left (by rw [nxtClauseGates_length]; exact hj)] at hG
      simpa [nxtClauseGates] using hG
    have hEvalCl := eval_nxtClause hwf hGwf inp s hNd (by simp [totalLitsList] at h32; omega)
      hClWf hBaseEval hClG
    have hOut0 := hOuts (nxtClauseEnd nd guard cl.length, 0)
      (by unfold nxtInvAux; exact List.mem_cons_self)
    rw [hEvalCl, hGuard, Aig.evalLit_zero, Bool.true_and, Bool.not_eq_false'] at hOut0
    have hRestG : ∀ j (hj : j < (nxtInvAux g.base.latchNext (nd + cl.length) guard cls).1.length),
        P.nodes[nd + cl.length - (P.A + 1) + j]? =
          some ((nxtInvAux g.base.latchNext (nd + cl.length) guard cls).1[j]'hj) := by
      intro j hj
      have hjAll : cl.length + j < (nxtInvAux g.base.latchNext nd guard (cl :: cls)).1.length := by
        unfold nxtInvAux; simp only [List.length_append, nxtClauseGates_length]; omega
      have hG := hGates (cl.length + j) hjAll
      rw [← List.getElem?_eq_getElem] at hG
      unfold nxtInvAux at hG
      dsimp only at hG
      rw [List.getElem?_append_right (by rw [nxtClauseGates_length]; omega),
        nxtClauseGates_length, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj] at hG
      rw [show nd + cl.length - (P.A + 1) + j = nd - (P.A + 1) + (cl.length + j) by omega]
      exact hG
    have hRestO : ∀ q ∈ (nxtInvAux g.base.latchNext (nd + cl.length) guard cls).2,
        P.evalLit (AigerSeq.aigEnv inp s) q.1 = P.evalLit (AigerSeq.aigEnv inp s) q.2 :=
      fun q hq => hOuts q (by unfold nxtInvAux; exact List.mem_cons_of_mem _ hq)
    have hRec := ih (nd + cl.length) guard (by omega) (by simp [totalLitsList] at h32; omega)
      hClsWf hRestG hRestO hGuard
    simp [hOut0, hRec]

private theorem aig_base_extend {g : Aiger19} (hwf : g.Wf) (inv : IndInv) :
    g.base.toAig ≤ aig g inv := by
  have hA := hwf.base_wf.ands_sz
  refine ⟨rfl, ?_, fun i hi => ?_⟩
  · simp only [aig, List.size_toArray, gates_length hwf inv, nGates, AigerSeq.toAig, hA]; omega
  · have hiA : i < g.base.A := by simpa only [AigerSeq.toAig, hA] using hi
    change (gates g inv).toArray[i]? = _
    rw [List.getElem?_toArray]
    unfold gates miterParts; dsimp only
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by simp only [Array.length_toList, hA]; exact hiA)]
    exact List.getElem?_eq_getElem (by simpa only [Array.length_toList, hA] using hiA)

private theorem aig_base_eval {g : Aiger19} (hwf : g.Wf) (inv : IndInv)
    (inp : Bits g.base.I) (s : Bits g.base.L) (l : UInt32)
    (hl : (l >>> 1).toNat ≤ g.base.M) :
    (aig g inv).evalLit (AigerSeq.aigEnv inp s) l = g.base.evalLit inp s l := by
  have hlt : (l >>> 1).toNat < g.base.toAig.A + 1 + g.base.toAig.nodes.size := by
    simp only [AigerSeq.toAig, hwf.base_wf.ands_sz]; unfold AigerSeq.M at hl; omega
  have hlt2 : l.toNat < 2 * (g.base.toAig.A + 1 + g.base.toAig.nodes.size) := by
    rw [u32_lsr1_toNat_local] at hlt; omega
  exact Aig.evalLit_extend (ρ := AigerSeq.aigEnv inp s) (aig_base_extend hwf inv) hlt2

private theorem aig_atoms_eval (g : Aiger19) (inv : IndInv)
    (inp : Bits g.base.I) (s : Bits g.base.L) (j : Fin g.base.L) :
    (aig g inv).evalNode (AigerSeq.aigEnv inp s) (g.base.I + 1 + j.val) = s j := by
  have hLePi : g.base.I + 1 + j.val ≤ (aig g inv).A := by
    change g.base.I + 1 + j.val ≤ g.base.I + g.base.L; omega
  rw [Aig.evalNode_atom (aig g inv) (AigerSeq.aigEnv inp s) (by omega) hLePi]
  unfold AigerSeq.aigEnv
  have h1 : ¬ (1 ≤ g.base.I + 1 + j.val ∧ g.base.I + 1 + j.val ≤ g.base.I) := by omega
  have h2 : g.base.I + 1 ≤ g.base.I + 1 + j.val ∧ g.base.I + 1 + j.val ≤ g.base.I + g.base.L := by
    omega
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 1; apply Fin.ext; dsimp only; omega

private theorem aig_cur_gate {g : Aiger19} (hwf : g.Wf) (inv : IndInv)
    (j : Nat) (hj : j < (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1.length) :
    (aig g inv).nodes[(nPi g + 1 + g.base.A) - ((aig g inv).A + 1) + j]? =
      some ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1[j]'hj) := by
  change (gates g inv).toArray[(nPi g + 1 + g.base.A) - (nPi g + 1) + j]? = _
  rw [Nat.add_sub_cancel_left, List.getElem?_toArray]
  unfold gates miterParts; dsimp only
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by
      simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz]; omega),
    getElem?_append_right_offset (by simp only [Array.length_toList, hwf.base_wf.ands_sz])]
  exact List.getElem?_eq_getElem hj

private theorem aig_cons_gate {g : Aiger19} (hwf : g.Wf) (inv : IndInv)
    (j : Nat) (hj : j < g.cons.size) :
    (aig g inv).nodes[(curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 -
        ((aig g inv).A + 1) + j]? =
      some (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 j, g.cons.getD j 0) := by
  have hCurM := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  change (gates g inv).toArray[_ - (nPi g + 1) + j]? = _
  rw [List.getElem?_toArray]
  have hIdx : (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 -
      (nPi g + 1) + j = g.base.A +
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1.length + j := by
    rw [hCurM.1, hCurM.2]; omega
  rw [hIdx]
  unfold gates miterParts; dsimp only
  rw [List.append_assoc, List.getElem?_append_left (by
    simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz,
      consGates, List.length_map, List.length_range]; omega),
    getElem?_append_right_offset (by simp only [List.length_append, Array.length_toList,
      hwf.base_wf.ands_sz])]
  simp only [consGates, List.getElem?_map, List.getElem?_range hj, Option.map_some]

private theorem aig_bad_gate {g : Aiger19} (hwf : g.Wf) (inv : IndInv) :
    (aig g inv).nodes[(curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 -
        ((aig g inv).A + 1) + g.cons.size]? =
      some (badGate (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons
        (g.badLits.getD inv.prop 0)) := by
  have hCurM := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  change (gates g inv).toArray[_ - (nPi g + 1) + g.cons.size]? = _
  rw [List.getElem?_toArray]
  have hIdx : (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 -
      (nPi g + 1) + g.cons.size = (g.base.A +
      (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1.length + g.cons.size) + 0 := by
    rw [hCurM.1, hCurM.2]; omega
  rw [hIdx]
  unfold gates miterParts; dsimp only
  rw [List.getElem?_append_left (by
    simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz,
      consGates, List.length_map, List.length_range, List.length_singleton]; omega),
    getElem?_append_right_offset (by
      simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz,
        consGates, List.length_map, List.length_range])]
  simp only [List.getElem?_cons_zero]

private theorem aig_nxt_gate {g : Aiger19} (hwf : g.Wf) (inv : IndInv)
    (j : Nat)
    (hj : j < (nxtInvAux g.base.latchNext
        ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
        inv.clauses).1.length) :
    (aig g inv).nodes[((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 +
        g.cons.size + 1) - ((aig g inv).A + 1) + j]? =
      some ((nxtInvAux g.base.latchNext
        ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
        inv.clauses).1[j]'hj) := by
  have hCurM := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  change (gates g inv).toArray[_ - (nPi g + 1) + j]? = _
  rw [List.getElem?_toArray]
  have hIdx : (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 +
      g.cons.size + 1 - (nPi g + 1) + j =
      (g.base.A + (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).1.length +
        g.cons.size + 1) + j := by
    rw [hCurM.1, hCurM.2]; omega
  rw [hIdx]
  unfold gates miterParts; dsimp only
  rw [getElem?_append_right_offset (by
    simp only [List.length_append, Array.length_toList, hwf.base_wf.ands_sz,
      consGates, List.length_map, List.length_range, List.length_singleton])]
  exact List.getElem?_eq_getElem hj

/-- Main `CEC2` soundness bridge: `MiterEquiv` on `indInvProb g inv = some p` implies
Initiation, Consecution, Safety, and therefore unbounded safety `g.Safe inv.prop`! -/
public theorem indInvProb_miterEquiv_implies_all {g : Aiger19} {inv : IndInv} {p : CecProb}
    (hwf : g.Wf) (hInvWf : inv.Wf g.base.L)
    (hp : indInvProb g inv = some p) (hmeq : MiterEquiv p.toMiter) :
    IndInvInit g inv ∧ IndInvConsec g inv ∧ IndInvSafety g inv ∧ g.Safe inv.prop := by
  have hPwf := indInvProb_wf hwf hInvWf hp
  obtain ⟨hok, rfl⟩ := indInvProb_eq hp
  obtain ⟨hProp, _, hNodesLt, hChkInit⟩ := ok_iff.mp hok
  have hInit : IndInvInit g inv := checkInit_sound hInvWf hChkInit
  have hNodesLt' : g.base.I + g.base.L + 1 + (g.base.A + g.cons.size + 1 + inv.clauses.length +
      2 * totalLitsList inv.clauses) < 0x04000000 := by
    simpa only [nPi, nGates, totalLits, cecMaxNodes] using hNodesLt
  have hM : g.base.M = g.base.I + g.base.L + g.base.A := rfl
  have hCurM := curInvAux_meta g.base.I inv.clauses (nPi g + 1 + g.base.A) 1
  have hCurNd1 : (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 =
      g.base.I + g.base.L + 1 + g.base.A + inv.clauses.length + totalLitsList inv.clauses := by
    simpa only [nPi] using hCurM.2
  have hGuardEval : ∀ (inp : Bits g.base.I) (s : Bits g.base.L),
      (aig g inv).evalLit (AigerSeq.aigEnv inp s)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size) =
        (evalInv s inv && g.consOk inp s) := by
    intro inp s
    have hC1 := eval_curInvAux hPwf.orig_wf inp s rfl (aig_atoms_eval g inv inp s)
      inv.clauses (nPi g + 1 + g.base.A) 1
      (by change nPi g + 1 ≤ _; omega) (by unfold nPi; omega) hInvWf (aig_cur_gate hwf inv)
    rw [Aig.evalLit_one, Bool.true_and] at hC1
    have hC2 := eval_consChain hPwf.orig_wf inp s
      (nd := (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2)
      (invCur := (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1)
      (by change nPi g + 1 ≤ _; rw [hCurNd1]; unfold nPi; omega) (by rw [hCurNd1]; omega)
      (aig_base_eval hwf inv inp s) hwf (aig_cons_gate hwf inv)
    rw [hC2, hC1]; rfl
  have hConsec : IndInvConsec g inv := by
    intro inp s hInvS hConsS
    have hGTrue : (aig g inv).evalLit (AigerSeq.aigEnv inp s)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size) =
        true := by
      rw [hGuardEval inp s, hInvS, hConsS]; rfl
    have hNxtOuts : ∀ q ∈ (nxtInvAux g.base.latchNext
        ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
        inv.clauses).2,
        (aig g inv).evalLit (AigerSeq.aigEnv inp s) q.1 =
        (aig g inv).evalLit (AigerSeq.aigEnv inp s) q.2 := by
      intro q hq
      exact hmeq (AigerSeq.aigEnv inp s) q (by
        change q ∈ outs g inv; unfold outs miterParts; exact List.mem_cons_of_mem _ hq)
    exact eval_nxtInvAux hPwf.orig_wf hwf inp s (aig_base_eval hwf inv inp s) inv.clauses
      ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size + 1)
      (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size)
      (by change nPi g + 1 ≤ _; rw [hCurNd1]; unfold nPi; omega) (by rw [hCurNd1]; omega)
      hInvWf (aig_nxt_gate hwf inv) hNxtOuts hGTrue
  have hSafe : IndInvSafety g inv := by
    intro hP inp s hInvS hConsS
    have hGTrue : (aig g inv).evalLit (AigerSeq.aigEnv inp s)
        (consChainEnd (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2
          (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.1 g.cons.size) =
        true := by
      rw [hGuardEval inp s, hInvS, hConsS]; rfl
    have hOut0 := hmeq (AigerSeq.aigEnv inp s) (UInt32.ofNat
        (2 * ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size)), 0)
      (by change _ ∈ outs g inv; unfold outs miterParts; exact List.mem_cons_self)
    change (aig g inv).evalLit (AigerSeq.aigEnv inp s) _ =
      (aig g inv).evalLit (AigerSeq.aigEnv inp s) 0 at hOut0
    rw [Aig.evalLit_zero,
      evalLit_ofNat_two_mul_local (aig g inv) _ (by rw [hCurNd1]; omega)] at hOut0
    have hNode := evalNode_of_getElem_local hPwf.orig_wf (AigerSeq.aigEnv inp s)
      (aig_bad_gate hwf inv)
    rw [show (aig g inv).A + 1 +
        ((curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 - ((aig g inv).A + 1) +
          g.cons.size) =
        (curInvAux g.base.I (nPi g + 1 + g.base.A) 1 inv.clauses).2.2 + g.cons.size by
      change nPi g + 1 + (_ - (nPi g + 1) + g.cons.size) = _; rw [hCurNd1]; omega] at hNode
    rw [hNode] at hOut0
    have hbd : (g.badLits.getD inv.prop 0 >>> 1).toNat ≤ g.base.M := by
      have := Bmc.badLits_getD_bd hwf inv.prop; rw [u32_lsr1_toNat_local]; omega
    change ((aig g inv).evalLit (AigerSeq.aigEnv inp s) _ &&
      (aig g inv).evalLit (AigerSeq.aigEnv inp s) (g.badLits.getD inv.prop 0)) = false at hOut0
    rw [hGTrue, Bool.true_and, aig_base_eval hwf inv inp s _ hbd] at hOut0
    simpa [Array.getD, hP] using hOut0
  exact ⟨hInit, hConsec, hSafe, indInv_implies_safe hInit hConsec hSafe⟩

/-- Headline soundness corollary: `MiterEquiv` on `indInvProb g inv = some p` implies
unbounded safety `g.Safe inv.prop`. -/
public theorem indInvProb_miterEquiv_implies_safe {g : Aiger19} {inv : IndInv} {p : CecProb}
    (hwf : g.Wf) (hInvWf : inv.Wf g.base.L)
    (hp : indInvProb g inv = some p) (hmeq : MiterEquiv p.toMiter) :
    g.Safe inv.prop :=
  (indInvProb_miterEquiv_implies_all hwf hInvWf hp hmeq).2.2.2

end IndInv

end LeanQbe.T.Examples.Cec.IndInv
