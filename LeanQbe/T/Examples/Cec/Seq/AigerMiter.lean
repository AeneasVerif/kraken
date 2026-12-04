/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger

/-!
# AIGER Step-Miter Builder, Soundness Bridge & `CEC2` Round-Trip (`Cec.Seq.AigerMiter`)

Defines:
- Deterministic 1-step miter builder (`buildStepMiterOuts`, `buildStepMiterProb`, `encodeCecProbOf`)
  mapping `(gold : AigerSeq, impl : AigerSeq, rm : RMap)` to `CecProb` and canonical `CEC2` bytes.
- Proof that `buildStepMiterProb` produces `ProbWf` `CecProb`s.
- Explicit `AigStepMiter` witness (`buildStepMiterWitness`) and
  `aigPair_stepMiter_implies_traceEquiv` yielding `TraceEquiv` on
  `(gold.toSeqCircuit rm.piConsts, impl.toSeqCircuit rm.piConsts)` whenever `MiterEquiv p.toMiter`
  holds.
- Exact encoder/parser round-trip theorem `parseCecProb_encodeCecProbOf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. Deterministic 1-Step Miter Builder & `CEC2` Encoding -/

/-- Count `.free` entries in `entries[0 .. stop - 1]`. -/
def countFreeBefore (entries : Array RMapEntry) (stop : Nat) : Nat :=
  (entries.toList.take stop).foldl
    (fun acc e => match e with | .free => acc + 1 | _ => acc) 0

/-- Total count of `.free` entries in `rm.entries`. -/
def RMap.nFree (rm : RMap) : Nat :=
  countFreeBefore rm.entries rm.entries.size

/-- Index of the `slot`-th `.free` entry in `rm.entries`, used to decode free impl latches. -/
def freeLatchAtAux (entries : List RMapEntry) (idx slot : Nat) : Nat :=
  match entries with
  | [] => 0
  | e :: es =>
    match e with
    | .free => if slot == 0 then idx else freeLatchAtAux es (idx + 1) (slot - 1)
    | _ => freeLatchAtAux es (idx + 1) slot

/-- Lookup PI constant override in `piConsts`. -/
def piConstLookup (piConsts : List (Nat × Bool)) (k : Nat) : Option Bool :=
  match piConsts.find? (fun c => c.1 == k) with
  | some c => some c.2
  | none => none

/-- Remap a node index from `gold` (`0 .. M0`) into the step-miter's `orig` AIG. -/
def remapGoldNode (I0 L0 nPiM : Nat) (piConsts : List (Nat × Bool)) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ I0 then
    match piConstLookup piConsts (nd - 1) with
    | some true => 1
    | some false => 0
    | none => UInt32.ofNat (2 * nd)
  else if nd ≤ I0 + L0 then
    UInt32.ofNat (2 * nd)
  else
    UInt32.ofNat (2 * (nPiM + 1 + (nd - (I0 + L0 + 1))))

/-- Remap a `gold` literal into the step-miter's `orig` AIG. -/
def remapGoldLit (I0 L0 nPiM : Nat) (piConsts : List (Nat × Bool)) (l : UInt32) : UInt32 :=
  remapGoldNode I0 L0 nPiM piConsts (l >>> 1).toNat ^^^ (l &&& 1)

/-- Remap a node index from `impl` (`0 .. M1`) into the step-miter's `orig` AIG. -/
def remapImplNode (I0 L0 A0 nPiM : Nat) (rm : RMap) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ I0 then
    match piConstLookup rm.piConsts (nd - 1) with
    | some true => 1
    | some false => 0
    | none => UInt32.ofNat (2 * nd)
  else if nd ≤ I0 + rm.entries.size then
    let i := nd - (I0 + 1)
    match rm.entries.getD i .free with
    | .goldBit idx inv =>
      UInt32.ofNat (2 * (I0 + 1 + idx)) ^^^ (if inv then 1 else 0)
    | .constVal val => if val then 1 else 0
    | .free => UInt32.ofNat (2 * (I0 + L0 + 1 + countFreeBefore rm.entries i))
  else
    UInt32.ofNat (2 * (nPiM + 1 + A0 + (nd - (I0 + rm.entries.size + 1))))

/-- Remap an `impl` literal into the step-miter's `orig` AIG. -/
def remapImplLit (I0 L0 A0 nPiM : Nat) (rm : RMap) (l : UInt32) : UInt32 :=
  remapImplNode I0 L0 A0 nPiM rm (l >>> 1).toNat ^^^ (l &&& 1)

/-- Build the `O + nMapped` (or `[(0, 0)]` if `0`) step-miter output pairs. -/
def buildStepMiterOuts (g0 g1 : AigerSeq) (rm : RMap) : List (UInt32 × UInt32) :=
  let nPiM := g0.I + g0.L + rm.nFree
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))
  let latchPairs := (List.finRange g1.L).filterMap fun i =>
    match rm.entries.getD i.val .free with
    | .goldBit idx inv =>
      let gLit := remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD idx 0)
      let lhs := if inv then gLit ^^^ 1 else gLit
      let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0)
      some (lhs, rhs)
    | .constVal val =>
      let lhs : UInt32 := if val then 1 else 0
      let rhs := remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0)
      some (lhs, rhs)
    | .free => none
  let all := poPairs ++ latchPairs
  if all.isEmpty then [(0, 0)] else all

/-- Dimension and bound check for `buildStepMiterProb`. -/
def buildStepMiterOk (g0 g1 : AigerSeq) (rm : RMap) : Bool :=
  g0.I == g1.I && g0.O == g1.O && rm.entries.size == g1.L &&
    decide (g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) &&
    decide ((buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut)

/-- Build the deterministic `CecProb` step miter from `(g0, g1, rm)`. -/
def buildStepMiterProb (g0 g1 : AigerSeq) (rm : RMap) : Option CecProb :=
  if buildStepMiterOk g0 g1 rm then
    let nPiM := g0.I + g0.L + rm.nFree
    let gates0 := g0.ands.map fun (r1, r0) =>
      (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
       remapGoldLit g0.I g0.L nPiM rm.piConsts r0)
    let gates1 := g1.ands.map fun (r1, r0) =>
      (remapImplLit g0.I g0.L g0.A nPiM rm r1,
       remapImplLit g0.I g0.L g0.A nPiM rm r0)
    some { orig := { A := nPiM, nodes := gates0 ++ gates1 }, outs := buildStepMiterOuts g0 g1 rm }
  else
    none

/-- Encode a `CecProb` into its canonical `CEC2` wire bytes. -/
def encodeCecProbOf (p : CecProb) : List UInt8 :=
  encodeCecProb p.orig.A
    (p.orig.nodes.toList.map fun g => (g.1.toNat, g.2.toNat))
    (p.outs.map fun q => (q.1.toNat, q.2.toNat))

/-! ## 2. Step-Miter Soundness & `AigStepMiter` Construction -/

private theorem array_getD_eq {α : Type} (a : Array α) {i : Nat} (v : α) (h : i < a.size) :
    a.getD i v = a[i] := by
  simp [Array.getD, h]

private theorem piConstLookup_some_mem {piConsts : List (Nat × Bool)} {k : Nat} {b : Bool}
    (h : piConstLookup piConsts k = some b) : (k, b) ∈ piConsts := by
  unfold piConstLookup at h
  rcases hf : piConsts.find? (fun c => c.1 == k) with _ | c
  · simp [hf] at h
  · simp only [hf, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have heq : c.1 = k := by simpa using hpred
    rcases c with ⟨ck, cb⟩
    simp only at heq h
    subst heq h
    exact hmem

private theorem countFree_mono (l : List RMapEntry) (init : Nat) :
    init ≤ l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases x
    · exact ih init
    · exact ih init
    · exact Nat.le_trans (Nat.le_succ init) (ih (init + 1))

private theorem countFreeBefore_lt {entries : Array RMapEntry} {i : Nat}
    (hi : i < entries.size) (hf : entries[i] = .free) :
    countFreeBefore entries i < countFreeBefore entries entries.size := by
  unfold countFreeBefore
  have hi' : i < entries.toList.length := by rw [Array.length_toList]; exact hi
  have htake : entries.toList.take entries.size = entries.toList := by
    rw [← Array.length_toList]; exact List.take_length
  have hdrop : entries.toList =
      (entries.toList.take i ++ [entries.toList[i]]) ++ entries.toList.drop (i + 1) := by
    rw [← List.take_succ_eq_append_getElem hi']
    exact (List.take_append_drop (i + 1) entries.toList).symm
  rw [htake]
  conv => rhs; rw [hdrop]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfi : entries.toList[i] = .free := by simpa using hf
  rw [hfi]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (countFree_mono _ _)

private theorem remapGoldLit_bd {g0 : AigerSeq} (piConsts : List (Nat × Bool))
    {nPiM bound gBound : Nat} (hPi : g0.I + g0.L ≤ nPiM) (hBound : nPiM + 1 ≤ bound)
    (hGate : ∀ nd, g0.I + g0.L < nd → nd ≤ gBound →
      nPiM + 1 + (nd - (g0.I + g0.L + 1)) < bound)
    (hMax : bound ≤ cecMaxNodes)
    {l : UInt32} (hl : (l >>> 1).toNat ≤ gBound) :
    (remapGoldLit g0.I g0.L nPiM piConsts l >>> 1).toNat < bound := by
  have h32 : ∀ x : Nat, x < bound → 2 * x < 2 ^ 32 := fun x hx => by
    unfold cecMaxNodes at hMax; omega
  unfold remapGoldLit
  rw [u32_xor_and1_lsr1]
  unfold remapGoldNode
  split
  · simp; omega
  · split
    · cases piConstLookup piConsts ((l >>> 1).toNat - 1) with
      | none => rw [u32_ofNat_two_mul_lsr1 (h32 _ (by omega))]; omega
      | some b => cases b <;> simp <;> omega
    · split
      · rw [u32_ofNat_two_mul_lsr1 (h32 _ (by omega))]; omega
      · have hlt := hGate (l >>> 1).toNat (by omega) hl
        rw [u32_ofNat_two_mul_lsr1 (h32 _ hlt)]; exact hlt

private theorem remapImplLit_bd {g0 g1 : AigerSeq} (rm : RMap)
    (hrm : rm.Wf g0.I g0.L g1.L) (hI : g0.I = g1.I)
    {nPiM bound gBound : Nat} (hPi : nPiM = g0.I + g0.L + rm.nFree) (hBound : nPiM + 1 ≤ bound)
    (hGate : ∀ nd, g1.I + g1.L < nd → nd ≤ gBound →
      nPiM + 1 + g0.A + (nd - (g1.I + g1.L + 1)) < bound)
    (hMax : bound ≤ cecMaxNodes)
    {l : UInt32} (hl : (l >>> 1).toNat ≤ gBound) :
    (remapImplLit g0.I g0.L g0.A nPiM rm l >>> 1).toNat < bound := by
  have h32 : ∀ x : Nat, x < bound → 2 * x < 2 ^ 32 := fun x hx => by
    unfold cecMaxNodes at hMax; omega
  have hlsr_xor : ∀ (a : UInt32) (b : Bool),
      ((a ^^^ (if b then 1 else 0)) >>> 1) = (a >>> 1) := fun a b => by
    cases b
    · simp
    · exact u32_xor1_lsr1 a
  unfold remapImplLit
  rw [u32_xor_and1_lsr1]
  unfold remapImplNode
  split
  · simp; omega
  · split
    · cases piConstLookup rm.piConsts ((l >>> 1).toNat - 1) with
      | none => rw [u32_ofNat_two_mul_lsr1 (h32 _ (by omega))]; omega
      | some b => cases b <;> simp <;> omega
    · rw [hrm.entries_sz]
      dsimp only
      split
      · have hi : (l >>> 1).toNat - (g0.I + 1) < rm.entries.size := by
          rw [hrm.entries_sz]; omega
        rw [array_getD_eq rm.entries .free hi]
        cases hbm : rm.entries[(l >>> 1).toNat - (g0.I + 1)] with
        | goldBit idx inv =>
          have hidx := hrm.entries_bd ((l >>> 1).toNat - (g0.I + 1)) hi
          rw [hbm] at hidx
          rw [hlsr_xor, u32_ofNat_two_mul_lsr1 (h32 _ (by omega))]; omega
        | constVal val => cases val <;> simp <;> omega
        | free =>
          have hcf := countFreeBefore_lt hi hbm
          have hnf : countFreeBefore rm.entries rm.entries.size = rm.nFree := rfl
          rw [u32_ofNat_two_mul_lsr1 (h32 _ (by omega))]; omega
      · have hlt := hGate (l >>> 1).toNat (by omega) hl
        rw [← hI] at hlt
        rw [u32_ofNat_two_mul_lsr1 (h32 _ hlt)]
        exact hlt

private theorem buildStepMiterProb_elim {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ rm.entries.size = g1.L ∧
    g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes ∧
    (buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut ∧
    p = {
      orig := {
        A := g0.I + g0.L + rm.nFree
        nodes :=
          (g0.ands.map fun (r1, r0) =>
            (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r1,
             remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r0)) ++
          (g1.ands.map fun (r1, r0) =>
            (remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r1,
             remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r0))
      }
      outs := buildStepMiterOuts g0 g1 rm
    } := by
  unfold buildStepMiterProb at hp
  split at hp
  · next hok =>
    unfold buildStepMiterOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    simp only [Option.some.injEq] at hp
    exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2, hp.symm⟩
  · simp at hp

private theorem buildStepMiterOuts_nonempty (g0 g1 : AigerSeq) (rm : RMap) :
    1 ≤ (buildStepMiterOuts g0 g1 rm).length := by
  unfold buildStepMiterOuts
  dsimp only
  split
  · simp
  · next hne => exact List.length_pos_iff.mpr (by intro hnil; rw [hnil] at hne; exact hne rfl)

private theorem buildStepMiterGates_wf {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) (hI : g0.I = g1.I)
    (hMax : g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) :
    ({ A := g0.I + g0.L + rm.nFree, nodes :=
        (g0.ands.map fun (r1, r0) =>
          (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r1,
           remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r0)) ++
        (g1.ands.map fun (r1, r0) =>
          (remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r1,
           remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r0)) } : Aig).Wf := by
  let nPiM := g0.I + g0.L + rm.nFree
  intro idx hidx
  dsimp only at hidx ⊢
  rw [Array.size_append, Array.size_map, Array.size_map, hwf0.ands_sz, hwf1.ands_sz] at hidx
  by_cases h0 : idx < g0.A
  · have h0' : idx < g0.ands.size := by rw [hwf0.ands_sz]; exact h0
    have hltM : idx < (Array.map (fun x =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts x.1,
         remapGoldLit g0.I g0.L nPiM rm.piConsts x.2)) g0.ands).size := by
      rw [Array.size_map, hwf0.ands_sz]; exact h0
    rw [Array.getElem_append_left hltM, Array.getElem_map]
    have hwf0j := hwf0.ands_wf idx h0'
    have hgate : ∀ l : UInt32, (l >>> 1).toNat < g0.I + g0.L + 1 + idx →
        (remapGoldLit g0.I g0.L nPiM rm.piConsts l >>> 1).toNat < nPiM + 1 + idx := fun l hl =>
      remapGoldLit_bd rm.piConsts (gBound := g0.I + g0.L + idx) (Nat.le_add_right _ _)
        (Nat.le_add_right _ _) (fun nd hgt hnd => by omega) (by unfold cecMaxNodes at *; omega)
        (by omega)
    exact ⟨hgate _ hwf0j.1, hgate _ hwf0j.2.1⟩
  · have h1 : idx - g0.A < g1.A := by omega
    have h1' : idx - g0.A < g1.ands.size := by rw [hwf1.ands_sz]; exact h1
    have hge : (Array.map (fun x =>
        (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts x.1,
         remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts x.2)) g0.ands).size ≤ idx := by
      rw [Array.size_map, hwf0.ands_sz]; omega
    simp only [Array.getElem_append_right hge, Array.getElem_map]
    simp only [Array.size_map, hwf0.ands_sz]
    have hwf1j := hwf1.ands_wf (idx - g0.A) h1'
    have hgate : ∀ l : UInt32, (l >>> 1).toNat < g1.I + g1.L + 1 + (idx - g0.A) →
        (remapImplLit g0.I g0.L g0.A nPiM rm l >>> 1).toNat < nPiM + 1 + idx := fun l hl =>
      remapImplLit_bd rm hrm hI rfl (gBound := g1.I + g1.L + (idx - g0.A)) (Nat.le_add_right _ _)
        (fun nd hgt hnd => by omega) (by unfold cecMaxNodes at *; omega)
        (by omega)
    exact ⟨hgate _ hwf1j.1, hgate _ hwf1j.2.1⟩

/-- Well-formedness of `buildStepMiterProb`: `p.orig.Wf`, `p.orig` within `cecMaxNodes`,
`1 ≤ p.outs.length ≤ cecMaxOut`, and all output literals within bounds. -/
theorem buildStepMiterProb_wf {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) : ProbWf p := by
  obtain ⟨hI, hO, _, hMax, hOutLe, rfl⟩ := buildStepMiterProb_elim hp
  let nPiM := g0.I + g0.L + rm.nFree
  let nGatesM := g0.A + g1.A
  have hOutGe := buildStepMiterOuts_nonempty g0 g1 rm
  have hwfOrig := buildStepMiterGates_wf hwf0 hwf1 hrm hI hMax
  have houts_bd : ∀ q ∈ buildStepMiterOuts g0 g1 rm,
      (q.1 >>> 1).toNat < nPiM + 1 + nGatesM ∧
      (q.2 >>> 1).toNat < nPiM + 1 + nGatesM := by
    have hG : ∀ l : UInt32, l.toNat ≤ 2 * g0.M + 1 →
        (remapGoldLit g0.I g0.L nPiM rm.piConsts l >>> 1).toNat < nPiM + 1 + nGatesM := fun l hl =>
      remapGoldLit_bd rm.piConsts (gBound := g0.M) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        (fun nd _ hnd => by unfold AigerSeq.M at hnd; omega)
        (by unfold cecMaxNodes at *; omega)
        (by rw [u32_lsr1_toNat]; omega)
    have hI_bd : ∀ l : UInt32, l.toNat ≤ 2 * g1.M + 1 →
        (remapImplLit g0.I g0.L g0.A nPiM rm l >>> 1).toNat < nPiM + 1 + nGatesM := fun l hl =>
      remapImplLit_bd rm hrm hI rfl (gBound := g1.M) (Nat.le_add_right _ _)
        (fun nd _ hnd => by unfold AigerSeq.M at hnd; omega)
        (by unfold cecMaxNodes at *; omega)
        (by rw [u32_lsr1_toNat]; omega)
    intro q hq
    unfold buildStepMiterOuts at hq
    dsimp only at hq
    split at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      simp; omega
    · rcases List.mem_append.mp hq with hpo | hlatch
      · rcases List.mem_ofFn.mp hpo with ⟨j, rfl⟩
        have hj0 : j.val < g0.outs.size := by rw [hwf0.outs_sz]; exact j.isLt
        have hj1 : j.val < g1.outs.size := by rw [hwf1.outs_sz, ← hO]; exact j.isLt
        rw [array_getD_eq g0.outs 0 hj0, array_getD_eq g1.outs 0 hj1]
        exact ⟨hG _ (hwf0.outs_bd j.val hj0), hI_bd _ (hwf1.outs_bd j.val hj1)⟩
      · rcases List.mem_filterMap.mp hlatch with ⟨i, _, hi⟩
        have hi' : i.val < rm.entries.size := by rw [hrm.entries_sz]; exact i.isLt
        rw [array_getD_eq rm.entries .free hi'] at hi
        cases hbm : rm.entries[i.val] with
        | goldBit idx inv =>
          simp only [hbm] at hi
          simp only [Option.some.injEq] at hi
          subst hi
          have hidx := hrm.entries_bd i.val hi'
          rw [hbm] at hidx
          have hidx0 : idx < g0.latchNext.size := by rw [hwf0.latchNext_sz]; exact hidx
          have hi1 : i.val < g1.latchNext.size := by rw [hwf1.latchNext_sz]; exact i.isLt
          rw [array_getD_eq g0.latchNext 0 hidx0, array_getD_eq g1.latchNext 0 hi1]
          have hL := hG _ (hwf0.latchNext_bd idx hidx0)
          have hR := hI_bd _ (hwf1.latchNext_bd i.val hi1)
          refine ⟨?_, hR⟩
          cases inv
          · exact hL
          · simp only [↓reduceIte, u32_xor1_lsr1]; exact hL
        | constVal val =>
          simp only [hbm] at hi
          simp only [Option.some.injEq] at hi
          subst hi
          have hi1 : i.val < g1.latchNext.size := by rw [hwf1.latchNext_sz]; exact i.isLt
          rw [array_getD_eq g1.latchNext 0 hi1]
          refine ⟨?_, hI_bd _ (hwf1.latchNext_bd i.val hi1)⟩
          cases val <;> simp <;> omega
        | free => simp [hbm] at hi
  exact {
    orig_wf := hwfOrig
    orig_bd := by simp [hwf0.ands_sz, hwf1.ands_sz]; exact hMax
    outs_ne := hOutGe
    outs_le := hOutLe
    outs_bd := fun q hq => by
      have h := houts_bd q hq
      simpa [nPiM, nGatesM, hwf0.ands_sz, hwf1.ands_sz] using h
  }

/-- Environment for the step-miter `orig` AIG: embeds `(inp, sG, freeLatches(sI))`. -/
def encodeStepEnv {I0 L0 L1 : Nat} (rm : RMap) (inp : Bits I0) (sG : Bits L0) (sI : Bits L1)
    (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ I0 then inp ⟨n - 1, by omega⟩
  else if h2 : I0 + 1 ≤ n ∧ n ≤ I0 + L0 then sG ⟨n - (I0 + 1), by omega⟩
  else if h3 : I0 + L0 + 1 ≤ n ∧ n ≤ I0 + L0 + rm.nFree then
    let pos := freeLatchAtAux rm.entries.toList 0 (n - (I0 + L0 + 1))
    if hp : pos < L1 then sI ⟨pos, hp⟩ else false
  else false

private theorem countFree_shift (l : List RMapEntry) (a : Nat) :
    l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a =
      l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) 0 + a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases x <;> simp only [Nat.zero_add]
    · exact ih a
    · exact ih a
    · rw [ih (a + 1), ih 1]; omega

private theorem freeLatchAtAux_sound :
    ∀ (es : List RMapEntry) (base i : Nat) (hi : i < es.length),
      es[i] = .free →
      freeLatchAtAux es base
        ((es.take i).foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) 0) =
          base + i := by
  intro es
  induction es with
  | nil => intro _ _ hi; simp at hi
  | cons e es ih =>
    intro base i hi hfree
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfree
      subst hfree
      simp [freeLatchAtAux]
    | succ i' =>
      simp only [List.getElem_cons_succ, List.length_cons] at hi hfree ⊢
      cases e with
      | goldBit _ _ =>
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux]
        rw [ih (base + 1) i' (by omega) hfree]; omega
      | constVal _ =>
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux]
        rw [ih (base + 1) i' (by omega) hfree]; omega
      | free =>
        have hge : 0 < (es.take i').foldl
            (fun acc e => match e with | .free => acc + 1 | _ => acc) 1 :=
          Nat.lt_of_lt_of_le (by omega) (countFree_mono _ 1)
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux]
        have hne : ((es.take i').foldl
            (fun acc e => match e with | .free => acc + 1 | _ => acc) 1 == 0) = false :=
          beq_false_of_ne (by omega)
        simp only [Nat.zero_add, hne, Bool.false_eq_true, ↓reduceIte]
        rw [countFree_shift (es.take i') 1, Nat.add_sub_cancel, ih (base + 1) i' (by omega) hfree]
        omega

private theorem RMap.toRegCorr_bitMap_goldBit {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1) {idx : Nat} {inv : Bool}
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .goldBit idx inv) :
    ∃ hidx : idx < L0, (rm.toRegCorr L0 L1 hrm).bitMap i = .goldBit ⟨idx, hidx⟩ inv := by
  simp only [RMap.toRegCorr]
  have hidx : idx < L0 := by
    have hb := hrm.entries_bd i.val (by rw [hrm.entries_sz]; exact i.isLt)
    rw [hbm] at hb
    exact hb
  refine ⟨hidx, ?_⟩
  split
  · next idx' inv' hbm' =>
    rw [hbm'] at hbm
    injection hbm with h1 h2
    subst h1 h2
    rfl
  · next val hbm' => rw [hbm'] at hbm; cases hbm
  · next hbm' => rw [hbm'] at hbm; cases hbm

private theorem RMap.toRegCorr_bitMap_constVal {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1) {val : Bool}
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .constVal val) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .constVal val := by
  simp only [RMap.toRegCorr]
  split
  · next idx' inv' hbm' => rw [hbm'] at hbm; cases hbm
  · next val' hbm' => rw [hbm'] at hbm; injection hbm with h1; subst h1; rfl
  · next hbm' => rw [hbm'] at hbm; cases hbm

private theorem RMap.toRegCorr_bitMap_free {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1)
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .free) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .free := by
  simp only [RMap.toRegCorr]
  split
  · next idx' inv' hbm' => rw [hbm'] at hbm; cases hbm
  · next val' hbm' => rw [hbm'] at hbm; cases hbm
  · rfl

private theorem RMap.rel_entry {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    {sG : Bits L0} {sI : Bits L1} (hRel : (rm.toRegCorr L0 L1 hrm).Rel sG sI)
    {i : Nat} (hi : i < L1) :
    match rm.entries[i]'(by rw [hrm.entries_sz]; exact hi) with
    | .goldBit idx inv =>
      ∃ hidx : idx < L0, sI ⟨i, hi⟩ = (sG ⟨idx, hidx⟩ ^^ inv)
    | .constVal val => sI ⟨i, hi⟩ = val
    | .free => True := by
  have h := hRel.1 ⟨i, hi⟩
  cases hbm : rm.entries[i]'(by rw [hrm.entries_sz]; exact hi) with
  | goldBit idx inv =>
    obtain ⟨hidx, hbm'⟩ := RMap.toRegCorr_bitMap_goldBit hrm ⟨i, hi⟩ hbm
    rw [hbm'] at h
    exact ⟨hidx, h⟩
  | constVal val =>
    rw [RMap.toRegCorr_bitMap_constVal hrm ⟨i, hi⟩ hbm] at h
    exact h
  | free => trivial

private theorem evalNode_remapGold {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG) :
    ∀ n ≤ g0.M,
      (p.orig.evalNode (encodeStepEnv rm inp sG sI)
        (remapGoldNode g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts n >>> 1).toNat ^^
       ((remapGoldNode g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts n &&& 1) != 0)) =
        g0.toAig.evalNode (AigerSeq.aigEnv inp sG) n := by
  have hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  obtain ⟨_, _, _, hMax, _, rfl⟩ := buildStepMiterProb_elim hp
  have h32 : ∀ x : Nat, x ≤ g0.I + g0.L + rm.nFree + (g0.A + g1.A) → 2 * x < 2 ^ 32 := by
    intro x hx; unfold cecMaxNodes at hMax; omega
  let ρM := encodeStepEnv rm inp sG sI
  let ρ0 := AigerSeq.aigEnv inp sG
  let nPiM := g0.I + g0.L + rm.nFree
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [remapGoldNode, Aig.evalNode_zero]
    · have hn0b : (n == 0) = false := beq_false_of_ne hn0
      by_cases hnI : n ≤ g0.I
      · have h1I : 1 ≤ n ∧ n ≤ g0.I := ⟨by omega, hnI⟩
        have h0_atom : g0.toAig.evalNode ρ0 n = inp ⟨n - 1, by omega⟩ := by
          rw [Aig.evalNode_atom g0.toAig ρ0 (by omega) (by simp [AigerSeq.toAig]; omega)]
          simp [ρ0, AigerSeq.aigEnv, h1I]
        rw [h0_atom]
        simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI]
        cases hpi : piConstLookup rm.piConsts (n - 1) with
        | none =>
          have h2n := h32 n (by omega)
          rw [u32_ofNat_two_mul_lsr1 h2n, u32_ofNat_two_mul_and1 h2n]
          simp only [bne_self_eq_false]
          rw [Aig.evalNode_atom _ ρM (by omega) (by dsimp; omega)]
          simp [ρM, encodeStepEnv, h1I]
        | some b =>
          have hval := hAssG (n - 1, b) (piConstLookup_some_mem hpi) (by omega)
          cases b <;> simp [Aig.evalNode_zero, hval]
      · by_cases hnL : n ≤ g0.I + g0.L
        · have h1L : g0.I + 1 ≤ n ∧ n ≤ g0.I + g0.L := ⟨by omega, hnL⟩
          have h0_atom : g0.toAig.evalNode ρ0 n = sG ⟨n - (g0.I + 1), by omega⟩ := by
            rw [Aig.evalNode_atom g0.toAig ρ0 (by omega) (by simp [AigerSeq.toAig]; omega)]
            simp [ρ0, AigerSeq.aigEnv, show ¬ (1 ≤ n ∧ n ≤ g0.I) by omega, h1L]
          rw [h0_atom]
          have h2n := h32 n (by omega)
          simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hnL]
          rw [u32_ofNat_two_mul_lsr1 h2n, u32_ofNat_two_mul_and1 h2n]
          simp only [bne_self_eq_false]
          rw [Aig.evalNode_atom _ ρM (by omega) (by dsimp; omega)]
          simp [ρM, encodeStepEnv, show ¬ (1 ≤ n ∧ n ≤ g0.I) by omega, h1L]
        · let j := n - (g0.I + g0.L + 1)
          have hj_lt : j < g0.A := by unfold AigerSeq.M at hn; omega
          have hj_sz : j < g0.ands.size := by rw [hwf0.ands_sz]; exact hj_lt
          have h2m : 2 * (g0.I + g0.L + rm.nFree + 1 + (n - (g0.I + g0.L + 1))) < 2 ^ 32 :=
            h32 _ (by omega)
          simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hnL]
          rw [u32_ofNat_two_mul_lsr1 h2m, u32_ofNat_two_mul_and1 h2m]
          simp only [bne_self_eq_false]
          have hj_M : j < (Array.map (fun x =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts x.1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts x.2)) g0.ands ++
              Array.map (fun x =>
              (remapImplLit g0.I g0.L g0.A nPiM rm x.1,
               remapImplLit g0.I g0.L g0.A nPiM rm x.2)) g1.ands).size := by
            simp only [Array.size_append, Array.size_map, hwf0.ands_sz, hwf1.ands_sz]; omega
          rw [show n - (g0.I + g0.L + 1) = j from rfl, Aig.evalNode_gate hprob.orig_wf ρM hj_M]
          rw [Array.getElem_append_left (by rw [Array.size_map, hwf0.ands_sz]; exact hj_lt),
            Array.getElem_map]
          have hgate0 : g0.toAig.evalNode ρ0 n =
              (g0.toAig.evalLit ρ0 g0.ands[j].1 && g0.toAig.evalLit ρ0 g0.ands[j].2) := by
            rw [show n = g0.I + g0.L + 1 + j by omega]
            exact Aig.evalNode_gate (AigerSeq.toAig_wf hwf0) ρ0 hj_sz
          rw [hgate0]
          have hwf0j := hwf0.ands_wf j hj_sz
          have hl1 : (g0.ands[j].1 >>> 1).toNat < n := by omega
          have hl2 : (g0.ands[j].2 >>> 1).toNat < n := by omega
          have hlit : ∀ (l : UInt32), (l >>> 1).toNat < n →
              Aig.evalLit { A := nPiM, nodes :=
                (Array.map (fun (r1, r0) =>
                  (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
                   remapGoldLit g0.I g0.L nPiM rm.piConsts r0)) g0.ands ++
                 Array.map (fun (r1, r0) =>
                  (remapImplLit g0.I g0.L g0.A nPiM rm r1,
                   remapImplLit g0.I g0.L g0.A nPiM rm r0)) g1.ands) }
                ρM (remapGoldLit g0.I g0.L nPiM rm.piConsts l) =
                g0.toAig.evalLit ρ0 l := by
            intro l hl
            have heq := ih _ hl (by omega)
            unfold remapGoldLit Aig.evalLit
            rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc]
            exact congrArg (· ^^ ((l &&& 1) != 0)) heq
          rw [hlit _ hl1, hlit _ hl2]
          simp only [Bool.xor_false]

private theorem evalNode_remapImpl {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hI : g1.I = g0.I)
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    (hRel : (rm.toRegCorr g0.L g1.L hrm).Rel sG sI) :
    ∀ n ≤ g1.M,
      (p.orig.evalNode (encodeStepEnv rm inp sG sI)
        (remapImplNode g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm n >>> 1).toNat ^^
       ((remapImplNode g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm n &&& 1) != 0)) =
        g1.toAig.evalNode (AigerSeq.aigEnv (Bits.cast hI.symm inp) sI) n := by
  have hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  obtain ⟨_, _, _, hMax, _, rfl⟩ := buildStepMiterProb_elim hp
  have h32 : ∀ x : Nat, x ≤ g0.I + g0.L + rm.nFree + (g0.A + g1.A) → 2 * x < 2 ^ 32 := by
    intro x hx; unfold cecMaxNodes at hMax; omega
  let ρM := encodeStepEnv rm inp sG sI
  let inpI := Bits.cast hI.symm inp
  let ρ1 := AigerSeq.aigEnv inpI sI
  let nPiM := g0.I + g0.L + rm.nFree
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [remapImplNode, Aig.evalNode_zero]
    · have hn0b : (n == 0) = false := beq_false_of_ne hn0
      by_cases hnI : n ≤ g0.I
      · have h1I : 1 ≤ n ∧ n ≤ g1.I := ⟨by omega, by omega⟩
        have h1I0 : 1 ≤ n ∧ n ≤ g0.I := ⟨by omega, hnI⟩
        have h1_atom : g1.toAig.evalNode ρ1 n = inp ⟨n - 1, by omega⟩ := by
          rw [Aig.evalNode_atom g1.toAig ρ1 (by omega) (by simp [AigerSeq.toAig]; omega)]
          simp [ρ1, AigerSeq.aigEnv, h1I, inpI, Bits.cast]
        rw [h1_atom]
        simp only [remapImplNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI]
        cases hpi : piConstLookup rm.piConsts (n - 1) with
        | none =>
          have h2n := h32 n (by omega)
          rw [u32_ofNat_two_mul_lsr1 h2n, u32_ofNat_two_mul_and1 h2n]
          simp only [bne_self_eq_false]
          rw [Aig.evalNode_atom _ ρM (by omega) (by dsimp; omega)]
          simp [ρM, encodeStepEnv, h1I0]
        | some b =>
          have hval := hAssG (n - 1, b) (piConstLookup_some_mem hpi) (by omega)
          cases b <;> simp [Aig.evalNode_zero, hval]
      · by_cases hnL : n ≤ g0.I + g1.L
        · have h1L : g1.I + 1 ≤ n ∧ n ≤ g1.I + g1.L := ⟨by omega, by omega⟩
          have h1_atom : g1.toAig.evalNode ρ1 n = sI ⟨n - (g1.I + 1), by omega⟩ := by
            rw [Aig.evalNode_atom g1.toAig ρ1 (by omega) (by simp [AigerSeq.toAig]; omega)]
            simp [ρ1, AigerSeq.aigEnv, show ¬ (1 ≤ n ∧ n ≤ g1.I) by omega, h1L]
          rw [h1_atom]
          let i := n - (g0.I + 1)
          have hi : i < g1.L := by omega
          have hri : i < rm.entries.size := by rw [hrm.entries_sz]; exact hi
          have hrel_i := RMap.rel_entry hrm hRel hi
          simp only [remapImplNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI,
            hrm.entries_sz, hnL]
          rw [array_getD_eq rm.entries .free (by dsimp only [i] at hri; exact hri)]
          cases hbm : rm.entries[n - (g0.I + 1)] with
          | goldBit idx inv =>
            have hbm' : rm.entries[i] = .goldBit idx inv := hbm
            simp only [hbm'] at hrel_i
            rcases hrel_i with ⟨hidx, hrel_eq⟩
            have h2m := h32 (g0.I + 1 + idx) (by omega)
            have hxor0 : ∀ x : UInt32, x ^^^ 0 = x := fun x =>
              UInt32.eq_of_toBitVec_eq (@BitVec.xor_zero 32 x.toBitVec)
            have hlsr : ((UInt32.ofNat (2 * (g0.I + 1 + idx)) ^^^
                (if inv then 1 else 0)) >>> 1).toNat = g0.I + 1 + idx := by
              cases inv
              · simp only [Bool.false_eq_true, ↓reduceIte, hxor0, u32_ofNat_two_mul_lsr1 h2m]
              · simp only [↓reduceIte]; rw [u32_xor1_lsr1, u32_ofNat_two_mul_lsr1 h2m]
            have hand1 : (((UInt32.ofNat (2 * (g0.I + 1 + idx)) ^^^
                (if inv then 1 else 0)) &&& 1) != 0) = inv := by
              cases inv
              · simp only [Bool.false_eq_true, ↓reduceIte, hxor0, u32_ofNat_two_mul_and1 h2m]; rfl
              · simp only [↓reduceIte]; rw [u32_xor1_and1, u32_ofNat_two_mul_and1 h2m]; rfl
            rw [hlsr, hand1, Aig.evalNode_atom _ ρM (by omega) (by dsimp; omega)]
            have h10 : g0.I + 1 ≤ g0.I + 1 + idx ∧ g0.I + 1 + idx ≤ g0.I + g0.L :=
              ⟨by omega, by omega⟩
            have hfin : (⟨n - (g1.I + 1), by omega⟩ : Fin g1.L) = ⟨i, hi⟩ :=
              Fin.ext (by dsimp only [i]; omega)
            rw [hfin, hrel_eq]
            simp [ρM, encodeStepEnv, show ¬ (1 ≤ g0.I + 1 + idx ∧ g0.I + 1 + idx ≤ g0.I) by omega,
              h10, show g0.I + 1 + idx - (g0.I + 1) = idx from by omega]
          | constVal val =>
            have hbm' : rm.entries[i] = .constVal val := hbm
            simp only [hbm'] at hrel_i
            have hrel_eq : sI ⟨n - (g1.I + 1), by omega⟩ = val := by
              have hfin : (⟨n - (g1.I + 1), by omega⟩ : Fin g1.L) = ⟨i, hi⟩ :=
                Fin.ext (by dsimp only [i]; omega)
              rw [hfin]
              exact hrel_i
            cases val <;> simp [Aig.evalNode_zero, hrel_eq]
          | free =>
            have hbm' : rm.entries[i] = .free := hbm
            have hcf := countFreeBefore_lt hri hbm'
            have hnf : countFreeBefore rm.entries rm.entries.size = rm.nFree := rfl
            rw [hnf] at hcf
            dsimp only [i] at hcf
            have h2m :
                2 * (g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1))) < 2 ^ 32 :=
              h32 _ (by omega)
            rw [u32_ofNat_two_mul_lsr1 h2m, u32_ofNat_two_mul_and1 h2m]
            simp only [bne_self_eq_false]
            rw [Aig.evalNode_atom _ ρM (by omega) (by dsimp; omega)]
            have h30 :
                g0.I + g0.L + 1 ≤
                  g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ∧
                g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ≤
                  g0.I + g0.L + rm.nFree :=
              ⟨by omega, by omega⟩
            have hfree_at := freeLatchAtAux_sound rm.entries.toList 0 i
              (by simpa using hri) (by simpa using hbm')
            have hfree_eq : freeLatchAtAux rm.entries.toList 0
                (countFreeBefore rm.entries (n - (g0.I + 1))) = i := by
              unfold countFreeBefore
              dsimp only [i] at hfree_at ⊢
              exact hfree_at.trans (Nat.zero_add _)
            have hfin : (⟨n - (g1.I + 1), by omega⟩ : Fin g1.L) = ⟨i, hi⟩ :=
              Fin.ext (by dsimp only [i]; omega)
            rw [hfin]
            simp [ρM, encodeStepEnv,
              show ¬ (1 ≤ g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ∧
                g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ≤ g0.I) by omega,
              show ¬ (g0.I + 1 ≤ g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ∧
                g0.I + g0.L + 1 + countFreeBefore rm.entries (n - (g0.I + 1)) ≤ g0.I + g0.L) by
                  omega,
              h30, hfree_eq, hi]
        · let j := n - (g1.I + g1.L + 1)
          have hj_lt : j < g1.A := by unfold AigerSeq.M at hn; omega
          have hj_sz : j < g1.ands.size := by rw [hwf1.ands_sz]; exact hj_lt
          have h2m : 2 * (g0.I + g0.L + rm.nFree + 1 + (g0.A + (n - (g0.I + g1.L + 1)))) < 2 ^ 32 :=
            h32 _ (by omega)
          simp only [remapImplNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI,
            hrm.entries_sz, hnL]
          rw [show (g0.I + g0.L + rm.nFree + 1 + g0.A + (n - (g0.I + g1.L + 1))) =
              g0.I + g0.L + rm.nFree + 1 + (g0.A + (n - (g0.I + g1.L + 1))) from by omega]
          rw [u32_ofNat_two_mul_lsr1 h2m, u32_ofNat_two_mul_and1 h2m]
          simp only [bne_self_eq_false]
          have hge0 : (Array.map (fun x =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts x.1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts x.2)) g0.ands).size ≤ g0.A + j := by
            simp only [Array.size_map, hwf0.ands_sz]; omega
          have hj_M : g0.A + j < (Array.map (fun x =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts x.1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts x.2)) g0.ands ++
              Array.map (fun x =>
              (remapImplLit g0.I g0.L g0.A nPiM rm x.1,
               remapImplLit g0.I g0.L g0.A nPiM rm x.2)) g1.ands).size := by
            simp only [Array.size_append, Array.size_map, hwf0.ands_sz, hwf1.ands_sz]; omega
          rw [show n - (g0.I + g1.L + 1) = j from by omega, Aig.evalNode_gate hprob.orig_wf ρM hj_M]
          rw [Array.getElem_append_right hge0]
          have hsub : g0.A + j - (Array.map (fun (r1, r0) =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts r0)) g0.ands).size = j := by
            rw [Array.size_map, hwf0.ands_sz]; omega
          simp only [hsub, Array.getElem_map]
          have hgate1 : g1.toAig.evalNode ρ1 n =
              (g1.toAig.evalLit ρ1 g1.ands[j].1 && g1.toAig.evalLit ρ1 g1.ands[j].2) := by
            rw [show n = g1.I + g1.L + 1 + j by omega]
            exact Aig.evalNode_gate (AigerSeq.toAig_wf hwf1) ρ1 hj_sz
          rw [hgate1]
          have hwf1j := hwf1.ands_wf j hj_sz
          have hl1 : (g1.ands[j].1 >>> 1).toNat < n := by omega
          have hl2 : (g1.ands[j].2 >>> 1).toNat < n := by omega
          have hlit : ∀ (l : UInt32), (l >>> 1).toNat < n →
              Aig.evalLit { A := nPiM, nodes :=
                (Array.map (fun (r1, r0) =>
                  (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
                   remapGoldLit g0.I g0.L nPiM rm.piConsts r0)) g0.ands ++
                 Array.map (fun (r1, r0) =>
                  (remapImplLit g0.I g0.L g0.A nPiM rm r1,
                   remapImplLit g0.I g0.L g0.A nPiM rm r0)) g1.ands) }
                ρM (remapImplLit g0.I g0.L g0.A nPiM rm l) =
                g1.toAig.evalLit ρ1 l := by
            intro l hl
            have heq := ih _ hl (by omega)
            unfold remapImplLit Aig.evalLit
            rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc]
            exact congrArg (· ^^ ((l &&& 1) != 0)) heq
          rw [hlit _ hl1, hlit _ hl2]
          simp only [Bool.xor_false]

theorem evalLit_remapGold {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    {l : UInt32} (hl : (l >>> 1).toNat ≤ g0.M) :
    p.orig.evalLit (encodeStepEnv rm inp sG sI)
        (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts l) =
      g0.evalLit inp sG l := by
  have hev := evalNode_remapGold hwf0 hwf1 hrm hp hAssG (sI := sI) _ hl
  unfold remapGoldLit AigerSeq.evalLit Aig.evalLit
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1]
  rw [← Bool.xor_assoc, hev]

theorem evalLit_remapImpl {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hI : g1.I = g0.I)
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    (hRel : (rm.toRegCorr g0.L g1.L hrm).Rel sG sI)
    {l : UInt32} (hl : (l >>> 1).toNat ≤ g1.M) :
    p.orig.evalLit (encodeStepEnv rm inp sG sI)
        (remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm l) =
      g1.evalLit (Bits.cast hI.symm inp) sI l := by
  have hev := evalNode_remapImpl hwf0 hwf1 hrm hp hI hAssG hRel _ hl
  unfold remapImplLit AigerSeq.evalLit Aig.evalLit
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1]
  rw [← Bool.xor_assoc, hev]

private theorem mem_buildStepMiterOuts_of_latch {g0 g1 : AigerSeq} {rm : RMap}
    (q : UInt32 × UInt32) (hq : q ∈ (List.finRange g1.L).filterMap fun i =>
      match rm.entries.getD i.val .free with
      | .goldBit idx inv =>
        let gLit := remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts
          (g0.latchNext.getD idx 0)
        some (if inv then gLit ^^^ 1 else gLit,
          remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.latchNext.getD i.val 0))
      | .constVal val =>
        some (if val then (1 : UInt32) else 0,
          remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.latchNext.getD i.val 0))
      | .free => none) :
    q ∈ buildStepMiterOuts g0 g1 rm := by
  unfold buildStepMiterOuts
  dsimp only
  split
  · next hemp =>
    simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hemp
    rw [hemp.2] at hq
    simp at hq
  · exact List.mem_append_right _ hq

theorem buildStepMiterProb_out_mem {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) (hOut : g1.O = g0.O) (j : Fin g0.O) :
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
       (g1.outs.getD (j.cast hOut.symm).val 0)) ∈ p.outs := by
  obtain ⟨_, _, _, _, _, rfl⟩ := buildStepMiterProb_elim hp
  change (_, _) ∈ buildStepMiterOuts g0 g1 rm
  unfold buildStepMiterOuts
  dsimp only
  have hpo : (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
      remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0)) ∈
      (List.ofFn fun j : Fin g0.O =>
        (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
         remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))) :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  split
  · next hemp =>
    simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hemp
    rw [hemp.1] at hpo
    simp at hpo
  · exact List.mem_append_left _ (by simpa using hpo)

/-- Construct the `AigStepMiter` witness from `buildStepMiterProb g0 g1 rm = some p`. -/
def buildStepMiterWitness {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O) :
    AigStepMiter (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm) (fun _ _ => True) p.toMiter :=
  let nPiM := g0.I + g0.L + rm.nFree
  let hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  {
    origWf := hprob.orig_wf
    guardLit := 1
    goldOutLits := fun j => remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0)
    implOutLits := fun j => remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0)
    goldNextLits := fun i => remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD i.val 0)
    implNextLits := fun i => remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0)
    invNextLit := 1
    encodeEnv := encodeStepEnv rm
    guard_ok := fun _ _ _ _ _ _ _ => Aig.evalLit_one _ _
    goldOut_ok := fun _ _ _ j hAG _ _ _ =>
      evalLit_remapGold hwf0 hwf1 hrm hp hAG (by
        have hj : j.val < g0.outs.size := by rw [hwf0.outs_sz]; exact j.isLt
        rw [array_getD_eq g0.outs 0 hj]
        have := hwf0.outs_bd j.val hj
        rw [u32_lsr1_toNat]; omega)
    implOut_ok := fun _ _ _ j hAG _ hR _ =>
      evalLit_remapImpl hwf0 hwf1 hrm hp hIn hAG hR (by
        have hj : j.val < g1.outs.size := by rw [hwf1.outs_sz]; exact j.isLt
        rw [array_getD_eq g1.outs 0 hj]
        have := hwf1.outs_bd j.val hj
        rw [u32_lsr1_toNat]; omega)
    goldNext_ok := fun _ _ _ i hAG _ _ _ =>
      evalLit_remapGold hwf0 hwf1 hrm hp hAG (by
        have hi : i.val < g0.latchNext.size := by rw [hwf0.latchNext_sz]; exact i.isLt
        rw [array_getD_eq g0.latchNext 0 hi]
        have := hwf0.latchNext_bd i.val hi
        rw [u32_lsr1_toNat]; omega)
    implNext_ok := fun _ _ _ i hAG _ hR _ =>
      evalLit_remapImpl hwf0 hwf1 hrm hp hIn hAG hR (by
        have hi : i.val < g1.latchNext.size := by rw [hwf1.latchNext_sz]; exact i.isLt
        rw [array_getD_eq g1.latchNext 0 hi]
        have := hwf1.latchNext_bd i.val hi
        rw [u32_lsr1_toNat]; omega)
    invNext_ok := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
    out_pairs := fun j => MiterChecksPair.direct (buildStepMiterProb_out_mem hp hOut j)
    reg_pairs := fun i => by
      have hi : i.val < rm.entries.size := by rw [hrm.entries_sz]; exact i.isLt
      cases hbm : rm.entries[i.val]'hi with
      | goldBit idx inv =>
        obtain ⟨hidx, hbm'⟩ := RMap.toRegCorr_bitMap_goldBit hrm i hbm
        rw [hbm']
        apply MiterChecksPair.direct
        obtain ⟨_, _, _, _, _, rfl⟩ := buildStepMiterProb_elim hp
        exact mem_buildStepMiterOuts_of_latch _ (List.mem_filterMap.mpr
          ⟨i, List.mem_finRange i, by rw [array_getD_eq rm.entries .free hi, hbm]⟩)
      | constVal val =>
        rw [RMap.toRegCorr_bitMap_constVal hrm i hbm]
        apply MiterChecksPair.direct
        obtain ⟨_, _, _, _, _, rfl⟩ := buildStepMiterProb_elim hp
        exact mem_buildStepMiterOuts_of_latch _ (List.mem_filterMap.mpr
          ⟨i, List.mem_finRange i, by rw [array_getD_eq rm.entries .free hi, hbm]⟩)
      | free =>
        rw [RMap.toRegCorr_bitMap_free hrm i hbm]
        trivial
    inv_pair := MiterChecksPair.refl rfl
  }

/-- Dimension equalities (`g0.I = g1.I ∧ g0.O = g1.O`) extracted from `buildStepMiterProb`. -/
theorem buildStepMiterProb_io {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) :
    g0.I = g1.I ∧ g0.O = g1.O :=
  let ⟨hI, hO, _⟩ := buildStepMiterProb_elim hp
  ⟨hI, hO⟩

/-- End-to-end pure theorem: `MiterEquiv p.toMiter` for `buildStepMiterProb g0 g1 rm = some p`
implies full cycle-for-cycle `TraceEquiv` on `(g0.toSeqCircuit rm.piConsts,
g1.toSeqCircuit rm.piConsts)`. -/
theorem aigPair_stepMiter_implies_traceEquiv {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (hm : MiterEquiv p.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  let hTe := @aig_stepMiter_implies_traceEquiv
    (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
    hIn hOut (rm.toRegCorr g0.L g1.L hrm) (fun _ _ => True) p.toMiter
    (buildStepMiterWitness hwf0 hwf1 hrm hp hIn hOut) hm
  fun sG0 sI0 hG hI hR => hTe sG0 sI0 hG hI ⟨hR, trivial⟩

/-- Combinational (`L = 0`) output agreement extracted from `TraceEquiv` when `rm.piConsts = []`. -/
theorem evalComb_eq_of_traceEquiv {g0 g1 : AigerSeq}
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L)
    (hL0 : g0.L = 0) (hL1 : g1.L = 0) (hPi : rm.piConsts = [])
    {hIn : g1.I = g0.I} {hOut : g1.O = g0.O}
    (hTe : TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  intro iv
  have hInitG : (g0.toSeqCircuit rm.piConsts).initOk (Bits.zero g0.L) := fun i =>
    absurd i.isLt (by omega)
  have hInitI : (g1.toSeqCircuit rm.piConsts).initOk (Bits.zero g1.L) := fun i =>
    absurd i.isLt (by omega)
  have hRel : (rm.toRegCorr g0.L g1.L hrm).Rel (Bits.zero g0.L) (Bits.zero g1.L) :=
    ⟨fun i => absurd i.isLt (by omega), trivial⟩
  have hAssG : ∀ t, (g0.toSeqCircuit rm.piConsts).assume (fun i => iv i.val)
      (stateAt (g0.toSeqCircuit rm.piConsts) (Bits.zero g0.L) (fun _ i => iv i.val) t) := by
    intro _ c hc _; simp [hPi] at hc
  have hAssI : ∀ t, (g1.toSeqCircuit rm.piConsts).assume
      (Bits.cast hIn.symm (fun i : Fin g0.I => iv i.val))
      (stateAt (g1.toSeqCircuit rm.piConsts) (Bits.zero g1.L)
        (fun _ => Bits.cast hIn.symm (fun i : Fin g0.I => iv i.val)) t) := by
    intro _ c hc _; simp [hPi] at hc
  have h0 := hTe (Bits.zero g0.L) (Bits.zero g1.L) hInitG hInitI hRel
    (fun _ i => iv i.val) hAssG hAssI 0
  simp only [runTrace] at h0
  apply List.ext_getElem (by simp [AigerSeq.evalComb, hOut])
  intro j hj0 hj1
  simp only [AigerSeq.evalComb, List.length_ofFn] at hj0 hj1
  simp only [AigerSeq.evalComb, List.getElem_ofFn]
  have hbit := congrFun h0 ⟨j, hj0⟩
  simp only [Bits.cast_apply, AigerSeq.toSeqCircuit] at hbit
  have hcast : Bits.cast hIn.symm (fun i : Fin g0.I => iv i.val) =
      (fun i : Fin g1.I => iv i.val) := by
    funext i; rfl
  rw [hcast] at hbit
  exact hbit.symm

/-- Combinational (`L = 0`) equivalence corollary: when `g0.L = 0`, `g1.L = 0`,
`rm.piConsts = []`, and `buildStepMiterProb g0 g1 rm = some p`, `MiterEquiv p.toMiter`
implies matching dimensions and identical combinational outputs on all input valuations. -/
theorem aigPair_comb_equiv {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hL0 : g0.L = 0) (hL1 : g1.L = 0) (hPi : rm.piConsts = [])
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (hm : MiterEquiv p.toMiter) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  let ⟨hI, hO⟩ := buildStepMiterProb_io hp
  ⟨hI, hO, evalComb_eq_of_traceEquiv hrm hL0 hL1 hPi
    (aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hI.symm hO.symm hm)⟩

/-! ## 3. Canonical `CEC2` Encoder/Parser Round-Trip -/

private theorem u32LE_length (n : Nat) : (u32LE n).length = 4 := rfl

private theorem u32sLE_length (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => simp [u32sLE]
  | cons x xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, u32LE_length, ih]
    simp; omega

private theorem rd32LE_u32LE_append (n : Nat) (hn : n < 2 ^ 32) (pfx sfx : List UInt8) :
    rd32LE (pfx ++ u32LE n ++ sfx) pfx.length = some (UInt32.ofNat n, pfx.length + 4) := by
  have hlen : pfx.length + 4 ≤ (pfx ++ u32LE n ++ sfx).length := by
    simp [u32LE_length]
  unfold rd32LE
  simp only [hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
  have hb0 : (pfx ++ u32LE n ++ sfx)[pfx.length] = UInt8.ofNat (n &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_length]),
      List.getElem_append_right (Nat.le_refl _)]
    simp [u32LE]
  have hb1 : (pfx ++ u32LE n ++ sfx)[pfx.length + 1] = UInt8.ofNat ((n >>> 8) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_length]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 1 by omega)]
    simp [u32LE]
  have hb2 : (pfx ++ u32LE n ++ sfx)[pfx.length + 2] = UInt8.ofNat ((n >>> 16) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_length]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 2 by omega)]
    simp [u32LE]
  have hb3 : (pfx ++ u32LE n ++ sfx)[pfx.length + 3] = UInt8.ofNat ((n >>> 24) &&& 0xFF) := by
    rw [List.getElem_append_left (by simp [u32LE_length]),
      List.getElem_append_right (show pfx.length ≤ pfx.length + 3 by omega)]
    simp [u32LE]
  rw [hb0, hb1, hb2, hb3]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((UInt8.ofNat (n &&& 0xFF)).toUInt32.toBitVec |||
    ((UInt8.ofNat ((n >>> 8) &&& 0xFF)).toUInt32.toBitVec <<< 8) |||
    ((UInt8.ofNat ((n >>> 16) &&& 0xFF)).toUInt32.toBitVec <<< 16) |||
    ((UInt8.ofNat ((n >>> 24) &&& 0xFF)).toUInt32.toBitVec <<< 24)).getLsbD i =
    (UInt32.ofNat n).toBitVec.getLsbD i
  have ht : ∀ (m k : Nat),
      ((UInt8.ofNat m).toUInt32.toBitVec).getLsbD k =
        if k < 8 then Nat.testBit (m % 256) k else false := by
    intro m k
    have hbv : (UInt8.ofNat m).toUInt32.toNat = m % 256 := by
      simp [UInt8.toUInt32]
    change Nat.testBit (UInt8.ofNat m).toUInt32.toNat k = _
    rw [hbv]
    by_cases hk8 : k < 8
    · simp [hk8]
    · simp only [hk8, ↓reduceIte]
      have hpow256 : 256 ≤ 2 ^ k := by
        simpa [show (256 : Nat) = 2 ^ 8 from by decide] using
          Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hk8)
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpow256)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, ht]
  have hn' : (UInt32.ofNat n).toBitVec.getLsbD i = Nat.testBit n i := by
    change Nat.testBit (n % 2 ^ 32) i = _
    rw [Nat.mod_eq_of_lt hn]
  rw [hn']
  have hbyte : ∀ (s k : Nat), k < 8 →
      Nat.testBit (((n >>> s) &&& 0xFF) % 256) k = Nat.testBit n (s + k) := by
    intro s k hk
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      Nat.testBit_shiftRight]
  have hi_cases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hi_cases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb0' := hbyte 0 i h
    simp only [Nat.shiftRight_zero, Nat.zero_add] at hb0'
    simp only [hi, h, show i < 16 by omega, show i < 24 by omega, decide_true, ↓reduceIte,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, hb0']
  · have hb0' := hbyte 8 (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, decide_true, decide_false, ↓reduceIte, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.or_false, hb0']
  · have hb0' := hbyte 16 (i - 16) (by omega)
    rw [show 16 + (i - 16) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
      show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, decide_true, decide_false,
      ↓reduceIte, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and,
      Bool.false_or, Bool.or_false, hb0']
  · have hb0' := hbyte 24 (i - 24) (by omega)
    rw [show 24 + (i - 24) = i by omega] at hb0'
    simp only [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
      show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega,
      decide_true, decide_false, ↓reduceIte, Bool.not_false, Bool.true_and,
      Bool.false_or, hb0']

private theorem rd32List_u32sLE_append (xs : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ 32)
    (pfx sfx : List UInt8) (acc : Array UInt32) :
    rd32List (pfx ++ u32sLE xs ++ sfx) xs.length pfx.length acc =
      some (acc ++ xs.toArray.map UInt32.ofNat, pfx.length + 4 * xs.length) := by
  induction xs generalizing pfx acc with
  | nil => simp [rd32List, u32sLE]
  | cons x xs ih =>
    have hx : x < 2 ^ 32 := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y < 2 ^ 32 := fun y hy => hxs y (by simp [hy])
    have heq : pfx ++ u32sLE (x :: xs) ++ sfx = pfx ++ u32LE x ++ (u32sLE xs ++ sfx) := by
      simp [u32sLE, List.flatMap_cons, List.append_assoc]
    have heq2 : pfx ++ u32LE x ++ (u32sLE xs ++ sfx) =
        (pfx ++ u32LE x) ++ u32sLE xs ++ sfx := by
      simp [List.append_assoc]
    rw [heq, List.length_cons]
    unfold rd32List
    rw [rd32LE_u32LE_append x hx pfx (u32sLE xs ++ sfx)]
    dsimp only
    have hlen : (pfx ++ u32LE x).length = pfx.length + 4 := by simp [u32LE_length]
    rw [heq2, ← hlen, ih hxs' (pfx ++ u32LE x) (acc.push (UInt32.ofNat x))]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by rw [hlen]; omega⟩
    apply Array.toList_inj.mp
    simp [Array.toList_append]

private theorem parseGates_u32sLE_append (nPi total idx : Nat) (gs : List (UInt32 × UInt32))
    (hidx : idx + gs.length = total)
    (hgs : ∀ k (hk : k < gs.length),
      (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧
      (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k))
    (pfx sfx : List UInt8) (acc : Array (UInt32 × UInt32)) :
    parseGates (pfx ++ u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx)
      nPi total pfx.length idx acc =
      some (acc ++ gs.toArray, pfx.length + 8 * gs.length) := by
  induction gs generalizing idx pfx acc with
  | nil =>
    simp at hidx
    have hge : ¬ idx < total := by omega
    simp [parseGates, hge, u32sLE]
  | cons g gs ih =>
    have hlt : idx < total := by simp at hidx; omega
    unfold parseGates
    simp only [hlt, ↓reduceIte]
    have heq1 : pfx ++ u32sLE ((g :: gs).flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx =
        pfx ++ u32LE g.1.toNat ++ (u32LE g.2.toNat ++
          u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx) := by
      simp [u32sLE, List.flatMap_cons, List.append_assoc]
    rw [heq1, rd32LE_u32LE_append g.1.toNat g.1.toNat_lt]
    dsimp only
    have hl1 : (pfx ++ u32LE g.1.toNat).length = pfx.length + 4 := by simp [u32LE_length]
    have hrd2 : rd32LE (pfx ++ u32LE g.1.toNat ++ (u32LE g.2.toNat ++
        u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx)) (pfx.length + 4) =
        some (g.2, pfx.length + 8) := by
      have h := rd32LE_u32LE_append g.2.toNat g.2.toNat_lt (pfx ++ u32LE g.1.toNat)
        (u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx)
      rw [hl1, List.append_assoc, List.append_assoc, UInt32.ofNat_toNat] at h
      simpa [← List.append_assoc] using h
    rw [hrd2]
    dsimp only
    rw [UInt32.ofNat_toNat]
    have h0 := hgs 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hcond : ((g.1 >>> 1).toNat < nPi + 1 + idx &&
        (g.2 >>> 1).toNat < nPi + 1 + idx) = true := by
      rw [Bool.and_eq_true]; exact ⟨decide_eq_true h0.1, decide_eq_true h0.2⟩
    simp only [hcond, ↓reduceIte]
    have hl2 : (pfx ++ u32LE g.1.toNat ++ u32LE g.2.toNat).length = pfx.length + 8 := by
      simp [u32LE_length]
    have hrec : pfx ++ u32LE g.1.toNat ++ (u32LE g.2.toNat ++
        u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx) =
        (pfx ++ u32LE g.1.toNat ++ u32LE g.2.toNat) ++
          u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx := by
      simp [List.append_assoc]
    rw [hrec, ← hl2]
    have ih' := ih (idx + 1) (by simp at hidx; omega)
      (fun k hk => by
        have hk' := hgs (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hk'
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk')
      (pfx ++ u32LE g.1.toNat ++ u32LE g.2.toNat) (acc.push g)
    rw [ih']
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by rw [hl2]; simp; omega⟩
    apply Array.toList_inj.mp
    simp [Array.toList_append]

private theorem parseOutPairs_u32sLE_append (origLen : Nat) (outs : List (UInt32 × UInt32))
    (houts : ∀ q ∈ outs, (q.1 >>> 1).toNat < origLen ∧ (q.2 >>> 1).toNat < origLen)
    (pfx sfx : List UInt8) (acc : List (UInt32 × UInt32)) :
    parseOutPairs (pfx ++ u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx)
      origLen outs.length pfx.length acc =
      some (acc.reverse ++ outs, pfx.length + 8 * outs.length) := by
  induction outs generalizing pfx acc with
  | nil => simp [parseOutPairs, u32sLE]
  | cons q outs ih =>
    rw [List.length_cons]
    unfold parseOutPairs
    have heq1 : pfx ++ u32sLE ((q :: outs).flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx =
        pfx ++ u32LE q.1.toNat ++ (u32LE q.2.toNat ++
          u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx) := by
      simp [u32sLE, List.flatMap_cons, List.append_assoc]
    rw [heq1, rd32LE_u32LE_append q.1.toNat q.1.toNat_lt]
    dsimp only
    have hl1 : (pfx ++ u32LE q.1.toNat).length = pfx.length + 4 := by simp [u32LE_length]
    have hrd2 : rd32LE (pfx ++ u32LE q.1.toNat ++ (u32LE q.2.toNat ++
        u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx)) (pfx.length + 4) =
        some (q.2, pfx.length + 8) := by
      have h := rd32LE_u32LE_append q.2.toNat q.2.toNat_lt (pfx ++ u32LE q.1.toNat)
        (u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx)
      rw [hl1, List.append_assoc, List.append_assoc, UInt32.ofNat_toNat] at h
      simpa [← List.append_assoc] using h
    rw [hrd2]
    dsimp only
    rw [UInt32.ofNat_toNat]
    have hq := houts q (by simp)
    have hcond : ((q.1 >>> 1).toNat < origLen && (q.2 >>> 1).toNat < origLen) = true := by
      rw [Bool.and_eq_true]; exact ⟨decide_eq_true hq.1, decide_eq_true hq.2⟩
    simp only [hcond, ↓reduceIte]
    have hl2 : (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat).length = pfx.length + 8 := by
      simp [u32LE_length]
    have hrec : pfx ++ u32LE q.1.toNat ++ (u32LE q.2.toNat ++
        u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx) =
        (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat) ++
          u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx := by
      simp [List.append_assoc]
    rw [hrec, ← hl2]
    have ih' := ih (fun r hr => houts r (by simp [hr]))
      (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat) (q :: acc)
    rw [ih']
    simp [List.reverse_cons, List.append_assoc, u32LE_length]
    omega

/-- Canonical `CEC2` round-trip: parsing `encodeCecProbOf p` recovers `p` for every `ProbWf p`. -/
theorem parseCecProb_encodeCecProbOf {p : CecProb} (hp : ProbWf p) :
    parseCecProb (encodeCecProbOf p) = some p := by
  unfold parseCecProb encodeCecProbOf encodeCecProb
  have hbd : p.orig.A + 1 + p.orig.nodes.size < cecMaxNodes := hp.orig_bd
  have hne : 1 ≤ p.outs.length := hp.outs_ne
  have hle : p.outs.length ≤ cecMaxOut := hp.outs_le
  have h32 : ∀ x ∈ [cec2Magic.toNat, cec2Version.toNat, p.orig.A, p.orig.nodes.size, p.outs.length],
      x < 2 ^ 32 := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    unfold cecMaxNodes at hbd
    unfold cecMaxOut at hle
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact cec2Magic.toNat_lt
    · exact cec2Version.toNat_lt
    · omega
    · omega
    · omega
  simp only [List.length_map, Array.length_toList]
  let hdrWords := [cec2Magic.toNat, cec2Version.toNat, p.orig.A, p.orig.nodes.size, p.outs.length]
  let gateBytes := u32sLE ((p.orig.nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
    fun g => [g.1, g.2])
  let outBytes := u32sLE ((p.outs.map fun q => (q.1.toNat, q.2.toNat)).flatMap
    fun q => [q.1, q.2])
  have hhdr_len : hdrWords.length = 5 := rfl
  have hrd := rd32List_u32sLE_append hdrWords h32 [] (gateBytes ++ outBytes) #[]
  simp only [List.length_nil, List.nil_append, Array.empty_append, hhdr_len] at hrd
  change rd32List (u32sLE hdrWords ++ (gateBytes ++ outBytes)) 5 0 #[] = _ at hrd
  rw [List.append_assoc]
  rw [hrd]
  have hA32 : p.orig.A < 2 ^ 32 := h32 p.orig.A (by simp)
  have hN32 : p.orig.nodes.size < 2 ^ 32 := h32 p.orig.nodes.size (by simp)
  have hO32 : p.outs.length < 2 ^ 32 := h32 p.outs.length (by simp)
  have hget0 : (hdrWords.toArray.map UInt32.ofNat).getD 0 0 = cec2Magic := by
    simp [hdrWords, Array.getD, UInt32.ofNat_toNat]
  have hget1 : (hdrWords.toArray.map UInt32.ofNat).getD 1 0 = cec2Version := by
    simp [hdrWords, Array.getD, UInt32.ofNat_toNat]
  have hget2 : (hdrWords.toArray.map UInt32.ofNat).getD 2 0 = UInt32.ofNat p.orig.A := by
    simp [hdrWords, Array.getD]
  have hget3 : (hdrWords.toArray.map UInt32.ofNat).getD 3 0 = UInt32.ofNat p.orig.nodes.size := by
    simp [hdrWords, Array.getD]
  have hget4 : (hdrWords.toArray.map UInt32.ofNat).getD 4 0 = UInt32.ofNat p.outs.length := by
    simp [hdrWords, Array.getD]
  simp only [hget0, hget1, hget2, hget3, hget4, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt hA32, Nat.mod_eq_of_lt hN32, Nat.mod_eq_of_lt hO32,
    beq_self_eq_true, decide_eq_true hbd, decide_eq_true hne, decide_eq_true hle,
    Bool.and_self, ↓reduceIte]
  rw [show (0 + 4 * 5 : Nat) = (u32sLE hdrWords).length from by simp [u32sLE_length, hhdr_len]]
  have hgate_map : ((p.orig.nodes.toList.map fun g => (g.1.toNat, g.2.toNat)).flatMap
      fun g => [g.1, g.2]) = (p.orig.nodes.toList.flatMap fun g => [g.1.toNat, g.2.toNat]) := by
    induction p.orig.nodes.toList with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hout_map : ((p.outs.map fun q => (q.1.toNat, q.2.toNat)).flatMap
      fun q => [q.1, q.2]) = (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    induction p.outs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hpfx_len : (u32sLE hdrWords).length = 20 := by simp [u32sLE_length, hhdr_len]
  have hgates := parseGates_u32sLE_append p.orig.A p.orig.nodes.size 0 p.orig.nodes.toList
    (by simp)
    (fun k hk => by
      have hk' : k < p.orig.nodes.size := by simpa using hk
      simpa using hp.orig_wf k hk')
    (u32sLE hdrWords) outBytes #[]
  dsimp only [hdrWords, gateBytes, outBytes] at hrd hgates ⊢
  rw [hgate_map, hout_map]
  rw [hout_map] at hgates
  rw [← List.append_assoc]
  rw [hgates]
  have hlen_pair : ∀ ps : List (UInt32 × UInt32),
      (u32sLE (ps.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * ps.length := by
    intro ps
    rw [u32sLE_length]
    have hfm : (ps.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * ps.length := by
      induction ps with
      | nil => simp
      | cons q qs ih => simp [List.flatMap_cons, ih]; omega
    omega
  have hgpfx_len : (u32sLE hdrWords ++ gateBytes).length = 20 + 8 * p.orig.nodes.size := by
    rw [List.length_append, hpfx_len]
    have hg_len : gateBytes.length = 8 * p.orig.nodes.size := by
      dsimp only [gateBytes]
      rw [hgate_map]
      simpa using hlen_pair p.orig.nodes.toList
    omega
  have houts := parseOutPairs_u32sLE_append (p.orig.A + 1 + p.orig.nodes.size) p.outs
    hp.outs_bd (u32sLE hdrWords ++ gateBytes) [] []
  simp only [List.append_nil] at houts
  dsimp only [hdrWords, gateBytes, outBytes] at houts
  rw [hgate_map] at houts
  have hlen_all : (u32sLE hdrWords ++ gateBytes ++ outBytes).length =
      20 + 8 * p.orig.nodes.size + 8 * p.outs.length := by
    rw [List.length_append, hgpfx_len]
    have ho_len : outBytes.length = 8 * p.outs.length := by
      dsimp only [outBytes]
      rw [hout_map]
      exact hlen_pair p.outs
    omega
  rw [hpfx_len, show 20 + 8 * p.orig.nodes.toList.length = (u32sLE hdrWords ++ gateBytes).length by
    simpa using hgpfx_len.symm]
  dsimp only [hdrWords, gateBytes, outBytes] at houts ⊢
  rw [hgate_map]
  rw [houts]
  have hpos_end : (u32sLE hdrWords ++ gateBytes).length + 8 * p.outs.length =
      (u32sLE hdrWords ++ gateBytes ++ outBytes).length := by
    dsimp only [hdrWords, gateBytes, outBytes]
    rw [hgpfx_len, hlen_all]
  dsimp only [hdrWords, gateBytes, outBytes] at hpos_end ⊢
  rw [hgate_map, hout_map] at hpos_end
  rw [hpos_end]
  simp

end

end LeanQbe.T.Examples.Cec.Seq
