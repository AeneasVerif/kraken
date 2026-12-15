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
import LeanQbe.T.Examples.Cec.Seq.AigGrind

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
open LeanQbe.T.Examples.Cec.Seq.AigGrind

/-! ## 0. Compact Pure-Nat & Bit Helpers -/

private theorem two_mul_lt_u32 {x bound : Nat} (hx : x < bound) (hb : bound ≤ cecMaxNodes) :
    2 * x < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hx hb) (by decide : 0 < 2))
    (by decide : 2 * cecMaxNodes ≤ 2 ^ 32)
private theorem two_mul_le_lt_u32 {x n : Nat} (hx : x ≤ n) (hb : n < cecMaxNodes) :
    2 * x < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hx) (two_mul_lt_u32 hb (Nat.le_refl _))
private theorem pos_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : 0 < b :=
  Nat.lt_of_lt_of_le (Nat.succ_pos a) h
private theorem sub_add1_lt_of_le {n a b : Nat} (h1 : a + 1 ≤ n) (h2 : n ≤ a + b) :
    n - (a + 1) < b :=
  Nat.sub_lt_left_of_lt_add h1 (Nat.add_right_comm a b 1 ▸ Nat.lt_succ_of_le h2)
private theorem sub_one_lt_of_le {n a : Nat} (h1 : 1 ≤ n) (h2 : n ≤ a) : n - 1 < a :=
  Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm a 1 ▸ Nat.lt_succ_of_le h2)
private theorem add_succ_add_le {a b c : Nat} (h : b < c) : a + 1 + b ≤ a + c :=
  Nat.add_right_comm a 1 b ▸ Nat.add_le_add_left h a
private theorem lt_add_succ_le {x a b : Nat} (h : x < a + 1 + b) : x ≤ a + b := by
  rw [Nat.add_right_comm] at h; exact Nat.le_of_lt_succ h
private theorem gate_sub_lt {nd a b c : Nat} (hgt : a < nd) (hnd : nd ≤ a + b) :
    c + 1 + (nd - (a + 1)) < c + 1 + b := Nat.add_lt_add_left (sub_add1_lt_of_le hgt hnd) _
private theorem gate_sub_lt_offset {nd a c d idx : Nat}
    (hgt : a < nd) (hnd : nd ≤ a + (idx - d)) (hd : d ≤ idx) :
    c + 1 + d + (nd - (a + 1)) < c + 1 + idx := by
  have h1 : d + (nd - (a + 1)) < idx := by
    have := Nat.add_lt_add_left (sub_add1_lt_of_le hgt hnd) d; rwa [Nat.add_sub_of_le hd] at this
  rw [Nat.add_assoc]; exact Nat.add_lt_add_left h1 _
private theorem gate_sub_lt_total {nd a b c d : Nat} (hgt : a < nd) (hnd : nd ≤ a + b) :
    c + 1 + d + (nd - (a + 1)) < c + 1 + (d + b) := by
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (Nat.add_lt_add_left (sub_add1_lt_of_le hgt hnd) d) _
private theorem u32_ite_bool_lsr1_lt {b : Bool} {bound : Nat} (h : 0 < bound) :
    ((if b then (1 : UInt32) else 0) >>> 1).toNat < bound := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, u32_zero_lsr1, u32_one_lsr1] <;> exact h
private theorem eval_zero_lit (g : Aig) (ρ : Nat → Bool) :
    (g.evalNode ρ ((0 : UInt32) >>> 1).toNat ^^ (((0 : UInt32) &&& 1) != 0)) = false := by
  rw [u32_zero_lsr1, u32_zero_and1, UInt32.toNat_zero, Aig.evalNode_zero]; rfl
private theorem eval_one_lit (g : Aig) (ρ : Nat → Bool) :
    (g.evalNode ρ ((1 : UInt32) >>> 1).toNat ^^ (((1 : UInt32) &&& 1) != 0)) = true := by
  rw [u32_one_lsr1, u32_one_and1, UInt32.toNat_zero, Aig.evalNode_zero]; rfl
private theorem eval_const_bit (g : Aig) (ρ : Nat → Bool) (b : Bool) :
    (g.evalNode ρ ((if b then (1 : UInt32) else 0) >>> 1).toNat ^^
      (((if b then (1 : UInt32) else 0) &&& 1) != 0)) = b := by
  cases b; exact eval_zero_lit g ρ; exact eval_one_lit g ρ
private theorem u32_ofNat_two_mul_xor_ite_and1 {n : Nat} (h2 : 2 * n < 2 ^ 32) (inv : Bool) :
    (((UInt32.ofNat (2 * n) ^^^ (if inv then 1 else 0)) &&& 1) != 0) = inv := by
  cases inv
  · have hxz : UInt32.ofNat (2 * n) ^^^ 0 = UInt32.ofNat (2 * n) :=
      UInt32.eq_of_toBitVec_eq (@BitVec.xor_zero 32 _)
    simp only [Bool.false_eq_true, ↓reduceIte, hxz, AigGrind.u32_ofNat_two_mul_and1 n h2]; rfl
  · simp only [↓reduceIte, u32_xor1_and1, AigGrind.u32_ofNat_two_mul_and1 n h2]; rfl

@[expose] public section

/-! ## 1. Deterministic 1-Step Miter Builder & `CEC2` Encoding -/

/-- Count `.free` entries in `entries[0 .. stop - 1]`. -/
def countFreeBefore (entries : Array RMapEntry) (stop : Nat) : Nat :=
  (entries.toList.take stop).foldl
    (fun acc e => match e with | .free => acc + 1 | _ => acc) 0

/-- Total count of `.free` entries in `rm.entries`. -/
def RMap.nFree (rm : RMap) : Nat := countFreeBefore rm.entries rm.entries.size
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
  match piConsts.find? (fun c => c.1 == k) with | some c => some c.2 | none => none
/-- Remap a node index from `gold` (`0 .. M0`) into the step-miter's `orig` AIG. -/
def remapGoldNode (I0 L0 nPiM : Nat) (piConsts : List (Nat × Bool)) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ I0 then
    match piConstLookup piConsts (nd - 1) with
    | some true => 1 | some false => 0 | none => UInt32.ofNat (2 * nd)
  else if nd ≤ I0 + L0 then UInt32.ofNat (2 * nd)
  else UInt32.ofNat (2 * (nPiM + 1 + (nd - (I0 + L0 + 1))))
/-- Remap a `gold` literal into the step-miter's `orig` AIG. -/
def remapGoldLit (I0 L0 nPiM : Nat) (piConsts : List (Nat × Bool)) (l : UInt32) : UInt32 :=
  remapGoldNode I0 L0 nPiM piConsts (l >>> 1).toNat ^^^ (l &&& 1)
/-- Remap a node index from `impl` (`0 .. M1`) into the step-miter's `orig` AIG. -/
def remapImplNode (I0 L0 A0 nPiM : Nat) (rm : RMap) (nd : Nat) : UInt32 :=
  if nd == 0 then 0
  else if nd ≤ I0 then
    match piConstLookup rm.piConsts (nd - 1) with
    | some true => 1 | some false => 0 | none => UInt32.ofNat (2 * nd)
  else if nd ≤ I0 + rm.entries.size then
    let i := nd - (I0 + 1)
    match rm.entries.getD i .free with
    | .goldBit idx inv => UInt32.ofNat (2 * (I0 + 1 + idx)) ^^^ (if inv then 1 else 0)
    | .constVal val => if val then 1 else 0
    | .free => UInt32.ofNat (2 * (I0 + L0 + 1 + countFreeBefore rm.entries i))
  else UInt32.ofNat (2 * (nPiM + 1 + A0 + (nd - (I0 + rm.entries.size + 1))))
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
      some (if inv then gLit ^^^ 1 else gLit,
            remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0))
    | .constVal val =>
      some (if val then (1 : UInt32) else 0,
            remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0))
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
      (remapGoldLit g0.I g0.L nPiM rm.piConsts r1, remapGoldLit g0.I g0.L nPiM rm.piConsts r0)
    let gates1 := g1.ands.map fun (r1, r0) =>
      (remapImplLit g0.I g0.L g0.A nPiM rm r1, remapImplLit g0.I g0.L g0.A nPiM rm r0)
    some { orig := { A := nPiM, nodes := gates0 ++ gates1 }, outs := buildStepMiterOuts g0 g1 rm }
  else none
/-- Encode a `CecProb` into its canonical `CEC2` wire bytes. -/
def encodeCecProbOf (p : CecProb) : List UInt8 :=
  encodeCecProb p.orig.A (p.orig.nodes.toList.map fun g => (g.1.toNat, g.2.toNat))
    (p.outs.map fun q => (q.1.toNat, q.2.toNat))

/-! ## 2. Step-Miter Soundness & `AigStepMiter` Construction -/

private theorem piConstLookup_some_mem {piConsts : List (Nat × Bool)} {k : Nat} {b : Bool}
    (h : piConstLookup piConsts k = some b) : (k, b) ∈ piConsts := by
  unfold piConstLookup at h
  rcases hf : piConsts.find? (fun c => c.1 == k) with _ | ⟨ck, cb⟩
  · rw [hf] at h; cases h
  · rw [hf] at h
    have hck : ck = k := beq_iff_eq.mp (List.find?_some (p := fun c : Nat × Bool => c.1 == k) hf)
    cases h; subst hck; exact List.mem_of_find?_eq_some hf

private theorem countFree_mono (l : List RMapEntry) (init : Nat) :
    init ≤ l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x <;> simp only [List.foldl_cons]
    · exact ih init
    · exact ih init
    · exact Nat.le_trans (Nat.le_succ init) (ih (init + 1))

private theorem countFreeBefore_lt {entries : Array RMapEntry} {i : Nat}
    (hi : i < entries.size) (hf : entries[i] = .free) :
    countFreeBefore entries i < countFreeBefore entries entries.size := by
  unfold countFreeBefore
  have hi' : i < entries.toList.length := Array.length_toList ▸ hi
  have hdrop : entries.toList =
      (entries.toList.take i ++ [entries.toList[i]]) ++ entries.toList.drop (i + 1) := by
    rw [← List.take_succ_eq_append_getElem hi']
    exact (List.take_append_drop (i + 1) entries.toList).symm
  rw [show entries.toList.take entries.size = entries.toList by
    rw [← Array.length_toList]; exact List.take_length]
  conv => rhs; rw [hdrop]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    show entries.toList[i] = .free from Array.getElem_toList (h := hi') ▸ hf]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (countFree_mono _ _)

private theorem remapGoldLit_bd {g0 : AigerSeq} (piConsts : List (Nat × Bool))
    {nPiM bound gBound : Nat} (hPi : g0.I + g0.L ≤ nPiM) (hBound : nPiM + 1 ≤ bound)
    (hGate : ∀ nd, g0.I + g0.L < nd → nd ≤ gBound →
      nPiM + 1 + (nd - (g0.I + g0.L + 1)) < bound)
    (hMax : bound ≤ cecMaxNodes) {l : UInt32} (hl : (l >>> 1).toNat ≤ gBound) :
    (remapGoldLit g0.I g0.L nPiM piConsts l >>> 1).toNat < bound := by
  have h0b := pos_of_succ_le hBound
  unfold remapGoldLit; rw [u32_xor_and1_lsr1]; unfold remapGoldNode; split
  · rw [u32_zero_lsr1]; exact h0b
  · split
    · next hI =>
      cases piConstLookup piConsts ((l >>> 1).toNat - 1) with
      | none =>
        have hlt : (l >>> 1).toNat < bound := Nat.lt_of_le_of_lt
          (Nat.le_trans hI (Nat.le_trans (Nat.le_add_right _ _) hPi))
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBound)
        rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt
      | some b => cases b; (rw [u32_zero_lsr1]; exact h0b); (rw [u32_one_lsr1]; exact h0b)
    · split
      · next hL =>
        have hlt : (l >>> 1).toNat < bound :=
          Nat.lt_of_le_of_lt (Nat.le_trans hL hPi) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBound)
        rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt
      · next hgt =>
        have hlt := hGate (l >>> 1).toNat (Nat.lt_of_not_ge hgt) hl
        rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt

private theorem remapImplLit_bd {g0 g1 : AigerSeq} (rm : RMap)
    (hrm : rm.Wf g0.I g0.L g1.L) (hI : g0.I = g1.I)
    {nPiM bound gBound : Nat} (hPi : nPiM = g0.I + g0.L + rm.nFree) (hBound : nPiM + 1 ≤ bound)
    (hGate : ∀ nd, g1.I + g1.L < nd → nd ≤ gBound →
      nPiM + 1 + g0.A + (nd - (g1.I + g1.L + 1)) < bound)
    (hMax : bound ≤ cecMaxNodes) {l : UInt32} (hl : (l >>> 1).toNat ≤ gBound) :
    (remapImplLit g0.I g0.L g0.A nPiM rm l >>> 1).toNat < bound := by
  have h0b := pos_of_succ_le hBound; have hPiLt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hBound
  unfold remapImplLit; rw [u32_xor_and1_lsr1]; unfold remapImplNode; split
  · rw [u32_zero_lsr1]; exact h0b
  · split
    · next hI0 =>
      cases piConstLookup rm.piConsts ((l >>> 1).toNat - 1) with
      | none =>
        have hlt : (l >>> 1).toNat < bound := Nat.lt_of_le_of_lt
          (Nat.le_trans hI0 (hPi ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          hPiLt
        rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt
      | some b => cases b; (rw [u32_zero_lsr1]; exact h0b); (rw [u32_one_lsr1]; exact h0b)
    · next hGtI =>
      rw [hrm.entries_sz]; dsimp only; split
      · next hLeL =>
        have hi : (l >>> 1).toNat - (g0.I + 1) < rm.entries.size :=
          hrm.entries_sz ▸ sub_add1_lt_of_le (Nat.lt_of_not_ge hGtI) hLeL
        rw [aig_array_getD_eq_getElem hi]
        cases hbm : rm.entries[(l >>> 1).toNat - (g0.I + 1)] with
        | goldBit idx inv =>
          have hidx := hrm.entries_bd _ hi; rw [hbm] at hidx
          have hlt : g0.I + 1 + idx < bound := Nat.lt_of_le_of_lt
            (Nat.le_trans (add_succ_add_le hidx) (hPi ▸ Nat.le_add_right _ _)) hPiLt
          rw [u32_xor_ite_lsr1, AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]
          exact hlt
        | constVal val => exact u32_ite_bool_lsr1_lt h0b
        | free =>
          have hcf := countFreeBefore_lt hi hbm
          have hlt : g0.I + g0.L + 1 + countFreeBefore rm.entries ((l >>> 1).toNat - (g0.I + 1)) <
              bound := Nat.lt_of_le_of_lt (hPi ▸ add_succ_add_le hcf) hPiLt
          rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt
      · next hGtL =>
        have hlt := hGate (l >>> 1).toNat (hI ▸ Nat.lt_of_not_ge hGtL) hl
        rw [← hI] at hlt
        rw [AigGrind.u32_ofNat_two_mul_lsr1 _ (two_mul_lt_u32 hlt hMax)]; exact hlt

private noncomputable abbrev miterGates0 (g0 : AigerSeq) (rm : RMap) : Array (UInt32 × UInt32) :=
  g0.ands.map fun (r1, r0) =>
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r1,
     remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts r0)
private noncomputable abbrev miterGates1 (g0 g1 : AigerSeq) (rm : RMap) : Array (UInt32 × UInt32) :=
  g1.ands.map fun (r1, r0) =>
    (remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r1,
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm r0)
private theorem buildStepMiterProb_elim {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ rm.entries.size = g1.L ∧
    g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes ∧
    (buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut ∧
    p = { orig := { A := g0.I + g0.L + rm.nFree,
                    nodes := miterGates0 g0 rm ++ miterGates1 g0 g1 rm },
          outs := buildStepMiterOuts g0 g1 rm } := by
  unfold buildStepMiterProb at hp; split at hp
  · next hok =>
    unfold buildStepMiterOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    simp only [Option.some.injEq] at hp
    exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2, hp.symm⟩
  · cases hp
private theorem buildStepMiterOuts_nonempty (g0 g1 : AigerSeq) (rm : RMap) :
    1 ≤ (buildStepMiterOuts g0 g1 rm).length := by
  unfold buildStepMiterOuts; dsimp only; split
  · exact Nat.le_refl 1
  · next hne => exact List.length_pos_iff.mpr (fun hnil => hne (hnil ▸ rfl))

private theorem buildStepMiterGates_wf {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) (hI : g0.I = g1.I)
    (hMax : g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) :
    ({ A := g0.I + g0.L + rm.nFree,
       nodes := miterGates0 g0 rm ++ miterGates1 g0 g1 rm } : Aig).Wf := by
  let nPiM := g0.I + g0.L + rm.nFree
  have hSz0 : (miterGates0 g0 rm).size = g0.A := by rw [Array.size_map, hwf0.ands_sz]
  intro idx hidx; dsimp only at hidx ⊢
  rw [Array.size_append, hSz0, Array.size_map, hwf1.ands_sz] at hidx
  have hIdxMax : nPiM + 1 + idx ≤ cecMaxNodes :=
    Nat.le_of_lt (Nat.lt_trans (Nat.add_lt_add_left hidx _) hMax)
  by_cases h0 : idx < g0.A
  · have hwf0j := hwf0.ands_wf idx (hwf0.ands_sz.symm ▸ h0)
    rw [Array.getElem_append_left (hSz0.symm ▸ h0), Array.getElem_map]
    have hgate (l : UInt32) (hl : (l >>> 1).toNat < g0.I + g0.L + 1 + idx) :=
      remapGoldLit_bd rm.piConsts (gBound := g0.I + g0.L + idx) (Nat.le_add_right _ _)
        (Nat.le_add_right _ _) (fun _ hgt hnd => gate_sub_lt hgt hnd) hIdxMax (lt_add_succ_le hl)
    exact ⟨hgate _ hwf0j.1, hgate _ hwf0j.2.1⟩
  · have hgeA : g0.A ≤ idx := Nat.le_of_not_lt h0
    have hwf1j := hwf1.ands_wf (idx - g0.A)
      (hwf1.ands_sz.symm ▸ Nat.sub_lt_left_of_lt_add hgeA hidx)
    rw [Array.getElem_append_right (hSz0.symm ▸ hgeA)]
    simp only [hSz0, Array.getElem_map]
    have hgate (l : UInt32) (hl : (l >>> 1).toNat < g1.I + g1.L + 1 + (idx - g0.A)) :=
      remapImplLit_bd rm hrm hI rfl (gBound := g1.I + g1.L + (idx - g0.A)) (Nat.le_add_right _ _)
        (fun _ hgt hnd => gate_sub_lt_offset hgt hnd hgeA) hIdxMax (lt_add_succ_le hl)
    exact ⟨hgate _ hwf1j.1, hgate _ hwf1j.2.1⟩

/-- Well-formedness of `buildStepMiterProb`: `p.orig.Wf`, `p.orig` within `cecMaxNodes`,
`1 ≤ p.outs.length ≤ cecMaxOut`, and all output literals within bounds. -/
theorem buildStepMiterProb_wf {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) : ProbWf p := by
  obtain ⟨hI, hO, _, hMax, hOutLe, rfl⟩ := buildStepMiterProb_elim hp
  let nPiM := g0.I + g0.L + rm.nFree; let nGatesM := g0.A + g1.A
  have hMaxLe := Nat.le_of_lt hMax; have h0b := pos_of_succ_le (Nat.le_add_right (nPiM + 1) nGatesM)
  have houts_bd (q : UInt32 × UInt32) (hq : q ∈ buildStepMiterOuts g0 g1 rm) :
      (q.1 >>> 1).toNat < nPiM + 1 + nGatesM ∧ (q.2 >>> 1).toNat < nPiM + 1 + nGatesM := by
    have hG (l : UInt32) (hl : l.toNat ≤ 2 * g0.M + 1) :=
      remapGoldLit_bd rm.piConsts (gBound := g0.M) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        (fun _ hgt hnd => Nat.lt_of_lt_of_le (gate_sub_lt hgt hnd)
          (Nat.add_le_add_left (Nat.le_add_right g0.A g1.A) _))
        hMaxLe (u32_lsr1_le_of_toNat_le hl)
    have hI_bd (l : UInt32) (hl : l.toNat ≤ 2 * g1.M + 1) :=
      remapImplLit_bd rm hrm hI rfl (gBound := g1.M) (Nat.le_add_right _ _)
        (fun _ hgt hnd => gate_sub_lt_total hgt hnd) hMaxLe (u32_lsr1_le_of_toNat_le hl)
    unfold buildStepMiterOuts at hq; dsimp only at hq; split at hq
    · simp only [List.mem_singleton] at hq; subst hq; rw [u32_zero_lsr1]; exact ⟨h0b, h0b⟩
    · rcases List.mem_append.mp hq with hpo | hlatch
      · rcases List.mem_ofFn.mp hpo with ⟨j, rfl⟩
        have hj0 : j.val < g0.outs.size := hwf0.outs_sz.symm ▸ j.isLt
        have hj1 : j.val < g1.outs.size := hwf1.outs_sz.symm ▸ hO ▸ j.isLt
        rw [aig_array_getD_eq_getElem hj0, aig_array_getD_eq_getElem hj1]
        exact ⟨hG _ (hwf0.outs_bd j.val hj0), hI_bd _ (hwf1.outs_bd j.val hj1)⟩
      · rcases List.mem_filterMap.mp hlatch with ⟨i, _, hi⟩
        have hi' : i.val < rm.entries.size := hrm.entries_sz.symm ▸ i.isLt
        have hi1 : i.val < g1.latchNext.size := hwf1.latchNext_sz.symm ▸ i.isLt
        rw [aig_array_getD_eq_getElem hi'] at hi
        cases hbm : rm.entries[i.val] <;> simp only [hbm, Option.some.injEq] at hi
        · next idx inv =>
          subst hi
          have hidx0 : idx < g0.latchNext.size := by
            have := hrm.entries_bd i.val hi'; rw [hbm] at this; exact hwf0.latchNext_sz.symm ▸ this
          rw [aig_array_getD_eq_getElem hidx0, aig_array_getD_eq_getElem hi1]
          refine ⟨?_, hI_bd _ (hwf1.latchNext_bd i.val hi1)⟩
          cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, u32_xor1_lsr1] <;>
            exact hG _ (hwf0.latchNext_bd idx hidx0)
        · next val =>
          subst hi; rw [aig_array_getD_eq_getElem hi1]
          exact ⟨u32_ite_bool_lsr1_lt h0b, hI_bd _ (hwf1.latchNext_bd i.val hi1)⟩
        · cases hi
  have hSz : (miterGates0 g0 rm ++ miterGates1 g0 g1 rm).size = nGatesM := by
    rw [Array.size_append, Array.size_map, Array.size_map, hwf0.ands_sz, hwf1.ands_sz]
  exact ⟨buildStepMiterGates_wf hwf0 hwf1 hrm hI hMax, by dsimp only; rw [hSz]; exact hMax,
    buildStepMiterOuts_nonempty g0 g1 rm, hOutLe,
    fun q hq => by dsimp only; rw [hSz]; exact houts_bd q hq⟩

/-- Environment for the step-miter `orig` AIG: embeds `(inp, sG, freeLatches(sI))`. -/
def encodeStepEnv {I0 L0 L1 : Nat} (rm : RMap) (inp : Bits I0) (sG : Bits L0) (sI : Bits L1)
    (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ I0 then
    inp ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm I0 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : I0 + 1 ≤ n ∧ n ≤ I0 + L0 then
    sG ⟨n - (I0 + 1),
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm I0 L0 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else if _ : I0 + L0 + 1 ≤ n ∧ n ≤ I0 + L0 + rm.nFree then
    let pos := freeLatchAtAux rm.entries.toList 0 (n - (I0 + L0 + 1))
    if hp : pos < L1 then sI ⟨pos, hp⟩ else false
  else false

private theorem encodeStepEnv_pi {I0 L0 L1 : Nat} (rm : RMap) (inp : Bits I0) (sG : Bits L0)
    (sI : Bits L1) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ I0) :
    encodeStepEnv rm inp sG sI n = inp ⟨n - 1, sub_one_lt_of_le h1 h2⟩ := by
  unfold encodeStepEnv; simp only [h1, h2, and_self, ↓reduceDIte]
private theorem encodeStepEnv_gold {I0 L0 L1 : Nat} (rm : RMap) (inp : Bits I0) (sG : Bits L0)
    (sI : Bits L1) {n : Nat} (h1 : I0 + 1 ≤ n) (h2 : n ≤ I0 + L0) :
    encodeStepEnv rm inp sG sI n = sG ⟨n - (I0 + 1), sub_add1_lt_of_le h1 h2⟩ := by
  have hni : ¬ (1 ≤ n ∧ n ≤ I0) := fun h => Nat.not_le_of_gt h1 h.2
  unfold encodeStepEnv; simp only [hni, h1, h2, and_self, ↓reduceDIte]
private theorem encodeStepEnv_free {I0 L0 L1 : Nat} (rm : RMap) (inp : Bits I0) (sG : Bits L0)
    (sI : Bits L1) {c i : Nat} (hc : c < rm.nFree)
    (hpos : freeLatchAtAux rm.entries.toList 0 c = i) (hi : i < L1) :
    encodeStepEnv rm inp sG sI (I0 + L0 + 1 + c) = sI ⟨i, hi⟩ := by
  have hn1 : ¬ (1 ≤ I0 + L0 + 1 + c ∧ I0 + L0 + 1 + c ≤ I0) := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right I0 L0)
      (Nat.lt_succ_self _)) (Nat.le_add_right _ c)) h.2
  have hn2 : ¬ (I0 + 1 ≤ I0 + L0 + 1 + c ∧ I0 + L0 + 1 + c ≤ I0 + L0) := fun h =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (I0 + L0)) (Nat.le_add_right _ c)) h.2
  have h3 : I0 + L0 + 1 ≤ I0 + L0 + 1 + c ∧ I0 + L0 + 1 + c ≤ I0 + L0 + rm.nFree :=
    ⟨Nat.le_add_right _ c, add_succ_add_le hc⟩
  unfold encodeStepEnv
  simp only [hn1, hn2, h3, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, hpos, hi]
private theorem aigEnv_pi {I L : Nat} (inp : Bits I) (s : Bits L) {n : Nat}
    (h1 : 1 ≤ n) (h2 : n ≤ I) :
    AigerSeq.aigEnv inp s n = inp ⟨n - 1, sub_one_lt_of_le h1 h2⟩ := by
  unfold AigerSeq.aigEnv; simp only [h1, h2, and_self, ↓reduceDIte]
private theorem aigEnv_latch {I L : Nat} (inp : Bits I) (s : Bits L) {n : Nat}
    (h1 : I + 1 ≤ n) (h2 : n ≤ I + L) :
    AigerSeq.aigEnv inp s n = s ⟨n - (I + 1), sub_add1_lt_of_le h1 h2⟩ := by
  have hni : ¬ (1 ≤ n ∧ n ≤ I) := fun h => Nat.not_le_of_gt h1 h.2
  unfold AigerSeq.aigEnv; simp only [hni, h1, h2, and_self, ↓reduceDIte]

private theorem countFree_shift (l : List RMapEntry) (a : Nat) :
    l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) a =
      l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) 0 + a := by
  induction l generalizing a with
  | nil => exact (Nat.zero_add a).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]; cases x
    · exact ih a
    · exact ih a
    · rw [Nat.zero_add, ih (a + 1), ih 1, Nat.add_assoc, Nat.add_comm 1 a]

private theorem freeLatchAtAux_sound :
    ∀ (es : List RMapEntry) (base i : Nat) (hi : i < es.length), es[i] = .free →
      freeLatchAtAux es base
        ((es.take i).foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) 0) =
          base + i := by
  intro es; induction es with
  | nil => intro _ _ hi; cases hi
  | cons e es ih =>
    intro base i hi hfree; cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfree; subst hfree; exact (Nat.add_zero base).symm
    | succ i' =>
      simp only [List.getElem_cons_succ, List.length_cons] at hi hfree ⊢
      have hi' := Nat.lt_of_succ_lt_succ hi
      cases e with
      | goldBit _ _ =>
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux]
        rw [ih (base + 1) i' hi' hfree, Nat.add_assoc, Nat.add_comm 1 i']
      | constVal _ =>
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux]
        rw [ih (base + 1) i' hi' hfree, Nat.add_assoc, Nat.add_comm 1 i']
      | free =>
        have hge := Nat.lt_of_lt_of_le Nat.zero_lt_one (countFree_mono (es.take i') 1)
        simp only [List.take_succ_cons, List.foldl_cons, freeLatchAtAux, Nat.zero_add,
          beq_false_of_ne (Nat.ne_of_gt hge), Bool.false_eq_true, ↓reduceIte]
        rw [countFree_shift (es.take i') 1, Nat.add_sub_cancel, ih (base + 1) i' hi' hfree,
          Nat.add_assoc, Nat.add_comm 1 i']

private theorem RMap.toRegCorr_bitMap_goldBit {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1) {idx : Nat} {inv : Bool}
    (hbm : rm.entries[i.val]'(hrm.entries_sz.symm ▸ i.isLt) = .goldBit idx inv) :
    ∃ hidx : idx < L0, (rm.toRegCorr L0 L1 hrm).bitMap i = .goldBit ⟨idx, hidx⟩ inv := by
  have hidx : idx < L0 := by
    have h := hrm.entries_bd i.val (hrm.entries_sz.symm ▸ i.isLt); rwa [hbm] at h
  refine ⟨hidx, ?_⟩
  simp only [RMap.toRegCorr]; split <;> rename_i hbm' <;> rw [hbm'] at hbm <;> cases hbm; rfl
private theorem RMap.toRegCorr_bitMap_constVal {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1) {val : Bool}
    (hbm : rm.entries[i.val]'(hrm.entries_sz.symm ▸ i.isLt) = .constVal val) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .constVal val := by
  simp only [RMap.toRegCorr]; split <;> rename_i hbm' <;> rw [hbm'] at hbm <;> cases hbm; rfl
private theorem RMap.toRegCorr_bitMap_free {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    (i : Fin L1) (hbm : rm.entries[i.val]'(hrm.entries_sz.symm ▸ i.isLt) = .free) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .free := by
  simp only [RMap.toRegCorr]; split <;> try (rename_i hbm'; rw [hbm'] at hbm; cases hbm)
  rfl
private theorem RMap.rel_entry {rm : RMap} {I0 L0 L1 : Nat} (hrm : rm.Wf I0 L0 L1)
    {sG : Bits L0} {sI : Bits L1} (hRel : (rm.toRegCorr L0 L1 hrm).Rel sG sI)
    {i : Nat} (hi : i < L1) :
    match rm.entries[i]'(hrm.entries_sz.symm ▸ hi) with
    | .goldBit idx inv => ∃ hidx : idx < L0, sI ⟨i, hi⟩ = (sG ⟨idx, hidx⟩ ^^ inv)
    | .constVal val => sI ⟨i, hi⟩ = val
    | .free => True := by
  have h := hRel.1 ⟨i, hi⟩
  cases hbm : rm.entries[i]'(hrm.entries_sz.symm ▸ hi) with
  | goldBit idx inv =>
    obtain ⟨hidx, hbm'⟩ := RMap.toRegCorr_bitMap_goldBit hrm ⟨i, hi⟩ hbm
    exact ⟨hidx, by rwa [hbm'] at h⟩
  | constVal val => rwa [RMap.toRegCorr_bitMap_constVal hrm ⟨i, hi⟩ hbm] at h
  | free => trivial

private theorem evalNode_pi_step {g0 : AigerSeq} {L1 : Nat} {rm : RMap}
    {nodes : Array (UInt32 × UInt32)} {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits L1}
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    {n : Nat} (h1n : 1 ≤ n) (hnI : n ≤ g0.I) (h2n : 2 * n < 2 ^ 32) :
    let gM : Aig := { A := g0.I + g0.L + rm.nFree, nodes := nodes }
    let lit : UInt32 := match piConstLookup rm.piConsts (n - 1) with
      | some true => 1 | some false => 0 | none => UInt32.ofNat (2 * n)
    (gM.evalNode (encodeStepEnv rm inp sG sI) (lit >>> 1).toNat ^^ ((lit &&& 1) != 0)) =
      inp ⟨n - 1, sub_one_lt_of_le h1n hnI⟩ := by
  dsimp only
  cases hpi : piConstLookup rm.piConsts (n - 1) with
  | none =>
    have hnPi : n ≤ g0.I + g0.L + rm.nFree :=
      Nat.le_trans hnI (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    rw [AigGrind.u32_ofNat_two_mul_lsr1 n h2n, AigGrind.u32_ofNat_two_mul_and1 n h2n,
      Aig.evalNode_atom _ _ h1n hnPi, encodeStepEnv_pi rm inp sG sI h1n hnI,
      bne_self_eq_false, Bool.xor_false]
  | some b =>
    have hval := hAssG (n - 1, b) (piConstLookup_some_mem hpi) (sub_one_lt_of_le h1n hnI)
    dsimp only at hval; rw [hval]; cases b; exact eval_zero_lit _ _; exact eval_one_lit _ _

private theorem evalNode_remapGold {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG) : ∀ n ≤ g0.M,
      (p.orig.evalNode (encodeStepEnv rm inp sG sI)
        (remapGoldNode g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts n >>> 1).toNat ^^
       ((remapGoldNode g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts n &&& 1) != 0)) =
        g0.toAig.evalNode (AigerSeq.aigEnv inp sG) n := by
  have hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  obtain ⟨_, _, _, hMax, _, rfl⟩ := buildStepMiterProb_elim hp
  let nPiM := g0.I + g0.L + rm.nFree
  have h32 (x : Nat) (hx : x ≤ nPiM + 1 + (g0.A + g1.A)) := two_mul_le_lt_u32 hx hMax
  have hPiLe (x : Nat) (hx : x ≤ nPiM) :=
    h32 x (Nat.le_trans hx (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
  intro n hn; induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; dsimp only [remapGoldNode]; rw [Aig.evalNode_zero]; exact eval_zero_lit _ _
    · have h1n := Nat.pos_of_ne_zero hn0; have hn0b := beq_false_of_ne hn0
      by_cases hnI : n ≤ g0.I
      · rw [Aig.evalNode_atom g0.toAig _ h1n (Nat.le_trans hnI (Nat.le_add_right _ _)),
          aigEnv_pi inp sG h1n hnI]
        simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI]
        exact evalNode_pi_step hAssG h1n hnI (hPiLe n (Nat.le_trans hnI
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      · by_cases hnL : n ≤ g0.I + g0.L
        · have hI1 : g0.I + 1 ≤ n := Nat.lt_of_not_ge hnI
          have hnPi : n ≤ nPiM := Nat.le_trans hnL (Nat.le_add_right _ _)
          have h2n := hPiLe n hnPi
          rw [Aig.evalNode_atom g0.toAig _ h1n hnL, aigEnv_latch inp sG hI1 hnL]
          simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hnL,
            AigGrind.u32_ofNat_two_mul_lsr1 n h2n, AigGrind.u32_ofNat_two_mul_and1 n h2n,
            bne_self_eq_false, Bool.xor_false]
          rw [Aig.evalNode_atom _ _ h1n hnPi, encodeStepEnv_gold rm inp sG sI hI1 hnL]
        · let j := n - (g0.I + g0.L + 1); have hIL1 : g0.I + g0.L + 1 ≤ n := Nat.lt_of_not_ge hnL
          have hj_lt : j < g0.A := sub_add1_lt_of_le hIL1 hn
          have hj_sz : j < g0.ands.size := hwf0.ands_sz.symm ▸ hj_lt
          have h2m := h32 (nPiM + 1 + j)
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hj_lt) (Nat.le_add_right _ _)) _)
          have hnEq : n = g0.toAig.A + 1 + j := (Nat.add_sub_of_le hIL1).symm
          have hJMap : j < (miterGates0 g0 rm).size := by
            rw [Array.size_map, hwf0.ands_sz]; exact hj_lt
          have hJSz : j < (miterGates0 g0 rm ++ miterGates1 g0 g1 rm).size := by
            rw [Array.size_append]; exact Nat.lt_of_lt_of_le hJMap (Nat.le_add_right _ _)
          simp only [remapGoldNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hnL]
          rw [show n - (g0.I + g0.L + 1) = j from rfl,
            AigGrind.u32_ofNat_two_mul_lsr1 _ h2m, AigGrind.u32_ofNat_two_mul_and1 _ h2m,
            Aig.evalNode_gate hprob.orig_wf _ hJSz, Array.getElem_append_left hJMap,
            Array.getElem_map, hnEq, Aig.evalNode_gate (AigerSeq.toAig_wf hwf0) _ hj_sz]
          have hwf0j := hwf0.ands_wf j hj_sz; simp only [bne_self_eq_false, Bool.xor_false]
          have hChild {l : UInt32} (hl : (l >>> 1).toNat < g0.I + g0.L + 1 + j) :
              ({ A := nPiM, nodes := miterGates0 g0 rm ++ miterGates1 g0 g1 rm } : Aig).evalLit
                (encodeStepEnv rm inp sG sI) (remapGoldLit g0.I g0.L nPiM rm.piConsts l) =
                g0.toAig.evalLit (AigerSeq.aigEnv inp sG) l := by
            unfold remapGoldLit Aig.evalLit
            rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc]
            have hlt : (l >>> 1).toNat < n := hnEq.symm ▸ hl
            exact congrArg (· ^^ _) (ih _ hlt (Nat.le_trans (Nat.le_of_lt hlt) hn))
          rw [hChild hwf0j.1, hChild hwf0j.2.1]; rfl

private theorem evalNode_remapImpl {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hI : g1.I = g0.I) (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    (hRel : (rm.toRegCorr g0.L g1.L hrm).Rel sG sI) : ∀ n ≤ g1.M,
      (p.orig.evalNode (encodeStepEnv rm inp sG sI)
        (remapImplNode g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm n >>> 1).toNat ^^
       ((remapImplNode g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm n &&& 1) != 0)) =
        g1.toAig.evalNode (AigerSeq.aigEnv (Bits.cast hI.symm inp) sI) n := by
  have hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  obtain ⟨_, _, _, hMax, _, rfl⟩ := buildStepMiterProb_elim hp
  let nPiM := g0.I + g0.L + rm.nFree; let inpI := Bits.cast hI.symm inp
  have h32 (x : Nat) (hx : x ≤ nPiM + 1 + (g0.A + g1.A)) := two_mul_le_lt_u32 hx hMax
  have hPiLe (x : Nat) (hx : x ≤ nPiM) :=
    h32 x (Nat.le_trans hx (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
  intro n hn; induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; dsimp only [remapImplNode]; rw [Aig.evalNode_zero]; exact eval_zero_lit _ _
    · have h1n := Nat.pos_of_ne_zero hn0; have hn0b := beq_false_of_ne hn0
      by_cases hnI : n ≤ g0.I
      · have hnI1 : n ≤ g1.I := hI.symm ▸ hnI
        rw [Aig.evalNode_atom g1.toAig _ h1n (Nat.le_trans hnI1 (Nat.le_add_right _ _)),
          aigEnv_pi inpI sI h1n hnI1]
        simp only [inpI, Bits.cast, Fin.cast_mk, remapImplNode, hn0b, Bool.false_eq_true,
          ↓reduceIte, hnI]
        exact evalNode_pi_step hAssG h1n hnI (hPiLe n (Nat.le_trans hnI
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      · by_cases hnL : n ≤ g0.I + g1.L
        · have hI1 : g0.I + 1 ≤ n := Nat.lt_of_not_ge hnI
          have hI1' : g1.I + 1 ≤ n := hI.symm ▸ hI1; have hnL' : n ≤ g1.I + g1.L := hI.symm ▸ hnL
          rw [Aig.evalNode_atom g1.toAig _ h1n hnL', aigEnv_latch inpI sI hI1' hnL']
          let i := n - (g0.I + 1); have hi : i < g1.L := sub_add1_lt_of_le hI1 hnL
          have hri : i < rm.entries.size := hrm.entries_sz.symm ▸ hi
          have hrel_i := RMap.rel_entry hrm hRel hi
          rw [show (⟨n - (g1.I + 1), sub_add1_lt_of_le hI1' hnL'⟩ : Fin g1.L) = ⟨i, hi⟩ from
            Fin.ext (by dsimp only [i]; rw [hI])]
          simp only [remapImplNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hrm.entries_sz, hnL]
          rw [aig_array_getD_eq_getElem hri]
          cases hbm : rm.entries[n - (g0.I + 1)] with
          | goldBit idx inv =>
            have hbm' : rm.entries[i] = .goldBit idx inv := hbm
            simp only [hbm'] at hrel_i; rcases hrel_i with ⟨hidx, hrel_eq⟩
            have hIdxPi : g0.I + 1 + idx ≤ nPiM :=
              Nat.le_trans (add_succ_add_le hidx) (Nat.le_add_right _ _)
            have h2m := hPiLe (g0.I + 1 + idx) hIdxPi
            rw [u32_xor_ite_lsr1, AigGrind.u32_ofNat_two_mul_lsr1 _ h2m,
              u32_ofNat_two_mul_xor_ite_and1 h2m inv,
              Aig.evalNode_atom _ _ (Nat.le_trans (Nat.le_add_left 1 g0.I) (Nat.le_add_right _ _))
                hIdxPi,
              encodeStepEnv_gold rm inp sG sI (Nat.le_add_right _ _) (add_succ_add_le hidx),
              hrel_eq]
            simp only [Nat.add_sub_cancel_left]
          | constVal val =>
            have hbm' : rm.entries[i] = .constVal val := hbm
            simp only [hbm'] at hrel_i; rw [hrel_i]; exact eval_const_bit _ _ val
          | free =>
            have hbm' : rm.entries[i] = .free := hbm
            have hcf := countFreeBefore_lt hri hbm'
            have hCfPi : g0.I + g0.L + 1 + countFreeBefore rm.entries i ≤ nPiM :=
              add_succ_add_le hcf
            have h2m := hPiLe _ hCfPi
            have hfree_eq : freeLatchAtAux rm.entries.toList 0
                (countFreeBefore rm.entries i) = i := by
              unfold countFreeBefore
              have hri' : i < rm.entries.toList.length := Array.length_toList ▸ hri
              exact (freeLatchAtAux_sound rm.entries.toList 0 i hri'
                (Array.getElem_toList (h := hri') ▸ hbm')).trans (Nat.zero_add _)
            rw [show n - (g0.I + 1) = i from rfl,
              AigGrind.u32_ofNat_two_mul_lsr1 _ h2m, AigGrind.u32_ofNat_two_mul_and1 _ h2m,
              Aig.evalNode_atom _ _
                (Nat.le_trans (Nat.le_add_left 1 (g0.I + g0.L)) (Nat.le_add_right _ _)) hCfPi,
              encodeStepEnv_free rm inp sG sI hcf hfree_eq hi, bne_self_eq_false, Bool.xor_false]
        · let j := n - (g1.I + g1.L + 1)
          have hIL1 : g1.I + g1.L + 1 ≤ n := hI.symm ▸ Nat.lt_of_not_ge hnL
          have hj_lt : j < g1.A := sub_add1_lt_of_le hIL1 hn
          have hj_sz : j < g1.ands.size := hwf1.ands_sz.symm ▸ hj_lt
          have h2m := h32 (nPiM + 1 + (g0.A + j))
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_lt hj_lt) g0.A) _)
          have hnEq : n = g1.toAig.A + 1 + j := (Nat.add_sub_of_le hIL1).symm
          have hSz0 : (miterGates0 g0 rm).size = g0.A := by rw [Array.size_map, hwf0.ands_sz]
          have hTotSz : g0.A + j < (miterGates0 g0 rm ++ miterGates1 g0 g1 rm).size := by
            rw [Array.size_append, hSz0, Array.size_map, hwf1.ands_sz]
            exact Nat.add_lt_add_left hj_lt g0.A
          have hgate1 : g1.toAig.evalNode (AigerSeq.aigEnv inpI sI) n =
              (g1.toAig.evalLit (AigerSeq.aigEnv inpI sI) g1.ands[j].1 &&
               g1.toAig.evalLit (AigerSeq.aigEnv inpI sI) g1.ands[j].2) := by
            rw [hnEq]; exact Aig.evalNode_gate (AigerSeq.toAig_wf hwf1) _ hj_sz
          rw [hgate1]
          simp only [remapImplNode, hn0b, Bool.false_eq_true, ↓reduceIte, hnI, hrm.entries_sz, hnL]
          rw [show n - (g0.I + g1.L + 1) = j by dsimp only [j]; rw [hI],
            Nat.add_assoc (nPiM + 1) g0.A j,
            AigGrind.u32_ofNat_two_mul_lsr1 _ h2m, AigGrind.u32_ofNat_two_mul_and1 _ h2m,
            Aig.evalNode_gate hprob.orig_wf _ hTotSz,
            Array.getElem_append_right (hSz0.symm ▸ Nat.le_add_right g0.A j)]
          simp only [hSz0, Nat.add_sub_cancel_left, Array.getElem_map, bne_self_eq_false,
            Bool.xor_false]
          have hwf1j := hwf1.ands_wf j hj_sz
          have hChild {l : UInt32} (hl : (l >>> 1).toNat < g1.I + g1.L + 1 + j) :
              ({ A := nPiM, nodes := miterGates0 g0 rm ++ miterGates1 g0 g1 rm } : Aig).evalLit
                (encodeStepEnv rm inp sG sI) (remapImplLit g0.I g0.L g0.A nPiM rm l) =
                g1.toAig.evalLit (AigerSeq.aigEnv inpI sI) l := by
            unfold remapImplLit Aig.evalLit
            rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc]
            have hlt : (l >>> 1).toNat < n := hnEq.symm ▸ hl
            exact congrArg (· ^^ _) (ih _ hlt (Nat.le_trans (Nat.le_of_lt hlt) hn))
          rw [hChild hwf1j.1, hChild hwf1j.2.1]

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
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc, hev]
theorem evalLit_remapImpl {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) {inp : Bits g0.I} {sG : Bits g0.L} {sI : Bits g1.L}
    (hI : g1.I = g0.I) (hAssG : (g0.toSeqCircuit rm.piConsts).assume inp sG)
    (hRel : (rm.toRegCorr g0.L g1.L hrm).Rel sG sI) {l : UInt32} (hl : (l >>> 1).toNat ≤ g1.M) :
    p.orig.evalLit (encodeStepEnv rm inp sG sI)
        (remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm l) =
      g1.evalLit (Bits.cast hI.symm inp) sI l := by
  have hev := evalNode_remapImpl hwf0 hwf1 hrm hp hI hAssG hRel _ hl
  unfold remapImplLit AigerSeq.evalLit Aig.evalLit
  rw [u32_xor_and1_lsr1, u32_xor_and1_and1, ← Bool.xor_assoc, hev]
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
  unfold buildStepMiterOuts; dsimp only; split
  · next hemp =>
    simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hemp; rw [hemp.2] at hq; cases hq
  · exact List.mem_append_right _ hq

theorem buildStepMiterProb_out_mem {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) (hOut : g1.O = g0.O) (j : Fin g0.O) :
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm
       (g1.outs.getD (j.cast hOut.symm).val 0)) ∈ p.outs := by
  obtain ⟨_, _, _, _, _, rfl⟩ := buildStepMiterProb_elim hp
  change (_, _) ∈ buildStepMiterOuts g0 g1 rm; unfold buildStepMiterOuts; dsimp only
  have hpo : (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
      remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0)) ∈
      (List.ofFn fun j : Fin g0.O =>
        (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
         remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))) :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  split
  · next hemp =>
    simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hemp; rw [hemp.1] at hpo; cases hpo
  · exact List.mem_append_left _ hpo

end

/-- Construct the `AigStepMiter` witness from `buildStepMiterProb g0 g1 rm = some p`. -/
public noncomputable def buildStepMiterWitness {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) (hIn : g1.I = g0.I) (hOut : g1.O = g0.O) :
    AigStepMiter (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm) (fun _ _ => True) p.toMiter :=
  let nPiM := g0.I + g0.L + rm.nFree; let hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  { origWf := hprob.orig_wf, guardLit := 1, invNextLit := 1, encodeEnv := encodeStepEnv rm
    goldOutLits := fun j => remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0)
    implOutLits := fun j => remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0)
    goldNextLits := fun i => remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.latchNext.getD i.val 0)
    implNextLits := fun i => remapImplLit g0.I g0.L g0.A nPiM rm (g1.latchNext.getD i.val 0)
    guard_ok := fun _ _ _ _ _ _ _ => Aig.evalLit_one _ _
    goldOut_ok := fun _ _ _ j hAG _ _ _ =>
      have hj : j.val < g0.outs.size := hwf0.outs_sz.symm ▸ j.isLt
      evalLit_remapGold hwf0 hwf1 hrm hp hAG
        (aig_array_getD_eq_getElem hj ▸ u32_lsr1_le_of_toNat_le (hwf0.outs_bd _ hj))
    implOut_ok := fun _ _ _ j hAG _ hR _ =>
      have hj : j.val < g1.outs.size := hwf1.outs_sz.symm ▸ j.isLt
      evalLit_remapImpl hwf0 hwf1 hrm hp hIn hAG hR
        (aig_array_getD_eq_getElem hj ▸ u32_lsr1_le_of_toNat_le (hwf1.outs_bd _ hj))
    goldNext_ok := fun _ _ _ i hAG _ _ _ =>
      have hi : i.val < g0.latchNext.size := hwf0.latchNext_sz.symm ▸ i.isLt
      evalLit_remapGold hwf0 hwf1 hrm hp hAG
        (aig_array_getD_eq_getElem hi ▸ u32_lsr1_le_of_toNat_le (hwf0.latchNext_bd _ hi))
    implNext_ok := fun _ _ _ i hAG _ hR _ =>
      have hi : i.val < g1.latchNext.size := hwf1.latchNext_sz.symm ▸ i.isLt
      evalLit_remapImpl hwf0 hwf1 hrm hp hIn hAG hR
        (aig_array_getD_eq_getElem hi ▸ u32_lsr1_le_of_toNat_le (hwf1.latchNext_bd _ hi))
    invNext_ok := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
    out_pairs := fun j => MiterChecksPair.direct (buildStepMiterProb_out_mem hp hOut j)
    reg_pairs := fun i => by
      have hi : i.val < rm.entries.size := hrm.entries_sz.symm ▸ i.isLt
      obtain ⟨_, _, _, _, _, rfl⟩ := buildStepMiterProb_elim hp
      cases hbm : rm.entries[i.val]'hi with
      | goldBit idx inv =>
        obtain ⟨_, hbm'⟩ := RMap.toRegCorr_bitMap_goldBit hrm i hbm; rw [hbm']
        exact MiterChecksPair.direct (mem_buildStepMiterOuts_of_latch _ (List.mem_filterMap.mpr
          ⟨i, List.mem_finRange i, by rw [aig_array_getD_eq_getElem hi, hbm]⟩))
      | constVal val =>
        rw [RMap.toRegCorr_bitMap_constVal hrm i hbm]
        exact MiterChecksPair.direct (mem_buildStepMiterOuts_of_latch _ (List.mem_filterMap.mpr
          ⟨i, List.mem_finRange i, by rw [aig_array_getD_eq_getElem hi, hbm]⟩))
      | free => rw [RMap.toRegCorr_bitMap_free hrm i hbm]; trivial
    inv_pair := MiterChecksPair.refl rfl }

@[expose] public section

/-- Dimension equalities (`g0.I = g1.I ∧ g0.O = g1.O`) extracted from `buildStepMiterProb`. -/
theorem buildStepMiterProb_io {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) : g0.I = g1.I ∧ g0.O = g1.O :=
  let ⟨hI, hO, _⟩ := buildStepMiterProb_elim hp; ⟨hI, hO⟩

/-- End-to-end pure theorem: `MiterEquiv p.toMiter` for `buildStepMiterProb g0 g1 rm = some p`
implies full cycle-for-cycle `TraceEquiv` on `(g0.toSeqCircuit rm.piConsts,
g1.toSeqCircuit rm.piConsts)`. -/
theorem aigPair_stepMiter_implies_traceEquiv {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hp : buildStepMiterProb g0 g1 rm = some p) (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (hm : MiterEquiv p.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel :=
  let hTe := @aig_stepMiter_implies_traceEquiv
    (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
    hIn hOut (rm.toRegCorr g0.L g1.L hrm) (fun _ _ => True) p.toMiter
    (buildStepMiterWitness hwf0 hwf1 hrm hp hIn hOut) hm
  fun sG0 sI0 hG hI hR => hTe sG0 sI0 hG hI ⟨hR, trivial⟩

/-- Combinational (`L = 0`) output agreement extracted from `TraceEquiv` when `rm.piConsts = []`. -/
theorem evalComb_eq_of_traceEquiv {g0 g1 : AigerSeq} {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L)
    (hL0 : g0.L = 0) (hL1 : g1.L = 0) (hPi : rm.piConsts = [])
    {hIn : g1.I = g0.I} {hOut : g1.O = g0.O}
    (hTe : TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  intro iv
  have h0 := hTe (Bits.zero g0.L) (Bits.zero g1.L)
    (fun i => absurd (by rw [← hL0]; exact i.isLt) (Nat.not_lt_zero _))
    (fun i => absurd (by rw [← hL1]; exact i.isLt) (Nat.not_lt_zero _))
    ⟨fun i => absurd (by rw [← hL1]; exact i.isLt) (Nat.not_lt_zero _), trivial⟩
    (fun _ i => iv i.val)
    (fun _ _ hc _ => by rw [hPi] at hc; cases hc)
    (fun _ _ hc _ => by rw [hPi] at hc; cases hc) 0
  simp only [runTrace] at h0
  apply List.ext_getElem (by simp only [AigerSeq.evalComb, List.length_ofFn, hOut])
  intro j hj0 hj1
  simp only [AigerSeq.evalComb, List.length_ofFn] at hj0 hj1
  simp only [AigerSeq.evalComb, List.getElem_ofFn]
  have hbit := congrFun h0 ⟨j, hj0⟩
  simp only [Bits.cast_apply, AigerSeq.toSeqCircuit] at hbit
  rw [show Bits.cast hIn.symm (fun i : Fin g0.I => iv i.val) = (fun i : Fin g1.I => iv i.val) from
    funext fun _ => rfl] at hbit
  exact hbit.symm

/-- Combinational (`L = 0`) equivalence corollary: when `g0.L = 0`, `g1.L = 0`,
`rm.piConsts = []`, and `buildStepMiterProb g0 g1 rm = some p`, `MiterEquiv p.toMiter`
implies matching dimensions and identical combinational outputs on all input valuations. -/
theorem aigPair_comb_equiv {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) {p : CecProb}
    (hL0 : g0.L = 0) (hL1 : g1.L = 0) (hPi : rm.piConsts = [])
    (hp : buildStepMiterProb g0 g1 rm = some p) (hm : MiterEquiv p.toMiter) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv :=
  let ⟨hI, hO⟩ := buildStepMiterProb_io hp
  ⟨hI, hO, evalComb_eq_of_traceEquiv hrm hL0 hL1 hPi
    (aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hI.symm hO.symm hm)⟩

/-! ## 3. Canonical `CEC2` Encoder/Parser Round-Trip -/

private theorem pair_u32sLE_cons (q : UInt32 × UInt32) (qs : List (UInt32 × UInt32))
    (pfx sfx : List UInt8) :
    pfx ++ u32sLE ((q :: qs).flatMap fun x => [x.1.toNat, x.2.toNat]) ++ sfx =
      pfx ++ u32LE q.1.toNat ++
        (u32LE q.2.toNat ++ (u32sLE (qs.flatMap fun x => [x.1.toNat, x.2.toNat]) ++ sfx)) := by
  simp only [u32sLE, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
    List.append_nil, List.append_assoc]
private theorem rd32LE_pair_snd (q : UInt32 × UInt32) (pfx rest : List UInt8) :
    rd32LE (pfx ++ u32LE q.1.toNat ++ (u32LE q.2.toNat ++ rest)) (pfx.length + 4) =
      some (q.2, pfx.length + 8) := by
  have hl1 : (pfx ++ u32LE q.1.toNat).length = pfx.length + 4 := by
    rw [List.length_append, u32LE_len]
  have h := rd32LE_u32LE q.2.toNat q.2.toNat_lt (pfx ++ u32LE q.1.toNat) rest
  rw [hl1, List.append_assoc, UInt32.ofNat_toNat] at h; exact h
private theorem pair_pfx_len (q : UInt32 × UInt32) (pfx : List UInt8) :
    (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat).length = pfx.length + 8 := by
  rw [List.length_append, List.length_append, u32LE_len, u32LE_len, Nat.add_assoc]
private theorem add_eight_mul_succ (a n : Nat) : a + 8 + 8 * n = a + 8 * (n + 1) := by
  rw [Nat.mul_succ, Nat.add_comm (8 * n) 8, ← Nat.add_assoc]

private theorem parseGates_u32sLE_append (nPi total idx : Nat) (gs : List (UInt32 × UInt32))
    (hidx : idx + gs.length = total)
    (hgs : ∀ k (hk : k < gs.length),
      (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧ (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k))
    (pfx sfx : List UInt8) (acc : Array (UInt32 × UInt32)) :
    parseGates (pfx ++ u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx)
      nPi total pfx.length idx acc = some (acc ++ gs.toArray, pfx.length + 8 * gs.length) := by
  induction gs generalizing idx pfx acc with
  | nil =>
    rw [List.length_nil, Nat.add_zero] at hidx; unfold parseGates
    simp only [hidx, Nat.lt_irrefl, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.add_zero]
    rw [show ([] : List (UInt32 × UInt32)).toArray = #[] from rfl, Array.append_empty]
  | cons g gs ih =>
    rw [List.length_cons] at hidx
    have hlt : idx < total := hidx ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
      (Nat.add_comm gs.length 1 ▸ Nat.add_assoc idx 1 gs.length ▸ Nat.le_add_right _ _)
    unfold parseGates; simp only [hlt, ↓reduceIte]
    rw [pair_u32sLE_cons, rd32LE_u32LE g.1.toNat g.1.toNat_lt]; dsimp only
    rw [rd32LE_pair_snd]; dsimp only; rw [UInt32.ofNat_toNat]
    have h0 := hgs 0 (Nat.succ_pos _); simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    simp only [decide_eq_true h0.1, decide_eq_true h0.2, Bool.and_self, ↓reduceIte]
    rw [show pfx ++ u32LE g.1.toNat ++ (u32LE g.2.toNat ++
        (u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx)) =
        (pfx ++ u32LE g.1.toNat ++ u32LE g.2.toNat) ++
          u32sLE (gs.flatMap fun g => [g.1.toNat, g.2.toNat]) ++ sfx by
        simp only [List.append_assoc],
      ← pair_pfx_len g pfx, ih (idx + 1) (by rw [Nat.add_right_comm]; exact hidx) (fun k hk => by
        have hk' := hgs (k + 1) (Nat.succ_lt_succ hk); simp only [List.getElem_cons_succ] at hk'
        rw [Nat.add_right_comm idx 1 k]; exact hk')
        (pfx ++ u32LE g.1.toNat ++ u32LE g.2.toNat) (acc.push g)]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨Array.toList_inj.mp ?_, by rw [pair_pfx_len, List.length_cons, add_eight_mul_succ]⟩
    simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
private theorem parseOutPairs_u32sLE_append (origLen : Nat) (outs : List (UInt32 × UInt32))
    (houts : ∀ q ∈ outs, (q.1 >>> 1).toNat < origLen ∧ (q.2 >>> 1).toNat < origLen)
    (pfx sfx : List UInt8) (acc : List (UInt32 × UInt32)) :
    parseOutPairs (pfx ++ u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx)
      origLen outs.length pfx.length acc =
      some (acc.reverse ++ outs, pfx.length + 8 * outs.length) := by
  induction outs generalizing pfx acc with
  | nil => simp only [List.length_nil, parseOutPairs, List.append_nil, Nat.mul_zero, Nat.add_zero]
  | cons q outs ih =>
    rw [List.length_cons]; unfold parseOutPairs
    rw [pair_u32sLE_cons, rd32LE_u32LE q.1.toNat q.1.toNat_lt]; dsimp only
    rw [rd32LE_pair_snd]; dsimp only; rw [UInt32.ofNat_toNat]
    have hq := houts q List.mem_cons_self
    simp only [decide_eq_true hq.1, decide_eq_true hq.2, Bool.and_self, ↓reduceIte]
    rw [show pfx ++ u32LE q.1.toNat ++ (u32LE q.2.toNat ++
        (u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx)) =
        (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat) ++
          u32sLE (outs.flatMap fun q => [q.1.toNat, q.2.toNat]) ++ sfx by
        simp only [List.append_assoc],
      ← pair_pfx_len q pfx, ih (fun r hr => houts r (List.mem_cons_of_mem q hr))
        (pfx ++ u32LE q.1.toNat ++ u32LE q.2.toNat) (q :: acc), pair_pfx_len,
      List.reverse_cons, List.append_assoc, List.singleton_append, add_eight_mul_succ]
private theorem u32sLE_pairs_len (ps : List (UInt32 × UInt32)) :
    (u32sLE (ps.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * ps.length := by
  rw [u32sLE_len]
  have h2 : (ps.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * ps.length := by
    induction ps with
    | nil => rfl
    | cons _ tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      rw [Nat.mul_succ, Nat.add_comm]
  rw [h2, ← Nat.mul_assoc]

/-- Canonical `CEC2` round-trip: parsing `encodeCecProbOf p` recovers `p` for every `ProbWf p`. -/
theorem parseCecProb_encodeCecProbOf {p : CecProb} (hp : ProbWf p) :
    parseCecProb (encodeCecProbOf p) = some p := by
  unfold parseCecProb encodeCecProbOf encodeCecProb
  have hbd := hp.orig_bd; have hne := hp.outs_ne; have hle := hp.outs_le
  let hdrWords := [cec2Magic.toNat, cec2Version.toNat, p.orig.A, p.orig.nodes.size, p.outs.length]
  have hA32 : p.orig.A < 2 ^ 32 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) hbd) (by decide)
  have hN32 : p.orig.nodes.size < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbd) (by decide)
  have hO32 : p.outs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hle (by decide)
  have h32 : ∀ x ∈ hdrWords, x < 2 ^ 32 := fun x hx => by
    simp only [hdrWords, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      first | exact cec2Magic.toNat_lt | exact cec2Version.toNat_lt
            | exact hA32 | exact hN32 | exact hO32
  simp only [List.length_map, Array.length_toList, List.flatMap_map]
  let gateBytes := u32sLE (p.orig.nodes.toList.flatMap fun g => [g.1.toNat, g.2.toNat])
  let outBytes := u32sLE (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat])
  have hrd := rd32List_u32sLE hdrWords h32 [] (gateBytes ++ outBytes) #[]
  simp only [List.length_nil, List.nil_append, Array.empty_append,
    show hdrWords.length = 5 from rfl] at hrd
  change rd32List (u32sLE hdrWords ++ (gateBytes ++ outBytes)) 5 0 #[] = _ at hrd
  rw [List.append_assoc, hrd]
  let hdrArr : Array UInt32 :=
    #[cec2Magic, cec2Version, UInt32.ofNat p.orig.A, UInt32.ofNat p.orig.nodes.size,
      UInt32.ofNat p.outs.length]
  rw [show hdrWords.toArray.map UInt32.ofNat = hdrArr from Array.toList_inj.mp (by
    simp only [hdrWords, hdrArr, Array.toList_map, List.map_cons, List.map_nil,
      UInt32.ofNat_toNat])]
  dsimp only
  simp only [show hdrArr.getD 0 0 = cec2Magic from rfl, show hdrArr.getD 1 0 = cec2Version from rfl,
    show hdrArr.getD 2 0 = UInt32.ofNat p.orig.A from rfl,
    show hdrArr.getD 3 0 = UInt32.ofNat p.orig.nodes.size from rfl,
    show hdrArr.getD 4 0 = UInt32.ofNat p.outs.length from rfl,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt hA32, Nat.mod_eq_of_lt hN32, Nat.mod_eq_of_lt hO32,
    beq_self_eq_true, decide_eq_true hbd, decide_eq_true hne, decide_eq_true hle,
    Bool.and_self, ↓reduceIte]
  rw [show (0 + 4 * 5 : Nat) = (u32sLE hdrWords).length from rfl, ← List.append_assoc,
    parseGates_u32sLE_append p.orig.A p.orig.nodes.size 0 p.orig.nodes.toList
      (by rw [Nat.zero_add, Array.length_toList])
      (fun k hk => by
        have hw := hp.orig_wf k (Array.length_toList ▸ hk)
        rw [Nat.zero_add, Array.getElem_toList (h := hk)]; exact hw)
      (u32sLE hdrWords) outBytes #[]]
  dsimp only
  have hgpfx_len : (u32sLE hdrWords ++ gateBytes).length =
      (u32sLE hdrWords).length + 8 * p.orig.nodes.toList.length := by
    rw [List.length_append]; exact congrArg _ (u32sLE_pairs_len p.orig.nodes.toList)
  have houts := parseOutPairs_u32sLE_append (p.orig.A + 1 + p.orig.nodes.size) p.outs
    hp.outs_bd (u32sLE hdrWords ++ gateBytes) [] []
  rw [List.append_nil] at houts; rw [← hgpfx_len, houts]
  have hLenEq : (u32sLE hdrWords ++ gateBytes).length + 8 * p.outs.length =
      (u32sLE hdrWords ++ gateBytes ++ outBytes).length := by
    conv => rhs; rw [List.length_append]
    exact congrArg _ (u32sLE_pairs_len p.outs).symm
  dsimp only [hdrWords, gateBytes, outBytes] at hLenEq ⊢
  simp only [hLenEq, beq_self_eq_true, ↓reduceIte, Array.empty_append, Array.toArray_toList,
    List.reverse_nil, List.nil_append]

end

end LeanQbe.T.Examples.Cec.Seq
