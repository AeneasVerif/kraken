/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Spec.Model
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Logic.FrameCalc

/-!
# Pure Safety-Witness Model & Evaluation Bridge Proofs (`Cec/Witness/Proofs/Model.lean`)

Proves:
- `witnessHits_badReachable`: `WitnessHits g w t → g.BadReachableAt w.prop t`
- Pure parser properties for `parseWitBitsAux`, `parseWitBitsLine`, `parseWitnessFramesAux`,
  `parseWitness19`
- Byte-array evaluation bridge between `wcEvalVals` and `AigerSeq.evalLit` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. `WitnessHits` → `BadReachableAt` -/

/-- A valid hitting witness `w` at cycle `t` certifies `Aiger19.BadReachableAt g w.prop t`. -/
public theorem witnessHits_badReachable {g : Aiger19} {w : Witness19} {t : Nat}
    (h : WitnessHits g w t) : g.BadReachableAt w.prop t := by
  rcases h with ⟨hProp, _, hCompat, hCons, hBad⟩
  refine ⟨hProp, w.groundInit g, w.groundTrace g, ?_, hCons, hBad⟩
  intro j
  have hc := hCompat.2 j
  unfold Witness19.groundInit
  cases hr : g.base.latchReset.getD j.val .undef <;>
    cases hw : w.init.getD j.val none with
    | none => simp_all
    | some b => cases b <;> simp_all

/-! ## 2. Witness Parser Lemmas -/

public theorem parseWitBitsAux_props {bs : List UInt8} :
    ∀ rem pos (acc bits : Array (Option Bool)) (pEnd : Nat),
      parseWitBitsAux bs rem pos acc = some (bits, pEnd) →
      bits.size = acc.size + rem ∧ pEnd = pos + rem ∧
      (∀ u < acc.size, bits[u]? = acc[u]?) := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc bits pEnd h
    unfold parseWitBitsAux at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, fun _ _ => rfl⟩
  | succ rem ih =>
    intro pos acc bits pEnd h
    unfold parseWitBitsAux at h
    split at h
    · cases hb : parseWitBit bs[pos] with
      | none => simp [hb] at h
      | some bit =>
        simp only [hb] at h
        obtain ⟨hsz, hpe, hpfx⟩ := ih (pos + 1) (acc.push bit) bits pEnd h
        refine ⟨by simp [hsz]; omega, by omega, fun u hu => ?_⟩
        rw [hpfx u (by simp; omega)]
        rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hu,
          Array.getElem_push_lt hu]
    · cases h

public theorem parseWitBitsAux_step {bs : List UInt8} {rem pos : Nat}
    {acc : Array (Option Bool)} {bit : Option Bool}
    (hlt : pos < bs.length) (hb : parseWitBit bs[pos] = some bit) :
    parseWitBitsAux bs (rem + 1) pos acc =
      parseWitBitsAux bs rem (pos + 1) (acc.push bit) := by
  conv => lhs; unfold parseWitBitsAux
  simp [hlt, hb]

public theorem parseWitBitsLine_props {bs : List UInt8} {cnt pos : Nat}
    {bits : Array (Option Bool)} {pEnd : Nat}
    (h : parseWitBitsLine bs cnt pos = some (bits, pEnd)) :
    bits.size = cnt ∧ pEnd = pos + cnt + 1 ∧ pos < pEnd ∧ pEnd ≤ bs.length := by
  unfold parseWitBitsLine at h
  simp only [bind, Option.bind] at h
  cases ha : parseWitBitsAux bs cnt pos #[] with
  | none => simp [ha] at h
  | some p =>
    rcases p with ⟨b0, p1⟩
    simp only [ha] at h
    cases hc : parseCh bs p1 10 with
    | none => simp [hc] at h
    | some p2 =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hsz, hp1, _⟩ := parseWitBitsAux_props cnt pos #[] b0 p1 ha
      unfold parseCh at hc
      split at hc
      · split at hc
        · simp only [Option.some.injEq] at hc
          refine ⟨by simpa using hsz, by omega, by omega, by omega⟩
        · cases hc
      · cases hc

public theorem parseWitnessFramesAux_dot {bs : List UInt8} {I pos : Nat}
    {acc : Array (Array (Option Bool))}
    (hlt : pos < bs.length) (hdot : bs[pos] = 46) (hne : 0 < acc.size) :
    parseWitnessFramesAux bs I pos acc = some acc := by
  conv => lhs; unfold parseWitnessFramesAux
  have hne0 : (acc.size == 0) = false := beq_false_of_ne (by omega)
  simp [hlt, hdot, hne0]

public theorem parseWitnessFramesAux_step {bs : List UInt8} {I pos pos1 : Nat}
    {acc : Array (Array (Option Bool))} {bits : Array (Option Bool)}
    (hlt : pos < bs.length) (hndot : bs[pos] ≠ 46)
    (hline : parseWitBitsLine bs I pos = some (bits, pos1)) :
    parseWitnessFramesAux bs I pos acc =
      parseWitnessFramesAux bs I pos1 (acc.push bits) := by
  have hgt : pos < pos1 := (parseWitBitsLine_props hline).2.2.1
  have hnb : (bs[pos] == 46) = false := beq_false_of_ne hndot
  conv => lhs; unfold parseWitnessFramesAux
  simp [hlt, hnb, hline, hgt]

public theorem parseWitnessFramesAux_prefix {bs : List UInt8} {I : Nat} :
    ∀ d pos (acc frames : Array (Array (Option Bool))),
      d = bs.length - pos →
      parseWitnessFramesAux bs I pos acc = some frames →
      acc.size ≤ frames.size ∧ ∀ u < acc.size, frames[u]? = acc[u]? := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pos acc frames hd h
    unfold parseWitnessFramesAux at h
    split at h
    · rename_i hlt
      split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
      · cases hl : parseWitBitsLine bs I pos with
        | none => simp [hl] at h
        | some p =>
          rcases p with ⟨bits, pos1⟩
          simp only [hl] at h
          split at h
          · rename_i hgt
            obtain ⟨hle, hpfx⟩ := ih (bs.length - pos1) (by omega) pos1 (acc.push bits) frames rfl h
            refine ⟨by simp at hle; omega, fun u hu => ?_⟩
            rw [hpfx u (by simp; omega)]
            rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hu,
              Array.getElem_push_lt hu]
          · cases h
    · cases h

public theorem parseWitness19_of_stages {bs : List UInt8} {I L : Nat}
    {p1 p2 p3 p4 p5 p6 : Nat} {prop32 : UInt32}
    {init : Array (Option Bool)} {frames : Array (Array (Option Bool))}
    (hc1 : parseCh bs 0 49 = some p1)
    (hc2 : parseCh bs p1 10 = some p2)
    (hc3 : parseCh bs p2 98 = some p3)
    (hd : parseDec bs p3 = some (prop32, p4))
    (hc4 : parseCh bs p4 10 = some p5)
    (hInit : parseWitBitsLine bs L p5 = some (init, p6))
    (hFrames : parseWitnessFramesAux bs I p6 #[] = some frames) :
    parseWitness19 bs I L = some { prop := prop32.toNat, init := init, frames := frames } := by
  unfold parseWitness19
  simp only [bind, Option.bind]
  rw [hc1]; dsimp only
  rw [hc2]; dsimp only
  rw [hc3]; dsimp only
  rw [hd]; dsimp only
  rw [hc4]; dsimp only
  rw [hInit]; dsimp only
  rw [hFrames]

/-! ## 3. Byte-Level `wcEvalVals` & `AigerSeq.evalLit` Bridges -/

@[simp] public theorem wcBoolByte_eq_zero_iff (b : Bool) : wcBoolByte b = 0 ↔ b = false := by
  cases b <;> decide

@[simp] public theorem wcBoolByte_eq_one_iff (b : Bool) : wcBoolByte b = 1 ↔ b = true := by
  cases b <;> decide

public theorem wcBoolByte_xor (b neg : Bool) :
    wcBoolByte b ^^^ wcBoolByte neg = wcBoolByte (b ^^ neg) := by
  cases b <;> cases neg <;> decide

public theorem wcBoolByte_and (a b : Bool) :
    wcBoolByte a &&& wcBoolByte b = wcBoolByte (a && b) := by
  cases a <;> cases b <;> decide

@[simp] public theorem wcU32List_length (a : Array UInt32) :
    (wcU32List a).length = a.size := by
  simp [wcU32List]

@[simp] public theorem wcRstBytes_length (a : Array LatchReset) :
    (wcRstBytes a).length = a.size := by
  simp [wcRstBytes]

@[simp] public theorem wcBitsToBytes_length (a : Array (Option Bool)) :
    (wcBitsToBytes a).length = a.size := by
  simp [wcBitsToBytes]

@[simp] public theorem wcBitsVecBytes_length {n : Nat} (v : Bits n) :
    (wcBitsVecBytes v).length = n := by
  simp [wcBitsVecBytes]

private theorem flatMap_pair_len (xs : List (UInt32 × UInt32)) :
    (xs.flatMap fun (r1, r0) => [r1.toBitVec, r0.toBitVec]).length = 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨r1, r0⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

@[simp] public theorem wcAndsFlat_length (ands : Array (UInt32 × UInt32)) :
    (wcAndsFlat ands).length = 2 * ands.size := by
  unfold wcAndsFlat
  simpa using flatMap_pair_len ands.toList

public theorem wcAndsFlat_get_even {ands : Array (UInt32 × UInt32)} {j : Nat}
    (hj : j < ands.size) :
    (wcAndsFlat ands)[2 * j]'(by rw [wcAndsFlat_length]; omega) = ands[j].1.toBitVec := by
  unfold wcAndsFlat
  suffices h : ∀ (xs : List (UInt32 × UInt32)) (j : Nat) (hj : j < xs.length),
      (xs.flatMap fun (r1, r0) => [r1.toBitVec, r0.toBitVec])[2 * j]'(by
        rw [flatMap_pair_len]; omega) = xs[j].1.toBitVec by
    have hr := h ands.toList j (by simpa using hj)
    exact hr.trans (by simp [Array.getElem_toList])
  intro xs
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    rcases x with ⟨r1, r0⟩
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) = (2 * j + 1) + 1 from by omega, List.getElem_cons_succ]
      exact ih j (by simpa using hj)

public theorem wcAndsFlat_get_odd {ands : Array (UInt32 × UInt32)} {j : Nat}
    (hj : j < ands.size) :
    (wcAndsFlat ands)[2 * j + 1]'(by rw [wcAndsFlat_length]; omega) = ands[j].2.toBitVec := by
  unfold wcAndsFlat
  suffices h : ∀ (xs : List (UInt32 × UInt32)) (j : Nat) (hj : j < xs.length),
      (xs.flatMap fun (r1, r0) => [r1.toBitVec, r0.toBitVec])[2 * j + 1]'(by
        rw [flatMap_pair_len]; omega) = xs[j].2.toBitVec by
    have hr := h ands.toList j (by simpa using hj)
    exact hr.trans (by simp [Array.getElem_toList])
  intro xs
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    rcases x with ⟨r1, r0⟩
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) + 1 = ((2 * j + 1) + 1) + 1 from by omega, List.getElem_cons_succ]
      exact ih j (by simpa using hj)

@[simp] public theorem wcEvalVals_length (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L) :
    (wcEvalVals g inp st).length = g.M + 1 := by
  simp [wcEvalVals]

public theorem wcEvalVals_get (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
    {k : Nat} (hk : k < g.M + 1) :
    (wcEvalVals g inp st)[k]'(by rw [wcEvalVals_length]; exact hk) =
      wcBoolByte (g.toAig.evalNode (AigerSeq.aigEnv inp st) k) := by
  simp only [wcEvalVals, List.getElem_ofFn]

public theorem wcEvalVals_zero (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L) :
    (wcEvalVals g inp st)[0]'(by rw [wcEvalVals_length]; omega) = 0 := by
  rw [wcEvalVals_get g inp st (by omega), Aig.evalNode_zero]; rfl

public theorem wcEvalVals_pi (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
    {i : Nat} (hi : i < g.I) :
    (wcEvalVals g inp st)[1 + i]'(by rw [wcEvalVals_length]; unfold AigerSeq.M; omega) =
      wcBoolByte (inp ⟨i, hi⟩) := by
  rw [wcEvalVals_get g inp st (by unfold AigerSeq.M; omega)]
  rw [Aig.evalNode_atom g.toAig (AigerSeq.aigEnv inp st) (by omega)
    (by simp [AigerSeq.toAig]; omega)]
  unfold AigerSeq.aigEnv
  have h1 : 1 ≤ 1 + i ∧ 1 + i ≤ g.I := ⟨by omega, by omega⟩
  simp only [h1, and_self, ↓reduceDIte]
  exact congrArg wcBoolByte (congrArg inp (Fin.ext (by simp)))

public theorem wcEvalVals_latch (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
    {j : Nat} (hj : j < g.L) :
    (wcEvalVals g inp st)[g.I + 1 + j]'(by rw [wcEvalVals_length]; unfold AigerSeq.M; omega) =
      wcBoolByte (st ⟨j, hj⟩) := by
  rw [wcEvalVals_get g inp st (by unfold AigerSeq.M; omega)]
  rw [Aig.evalNode_atom g.toAig (AigerSeq.aigEnv inp st) (by omega)
    (by simp [AigerSeq.toAig]; omega)]
  unfold AigerSeq.aigEnv
  have h1 : ¬ (1 ≤ g.I + 1 + j ∧ g.I + 1 + j ≤ g.I) := by omega
  have h2 : g.I + 1 ≤ g.I + 1 + j ∧ g.I + 1 + j ≤ g.I + g.L := ⟨by omega, by omega⟩
  simp only [h1, ↓reduceDIte, h2, and_self]
  exact congrArg wcBoolByte (congrArg st (Fin.ext (by simp)))

public theorem u32_and1_byte (l : UInt32) :
    UInt8.ofBitVec ((l.toBitVec &&& 1#32).setWidth 8) = wcBoolByte ((l &&& 1) != 0) := by
  have hmod : (l.toNat % 2 = 0) ∨ (l.toNat % 2 = 1) := by omega
  have hand : (l &&& 1).toNat = l.toNat % 2 := by
    rw [UInt32.toNat_and]
    change l.toNat &&& 1 = l.toNat % 2
    exact Nat.and_one_is_mod l.toNat
  have hbv : ((l.toBitVec &&& 1#32).setWidth 8).toNat = l.toNat % 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, UInt32.toNat_toBitVec]
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod]
    omega
  rcases hmod with hm | hm
  · have hb : ((l &&& 1) != 0) = false := by
      rw [bne_eq_false_iff_eq]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& 1).toNat = 0; omega
    rw [hb]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((l.toBitVec &&& 1#32).setWidth 8).toNat = 0; omega
  · have hb : ((l &&& 1) != 0) = true := by
      rw [bne_iff_ne]
      intro heq
      have := congrArg UInt32.toNat heq
      change (l &&& 1).toNat = 0 at this; omega
    rw [hb]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((l.toBitVec &&& 1#32).setWidth 8).toNat = 1; omega

public theorem wcEvalVals_lit (g : AigerSeq) (inp : Bits g.I) (st : Bits g.L)
    {l : UInt32} (hl : (l >>> 1).toNat < g.M + 1) :
    ((wcEvalVals g inp st)[(l >>> 1).toNat]'(by rw [wcEvalVals_length]; exact hl)) ^^^
      UInt8.ofBitVec ((l.toBitVec &&& 1#32).setWidth 8) =
      wcBoolByte (g.evalLit inp st l) := by
  rw [wcEvalVals_get g inp st hl, u32_and1_byte, wcBoolByte_xor]
  rfl

public theorem wcEvalVals_and {g : AigerSeq} (hwf : g.Wf) (inp : Bits g.I) (st : Bits g.L)
    {j : Nat} (hj : j < g.A) :
    let r1 := (g.ands[j]'(by rw [hwf.ands_sz]; exact hj)).1
    let r0 := (g.ands[j]'(by rw [hwf.ands_sz]; exact hj)).2
    have h1 : (r1 >>> 1).toNat < g.M + 1 := by
      have := (hwf.ands_wf j (by rw [hwf.ands_sz]; exact hj)).1
      dsimp only [r1]; unfold AigerSeq.M; omega
    have h0 : (r0 >>> 1).toNat < g.M + 1 := by
      have := (hwf.ands_wf j (by rw [hwf.ands_sz]; exact hj)).2.1
      dsimp only [r0]; unfold AigerSeq.M; omega
    (wcEvalVals g inp st)[g.I + g.L + 1 + j]'(by rw [wcEvalVals_length]; unfold AigerSeq.M; omega) =
      (((wcEvalVals g inp st)[(r1 >>> 1).toNat]'(by rw [wcEvalVals_length]; exact h1)) ^^^
        UInt8.ofBitVec ((r1.toBitVec &&& 1#32).setWidth 8)) &&&
      (((wcEvalVals g inp st)[(r0 >>> 1).toNat]'(by rw [wcEvalVals_length]; exact h0)) ^^^
        UInt8.ofBitVec ((r0.toBitVec &&& 1#32).setWidth 8)) := by
  intro r1 r0 h1 h0
  rw [wcEvalVals_lit g inp st h1, wcEvalVals_lit g inp st h0, wcBoolByte_and]
  rw [wcEvalVals_get g inp st (by unfold AigerSeq.M; omega)]
  have hj' : j < g.toAig.nodes.size := by simp [AigerSeq.toAig, hwf.ands_sz, hj]
  have hgt := Aig.evalNode_gate (AigerSeq.toAig_wf hwf) (AigerSeq.aigEnv inp st) hj'
  simpa [AigerSeq.toAig, AigerSeq.evalLit, r1, r0] using congrArg wcBoolByte hgt

end LeanQbe.T.Examples.Cec.Witness.Proofs
