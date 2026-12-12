/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.CircuitLib.Aiger19
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Unified AIGER 1.0/1.9 Binary & ASCII Parsers, `CEC2` Converters & `RMAP1` Builder
  (`Cec.Seq.AigerUnify`, Readiness R13 / `P1-01` Gap 7)

Re-exports the unified `.aig` / `.aag` 1.0/1.9 decoders and symbol-table parser (`parseAag19`,
`parseAnyAiger19`, `AigerSymTable`, `parseAnyAiger19WithSyms`, `parseAnyAiger19_wf`) from
`CircuitLib.Aiger19`, and provides:
1. **3-Parser Binary Consolidation (`parseAigerSeq`, `parseAiger19`, `Arisca.parseAig`)**:
   `AriscaAigCanWf`, `Arisca.Aig.toAigerSeq`, `binaryAiger_three_parsers_unify`, and
   `arisca_parseAig_encode_roundtrip`.
2. **Verified `aig2cec2` Converters (`.aig`/`.aag` 1.0/1.9 Pair & Miter → `CEC2`)**:
   `aigerPairBytesToCec2` / `aigerMiterBytesToCec2` and soundness theorems.
3. **Verified `aig_rmap_gen` `RMAP1` Builder**:
   `RMapMatchMode`, `buildRMapBytesFromAiger`, and `parseRMap_buildRMapBytesFromAiger`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Cec.Seq.AigGrind

export LeanQbe.T.Examples.CircuitLib.Aiger19
  (parseAag19 parseAnyAiger19WithPos parseAnyAiger19
   parseAigerSymTable parseAnyAiger19WithSyms
   parseAag19_wf parseAnyAiger19WithPos_wf parseAnyAiger19_wf
   parseAnyAiger19_of_withSyms parseAnyAiger19_of_parseAiger19)

/-! ## 1. Consolidation of the 3 Binary AIGER Parsers -/

/-- Canonical combinational binary AIGER well-formedness on `Arisca.Aig` (`ands[j] = (r0, r1)`
with `r1 ≤ r0 < 2 * (I + 1 + j)`). -/
public structure AriscaAigCanWf (ga : Arisca.Aig) : Prop where
  m_le : ga.M ≤ aigerMaxM
  m_eq : ga.M = ga.I + ga.ands.length
  outs_bd : ∀ o ∈ ga.outs, o ≤ 2 * ga.M + 1
  gates_wf : ∀ j (hj : j < ga.ands.length),
    ga.ands[j].1 / 2 < ga.I + 1 + j ∧
    ga.ands[j].2 / 2 < ga.I + 1 + j ∧
    ga.ands[j].2 ≤ ga.ands[j].1

/-- Canonical embedding of `Arisca.Aig` back into combinational `AigerSeq` (`L = 0`). -/
@[expose] public def _root_.LeanQbe.T.Examples.Arisca.Aig.toAigerSeq (ga : Arisca.Aig) :
    AigerSeq where
  I := ga.I
  L := 0
  O := ga.outs.length
  A := ga.ands.length
  latchNext := #[]
  latchReset := #[]
  outs := (ga.outs.map UInt32.ofNat).toArray
  ands := (ga.ands.map fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0)).toArray

private theorem toArisca_canWf {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) :
    AriscaAigCanWf g.toArisca := by
  refine ⟨hwf.m_le, ?_, ?_, ?_⟩
  · dsimp only [AigerSeq.toArisca, AigerSeq.M]
    rw [List.length_map, Array.length_toList, hwf.ands_sz, hL]; omega
  · intro o ho
    dsimp only [AigerSeq.toArisca] at ho ⊢
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hu)
    exact hwf.outs_bd j hj
  · intro j hj
    dsimp only [AigerSeq.toArisca] at hj ⊢
    rw [List.length_map, Array.length_toList] at hj
    have hw := hwf.ands_wf j hj
    rw [AigGrind.u32_lsr1_toNat, AigGrind.u32_lsr1_toNat, hL, Nat.add_zero] at hw
    simpa using ⟨hw.2.1, hw.1, hw.2.2⟩

private theorem toAigerSeq_wf {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga) :
    ga.toAigerSeq.Wf := by
  have hM32 : 2 * ga.M + 1 < 2 ^ 32 := by
    have := hcw.m_le; unfold aigerMaxM at this; omega
  have hM_eq : ga.toAigerSeq.M = ga.M := by
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.M]; rw [hcw.m_eq]; omega
  refine ⟨by rw [hM_eq]; exact hcw.m_le, rfl, rfl,
    by simp [Arisca.Aig.toAigerSeq], by simp [Arisca.Aig.toAigerSeq],
    fun _ hi => by simp [Arisca.Aig.toAigerSeq] at hi, ?_, ?_⟩
  · intro j hj
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.M] at hj ⊢
    rw [List.size_toArray, List.length_map] at hj
    have hm_eq := hcw.m_eq
    have ho_bd := hcw.outs_bd ga.outs[j] (List.getElem_mem hj)
    simp only [List.getElem_toArray, List.getElem_map]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj
    dsimp only [Arisca.Aig.toAigerSeq] at hj ⊢
    rw [List.size_toArray, List.length_map] at hj
    have hg := hcw.gates_wf j hj
    have hm_eq := hcw.m_eq
    simp only [List.getElem_toArray, List.getElem_map]
    rw [AigGrind.u32_lsr1_toNat, AigGrind.u32_lsr1_toNat, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero]
    exact ⟨hg.2.1, hg.1, hg.2.2⟩

private theorem toAigerSeq_toArisca {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) :
    g.toArisca.toAigerSeq = g := by
  have hln : g.latchNext = #[] := Array.eq_empty_of_size_eq_zero (hwf.latchNext_sz.trans hL)
  have hlr : g.latchReset = #[] := Array.eq_empty_of_size_eq_zero (hwf.latchReset_sz.trans hL)
  have hout : ((g.outs.toList.map UInt32.toNat).map UInt32.ofNat).toArray = g.outs :=
    Array.toList_inj.mp (by simp [List.map_map, Function.comp_def, UInt32.ofNat_toNat])
  have hand : (((g.ands.toList.map fun (a, b) => (b.toNat, a.toNat)).map
      fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0))).toArray = g.ands :=
    Array.toList_inj.mp (by simp [List.map_map, Function.comp_def, UInt32.ofNat_toNat])
  have hO : g.outs.toList.length = g.O := by simpa using hwf.outs_sz
  have hA : g.ands.toList.length = g.A := by simpa using hwf.ands_sz
  cases g with
  | mk I L O A lnxt lrst outs ands =>
    dsimp only [AigerSeq.toArisca, Arisca.Aig.toAigerSeq] at hL hln hlr hout hand hO hA ⊢
    simp only [List.length_map, hO, hA, hL, hln, hlr, hout, hand]

private theorem toArisca_toAigerSeq {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga) :
    ga.toAigerSeq.toArisca = ga := by
  have hM32 : 2 * ga.M + 1 < 2 ^ 32 := by
    have := hcw.m_le; unfold aigerMaxM at this; omega
  have hout : (ga.outs.map UInt32.ofNat).map UInt32.toNat = ga.outs := by
    apply List.ext_getElem (by simp); intro j hj1 _
    simp only [List.length_map] at hj1; simp only [List.getElem_map]
    have hbd := hcw.outs_bd ga.outs[j] (List.getElem_mem hj1)
    change (UInt32.ofNat ga.outs[j]).toNat = ga.outs[j]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hand : ((ga.ands.map fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0)).map
      fun (a, b) => (b.toNat, a.toNat)) = ga.ands := by
    apply List.ext_getElem (by simp); intro j hj1 _
    simp only [List.length_map] at hj1
    have hg := hcw.gates_wf j hj1; have hm_eq := hcw.m_eq
    have hr0_32 : ga.ands[j].1 < 2 ^ 32 := by omega
    have hr1_32 : ga.ands[j].2 < 2 ^ 32 := by omega
    simp only [List.getElem_map]
    rcases hgj : ga.ands[j] with ⟨r0, r1⟩
    rw [hgj] at hr0_32 hr1_32
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr0_32, Nat.mod_eq_of_lt hr1_32]
  cases ga with
  | mk m i outs gates =>
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.toArisca, AigerSeq.M] at hout hand ⊢
    have hm : i + 0 + gates.length = m := by have := hcw.m_eq; dsimp only at this; omega
    simp only [hm, hout, hand]

/-- Master 3-way binary AIGER parser consolidation theorem: any combinational (`L = 0`) 5-field
binary AIGER file accepted by `parseAigerSeq` is simultaneously accepted by `parseAiger19` and
`Arisca.parseAig`, with canonical `CanWf` and round-trip `g.toArisca.toAigerSeq = g`. -/
public theorem binaryAiger_three_parsers_unify {bs : List UInt8} {g : AigerSeq}
    (hp : parseAigerSeq bs = some g) (hL : g.L = 0) :
    g.Wf ∧
    parseAiger19 bs = some (Aiger19.ofSeq g) ∧
    Arisca.parseAig (bs.map UInt8.toNat) = some g.toArisca ∧
    AriscaAigCanWf g.toArisca ∧
    g.toArisca.toAigerSeq = g := by
  have hwf := parseAigerSeq_wf hp
  exact ⟨hwf, parseAiger19_of_parseAigerSeq hp, parseAig_of_parseAigerSeq hp hL,
    toArisca_canWf hwf hL, toAigerSeq_toArisca hwf hL⟩

/-- Canonical binary AIGER encoder round-trip directly on `Arisca.Aig`. -/
public theorem arisca_parseAig_encode_roundtrip {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga)
    (hO : ga.outs.length < 2 ^ 32) :
    Arisca.parseAig ((encodeAigerSeq ga.toAigerSeq).map UInt8.toNat) = some ga := by
  have hwf := toAigerSeq_wf hcw
  have hp := arisca_parseAig_encodeAigerSeq hwf rfl hO
  rwa [toArisca_toAigerSeq hcw] at hp

/-! ## 2. Verified `aig2cec2` Converters (Pair & Single-Miter → `CEC2`) -/

private def emptyCombRMap : RMap where
  entries := #[]
  piConsts := []

private theorem emptyCombRMap_wf (I0 : Nat) : emptyCombRMap.Wf I0 0 0 where
  entries_sz := rfl
  entries_bd := fun _ hi => by simp [emptyCombRMap] at hi
  pi_bd := fun _ hc => by simp [emptyCombRMap] at hc
  pi_sorted := List.Pairwise.nil

private def constCombAiger (I O : Nat) (invertOuts : Bool) : AigerSeq where
  I := I
  L := 0
  O := O
  A := 0
  latchNext := #[]
  latchReset := #[]
  outs := Array.replicate O (if invertOuts then 1 else 0)
  ands := #[]

private theorem constCombAiger_wf {I O : Nat} (hI : I ≤ aigerMaxM) (invertOuts : Bool) :
    (constCombAiger I O invertOuts).Wf where
  m_le := by dsimp only [constCombAiger, AigerSeq.M]; unfold aigerMaxM at hI; omega
  latchNext_sz := rfl
  latchReset_sz := rfl
  outs_sz := by simp [constCombAiger]
  ands_sz := rfl
  latchNext_bd := fun _ hi => by simp [constCombAiger] at hi
  outs_bd := fun j hj => by
    dsimp only [constCombAiger, AigerSeq.M] at hj ⊢
    rw [Array.getElem_replicate]; cases invertOuts <;> simp <;> omega
  ands_wf := fun _ hi => by simp [constCombAiger] at hi

private theorem constCombAiger_evalComb (I O : Nat) (invertOuts : Bool) (iv : Nat → Bool) :
    (constCombAiger I O invertOuts).evalComb iv = List.replicate O invertOuts := by
  apply List.ext_getElem (by simp [AigerSeq.evalComb, constCombAiger])
  intro j hj1 _
  simp only [AigerSeq.evalComb, constCombAiger, List.length_ofFn] at hj1
  simp only [AigerSeq.evalComb, constCombAiger, List.getElem_ofFn, List.getElem_replicate]
  rw [aig_array_getD_eq_getElem (by simp [hj1]), Array.getElem_replicate]
  unfold AigerSeq.evalLit
  cases invertOuts <;> simp [Aig.evalLit_zero, Aig.evalLit_one]

private def aigerPairToCecProb (g0 g1 : Aiger19) : Option CecProb :=
  if g0.base.L == 0 && g1.base.L == 0 && g0.cons.size == 0 && g1.cons.size == 0 &&
      decide (1 ≤ g0.base.O) && decide (1 ≤ g1.base.O) then
    buildStepMiterProb g0.base g1.base emptyCombRMap
  else
    none

/-- Convert two `.aig`/`.aag` 1.0/1.9 byte buffers into canonical `CEC2` bytes. -/
public def aigerPairBytesToCec2 (bs0 bs1 : List UInt8) : Option (List UInt8) := do
  let g0 ← parseAnyAiger19 bs0
  let g1 ← parseAnyAiger19 bs1
  let prob ← aigerPairToCecProb g0 g1
  some (encodeCecProbOf prob)

private def aigerMiterToCecProb (g : Aiger19) (invertOuts : Bool := false) : Option CecProb :=
  if g.base.L == 0 && g.cons.size == 0 && decide (1 ≤ g.base.O) then
    buildStepMiterProb g.base (constCombAiger g.base.I g.base.O invertOuts) emptyCombRMap
  else
    none

/-- Convert a single `.aig`/`.aag` 1.0/1.9 miter byte buffer into canonical `CEC2` bytes. -/
public def aigerMiterBytesToCec2 (bs : List UInt8) (invertOuts : Bool := false) :
    Option (List UInt8) := do
  let g ← parseAnyAiger19 bs
  let prob ← aigerMiterToCecProb g invertOuts
  some (encodeCecProbOf prob)

private theorem aigerPairToCecProb_wf {g0 g1 : Aiger19} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {p : CecProb} (hp : aigerPairToCecProb g0 g1 = some p) :
    g0.base.L = 0 ∧ g1.base.L = 0 ∧ g0.cons.size = 0 ∧ g1.cons.size = 0 ∧ ProbWf p := by
  unfold aigerPairToCecProb at hp
  split at hp
  · next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hL0 : g0.base.L = 0 := hok.1.1.1.1.1
    have hL1 : g1.base.L = 0 := hok.1.1.1.1.2
    have hrm : emptyCombRMap.Wf g0.base.I g0.base.L g1.base.L := by
      rw [hL0, hL1]; exact emptyCombRMap_wf g0.base.I
    exact ⟨hL0, hL1, hok.1.1.1.2, hok.1.1.2,
      buildStepMiterProb_wf hwf0.base_wf hwf1.base_wf hrm hp⟩
  · simp at hp

/-- End-to-end soundness + `parseCecProb` round-trip for `aigerPairBytesToCec2`. -/
public theorem aigerPairBytesToCec2_sound {bs0 bs1 cecBs : List UInt8}
    (hconv : aigerPairBytesToCec2 bs0 bs1 = some cecBs) :
    ∃ (g0 g1 : Aiger19) (p : CecProb),
      parseAnyAiger19 bs0 = some g0 ∧
      parseAnyAiger19 bs1 = some g1 ∧
      parseCecProb cecBs = some p ∧
      ProbWf p ∧
      g0.base.L = 0 ∧ g1.base.L = 0 ∧ g0.cons.size = 0 ∧ g1.cons.size = 0 ∧
      (MiterEquiv p.toMiter →
        g0.base.I = g1.base.I ∧ g0.base.O = g1.base.O ∧
        ∀ iv : Nat → Bool, g0.base.evalComb iv = g1.base.evalComb iv) := by
  unfold aigerPairBytesToCec2 at hconv; simp only [bind, Option.bind] at hconv
  rcases h0 : parseAnyAiger19 bs0 with _ | g0; · simp [h0] at hconv
  simp only [h0] at hconv
  rcases h1 : parseAnyAiger19 bs1 with _ | g1; · simp [h1] at hconv
  simp only [h1] at hconv
  rcases hp : aigerPairToCecProb g0 g1 with _ | p; · simp [hp] at hconv
  simp only [hp, Option.some.injEq] at hconv; subst hconv
  have hwf0 := parseAnyAiger19_wf h0; have hwf1 := parseAnyAiger19_wf h1
  obtain ⟨hL0, hL1, hC0, hC1, hpwf⟩ := aigerPairToCecProb_wf hwf0 hwf1 hp
  unfold aigerPairToCecProb at hp
  split at hp
  · have hrm : emptyCombRMap.Wf g0.base.I g0.base.L g1.base.L := by
      rw [hL0, hL1]; exact emptyCombRMap_wf g0.base.I
    refine ⟨g0, g1, p, rfl, rfl, parseCecProb_encodeCecProbOf hpwf, hpwf,
      hL0, hL1, hC0, hC1, fun hm => ?_⟩
    exact aigPair_comb_equiv hwf0.base_wf hwf1.base_wf hrm hL0 hL1 rfl hp hm
  · simp at hp

/-- End-to-end soundness + `parseCecProb` round-trip for `aigerMiterBytesToCec2`. -/
public theorem aigerMiterBytesToCec2_sound {bs cecBs : List UInt8} {invertOuts : Bool}
    (hconv : aigerMiterBytesToCec2 bs invertOuts = some cecBs) :
    ∃ (g : Aiger19) (p : CecProb),
      parseAnyAiger19 bs = some g ∧
      parseCecProb cecBs = some p ∧
      ProbWf p ∧
      g.base.L = 0 ∧ g.cons.size = 0 ∧
      (MiterEquiv p.toMiter →
        ∀ iv : Nat → Bool, g.base.evalComb iv = List.replicate g.base.O invertOuts) := by
  unfold aigerMiterBytesToCec2 at hconv; simp only [bind, Option.bind] at hconv
  rcases hg : parseAnyAiger19 bs with _ | g; · simp [hg] at hconv
  simp only [hg] at hconv
  rcases hp : aigerMiterToCecProb g invertOuts with _ | p; · simp [hp] at hconv
  simp only [hp, Option.some.injEq] at hconv; subst hconv
  have hwf := parseAnyAiger19_wf hg
  unfold aigerMiterToCecProb at hp
  split at hp
  · next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hL : g.base.L = 0 := hok.1.1; have hC : g.cons.size = 0 := hok.1.2
    have hI_le : g.base.I ≤ aigerMaxM := by
      have hm := hwf.base_wf.m_le; unfold AigerSeq.M at hm; unfold aigerMaxM; omega
    have hwfc := constCombAiger_wf (O := g.base.O) hI_le invertOuts
    have hrm :
        emptyCombRMap.Wf g.base.I g.base.L (constCombAiger g.base.I g.base.O invertOuts).L := by
      rw [hL]; exact emptyCombRMap_wf g.base.I
    have hpwf := buildStepMiterProb_wf hwf.base_wf hwfc hrm hp
    refine ⟨g, p, rfl, parseCecProb_encodeCecProbOf hpwf, hpwf, hL, hC, fun hm iv => ?_⟩
    have heq := (aigPair_comb_equiv hwf.base_wf hwfc hrm hL rfl rfl hp hm).2.2 iv
    rwa [constCombAiger_evalComb] at heq
  · simp at hp

/-! ## 3. Verified `aig_rmap_gen` `RMAP1` Builder -/

/-- Latch matching mode mirroring `aig_rmap_gen.py --match-mode`. -/
public inductive RMapMatchMode where
  | auto
  | byName
  | byOrder
  deriving DecidableEq, Repr

private def uniqueSymNames : List (Nat × List UInt8) → Bool
  | [] => true
  | (_, nm) :: rest => !(rest.any fun p => p.2 == nm) && uniqueSymNames rest

private def insertPiConstSorted (pi : Nat) (b : Bool) :
    List (Nat × Bool) → Option (List (Nat × Bool))
  | [] => some [(pi, b)]
  | (p, v) :: rest =>
    if pi < p then some ((pi, b) :: (p, v) :: rest)
    else if pi == p then
      if b == v then some ((p, v) :: rest) else none
    else
      match insertPiConstSorted pi b rest with
      | none => none
      | some rest' => some ((p, v) :: rest')

private def buildPiConstsSorted (I0 I1 : Nat) :
    List (Nat × Bool) → List (Nat × Bool) → Option (List (Nat × Bool))
  | [], acc => some acc
  | (pi, b) :: rest, acc =>
    if pi < I0 && pi < I1 then
      match insertPiConstSorted pi b acc with
      | none => none
      | some acc' => buildPiConstsSorted I0 I1 rest acc'
    else
      none

private def validateLatchOverrides (L0 L1 : Nat) :
    List (Nat × RMapEntry) → List (Nat × RMapEntry) → Option (List (Nat × RMapEntry))
  | [], acc => some acc
  | (idx, ent) :: rest, acc =>
    let entOk := match ent with | .goldBit g _ => decide (g < L0) | _ => true
    if idx < L1 && entOk then
      match acc.find? (fun p => p.1 == idx) with
      | some (_, prev) =>
        if prev == ent then validateLatchOverrides L0 L1 rest acc else none
      | none => validateLatchOverrides L0 L1 rest ((idx, ent) :: acc)
    else
      none

private def buildLatchEntriesGo (L0 : Nat) (useNames allowFree : Bool)
    (goldSyms implSyms : List (Nat × List UInt8)) (ovs : List (Nat × RMapEntry)) :
    Nat → Nat → Array RMapEntry → Option (Array RMapEntry)
  | 0, _, acc => some acc
  | rem + 1, lIdx, acc =>
    match ovs.find? (fun p => p.1 == lIdx) with
    | some (_, ent) =>
      match ent with
      | .goldBit g inv =>
        if g < L0 then buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push (.goldBit g inv))
        else none
      | .constVal v =>
        buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
          (lIdx + 1) (acc.push (.constVal v))
      | .free =>
        buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
          (lIdx + 1) (acc.push .free)
    | none =>
      if useNames then
        match implSyms.find? (fun p => p.1 == lIdx) with
        | none =>
          if allowFree then
            buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
              (lIdx + 1) (acc.push .free)
          else none
        | some (_, nm) =>
          match goldSyms.find? (fun p => p.2 == nm) with
          | some (gIdx, _) =>
            if gIdx < L0 then
              buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
                (lIdx + 1) (acc.push (.goldBit gIdx false))
            else none
          | none =>
            if allowFree then
              buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
                (lIdx + 1) (acc.push .free)
            else none
      else
        if lIdx < L0 then
          buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push (.goldBit lIdx false))
        else if allowFree then
          buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push .free)
        else
          none

private def rmapUseNames (mode : RMapMatchMode) (goldSyms implSyms : AigerSymTable) : Bool :=
  match mode with
  | .byName => true
  | .byOrder => false
  | .auto => !goldSyms.latchNames.isEmpty && !implSyms.latchNames.isEmpty

private def buildRMapVerified (I0 L0 O0 I1 L1 O1 : Nat)
    (goldSyms implSyms : AigerSymTable)
    (mode : RMapMatchMode := .auto)
    (allowFreeImpl : Bool := false)
    (latchOverrides : List (Nat × RMapEntry) := [])
    (piOverrides : List (Nat × Bool) := []) : Option RMap :=
  if O0 == O1 && decide (L0 ≤ 0x7FFFFFFE) then
    let useNames := rmapUseNames mode goldSyms implSyms
    if useNames && (!uniqueSymNames goldSyms.latchNames || !uniqueSymNames implSyms.latchNames) then
      none
    else do
      let ovs ← validateLatchOverrides L0 L1 latchOverrides []
      let entries ← buildLatchEntriesGo L0 useNames allowFreeImpl
        goldSyms.latchNames implSyms.latchNames ovs L1 0 #[]
      let pcs ← buildPiConstsSorted I0 I1 piOverrides []
      some { entries := entries, piConsts := pcs }
  else
    none

/-- End-to-end verified `.aig`/`.aag` pair → `RMAP1` byte generator. -/
public def buildRMapBytesFromAiger (bs0 bs1 : List UInt8)
    (mode : RMapMatchMode := .auto)
    (allowFreeImpl : Bool := false)
    (latchOverrides : List (Nat × RMapEntry) := [])
    (piOverrides : List (Nat × Bool) := []) : Option (List UInt8) := do
  let (g0, syms0) ← parseAnyAiger19WithSyms bs0
  let (g1, syms1) ← parseAnyAiger19WithSyms bs1
  if decide (g0.base.I ≤ 2 ^ 32) && decide (g1.base.L < 2 ^ 32) &&
      decide (piOverrides.length < 2 ^ 32) then
    let rm ← buildRMapVerified g0.base.I g0.base.L g0.base.O g1.base.I g1.base.L g1.base.O
      syms0 syms1 mode allowFreeImpl latchOverrides piOverrides
    some (encodeRMapFull rm)
  else
    none

private theorem insertPiConstSorted_mem {pi : Nat} {b : Bool} {xs ys : List (Nat × Bool)}
    (h : insertPiConstSorted pi b xs = some ys) :
    ∀ c ∈ ys, c = (pi, b) ∨ c ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [insertPiConstSorted, Option.some.injEq] at h; subst h
    intro c hc; simp only [List.mem_singleton] at hc; exact Or.inl hc
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩; unfold insertPiConstSorted at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro c hc; rcases List.mem_cons.mp hc with rfl | hmem; · exact Or.inl rfl
      · exact Or.inr hmem
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; intro c hc; exact Or.inr hc
        · simp at h
      · rcases hi : insertPiConstSorted pi b tl with _ | tl'; · simp [hi] at h
        simp only [hi, Option.some.injEq] at h; subst h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih hi c hmem with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ htl)

private theorem insertPiConstSorted_sorted {pi : Nat} {b : Bool} :
    ∀ {xs ys : List (Nat × Bool)},
      (xs.map Prod.fst).Pairwise (· < ·) →
      insertPiConstSorted pi b xs = some ys →
      (ys.map Prod.fst).Pairwise (· < ·) ∧ ys.length ≤ xs.length + 1
  | [], ys, _, h => by simp only [insertPiConstSorted, Option.some.injEq] at h; subst h; simp
  | (p, v) :: tl, ys, hpw, h => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    unfold insertPiConstSorted at h
    by_cases hlt : pi < p
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨?_, by simp⟩
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hpw.1, hpw.2⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hlt
      · exact Nat.lt_trans hlt (hpw.1 x hxtl)
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq : pi == p
      · simp only [heq, ↓reduceIte] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact ⟨List.pairwise_cons.mpr hpw, by simp⟩
        · simp at h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        have hgt : p < pi := by simp only [beq_iff_eq] at heq; omega
        rcases hi : insertPiConstSorted pi b tl with _ | tl'; · simp [hi] at h
        simp only [hi, Option.some.injEq] at h; subst h
        obtain ⟨hpw', hlen'⟩ := insertPiConstSorted_sorted hpw.2 hi
        refine ⟨?_, by simp; omega⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpw'⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        rcases insertPiConstSorted_mem hi c hc with rfl | hmem
        · exact hgt
        · exact hpw.1 c.1 (List.mem_map_of_mem hmem)

private theorem buildPiConstsSorted_wf {I0 I1 : Nat} :
    ∀ (ovs acc res : List (Nat × Bool)),
      (∀ c ∈ acc, c.1 < I0) →
      (acc.map Prod.fst).Pairwise (· < ·) →
      buildPiConstsSorted I0 I1 ovs acc = some res →
      (∀ c ∈ res, c.1 < I0) ∧ (res.map Prod.fst).Pairwise (· < ·) ∧
      res.length ≤ acc.length + ovs.length
  | [], acc, res, hbd, hpw, h => by
    simp only [buildPiConstsSorted, Option.some.injEq] at h; subst h; exact ⟨hbd, hpw, by simp⟩
  | (pi, b) :: rest, acc, res, hbd, hpw, h => by
    unfold buildPiConstsSorted at h
    split at h
    · next hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hi : insertPiConstSorted pi b acc with _ | acc'; · simp [hi] at h
      simp only [hi] at h
      obtain ⟨hpw', _⟩ := insertPiConstSorted_sorted hpw hi
      have hbd' : ∀ c ∈ acc', c.1 < I0 := fun c hc => by
        rcases insertPiConstSorted_mem hi c hc with rfl | hmem
        · exact hok.1
        · exact hbd c hmem
      obtain ⟨r1, r2, r3⟩ := buildPiConstsSorted_wf rest acc' res hbd' hpw' h
      exact ⟨r1, r2, by simp only [List.length_cons]; omega⟩
    · simp at h

private theorem buildLatchEntriesGo_wf {L0 : Nat} {useNames allowFree : Bool}
    {goldSyms implSyms : List (Nat × List UInt8)} {ovs : List (Nat × RMapEntry)} :
    ∀ (rem lIdx : Nat) (acc res : Array RMapEntry),
      (∀ i (hi : i < acc.size), match acc[i] with | .goldBit idx _ => idx < L0 | _ => True) →
      buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem lIdx acc = some res →
      res.size = acc.size + rem ∧
      (∀ i (hi : i < res.size), match res[i] with | .goldBit idx _ => idx < L0 | _ => True)
  | 0, _, acc, res, hbd, h => by
    simp only [buildLatchEntriesGo, Option.some.injEq] at h; subst h; exact ⟨rfl, hbd⟩
  | rem + 1, lIdx, acc, res, hbd, h => by
    have step (e : RMapEntry) (he : match e with | .goldBit idx _ => idx < L0 | _ => True)
        (h' : buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem (lIdx + 1)
          (acc.push e) = some res) :
        res.size = acc.size + (rem + 1) ∧
          ∀ i (hi : i < res.size), match res[i] with | .goldBit idx _ => idx < L0 | _ => True := by
      obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1) (acc.push e) res (fun i hi => by
        by_cases hlt : i < acc.size <;> simp only [Array.getElem_push, hlt, ↓reduceDIte]
        · exact hbd i hlt
        · exact he) h'
      exact ⟨by simp at hs; omega, hb⟩
    unfold buildLatchEntriesGo at h
    rcases hf : ovs.find? (fun p => p.1 == lIdx) with _ | ⟨_, ent⟩ <;> simp only [hf] at h
    · split at h
      · rcases hi : implSyms.find? (fun p => p.1 == lIdx) with _ | ⟨_, nm⟩ <;> simp only [hi] at h
        · split at h; · exact step .free trivial h
          · contradiction
        · rcases hg : goldSyms.find? (fun p => p.2 == nm) with _ | ⟨gIdx, _⟩ <;> simp only [hg] at h
          · split at h; · exact step .free trivial h
            · contradiction
          · split at h; · exact step (.goldBit gIdx false) ‹_› h
            · contradiction
      · split at h; · exact step (.goldBit lIdx false) ‹_› h
        · split at h; · exact step .free trivial h
          · contradiction
    · cases ent with
      | goldBit g inv =>
        dsimp only at h; split at h; · exact step (.goldBit g inv) ‹_› h
        · contradiction
      | constVal v => exact step (.constVal v) trivial h
      | free => exact step .free trivial h

private theorem buildRMapVerified_wf {I0 L0 O0 I1 L1 O1 : Nat}
    {goldSyms implSyms : AigerSymTable} {mode : RMapMatchMode} {allowFreeImpl : Bool}
    {latchOverrides : List (Nat × RMapEntry)} {piOverrides : List (Nat × Bool)} {rm : RMap}
    (h : buildRMapVerified I0 L0 O0 I1 L1 O1 goldSyms implSyms mode allowFreeImpl
      latchOverrides piOverrides = some rm) :
    O0 = O1 ∧ L0 ≤ 0x7FFFFFFE ∧ rm.Wf I0 L0 L1 ∧ rm.piConsts.length ≤ piOverrides.length := by
  unfold buildRMapVerified at h
  split at h <;> try contradiction
  next hok =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  dsimp only at h
  split at h; · contradiction
  simp only [bind, Option.bind] at h
  rcases hov : validateLatchOverrides L0 L1 latchOverrides [] with _ | ovs <;> simp only [hov] at h
  · contradiction
  rcases hent : buildLatchEntriesGo L0 (rmapUseNames mode goldSyms implSyms) allowFreeImpl
      goldSyms.latchNames implSyms.latchNames ovs L1 0 #[] with _ | entries <;>
    simp only [hent] at h; · contradiction
  rcases hpi : buildPiConstsSorted I0 I1 piOverrides [] with _ | pcs <;>
    simp only [hpi, Option.some.injEq] at h; · contradiction
  subst h
  obtain ⟨hsz, hbd⟩ := buildLatchEntriesGo_wf L1 0 #[] entries (fun _ hx => by simp at hx) hent
  obtain ⟨hp_bd, hp_pw, hp_len⟩ := buildPiConstsSorted_wf piOverrides [] pcs
    (fun _ hx => by simp at hx) List.Pairwise.nil hpi
  exact ⟨hok.1, hok.2, ⟨by simpa using hsz, hbd, hp_bd, hp_pw⟩, by simpa using hp_len⟩

/-- End-to-end `RMAP1` generator round-trip: `buildRMapBytesFromAiger` produces valid `RMAP1`
bytes that `parseRMap` decodes back to a `Wf` `RMap` on `(g0.base.I, g0.base.L, g1.base.L)`. -/
public theorem parseRMap_buildRMapBytesFromAiger {bs0 bs1 rmapBs : List UInt8}
    {mode : RMapMatchMode} {allowFreeImpl : Bool}
    {latchOverrides : List (Nat × RMapEntry)} {piOverrides : List (Nat × Bool)}
    (h : buildRMapBytesFromAiger bs0 bs1 mode allowFreeImpl latchOverrides piOverrides =
      some rmapBs) :
    ∃ (g0 g1 : Aiger19) (rm : RMap),
      parseAnyAiger19 bs0 = some g0 ∧
      parseAnyAiger19 bs1 = some g1 ∧
      g0.Wf ∧ g1.Wf ∧
      rm.Wf g0.base.I g0.base.L g1.base.L ∧
      parseRMap rmapBs g0.base.I g0.base.L g1.base.L = some rm := by
  unfold buildRMapBytesFromAiger at h; simp only [bind, Option.bind] at h
  rcases hs0 : parseAnyAiger19WithSyms bs0 with _ | ⟨g0, syms0⟩ <;> simp only [hs0] at h
  · contradiction
  rcases hs1 : parseAnyAiger19WithSyms bs1 with _ | ⟨g1, syms1⟩ <;> simp only [hs1] at h
  · contradiction
  split at h <;> try contradiction
  next hbds =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbds
  rcases hrm : buildRMapVerified g0.base.I g0.base.L g0.base.O g1.base.I g1.base.L g1.base.O
      syms0 syms1 mode allowFreeImpl latchOverrides piOverrides with _ | rm <;>
    simp only [hrm, Option.some.injEq] at h; · contradiction
  subst h
  obtain ⟨_, hL0_bd, hrm_wf, hpi_len⟩ := buildRMapVerified_wf hrm
  exact ⟨g0, g1, rm, parseAnyAiger19_of_withSyms hs0, parseAnyAiger19_of_withSyms hs1,
    parseAnyAiger19_wf (parseAnyAiger19_of_withSyms hs0),
    parseAnyAiger19_wf (parseAnyAiger19_of_withSyms hs1), hrm_wf,
    parseRMap_encodeRMapFull hrm_wf hbds.1.1 hL0_bd hbds.1.2 (Nat.lt_of_le_of_lt hpi_len hbds.2)⟩

end LeanQbe.T.Examples.Cec.Seq
