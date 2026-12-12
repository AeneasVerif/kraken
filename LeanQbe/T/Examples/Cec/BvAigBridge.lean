/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.BvAigBlast


/-!
# Certified `BVP1` → `Aig` / `CEC2` / Binary `AIGER` Bridge & Kernel FRAIG Verifier
  (`Cec.BvAigBridge`, Readiness R13 / `P1-01` Gap 5 & `T2a`)

Provides one shared certified `<= std3` bitblasting and proof-checking bridge from `BVP1` word
programs (`BVProg.parseWords ws = some e`) to:
1. **`blastWordsToMiter` & `blastWordsToCecProb`**: `HashMap`-free, `@[expose]` DAG bitblaster
   over all 32 `BVP1` opcodes using `BVProg.RadixTree`, emitting multi-output `w`-bit miters for
   `not (lhs == rhs)` and single-output `[(root, 0)]` miters for general formulas.
2. **Zero-Custom-Axiom Kernel FRAIG + DPLL Verifier (`verifyCecFraig` / `verifyBvpFraig`)**:
   `RadixTree`-backed (`0` `WellFounded.fix`, `0` `dirtyMap`) `CEH2`-equivalent FRAIG proof
   checker proving `unsat_of_verifyBvpFraig` (`<= std3`, `0` solver axioms!).
3. **Native `cec_check_bytes` Bridge (`unsat_of_bvp_cec_prob` / `unsat_of_bvp_cec_words`)**:
   connects `parseCecProb (encodeCecProbOf p)` + `MiterEquiv` to `e.Unsat` without
   `_leanqbe.bv_solve.ax`.
4. **Shared `T2a` `arisca_check_bytes` Bridge (`blastWordsToAigerMiter` /
   `unsat_of_bvp_arisca_miter` / `unsat_of_bvp_arisca_words`)**: connects canonical binary AIGER
   `encodeAigerSeq` + `Arisca.parseAig` + `ariscaCircuitProp 2#32` (`SPEC_MITER`) to `e.Unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (RadixTree BinTree u32Bound isU32)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Seq


/-- Compile `BVP1` word stream `ws` into a `CecProb` (`CEC2` problem). -/
@[expose] public def blastWordsToCecProb (ws : List Nat) : Option CecProb :=
  match blastWordsToMiter ws with
  | none => none
  | some m => some { orig := m.g, outs := List.zip m.lhsLits m.rhsLits }

/-- Compile `BVP1` word stream `ws` into a combinational `AigerSeq` miter (`L = 0`,
`outs = lhsLits ++ rhsLits` of even length `2 * w ≤ 256`) for `T2a` `arisca_check_bytes`. -/
@[expose] public def blastWordsToAigerMiter (ws : List Nat) : Option AigerSeq :=
  match blastWordsToMiter ws with
  | none => none
  | some m =>
    let w := m.lhsLits.length
    if Nat.blt 0 w && Nat.blt w 129 then
      some {
        I := m.g.A
        L := 0
        O := 2 * w
        A := m.g.nodes.size
        latchNext := #[]
        latchReset := #[]
        outs := (m.lhsLits ++ m.rhsLits).toArray
        ands := m.g.nodes
      }
    else
      none


/-- Well-formedness + soundness of `blastWordsToCecProb`. -/
public theorem blastWordsToCecProb_sound {ws : List Nat} {e : BVLogicalExpr} {p : CecProb}
    (hp : BVProg.parseWords ws = some e) (hb : blastWordsToCecProb ws = some p) :
    ProbWf p ∧ (MiterEquiv p.toMiter → e.Unsat) := by
  dsimp only [blastWordsToCecProb] at hb
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hb; cases hb
  rw [hm] at hb; dsimp only [] at hb; injection hb with hb_eq; subst p
  obtain ⟨hg_wf, hge1, hlen_eq, hle_max, hl_wf, hr_wf, hunsat⟩ :=
    blastWordsToMiter_sound hp hm
  have hzip_len : (List.zip m.lhsLits m.rhsLits).length = m.lhsLits.length := by
    simp [hlen_eq]
  have hmax_lt : aigerMaxM < cecMaxNodes := by dsimp only [aigerMaxM, cecMaxNodes]; omega
  have hpwf : ProbWf { orig := m.g, outs := List.zip m.lhsLits m.rhsLits } := {
    orig_wf := hg_wf.wf
    orig_bd := Nat.lt_of_le_of_lt hg_wf.len_le hmax_lt
    outs_ne := by dsimp only []; rw [hzip_len]; exact hge1
    outs_le := by dsimp only []; rw [hzip_len]; exact hle_max
    outs_bd := fun q hq => by
      dsimp only [] at hq ⊢
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hjl : j < m.lhsLits.length := by rw [hzip_len] at hj; exact hj
      have hjr : j < m.rhsLits.length := by omega
      simp only [List.getElem_zip]
      exact ⟨hl_wf _ (List.getElem_mem hjl), hr_wf _ (List.getElem_mem hjr)⟩
  }
  refine ⟨hpwf, fun hequiv => hunsat fun ρ j hj => ?_⟩
  have hjr : j < m.rhsLits.length := by omega
  have hjz : j < (List.zip m.lhsLits m.rhsLits).length := by rw [hzip_len]; exact hj
  have hmem : (m.lhsLits[j], m.rhsLits[j]) ∈ List.zip m.lhsLits m.rhsLits := by
    have hge : (List.zip m.lhsLits m.rhsLits)[j]'hjz = (m.lhsLits[j], m.rhsLits[j]) :=
      List.getElem_zip
    rw [← hge]; exact List.getElem_mem hjz
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
  exact hequiv ρ (m.lhsLits[j], m.rhsLits[j]) hmem

/-- Native `cec_check_bytes` bridge (`<= std3`): `CEC2` acceptance on `encodeCecProbOf p`
implies `e.Unsat` without `_leanqbe.bv_solve.ax`. -/
public theorem unsat_of_bvp_cec_prob (ws : List Nat) (e : BVLogicalExpr) (p : CecProb)
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToCecProb ws = some p)
    (hcec : ∃ p', parseCecProb (encodeCecProbOf p) = some p' ∧ MiterEquiv p'.toMiter) :
    e.Unsat := by
  obtain ⟨hpwf, hunsat⟩ := blastWordsToCecProb_sound hparse hblast
  obtain ⟨p', hp', hmeq⟩ := hcec
  rw [parseCecProb_encodeCecProbOf hpwf, Option.some.injEq] at hp'
  subst hp'
  exact hunsat hmeq

/-- Word-parameterized native `cec_check_bytes` reflection theorem (`<= std3`) requiring only
`BVProg.parseWords ws = some e` in the kernel (`< 5 ms`). -/
public theorem unsat_of_bvp_cec_words (ws : List Nat) (e : BVLogicalExpr)
    (hcec : ∃ p, blastWordsToCecProb ws = some p ∧
      ∃ p', parseCecProb (encodeCecProbOf p) = some p' ∧ MiterEquiv p'.toMiter)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  obtain ⟨p, hblast, hcec'⟩ := hcec
  exact unsat_of_bvp_cec_prob ws e p hparse hblast hcec'

/-! ## 6. Shared `T2a` Binary `AIGER` + `arisca_check_bytes` (`SPEC_MITER`) Soundness Bridge -/

private theorem evalLit_congr_atoms {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (hagree : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hinit : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < g.A + 1
    · have hi1 : i < (Aig.initVals g.A ρ1).size := by
        dsimp only [Aig.initVals]; rw [Array.size_ofFn]; exact hi
      have hi2 : i < (Aig.initVals g.A ρ2).size := by
        dsimp only [Aig.initVals]; rw [Array.size_ofFn]; exact hi
      rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2]
      dsimp only [Aig.initVals] at hi1 hi2 ⊢
      rw [Array.getElem_ofFn, Array.getElem_ofFn]
      simp only [Option.some.injEq]
      by_cases h0 : i = 0
      · subst h0; rfl
      · rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h0])]
        exact hagree i (by omega) (by omega)
    · have hi1 : (Aig.initVals g.A ρ1).size ≤ i := by
        dsimp only [Aig.initVals]; rw [Array.size_ofFn]; omega
      have hi2 : (Aig.initVals g.A ρ2).size ≤ i := by
        dsimp only [Aig.initVals]; rw [Array.size_ofFn]; omega
      rw [Array.getElem?_eq_none hi1, Array.getElem?_eq_none hi2]
  dsimp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes]
  rw [hinit]

private theorem boolListToNat_lt_two_pow : ∀ (bs : List Bool), boolListToNat bs < 2 ^ bs.length
  | [] => by dsimp only [boolListToNat]; decide
  | b :: bs => by
    have ih := boolListToNat_lt_two_pow bs
    dsimp only [boolListToNat]; simp only [List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem boolListToNat_testBit :
    ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
      (boolListToNat bs).testBit j = bs[j]
  | [], _, hj => by cases hj
  | b :: bs, 0, _ => by
    dsimp only [boolListToNat]; simp only [List.getElem_cons_zero, Nat.testBit_zero]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> simp [Nat.add_mul_mod_self_left]
  | b :: bs, j + 1, hj => by
    simp only [List.length_cons] at hj
    have ih := boolListToNat_testBit bs j (by omega)
    dsimp only [boolListToNat]; simp only [List.getElem_cons_succ]
    have hdiv : (b.toNat + 2 * boolListToNat bs) / 2 = boolListToNat bs := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [Nat.testBit_succ, hdiv, ih]

/-- Well-formedness of `blastWordsToAigerMiter`. -/
private theorem blastWordsToAigerMiter_wf {ws : List Nat} {e : BVLogicalExpr} {gSeq : AigerSeq}
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToAigerMiter ws = some gSeq) :
    gSeq.Wf ∧ gSeq.L = 0 ∧ gSeq.O ≤ 256 := by
  dsimp only [blastWordsToAigerMiter] at hblast
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hblast; cases hblast
  rw [hm] at hblast; dsimp only at hblast
  rcases hok : (Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129) with _ | _
  · rw [hok] at hblast; cases hblast
  rw [hok] at hblast; simp only [ ↓reduceIte, Option.some.injEq] at hblast
  subst hblast
  simp only [Bool.and_eq_true] at hok
  have hw_pos : 0 < m.lhsLits.length := Nat.blt_eq.mp hok.1
  have hw_lt : m.lhsLits.length < 129 := Nat.blt_eq.mp hok.2
  obtain ⟨hg_wf, _, hlen_eq, _, hl_wf, hr_wf, _⟩ := blastWordsToMiter_sound hparse hm
  have hM_le : m.g.A + 0 + m.g.nodes.size ≤ aigerMaxM := by
    have := hg_wf.len_le; omega
  refine ⟨{
    m_le := hM_le
    latchNext_sz := rfl
    latchReset_sz := rfl
    outs_sz := by rw [List.size_toArray, List.length_append, ← hlen_eq]; dsimp only; omega
    ands_sz := rfl
    latchNext_bd := fun _ hi => by simp at hi
    outs_bd := fun j hj => by
      dsimp only [AigerSeq.M] at hj ⊢
      have hmem : ((m.lhsLits ++ m.rhsLits).toArray)[j] ∈ m.lhsLits ++ m.rhsLits := by
        simp
      have hlit_wf : LitWf m.g (((m.lhsLits ++ m.rhsLits).toArray)[j]) := by
        rcases List.mem_append.mp hmem with hl | hr
        · exact hl_wf _ hl
        · exact hr_wf _ hr
      dsimp only [LitWf] at hlit_wf
      have hdiv : ((((m.lhsLits ++ m.rhsLits).toArray)[j]) >>> 1).toNat =
          (((m.lhsLits ++ m.rhsLits).toArray)[j]).toNat / 2 := by
        rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 1
      rw [hdiv] at hlit_wf; omega
    ands_wf := fun j hj => by
      dsimp only at hj ⊢
      rw [Nat.add_zero]
      exact ⟨(hg_wf.wf j hj).1, (hg_wf.wf j hj).2, hg_wf.sorted j hj⟩
  }, rfl, by dsimp only; omega⟩

/-- Shared `T2a` `arisca_check_bytes` (`SPEC_MITER = 2#32`) soundness bridge (`<= std3`):
if `blastWordsToAigerMiter ws = some gSeq` and `Arisca.parseAig` + `ariscaCircuitProp 2#32`
holds on `encodeAigerSeq gSeq`, then `e.Unsat`! -/
public theorem unsat_of_bvp_arisca_miter (ws : List Nat) (e : BVLogicalExpr) (gSeq : AigerSeq)
    (hparse : BVProg.parseWords ws = some e)
    (hblast : blastWordsToAigerMiter ws = some gSeq)
    (har : ∃ ga : LeanQbe.T.Examples.Arisca.Aig,
      LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq gSeq).map UInt8.toNat) = some ga ∧
      ariscaCircuitProp 2#32 ga) :
    e.Unsat := by
  obtain ⟨hwf_seq, hL0, hO_le⟩ := blastWordsToAigerMiter_wf hparse hblast
  obtain ⟨ga, hpa, hprop⟩ := har
  have hpa_eq := arisca_parseAig_encodeAigerSeq hwf_seq hL0 (by omega)
  rw [hpa_eq, Option.some.injEq] at hpa
  subst hpa
  dsimp only [blastWordsToAigerMiter] at hblast
  rcases hm : blastWordsToMiter ws with _ | m
  · rw [hm] at hblast; cases hblast
  rw [hm] at hblast; dsimp only at hblast
  rcases hok : (Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129) with _ | _
  · rw [hok] at hblast; cases hblast
  rw [hok] at hblast; simp only [↓reduceIte, Option.some.injEq] at hblast
  obtain ⟨_, _, hlen_eq, _, _, _, hunsat⟩ := blastWordsToMiter_sound hparse hm
  apply hunsat
  intro ρ j hj
  let w := m.lhsLits.length
  let iv : Nat → Bool := fun k => ρ (k + 1)
  dsimp only [ariscaCircuitProp] at hprop
  simp only [↓reduceIte] at hprop
  have hout_len : gSeq.toArisca.outs.length = 2 * w := by
    rw [← hblast]; dsimp only [AigerSeq.toArisca]
    rw [List.length_map, Array.length_toList, List.size_toArray,
      List.length_append, ← hlen_eq]
    dsimp only [w]; omega
  have hdiv2 : gSeq.toArisca.outs.length / 2 = w := by rw [hout_len]; omega
  have hslice_eq := hprop.2.2.2 iv
  rw [toArisca_outSlice gSeq hwf_seq hL0 iv 0 _,
    toArisca_outSlice gSeq hwf_seq hL0 iv _ _] at hslice_eq
  have hj_div : j < gSeq.toArisca.outs.length / 2 := by rw [hdiv2]; exact hj
  have hev_len : (gSeq.evalComb iv).length = 2 * w := by
    rw [← hblast]; dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn]
  have hbit_eq := congrArg (fun v => v.getLsbD j) hslice_eq
  simp only [BitVec.getLsbD_ofNat, decide_eq_true hj_div, Bool.true_and] at hbit_eq
  rw [hdiv2] at hbit_eq
  have hl_bs_len : (((gSeq.evalComb iv).drop 0).take w).length = w := by
    simp [hev_len]; omega
  have hr_bs_len : (((gSeq.evalComb iv).drop w).take w).length = w := by
    simp [hev_len]; omega
  rw [boolListToNat_testBit _ j (by omega), boolListToNat_testBit _ j (by omega)] at hbit_eq
  simp only [List.drop_zero, List.getElem_take, List.getElem_drop] at hbit_eq
  have hcomb_bit : ∀ k (hk : k < 2 * w) (hk_ev : k < (gSeq.evalComb iv).length),
      (gSeq.evalComb iv)[k]'hk_ev =
        m.g.evalLit ρ (((m.lhsLits ++ m.rhsLits)[k]'(by
          rw [List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega))) := by
    intro k hk hk_ev
    subst hblast
    dsimp only [AigerSeq.evalComb] at hk_ev ⊢
    rw [List.getElem_ofFn]
    dsimp only [AigerSeq.evalLit]
    have htoAig : ({
        I := m.g.A, L := 0, O := 2 * w, A := m.g.nodes.size,
        latchNext := #[], latchReset := #[],
        outs := (m.lhsLits ++ m.rhsLits).toArray, ands := m.g.nodes } : AigerSeq).toAig =
        m.g := by
      cases m.g; rfl
    have hget_out : ((m.lhsLits ++ m.rhsLits).toArray).getD k 0 =
        (m.lhsLits ++ m.rhsLits)[k]'(by
          rw [List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega) := by
      have hk_sz : k < (m.lhsLits ++ m.rhsLits).toArray.size := by
        simp only [List.size_toArray, List.length_append, ← hlen_eq]; dsimp only [w] at hk; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk_sz]; rfl
    rw [htoAig, hget_out]
    apply evalLit_congr_atoms
    intro n hn1 hnA
    dsimp only [AigerSeq.aigEnv]
    have hc : 1 ≤ n ∧ n ≤ m.g.A := ⟨hn1, hnA⟩
    rw [dite_eq_left hc]; dsimp only [iv]; rw [Nat.sub_add_cancel hn1]
  rw [hcomb_bit j (by omega) (by rw [hev_len]; omega),
    hcomb_bit (w + j) (by omega) (by rw [hev_len]; omega),
    List.getElem_append_left hj] at hbit_eq
  have hjr : j < m.rhsLits.length := by omega
  have hr_get : (m.lhsLits ++ m.rhsLits)[w + j]'(by
      rw [List.length_append, ← hlen_eq]; dsimp only [w]; omega) =
      m.rhsLits[j]'hjr := by
    rw [List.getElem_append_right (Nat.le_add_right w j)]
    dsimp only [w]; simp only [Nat.add_sub_cancel_left]
  rw [hr_get] at hbit_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
  exact hbit_eq

/-- Word-parameterized `T2a` `arisca_check_bytes` reflection theorem (`<= std3`) requiring
only `BVProg.parseWords ws = some e` in the kernel (`< 5 ms`). -/
public theorem unsat_of_bvp_arisca_words (ws : List Nat) (e : BVLogicalExpr)
    (har : ∃ gSeq : AigerSeq, blastWordsToAigerMiter ws = some gSeq ∧
      ∃ ga : LeanQbe.T.Examples.Arisca.Aig,
        LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq gSeq).map UInt8.toNat) = some ga ∧
        ariscaCircuitProp 2#32 ga)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  obtain ⟨gSeq, hblast, har'⟩ := har
  exact unsat_of_bvp_arisca_miter ws e gSeq hparse hblast har'


end LeanQbe.T.Examples.Cec
