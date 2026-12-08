/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.SubCcLfk
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# FrameCalc WP Proofs: Congruence Closure (`CC01`) Helpers & Dispatcher (`HelpersSubCc`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the 4 UF/`CC01`
functions in `Sundance/Check/SubCcLfk.lean`:
- `sc_eq_matches`
- `sc_lit_justifies_eq`
- `sc_justify_eq`
- `sc_check_sub_cc` (linked directly to verified `GrindCheckers.CC.cc_solve_bytes`, `cert_len = 0`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC

public section

/-! ## Pure Semantic & Wire Helpers for `CC01` -/

private theorem bv64_add_ofNat2 (p a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hlt : na + nb < 2 ^ 64) :
    p + a + b = p + BitVec.ofNat 64 (na + nb) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, ha, hb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem cc_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0082) (hf : flags.toNat = 0) :
    routeAuxSubKind opc flags = some .cc01 := by
  have ho' : opc = 0x0082 := u16_eq_of_toNat (by simpa using ho)
  have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf)
  subst ho' hf'; rfl

private theorem bytesOf_i32_len {ws : List (BitVec 32)} {bs : List UInt8}
    (h : bytesOf (t := i32) ws = bs) : 4 * ws.length = bs.length := by
  subst bs
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change 4 * (rest.length + 1) = (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest).length
    rw [List.length_append, Int.toBytes_length, ← ih]; omega

private theorem bytesOf_i32_getD_toNat {ws : List (BitVec 32)} {bs : List UInt8}
    (h : bytesOf (t := i32) ws = bs) {k : Nat} (hk : k < ws.length) :
    (ws.getD k 0#32).toNat = (rd32Bs bs (4 * k)).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, ← h]
  have hr := bytesOf_i32_rd32Bs ws k hk
  rw [← hr]; rfl

private def mapWsOfBytes (mapBytes : List UInt8) (nCc : Nat) : List (BitVec 32) :=
  (List.range nCc).map fun u => (rd32Bs mapBytes (4 * u)).toBitVec

private theorem mapWsOfBytes_getD_toNat (mapBytes : List UInt8) (nCc u : Nat) (hu : u < nCc) :
    ((mapWsOfBytes mapBytes nCc).getD u 0#32).toNat = (rd32Bs mapBytes (4 * u)).toNat := by
  unfold mapWsOfBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

private def CcNodeWireOk (prob : SundanceProb) (ccBytes mapBytes : List UInt8) (u : Nat) : Prop :=
  let tid := (rd32Bs mapBytes (4 * u)).toNat
  let tag := (rd32Bs ccBytes (4 * (6 + 4 * u))).toNat
  let csym := (rd32Bs ccBytes (4 * (6 + 4 * u + 1))).toNat
  let ca0 := (rd32Bs ccBytes (4 * (6 + 4 * u + 2))).toNat
  let ca1 := (rd32Bs ccBytes (4 * (6 + 4 * u + 3))).toNat
  tid < prob.nodes.size ∧
  ((tag = 0 ∧ csym = tid) ∨
   (tag = 1 ∧ ca0 < u ∧ csym < prob.syms.size ∧
     ∃ n, prob.nodes[tid]? = some n ∧ n.op = NodeOp.symApp.toUInt16 ∧ n.ar = .symApp ∧
       n.a1.toNat = 2 ∧ prob.pool[n.a0.toNat]? = some (UInt32.ofNat csym) ∧
       prob.pool[n.a0.toNat + 1]? = some (UInt32.ofNat (rd32Bs mapBytes (4 * ca0)).toNat)) ∨
   (tag = 2 ∧ ca0 < u ∧ ca1 < u ∧ csym < prob.syms.size ∧
     ∃ n, prob.nodes[tid]? = some n ∧ n.op = NodeOp.symApp.toUInt16 ∧ n.ar = .symApp ∧
       n.a1.toNat = 3 ∧ prob.pool[n.a0.toNat]? = some (UInt32.ofNat csym) ∧
       prob.pool[n.a0.toNat + 1]? = some (UInt32.ofNat (rd32Bs mapBytes (4 * ca0)).toNat) ∧
       prob.pool[n.a0.toNat + 2]? = some (UInt32.ofNat (rd32Bs mapBytes (4 * ca1)).toNat)))

private theorem ccNodeWireOk_to_matches {prob : SundanceProb} {ps : List (BitVec 32)}
    {ccBytes mapBytes : List UInt8} {nCc : Nat}
    (hbo : bytesOf (t := i32) ps = ccBytes) (hlen : 6 + 4 * nCc ≤ ps.length)
    {u : Nat} (hu : u < nCc) (hok : CcNodeWireOk prob ccBytes mapBytes u) :
    CcNodeMatches prob ps (mapWsOfBytes mapBytes nCc) u := by
  unfold CcNodeMatches
  have hm := mapWsOfBytes_getD_toNat mapBytes nCc u hu
  have h0 := bytesOf_i32_getD_toNat hbo (k := 6 + 4 * u) (by omega)
  have h1 := bytesOf_i32_getD_toNat hbo (k := 6 + 4 * u + 1) (by omega)
  have h2 := bytesOf_i32_getD_toNat hbo (k := 6 + 4 * u + 2) (by omega)
  have h3 := bytesOf_i32_getD_toNat hbo (k := 6 + 4 * u + 3) (by omega)
  dsimp only; rw [hm, h0, h1, h2, h3]
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with h | ⟨ht, hca0, hcs, n, hn, hop, har, ha1, hp0, hp1⟩ |
    ⟨ht, hca0, hca1, hcs, n, hn, hop, har, ha1, hp0, hp1, hp2⟩
  · exact Or.inl h
  · right; left
    rw [mapWsOfBytes_getD_toNat mapBytes nCc _ (by omega)]
    exact ⟨ht, hca0, hcs, n, hn, hop, har, ha1, hp0, hp1⟩
  · right; right
    rw [mapWsOfBytes_getD_toNat mapBytes nCc _ (by omega),
        mapWsOfBytes_getD_toNat mapBytes nCc _ (by omega)]
    exact ⟨ht, hca0, hca1, hcs, n, hn, hop, har, ha1, hp0, hp1, hp2⟩

private theorem subCc_wire_sound {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {ps : List (BitVec 32)} {ccBytes mapBytes : List UInt8}
    {nCc nEqs nDiseqs glhs grhs : Nat}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep0 : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hvalid : CC.CcCheckValid ps) (hbo : bytesOf (t := i32) ps = ccBytes)
    (hccLen : ccBytes.length = 4 * (6 + 4 * nCc + 2 * nEqs + 2 * nDiseqs))
    (hnPos : 0 < nCc)
    (h1 : (rd32Bs ccBytes 4).toNat = nCc) (h2 : (rd32Bs ccBytes 8).toNat = nEqs)
    (h3 : (rd32Bs ccBytes 12).toNat = nDiseqs) (h4 : (rd32Bs ccBytes 16).toNat = glhs)
    (h5 : (rd32Bs ccBytes 20).toNat = grhs)
    (hnodes : ∀ u < nCc, CcNodeWireOk prob ccBytes mapBytes u)
    (heqs : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      ∀ k < nEqs,
        let eu := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * k))).toNat
        let ev := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * k + 1))).toNat
        eu < nCc ∧ ev < nCc ∧
        evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * eu)).toNat =
          evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * ev)).toNat)
    (hgoal : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      if 0 < nDiseqs then
        ∀ j < nDiseqs,
          let du := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * nEqs + 2 * j))).toNat
          let dv := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * nEqs + 2 * j + 1))).toNat
          du < nCc ∧ dv < nCc ∧
          evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * du)).toNat ≠
            evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * dv)).toNat
      else
        glhs < nCc ∧ grhs < nCc ∧
        evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * glhs)).toNat ≠
          evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * grhs)).toNat) :
    StepConclSound prob cert factTerms stepIdx := by
  have hpsLen : ps.length = 6 + 4 * nCc + 2 * nEqs + 2 * nDiseqs := by
    have := bytesOf_i32_len hbo; omega
  have hp1 : (ps.getD 1 0#32).toNat = nCc := by
    rw [bytesOf_i32_getD_toNat hbo (by omega)]; exact h1
  have hp2 : (ps.getD 2 0#32).toNat = nEqs := by
    rw [bytesOf_i32_getD_toNat hbo (by omega)]; exact h2
  have hp3 : (ps.getD 3 0#32).toNat = nDiseqs := by
    rw [bytesOf_i32_getD_toNat hbo (by omega)]; exact h3
  have hp4 : (ps.getD 4 0#32).toNat = glhs := by
    rw [bytesOf_i32_getD_toNat hbo (by omega)]; exact h4
  have hp5 : (ps.getD 5 0#32).toNat = grhs := by
    rw [bytesOf_i32_getD_toNat hbo (by omega)]; exact h5
  refine stepConclSound_of_probDag hwf htyp hstep0 hconclLt fun M hM hF => ?_
  refine subCc_of_check hwf M (defaultVarEnv M) ps (mapWsOfBytes mapBytes nCc) step.hdr.concl
    hvalid (by rw [hp1, hp2, hp3]; exact hpsLen) (by rw [hp1]; exact hnPos)
    (fun u hu => ccNodeWireOk_to_matches hbo (by omega) (by rw [hp1] at hu; exact hu)
      (hnodes u (by rw [hp1] at hu; exact hu)))
    ?_ ?_
  · intro hnc k hk
    rw [hp2] at hk
    have hke := heqs M hM hF hnc k hk
    rw [hp1, bytesOf_i32_getD_toNat hbo (by omega), bytesOf_i32_getD_toNat hbo (by omega)]
    dsimp only at hke ⊢
    rw [mapWsOfBytes_getD_toNat mapBytes nCc _ hke.1,
        mapWsOfBytes_getD_toNat mapBytes nCc _ hke.2.1]
    exact hke
  · intro hnc
    have hge := hgoal M hM hF hnc
    rw [hp3]
    by_cases hnd : 0 < nDiseqs
    · simp only [hnd, ↓reduceIte] at hge ⊢
      intro j hj
      have hdj := hge j hj
      rw [hp1, hp2, bytesOf_i32_getD_toNat hbo (by omega), bytesOf_i32_getD_toNat hbo (by omega)]
      rw [mapWsOfBytes_getD_toNat mapBytes nCc _ hdj.1,
          mapWsOfBytes_getD_toNat mapBytes nCc _ hdj.2.1]
      exact hdj
    · simp only [hnd, ↓reduceIte] at hge ⊢
      rw [hp1, hp4, hp5,
          mapWsOfBytes_getD_toNat mapBytes nCc _ hge.1,
          mapWsOfBytes_getD_toNat mapBytes nCc _ hge.2.1]
      exact hge

/-! ## 1. `sc_eq_matches` -/

theorem sc_eq_matches_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scEqMatchesSpec xs m Q X → Func.wp Γ sc_eq_matches_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, t1, t2, wantOp, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hno, htidLt, hQ⟩
  unfold Func.wp sc_eq_matches_body
  have hv := ProbWireView.of_decode hprob
  have hplen60 := hv.len_lt; have hnodeB := hv.node_bound; have hnnLt := hv.nNodes_lt
  obtain ⟨n, hn, ha0, ha1, hop, har, _⟩ := hv.node_get tid.toNat htidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hopE := rd32Bv64_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hop
      have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) har
      generalize hgw : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hgw] at hopE harE; clear hgw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have ha0E := rd32Bv64_u32_of_off (nodeOff + tid * 16) (by bv_omega) ha0
      have ha1E := rd32Bv64_u32_of_off (nodeOff + tid * 16 + 4) (by bv_omega) ha1
      generalize hga : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = aBv
      generalize hgb : rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat = bBv
      rw [hga] at ha0E; rw [hgb] at ha1E; clear hga hgb
      have har2 : n.ar = .inline2 := arityCode_eq_inline2_of_shr16 harE (by assumption)
      have hopW : n.op.toNat = wantOp.toNat := by bv_omega
    fsteps
    all_goals tactic =>
      first
      | exact hret0
      | (refine hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, hopW, har2, Or.inl ⟨?_, ?_⟩⟩ <;> bv_omega)
      | (refine hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, hopW, har2, Or.inr ⟨?_, ?_⟩⟩ <;> bv_omega)

/-! ## 2. `sc_lit_justifies_eq` -/

theorem sc_lit_justifies_eq_wp (Γ : Env)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hEqM : Γ.Has "sc_eq_matches" scEqMatchesSpec) :
    ∀ xs m Q X, scLitJustifiesEqSpec xs m Q X →
      Func.wp Γ sc_lit_justifies_eq_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, t1, t2, isDiseq, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hno, htidLt, hQ⟩
  unfold Func.wp sc_lit_justifies_eq_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidU : (UInt32.ofNat tid.toNat).toNat = tid.toNat :=
    u32_ofNat_toNat (Nat.lt_trans htidLt (ProbWireView.of_decode hprob).nNodes_lt)
  sym =>
    fsteps_nogrp
    · fcall hEqM; rename_i rc hrc01 hrcOk; fsteps_nogrp
      tactic =>
        refine hQ rc hrc01 fun h1 M ρ => ?_
        obtain ⟨n, hn, hop, har, hord⟩ := hrcOk h1
        have hd0 : isDiseq = 0#64 := by assumption
        simp only [hd0, ↓reduceIte]
        have hop' : n.op = NodeOp.eq.toUInt16 :=
          u16_eq_of_toNat (by change n.op.toNat = 13; bv_omega)
        rw [evalBoolNode_eq_iff hwf htyp M ρ (by rwa [htidU]) hop' har]
        rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]
        · rw [h0, h1]; exact eq_comm
    · fcall hEqM; rename_i rcD hrcD01 hrcDOk; fsteps_nogrp
      · tactic =>
          refine hQ 1#64 (Or.inr rfl) fun _ M ρ => ?_
          obtain ⟨n, hn, hop, har, hord⟩ := hrcDOk (by assumption)
          have hne0 : isDiseq ≠ 0#64 := by assumption
          simp only [hne0, ↓reduceIte]
          have hop' : n.op = NodeOp.distinct.toUInt16 :=
            u16_eq_of_toNat (by change n.op.toNat = 14; bv_omega)
          rw [evalBoolNode_distinct_iff hwf htyp M ρ (by rwa [htidU]) hop' har]
          rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [h0, h1]
          · rw [h0, h1]; exact ne_comm
      · fcall hUnwrap; rename_i inner hinner; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            obtain ⟨nNot, hnNot, hopNot, harNot, hinEq, ha0Lt⟩ := hinner (by assumption)
          fcall hEqM; rename_i rcE hrcE01 hrcEOk; fsteps_nogrp
          tactic =>
            refine hQ rcE hrcE01 fun h1 M ρ => ?_
            obtain ⟨nEq, hnEq, hopEq, harEq, hord⟩ := hrcEOk h1
            have hne0 : isDiseq ≠ 0#64 := by assumption
            simp only [hne0, ↓reduceIte]
            have hop' : nEq.op = NodeOp.eq.toUInt16 :=
              u16_eq_of_toNat (by change nEq.op.toNat = 13; bv_omega)
            rw [evalBoolNode_not_iff hwf htyp M ρ (by rwa [htidU]) hopNot harNot]
            have hinnerU : nNot.a0.toNat = inner.toNat := hinEq.symm
            rw [evalBoolNode_eq_iff hwf htyp M ρ (by rwa [hinnerU]) hop' harEq]
            rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [h0, h1]
            · rw [h0, h1]; exact ne_comm

/-! ## 3. `sc_justify_eq` -/

private def JustifyEqOrInv (prob : SundanceProb) (concl : TermId) (mem : Mem 64)
    (st : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (cur, _budget, ()) := st
  ml = mem ∧ cur.toNat < prob.nodes.size ∧
  ∀ (M : Model (probToSig prob)),
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)

private theorem justifyEq_from_neg_lit {prob : SundanceProb} {t1 t2 isDiseq w : BitVec 64}
    {tid : Nat} {M : Model (probToSig prob)}
    (hw : (isDiseq = 0#64 → w = 1#64) ∧ (isDiseq ≠ 0#64 → w = 0#64))
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat tid))
    (hiff : evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat tid) ↔
      if w = 0#64 then
        evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
          evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat
      else
        evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
          evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat) :
    if isDiseq = 0#64 then
      evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
        evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat
    else
      evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
        evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat := by
  by_cases hd : isDiseq = 0#64
  · simp only [hd, ↓reduceIte]
    have hw1 : w ≠ 0#64 := by rw [hw.1 hd]; decide
    simp only [hw1, ↓reduceIte] at hiff
    exact Classical.byContradiction fun hne => hnot (hiff.mpr hne)
  · simp only [hd, ↓reduceIte]
    have hw0 : w = 0#64 := hw.2 hd
    simp only [hw0, ↓reduceIte] at hiff
    exact fun heq => hnot (hiff.mpr heq)

theorem sc_justify_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hLitEq : Γ.Has "sc_lit_justifies_eq" scLitJustifiesEqSpec) :
    ∀ xs m Q X, scJustifyEqSpec xs m Q X → Func.wp Γ sc_justify_eq_body xs m Q X := by
  rintro ⟨statePtr, soff, t1, t2, isDiseq, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_justify_eq_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hm
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hstepLt : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hstep0; cases hstep0
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
  obtain ⟨step', hstep', hwEnd, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  rw [hstep0, Option.some.injEq] at hstep'; subst step'
  sym =>
    fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hconclE := rd32Bv64_u32_of_off (soff + 4) (by bv_omega) hconclW
      have hnpE := rd32Bv64_u32_of_off (soff + 8) (by bv_omega) hnpW
      generalize hgc : rd32Bv64 certBytes (soff + 4).toNat = conclBv
      generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
      rw [hgc] at hconclE; rw [hgnp] at hnpE; clear hgc hgnp
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (p, ()) ml => ml = mem ∧ p.toNat ≤ step.hdr.nPrem.toNat)
        (fun (p, ()) _ => step.hdr.nPrem.toNat - p.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, by bv_omega⟩
    · ftactic =>
        rintro J ⟨p, ⟨⟩⟩ ml ⟨rfl, hpLe⟩ ih
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hpLt : p.toNat < step.hdr.nPrem.toNat := by bv_omega
          have hpidW := hpremW p.toNat hpLt
        fcall hRd32
        ftactic =>
          have hpidE := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + p) * 4)
            (cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
              4 * (4 + p.toNat)) (by bv_omega)
          generalize hgpid : rd32Bv64 certBytes (soff + (4 + p) * 4).toNat = pidBv
          rw [hgpid] at hpidE; clear hgpid
          have hpidLtS : pidBv.toNat < stepIdx := by
            have hpm : step.prems[p.toNat]? = some (rd32Bs certBytes
                (cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat))) := by
              rw [show cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat) =
                cert.hdr.layout.stepOff +
                  (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + p.toNat) * 4
                    by omega]
              exact hpidW
            have hmem : (rd32Bs certBytes
                (cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat))) ∈ step.prems.toList := by
              rw [Array.mem_toList_iff, Array.mem_iff_getElem]
              have hlt : p.toNat < step.prems.size := by omega
              refine ⟨p.toNat, hlt, ?_⟩
              rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpm; exact hpm
            have := (hcdag.2.2.1 stepIdx hstepLt step hstep0).2.2 _ hmem
            omega
          have hpidLtF : pidBv.toNat < factTerms.length := by omega
        fsteps_nogrp
        ftactic =>
          have hpidIdx : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by bv_omega
          have hftEq : (BitVec.setWidth 64
              (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
              (factTerms.getD pidBv.toNat 0xFFFFFFFF#32).toNat := by
            have hlt32 : (factTerms[pidBv.toNat]'hpidLtF).toNat < 2 ^ 64 :=
              Nat.lt_trans (BitVec.isLt _) (by decide)
            simp only [hpidIdx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpidLtF, Option.getD_some]
          generalize hgft : BitVec.setWidth 64
            (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)) = ftidBv
          rw [hgft] at hftEq; clear hgft
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic => rintro _ _
          fsteps_nogrp
          · tactic =>
              have hpn : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
              omega
          · tactic =>
              have hpn : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
              exact ⟨rfl, by omega⟩
        · ftactic => rintro Jif hJif
          fsteps_nogrp
          · ftactic =>
              have hftidLt : ftidBv.toNat < prob.nodes.size := by bv_omega
            fcall hLitEq; rename_i rcE hrcE01 hrcEOk; fsteps_nogrp
            · tactic =>
                refine hQ 1#64 (Or.inr rfl) fun _ M hM hF _ => ?_
                have hrawNe : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                  intro hEq; have := congrArg BitVec.toNat hEq
                  change _ = 0xFFFFFFFF at this; bv_omega
                have hhold := hF pidBv.toNat hpidLtS hrawNe (by rw [← hftEq]; exact hftidLt)
                have hEqU : UInt32.ofNat ftidBv.toNat =
                    UInt32.ofBitVec (factTerms.getD pidBv.toNat 0xFFFFFFFF#32) := by
                  apply u32_eq_of_toNat
                  rw [u32_ofNat_toNat (by omega), hftEq]; rfl
                rw [← hEqU] at hhold
                exact (hrcEOk (by assumption) M (defaultVarEnv M)).mp hhold
            · tactic => exact trivial
          all_goals tactic => exact trivial
      · ftactic =>
          clear hProbSec hstepIdx hftLen hftLt30 hwEnd hconclW hnpW hpremSz hpremW hnpE hnpn
          refine wp_join_grp_mem
            (fun (w, ()) => (isDiseq = 0#64 → w = 1#64) ∧ (isDiseq ≠ 0#64 → w = 0#64)) ?_ ?_
        · ftactic =>
            rintro ⟨wantBv, ⟨⟩⟩ ⟨hwant0, hwant1⟩
            refine wp_loop_inv (ts := [i64, i64])
              (JustifyEqOrInv prob step.hdr.concl ml)
              (fun (_, b, ()) _ => b.toNat) ?_ ?_
          · ftactic => rintro J2 hJ2
            fsteps
            tactic =>
              refine ⟨rfl, by omega, fun M hnc => ?_⟩
              have hcU : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
                u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hconclE])
              rwa [hcU]
          · ftactic =>
              rintro J2 ⟨cur, budget, ⟨⟩⟩ ml2 ⟨rfl, hcurLt, hcurNot⟩ ih2
              try dsimp only [Blocks.get]
            fsteps_nogrp
            · ftactic =>
                have hbPos : 0 < budget.toNat := by bv_omega
              fcall hLitEq; rename_i rcC hrcC01 hrcCOk; fsteps_nogrp
              · tactic =>
                  exact hQ 1#64 (Or.inr rfl) fun _ M _ _ hnc =>
                    justifyEq_from_neg_lit ⟨hwant0, hwant1⟩ (hcurNot M hnc)
                      (hrcCOk (by assumption) M (defaultVarEnv M))
              · ftactic =>
                  obtain ⟨nc, hnc, hnc0, hnc1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
                fcall hRd32
                ftactic =>
                  have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncop
                  have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncar
                  generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
                  rw [hgw] at hopE harE; clear hgw
                fsteps_nogrp
                · tactic => exact hret0
                · ftactic =>
                    have hoOr : nc.op = NodeOp.or.toUInt16 :=
                      u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
                    have har2 : nc.ar = .inline2 :=
                      arityCode_eq_inline2_of_shr16 harE (by assumption)
                    have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
                  fcall hRd32
                  ftactic =>
                    have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnc0
                    generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
                    rw [hgl0] at hl0E; clear hgl0
                  fcall hLitEq; rename_i rc0 hrc001 hrc0Ok; fsteps_nogrp
                  · tactic =>
                      refine hQ 1#64 (Or.inr rfl) fun _ M _ _ hncM => ?_
                      have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                        u32_ofNat_toNat (by omega)
                      have ⟨hnl0, _⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
                        (by rwa [hcurU]) hoOr har2 (hcurNot M hncM)
                      have hl0U : UInt32.ofNat l0Bv.toNat = nc.a0 :=
                        u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl0E])
                      rw [← hl0U] at hnl0
                      exact justifyEq_from_neg_lit ⟨hwant0, hwant1⟩ hnl0
                        (hrc0Ok (by assumption) M (defaultVarEnv M))
                  · fcall hRd32
                    ftactic =>
                      have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnc1
                      generalize hgl1 : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = l1Bv
                      rw [hgl1] at hl1E; clear hgl1
                    fsteps_nogrp
                    · tactic =>
                        have hbm : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
                        omega
                    · tactic =>
                        refine ⟨rfl, by omega, fun M hncM => ?_⟩
                        have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                          u32_ofNat_toNat (by omega)
                        have ⟨_, hnl1⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
                          (by rwa [hcurU]) hoOr har2 (hcurNot M hncM)
                        have hl1U : UInt32.ofNat l1Bv.toNat = nc.a1 :=
                          u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl1E])
                        rwa [hl1U]
                · ftactic =>
                    have hoOr : nc.op = NodeOp.or.toUInt16 :=
                      u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
                    have harP : nc.ar = .pooled :=
                      arityCode_eq_pooled_of_shr16 harE (by assumption)
                    have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
                  fcall hRd32; fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnc0
                    have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnc1
                    generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
                    generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = lenBv
                    rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
                    refine wp_loop_inv (ts := [i64])
                      (fun (k, ()) ml => ml = ml2 ∧ k.toNat ≤ nc.a1.toNat)
                      (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
                  · ftactic => rintro Jk hJk
                    fsteps
                    tactic => exact ⟨rfl, by bv_omega⟩
                  · ftactic =>
                      rintro Jk ⟨k, ⟨⟩⟩ ml3 ⟨rfl, hkLe⟩ ihK
                      try dsimp only [Blocks.get]
                    fsteps_nogrp
                    · ftactic =>
                        have hkLt : k.toNat < nc.a1.toNat := by bv_omega
                        have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
                      fcall hRd32
                      ftactic =>
                        have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                          (poolOff + (poBv + k) * 4)
                          (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by bv_omega)
                        generalize hglk : rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat =
                          lkBv
                        rw [hglk] at hlkR; clear hglk
                        have hlkLt : lkBv.toNat < prob.nodes.size := by
                          have hlt := pooled_child_lt hwf hcurLt hnc harP
                            (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt hpk
                          omega
                      fcall hLitEq; rename_i rcK hrcK01 hrcKOk; fsteps_nogrp
                      · tactic =>
                          refine hQ 1#64 (Or.inr rfl) fun _ M _ _ hncM => ?_
                          have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                            u32_ofNat_toNat (by omega)
                          have hnpk := not_evalBoolNode_or_pooled hwf htyp M (defaultVarEnv M)
                            (by rwa [hcurU]) hoOr harP (hcurNot M hncM) k.toNat hkLt _ hpk
                          have hlkU : UInt32.ofNat lkBv.toNat =
                              rd32Bs probBytes
                                (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) :=
                            u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hlkR])
                          rw [← hlkU] at hnpk
                          exact justifyEq_from_neg_lit ⟨hwant0, hwant1⟩ hnpk
                            (hrcKOk (by assumption) M (defaultVarEnv M))
                      · tactic =>
                          have hkn : (k + 1).toNat = k.toNat + 1 := by
                            rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                          omega
                      · tactic =>
                          have hkn : (k + 1).toNat = k.toNat + 1 := by
                            rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                          exact ⟨rfl, by omega⟩
                    · tactic => exact hret0
                · tactic => exact hret0
            · tactic => exact hret0
        · ftactic => rintro Jw hJw
          fsteps
          · tactic =>
              exact ⟨fun _ => rfl, fun h => absurd (show isDiseq = 0#64 from by assumption) h⟩
          · tactic =>
              exact ⟨fun h => absurd (show isDiseq = 0 from h) (by assumption), fun _ => rfl⟩

/-! ## 4. `sc_check_sub_cc` -/

private def SubCcNodesInv (prob : SundanceProb) (ccBytes mapBytes : List UInt8)
    (nCc : Nat) (mem : Mem 64) (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (u, ()) := st
  ml = mem ∧ u.toNat ≤ nCc ∧ ∀ j < u.toNat, CcNodeWireOk prob ccBytes mapBytes j

private def SubCcEqsInv (prob : SundanceProb) (factTerms : List (BitVec 32))
    (stepIdx : Nat) (concl : TermId) (ccBytes mapBytes : List UInt8)
    (nCc nEqs : Nat) (mem : Mem 64) (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (k, ()) := st
  ml = mem ∧ k.toNat ≤ nEqs ∧
  ∀ (M : Model (probToSig prob)), evalProb prob M →
    (∀ i < stepIdx, let raw := factTerms.getD i 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ∀ j < k.toNat,
      let eu := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * j))).toNat
      let ev := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * j + 1))).toNat
      eu < nCc ∧ ev < nCc ∧
      evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * eu)).toNat =
        evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * ev)).toNat

private def SubCcDiseqsInv (prob : SundanceProb) (factTerms : List (BitVec 32))
    (stepIdx : Nat) (concl : TermId) (ccBytes mapBytes : List UInt8)
    (nCc nEqs nDiseqs : Nat) (mem : Mem 64) (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (j, ()) := st
  ml = mem ∧ j.toNat ≤ nDiseqs ∧
  ∀ (M : Model (probToSig prob)), evalProb prob M →
    (∀ i < stepIdx, let raw := factTerms.getD i 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ∀ r < j.toNat,
      let du := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * nEqs + 2 * r))).toNat
      let dv := (rd32Bs ccBytes (4 * (6 + 4 * nCc + 2 * nEqs + 2 * r + 1))).toNat
      du < nCc ∧ dv < nCc ∧
      evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * du)).toNat ≠
        evalDagNode (probToDag prob) M (defaultVarEnv M) (rd32Bs mapBytes (4 * dv)).toNat

private theorem bytes_focus_slice_ex {p : BitVec 64} {bs : List UInt8} {off len : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p bs ⋆ F) m) (hIn : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ∃ (sl : List UInt8) (R' : Mem 64 → Prop),
      sl.length = len ∧
      (∀ k, rd32Bs sl k = rd32Bs (sliceBytes bs off len) k) ∧
      (bytes (p + BitVec.ofNat 64 off) sl ⋆ R') m ∧
      (∀ (ws : List (BitVec 32)), bytesOf (t := i32) ws = sl →
        bytesOf (t := i32) ws = sliceBytes bs off len) ∧
      (∀ (q : BitVec 64) (sl' : List UInt8), q = p + BitVec.ofNat 64 off → sl' = sl →
        (bytes q sl' ⋆ R') m → (bytes p bs ⋆ F) m) := by
  rw [bytes_split_sliceBytes p bs off len hIn h64] at hm
  exact ⟨sliceBytes bs off len,
    bytes p (bs.take off) ⋆ bytes (p + BitVec.ofNat 64 (off + len)) (bs.drop (off + len)) ⋆ F,
    sliceBytes_length bs off len hIn, fun _ => rfl, by framecalc using hm,
    fun _ h => h, fun _ _ hq hs hm' => by
      subst hq hs; rw [bytes_split_sliceBytes p bs off len hIn h64]; framecalc using hm'⟩

private theorem wp_subcc_bounds_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ccOff ccLen mapOff nCc auxSzBv : BitVec 64} {body : Expr Val Cont [i64]}
    (hret0 : Q (0#64, ()) m)
    (hOk : ccOff.toNat ≤ auxSzBv.toNat →
      ccLen.toNat ≤ (auxSzBv - ccOff).toNat →
      (ccLen &&& 3#64) = 0#64 →
      24 ≤ ccLen.toNat →
      0 < nCc.toNat →
      nCc.toNat ≤ 67108864 →
      mapOff.toNat ≤ auxSzBv.toNat →
      (nCc * 4#64).toNat ≤ (auxSzBv - mapOff).toNat →
      wp Γ Q X body m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var ccOff, Arg.var auxSzBv, ()))
        fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.sub i64) (Arg.var auxSzBv, Arg.var ccOff, ())) fun ⟨d1, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var ccLen, Arg.var d1, ()))
        fun ⟨c2, ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                (.let_ (Op.mk (.and i64) (Arg.var ccLen, Arg.imm 3, ())) fun ⟨m3, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var m3, Arg.imm 0, ())) fun ⟨c3, ⟨⟩⟩ =>
                    .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ccLen, Arg.imm 24, ()))
        fun ⟨c4, ⟨⟩⟩ =>
                        .jnz (Arg.var c4) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var nCc, Arg.imm 0, ())) fun ⟨c5, ⟨⟩⟩ =>
                            .jnz (Arg.var c5) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var nCc, Arg.imm 67108864, ()))
        fun ⟨c6, ⟨⟩⟩ =>
                                .jnz (Arg.var c6) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var mapOff, Arg.var auxSzBv, ()))
        fun ⟨c7, ⟨⟩⟩ =>
                                    .jnz (Arg.var c7) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var nCc, Arg.imm 4, ())) fun ⟨m4, ⟨⟩⟩ =>
      .let_ (Op.mk (.sub i64) (Arg.var auxSzBv, Arg.var mapOff, ())) fun ⟨d2, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var m4, Arg.var d2, ())) fun ⟨c8, ⟨⟩⟩ =>
      .jnz (Arg.var c8) (.ret (Arg.imm 0, ())) body)))))))) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      exact hOk (by bv_omega) (by bv_omega) (by assumption) (by bv_omega)
        (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)

private theorem wp_rd32_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as :=
      [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var p, Arg.imm off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd32 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_rd32_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as :=
      [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var p, Arg.var off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd32 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_probSec_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    {p sec : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h64 : 64 ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (probSecOff (probHdrFromBs bs).layout sec.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
      (Arg.var p, Arg.imm sec, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hProbSec (p, sec, ()) m _ X ⟨bs, R, hm, h64, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_certSec_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    {p sec : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h64 : 64 ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (certSecOff (certHdrFromBs bs).layout sec.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_cert_section_off"
      (Arg.var p, Arg.imm sec, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCertSec (p, sec, ()) m _ X ⟨bs, R, hm, h64, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_cc_solve_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCcSolve : Γ.Has "cc_solve_bytes" CC.solveBytesSpec)
    {ccPtr ccLen swPtr swLen : BitVec 64} {ccBs wb : List UInt8} {F : Mem 64 → Prop}
    (hm : (bytes ccPtr ccBs ⋆ bytes 0#64 [] ⋆ bytes swPtr wb ⋆ F) m)
    (hccL : ccLen.toNat = ccBs.length) (hwbL : swLen.toNat = wb.length)
    (hcc32 : ccBs.length < 2 ^ 32) (hwb32 : wb.length < 2 ^ 32)
    (hPost : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes ccPtr ccBs ⋆ bytes 0#64 [] ⋆ bytes swPtr wb' ⋆ F) m' →
      (rc = 1#64 → ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = ccBs ∧ CC.CcCheckValid ps) →
      Q (rc, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cc_solve_bytes"
      (Arg.var ccPtr, Arg.var ccLen, Arg.imm 0, Arg.imm 0, Arg.var swPtr, Arg.var swLen, ())
      fun ⟨r, ⟨⟩⟩ => .ret (Arg.var r, ())) m := by
  simp only [wp]
  exact ⟨fun r m' => Q (r.1, ()) m', X,
    hCcSolve (ccPtr, ccLen, 0#64, 0#64, swPtr, swLen, ()) m _ X
      ⟨ccBs, [], wb, F, hm, hccL, rfl, hwbL, by omega, by decide, by omega,
       fun rc wb' m' hl h01 hm' hok => hPost rc wb' m' hl h01 hm' hok⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem checkMem_focus_subcc_call {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {ccPtr : BitVec 64} {off len : Nat}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m)
    (hptr : ccPtr = st.certPtr + BitVec.ofNat 64 off)
    (hIn : off + len ≤ certBytes.length) (h64 : certBytes.length ≤ 2 ^ 64) :
    ∃ (ccBs : List UInt8) (Rcc : Mem 64 → Prop) (wb : List UInt8) (F : Mem 64 → Prop),
      ccBs.length = len ∧
      (bytes ccPtr ccBs ⋆ Rcc) m ∧
      wb.length = st.subWorkLen.toNat ∧
      (bytes ccPtr ccBs ⋆ bytes 0#64 [] ⋆ bytes (st.workPtr + st.subWorkOff) wb ⋆ F) m ∧
      (∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = st.subWorkLen.toNat →
        (bytes ccPtr ccBs ⋆ bytes 0#64 [] ⋆ bytes (st.workPtr + st.subWorkOff) wb' ⋆ F) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m') := by
  unfold CheckMem at hm
  rw [bytes_split_sliceBytes st.certPtr certBytes off len hIn h64] at hm
  let F0 : Mem 64 → Prop :=
    SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take off) ⋆
    bytes (st.certPtr + BitVec.ofNat 64 (off + len)) (certBytes.drop (off + len)) ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R
  have hreg : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (bytes ccPtr (sliceBytes certBytes off len) ⋆ bytes 0#64 [] ⋆ F0)) m := by
    rw [hptr, bytes_nil]; dsimp only [F0]; framecalc using hm
  obtain ⟨wb, hwbLen, hwb⟩ := region_sep_elim hreg
  refine ⟨sliceBytes certBytes off len,
    region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F0,
    wb, F0, sliceBytes_length certBytes off len hIn,
    by rw [hptr]; dsimp only [F0]; framecalc using hm,
    hwbLen, ?_, fun wb' m' hwb'Len hm' => ?_⟩
  · have hwb' : (bytes (st.workPtr + st.subWorkOff) wb ⋆
        (bytes ccPtr (sliceBytes certBytes off len) ⋆ bytes 0#64 [] ⋆ F0)) m :=
      sep_mono (fun _ h => h) hwb
    framecalc using hwb'
  · rw [bytes_nil] at hm'
    have hr' : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes ccPtr (sliceBytes certBytes off len) ⋆ F0)) m' :=
      sep_mono (P := bytes (st.workPtr + st.subWorkOff) wb')
        (P' := region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat)
        (fun _ hb => hwb'Len ▸ bytes_to_region hb) (by framecalc using hm')
    unfold CheckMem
    rw [bytes_split_sliceBytes st.certPtr certBytes off len hIn h64]
    rw [hptr] at hr'; dsimp only [F0] at hr'; framecalc using hr'

private theorem wp_let_cmp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact he (by assumption)

private theorem wp_let_cmp_ne_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact he (by assumption)

private theorem wp_let_cmp_ult_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m)
    (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem wp_load_cell64_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (cell64 (p + off) v ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm off, ())) fun ⟨q, ⟨⟩⟩ =>
      .load i64 (Arg.var q) k) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hk

private theorem wp_let_cmp_uge_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hlt (by bv_omega)

private theorem wp_let_cmp_eq_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem cc_node_off0_toNat {u nCc : BitVec 64}
    (hu : u.toNat < nCc.toNat) (hn : nCc.toNat ≤ 0x4000000) :
    ((6#64 + 4#64 * u) * 4#64).toNat = 4 * (6 + 4 * u.toNat) := by
  simp only [BitVec.toNat_mul, BitVec.toNat_add]
  change (6 + 4 * u.toNat % 2 ^ 64) % 2 ^ 64 * 4 % 2 ^ 64 = _
  omega

private theorem cc_node_off_toNat {u nCc : BitVec 64} {k : BitVec 64}
    (hu : u.toNat < nCc.toNat) (hn : nCc.toNat ≤ 0x4000000) (hk : k.toNat ≤ 3) :
    ((6#64 + 4#64 * u + k) * 4#64).toNat = 4 * (6 + 4 * u.toNat + k.toNat) := by
  simp only [BitVec.toNat_mul, BitVec.toNat_add]
  change ((6 + 4 * u.toNat % 2 ^ 64) % 2 ^ 64 + k.toNat) % 2 ^ 64 * 4 % 2 ^ 64 = _
  omega

private theorem bv64_mul4_toNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul]; change x.toNat * 4 % 2 ^ 64 = _; omega

private theorem bv64_add_mul16_add_toNat {b i k : BitVec 64}
    (h : b.toNat + 16 * i.toNat + k.toNat < 2 ^ 64) :
    (b + i * 16#64 + k).toNat = b.toNat + 16 * i.toNat + k.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change ((b.toNat + i.toNat * 16 % 2 ^ 64) % 2 ^ 64 + k.toNat) % 2 ^ 64 = _
  omega

private theorem bv64_add_mul16_toNat {b i : BitVec 64}
    (h : b.toNat + 16 * i.toNat < 2 ^ 64) :
    (b + i * 16#64).toNat = b.toNat + 16 * i.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + i.toNat * 16 % 2 ^ 64) % 2 ^ 64 = _
  omega

private theorem bv64_add_add_mul4_toNat {b p k : BitVec 64}
    (h : b.toNat + 4 * (p.toNat + k.toNat) < 2 ^ 64) :
    (b + (p + k) * 4#64).toNat = b.toNat + 4 * (p.toNat + k.toNat) := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + (p.toNat + k.toNat) % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64 = _
  omega

private theorem bv64_add_mul4_toNat {b p : BitVec 64}
    (h : b.toNat + 4 * p.toNat < 2 ^ 64) :
    (b + p * 4#64).toNat = b.toNat + 4 * p.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + p.toNat * 4 % 2 ^ 64) % 2 ^ 64 = _
  omega

private theorem wp_subcc_hdr_checks {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nCc nEqs nDiseqs ccLen : BitVec 64} {body : Expr Val Cont [i64]}
    (hret0 : Q (0#64, ()) m)
    (hOk : nEqs.toNat ≤ 67108864 → nDiseqs.toNat ≤ 67108864 →
      ccLen = (6#64 + 4#64 * nCc + 2#64 * nEqs + 2#64 * nDiseqs) * 4#64 →
      wp Γ Q X body m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var nEqs, Arg.imm 67108864, ()))
        fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var nDiseqs, Arg.imm 67108864, ()))
        fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.mul i64) (Arg.imm 4, Arg.var nCc, ())) fun ⟨a1, ⟨⟩⟩ =>
                .let_ (Op.mk (.add i64) (Arg.imm 6, Arg.var a1, ())) fun ⟨a2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var nEqs, ())) fun ⟨a3, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var a2, Arg.var a3, ())) fun ⟨a4, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var nDiseqs, ())) fun ⟨a5, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64) (Arg.var a4, Arg.var a5, ())) fun ⟨a6, ⟨⟩⟩ =>
                          .let_ (Op.mk (.mul i64) (Arg.var a6, Arg.imm 4, ())) fun ⟨a7, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var ccLen, Arg.var a7, ())) fun ⟨c3, ⟨⟩⟩ =>
                              .jnz (Arg.var c3) (.ret (Arg.imm 0, ())) body))) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hOk (by bv_omega) (by bv_omega) (by assumption)

private theorem wp_subcc_eqs_and_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hJustEq : Γ.Has "sc_justify_eq" scJustifyEqSpec)
    (hCcSolve : Γ.Has "cc_solve_bytes" CC.solveBytesSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes ccBytes mapBytes wb : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)}
    {Fcm Fcc R Rcc Rmp : Mem 64 → Prop} {mem : Mem 64}
    {stepIdx soffBv ccPtr mapPtr ccLen nCc nEqs nDiseqs glhs grhs : BitVec 64}
    {step : DecodedStep}
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .cc01)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hsoffEq : soffBv.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat)
    (hccBytesLen : ccBytes.length = ccLen.toNat)
    (hmpBytesLen : mapBytes.length = 4 * nCc.toNat)
    (hcc60 : ccBytes.length < 2 ^ 60) (hmp60 : mapBytes.length < 2 ^ 60)
    (hccLenEq : ccBytes.length = 4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * nDiseqs.toNat))
    (hnCcPos : 0 < nCc.toNat) (hnCcMax : nCc.toNat ≤ 0x4000000)
    (hnEqMax : nEqs.toNat ≤ 0x4000000) (hnDiMax : nDiseqs.toNat ≤ 0x4000000)
    (hccNcc : (rd32Bs ccBytes 4).toNat = nCc.toNat)
    (hneE : nEqs.toNat = (rd32Bs ccBytes 8).toNat)
    (hndE : nDiseqs.toNat = (rd32Bs ccBytes 12).toNat)
    (hglE : glhs.toNat = (rd32Bs ccBytes 16).toNat)
    (hgrE : grhs.toNat = (rd32Bs ccBytes 20).toNat)
    (hnodes : ∀ u < nCc.toNat, CcNodeWireOk prob ccBytes mapBytes u)
    (hstepEq : stepIdx.toNat = st.curStep.toNat)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hmW : (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
        cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
        cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
        cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Fcm ⋆ R) mem)
    (hccMem : (bytes ccPtr ccBytes ⋆ Rcc) mem)
    (hmpMem : (bytes mapPtr mapBytes ⋆ Rmp) mem)
    (hwbLen : wb.length = st.subWorkLen.toNat)
    (hccM3 : (bytes ccPtr ccBytes ⋆ bytes 0#64 [] ⋆
        bytes (st.workPtr + st.subWorkOff) wb ⋆ Fcc) mem)
    (hUnfCc : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = st.subWorkLen.toNat →
        (bytes ccPtr ccBytes ⋆ bytes 0#64 [] ⋆
          bytes (st.workPtr + st.subWorkOff) wb' ⋆ Fcc) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m')
    (hret0 : Q (0#64, ()) mem)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ (s : DecodedStep) (ps : List (BitVec 32)),
          cert.steps[stepIdx.toNat]? = some s ∧
          routeAuxSubKind s.hdr.opc s.hdr.flags = some .cc01 ∧ CC.CcCheckValid ps) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jk, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var nEqs, ())) fun ⟨c1, ⟨⟩⟩ =>
            .jnz (Arg.var c1)
              (.let_ (Op.mk (.mul i64) (Arg.imm 4, Arg.var nCc, ())) fun ⟨a1, ⟨⟩⟩ =>
                .let_ (Op.mk (.add i64) (Arg.imm 6, Arg.var a1, ())) fun ⟨a2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var k, ())) fun ⟨a3, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var a2, Arg.var a3, ())) fun ⟨a4, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.var a4, Arg.imm 4, ())) fun ⟨a5, ⟨⟩⟩ =>
                        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                          (Arg.var ccPtr, Arg.var a5, ()) fun ⟨eu, ⟨⟩⟩ =>
                          .let_ (Op.mk (.mul i64) (Arg.imm 4, Arg.var nCc, ())) fun ⟨b1, ⟨⟩⟩ =>
                            .let_ (Op.mk (.add i64) (Arg.imm 6, Arg.var b1, ())) fun ⟨b2, ⟨⟩⟩ =>
                              .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var k, ())) fun ⟨b3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var b2, Arg.var b3, ())) fun ⟨b4, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var b4, Arg.imm 1, ())) fun ⟨b5, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var b5, Arg.imm 4, ())) fun ⟨b6, ⟨⟩⟩ =>
                                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                        (Arg.var ccPtr, Arg.var b6, ()) fun ⟨ev, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var eu, Arg.var nCc, ())) fun ⟨c2, ⟨⟩⟩ =>
                                          .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var ev, Arg.var nCc, ())) fun ⟨c3, ⟨⟩⟩ =>
                                              .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var eu, Arg.imm 4, ())) fun ⟨mu1, ⟨⟩⟩ =>
                                                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var mapPtr, Arg.var mu1, ()) fun ⟨mu, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var ev, Arg.imm 4, ())) fun ⟨mv1, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var mapPtr, Arg.var mv1, ()) fun ⟨mv, ⟨⟩⟩ =>
      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_justify_eq"
      (Arg.var st.workPtr, Arg.var soffBv, Arg.var mu, Arg.var mv, Arg.imm 0, ()) fun ⟨rcJ, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rcJ, Arg.imm 0, ())) fun ⟨c4, ⟨⟩⟩ =>
                                                            .jnz (Arg.var c4) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ())) fun ⟨k', ⟨⟩⟩ =>
                                                                .jump Jk (Arg.var k', ())))))
              (.group (sig := [[]])
                (fun _ => .cons (fun _ =>
                  .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun ⟨w1, ⟨⟩⟩ =>
                    .load i64 (Arg.var w1) fun wp0 =>
                      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun ⟨w2, ⟨⟩⟩ =>
                        .load i64 (Arg.var w2) fun swo =>
                          .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.var swo, ())) fun ⟨swp, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun ⟨w3, ⟨⟩⟩ =>
                              .load i64 (Arg.var w3) fun swl =>
      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "cc_solve_bytes"
      (Arg.var ccPtr, Arg.var ccLen, Arg.imm 0, Arg.imm 0, Arg.var swp, Arg.var swl, ())
        fun ⟨r, ⟨⟩⟩ =>
                                  .ret (Arg.var r, ())) .nil)
                fun ⟨Jd, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var nDiseqs, Arg.imm 0, ()))
        fun ⟨cd0, ⟨⟩⟩ =>
                    .jnz (Arg.var cd0)
                      (.group (sig := [[i64]])
                        (fun ⟨Jj, ⟨⟩⟩ => .cons (fun ⟨j, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var j, Arg.var nDiseqs, ()))
        fun ⟨cj1, ⟨⟩⟩ =>
                            .jnz (Arg.var cj1)
                              (.let_ (Op.mk (.mul i64) (Arg.imm 4, Arg.var nCc, ())) fun ⟨d1, ⟨⟩⟩ =>
                                .let_ (Op.mk (.add i64) (Arg.imm 6, Arg.var d1, ())) fun ⟨d2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var nEqs, ())) fun ⟨d3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var d2, Arg.var d3, ())) fun ⟨d4, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var j, ())) fun ⟨d5, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var d4, Arg.var d5, ())) fun ⟨d6, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var d6, Arg.imm 4, ())) fun ⟨d7, ⟨⟩⟩ =>
                                            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                              (Arg.var ccPtr, Arg.var d7, ()) fun ⟨du, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.imm 4, Arg.var nCc, ())) fun ⟨e1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.imm 6, Arg.var e1, ())) fun ⟨e2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var nEqs, ())) fun ⟨e3, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var e2, Arg.var e3, ())) fun ⟨e4, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var j, ())) fun ⟨e5, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var e4, Arg.var e5, ())) fun ⟨e6, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var e6, Arg.imm 1, ())) fun ⟨e7, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var e7, Arg.imm 4, ())) fun ⟨e8, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var ccPtr, Arg.var e8, ()) fun ⟨dv, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var du, Arg.var nCc, ())) fun ⟨cj2, ⟨⟩⟩ =>
      .jnz (Arg.var cj2) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var dv, Arg.var nCc, ()))
        fun ⟨cj3, ⟨⟩⟩ =>
      .jnz (Arg.var cj3) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var du, Arg.imm 4, ())) fun ⟨mdu1, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var mapPtr, Arg.var mdu1, ()) fun ⟨mdu, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var dv, Arg.imm 4, ())) fun ⟨mdv1, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var mapPtr, Arg.var mdv1, ()) fun ⟨mdv, ⟨⟩⟩ =>
      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_justify_eq"
      (Arg.var st.workPtr, Arg.var soffBv, Arg.var mdu, Arg.var mdv, Arg.imm 1, ()) fun ⟨rcD, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rcD, Arg.imm 0, ())) fun ⟨cj4, ⟨⟩⟩ =>
      .jnz (Arg.var cj4) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var j, Arg.imm 1, ())) fun ⟨j', ⟨⟩⟩ =>
      .jump Jj (Arg.var j', ())))))
                              (.jump Jd ())) .nil)
                        (fun ⟨Jj, ⟨⟩⟩ => .jump Jj (Arg.imm 0, ())))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var glhs, Arg.var nCc, ()))
        fun ⟨cg1, ⟨⟩⟩ =>
                        .jnz (Arg.var cg1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var grhs, Arg.var nCc, ()))
        fun ⟨cg2, ⟨⟩⟩ =>
                            .jnz (Arg.var cg2) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var glhs, Arg.imm 4, ())) fun ⟨mg1, ⟨⟩⟩ =>
                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                  (Arg.var mapPtr, Arg.var mg1, ()) fun ⟨mgl, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var grhs, Arg.imm 4, ())) fun ⟨mg2, ⟨⟩⟩ =>
                                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                      (Arg.var mapPtr, Arg.var mg2, ()) fun ⟨mgr, ⟨⟩⟩ =>
      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_justify_eq"
      (Arg.var st.workPtr, Arg.var soffBv, Arg.var mgl, Arg.var mgr, Arg.imm 1, ()) fun ⟨rcG, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rcG, Arg.imm 0, ())) fun ⟨cg3, ⟨⟩⟩ =>
      .jnz (Arg.var cg3) (.ret (Arg.imm 0, ())) (.jump Jd ())))))) .nil)
        (fun ⟨Jk, ⟨⟩⟩ => .jump Jk (Arg.imm 0, ()))) mem := by
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (SubCcEqsInv prob factTerms stepIdx.toNat step.hdr.concl ccBytes mapBytes
          nCc.toNat nEqs.toNat mem)
        (fun (k, ()) _ => nEqs.toNat - k.toNat) ?_ ?_
    · ftactic => rintro Jk hJk
      fsteps
      tactic => exact ⟨rfl, by bv_omega, fun _ _ _ _ _ hj => by bv_omega⟩
    · ftactic =>
        rintro Jk ⟨k, ⟨⟩⟩ mlK ⟨rfl, hkLe, heqsK⟩ ihK
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < nEqs.toNat := by bv_omega
          refine wp_rd32_at hRd32 hccMem hcc60 (by bv_omega) ?_
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hccMem hcc60 (by bv_omega) ?_
          have heuR := rd32Bv64_eq_rd32Bs_of_off ccBytes
            ((6 + 4 * nCc + 2 * k) * 4)
            (4 * (6 + 4 * nCc.toNat + 2 * k.toNat)) (by bv_omega)
          have hevR := rd32Bv64_eq_rd32Bs_of_off ccBytes
            ((6 + 4 * nCc + 2 * k + 1) * 4)
            (4 * (6 + 4 * nCc.toNat + 2 * k.toNat + 1)) (by bv_omega)
          generalize hgeu : rd32Bv64 ccBytes ((6 + 4 * nCc + 2 * k) * 4).toNat = euBv
          generalize hgev : rd32Bv64 ccBytes ((6 + 4 * nCc + 2 * k + 1) * 4).toNat = evBv
          rw [hgeu] at heuR; rw [hgev] at hevR; clear hgeu hgev
        fsteps_nogrp
        all_goals ftactic => try exact hret0
        ftactic =>
          have heuLt : euBv.toNat < nCc.toNat := by bv_omega
          have hevLt : evBv.toNat < nCc.toNat := by bv_omega
          refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
          have hmuR := rd32Bv64_eq_rd32Bs_of_off mapBytes (euBv * 4) (4 * euBv.toNat) (by bv_omega)
          have hmvR := rd32Bv64_eq_rd32Bs_of_off mapBytes (evBv * 4) (4 * evBv.toNat) (by bv_omega)
          generalize hgmu : rd32Bv64 mapBytes (euBv * 4).toNat = muBv
          generalize hgmv : rd32Bv64 mapBytes (evBv * 4).toNat = mvBv
          rw [hgmu] at hmuR; rw [hgmv] at hmvR; clear hgmu hgmv
        fcall hJustEq; rename_i rcJ hrcJ01 hrcJOk; fsteps_nogrp
        · tactic => exact hret0
        · tactic =>
            have hkn : (k + 1).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
            omega
        · tactic =>
            have hkn : (k + 1).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
            have hrc1 : rcJ = 1#64 := by
              rcases hrcJ01 with rfl | rfl
              · exact absurd rfl (by assumption)
              · rfl
            refine ⟨rfl, by omega, fun M hM hF hnc j hj => ?_⟩
            by_cases hjk : j < k.toNat
            · exact heqsK M hM hF hnc j hjk
            · have : j = k.toNat := by omega
              subst this
              have hEq := hrcJOk hrc1 M hM hF hnc
              split at hEq
              · dsimp only; rw [← heuR, ← hevR, ← hmuR, ← hmvR]
                exact ⟨heuLt, hevLt, hEq⟩
              · exact absurd rfl (by assumption)
      · ftactic =>
          have hkEq : k.toNat = nEqs.toNat := by bv_omega
          rw [hkEq] at heqsK
          refine wp_join_grp_mem (fun _ =>
            ∀ (M : Model (probToSig prob)), evalProb prob M →
              (∀ i < stepIdx.toNat, let raw := factTerms.getD i 0xFFFFFFFF#32
                raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
                evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
              ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
              if 0 < nDiseqs.toNat then
                ∀ j < nDiseqs.toNat,
                  let du := (rd32Bs ccBytes (4 * (6 + 4 * nCc.toNat +
                    2 * nEqs.toNat + 2 * j))).toNat
                  let dv := (rd32Bs ccBytes (4 * (6 + 4 * nCc.toNat +
                    2 * nEqs.toNat + 2 * j + 1))).toNat
                  du < nCc.toNat ∧ dv < nCc.toNat ∧
                  evalDagNode (probToDag prob) M (defaultVarEnv M)
                    (rd32Bs mapBytes (4 * du)).toNat ≠
                  evalDagNode (probToDag prob) M (defaultVarEnv M)
                    (rd32Bs mapBytes (4 * dv)).toNat
              else
                glhs.toNat < nCc.toNat ∧ grhs.toNat < nCc.toNat ∧
                evalDagNode (probToDag prob) M (defaultVarEnv M)
                  (rd32Bs mapBytes (4 * glhs.toNat)).toNat ≠
                evalDagNode (probToDag prob) M (defaultVarEnv M)
                  (rd32Bs mapBytes (4 * grhs.toNat)).toNat) ?_ ?_
        · ftactic => rintro hunit hgoalAll
          fsteps_nogrp
          tactic =>
            refine wp_cc_solve_ret hCcSolve hccM3 hccBytesLen.symm hwbLen.symm (by omega)
              (by omega) fun rcC wb' m' hwb'Len hrcC01 hm' hrcCOk => ?_
            refine hQ rcC m' hrcC01 (hUnfCc wb' m' (by omega) hm') fun hrc1 => ?_
            obtain ⟨ps, hbo, hvalid⟩ := hrcCOk hrc1
            exact ⟨⟨step, ps, hstep0, hroute, hvalid⟩,
              subCc_wire_sound hwf htyp hstep0 hconclLt hvalid hbo hccLenEq hnCcPos hccNcc
                hneE.symm hndE.symm hglE.symm hgrE.symm hnodes heqsK hgoalAll⟩
        · ftactic => rintro Jd hJd
          fsteps_nogrp
          · ftactic =>
              have hndPos : 0 < nDiseqs.toNat := by bv_omega
              refine wp_loop_inv (ts := [i64])
                (SubCcDiseqsInv prob factTerms stepIdx.toNat step.hdr.concl ccBytes mapBytes
                  nCc.toNat nEqs.toNat nDiseqs.toNat mlK)
                (fun (j, ()) _ => nDiseqs.toNat - j.toNat) ?_ ?_
            · ftactic => rintro Jj hJj
              fsteps
              tactic => exact ⟨rfl, by bv_omega, fun _ _ _ _ _ hr => by bv_omega⟩
            · ftactic =>
                rintro Jj ⟨j, ⟨⟩⟩ mlJ ⟨rfl, hjLe, hdiseqsJ⟩ ihJ
                try dsimp only [Blocks.get]
              fsteps_nogrp
              · ftactic =>
                  have hjLt : j.toNat < nDiseqs.toNat := by bv_omega
                  refine wp_rd32_at hRd32 hccMem hcc60 (by bv_omega) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_rd32_at hRd32 hccMem hcc60 (by bv_omega) ?_
                  have hduR := rd32Bv64_eq_rd32Bs_of_off ccBytes
                    ((6 + 4 * nCc + 2 * nEqs + 2 * j) * 4)
                    (4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat)) (by bv_omega)
                  have hdvR := rd32Bv64_eq_rd32Bs_of_off ccBytes
                    ((6 + 4 * nCc + 2 * nEqs + 2 * j + 1) * 4)
                    (4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * j.toNat + 1)) (by bv_omega)
                  generalize hgdu : rd32Bv64 ccBytes
                    ((6 + 4 * nCc + 2 * nEqs + 2 * j) * 4).toNat = duBv
                  generalize hgdv : rd32Bv64 ccBytes
                    ((6 + 4 * nCc + 2 * nEqs + 2 * j + 1) * 4).toNat = dvBv
                  rw [hgdu] at hduR; rw [hgdv] at hdvR; clear hgdu hgdv
                fsteps_nogrp
                all_goals ftactic => try exact hret0
                ftactic =>
                  have hduLt : duBv.toNat < nCc.toNat := by bv_omega
                  have hdvLt : dvBv.toNat < nCc.toNat := by bv_omega
                  refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
                  have hmuR :=
                    rd32Bv64_eq_rd32Bs_of_off mapBytes (duBv * 4) (4 * duBv.toNat) (by bv_omega)
                  have hmvR :=
                    rd32Bv64_eq_rd32Bs_of_off mapBytes (dvBv * 4) (4 * dvBv.toNat) (by bv_omega)
                  generalize hgmu : rd32Bv64 mapBytes (duBv * 4).toNat = muBv
                  generalize hgmv : rd32Bv64 mapBytes (dvBv * 4).toNat = mvBv
                  rw [hgmu] at hmuR; rw [hgmv] at hmvR; clear hgmu hgmv
                fcall hJustEq; rename_i rcD hrcD01 hrcDOk; fsteps_nogrp
                · tactic => exact hret0
                · tactic =>
                    have hjn : (j + 1).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add]; change (j.toNat + 1) % 2 ^ 64 = _; omega
                    omega
                · tactic =>
                    have hjn : (j + 1).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add]; change (j.toNat + 1) % 2 ^ 64 = _; omega
                    have hrc1 : rcD = 1#64 := by
                      rcases hrcD01 with rfl | rfl
                      · exact absurd rfl (by assumption)
                      · rfl
                    refine ⟨rfl, by omega, fun M hM hF hnc r hr => ?_⟩
                    by_cases hrj : r < j.toNat
                    · exact hdiseqsJ M hM hF hnc r hrj
                    · have : r = j.toNat := by omega
                      subst this
                      have hNe := hrcDOk hrc1 M hM hF hnc
                      split at hNe
                      · exact absurd (by assumption : (1 : BitVec 64) = 0#64) (by decide)
                      · dsimp only; rw [← hduR, ← hdvR, ← hmuR, ← hmvR]
                        exact ⟨hduLt, hdvLt, hNe⟩
              · tactic =>
                  have hjEq : j.toNat = nDiseqs.toNat := by bv_omega
                  rw [hjEq] at hdiseqsJ
                  intro M hM hF hnc
                  simp only [hndPos, ↓reduceIte]
                  exact hdiseqsJ M hM hF hnc
          · tactic => exact hret0
          · tactic => exact hret0
          · ftactic =>
              have hglLt : glhs.toNat < nCc.toNat := by bv_omega
              have hgrLt : grhs.toNat < nCc.toNat := by bv_omega
              refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hmpMem hmp60 (by bv_omega) ?_
              have hmglR :=
                rd32Bv64_eq_rd32Bs_of_off mapBytes (glhs * 4) (4 * glhs.toNat) (by bv_omega)
              have hmgrR :=
                rd32Bv64_eq_rd32Bs_of_off mapBytes (grhs * 4) (4 * grhs.toNat) (by bv_omega)
              generalize hgm1 : rd32Bv64 mapBytes (glhs * 4).toNat = mglBv
              generalize hgm2 : rd32Bv64 mapBytes (grhs * 4).toNat = mgrBv
              rw [hgm1] at hmglR; rw [hgm2] at hmgrR; clear hgm1 hgm2
            fcall hJustEq; rename_i rcG hrcG01 hrcGOk; fsteps_nogrp
            · tactic => exact hret0
            · tactic =>
                have hnd0 : ¬ 0 < nDiseqs.toNat := by bv_omega
                have hrc1 : rcG = 1#64 := by
                  rcases hrcG01 with rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                intro M hM hF hnc
                simp only [hnd0, ↓reduceIte]
                have hNe := hrcGOk hrc1 M hM hF hnc
                split at hNe
                · exact absurd (by assumption : (1 : BitVec 64) = 0#64) (by decide)
                · rw [← hmglR, ← hmgrR]
                  exact ⟨hglLt, hgrLt, hNe⟩

private theorem wp_subcc_tag1_body {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes ccBytes mapBytes : List UInt8}
    {Rpb Rmp : Mem 64 → Prop}
    {probPtr mapPtr nodeOff poolOff symOff nSyms u tidBv tagBv csymBv ca0Bv : BitVec 64}
    {Jt : Cont []}
    (hpv : ProbWireView probBytes prob) (htyp : ProbTyped prob)
    (hpbMem : (bytes probPtr probBytes ⋆ Rpb) m)
    (hmpMem : (bytes mapPtr mapBytes ⋆ Rmp) m)
    (hplen60 : probBytes.length < 2 ^ 60) (hmp60 : mapBytes.length < 2 ^ 60)
    (hmpBytesLen : mapBytes.length = 4 * u.toNat + (mapBytes.length - 4 * u.toNat))
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hsyEq : symOff.toNat = prob.hdr.layout.symOff)
    (hnsyEq : nSyms.toNat = prob.syms.size)
    (htidLt : tidBv.toNat < prob.nodes.size)
    (htidR : (rd32Bs mapBytes (4 * u.toNat)).toNat = tidBv.toNat)
    (htagE : tagBv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat))).toNat)
    (hcsE : csymBv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat + 1))).toNat)
    (hca0E : ca0Bv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat + 2))).toNat)
    (htag1 : tagBv = 1#64)
    (hret0 : Q (0#64, ()) m)
    (hJt : CcNodeWireOk prob ccBytes mapBytes u.toNat → Jt () m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var ca0Bv, Arg.var u, ()))
        fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var csymBv, Arg.var nSyms, ()))
        fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.mul i64) (Arg.var csymBv, Arg.imm 16, ())) fun ⟨s1, ⟨⟩⟩ =>
                .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var s1, ())) fun ⟨s2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var s2, Arg.imm 4, ())) fun ⟨s3, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var s3, ())
        fun ⟨sw1, ⟨⟩⟩ =>
                      .let_ (Op.mk (.lshr i64) (Arg.var sw1, Arg.imm 8, ())) fun ⟨sws, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var sws, Arg.imm 1, ())) fun ⟨c3, ⟨⟩⟩ =>
                          .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var tidBv, Arg.imm 16, ())) fun ⟨r1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var r1, ())) fun ⟨rec, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var rec, Arg.imm 8, ())) fun ⟨r8, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var r8, ())
        fun ⟨nw2, ⟨⟩⟩ =>
      .let_ (Op.mk (.and i64) (Arg.var nw2, Arg.imm 65535, ())) fun ⟨nop, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nop, Arg.imm 1, ())) fun ⟨c4, ⟨⟩⟩ =>
                                        .jnz (Arg.var c4) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.lshr i64) (Arg.var nw2, Arg.imm 16, ())) fun ⟨nar, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nar, Arg.imm 6, ())) fun ⟨c5, ⟨⟩⟩ =>
                                              .jnz (Arg.var c5) (.ret (Arg.imm 0, ()))
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var rec, ())
        fun ⟨po, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var rec, Arg.imm 4, ())) fun ⟨r4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var r4, ())
        fun ⟨na1, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var na1, Arg.imm 2, ())) fun ⟨c6, ⟨⟩⟩ =>
                                                        .jnz (Arg.var c6) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var po, Arg.imm 4, ())) fun ⟨p0a, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p0a, ())) fun ⟨p0b, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p0b, ())
        fun ⟨p0, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p0, Arg.var csymBv, ()))
        fun ⟨c7, ⟨⟩⟩ =>
      .jnz (Arg.var c7) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var po, Arg.imm 1, ())) fun ⟨po1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var po1, Arg.imm 4, ())) fun ⟨p1a, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p1a, ())) fun ⟨p1b, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p1b, ())
        fun ⟨p1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var ca0Bv, Arg.imm 4, ())) fun ⟨m0a, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var mapPtr, Arg.var m0a, ())
        fun ⟨m0, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p1, Arg.var m0, ())) fun ⟨c8, ⟨⟩⟩ =>
      .jnz (Arg.var c8) (.ret (Arg.imm 0, ())) (.jump Jt ()))))))))) m := by
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hsymB := hpv.sym_bound
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have hca0Lt : ca0Bv.toNat < u.toNat := by bv_omega
      have hcsLt : csymBv.toNat < prob.syms.size := by bv_omega
      obtain ⟨nd, hnd, hnd0, hnd1, hndop, hndar, _⟩ := hpv.node_get tidBv.toNat htidLt
      have hswO := bv64_add_mul16_add_toNat (b := symOff) (i := csymBv) (k := 4#64) (by bv_omega)
      have hnr0 := bv64_add_mul16_toNat (b := nodeOff) (i := tidBv) (by bv_omega)
      have hnr4 := bv64_add_mul16_add_toNat (b := nodeOff) (i := tidBv) (k := 4#64) (by bv_omega)
      have hnr8 := bv64_add_mul16_add_toNat (b := nodeOff) (i := tidBv) (k := 8#64) (by bv_omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (symOff + csymBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hswO]
            change _ + 4 + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hnr8]
            change _ + 8 + 4 ≤ _; omega) ?_
      have hopE := rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hndop
      have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hndar
      generalize hgw : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 8).toNat = nw2Bv
      rw [show (nodeOff + tidBv * 16#64 + 8#64).toNat =
        (nodeOff + tidBv * 16 + 8).toNat from rfl, hgw] at hopE harE
      clear hgw
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have hoS : nd.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by change nd.op.toNat = 1; bv_omega)
      have haS : nd.ar = .symApp := arityCode_eq_symApp_of_shr16 harE (by assumption)
      obtain ⟨_, hpb⟩ := pool_bound_of_typed_symApp htyp htidLt hnd haS
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hnr4]
            change _ + 4 + 4 ≤ _; omega) ?_
      have hpoE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) (by rw [hnr0]; omega) hnd0
      have hlnE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64)
        (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd1
      generalize hgpo : rd32Bv64 probBytes (nodeOff + tidBv * 16).toNat = poBv
      generalize hgln : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 4).toNat = a1Bv
      rw [show (nodeOff + tidBv * 16#64).toNat =
        (nodeOff + tidBv * 16).toNat from rfl, hgpo] at hpoE
      rw [show (nodeOff + tidBv * 16#64 + 4#64).toNat =
        (nodeOff + tidBv * 16 + 4).toNat from rfl, hgln] at hlnE
      clear hgpo hgln
    fsteps_nogrp
    ftactic =>
      have ha12 : nd.a1.toNat = 2 := by bv_omega
      have hp0 := hpv.pool_get nd.a0.toNat (by omega)
      have hp1 := hpv.pool_get (nd.a0.toNat + 1) (by omega)
      have hp0O := bv64_add_mul4_toNat (b := poolOff) (p := poBv) (by bv_omega)
      have hp1O := bv64_add_add_mul4_toNat (b := poolOff) (p := poBv) (k := 1#64) (by bv_omega)
      have hm0O := bv64_mul4_toNat (x := ca0Bv) (by bv_omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (poolOff + poBv * 4#64).toNat + 4 ≤ _; rw [hp0O]; omega) ?_
      have hp0R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + poBv * 4#64)
        (prob.hdr.layout.poolOff + 4 * nd.a0.toNat) (by rw [hp0O]; omega)
      generalize hgp0 : rd32Bv64 probBytes (poolOff + poBv * 4).toNat = p0Bv
      rw [show (poolOff + poBv * 4#64).toNat = (poolOff + poBv * 4).toNat from rfl, hgp0] at hp0R
      clear hgp0
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (poolOff + (poBv + 1#64) * 4#64).toNat + 4 ≤ _; rw [hp1O]
            change _ + 4 * (_ + 1) + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hmpMem hmp60
        (by change (ca0Bv * 4#64).toNat + 4 ≤ _; rw [hm0O]; omega) ?_
      have hp1R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (poBv + 1#64) * 4#64)
        (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1))
        (by rw [hp1O]; change _ + 4 * (_ + 1) = _; omega)
      have hm0R := rd32Bv64_eq_rd32Bs_of_off mapBytes (ca0Bv * 4#64) (4 * ca0Bv.toNat) hm0O
      generalize hgp1 : rd32Bv64 probBytes (poolOff + (poBv + 1) * 4).toNat = p1Bv
      generalize hgm0 : rd32Bv64 mapBytes (ca0Bv * 4).toNat = m0Bv
      rw [show (poolOff + (poBv + 1#64) * 4#64).toNat =
        (poolOff + (poBv + 1) * 4).toNat from rfl, hgp1] at hp1R
      rw [show (ca0Bv * 4#64).toNat = (ca0Bv * 4).toNat from rfl, hgm0] at hm0R
      clear hgp1 hgm0
    fsteps_nogrp
    tactic =>
      refine ⟨by omega, Or.inr (Or.inl ⟨by bv_omega, by omega, by omega,
        nd, by rwa [htidR], hoS, haS, ha12, ?_, ?_⟩)⟩
      · rw [hp0]; congr 1
        exact u32_eq_of_toNat (by rw [u32_ofNat_toNat (UInt32.toNat_lt _)]; bv_omega)
      · rw [hp1]; congr 1; rw [← hca0E]
        exact u32_eq_of_toNat (by rw [u32_ofNat_toNat (UInt32.toNat_lt _)]; bv_omega)

private theorem wp_subcc_tag2_body {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes ccBytes mapBytes : List UInt8}
    {Rpb Rmp : Mem 64 → Prop}
    {probPtr mapPtr nodeOff poolOff symOff nSyms u tidBv tagBv csymBv ca0Bv ca1Bv : BitVec 64}
    {Jt : Cont []}
    (hpv : ProbWireView probBytes prob) (htyp : ProbTyped prob)
    (hpbMem : (bytes probPtr probBytes ⋆ Rpb) m)
    (hmpMem : (bytes mapPtr mapBytes ⋆ Rmp) m)
    (hplen60 : probBytes.length < 2 ^ 60) (hmp60 : mapBytes.length < 2 ^ 60)
    (huMp : 4 * u.toNat ≤ mapBytes.length)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hsyEq : symOff.toNat = prob.hdr.layout.symOff)
    (hnsyEq : nSyms.toNat = prob.syms.size)
    (htidLt : tidBv.toNat < prob.nodes.size)
    (htidR : (rd32Bs mapBytes (4 * u.toNat)).toNat = tidBv.toNat)
    (htagE : tagBv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat))).toNat)
    (hcsE : csymBv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat + 1))).toNat)
    (hca0E : ca0Bv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat + 2))).toNat)
    (hca1E : ca1Bv.toNat = (rd32Bs ccBytes (4 * (6 + 4 * u.toNat + 3))).toNat)
    (htag2 : tagBv = 2#64)
    (hret0 : Q (0#64, ()) m)
    (hJt : CcNodeWireOk prob ccBytes mapBytes u.toNat → Jt () m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var ca0Bv, Arg.var u, ()))
        fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var ca1Bv, Arg.var u, ()))
        fun ⟨c1b, ⟨⟩⟩ =>
            .jnz (Arg.var c1b) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var csymBv, Arg.var nSyms, ()))
        fun ⟨c2, ⟨⟩⟩ =>
                .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                  (.let_ (Op.mk (.mul i64) (Arg.var csymBv, Arg.imm 16, ())) fun ⟨s1, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var s1, ())) fun ⟨s2, ⟨⟩⟩ =>
                      .let_ (Op.mk (.add i64) (Arg.var s2, Arg.imm 4, ())) fun ⟨s3, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var s3, ())
        fun ⟨sw1, ⟨⟩⟩ =>
                          .let_ (Op.mk (.lshr i64) (Arg.var sw1, Arg.imm 8, ())) fun ⟨sws, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var sws, Arg.imm 2, ())) fun ⟨c3, ⟨⟩⟩ =>
                              .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var tidBv, Arg.imm 16, ())) fun ⟨r1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var r1, ())) fun ⟨rec, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var rec, Arg.imm 8, ())) fun ⟨r8, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var r8, ())
        fun ⟨nw2, ⟨⟩⟩ =>
      .let_ (Op.mk (.and i64) (Arg.var nw2, Arg.imm 65535, ())) fun ⟨nop, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nop, Arg.imm 1, ())) fun ⟨c4, ⟨⟩⟩ =>
                                            .jnz (Arg.var c4) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.lshr i64) (Arg.var nw2, Arg.imm 16, ())) fun ⟨nar, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nar, Arg.imm 6, ())) fun ⟨c5, ⟨⟩⟩ =>
                                                  .jnz (Arg.var c5) (.ret (Arg.imm 0, ()))
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var rec, ())
        fun ⟨po, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var rec, Arg.imm 4, ())) fun ⟨r4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var r4, ())
        fun ⟨na1, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var na1, Arg.imm 3, ())) fun ⟨c6, ⟨⟩⟩ =>
                                                            .jnz (Arg.var c6) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var po, Arg.imm 4, ())) fun ⟨p0a, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p0a, ())) fun ⟨p0b, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p0b, ())
        fun ⟨p0, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p0, Arg.var csymBv, ()))
        fun ⟨c7, ⟨⟩⟩ =>
      .jnz (Arg.var c7) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var po, Arg.imm 1, ())) fun ⟨po1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var po1, Arg.imm 4, ())) fun ⟨p1a, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p1a, ())) fun ⟨p1b, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p1b, ())
        fun ⟨p1, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var ca0Bv, Arg.imm 4, ())) fun ⟨m0a, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var mapPtr, Arg.var m0a, ())
        fun ⟨m0, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p1, Arg.var m0, ())) fun ⟨c8, ⟨⟩⟩ =>
      .jnz (Arg.var c8) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var po, Arg.imm 2, ())) fun ⟨po2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var po2, Arg.imm 4, ())) fun ⟨p2a, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p2a, ())) fun ⟨p2b, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p2b, ())
        fun ⟨p2, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var ca1Bv, Arg.imm 4, ())) fun ⟨m1a, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var mapPtr, Arg.var m1a, ())
        fun ⟨m1, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p2, Arg.var m1, ())) fun ⟨c9, ⟨⟩⟩ =>
      .jnz (Arg.var c9) (.ret (Arg.imm 0, ())) (.jump Jt ()))))))))))) m := by
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hsymB := hpv.sym_bound
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have hca0Lt : ca0Bv.toNat < u.toNat := by bv_omega
      have hca1Lt : ca1Bv.toNat < u.toNat := by bv_omega
      have hcsLt : csymBv.toNat < prob.syms.size := by bv_omega
      obtain ⟨nd, hnd, hnd0, hnd1, hndop, hndar, _⟩ := hpv.node_get tidBv.toNat htidLt
      have hswO := bv64_add_mul16_add_toNat (b := symOff) (i := csymBv) (k := 4#64) (by bv_omega)
      have hnr0 := bv64_add_mul16_toNat (b := nodeOff) (i := tidBv) (by bv_omega)
      have hnr4 := bv64_add_mul16_add_toNat (b := nodeOff) (i := tidBv) (k := 4#64) (by bv_omega)
      have hnr8 := bv64_add_mul16_add_toNat (b := nodeOff) (i := tidBv) (k := 8#64) (by bv_omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (symOff + csymBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hswO]
            change _ + 4 + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hnr8]
            change _ + 8 + 4 ≤ _; omega) ?_
      have hopE := rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hndop
      have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hndar
      generalize hgw : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 8).toNat = nw2Bv
      rw [show (nodeOff + tidBv * 16#64 + 8#64).toNat =
        (nodeOff + tidBv * 16 + 8).toNat from rfl, hgw] at hopE harE
      clear hgw
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have hoS : nd.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by change nd.op.toNat = 1; bv_omega)
      have haS : nd.ar = .symApp := arityCode_eq_symApp_of_shr16 harE (by assumption)
      obtain ⟨_, hpb⟩ := pool_bound_of_typed_symApp htyp htidLt hnd haS
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hnr4]
            change _ + 4 + 4 ≤ _; omega) ?_
      have hpoE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) (by rw [hnr0]; omega) hnd0
      have hlnE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64)
        (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd1
      generalize hgpo : rd32Bv64 probBytes (nodeOff + tidBv * 16).toNat = poBv
      generalize hgln : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 4).toNat = a1Bv
      rw [show (nodeOff + tidBv * 16#64).toNat =
        (nodeOff + tidBv * 16).toNat from rfl, hgpo] at hpoE
      rw [show (nodeOff + tidBv * 16#64 + 4#64).toNat =
        (nodeOff + tidBv * 16 + 4).toNat from rfl, hgln] at hlnE
      clear hgpo hgln
    fsteps_nogrp
    ftactic =>
      have ha13 : nd.a1.toNat = 3 := by bv_omega
      have hp0 := hpv.pool_get nd.a0.toNat (by omega)
      have hp1 := hpv.pool_get (nd.a0.toNat + 1) (by omega)
      have hp2 := hpv.pool_get (nd.a0.toNat + 2) (by omega)
      have hp0O := bv64_add_mul4_toNat (b := poolOff) (p := poBv) (by bv_omega)
      have hp1O := bv64_add_add_mul4_toNat (b := poolOff) (p := poBv) (k := 1#64) (by bv_omega)
      have hp2O := bv64_add_add_mul4_toNat (b := poolOff) (p := poBv) (k := 2#64) (by bv_omega)
      have hm0O := bv64_mul4_toNat (x := ca0Bv) (by bv_omega)
      have hm1O := bv64_mul4_toNat (x := ca1Bv) (by bv_omega)
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (poolOff + poBv * 4#64).toNat + 4 ≤ _; rw [hp0O]; omega) ?_
      have hp0R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + poBv * 4#64)
        (prob.hdr.layout.poolOff + 4 * nd.a0.toNat) (by rw [hp0O]; omega)
      generalize hgp0 : rd32Bv64 probBytes (poolOff + poBv * 4).toNat = p0Bv
      rw [show (poolOff + poBv * 4#64).toNat = (poolOff + poBv * 4).toNat from rfl, hgp0] at hp0R
      clear hgp0
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (poolOff + (poBv + 1#64) * 4#64).toNat + 4 ≤ _; rw [hp1O]
            change _ + 4 * (_ + 1) + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hmpMem hmp60
        (by change (ca0Bv * 4#64).toNat + 4 ≤ _; rw [hm0O]; omega) ?_
      have hp1R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (poBv + 1#64) * 4#64)
        (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1))
        (by rw [hp1O]; change _ + 4 * (_ + 1) = _; omega)
      have hm0R := rd32Bv64_eq_rd32Bs_of_off mapBytes (ca0Bv * 4#64) (4 * ca0Bv.toNat) hm0O
      generalize hgp1 : rd32Bv64 probBytes (poolOff + (poBv + 1) * 4).toNat = p1Bv
      generalize hgm0 : rd32Bv64 mapBytes (ca0Bv * 4).toNat = m0Bv
      rw [show (poolOff + (poBv + 1#64) * 4#64).toNat =
        (poolOff + (poBv + 1) * 4).toNat from rfl, hgp1] at hp1R
      rw [show (ca0Bv * 4#64).toNat = (ca0Bv * 4).toNat from rfl, hgm0] at hm0R
      clear hgp1 hgm0
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hpbMem hplen60
        (by change (poolOff + (poBv + 2#64) * 4#64).toNat + 4 ≤ _; rw [hp2O]
            change _ + 4 * (_ + 2) + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hmpMem hmp60
        (by change (ca1Bv * 4#64).toNat + 4 ≤ _; rw [hm1O]; omega) ?_
      have hp2R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (poBv + 2#64) * 4#64)
        (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 2))
        (by rw [hp2O]; change _ + 4 * (_ + 2) = _; omega)
      have hm1R := rd32Bv64_eq_rd32Bs_of_off mapBytes (ca1Bv * 4#64) (4 * ca1Bv.toNat) hm1O
      generalize hgp2 : rd32Bv64 probBytes (poolOff + (poBv + 2) * 4).toNat = p2Bv
      generalize hgm1 : rd32Bv64 mapBytes (ca1Bv * 4).toNat = m1Bv
      rw [show (poolOff + (poBv + 2#64) * 4#64).toNat =
        (poolOff + (poBv + 2) * 4).toNat from rfl, hgp2] at hp2R
      rw [show (ca1Bv * 4#64).toNat = (ca1Bv * 4).toNat from rfl, hgm1] at hm1R
      clear hgp2 hgm1
    fsteps_nogrp
    tactic =>
      refine ⟨by omega, Or.inr (Or.inr ⟨by bv_omega, by omega, by omega,
        by omega, nd, by rwa [htidR], hoS, haS, ha13, ?_, ?_, ?_⟩)⟩
      · rw [hp0]; congr 1
        exact u32_eq_of_toNat (by rw [u32_ofNat_toNat (UInt32.toNat_lt _)]; bv_omega)
      · rw [hp1]; congr 1; rw [← hca0E]
        exact u32_eq_of_toNat (by rw [u32_ofNat_toNat (UInt32.toNat_lt _)]; bv_omega)
      · rw [hp2]; congr 1; rw [← hca1E]
        exact u32_eq_of_toNat (by rw [u32_ofNat_toNat (UInt32.toNat_lt _)]; bv_omega)

theorem sc_check_sub_cc_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hJustEq : Γ.Has "sc_justify_eq" scJustifyEqSpec)
    (hCcSolve : Γ.Has "cc_solve_bytes" CC.solveBytesSpec) :
    ∀ xs m Q X, scCheckSubCcSpec xs m Q X → Func.wp Γ sc_check_sub_cc_body xs m Q X := by
  rintro ⟨statePtr, stepIdx, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hst, hstepIdx, hstepLt, hinv, hm, hQ⟩
  subst hst; unfold Func.wp sc_check_sub_cc_body
  have hret0 : Q (0, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  obtain ⟨Fcm, hCmEq⟩ := checkMem_eq_subwork_cells st probBytes certBytes factTerms scopeWs litMapWs
  have hmW : (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
      cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
      cell64 (st.workPtr + 80) st.factOff ⋆ cell64 (st.workPtr + 104) st.subWorkOff ⋆
      cell64 (st.workPtr + 112) st.subWorkLen ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Fcm ⋆ R) mem := by
    rw [hCmEq] at hm; framecalc using hm
  have hinvKeep := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hsymB := hpv.sym_bound
  have hnnLt := hpv.nNodes_lt; have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hcbEx : ∃ Rcb : Mem 64 → Prop, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
    ⟨_, by framecalc using hmW⟩
  obtain ⟨Rcb, hcbMem⟩ := hcbEx
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
      refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 32 + 4 ≤ _; omega) ?_
      refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
      refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 44 + 4 ≤ _; omega) ?_
      have hstoEq := certSecOff_bv64_toNat hch (5 : BitVec 64)
        (by change cert.hdr.layout.stepOff < 2 ^ 64; omega)
      have hswEq := rd32Bv64_eq_of_off (32 : BitVec 64) rfl hcv.stepWords_eq
      have hauxOffE := certSecOff_bv64_toNat hch (6 : BitVec 64)
        (by change cert.hdr.layout.auxOff < 2 ^ 64; omega)
      have hauxSzE := rd32Bv64_eq_of_off (44 : BitVec 64) rfl hcv.auxBytes_eq
      generalize hg0 : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
        (5 : BitVec 64).toNat) = stepOff
      generalize hg1 : rd32Bv64 certBytes (32 : BitVec 64).toNat = swBv
      generalize hg2 : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
        (6 : BitVec 64).toNat) = auxBase
      generalize hg3 : rd32Bv64 certBytes (44 : BitVec 64).toNat = auxSzBv
      rw [hg0] at hstoEq; rw [hg1] at hswEq; rw [hg2] at hauxOffE; rw [hg3] at hauxSzE
      clear hg0 hg1 hg2 hg3
      change stepOff.toNat = cert.hdr.layout.stepOff at hstoEq
      change auxBase.toNat = cert.hdr.layout.auxOff at hauxOffE
      clear hcbMem Rcb
    fcall hFindStep; rename_i soff hsoffPos; fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        obtain ⟨_, rfl, _, rfl⟩ := hsoffPos (by bv_omega)
        obtain ⟨step, hstep0, hwEnd, hopcW, hflgW, hconclW, hnpW, hnaW, _, _, _, _, hargW⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        have hsoffEq : (BitVec.ofNat 64 (stepOff.toNat +
            4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat)).toNat =
            cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat := by
          rw [hstoEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        generalize hgs : BitVec.ofNat 64 (stepOff.toNat +
          4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat) = soffBv
        rw [hgs] at hsoffEq; clear hgs
        have hcbEx2 : ∃ Rcb : Mem 64 → Prop, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
          ⟨_, by framecalc using hmW⟩
        obtain ⟨Rcb, hcbMem⟩ := hcbEx2
        refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
      fsteps_nogrp
      ftactic => refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
      fsteps_nogrp
      ftactic => refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
        have hopcE := rd32Bv64_u16_of_off soffBv (by bv_omega) hopcW
        have hflgE := rd32Bv64_hi16_u16_of_off soffBv (by bv_omega) hflgW
        have hconclE := rd32Bv64_u32_of_off (soffBv + 4) (by bv_omega) hconclW
        have hnpE := rd32Bv64_u32_of_off (soffBv + 8) (by bv_omega) hnpW
        have hnaE := rd32Bv64_u32_of_off (soffBv + 12) (by bv_omega) hnaW
        generalize hgw0 : rd32Bv64 certBytes soffBv.toNat = w0Bv
        generalize hgc : rd32Bv64 certBytes (soffBv + 4).toNat = conclBv
        generalize hgp : rd32Bv64 certBytes (soffBv + 8).toNat = npBv
        generalize hga : rd32Bv64 certBytes (soffBv + 12).toNat = naBv
        rw [hgw0] at hopcE hflgE; rw [hgc] at hconclE; rw [hgp] at hnpE; rw [hga] at hnaE
        clear hgw0 hgc hgp hga
      fsteps_nogrp
      all_goals ftactic => try exact hret0
      ftactic =>
        have hopc130 : step.hdr.opc.toNat = 0x0082 := by
          rw [← hopcE]; have h0 : w0Bv &&& 65535 = 130 := by assumption
          change (w0Bv &&& 65535).toNat = 0x0082; rw [h0]; rfl
        have hflg0 : step.hdr.flags.toNat = 0 := by
          rw [← hflgE]; have h0 : w0Bv >>> OfNat.ofNat 16 = 0 := by assumption
          change (w0Bv >>> OfNat.ofNat 16).toNat = 0; rw [h0]; rfl
        have hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .cc01 :=
          cc_route_ok hopc130 hflg0
        have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by bv_omega
        have hsw32 : st.subWorkLen.toNat < 2 ^ 32 := by bv_omega
        have hna4 : step.hdr.nArg.toNat = 4 := by bv_omega
      fcall hTyped; rename_i rcT hrcT01 hrcTOk; fsteps_nogrp
      · tactic => exact hret0
      · ftactic =>
          have htyp : ProbTyped prob := by
            have h1 : rcT = 1#64 := by
              rcases hrcT01 with rfl | rfl
              · exact absurd rfl (by assumption)
              · rfl
            exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
        fsteps_nogrp
        ftactic => refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
        fsteps_nogrp
        ftactic => refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
        fsteps_nogrp
        ftactic => refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hcbMem hclen60 (by bv_omega) ?_
          clear hcbMem Rcb
          generalize hcco : rd32Bv64 certBytes (soffBv + (4 + npBv) * 4).toNat = ccOff
          generalize hccl : rd32Bv64 certBytes (soffBv + (4 + npBv) * 4 + 4).toNat = ccLen
          generalize hmpo : rd32Bv64 certBytes (soffBv + (4 + npBv) * 4 + 8).toNat = mapOff
          generalize hncc : rd32Bv64 certBytes (soffBv + (4 + npBv) * 4 + 12).toNat = nCc
          refine wp_subcc_bounds_check hret0 fun h1 h2 h3 h4 h5 h6 h7 h8 => ?_
          have hccIn : cert.hdr.layout.auxOff + ccOff.toNat + ccLen.toNat ≤ certBytes.length := by
            bv_omega
          have hmpIn : cert.hdr.layout.auxOff + mapOff.toNat + 4 * nCc.toNat ≤
              certBytes.length := by bv_omega
          have hccPtrEq := bv64_add_ofNat2 st.certPtr auxBase ccOff hauxOffE rfl (by omega)
          have hmpPtrEq := bv64_add_ofNat2 st.certPtr auxBase mapOff hauxOffE rfl (by omega)
          obtain ⟨ccBytes, Rcc, wb, Fcc, hccBytesLen, hccMem, hwbLen, hccM3, hUnfCc⟩ :=
            checkMem_focus_subcc_call hm hccPtrEq hccIn (by omega)
          obtain ⟨mapBytes, Rmp, hmpBytesLen, _, hmpMem0, _, _⟩ :=
            bytes_focus_slice_ex (m := mem) (p := st.certPtr) (bs := certBytes)
              (off := cert.hdr.layout.auxOff + mapOff.toNat) (len := 4 * nCc.toNat)
              (by framecalc using hmW) hmpIn (by omega)
          have hmpMem : (bytes (st.certPtr + auxBase + mapOff) mapBytes ⋆ Rmp) mem := by
            rw [hmpPtrEq]; exact hmpMem0
          clear hmpMem0
          have hmp60 : mapBytes.length < 2 ^ 60 := by omega
        fsteps_nogrp
        ftactic =>
          have hcc60 : ccBytes.length < 2 ^ 60 := by omega
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          refine wp_let_cmp_ne_imm_ret0 hret0 fun _ => ?_
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          refine wp_let_cmp_ne_ret0 hret0 fun hccNccBv => ?_
          have hccNcc : (rd32Bs ccBytes 4).toNat = nCc.toNat := by
            have h2 := congrArg BitVec.toNat hccNccBv
            rwa [rd32Bv64_toNat] at h2
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          refine wp_rd32_imm hRd32 hccMem hcc60 (by bv_omega) ?_
          have hneE := rd32Bv64_eq_rd32Bs_of_off ccBytes (8 : BitVec 64) 8 rfl
          have hndE := rd32Bv64_eq_rd32Bs_of_off ccBytes (12 : BitVec 64) 12 rfl
          have hglE := rd32Bv64_eq_rd32Bs_of_off ccBytes (16 : BitVec 64) 16 rfl
          have hgrE := rd32Bv64_eq_rd32Bs_of_off ccBytes (20 : BitVec 64) 20 rfl
          generalize hgne : rd32Bv64 ccBytes (8 : BitVec 64).toNat = nEqs
          generalize hgnd : rd32Bv64 ccBytes (12 : BitVec 64).toNat = nDiseqs
          generalize hggl : rd32Bv64 ccBytes (16 : BitVec 64).toNat = glhs
          generalize hggr : rd32Bv64 ccBytes (20 : BitVec 64).toNat = grhs
          rw [hgne] at hneE; rw [hgnd] at hndE; rw [hggl] at hglE; rw [hggr] at hgrE
          clear hgne hgnd hggl hggr
          refine wp_subcc_hdr_checks hret0 fun hnEqMax hnDiMax hccLenBv => ?_
          have hnCcPos : 0 < nCc.toNat := h5
          have hnCcMax : nCc.toNat ≤ 0x4000000 := h6
          have hccLenEq : ccBytes.length =
              4 * (6 + 4 * nCc.toNat + 2 * nEqs.toNat + 2 * nDiseqs.toNat) := by
            have h1 := congrArg BitVec.toNat hccLenBv
            bv_omega
          have hpbEx : ∃ Rpb : Mem 64 → Prop, (bytes st.probPtr probBytes ⋆ Rpb) mem :=
            ⟨_, by framecalc using hmW⟩
          obtain ⟨Rpb, hpbMem⟩ := hpbEx
          refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
          refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
          refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
          refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 12 + 4 ≤ probBytes.length; omega) ?_
          have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
            (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
          have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
            (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
          have hsyEq := probSecOff_bv64_toNat hph (1 : BitVec 64)
            (by change prob.hdr.layout.symOff < 2 ^ 64; omega)
          have hnsyEq := rd32Bv64_eq_of_off (12 : BitVec 64) rfl hpv.nSyms_eq
          generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
            (2 : BitVec 64).toNat) = nodeOff
          generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
            (3 : BitVec 64).toNat) = poolOff
          generalize hgsy : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
            (1 : BitVec 64).toNat) = symOff
          generalize hgns : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSyms
          rw [hgn] at hnoEq; rw [hgp] at hpoEq; rw [hgsy] at hsyEq; rw [hgns] at hnsyEq
          clear hgn hgp hgsy hgns
          change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
          change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
          change symOff.toNat = prob.hdr.layout.symOff at hsyEq
          clear hProbSec hCertSec hFindStep hTyped hrcTOk hrcT01 hsoffPos hwEnd hopcW hflgW
            hconclW hnpW hnaW hargW hstoEq hswEq hstepB hauxB
          refine wp_loop_inv (ts := [i64]) (SubCcNodesInv prob ccBytes mapBytes nCc.toNat mem)
            (fun (u, ()) _ => nCc.toNat - u.toNat) ?_ ?_
        · ftactic => rintro Ju hJu
          fsteps
          tactic => exact ⟨rfl, by bv_omega, fun _ hj => by bv_omega⟩
        · ftactic =>
            rintro Ju ⟨u, ⟨⟩⟩ mlU ⟨rfl, huLe, hnodesU⟩ ihU
            try dsimp only [Blocks.get]
            refine wp_let_cmp_ult_split (fun huLt => ?_) (fun huGe => ?_)
          · ftactic =>
              have hnpnEx : ∃ Rnp : Mem 64 → Prop,
                  (cell64 (st.workPtr + 48) st.nProbNodes ⋆ Rnp) mlU := ⟨_, by framecalc using hmW⟩
              obtain ⟨Rnp, hnpnMem⟩ := hnpnEx
              clear hmW hm hinvKeep hJustEq hCcSolve hccM3 hUnfCc hQ hstep0 hroute
                hconclLt hsw32 hsoffEq hccNcc hneE hndE hglE hgrE hwbLen
            fsteps_nogrp
            ftactic =>
              have hu4 : (u * 4#64).toNat = 4 * u.toNat := bv64_mul4_toNat (by omega)
              refine wp_rd32_at hRd32 hmpMem hmp60
                (by change (u * 4#64).toNat + 4 ≤ _; rw [hu4]; omega) ?_
              have htidE := rd32Bv64_eq_rd32Bs_of_off mapBytes (u * 4) (4 * u.toNat) hu4
              generalize hgt : rd32Bv64 mapBytes (u * 4).toNat = tidBv
              rw [hgt] at htidE; clear hgt
              refine wp_load_cell64_at hnpnMem ?_
              refine wp_let_cmp_uge_ret0 hret0 fun htidLt0 => ?_
              have htidLt : tidBv.toNat < prob.nodes.size := by rw [← hnpn]; exact htidLt0
              have htidR : (rd32Bs mapBytes (4 * u.toNat)).toNat = tidBv.toNat := htidE.symm
              have hcc0 := cc_node_off0_toNat huLt hnCcMax
              have hcc1 := cc_node_off_toNat (k := 1#64) huLt hnCcMax (by decide)
              have hcc2 := cc_node_off_toNat (k := 2#64) huLt hnCcMax (by decide)
              have hcc3 := cc_node_off_toNat (k := 3#64) huLt hnCcMax (by decide)
              clear hnpnMem Rnp htidLt0
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hccMem hcc60
                (by change ((6#64 + 4#64 * u) * 4#64).toNat + 4 ≤ _; rw [hcc0]; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hccMem hcc60
                (by change ((6#64 + 4#64 * u + 1#64) * 4#64).toNat + 4 ≤ _
                    rw [hcc1]; change 4 * (6 + 4 * u.toNat + 1) + 4 ≤ _; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hccMem hcc60
                (by change ((6#64 + 4#64 * u + 2#64) * 4#64).toNat + 4 ≤ _
                    rw [hcc2]; change 4 * (6 + 4 * u.toNat + 2) + 4 ≤ _; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hccMem hcc60
                (by change ((6#64 + 4#64 * u + 3#64) * 4#64).toNat + 4 ≤ _
                    rw [hcc3]; change 4 * (6 + 4 * u.toNat + 3) + 4 ≤ _; omega) ?_
              have htagE := rd32Bv64_eq_rd32Bs_of_off ccBytes ((6 + 4 * u) * 4)
                (4 * (6 + 4 * u.toNat)) hcc0
              have hcsE := rd32Bv64_eq_rd32Bs_of_off ccBytes ((6 + 4 * u + 1) * 4)
                (4 * (6 + 4 * u.toNat + 1)) hcc1
              have hca0E := rd32Bv64_eq_rd32Bs_of_off ccBytes ((6 + 4 * u + 2) * 4)
                (4 * (6 + 4 * u.toNat + 2)) hcc2
              have hca1E := rd32Bv64_eq_rd32Bs_of_off ccBytes ((6 + 4 * u + 3) * 4)
                (4 * (6 + 4 * u.toNat + 3)) hcc3
              generalize hgtg : rd32Bv64 ccBytes ((6 + 4 * u) * 4).toNat = tagBv
              generalize hgcs : rd32Bv64 ccBytes ((6 + 4 * u + 1) * 4).toNat = csymBv
              generalize hgc0 : rd32Bv64 ccBytes ((6 + 4 * u + 2) * 4).toNat = ca0Bv
              generalize hgc1 : rd32Bv64 ccBytes ((6 + 4 * u + 3) * 4).toNat = ca1Bv
              rw [hgtg] at htagE; rw [hgcs] at hcsE; rw [hgc0] at hca0E; rw [hgc1] at hca1E
              clear hgtg hgcs hgc0 hgc1 hcc0 hcc1 hcc2 hcc3
              refine wp_join_grp_mem (fun _ => CcNodeWireOk prob ccBytes mapBytes u.toNat) ?_ ?_
            · ftactic => rintro _ hokU
              fsteps_nogrp
              · tactic =>
                  have hun : (u + 1).toNat = u.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (u.toNat + 1) % 2 ^ 64 = _; omega
                  omega
              · tactic =>
                  have hun : (u + 1).toNat = u.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (u.toNat + 1) % 2 ^ 64 = _; omega
                  refine ⟨rfl, by omega, fun j hj => ?_⟩
                  by_cases hju : j < u.toNat
                  · exact hnodesU j hju
                  · have : j = u.toNat := by omega
                    subst this; exact hokU
            · ftactic =>
                rintro Jt hJt
                refine wp_let_cmp_eq_imm_split (fun htag0 => ?_) (fun _ => ?_)
              · -- tag == 0
                tactic =>
                  refine wp_let_cmp_ne_ret0 hret0 fun hcsEq => ?_
                  simp only [wp]
                  exact hJt () ⟨by omega, Or.inl ⟨by rw [← htagE, htag0]; rfl,
                    by rw [← hcsE, hcsEq, htidR]⟩⟩
              · ftactic =>
                  refine wp_join_grp (fun p m' => Jt p m') (fun _ _ h => h) ?_
                ftactic =>
                  rintro Jt1 hJt1
                  refine wp_let_cmp_eq_imm_split (fun htag1 => ?_) (fun _ => ?_)
                · tactic =>
                    exact wp_subcc_tag1_body hRd32 hpv htyp hpbMem hmpMem hplen60 hmp60
                      (by omega) hnoEq hpoEq hsyEq hnsyEq htidLt htidR
                      htagE hcsE hca0E htag1 hret0 (fun hok => hJt1 () mlU (hJt () hok))
                · ftactic => refine wp_let_cmp_eq_imm_split (fun htag2 => ?_) (fun _ => ?_)
                  · tactic =>
                      exact wp_subcc_tag2_body hRd32 hpv htyp hpbMem hmpMem hplen60 hmp60
                        (by omega) hnoEq hpoEq hsyEq hnsyEq htidLt htidR
                        htagE hcsE hca0E hca1E htag2 hret0 (fun hok => hJt1 () mlU (hJt () hok))
                  · -- else
                    tactic => simp only [wp]; exact hret0
          · -- After node loop: `u = nCc`
            tactic =>
              have huEq : u.toNat = nCc.toNat := Nat.le_antisymm huLe huGe
              rw [huEq] at hnodesU
              exact wp_subcc_eqs_and_call hRd32 hJustEq hCcSolve hinvKeep hwf htyp hstep0 hroute
                hconclLt hsw32 hsoffEq hccBytesLen hmpBytesLen hcc60 hmp60
                hccLenEq hnCcPos hnCcMax hnEqMax hnDiMax hccNcc hneE hndE hglE hgrE
                hnodesU hstepIdx hm hmW hccMem hmpMem hwbLen hccM3 hUnfCc hret0 hQ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
