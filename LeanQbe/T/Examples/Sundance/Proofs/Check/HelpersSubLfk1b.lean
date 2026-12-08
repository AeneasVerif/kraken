/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# FrameCalc WP Proofs: Linear Expression Accumulator (`HelpersSubLfk1b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings)
`sc_lin_accum_expr` in `Sundance/Check/SubCcLfk.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC

public section

/-! ## 4. `sc_lin_accum_expr_wp` -/

private def stkPairs (stkWs : List (BitVec 64)) (sp : Nat) : List (Nat × Int) :=
  (List.range sp).map fun i =>
    ((stkWs.getD (2 * i) 0#64).toNat, (stkWs.getD (2 * i + 1) 0#64).toInt)

private theorem stkPairs_zero (stkWs : List (BitVec 64)) : stkPairs stkWs 0 = [] := rfl

private theorem stkPairs_succ (stkWs : List (BitVec 64)) (sp : Nat) :
    stkPairs stkWs (sp + 1) =
      stkPairs stkWs sp ++
        [((stkWs.getD (2 * sp) 0#64).toNat, (stkWs.getD (2 * sp + 1) 0#64).toInt)] := by
  simp [stkPairs, List.range_succ]

private theorem stkPairs_congr {s1 s2 : List (BitVec 64)} {sp : Nat}
    (h : ∀ i < 2 * sp, s1.getD i 0#64 = s2.getD i 0#64) :
    stkPairs s1 sp = stkPairs s2 sp := by
  unfold stkPairs
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [h (2 * i) (by omega), h (2 * i + 1) (by omega)]

private theorem list_getD_set_eq {α : Type} (l : List α) (i : Nat) (x d : α)
    (hi : i < l.length) : (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem list_getD_set_ne {α : Type} (l : List α) (i j : Nat) (x d : α)
    (hne : i ≠ j) : (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem list_map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ j => simp [ih]

private theorem list_getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

private def prob_node_kind_is (prob : SundanceProb) (tid arithSort : Nat) : Prop :=
  tid < prob.nodes.size ∧
  ∃ n : NodeRec, prob.nodes[tid]? = some n ∧
  ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
    ArithSortKindOk arithSort sr.kind

private theorem prob_node_kind_is_of_int {prob : SundanceProb} {tid arithSort : Nat}
    (h : prob_node_kind_is prob tid 0) : prob_node_kind_is prob tid arithSort := by
  obtain ⟨hlt, n, hn, sr, hsr, hk⟩ := h
  simp [ArithSortKindOk] at hk
  refine ⟨hlt, n, hn, sr, hsr, ?_⟩
  by_cases ha : arithSort = 0 <;> simp [ArithSortKindOk, ha, hk]

private def LinStateOk (prob : SundanceProb) (probBytes vmapBytes : List UInt8)
    (probPtr vmapPtr scratchPtr : BitVec 64)
    (rootTid scale : BitVec 64) (nVars arithSort : Nat)
    (accWs0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (sp : Nat) (m : Mem 64) : Prop :=
  sp ≤ 64 ∧
  ∃ (accWs stkWs : List (BitVec 64)),
    accWs.length = nVars ∧ stkWs.length = 128 ∧
    (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + BitVec.ofNat 64 (8 * nVars)) stkWs ⋆ R) m ∧
    (∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000) ∧
    (∀ i < sp, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort) ∧
    (∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs sp) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs sp) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)

private def LinAccumInv (prob : SundanceProb) (probBytes vmapBytes : List UInt8)
    (probPtr vmapPtr scratchPtr : BitVec 64)
    (rootTid scale : BitVec 64) (nVars arithSort : Nat)
    (accWs0 : List (BitVec 64)) (R : Mem 64 → Prop) :
    Tup Val [i64, i64] → Mem 64 → Prop :=
  fun (sp, budget, ()) m =>
    budget.toNat ≤ 256 ∧
    LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R sp.toNat m

private theorem evalLinAcc_set_add_int {prob : SundanceProb} (M : Model (probToSig prob))
    (ρ : VarEnv M) {vmapBytes : List UInt8} {nVars v : Nat}
    {accWs : List (BitVec 64)} {nv sc : BitVec 64}
    (hlen : accWs.length = nVars) (hv : v < nVars)
    (hadd : nv.toInt = (accWs.getD v 0#64).toInt + sc.toInt) :
    evalLinAcc (mkLfkIntCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars)
      ((accWs.set v nv).map BitVec.toInt) nVars =
    evalLinAcc (mkLfkIntCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars)
      (accWs.map BitVec.toInt) nVars +
      sc.toInt • (mkLfkIntCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars).get v := by
  have h1 : (accWs.set v nv).map BitVec.toInt =
      (accWs.map BitVec.toInt).set v ((accWs.map BitVec.toInt).getD v 0 + sc.toInt) := by
    rw [list_map_set, show (0 : Int) = BitVec.toInt 0#64 from rfl, list_getD_map, hadd]
  rw [h1]
  exact sumRange_update_add _ _ v sc.toInt nVars hv (by simp [hlen])

private theorem evalLinAcc_set_add_real {prob : SundanceProb} (M : Model (probToSig prob))
    (ρ : VarEnv M) {vmapBytes : List UInt8} {nVars v : Nat}
    {accWs : List (BitVec 64)} {nv sc : BitVec 64}
    (hlen : accWs.length = nVars) (hv : v < nVars)
    (hadd : nv.toInt = (accWs.getD v 0#64).toInt + sc.toInt) :
    let _ : RealField M.R := M.realField
    evalLinAcc (mkLfkRealCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars)
      ((accWs.set v nv).map BitVec.toInt) nVars =
    evalLinAcc (mkLfkRealCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars)
      (accWs.map BitVec.toInt) nVars +
      sc.toInt • (mkLfkRealCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars).get v := by
  letI : RealField M.R := M.realField
  have h1 : (accWs.set v nv).map BitVec.toInt =
      (accWs.map BitVec.toInt).set v ((accWs.map BitVec.toInt).getD v 0 + sc.toInt) := by
    rw [list_map_set, show (0 : Int) = BitVec.toInt 0#64 from rfl, list_getD_map, hadd]
  rw [h1]
  exact sumRange_update_add _ _ v sc.toInt nVars hv (by simp [hlen])

private theorem lfk_ctx_get_zero_int (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    (mkLfkIntCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

private theorem lfk_ctx_get_zero_real (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    let _ : RealField M.R := M.realField
    (mkLfkRealCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkRealCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

private theorem lfk_ctx_get_var_int (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmapBytes : List UInt8) {nVars v : Nat} (hv1 : 1 ≤ v) (hvLt : v < nVars) :
    (mkLfkIntCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars).get v =
      evalIntNode prob M ρ (rd32Bs vmapBytes (4 * (1 + v))).toNat := by
  unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (by omega)]
  have hne : (v == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, vmapListFromBytes,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvLt,
    Option.map_some, Option.getD_some]

private theorem lfk_ctx_get_var_real (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmapBytes : List UInt8) {nVars v : Nat} (hv1 : 1 ≤ v) (hvLt : v < nVars) :
    (mkLfkRealCtx prob M ρ (vmapListFromBytes vmapBytes nVars) nVars).get v =
      evalRealNode prob M ρ (rd32Bs vmapBytes (4 * (1 + v))).toNat := by
  unfold mkLfkRealCtx; rw [rarrayOfFn_get _ (by omega)]
  have hne : (v == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, vmapListFromBytes,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvLt,
    Option.map_some, Option.getD_some]

private theorem region1024_carve_stk {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1024 ⋆ R) m) :
    ∃ stkWs : List (BitVec 64), stkWs.length = 128 ∧
      (array (t := i64) p stkWs ⋆ R) m := by
  obtain ⟨stkWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := 128) (by omega) (by omega) hm
  refine ⟨stkWs, hlen, ?_⟩
  rw [show (1024 - 8 * 128 : Nat) = 0 by rfl, region_zero] at hm1
  framecalc using hm1

private theorem array128_to_region1024 {p : BitVec 64} {stkWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : stkWs.length = 128)
    (hm : (array (t := i64) p stkWs ⋆ R) m) :
    (region p 1024 ⋆ R) m :=
  sep_mono (fun m0 ha => by
    have ha64 : array64 p stkWs m0 := by rwa [array64_eq_array]
    obtain ⟨bs, hbsLen, hbs⟩ := array64_to_bytes_ex p stkWs (by omega) ha64
    have hreg := bytes_to_region hbs
    rwa [hbsLen, hlen] at hreg) hm

private theorem zsmul_ofInt_real {R : Type} [RealField R] (s c : Int) :
    (s * c) • (1 : R) = s • RealField.ofInt c := by
  rw [Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Semiring.mul_one,
    Lean.Grind.Ring.zsmul_eq_intCast_mul]
  change RealField.ofInt (s * c) = RealField.ofInt s * RealField.ofInt c
  exact RealField.ofInt_mul s c

private theorem zsmul_mul_ofInt_real {R : Type} [RealField R] (s c : Int) (x : R) :
    (s * c) • x = s • (RealField.ofInt c * x) := by
  rw [Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.zsmul_eq_intCast_mul,
    ← Lean.Grind.Semiring.mul_assoc]
  congr 1
  change RealField.ofInt (s * c) = RealField.ofInt s * RealField.ofInt c
  exact RealField.ofInt_mul s c

private theorem probTyped_arith_children {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {nd : NodeRec} (hlt : tid < prob.nodes.size) (hnd : prob.nodes[tid]? = some nd) :
    (nd.ar = .inline1 ∧ nd.op = NodeOp.intNegOp.toUInt16 →
      prob_node_kind_is prob nd.a0.toNat 0) ∧
    (nd.ar = .inline1 ∧ nd.op = NodeOp.realNegOp.toUInt16 →
      prob_node_kind_is prob nd.a0.toNat 1) ∧
    (nd.ar = .inline2 ∧ (nd.op = NodeOp.intAdd.toUInt16 ∨ nd.op = NodeOp.intSub.toUInt16 ∨
      nd.op = NodeOp.intMul.toUInt16) →
      prob_node_kind_is prob nd.a0.toNat 0 ∧ prob_node_kind_is prob nd.a1.toNat 0) ∧
    (nd.ar = .inline2 ∧ (nd.op = NodeOp.realAdd.toUInt16 ∨ nd.op = NodeOp.realSub.toUInt16 ∨
      nd.op = NodeOp.realMul.toUInt16) →
      prob_node_kind_is prob nd.a0.toNat 1 ∧ prob_node_kind_is prob nd.a1.toNat 1) ∧
    (nd.ar = .pooled ∧ nd.op = NodeOp.intAdd.toUInt16 →
      nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
      ∀ k < nd.a1.toNat, ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        prob_node_kind_is prob pk.toNat 0) ∧
    (nd.ar = .pooled ∧ nd.op = NodeOp.realAdd.toUInt16 →
      nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
      ∀ k < nd.a1.toNat, ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        prob_node_kind_is prob pk.toNat 1) ∧
    (nd.ar = .inline1 ∧ nd.op = NodeOp.toReal.toUInt16 →
      prob_node_kind_is prob nd.a0.toNat 0) := by
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hnd, Option.some.injEq] at hn'; subst hn'
  have getLt : ∀ {id : Nat} {c : NodeRec}, prob.nodes[id]? = some c → id < prob.nodes.size := by
    intro id c hc
    cases Nat.lt_or_ge id prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hc; cases hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨c0, hc0, sk0, hsk0, hcs⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcs
    exact ⟨getLt hc0, c0, hc0, sk0, hsk0, by simp [ArithSortKindOk, hcs.1]⟩
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨c0, hc0, sk0, hsk0, hcs⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcs
    exact ⟨getLt hc0, c0, hc0, sk0, hsk0, by simp [ArithSortKindOk, hcs.1]⟩
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcs⟩ := hbody
    rcases hop with hp | hp | hp <;> (
      rw [hp, NodeOp.ofUInt16?_toUInt16] at hcs
      exact ⟨⟨getLt hc0, c0, hc0, sk0, hsk0, by simp [ArithSortKindOk, hcs.1]⟩,
             ⟨getLt hc1, c1, hc1, sk1, hsk1, by simp [ArithSortKindOk, hcs.2.1]⟩⟩)
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, hcs⟩ := hbody
    rcases hop with hp | hp | hp <;> (
      rw [hp, NodeOp.ofUInt16?_toUInt16] at hcs
      exact ⟨⟨getLt hc0, c0, hc0, sk0, hsk0, by simp [ArithSortKindOk, hcs.1]⟩,
             ⟨getLt hc1, c1, hc1, sk1, hsk1, by simp [ArithSortKindOk, hcs.2.1]⟩⟩)
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨hpb, hcs⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcs
    exact ⟨hpb, fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hi⟩ := hcs.2 k hk
      exact ⟨pk, hpk, getLt hck, ck, hck, sk, hsk, by simp [ArithSortKindOk, hi]⟩⟩
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨hpb, hcs⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcs
    exact ⟨hpb, fun k hk => by
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hr⟩ := hcs.2 k hk
      exact ⟨pk, hpk, getLt hck, ck, hck, sk, hsk, by simp [ArithSortKindOk, hr]⟩⟩
  · rintro ⟨har, hop⟩; rw [har] at hbody
    obtain ⟨c0, hc0, sk0, hsk0, hcs⟩ := hbody
    rw [hop, NodeOp.ofUInt16?_toUInt16] at hcs
    exact ⟨getLt hc0, c0, hc0, sk0, hsk0, by simp [ArithSortKindOk, hcs.1]⟩

private theorem lin_extract_list_eq {prob : SundanceProb} {a0 a1 : Nat}
    (hpb : a0 + a1 ≤ prob.pool.size) :
    (List.range a1).map (fun k => (prob.pool.getD (a0 + k) 0).toNat) =
      (prob.pool.extract a0 (a0 + a1)).toList.map UInt32.toNat := by
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  have hkLt : k < a1 := by simp at hk1; exact hk1
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, Array.getElem_extract,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : a0 + k < prob.pool.size),
    Option.getD_some]

private theorem lin_stack_push1_eq {stkWs : List (BitVec 64)} {sp : Nat}
    {t0 s0 : BitVec 64} (hsp : sp < 64) (hlen : stkWs.length = 128) :
    stkPairs ((stkWs.set (2 * sp) t0).set (2 * sp + 1) s0) (sp + 1) =
      stkPairs stkWs sp ++ [(t0.toNat, s0.toInt)] := by
  rw [stkPairs_succ]
  have hpre : stkPairs ((stkWs.set (2 * sp) t0).set (2 * sp + 1) s0) sp = stkPairs stkWs sp := by
    apply stkPairs_congr; intro i hi
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
  rw [hpre, list_getD_set_ne _ _ _ _ _ (by omega),
    list_getD_set_eq _ _ _ _ (by omega),
    list_getD_set_eq _ _ _ _ (by simp [hlen]; omega)]

private theorem lin_stack_push2_eq {stkWs : List (BitVec 64)} {sp : Nat}
    {t0 s0 t1 s1 : BitVec 64} (hsp : sp + 2 ≤ 64) (hlen : stkWs.length = 128) :
    stkPairs
      ((((stkWs.set (2 * sp) t0).set (2 * sp + 1) s0).set (2 * (sp + 1)) t1).set
        (2 * (sp + 1) + 1) s1) (sp + 2) =
      stkPairs stkWs sp ++ [(t0.toNat, s0.toInt), (t1.toNat, s1.toInt)] := by
  have h1 := lin_stack_push1_eq (stkWs := (stkWs.set (2 * sp) t0).set (2 * sp + 1) s0)
    (sp := sp + 1) (t0 := t1) (s0 := s1) (by omega) (by simp [hlen])
  have h0 := lin_stack_push1_eq (stkWs := stkWs) (sp := sp) (t0 := t0) (s0 := s0)
    (by omega) hlen
  rw [show sp + 2 = (sp + 1) + 1 by omega, h1, h0, List.append_assoc]; rfl

private theorem wp_let_and1_eq1_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : (a &&& 1#64) = 1#64 → wp Γ Q X eT m)
    (hF : (a &&& 1#64) ≠ 1#64 → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm 1, ())) fun ⟨b, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.imm 1, ())) fun ⟨c, ⟨⟩⟩ =>
        .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_fwd_sp_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hEntry : ∀ J' : Cont [i64], (∀ xs m', J xs m' → J' xs m') → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .jump J (Arg.var p.1, ())) .nil) entry) m :=
  wp_join_grp (fun xs m' => J xs m') (fun _ _ h => h) hEntry

private theorem wp_if_and_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a1 k1 a2 b2 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a1 = k1 → a2 = b2 → wp Γ Q X eT m)
    (hF : (a1 = k1 → a2 ≠ b2) → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eF) .nil) fun ⟨J, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a1, Arg.imm k1, ())) fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1)
          (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a2, Arg.var b2, ()))
            fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2) eT (.jump J ()))
          (.jump J ())) m := by
  refine wp_join_grp_mem (fun _ => a1 = k1 → a2 ≠ b2) (fun _ h => hF h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption) (by assumption)
    · tactic => exact fun _ => by assumption
    · tactic => exact fun h => absurd h (by assumption)

private theorem wp_if_ne0_and_eq_and_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a1 a2 k2 a3 k3 : BitVec 64} {eT : Expr Val Cont [i64]} {J : Cont []}
    (hT : a1 ≠ 0#64 → a2 = k2 → a3 = k3 → wp Γ Q X eT m)
    (hJ : J () m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a1, Arg.imm 0, ())) fun ⟨c1, ⟨⟩⟩ =>
        .jnz (Arg.var c1)
          (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a2, Arg.imm k2, ()))
            fun ⟨c2, ⟨⟩⟩ =>
            .jnz (Arg.var c2)
              (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a3, Arg.imm k3, ()))
                fun ⟨c3, ⟨⟩⟩ =>
                .jnz (Arg.var c3) eT (.jump J ()))
              (.jump J ()))
          (.jump J ())) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hT (by assumption) (by assumption) (by assumption)

private theorem wp_if_and_eq_and_lt_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a1 a2 b2 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : (a1 &&& 1#64) = 1#64 → a2.toNat < b2.toNat → wp Γ Q X eT m)
    (hF : wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eF) .nil) fun ⟨J, ⟨⟩⟩ =>
      .let_ (Op.mk (.and i64) (Arg.var a1, Arg.imm 1, ())) fun ⟨b1, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b1, Arg.imm 1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a2, Arg.imm b2, ()))
              fun ⟨c2, ⟨⟩⟩ =>
              .jnz (Arg.var c2) eT (.jump J ()))
            (.jump J ())) m := by
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => hF) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption) (by bv_omega)
    · tactic => exact trivial
    · tactic => exact trivial

private theorem wp_ternary_eq0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a vT vF : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hBody : wp Γ Q X (body (if a = 0#64 then vT else vF, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons body .nil)
      fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm 0, ())) fun ⟨c, ⟨⟩⟩ =>
          .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem (fun (v, ()) => v = if a = 0#64 then vT else vF)
    (fun (_, ()) hv => hv ▸ hBody) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : a = 0#64 := by assumption
        simp only [h, ↓reduceIte]
    · tactic =>
        have h : a ≠ 0#64 := by assumption
        simp only [h, ↓reduceIte]

private theorem wp_ternary_eq1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a vT vF : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hBody : wp Γ Q X (body (if a = 1#64 then vT else vF, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons body .nil)
      fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm 1, ())) fun ⟨c, ⟨⟩⟩ =>
          .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem (fun (v, ()) => v = if a = 1#64 then vT else vF)
    (fun (_, ()) hv => hv ▸ hBody) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : a = 1#64 := by assumption
        simp only [h, ↓reduceIte]
    · tactic =>
        have h : a ≠ 1#64 := by assumption
        simp only [h, ↓reduceIte]

private theorem wp_lin_mul_i64_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMul : Γ.Has "sc_lin_mul_i64" scLinMulI64Spec)
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ r : BitVec 64,
      ((r &&& 1#64) = 1#64 →
        let pv : Int := ((r >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000;
        (-0x10000000000000) < pv ∧ pv < 0x10000000000000 ∧
        (r >>> (1 : BitVec 64)).toNat < 0x20000000000000 ∧
        pv = a.toInt * b.toInt) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_lin_mul_i64"
      (Arg.var a, Arg.var b, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMul (a, b, ()) m _ X (fun r hr => hk r hr),
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem zsmul_neg_eq {α : Type} [Lean.Grind.IntModule α] (s : Int) (x : α) :
    (-s) • x = s • (-x) := by
  rw [Lean.Grind.IntModule.neg_zsmul, Lean.Grind.IntModule.zsmul_neg]

private theorem zsmul_sub_eq {α : Type} [Lean.Grind.IntModule α] (s : Int) (x y : α) :
    s • x + (-s) • y = s • (x - y) := by
  rw [Lean.Grind.IntModule.neg_zsmul, ← Lean.Grind.AddCommGroup.sub_eq_add_neg,
    Lean.Grind.IntModule.zsmul_sub]

private theorem lin_stack_kind_push1 {prob : SundanceProb} {stkWs : List (BitVec 64)}
    {sp arithSort : Nat} {t0 s0 : BitVec 64}
    (hsp : sp < 64) (hlen : stkWs.length = 128)
    (hprev : ∀ i < sp, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (ht0 : prob_node_kind_is prob t0.toNat arithSort) :
    ∀ i < sp + 1, prob_node_kind_is prob
      (((stkWs.set (2 * sp) t0).set (2 * sp + 1) s0).getD (2 * i) 0#64).toNat arithSort := by
  intro i hi
  by_cases hisp : i < sp
  · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
    exact hprev i hisp
  · have : i = sp := by omega
    subst this
    rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by omega)]
    exact ht0

private theorem lin_stack_kind_push2 {prob : SundanceProb} {stkWs : List (BitVec 64)}
    {sp arithSort : Nat} {t0 s0 t1 s1 : BitVec 64}
    (hsp : sp + 2 ≤ 64) (hlen : stkWs.length = 128)
    (hprev : ∀ i < sp, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (ht0 : prob_node_kind_is prob t0.toNat arithSort)
    (ht1 : prob_node_kind_is prob t1.toNat arithSort) :
    ∀ i < sp + 2, prob_node_kind_is prob
      (((((stkWs.set (2 * sp) t0).set (2 * sp + 1) s0).set (2 * (sp + 1)) t1).set
        (2 * (sp + 1) + 1) s1).getD (2 * i) 0#64).toNat arithSort := by
  have h1 := lin_stack_kind_push1 (s0 := s0) (by omega) hlen hprev ht0
  exact lin_stack_kind_push1 (sp := sp + 1) (s0 := s1) (by omega) (by simp [hlen]) h1 ht1

private theorem wp_lin_read_const_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hReadC : Γ.Has "sc_lin_read_const" scLinReadConstSpec)
    {probPtr nodeOff litOff nLit tid arithSort : BitVec 64}
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hlo : litOff.toNat = prob.hdr.layout.litOff)
    (hnl : nLit.toNat = prob.lits.size)
    (htid : tid.toNat < prob.nodes.size) (has : arithSort.toNat ≤ 1)
    (hk : ∀ r : BitVec 64,
      ((r &&& 1#64) = 1#64 →
        let cv : Int := ((r >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000;
        (-0x10000000000000) < cv ∧ cv < 0x10000000000000 ∧
        (r >>> (1 : BitVec 64)).toNat < 0x20000000000000 ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let _ : RealField M.R := M.realField
          if arithSort = 0#64 then evalIntNode prob M ρ tid.toNat = cv
          else evalRealNode prob M ρ tid.toNat = RealField.ofInt cv) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lin_read_const"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var litOff, Arg.var nLit, Arg.var tid,
       Arg.var arithSort, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hReadC (probPtr, nodeOff, litOff, nLit, tid, arithSort, ()) m _ X
      ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hno, hlo, hnl, htid, has, fun r hr => hk r hr⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_lin_accum_const_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    (hMul : Γ.Has "sc_lin_mul_i64" scLinMulI64Spec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort sp tidBv scBv cenc : BitVec 64}
    {nVars arithSort : Nat} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {Jc : Cont [i64]}
    (hnvPos : 0 < nVars) (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hshLt : (cenc >>> (1 : BitVec 64)).toNat < 0x20000000000000)
    (hcvEv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      if nvAndSort >>> (32 : BitVec 64) = 0#64 then
        evalIntNode prob M ρ tidBv.toNat =
          ((cenc >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000
      else
        evalRealNode prob M ρ tidBv.toNat =
          RealField.ofInt (((cenc >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000))
    (hret0 : Q (0#64, ()) mlV)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.lshr i64) (Arg.var cenc, Arg.imm 1, ())) fun ⟨p0, ⟨⟩⟩ =>
        .let_ (Op.mk (.sub i64) (Arg.var p0, Arg.imm 4503599627370496, ())) fun ⟨p1, ⟨⟩⟩ =>
          .call (as := [i64, i64]) (bs := [i64]) "sc_lin_mul_i64"
            (Arg.var scBv, Arg.var p1, ()) fun ⟨penc, ⟨⟩⟩ =>
            .let_ (Op.mk (.and i64) (Arg.var penc, Arg.imm 1, ())) fun ⟨pb, ⟨⟩⟩ =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pb, Arg.imm 0, ()))
                fun ⟨pc, ⟨⟩⟩ =>
                .jnz (Arg.var pc) (.ret (Arg.imm 0, ()))
                  (.let_ (Op.mk (.lshr i64) (Arg.var penc, Arg.imm 1, ())) fun ⟨p2a, ⟨⟩⟩ =>
                    .let_ (Op.mk (.sub i64) (Arg.var p2a, Arg.imm 4503599627370496, ()))
                      fun ⟨p2, ⟨⟩⟩ =>
                      .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun ⟨p4, ⟨⟩⟩ =>
                        .let_ (Op.mk (.mul i64) (Arg.var p4, Arg.imm 8, ())) fun ⟨p5, ⟨⟩⟩ =>
                          .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p5, ())) fun ⟨p6,
                            ⟨⟩⟩ =>
                            .load i64 (Arg.var p6) fun ld =>
                              .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p2, ())) fun ⟨nv, ⟨⟩⟩ =>
                                .let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun ⟨p7,
                                  ⟨⟩⟩ =>
                                  .let_ (Op.mk (.cmp .sle i64 .bool (by decide)) (Arg.var nv,
                                    Arg.var p7, ()))
                                    fun ⟨p8, ⟨⟩⟩ =>
                                    .jnz (Arg.var p8) (.ret (Arg.imm 0, ()))
                                      (.let_ (Op.mk (.cmp .sge i64 .bool (by decide))
                                        (Arg.var nv, Arg.imm 4503599627370496, ())) fun ⟨p9, ⟨⟩⟩ =>
                                        .jnz (Arg.var p9) (.ret (Arg.imm 0, ()))
                                          (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun ⟨p10,
                                            ⟨⟩⟩ =>
                                            .let_ (Op.mk (.mul i64) (Arg.var p10, Arg.imm 8, ()))
                                              fun ⟨p11, ⟨⟩⟩ =>
                                              .let_ (Op.mk (.add i64) (Arg.var scratchPtr,
                                                Arg.var p11, ()))
                                                fun ⟨p12, ⟨⟩⟩ =>
                                                .store (t := i64) (Arg.var nv) (Arg.var p12)
                                                  (.jump Jc (Arg.var (sp - 1#64), ())))))) mlV := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_lin_mul_i64_at hMul fun penc hpencOk => ?_
    fsteps_nogrp
    tactic =>
      rename_i pk hpkEq hpkLen hm1
      have hpOk : (penc &&& 1#64) = 1#64 := by
        have h1 : ¬ (penc &&& 1#64) = 0#64 := by assumption
        have hm : (penc &&& 1#64).toNat = penc.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
        apply BitVec.eq_of_toNat_eq; rw [hm]
        have hne : penc.toNat % 2 ≠ 0 := fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
        change penc.toNat % 2 = 1; omega
      obtain ⟨hpLo, hpHi, hpshLt, hpMul⟩ := hpencOk hpOk
      have hcvBv : ((cenc >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt =
          ((cenc >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000 :=
        bv64_sub_off_toInt hshLt
      have hprodBv : ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt =
          scBv.toInt * (((cenc >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000) := by
        rw [bv64_sub_off_toInt hpshLt, hpMul]
        exact congrArg (scBv.toInt * ·) hcvBv
      have hacc0 := haccB 0 hnvPos
      have hlt0 : 0 < accWs.length := by rw [haccLen]; exact hnvPos
      have hcur0 : (accWs[0]'hlt0).toInt = (accWs.getD 0 0#64).toInt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0]
      have hnvInt : (accWs[0]'hlt0 + ((penc >>> (1 : BitVec 64)) -
          0x10000000000000#64)).toInt =
          (accWs.getD 0 0#64).toInt +
          ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt := by
        have hpB : -0x10000000000000 < ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt ∧
            ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt < 0x10000000000000 := by
          rw [bv64_sub_off_toInt hpshLt]; exact ⟨hpLo, hpHi⟩
        rw [bv64_add_toInt_exact (by omega) (by omega), hcur0]
      have hnvLo : -0x10000000000000 <
          (accWs[0]'hlt0 + ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64)).toInt :=
        bv64_toInt_gt_neg52_of_sle_false (by assumption)
      have hnvHi : (accWs[0]'hlt0 + ((penc >>> (1 : BitVec 64)) -
          0x10000000000000#64)).toInt < 0x10000000000000 :=
        bv64_toInt_lt_pos52_of_sle_false (by assumption)
      have hpkFull : pk = accWs.set 0 (accWs[0]'hlt0 +
          ((penc >>> (1 : BitVec 64)) - 0x10000000000000#64)) := by
        rw [hpkEq]; rfl
      refine ⟨by rw [hsp1]; omega, pk, stkWs, by rw [hpkLen, haccLen], hstkLen,
        by rw [← hstkPtrEq]; framecalc using hm1, ?_,
        fun i hi => hstkOk i (by rw [hsp1] at hi; omega), ?_⟩
      · rw [hpkFull]; intro j hj
        by_cases hj0 : j = 0
        · subst hj0; rw [list_getD_set_eq _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
        · rw [list_getD_set_ne _ _ _ _ _ (Ne.symm hj0)]; exact haccB j hj
      · rw [hpkFull, hsp1]; intro M ρ
        have hcp := hconsPop M ρ
        have hev := hcvEv M ρ
        dsimp only at hcp hev ⊢
        by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
        · have hasBv0 : nvAndSort >>> (32 : BitVec 64) = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [hasBv, has0]; rfl)
          simp only [hasBv0, ↓reduceIte] at hev
          rw [evalLinAcc_set_add_int M ρ haccLen hnvPos hnvInt,
            lfk_ctx_get_zero_int, hprodBv, ← hev]
          have hsm : (scBv.toInt * evalIntNode prob M ρ tidBv.toNat) • (1 : Int) =
              scBv.toInt • evalIntNode prob M ρ tidBv.toNat := by
            change scBv.toInt * evalIntNode prob M ρ tidBv.toNat * 1 =
              scBv.toInt * evalIntNode prob M ρ tidBv.toNat; omega
          rw [hsm, Lean.Grind.AddCommMonoid.add_assoc,
            Lean.Grind.AddCommMonoid.add_comm (scBv.toInt • _)]
          exact hcp
        · letI : RealField M.R := M.realField
          have hasBvNe : nvAndSort >>> (32 : BitVec 64) ≠ 0#64 := fun h =>
            has0 (by rw [← hasBv, h]; rfl)
          simp only [hasBvNe, ↓reduceIte] at hev
          rw [evalLinAcc_set_add_real M ρ haccLen hnvPos hnvInt,
            lfk_ctx_get_zero_real, hprodBv, zsmul_ofInt_real, ← hev,
            Lean.Grind.AddCommMonoid.add_assoc,
            Lean.Grind.AddCommMonoid.add_comm (scBv.toInt • _)]
          exact hcp

private theorem wp_lin_accum_op_pooled {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort poolOff sp tidBv scBv a0Bv a1Bv : BitVec 64}
    {nVars arithSort : Nat} {useInt : Bool} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 →
      Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hpv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harP : nd.ar = .pooled)
    (ha0E : a0Bv.toNat = nd.a0.toNat) (ha1E : a1Bv.toNat = nd.a1.toNat)
    (has0_ui : arithSort = 0 → useInt = true)
    (hopAdd : if useInt then nd.op = NodeOp.intAdd.toUInt16
              else nd.op = NodeOp.realAdd.toUInt16)
    (hpoolOk : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
      ∀ k < nd.a1.toNat, ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        prob_node_kind_is prob pk.toNat arithSort)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hret0V : Q (0#64, ()) mlV)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.var a1Bv, ())) fun ⟨s0, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var s0, Arg.imm 64, ())) fun ⟨c0, ⟨⟩⟩ =>
          .jnz (Arg.var c0) (.ret (Arg.imm 0, ()))
            (.group (sig := [[i64, i64]])
              (fun ⟨Jk, ⟨⟩⟩ => .cons (fun ⟨spC, kC, ⟨⟩⟩ =>
                .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var kC, Arg.var a1Bv, ()))
                  fun ⟨ck, ⟨⟩⟩ =>
                  .jnz (Arg.var ck)
                    (.let_ (Op.mk (.mul i64) (Arg.var spC, Arg.imm 2, ())) fun ⟨i0, ⟨⟩⟩ =>
                      .let_ (Op.mk (.mul i64) (Arg.var i0, Arg.imm 8, ())) fun ⟨i1, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64)
                          (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                            Arg.var i1, ())) fun ⟨p0, ⟨⟩⟩ =>
                          .let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.var kC, ())) fun ⟨q0, ⟨⟩⟩ =>
                            .let_ (Op.mk (.mul i64) (Arg.var q0, Arg.imm 4, ())) fun ⟨q1, ⟨⟩⟩ =>
                              .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var q1, ()))
                                fun ⟨q2, ⟨⟩⟩ =>
                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                  (Arg.var probPtr, Arg.var q2, ()) fun ⟨pk, ⟨⟩⟩ =>
                                  .store (t := i64) (Arg.var pk) (Arg.var p0)
                                    (.let_ (Op.mk (.mul i64) (Arg.var spC, Arg.imm 2, ()))
                                      fun ⟨j0, ⟨⟩⟩ =>
                                      .let_ (Op.mk (.add i64) (Arg.var j0, Arg.imm 1, ()))
                                        fun ⟨j1, ⟨⟩⟩ =>
                                        .let_ (Op.mk (.mul i64) (Arg.var j1, Arg.imm 8, ()))
                                          fun ⟨j2, ⟨⟩⟩ =>
                                          .let_ (Op.mk (.add i64)
                                            (Arg.var (scratchPtr +
                                              (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                                            Arg.var j2, ())) fun ⟨p1, ⟨⟩⟩ =>
                                            .store (t := i64) (Arg.var scBv) (Arg.var p1)
                                              (.let_ (Op.mk (.add i64) (Arg.var spC, Arg.imm 1, ()))
                                                fun ⟨spN, ⟨⟩⟩ =>
                                                .let_ (Op.mk (.add i64) (Arg.var kC, Arg.imm 1, ()))
                                                  fun ⟨kN, ⟨⟩⟩ =>
                                                  .jump Jk (Arg.var spN, Arg.var kN, ()))))
                    (.jump Jc (Arg.var spC, ()))) .nil)
              (fun ⟨Jk, ⟨⟩⟩ => .jump Jk (Arg.var (sp - 1#64), Arg.imm 0, ())))) mlV := by
  have hplen60 := hpv.len_lt; have hpoolB := hpv.pool_bound
  sym =>
    fsteps_nogrp
    ftactic =>
      have ha1Le : (sp.toNat - 1) + nd.a1.toNat ≤ 64 := by
        have hlt : nd.a1.toNat < 2 ^ 32 := nd.a1.toNat_lt
        bv_omega
      refine wp_loop_inv (ts := [i64, i64])
        (fun (spC, kC, ()) mC =>
          kC.toNat ≤ nd.a1.toNat ∧ spC.toNat = (sp.toNat - 1) + kC.toNat ∧
          ∃ stkC : List (BitVec 64), stkC.length = 128 ∧
            (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
              array (t := i64) scratchPtr accWs ⋆
              array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkC ⋆ R) mC ∧
            (∀ i < spC.toNat, prob_node_kind_is prob (stkC.getD (2 * i) 0#64).toNat arithSort) ∧
            stkPairs stkC spC.toNat =
              stkPairs stkWs (sp.toNat - 1) ++
                ((List.range kC.toNat).map fun j =>
                  ((prob.pool.getD (nd.a0.toNat + j) 0).toNat, scBv.toInt)))
        (fun (_, kC, ()) _ => nd.a1.toNat - kC.toNat) ?_ ?_
    · ftactic => rintro Jk hJk
      fsteps
      tactic =>
        exact ⟨Nat.zero_le _,
          by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]; exact hsp1,
          stkWs, hstkLen, hmW,
          fun i hi => hstkOk i (by rw [hsp1] at hi; omega), by rw [hsp1]; simp⟩
    · ftactic =>
        rintro Jk ⟨spC, kC, ⟨⟩⟩ mlK ⟨hkLe, hspC, stkC, hstkCLen, hmC, hstkCOk, hstkCEq⟩ ihK
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun hkLt0 => ?_) (fun hkGe0 => ?_)
      · fsteps_nogrp
        ftactic =>
          have hkLt : kC.toNat < nd.a1.toNat := by rw [← ha1E]; exact hkLt0
          have hpO := bv64_add_add_mul4_toNat_fast (b := poolOff) (p := a0Bv) (k := kC)
            (by bv_omega)
          have hpbC : ∃ Rpb', (bytes probPtr probBytes ⋆ Rpb') mlK := ⟨_, by framecalc using hmC⟩
          obtain ⟨Rpb', hpbMemC⟩ := hpbC
          refine wp_rd32_at hRd32 hpbMemC hplen60
            (by change (poolOff + (a0Bv + kC) * 4#64).toNat + 4 ≤ _; rw [hpO]; omega) ?_
          have hpkR := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (a0Bv + kC) * 4#64)
            (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + kC.toNat)) (by rw [hpO]; omega)
          generalize hgpk : rd32Bv64 probBytes (poolOff + (a0Bv + kC) * 4).toNat = pkBv
          change (rd32Bv64 probBytes (poolOff + (a0Bv + kC) * 4).toNat).toNat = _ at hpkR
          rw [hgpk] at hpkR; clear hgpk hpbMemC Rpb'
        fsteps_nogrp
        · tactic =>
            have hk1 := bv64_toNat_add_one (x := kC) (by omega)
            rw [show (kC + 1 : BitVec 64) = kC + 1#64 from rfl, hk1]; omega
        · tactic =>
            rename_i _ s0 hs0Eq hs0Len _ _ s1 hs1Eq hs1Len hm1
            have hk1 := bv64_toNat_add_one (x := kC) (by omega)
            have hsp1C := bv64_toNat_add_one (x := spC) (by omega)
            have hsF : s1 = (stkC.set (2 * spC.toNat) pkBv).set (2 * spC.toNat + 1) scBv := by
              rw [hs1Eq, hs0Eq]; congr 1
              · congr 1; bv_omega
              · bv_omega
            obtain ⟨pkW, hpkW, hpkK⟩ := hpoolOk.2 kC.toNat hkLt
            have hpkEqW : pkW = rd32Bs probBytes
                (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + kC.toNat)) := by
              have h1 := hpv.pool_get (nd.a0.toNat + kC.toNat) (by omega)
              rw [hpkW, Option.some.injEq] at h1; exact h1
            have hpkNat : pkBv.toNat = pkW.toNat := by rw [hpkR, ← hpkEqW]
            refine ⟨by rw [show (kC + 1 : BitVec 64) = kC + 1#64 from rfl, hk1]; omega,
              by rw [show (spC + 1 : BitVec 64) = spC + 1#64 from rfl,
                show (kC + 1 : BitVec 64) = kC + 1#64 from rfl, hsp1C, hk1]; omega,
              s1, by rw [hs1Len, hs0Len, hstkCLen], by framecalc using hm1, ?_, ?_⟩
            · rw [hsF, show (spC + 1 : BitVec 64) = spC + 1#64 from rfl, hsp1C]
              exact lin_stack_kind_push1 (by omega) hstkCLen hstkCOk (by rwa [hpkNat])
            · rw [hsF, show (spC + 1 : BitVec 64) = spC + 1#64 from rfl,
                show (kC + 1 : BitVec 64) = kC + 1#64 from rfl,
                hsp1C, hk1, lin_stack_push1_eq (by omega) hstkCLen,
                hstkCEq, List.range_succ, List.map_append, List.append_assoc]
              congr 1; simp only [List.map_cons, List.map_nil]
              have hgd : (prob.pool.getD (nd.a0.toNat + kC.toNat) 0).toNat = pkBv.toNat := by
                rw [Array.getD_eq_getD_getElem?, hpkW, Option.getD_some, hpkNat]
              rw [hgd]
      · tactic =>
          simp only [wp]
          have hkEq : kC.toNat = nd.a1.toNat :=
            Nat.le_antisymm hkLe (by rw [← ha1E]; exact hkGe0)
          refine hJc (spC, ()) mlK ⟨by rw [hspC]; omega, accWs, stkC, haccLen, hstkCLen,
            by rw [← hstkPtrEq]; framecalc using hmC, haccB, hstkCOk, fun M ρ => ?_⟩
          have hcp := hconsPop M ρ
          rw [hstkCEq, hkEq]
          dsimp only at hcp ⊢
          have hex := lin_extract_list_eq hpoolOk.1
          by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
          · have hui : useInt = true := has0_ui has0
            simp only [hui, ↓reduceIte] at hopAdd
            have hev := evalIntNode_pooled_add hwf htyp M ρ hnd hopAdd harP
            have hmap : ((List.range nd.a1.toNat).map fun j =>
                ((prob.pool.getD (nd.a0.toNat + j) 0).toNat, scBv.toInt)) =
                ((List.range nd.a1.toNat).map fun j =>
                  (prob.pool.getD (nd.a0.toNat + j) 0).toNat).map (fun t => (t, scBv.toInt)) := by
              simp [List.map_map]
            rw [hmap, evalLinStack_append_list, hex, List.map_map]
            change evalLinAcc _ _ _ + (evalLinStack _ _ +
              scBv.toInt • ((prob.pool.extract nd.a0.toNat
                (nd.a0.toNat + nd.a1.toNat)).toList.map
                (fun cid => evalIntNode prob M ρ cid.toNat)).foldr (· + ·) 0) = _
            rw [← hev]; exact hcp
          · letI : RealField M.R := M.realField
            have hev : evalRealNode prob M ρ tidBv.toNat =
                ((prob.pool.extract nd.a0.toNat (nd.a0.toNat + nd.a1.toNat)).toList.map
                  (fun cid => evalRealNode prob M ρ cid.toNat)).foldr (· + ·) 0 := by
              cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopAdd
              · exact evalRealNode_pooled_add hwf htyp M ρ hnd hopAdd harP
              · exact evalRealNode_pooled_int_add hwf htyp M ρ hnd hopAdd harP
            have hmap : ((List.range nd.a1.toNat).map fun j =>
                ((prob.pool.getD (nd.a0.toNat + j) 0).toNat, scBv.toInt)) =
                ((List.range nd.a1.toNat).map fun j =>
                  (prob.pool.getD (nd.a0.toNat + j) 0).toNat).map (fun t => (t, scBv.toInt)) := by
              simp [List.map_map]
            rw [hmap, evalLinStack_append_list, hex, List.map_map]
            change evalLinAcc _ _ _ + (evalLinStack _ _ +
              scBv.toInt • ((prob.pool.extract nd.a0.toNat
                (nd.a0.toNat + nd.a1.toNat)).toList.map
                (fun cid => evalRealNode prob M ρ cid.toNat)).foldr (· + ·) 0) = _
            rw [← hev]; exact hcp

private theorem wp_lin_accum_op_mul {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    (hReadC : Γ.Has "sc_lin_read_const" scLinReadConstSpec)
    (hMul : Γ.Has "sc_lin_mul_i64" scLinMulI64Spec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort nodeOff litOff nLit sp tidBv scBv
      a0Bv a1Bv : BitVec 64}
    {nVars arithSort : Nat} {useInt : Bool} {accWs0 accWs stkWs : List (BitVec 64)}
      {R Rpb : Mem 64 → Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hloEq : litOff.toNat = prob.hdr.layout.litOff)
    (hnlEq : nLit.toNat = prob.lits.size)
    (hasLe : arithSort ≤ 1)
    (hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harI2 : nd.ar = .inline2)
    (ha0E : a0Bv.toNat = nd.a0.toNat) (ha1E : a1Bv.toNat = nd.a1.toNat)
    (has0_ui : arithSort = 0 → useInt = true)
    (hopMul : if useInt then nd.op = NodeOp.intMul.toUInt16
              else nd.op = NodeOp.realMul.toUInt16)
    (haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
      prob_node_kind_is prob a1Bv.toNat arithSort)
    (hpbMem : (bytes probPtr probBytes ⋆ Rpb) mlV)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hret0V : Q (0#64, ()) mlV)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lin_read_const"
        (Arg.var probPtr, Arg.var nodeOff, Arg.var litOff, Arg.var nLit, Arg.var a0Bv,
         Arg.var (nvAndSort >>> (32 : BitVec 64)), ()) fun ⟨c0, ⟨⟩⟩ =>
        .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lin_read_const"
          (Arg.var probPtr, Arg.var nodeOff, Arg.var litOff, Arg.var nLit, Arg.var a1Bv,
           Arg.var (nvAndSort >>> (32 : BitVec 64)), ()) fun ⟨c1, ⟨⟩⟩ =>
          .group (sig := [[i64]]) (fun _ => .cons (fun ⟨p, ⟨⟩⟩ => .jump Jc (Arg.var p, ())) .nil)
            fun ⟨Js, ⟨⟩⟩ =>
            .group (sig := [[]])
              (fun _ => .cons (fun _ =>
                .let_ (Op.mk (.and i64) (Arg.var c1, Arg.imm 1, ())) fun ⟨b1, ⟨⟩⟩ =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b1, Arg.imm 1, ()))
                    fun ⟨cc1, ⟨⟩⟩ =>
                    .jnz (Arg.var cc1)
                      (.let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                        (Arg.var (sp - 1#64), Arg.imm 64, ())) fun ⟨cs1, ⟨⟩⟩ =>
                        .jnz (Arg.var cs1)
                          (.let_ (Op.mk (.lshr i64) (Arg.var c1, Arg.imm 1, ())) fun ⟨r1, ⟨⟩⟩ =>
                            .let_ (Op.mk (.sub i64) (Arg.var r1, Arg.imm 4503599627370496, ()))
                              fun ⟨cv1, ⟨⟩⟩ =>
                              .call (as := [i64, i64]) (bs := [i64]) "sc_lin_mul_i64"
                                (Arg.var scBv, Arg.var cv1, ()) fun ⟨nenc1, ⟨⟩⟩ =>
                                .let_ (Op.mk (.and i64) (Arg.var nenc1, Arg.imm 1, ())) fun ⟨nb1,
                                  ⟨⟩⟩ =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                                    (Arg.var nb1, Arg.imm 0, ())) fun ⟨nc1, ⟨⟩⟩ =>
                                    .jnz (Arg.var nc1) (.ret (Arg.imm 0, ()))
                                      (.let_ (Op.mk (.lshr i64) (Arg.var nenc1, Arg.imm 1, ()))
                                        fun ⟨ns1a, ⟨⟩⟩ =>
                                        .let_ (Op.mk (.sub i64)
                                          (Arg.var ns1a, Arg.imm 4503599627370496, ()))
                                          fun ⟨nsc1, ⟨⟩⟩ =>
                                          .let_ (Op.mk (.mul i64)
                                            (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨x0, ⟨⟩⟩ =>
                                            .let_ (Op.mk (.mul i64) (Arg.var x0, Arg.imm 8, ()))
                                              fun ⟨x1, ⟨⟩⟩ =>
                                              .let_ (Op.mk (.add i64)
                                                (Arg.var (scratchPtr +
                                                  (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                                                Arg.var x1, ())) fun ⟨x2, ⟨⟩⟩ =>
                                                .store (t := i64) (Arg.var a0Bv) (Arg.var x2)
                                                  (.let_ (Op.mk (.mul i64)
                                                    (Arg.var (sp - 1#64),
                                                      Arg.imm 2, ())) fun ⟨y0, ⟨⟩⟩ =>
                                                    .let_ (Op.mk (.add i64)
                                                      (Arg.var y0, Arg.imm 1, ())) fun ⟨y1, ⟨⟩⟩ =>
                                                      .let_ (Op.mk (.mul i64)
                                                        (Arg.var y1, Arg.imm 8, ())) fun ⟨y2, ⟨⟩⟩ =>
                                                        .let_ (Op.mk (.add i64)
                                                          (Arg.var (scratchPtr +
                                                            (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                                                          Arg.var y2, ())) fun ⟨y3, ⟨⟩⟩ =>
                                                          .store (t := i64)
                                                            (Arg.var nsc1) (Arg.var y3)
                                                            (.let_ (Op.mk (.add i64)
                                                              (Arg.var (sp - 1#64),
                                                                Arg.imm 1, ())) fun ⟨spN, ⟨⟩⟩ =>
                                                              .jump Js (Arg.var spN, ())))))
                          (.ret (Arg.imm 0, ())))
                      (.ret (Arg.imm 0, ()))) .nil)
              fun ⟨J1, ⟨⟩⟩ =>
                .let_ (Op.mk (.and i64) (Arg.var c0, Arg.imm 1, ())) fun ⟨b0, ⟨⟩⟩ =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b0, Arg.imm 1, ()))
                    fun ⟨cc0, ⟨⟩⟩ =>
                    .jnz (Arg.var cc0)
                      (.let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                        (Arg.var (sp - 1#64), Arg.imm 64, ())) fun ⟨cs0, ⟨⟩⟩ =>
                        .jnz (Arg.var cs0)
                          (.let_ (Op.mk (.lshr i64) (Arg.var c0, Arg.imm 1, ())) fun ⟨r0, ⟨⟩⟩ =>
                            .let_ (Op.mk (.sub i64) (Arg.var r0, Arg.imm 4503599627370496, ()))
                              fun ⟨cv0, ⟨⟩⟩ =>
                              .call (as := [i64, i64]) (bs := [i64]) "sc_lin_mul_i64"
                                (Arg.var scBv, Arg.var cv0, ()) fun ⟨nenc0, ⟨⟩⟩ =>
                                .let_ (Op.mk (.and i64) (Arg.var nenc0, Arg.imm 1, ())) fun ⟨nb0,
                                  ⟨⟩⟩ =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                                    (Arg.var nb0, Arg.imm 0, ())) fun ⟨nc0, ⟨⟩⟩ =>
                                    .jnz (Arg.var nc0) (.ret (Arg.imm 0, ()))
                                      (.let_ (Op.mk (.lshr i64) (Arg.var nenc0, Arg.imm 1, ()))
                                        fun ⟨ns0a, ⟨⟩⟩ =>
                                        .let_ (Op.mk (.sub i64)
                                          (Arg.var ns0a, Arg.imm 4503599627370496, ()))
                                          fun ⟨nsc0, ⟨⟩⟩ =>
                                          .let_ (Op.mk (.mul i64)
                                            (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨x0, ⟨⟩⟩ =>
                                            .let_ (Op.mk (.mul i64) (Arg.var x0, Arg.imm 8, ()))
                                              fun ⟨x1, ⟨⟩⟩ =>
                                              .let_ (Op.mk (.add i64)
                                                (Arg.var (scratchPtr +
                                                  (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                                                Arg.var x1, ())) fun ⟨x2, ⟨⟩⟩ =>
                                                .store (t := i64) (Arg.var a1Bv) (Arg.var x2)
                                                  (.let_ (Op.mk (.mul i64)
                                                    (Arg.var (sp - 1#64),
                                                      Arg.imm 2, ())) fun ⟨y0, ⟨⟩⟩ =>
                                                    .let_ (Op.mk (.add i64)
                                                      (Arg.var y0, Arg.imm 1, ())) fun ⟨y1, ⟨⟩⟩ =>
                                                      .let_ (Op.mk (.mul i64)
                                                        (Arg.var y1, Arg.imm 8, ())) fun ⟨y2, ⟨⟩⟩ =>
                                                        .let_ (Op.mk (.add i64)
                                                          (Arg.var (scratchPtr +
                                                            (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                                                          Arg.var y2, ())) fun ⟨y3, ⟨⟩⟩ =>
                                                          .store (t := i64)
                                                            (Arg.var nsc0) (Arg.var y3)
                                                            (.let_ (Op.mk (.add i64)
                                                              (Arg.var (sp - 1#64),
                                                                Arg.imm 1, ())) fun ⟨spN, ⟨⟩⟩ =>
                                                              .jump Js (Arg.var spN, ())))))
                          (.jump J1 ()))
                      (.jump J1 ())) mlV := by
  refine wp_lin_read_const_at hReadC hpbMem hprob hwf htyp hnoEq hloEq hnlEq haK.1.1
    (by rw [hasBv]; exact hasLe) fun c0 hc0Ok => ?_
  refine wp_lin_read_const_at hReadC hpbMem hprob hwf htyp hnoEq hloEq hnlEq haK.2.1
    (by rw [hasBv]; exact hasLe) fun c1 hc1Ok => ?_
  refine wp_fwd_sp_grp fun Js hJs => ?_
  refine wp_if_and_eq_and_lt_split (fun hc01 _ => ?_) ?_
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_lin_mul_i64_at hMul fun nenc0 hnenc0Ok => ?_
      fsteps_nogrp
      tactic =>
        rename_i pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len hm1
        obtain ⟨_, _, hshLt, hcvEv⟩ := hc0Ok hc01
        have hnOk : (nenc0 &&& 1#64) = 1#64 := by
          have h1 : ¬ (nenc0 &&& 1#64) = 0#64 := by assumption
          have hm : (nenc0 &&& 1#64).toNat = nenc0.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod]
          apply BitVec.eq_of_toNat_eq; rw [hm]
          have hne : nenc0.toNat % 2 ≠ 0 :=
            fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
          change nenc0.toNat % 2 = 1; omega
        obtain ⟨_, _, hnshLt, hnMul⟩ := hnenc0Ok hnOk
        have hcvBv := bv64_sub_off_toInt hshLt
        have hnscInt : ((nenc0 >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt =
            scBv.toInt * (((c0 >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000) := by
          rw [bv64_sub_off_toInt hnshLt, hnMul]
          exact congrArg (scBv.toInt * ·) hcvBv
        have hspEq : (sp - 1#64 + 1 : BitVec 64).toNat = (sp.toNat - 1) + 1 := by
          change (sp - 1#64 + 1#64).toNat = _; rw [bv64_toNat_add_one (by omega), hsp1]
        have hpkF : pk1 = (stkWs.set (2 * (sp.toNat - 1)) a1Bv).set (2 * (sp.toNat - 1) + 1)
            ((nenc0 >>> (1 : BitVec 64)) - 0x10000000000000#64) := by
          rw [hpk1Eq, hpk0Eq]; congr 1
          · congr 1; bv_omega
          · bv_omega
        refine ⟨by rw [hspEq]; omega, accWs, pk1, haccLen,
          by rw [hpk1Len, hpk0Len, hstkLen],
          by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
        · rw [hpkF, hspEq]
          exact lin_stack_kind_push1 (by omega) hstkLen (fun i hi => hstkOk i (by omega)) haK.2
        · rw [hpkF, hspEq, lin_stack_push1_eq (by omega) hstkLen]
          intro M ρ; have hcp := hconsPop M ρ; have hev0 := hcvEv M ρ
          dsimp only at hcp hev0 ⊢
          by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
          · have hui : useInt = true := has0_ui has0
            simp only [hui, ↓reduceIte] at hopMul
            have hasBv0 : nvAndSort >>> (32 : BitVec 64) = 0#64 :=
              BitVec.eq_of_toNat_eq (by rw [hasBv, has0]; rfl)
            simp only [hasBv0, ↓reduceIte] at hev0
            have hev := (evalIntNode_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
            rw [evalLinStack_append_single, hnscInt, ← hev0, ha0E, ha1E]
            have hsm : (scBv.toInt * evalIntNode prob M ρ nd.a0.toNat) •
                evalIntNode prob M ρ nd.a1.toNat =
                scBv.toInt • (evalIntNode prob M ρ nd.a0.toNat * evalIntNode prob M ρ nd.a1.toNat)
                    := by
              change scBv.toInt * _ * _ = scBv.toInt * (_ * _); rw [Int.mul_assoc]
            rw [hsm, ← hev]; exact hcp
          · letI : RealField M.R := M.realField
            have hasBvNe : nvAndSort >>> (32 : BitVec 64) ≠ 0#64 := fun h =>
              has0 (by rw [← hasBv, h]; rfl)
            simp only [hasBvNe, ↓reduceIte] at hev0
            have hev : evalRealNode prob M ρ tidBv.toNat =
                evalRealNode prob M ρ nd.a0.toNat * evalRealNode prob M ρ nd.a1.toNat := by
              cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopMul
              · exact (evalRealNode_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
              · exact (evalRealNode_int_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
            rw [evalLinStack_append_single, hnscInt, zsmul_mul_ofInt_real,
              ← hev0, ha0E, ha1E, ← hev]
            exact hcp
  · refine wp_let_and1_eq1_split (fun hc11 => ?_) (fun _ => by simp only [wp]; exact hret0V)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_lin_mul_i64_at hMul fun nenc1 hnenc1Ok => ?_
      fsteps_nogrp
      tactic =>
        rename_i pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len hm1
        obtain ⟨_, _, hshLt, hcvEv⟩ := hc1Ok hc11
        have hnOk : (nenc1 &&& 1#64) = 1#64 := by
          have h1 : ¬ (nenc1 &&& 1#64) = 0#64 := by assumption
          have hm : (nenc1 &&& 1#64).toNat = nenc1.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod]
          apply BitVec.eq_of_toNat_eq; rw [hm]
          have hne : nenc1.toNat % 2 ≠ 0 :=
            fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
          change nenc1.toNat % 2 = 1; omega
        obtain ⟨_, _, hnshLt, hnMul⟩ := hnenc1Ok hnOk
        have hcvBv := bv64_sub_off_toInt hshLt
        have hnscInt : ((nenc1 >>> (1 : BitVec 64)) - 0x10000000000000#64).toInt =
            scBv.toInt * (((c1 >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000) := by
          rw [bv64_sub_off_toInt hnshLt, hnMul]
          exact congrArg (scBv.toInt * ·) hcvBv
        have hspEq : (sp - 1#64 + 1 : BitVec 64).toNat = (sp.toNat - 1) + 1 := by
          change (sp - 1#64 + 1#64).toNat = _; rw [bv64_toNat_add_one (by omega), hsp1]
        have hpkF : pk1 = (stkWs.set (2 * (sp.toNat - 1)) a0Bv).set (2 * (sp.toNat - 1) + 1)
            ((nenc1 >>> (1 : BitVec 64)) - 0x10000000000000#64) := by
          rw [hpk1Eq, hpk0Eq]; congr 1
          · congr 1; bv_omega
          · bv_omega
        refine ⟨by rw [hspEq]; omega, accWs, pk1, haccLen,
          by rw [hpk1Len, hpk0Len, hstkLen],
          by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
        · rw [hpkF, hspEq]
          exact lin_stack_kind_push1 (by omega) hstkLen (fun i hi => hstkOk i (by omega)) haK.1
        · rw [hpkF, hspEq, lin_stack_push1_eq (by omega) hstkLen]
          intro M ρ; have hcp := hconsPop M ρ; have hev1 := hcvEv M ρ
          dsimp only at hcp hev1 ⊢
          by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
          · have hui : useInt = true := has0_ui has0
            simp only [hui, ↓reduceIte] at hopMul
            have hasBv0 : nvAndSort >>> (32 : BitVec 64) = 0#64 :=
              BitVec.eq_of_toNat_eq (by rw [hasBv, has0]; rfl)
            simp only [hasBv0, ↓reduceIte] at hev1
            have hev := (evalIntNode_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
            rw [evalLinStack_append_single, hnscInt, ← hev1, ha0E, ha1E]
            have hsm : (scBv.toInt * evalIntNode prob M ρ nd.a1.toNat) •
                evalIntNode prob M ρ nd.a0.toNat =
                scBv.toInt • (evalIntNode prob M ρ nd.a0.toNat * evalIntNode prob M ρ nd.a1.toNat)
                    := by
              change scBv.toInt * _ * _ = scBv.toInt * (_ * _)
              rw [Int.mul_assoc, Int.mul_comm (evalIntNode prob M ρ nd.a1.toNat)]
            rw [hsm, ← hev]; exact hcp
          · letI : RealField M.R := M.realField
            have hasBvNe : nvAndSort >>> (32 : BitVec 64) ≠ 0#64 := fun h =>
              has0 (by rw [← hasBv, h]; rfl)
            simp only [hasBvNe, ↓reduceIte] at hev1
            have hev : evalRealNode prob M ρ tidBv.toNat =
                evalRealNode prob M ρ nd.a0.toNat * evalRealNode prob M ρ nd.a1.toNat := by
              cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopMul
              · exact (evalRealNode_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
              · exact (evalRealNode_int_ops hwf htyp M ρ hnd).2.2.2 ⟨harI2, hopMul⟩
            rw [evalLinStack_append_single, hnscInt, zsmul_mul_ofInt_real,
              ← hev1, ha0E, ha1E,
              Lean.Grind.CommSemiring.mul_comm (evalRealNode prob M ρ nd.a1.toNat), ← hev]
            exact hcp

private theorem wp_lin_accum_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mlW : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvBv sp tidBv scBv : BitVec 64}
    {nVars arithSort : Nat} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {afterV : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hnvBv : nvBv.toNat = nVars)
    (hstkPtrEq : scratchPtr + nvBv * 8#64 = scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat)
    (hscLo : -0x10000000000000 < scBv.toInt) (hscHi : scBv.toInt < 0x10000000000000)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + nvBv * 8#64) stkWs ⋆ R) mlW)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hret0W : Q (0#64, ()) mlW)
    (hAfter : ∀ (mv v : BitVec 64) (mV : Mem 64),
      (mv = 0#64 ∧ mV = mlW) ∨
      (mv = 1#64 ∧ LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
        rootTid scale nVars arithSort accWs0 R (sp.toNat - 1) mV) →
      wp Γ Q X (afterV (mv, v, ())) mV) :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
              (Arg.var p.2.1, Arg.var nvBv, ())) fun p_1 =>
            .jnz (Arg.var p_1.1)
              (.group (sig := [[i64, i64]])
                (fun _ => .cons (fun q => .jump Js.1 (Arg.var q.1, Arg.var q.2.1, ())) .nil)
                fun Js1 =>
                  .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var p.2.1, ())) fun p_2 =>
                    .let_ (Op.mk (.mul i64) (Arg.var p_2.1, Arg.imm 4, ())) fun p_3 =>
                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                        (Arg.var vmapPtr, Arg.var p_3.1, ()) fun p_4 =>
                        .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                          (Arg.var p_4.1, Arg.var tidBv, ())) fun p_5 =>
                          .jnz (Arg.var p_5.1)
                            (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun p_6 =>
                              .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var p_6.1, ()))
                                fun p_7 =>
                                .load i64 (Arg.var p_7.1) fun ld =>
                                  .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var scBv, ())) fun p_8 =>
                                    .let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ()))
                                      fun p_9 =>
                                      .let_ (Op.mk (.cmp .sle i64 .bool (by decide))
                                        (Arg.var p_8.1, Arg.var p_9.1, ())) fun p_10 =>
                                        .jnz (Arg.var p_10.1) (.ret (Arg.imm 0, ()))
                                          (.let_ (Op.mk (.cmp .sge i64 .bool (by decide))
                                            (Arg.var p_8.1,
                                              Arg.imm 4503599627370496, ())) fun p_11 =>
                                            .jnz (Arg.var p_11.1) (.ret (Arg.imm 0, ()))
                                              (.let_ (Op.mk (.mul i64)
                                                (Arg.var p.2.1, Arg.imm 8, ())) fun b0 =>
                                                .let_ (Op.mk (.add i64)
                                                  (Arg.var scratchPtr, Arg.var b0.1, ())) fun b1 =>
                                                  .store (t := i64) (Arg.var p_8.1) (Arg.var b1.1)
                                                    (.jump Js1.1 (Arg.imm 1, Arg.var nvBv, ())))))
                            (.let_ (Op.mk (.add i64) (Arg.var p.2.1, Arg.imm 1, ())) fun p_6 =>
                              .jump Js1.1 (Arg.var p.1, Arg.var p_6.1, ())))
              (afterV p)) .nil)
        (fun Js => .jump Js.1 (Arg.imm 0, Arg.imm 1, ()))) mlW := by
  have hvm60 : vmapBytes.length < 2 ^ 60 := by omega
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (mv, v, ()) m =>
          (mv = 0#64 ∧ 1 ≤ v.toNat ∧ v.toNat ≤ nVars ∧ m = mlW) ∨
          (mv = 1#64 ∧ v.toNat = nVars ∧
            LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
              rootTid scale nVars arithSort accWs0 R (sp.toNat - 1) m))
        (fun (_, v, ()) _ => nVars - v.toNat) ?_ ?_
    · ftactic => rintro Jv hJv
      fsteps
      tactic => exact Or.inl ⟨rfl, by decide, by bv_omega, rfl⟩
    · ftactic =>
        rintro Jv ⟨mv, v, ⟨⟩⟩ mlV hinvV ihV
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun hvLt0 => ?_) (fun hvGe0 => ?_)
      · ftactic =>
          have hvLt : v.toNat < nVars := by rw [← hnvBv]; exact hvLt0
          obtain ⟨rfl, hv1, _, rfl⟩ : mv = 0#64 ∧ 1 ≤ v.toNat ∧ v.toNat ≤ nVars ∧ mlV = mlW :=
            hinvV.resolve_right (fun ⟨_, hvEq, _⟩ => by omega)
          have hvmEx : ∃ Rvm, (bytes vmapPtr vmapBytes ⋆ Rvm) mlV := ⟨_, by framecalc using hmW⟩
          obtain ⟨Rvm, hvmMem⟩ := hvmEx
          have hvO : ((1#64 + v) * 4#64).toNat = 4 * (1 + v.toNat) := by
            simp only [BitVec.toNat_mul, BitVec.toNat_add]
            change (1 + v.toNat) % 2 ^ 64 * 4 % 2 ^ 64 = _; omega
          refine wp_join_grp (fun p m' => Jv p m') (fun _ _ h => h) ?_
        ftactic => rintro Jv1 hJv1
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hvmMem hvm60
            (by change ((1#64 + v) * 4#64).toNat + 4 ≤ _; rw [hvO]; omega) ?_
          have hvtR := rd32Bv64_eq_rd32Bs_of_off vmapBytes ((1#64 + v) * 4#64)
            (4 * (1 + v.toNat)) hvO
          generalize hgvt : rd32Bv64 vmapBytes ((1 + v) * 4).toNat = vtBv
          change (rd32Bv64 vmapBytes ((1 + v) * 4).toNat).toNat = _ at hvtR
          rw [hgvt] at hvtR; clear hgvt
          refine wp_let_cmp_eq_split (fun hvtEq => ?_) (fun _ => ?_)
        · fsteps_nogrp
          · tactic => omega
          · tactic =>
              rename_i pk hpkEq hpkLen hm1
              have hvi : (v * 8#64).toNat / 8 = v.toNat := by bv_omega
              have hltA : (v * 8#64).toNat / 8 < accWs.length := by rw [hvi, haccLen]; exact hvLt
              have haccV := haccB v.toNat hvLt
              have hcur : (accWs[(v * 8#64).toNat / 8]'hltA).toInt =
                  (accWs.getD v.toNat 0#64).toInt := by
                simp only [hvi, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : v.toNat < accWs.length), Option.getD_some]
              have hnvInt : (accWs[(v * 8#64).toNat / 8]'hltA + scBv).toInt =
                  (accWs.getD v.toNat 0#64).toInt + scBv.toInt := by
                rw [bv64_add_toInt_exact (by omega) (by omega), hcur]
              have hnvLo : -0x10000000000000 <
                  (accWs[(v * 8#64).toNat / 8]'hltA + scBv).toInt := by
                have h0 := (by assumption : BitVec.sle
                  (accWs[(v * 8#64).toNat / 8]'hltA + scBv) (-4503599627370496#64) = false)
                rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h0
                change ¬ _ ≤ -4503599627370496 at h0; omega
              have hnvHi : (accWs[(v * 8#64).toNat / 8]'hltA + scBv).toInt <
                  0x10000000000000 := by
                have h0 := (by assumption : BitVec.sle 4503599627370496#64
                  (accWs[(v * 8#64).toNat / 8]'hltA + scBv) = false)
                rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h0
                change ¬ 4503599627370496 ≤ _ at h0; omega
              have hpkFull : pk = accWs.set v.toNat (accWs[(v * 8#64).toNat / 8]'hltA + scBv) := by
                rw [hpkEq]; congr 1
              refine Or.inr ⟨rfl, hnvBv, by omega, pk, stkWs, by rw [hpkLen, haccLen],
                hstkLen, by rw [← hstkPtrEq]; framecalc using hm1, ?_,
                fun i hi => hstkOk i (by omega), ?_⟩
              · rw [hpkFull]; intro j hj
                by_cases hjv : j = v.toNat
                · subst hjv; rw [list_getD_set_eq _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
                · rw [list_getD_set_ne _ _ _ _ _ (Ne.symm hjv)]; exact haccB j hj
              · rw [hpkFull]; intro M ρ
                have hcp := hconsPop M ρ
                have htidV : (rd32Bs vmapBytes (4 * (1 + v.toNat))).toNat = tidBv.toNat := by
                  rw [← hvtR, hvtEq]
                dsimp only at hcp ⊢
                by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
                · rw [evalLinAcc_set_add_int M ρ haccLen hvLt hnvInt,
                    lfk_ctx_get_var_int prob M ρ vmapBytes hv1 hvLt, htidV,
                    Lean.Grind.AddCommMonoid.add_assoc,
                    Lean.Grind.AddCommMonoid.add_comm (scBv.toInt • _)]
                  exact hcp
                · letI : RealField M.R := M.realField
                  rw [evalLinAcc_set_add_real M ρ haccLen hvLt hnvInt,
                    lfk_ctx_get_var_real prob M ρ vmapBytes hv1 hvLt, htidV,
                    Lean.Grind.AddCommMonoid.add_assoc,
                    Lean.Grind.AddCommMonoid.add_comm (scBv.toInt • _)]
                  exact hcp
        · fsteps_nogrp
          · tactic =>
              have hv1' := bv64_toNat_add_one (x := v) (by omega)
              rw [show (v + 1 : BitVec 64) = v + 1#64 from rfl, hv1']; omega
          · tactic =>
              have hv1' := bv64_toNat_add_one (x := v) (by omega)
              refine Or.inl ⟨rfl,
                by rw [show (v + 1 : BitVec 64) = v + 1#64 from rfl, hv1']; omega,
                by rw [show (v + 1 : BitVec 64) = v + 1#64 from rfl, hv1']; omega, rfl⟩
      · tactic =>
          exact hAfter mv v mlV (hinvV.elim (fun ⟨h1, _, _, h4⟩ => Or.inl ⟨h1, h4⟩)
            (fun ⟨h1, _, h3⟩ => Or.inr ⟨h1, h3⟩))

private theorem op_code_from_ternary {useIntBv w2Bv : BitVec 64} {useInt : Bool}
    {nd : NodeRec} {opI opR : NodeOp}
    (huiEq : useIntBv = 1#64 ↔ useInt = true)
    (hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat)
    (hopEq : w2Bv &&& 65535#64 =
      if useIntBv = 1#64 then BitVec.ofNat 64 opI.toUInt16.toNat
      else BitVec.ofNat 64 opR.toUInt16.toNat) :
    if useInt then nd.op = opI.toUInt16 else nd.op = opR.toUInt16 := by
  cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hne : useIntBv ≠ 1#64 := fun h => Bool.false_ne_true (huiEq.mp h)
    simp only [hne, ↓reduceIte] at hopEq
    exact u16_eq_of_toNat (by
      rw [← hopE, hopEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans opR.toUInt16.toBitVec.isLt (by decide)))
  · have heq : useIntBv = 1#64 := huiEq.mpr rfl
    simp only [heq, ↓reduceIte] at hopEq
    exact u16_eq_of_toNat (by
      rw [← hopE, hopEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans opI.toUInt16.toBitVec.isLt (by decide)))

private theorem arity_u16_of_shr16 {w2Bv : BitVec 64} {nd : NodeRec} {k : Nat}
    (harE : (w2Bv >>> (16 : BitVec 64)).toNat = nd.ar.toUInt16.toNat)
    (hk : w2Bv >>> (16 : BitVec 64) = BitVec.ofNat 64 k) (hkLt : k < 2 ^ 64) :
    nd.ar.toUInt16.toNat = k := by
  rw [← harE, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]

private theorem wp_lin_accum_op_toReal {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort sp tidBv scBv a0Bv : BitVec 64}
    {nVars arithSort : Nat} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hasNe : arithSort ≠ 0)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harI1 : nd.ar = .inline1)
    (ha0E : a0Bv.toNat = nd.a0.toNat) (hopTR : nd.op = NodeOp.toReal.toUInt16)
    (ha0K : prob_node_kind_is prob a0Bv.toNat arithSort)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var (sp - 1#64), Arg.imm 64, ()))
        fun ⟨cond, ⟨⟩⟩ =>
       .jnz (Arg.var cond) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i0, ⟨⟩⟩ =>
         .let_ (Op.mk (.mul i64) (Arg.var i0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
         .let_ (Op.mk (.add i64)
           (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
             Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
         .store (t := i64) (Arg.var a0Bv) (Arg.var p0)
          (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64) (Arg.var i1, Arg.imm 1, ())) fun ⟨i1', ⟨⟩⟩ =>
           .let_ (Op.mk (.mul i64) (Arg.var i1', Arg.imm 8, ())) fun ⟨o1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64)
             (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
               Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
           .store (t := i64) (Arg.var scBv) (Arg.var p1)
            (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp', ⟨⟩⟩ =>
             .jump Jc (Arg.var sp', ()))))) mlV := by
  have hsp1Lt : (sp - 1#64).toNat < 64 := by rw [hsp1]; omega
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i _ pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len hm1
      have hpkF : pk1 = (stkWs.set (2 * (sp.toNat - 1)) a0Bv).set
          (2 * (sp.toNat - 1) + 1) scBv := by
        rw [hpk1Eq, hpk0Eq]; congr 1
        · congr 1; bv_omega
        · bv_omega
      have hspEq : (sp - 1#64 + 1 : BitVec 64).toNat = (sp.toNat - 1) + 1 := by
        change (sp - 1#64 + 1#64).toNat = _; rw [bv64_toNat_add_one (by omega), hsp1]
      refine ⟨by rw [hspEq]; omega, accWs, pk1, haccLen,
        by rw [hpk1Len, hpk0Len, hstkLen], by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
      · rw [hpkF, hspEq]
        exact lin_stack_kind_push1 (by omega) hstkLen (fun i hi => hstkOk i (by omega)) ha0K
      · rw [hpkF, hspEq, lin_stack_push1_eq (by omega) hstkLen]
        intro M ρ; have hcp := hconsPop M ρ; dsimp only at hcp ⊢
        simp only [hasNe, ↓reduceIte] at hcp ⊢
        letI : RealField M.R := M.realField
        have hev := evalRealNode_toReal hwf htyp M ρ hnd harI1 hopTR
        rw [evalLinStack_append_single, ha0E, ← hev]; exact hcp

private theorem wp_lin_accum_op_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort sp tidBv scBv a0Bv : BitVec 64}
    {nVars arithSort : Nat} {useInt : Bool} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 →
      Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hNegInt : (-scBv).toInt = -scBv.toInt)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harI1 : nd.ar = .inline1)
    (ha0E : a0Bv.toNat = nd.a0.toNat)
    (has0_ui : arithSort = 0 → useInt = true)
    (hopNeg : if useInt then nd.op = NodeOp.intNegOp.toUInt16
              else nd.op = NodeOp.realNegOp.toUInt16)
    (ha0K : prob_node_kind_is prob a0Bv.toNat arithSort)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var (sp - 1#64), Arg.imm 64, ()))
        fun ⟨cond, ⟨⟩⟩ =>
       .jnz (Arg.var cond) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i0, ⟨⟩⟩ =>
         .let_ (Op.mk (.mul i64) (Arg.var i0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
         .let_ (Op.mk (.add i64)
           (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
             Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
         .store (t := i64) (Arg.var a0Bv) (Arg.var p0)
          (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64) (Arg.var i1, Arg.imm 1, ())) fun ⟨i1', ⟨⟩⟩ =>
           .let_ (Op.mk (.mul i64) (Arg.var i1', Arg.imm 8, ())) fun ⟨o1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64)
             (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
               Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
           .let_ (Op.mk (.neg i64) (Arg.var scBv, ())) fun ⟨nsc, ⟨⟩⟩ =>
           .store (t := i64) (Arg.var nsc) (Arg.var p1)
            (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp', ⟨⟩⟩ =>
             .jump Jc (Arg.var sp', ()))))) mlV := by
  have hsp1Lt : (sp - 1#64).toNat < 64 := by rw [hsp1]; omega
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i _ pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len hm1
      have hpkF : pk1 = (stkWs.set (2 * (sp.toNat - 1)) a0Bv).set
          (2 * (sp.toNat - 1) + 1) (-scBv) := by
        rw [hpk1Eq, hpk0Eq]; congr 1
        · congr 1; bv_omega
        · bv_omega
      have hspEq : (sp - 1#64 + 1 : BitVec 64).toNat = (sp.toNat - 1) + 1 := by
        change (sp - 1#64 + 1#64).toNat = _; rw [bv64_toNat_add_one (by omega), hsp1]
      refine ⟨by rw [hspEq]; omega, accWs, pk1, haccLen,
        by rw [hpk1Len, hpk0Len, hstkLen], by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
      · rw [hpkF, hspEq]
        exact lin_stack_kind_push1 (by omega) hstkLen (fun i hi => hstkOk i (by omega)) ha0K
      · rw [hpkF, hspEq, lin_stack_push1_eq (by omega) hstkLen]
        intro M ρ; have hcp := hconsPop M ρ; dsimp only at hcp ⊢
        by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
        · have hui : useInt = true := has0_ui has0
          simp only [hui, ↓reduceIte] at hopNeg
          have hev := (evalIntNode_ops hwf htyp M ρ hnd).1 ⟨harI1, hopNeg⟩
          rw [evalLinStack_append_single, hNegInt, zsmul_neg_eq, ha0E, ← hev]; exact hcp
        · letI : RealField M.R := M.realField
          have hev : evalRealNode prob M ρ tidBv.toNat = -evalRealNode prob M ρ nd.a0.toNat := by
            cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopNeg
            · exact (evalRealNode_ops hwf htyp M ρ hnd).1 ⟨harI1, hopNeg⟩
            · exact (evalRealNode_int_ops hwf htyp M ρ hnd).1 ⟨harI1, hopNeg⟩
          rw [evalLinStack_append_single, hNegInt, zsmul_neg_eq, ha0E, ← hev]; exact hcp

private theorem wp_lin_accum_op_add {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort sp tidBv scBv a0Bv a1Bv : BitVec 64}
    {nVars arithSort : Nat} {useInt : Bool} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 →
      Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harI2 : nd.ar = .inline2)
    (ha0E : a0Bv.toNat = nd.a0.toNat) (ha1E : a1Bv.toNat = nd.a1.toNat)
    (has0_ui : arithSort = 0 → useInt = true)
    (hopAdd : if useInt then nd.op = NodeOp.intAdd.toUInt16
              else nd.op = NodeOp.realAdd.toUInt16)
    (haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
      prob_node_kind_is prob a1Bv.toNat arithSort)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hret0V : Q (0#64, ()) mlV)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨sp2, ⟨⟩⟩ =>
       .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var sp2, Arg.imm 64, ()))
         fun ⟨cond, ⟨⟩⟩ =>
       .jnz (Arg.var cond) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i0, ⟨⟩⟩ =>
         .let_ (Op.mk (.mul i64) (Arg.var i0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
         .let_ (Op.mk (.add i64)
           (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
             Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
         .store (t := i64) (Arg.var a0Bv) (Arg.var p0)
          (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64) (Arg.var i1, Arg.imm 1, ())) fun ⟨i1', ⟨⟩⟩ =>
           .let_ (Op.mk (.mul i64) (Arg.var i1', Arg.imm 8, ())) fun ⟨o1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64)
             (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
               Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
           .store (t := i64) (Arg.var scBv) (Arg.var p1)
            (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp1, ⟨⟩⟩ =>
             .let_ (Op.mk (.mul i64) (Arg.var sp1, Arg.imm 2, ())) fun ⟨i2, ⟨⟩⟩ =>
             .let_ (Op.mk (.mul i64) (Arg.var i2, Arg.imm 8, ())) fun ⟨o2, ⟨⟩⟩ =>
             .let_ (Op.mk (.add i64)
               (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                 Arg.var o2, ())) fun ⟨p2, ⟨⟩⟩ =>
             .store (t := i64) (Arg.var a1Bv) (Arg.var p2)
              (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp1', ⟨⟩⟩ =>
               .let_ (Op.mk (.mul i64) (Arg.var sp1', Arg.imm 2, ())) fun ⟨i3, ⟨⟩⟩ =>
               .let_ (Op.mk (.add i64) (Arg.var i3, Arg.imm 1, ())) fun ⟨i3', ⟨⟩⟩ =>
               .let_ (Op.mk (.mul i64) (Arg.var i3', Arg.imm 8, ())) fun ⟨o3, ⟨⟩⟩ =>
               .let_ (Op.mk (.add i64)
                 (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                   Arg.var o3, ())) fun ⟨p3, ⟨⟩⟩ =>
               .store (t := i64) (Arg.var scBv) (Arg.var p3)
                (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨sp', ⟨⟩⟩ =>
                 .jump Jc (Arg.var sp', ()))))))) mlV := by
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i _ pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len _ _ pk2 hpk2Eq
        hpk2Len _ _ pk3 hpk3Eq hpk3Len hm1
      have hsp2 : (sp.toNat - 1) + 2 ≤ 64 := by bv_omega
      have hspEq : (sp - 1#64 + 2 : BitVec 64).toNat = (sp.toNat - 1) + 2 := by
        rw [BitVec.toNat_add, hsp1]; change (sp.toNat - 1 + 2) % 2 ^ 64 = _; omega
      have hpkF : pk3 = ((((stkWs.set (2 * (sp.toNat - 1)) a0Bv).set
          (2 * (sp.toNat - 1) + 1) scBv).set (2 * ((sp.toNat - 1) + 1)) a1Bv).set
          (2 * ((sp.toNat - 1) + 1) + 1) scBv) := by
        rw [hpk3Eq, hpk2Eq, hpk1Eq, hpk0Eq]
        congr 1
        · congr 1
          · congr 1
            · congr 1; bv_omega
            · bv_omega
          · bv_omega
        · bv_omega
      refine ⟨by rw [hspEq]; omega, accWs, pk3, haccLen,
        by rw [hpk3Len, hpk2Len, hpk1Len, hpk0Len, hstkLen],
        by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
      · rw [hpkF, hspEq]
        exact lin_stack_kind_push2 hsp2 hstkLen (fun i hi => hstkOk i (by omega)) haK.1 haK.2
      · rw [hpkF, hspEq, lin_stack_push2_eq hsp2 hstkLen]
        intro M ρ; have hcp := hconsPop M ρ; dsimp only at hcp ⊢
        by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
        · have hui : useInt = true := has0_ui has0
          simp only [hui, ↓reduceIte] at hopAdd
          have hev := (evalIntNode_ops hwf htyp M ρ hnd).2.1 ⟨harI2, hopAdd⟩
          simp only [evalLinStack, List.foldl_append, List.foldl_cons, List.foldl_nil] at hcp ⊢
          rw [Lean.Grind.AddCommMonoid.add_assoc, ← Lean.Grind.IntModule.zsmul_add,
            ha0E, ha1E, ← hev]
          exact hcp
        · letI : RealField M.R := M.realField
          have hev : evalRealNode prob M ρ tidBv.toNat =
              evalRealNode prob M ρ nd.a0.toNat + evalRealNode prob M ρ nd.a1.toNat := by
            cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopAdd
            · exact (evalRealNode_ops hwf htyp M ρ hnd).2.1 ⟨harI2, hopAdd⟩
            · exact (evalRealNode_int_ops hwf htyp M ρ hnd).2.1 ⟨harI2, hopAdd⟩
          simp only [evalLinStack, List.foldl_append, List.foldl_cons, List.foldl_nil] at hcp ⊢
          rw [Lean.Grind.AddCommMonoid.add_assoc, ← Lean.Grind.IntModule.zsmul_add,
            ha0E, ha1E, ← hev]
          exact hcp

private theorem wp_lin_accum_op_sub {Γ : Env} {Q : Post [i64]} {X : XPost} {mlV : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr rootTid scale nvAndSort sp tidBv scBv a0Bv a1Bv : BitVec 64}
    {nVars arithSort : Nat} {useInt : Bool} {accWs0 accWs stkWs : List (BitVec 64)} {R : Mem 64 →
      Prop}
    {nd : NodeRec} {Jc : Cont [i64]}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (haccLen : accWs.length = nVars) (hstkLen : stkWs.length = 128)
    (hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * nVars))
    (hspLe : sp.toNat ≤ 64) (hspPos : 0 < sp.toNat) (hsp1 : (sp - 1#64).toNat = sp.toNat - 1)
    (hNegInt : (-scBv).toInt = -scBv.toInt)
    (hnd : prob.nodes[tidBv.toNat]? = some nd) (harI2 : nd.ar = .inline2)
    (ha0E : a0Bv.toNat = nd.a0.toNat) (ha1E : a1Bv.toNat = nd.a1.toNat)
    (has0_ui : arithSort = 0 → useInt = true)
    (hopSub : if useInt then nd.op = NodeOp.intSub.toUInt16
              else nd.op = NodeOp.realSub.toUInt16)
    (haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
      prob_node_kind_is prob a1Bv.toNat arithSort)
    (hmW : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64) stkWs ⋆ R) mlV)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hstkOk : ∀ i < sp.toNat, prob_node_kind_is prob (stkWs.getD (2 * i) 0#64).toNat arithSort)
    (hconsPop : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp.toNat - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat)
    (hret0V : Q (0#64, ()) mlV)
    (hJc : ∀ xs m', LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
      rootTid scale nVars arithSort accWs0 R xs.1.toNat m' → Jc xs m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨sp2, ⟨⟩⟩ =>
       .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var sp2, Arg.imm 64, ()))
         fun ⟨cond, ⟨⟩⟩ =>
       .jnz (Arg.var cond) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i0, ⟨⟩⟩ =>
         .let_ (Op.mk (.mul i64) (Arg.var i0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
         .let_ (Op.mk (.add i64)
           (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
             Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
         .store (t := i64) (Arg.var a0Bv) (Arg.var p0)
          (.let_ (Op.mk (.mul i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨i1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64) (Arg.var i1, Arg.imm 1, ())) fun ⟨i1', ⟨⟩⟩ =>
           .let_ (Op.mk (.mul i64) (Arg.var i1', Arg.imm 8, ())) fun ⟨o1, ⟨⟩⟩ =>
           .let_ (Op.mk (.add i64)
             (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
               Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
           .store (t := i64) (Arg.var scBv) (Arg.var p1)
            (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp1, ⟨⟩⟩ =>
             .let_ (Op.mk (.mul i64) (Arg.var sp1, Arg.imm 2, ())) fun ⟨i2, ⟨⟩⟩ =>
             .let_ (Op.mk (.mul i64) (Arg.var i2, Arg.imm 8, ())) fun ⟨o2, ⟨⟩⟩ =>
             .let_ (Op.mk (.add i64)
               (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                 Arg.var o2, ())) fun ⟨p2, ⟨⟩⟩ =>
             .store (t := i64) (Arg.var a1Bv) (Arg.var p2)
              (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 1, ())) fun ⟨sp1', ⟨⟩⟩ =>
               .let_ (Op.mk (.mul i64) (Arg.var sp1', Arg.imm 2, ())) fun ⟨i3, ⟨⟩⟩ =>
               .let_ (Op.mk (.add i64) (Arg.var i3, Arg.imm 1, ())) fun ⟨i3', ⟨⟩⟩ =>
               .let_ (Op.mk (.mul i64) (Arg.var i3', Arg.imm 8, ())) fun ⟨o3, ⟨⟩⟩ =>
               .let_ (Op.mk (.add i64)
                 (Arg.var (scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64),
                   Arg.var o3, ())) fun ⟨p3, ⟨⟩⟩ =>
               .let_ (Op.mk (.neg i64) (Arg.var scBv, ())) fun ⟨nsc, ⟨⟩⟩ =>
               .store (t := i64) (Arg.var nsc) (Arg.var p3)
                (.let_ (Op.mk (.add i64) (Arg.var (sp - 1#64), Arg.imm 2, ())) fun ⟨sp', ⟨⟩⟩ =>
                 .jump Jc (Arg.var sp', ()))))))) mlV := by
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i _ pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len _ _ pk2 hpk2Eq
        hpk2Len _ _ pk3 hpk3Eq hpk3Len hm1
      have hsp2 : (sp.toNat - 1) + 2 ≤ 64 := by bv_omega
      have hspEq : (sp - 1#64 + 2 : BitVec 64).toNat = (sp.toNat - 1) + 2 := by
        rw [BitVec.toNat_add, hsp1]; change (sp.toNat - 1 + 2) % 2 ^ 64 = _; omega
      have hpkF : pk3 = ((((stkWs.set (2 * (sp.toNat - 1)) a0Bv).set
          (2 * (sp.toNat - 1) + 1) scBv).set (2 * ((sp.toNat - 1) + 1)) a1Bv).set
          (2 * ((sp.toNat - 1) + 1) + 1) (-scBv)) := by
        rw [hpk3Eq, hpk2Eq, hpk1Eq, hpk0Eq]
        congr 1
        · congr 1
          · congr 1
            · congr 1; bv_omega
            · bv_omega
          · bv_omega
        · bv_omega
      refine ⟨by rw [hspEq]; omega, accWs, pk3, haccLen,
        by rw [hpk3Len, hpk2Len, hpk1Len, hpk0Len, hstkLen],
        by rw [← hstkPtrEq]; framecalc using hm1, haccB, ?_, ?_⟩
      · rw [hpkF, hspEq]
        exact lin_stack_kind_push2 hsp2 hstkLen (fun i hi => hstkOk i (by omega)) haK.1 haK.2
      · rw [hpkF, hspEq, lin_stack_push2_eq hsp2 hstkLen]
        intro M ρ; have hcp := hconsPop M ρ; dsimp only at hcp ⊢
        by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hcp ⊢
        · have hui : useInt = true := has0_ui has0
          simp only [hui, ↓reduceIte] at hopSub
          have hev := (evalIntNode_ops hwf htyp M ρ hnd).2.2.1 ⟨harI2, hopSub⟩
          simp only [evalLinStack, List.foldl_append, List.foldl_cons, List.foldl_nil] at hcp ⊢
          rw [Lean.Grind.AddCommMonoid.add_assoc, hNegInt, zsmul_sub_eq, ha0E, ha1E, ← hev]
          exact hcp
        · letI : RealField M.R := M.realField
          have hev : evalRealNode prob M ρ tidBv.toNat =
              evalRealNode prob M ρ nd.a0.toNat - evalRealNode prob M ρ nd.a1.toNat := by
            cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopSub
            · exact (evalRealNode_ops hwf htyp M ρ hnd).2.2.1 ⟨harI2, hopSub⟩
            · exact (evalRealNode_int_ops hwf htyp M ρ hnd).2.2.1 ⟨harI2, hopSub⟩
          simp only [evalLinStack, List.foldl_append, List.foldl_cons, List.foldl_nil] at hcp ⊢
          rw [Lean.Grind.AddCommMonoid.add_assoc, hNegInt, zsmul_sub_eq, ha0E, ha1E, ← hev]
          exact hcp

private theorem lin_cons_pop {prob : SundanceProb} {vmapBytes : List UInt8}
    {rootTid scale tidBv scBv : BitVec 64} {nVars arithSort sp : Nat}
    {accWs0 accWs stkWs : List (BitVec 64)}
    (hspPos : 0 < sp)
    (htidG : stkWs.getD (2 * (sp - 1)) 0#64 = tidBv)
    (hscG : stkWs.getD (2 * (sp - 1) + 1) 0#64 = scBv)
    (hcons : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs sp) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs sp) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalIntNode prob M ρ) (stkPairs stkWs (sp - 1)) +
            scBv.toInt • evalIntNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalIntNode prob M ρ rootTid.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          (evalLinStack (evalRealNode prob M ρ) (stkPairs stkWs (sp - 1)) +
            scBv.toInt • evalRealNode prob M ρ tidBv.toNat) =
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs0.map BitVec.toInt) nVars +
          scale.toInt • evalRealNode prob M ρ rootTid.toNat := by
  intro M ρ; have hc := hcons M ρ
  have hspEq : sp = (sp - 1) + 1 := by omega
  rw [hspEq, stkPairs_succ, htidG, hscG] at hc; dsimp only at hc ⊢
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hc ⊢
  · rwa [evalLinStack_append_single] at hc
  · rwa [evalLinStack_append_single] at hc

private theorem lin_arith_kind_neg {prob : SundanceProb} {tid arithSort : Nat} {nd : NodeRec}
    {useInt : Bool} (htyp : ProbTyped prob) (htidLt : tid < prob.nodes.size)
    (hnd : prob.nodes[tid]? = some nd) (hasLe : arithSort ≤ 1)
    (has0_ui : arithSort = 0 → useInt = true) (harI1 : nd.ar = .inline1)
    (hop : if useInt then nd.op = NodeOp.intNegOp.toUInt16 else nd.op = NodeOp.realNegOp.toUInt16) :
    prob_node_kind_is prob nd.a0.toNat arithSort := by
  have hKids := probTyped_arith_children htyp htidLt hnd
  cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
  · have has1 : arithSort = 1 :=
      if h0 : arithSort = 0 then absurd (has0_ui h0) Bool.false_ne_true else by omega
    rw [has1]; exact hKids.2.1 ⟨harI1, hop⟩
  · exact prob_node_kind_is_of_int (hKids.1 ⟨harI1, hop⟩)

private theorem lin_arith_kind_bin {prob : SundanceProb} {tid arithSort : Nat} {nd : NodeRec}
    {useInt : Bool} (htyp : ProbTyped prob) (htidLt : tid < prob.nodes.size)
    (hnd : prob.nodes[tid]? = some nd) (hasLe : arithSort ≤ 1)
    (has0_ui : arithSort = 0 → useInt = true) (harI2 : nd.ar = .inline2)
    (hop : if useInt then
        nd.op = NodeOp.intAdd.toUInt16 ∨ nd.op = NodeOp.intSub.toUInt16 ∨
          nd.op = NodeOp.intMul.toUInt16
      else
        nd.op = NodeOp.realAdd.toUInt16 ∨ nd.op = NodeOp.realSub.toUInt16 ∨
          nd.op = NodeOp.realMul.toUInt16) :
    prob_node_kind_is prob nd.a0.toNat arithSort ∧
      prob_node_kind_is prob nd.a1.toNat arithSort := by
  have hKids := probTyped_arith_children htyp htidLt hnd
  cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
  · have has1 : arithSort = 1 :=
      if h0 : arithSort = 0 then absurd (has0_ui h0) Bool.false_ne_true else by omega
    rw [has1]; exact hKids.2.2.2.1 ⟨harI2, hop⟩
  · have h := hKids.2.2.1 ⟨harI2, hop⟩
    exact ⟨prob_node_kind_is_of_int h.1, prob_node_kind_is_of_int h.2⟩

private theorem lin_arith_kind_pooled {prob : SundanceProb} {tid arithSort : Nat} {nd : NodeRec}
    {useInt : Bool} (htyp : ProbTyped prob) (htidLt : tid < prob.nodes.size)
    (hnd : prob.nodes[tid]? = some nd) (hasLe : arithSort ≤ 1)
    (has0_ui : arithSort = 0 → useInt = true) (harP : nd.ar = .pooled)
    (hop : if useInt then nd.op = NodeOp.intAdd.toUInt16 else nd.op = NodeOp.realAdd.toUInt16) :
    nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
      ∀ k < nd.a1.toNat, ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        prob_node_kind_is prob pk.toNat arithSort := by
  have hKids := probTyped_arith_children htyp htidLt hnd
  cases useInt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
  · have has1 : arithSort = 1 :=
      if h0 : arithSort = 0 then absurd (has0_ui h0) Bool.false_ne_true else by omega
    rw [has1]; exact hKids.2.2.2.2.2.1 ⟨harP, hop⟩
  · obtain ⟨hle, hk⟩ := hKids.2.2.2.2.1 ⟨harP, hop⟩
    exact ⟨hle, fun k hlt => by
      obtain ⟨pk, hpk, hpki⟩ := hk k hlt
      exact ⟨pk, hpk, prob_node_kind_is_of_int hpki⟩⟩

private theorem lin_carve_stk0 {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr : BitVec 64} {nVars : Nat} {accWs0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs0 ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) mem) :
    ∃ stkWs0 : List (BitVec 64), stkWs0.length = 128 ∧
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs0 ⋆
        array (t := i64) (scratchPtr + BitVec.ofNat 64 (8 * nVars)) stkWs0 ⋆ R) mem := by
  have hreg : (region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs0 ⋆ R)) mem := by framecalc using hm
  obtain ⟨stkWs0, hlen, hm1⟩ := region1024_carve_stk hreg
  exact ⟨stkWs0, hlen, by framecalc using hm1⟩

private theorem lin_ret0_of_stk {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr scratchPtr : BitVec 64} {nVars : Nat} {accWs stkWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]}
    (ha : accWs.length = nVars) (hs : stkWs.length = 128)
    (hm' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      array (t := i64) (scratchPtr + BitVec.ofNat 64 (8 * nVars)) stkWs ⋆ R) m')
    (hQ : ∀ (accWs' : List (BitVec 64)) (m1 : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m1 →
      Q (0#64, ()) m1) :
    Q (0#64, ()) m' := by
  have hr : (region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs ⋆ R)) m' :=
    array128_to_region1024 hs (by framecalc using hm')
  exact hQ accWs m' ha (by framecalc using hr)

private theorem lin_prob_sec_offs {prob : SundanceProb} {probBytes : List UInt8}
    (hpv : ProbWireView probBytes prob) :
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat)).toNat =
      prob.hdr.layout.sortOff ∧
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat)).toNat =
      prob.hdr.layout.nodeOff ∧
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat)).toNat =
      prob.hdr.layout.poolOff ∧
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (4 : BitVec 64).toNat)).toNat =
      prob.hdr.layout.litOff := by
  have hph := hpv.hdr_eq; have hplen60 := hpv.len_lt
  have hsortB := hpv.sort_bound; have hnodeB := hpv.node_bound
  have hpoolB := hpv.pool_bound; have hlitB := hpv.lit_bound
  exact ⟨probSecOff_bv64_toNat hph (0 : BitVec 64) (by change prob.hdr.layout.sortOff < _; omega),
    probSecOff_bv64_toNat hph (2 : BitVec 64) (by change prob.hdr.layout.nodeOff < _; omega),
    probSecOff_bv64_toNat hph (3 : BitVec 64) (by change prob.hdr.layout.poolOff < _; omega),
    probSecOff_bv64_toNat hph (4 : BitVec 64) (by change prob.hdr.layout.litOff < _; omega)⟩

theorem sc_lin_accum_expr_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hReadC : Γ.Has "sc_lin_read_const" scLinReadConstSpec)
    (hMul : Γ.Has "sc_lin_mul_i64" scLinMulI64Spec) :
    ∀ xs m Q X, scLinAccumExprSpec xs m Q X →
      Func.wp Γ sc_lin_accum_expr_body xs m Q X := by
  rintro ⟨probPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, accWs0, R, hm, hprob, hwf, htyp, hnvPos, hnvLe, hasLe,
     hvmLen, hacc0Len, hrootLt, ⟨rn, hrn, rsr, hrsr, hrsk⟩, hvmapOk, hacc0B, hQ⟩
  unfold Func.wp sc_lin_accum_expr_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsortB := hpv.sort_bound; have hnodeB := hpv.node_bound
  have hpoolB := hpv.pool_bound; have hlitB := hpv.lit_bound
  have hvm60 : vmapBytes.length < 2 ^ 60 := by omega
  let nVars := nvAndSort.toNat % 2 ^ 32; let arithSort := nvAndSort.toNat / 2 ^ 32
  obtain ⟨stkWs0, hstk0Len, hmS⟩ := lin_carve_stk0 hm
  have hret0_any : ∀ (accWs stkWs : List (BitVec 64)) (m' : Mem 64),
      accWs.length = nVars → stkWs.length = 128 →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs ⋆
        array (t := i64) (scratchPtr + BitVec.ofNat 64 (8 * nVars)) stkWs ⋆ R) m' →
      Q (0#64, ()) m' := fun accWs stkWs m' ha hs hm' =>
    lin_ret0_of_stk ha hs hm' (fun a m1 ha' hm1 =>
      hQ 0#64 a m1 (Or.inl rfl) ha' hm1 (fun h => absurd h (by decide)))
  obtain ⟨Rpb, hpbMem0⟩ : ∃ Rpb, (bytes probPtr probBytes ⋆ Rpb) mem := ⟨_, by framecalc using hmS⟩
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_probSec_imm hProbSec hpbMem0 hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem0 hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem0 hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem0 hplen64 hplen60 ?_
      refine wp_rd32_imm hRd32 hpbMem0 hplen60 (by change 24 + 4 ≤ _; omega) ?_
      obtain ⟨hsoEq, hnoEq, hpoEq, hloEq⟩ := lin_prob_sec_offs hpv
      have hnlEq := rd32Bv64_eq_of_off (24 : BitVec 64) rfl hpv.nLit_eq
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgpo : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      generalize hglo : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (4 : BitVec 64).toNat) = litOff
      generalize hgnl : rd32Bv64 probBytes (24 : BitVec 64).toNat = nLit
      rw [hgso] at hsoEq; rw [hgno] at hnoEq; rw [hgpo] at hpoEq; rw [hglo] at hloEq
      rw [hgnl] at hnlEq; clear hgso hgno hgpo hglo hgnl hpbMem0 Rpb hProbSec
      have hnvBv : (nvAndSort &&& 0xFFFFFFFF#64).toNat = nVars := bv64_and_u32_toNat nvAndSort
      have hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort := bv64_shr32_toNat nvAndSort
      have hstkPtrEq : scratchPtr + (nvAndSort &&& 0xFFFFFFFF#64) * 8#64 =
          scratchPtr + BitVec.ofNat 64 (8 * nVars) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hnvBv]
        change nVars * 8 % 2 ^ 64 = (8 * nVars) % 2 ^ 64; omega
      rw [← hstkPtrEq] at hmS
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (LinAccumInv prob probBytes vmapBytes probPtr vmapPtr scratchPtr
          rootTid scale nVars arithSort accWs0 R)
        (fun (_, budget, ()) _ => budget.toNat) ?_ ?_
    · ftactic => rintro Jw hJw
      fsteps
      tactic =>
        rename_i pk0 hpk0Eq hpk0Len _ _ pk1 hpk1Eq hpk1Len hm1
        have hpk1Idx : (((nvAndSort &&& 4294967295#64) * 8#64).toNat + 8 -
            ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8 = 1 := by omega
        have hpk1Full : pk1 = (stkWs0.set 0 rootTid).set 1 scale := by
          rw [hpk1Eq, hpk0Eq, hpk1Idx]
        refine ⟨by decide, by decide, accWs0, pk1, hacc0Len, by rw [hpk1Len, hpk0Len, hstk0Len],
          by rw [← hstkPtrEq]; framecalc using hm1, hacc0B, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by change i < 1 at hi; omega
          subst hi0
          rw [hpk1Full, list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by omega)]
          exact ⟨hrootLt, rn, hrn, rsr, hrsr, hrsk⟩
        · intro M ρ
          have hsp1 : stkPairs ((stkWs0.set 0 rootTid).set 1 scale) 1 =
              [(rootTid.toNat, scale.toInt)] := by
            simp [stkPairs, List.getD_eq_getElem?_getD, hstk0Len]
          rw [hpk1Full]; dsimp only
          change if arithSort = 0 then _ + evalLinStack _ (stkPairs _ 1) = _
            else _ + evalLinStack _ (stkPairs _ 1) = _
          by_cases has0 : arithSort = 0 <;>
            simp only [has0, ↓reduceIte, hsp1, evalLinStack, List.foldl_cons, List.foldl_nil,
              Lean.Grind.AddCommMonoid.zero_add]
    · ftactic =>
        rintro Jw ⟨sp, budget, ⟨⟩⟩ mlW ⟨hbudLe, hspLe, accWs, stkWs, haccLen, hstkLen, hmW,
          haccB, hstkOk, hcons⟩ ihW
        try dsimp only [Blocks.get]
        refine wp_join_grp_mem (fun _ => True) ?_ ?_
      · -- exit outer loop: return (sp == 0) ? 1 : 0
        ftactic => rintro _ _; refine wp_ret_val_grp fun J hJ => ?_
        fsteps_nogrp
        · tactic =>
            have hr : (region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆
                (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                  array (t := i64) scratchPtr accWs ⋆ R)) mlW :=
              array128_to_region1024 hstkLen (by framecalc using hmW)
            refine hQ 1#64 accWs mlW (Or.inr rfl) haccLen (by framecalc using hr) fun _ =>
              ⟨haccB, fun M ρ => ?_⟩
            have hc := hcons M ρ
            have hsp0 : sp.toNat = 0 := by rw [(by assumption : sp = 0#64)]; rfl
            rw [hsp0, stkPairs_zero] at hc; dsimp only at hc ⊢
            by_cases has0 : arithSort = 0 <;> (
              simp only [has0, ↓reduceIte, evalLinStack, List.foldl_nil,
                Lean.Grind.AddCommMonoid.add_zero] at hc
              change if arithSort = 0 then _ else _; simp only [has0, ↓reduceIte]; exact hc)
        · tactic =>
            exact hret0_any accWs stkWs mlW haccLen hstkLen hmW
      · ftactic =>
          rintro Jexit hJexit
          clear hmS hstk0Len
          rw [← hstkPtrEq] at hmW
        fsteps_nogrp
        · tactic =>
            exact hret0_any accWs stkWs mlW haccLen hstkLen (by rw [hstkPtrEq] at hmW; exact hmW)
        · tactic =>
            exact hret0_any accWs stkWs mlW haccLen hstkLen (by rw [hstkPtrEq] at hmW; exact hmW)
        · ftactic =>
            have hspPos : 0 < sp.toNat := by bv_omega
            have hbudPos : 0 < budget.toNat := by bv_omega
            have hsp1 : (sp - 1#64).toNat = sp.toNat - 1 := by
              rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + sp.toNat) % 2 ^ 64 = _; omega
            have hbud1 : (budget - 1#64).toNat = budget.toNat - 1 := by
              rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + budget.toNat) % 2 ^ 64 = _; omega
            have htiIdx : (((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                ((sp - 1#64) * 2#64 * 8#64).toNat -
                ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8 = 2 * (sp.toNat - 1) := by
              bv_omega
            have hscIdx : (((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8 = 2 * (sp.toNat - 1) + 1 := by
              bv_omega
            have htidG : stkWs.getD (2 * (sp.toNat - 1)) 0#64 =
                stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                  ((sp - 1#64) * 2#64 * 8#64).toNat -
                  ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega) := by
              simp only [htiIdx, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : 2 * (sp.toNat - 1) < stkWs.length),
                Option.getD_some]
            have hscG : stkWs.getD (2 * (sp.toNat - 1) + 1) 0#64 =
                stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                  (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                  ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega) := by
              simp only [hscIdx, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : 2 * (sp.toNat - 1) + 1 < stkWs.length),
                Option.getD_some]
            have hidx : ((nvAndSort &&& 4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64 +
                ((2 ^ 64 - 1 % 2 ^ 64 + sp.toNat) % 2 ^ 64 * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                (8 % 2 ^ 64) % 2 ^ 64 -
                (nvAndSort &&& 4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64) / 8 =
                (((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                  (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                  ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8 := by bv_omega
            have hscSle : BitVec.sle (stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega))
                (-4503599627370496#64) = false := by
              change BitVec.sle _ (-4503599627370496) = false
              rename_i hSleRaw; simpa only [hidx] using hSleRaw
            have hscSge : BitVec.sle 4503599627370496#64
                (stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                  (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                  ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega)) = false := by
              change BitVec.sle 4503599627370496 _ = false
              simpa only [hidx] using (by assumption : BitVec.sle 4503599627370496
                (stkWs[((nvAndSort &&& 4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64 +
                  ((2 ^ 64 - 1 % 2 ^ 64 + sp.toNat) % 2 ^ 64 * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                  (8 % 2 ^ 64) % 2 ^ 64 -
                  (nvAndSort &&& 4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64) / 8]'(by omega)) =
                false)
            have hscLo0 := bv64_toInt_gt_neg52_of_sle_false hscSle
            have hscHi0 := bv64_toInt_lt_pos52_of_sle_false hscSge
            clear hscSle hscSge
            generalize hgtid : stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                ((sp - 1#64) * 2#64 * 8#64).toNat -
                ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega) = tidBv
            generalize hgsc : stkWs[(((nvAndSort &&& 4294967295#64) * 8#64).toNat +
                (((sp - 1#64) * 2#64 + 1#64) * 8#64).toNat -
                ((nvAndSort &&& 4294967295#64) * 8#64).toNat) / 8]'(by omega) = scBv
            rw [hgtid] at htidG; rw [hgsc] at hscG hscLo0 hscHi0; clear hgtid hgsc htiIdx hscIdx
            have hscLo := hscLo0; have hscHi := hscHi0; clear hscLo0 hscHi0
            have htidKind := hstkOk (sp.toNat - 1) (by omega)
            rw [htidG] at htidKind
            have hconsPop := lin_cons_pop hspPos htidG hscG hcons
            -- Inner loop: `v = 1 .. n_vars`
            refine wp_lin_accum_v_loop hRd32 hnvPos hnvLe hvmLen haccLen hstkLen hnvBv hstkPtrEq
              hspLe hspPos hscLo hscHi hmW haccB hstkOk hconsPop
              (hret0_any accWs stkWs mlW haccLen hstkLen (by rw [hstkPtrEq] at hmW; exact hmW))
              fun mv _ mlV hinvV => ?_
            -- after v loop: check matched_var == 0
            refine wp_join_grp (fun (sp', ()) m' =>
              LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
                rootTid scale nVars arithSort accWs0 R sp'.toNat m') ?_ ?_
          · ftactic => rintro ⟨sp', ⟨⟩⟩ m' hok'
            fsteps_nogrp
            · tactic => change (budget - 1#64).toNat < budget.toNat; rw [hbud1]; omega
            · tactic => exact ⟨by change (budget - 1#64).toNat ≤ 256; rw [hbud1]; omega, hok'⟩
          · ftactic =>
              rintro Jm hJm
              refine wp_let_cmp_eq_imm_split (fun hmv0 => ?_) (fun hmvNe => ?_)
            · -- matched_var == 0
              ftactic =>
                obtain ⟨_, rfl⟩ : mv = 0#64 ∧ mlV = mlW :=
                  hinvV.resolve_right (fun ⟨hmv1, _⟩ => absurd (hmv0.symm.trans hmv1) (by decide))
                obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes probPtr probBytes ⋆ Rpb) mlV :=
                  ⟨_, by framecalc using hmW⟩
                have htidLt : tidBv.toNat < prob.nodes.size := htidKind.1
                refine wp_lin_read_const_at hReadC hpbMem hprob hwf htyp hnoEq hloEq hnlEq htidLt
                  (by change (nvAndSort >>> (32 : BitVec 64)).toNat ≤ 1; rw [hasBv]; exact hasLe)
                  fun cenc hcencOk => ?_
                refine wp_join_grp (fun (sp', ()) m' =>
                  LinStateOk prob probBytes vmapBytes probPtr vmapPtr scratchPtr
                    rootTid scale nVars arithSort accWs0 R sp'.toNat m')
                  (fun xs m' h => by simp only [wp]; exact hJm xs m' h) ?_
              ftactic =>
                rintro Jc hJc
                refine wp_let_and1_eq1_split (fun hc1 => ?_) (fun _ => ?_)
              · -- constant literal
                tactic =>
                  obtain ⟨_, _, hshLt, hcvEv⟩ := hcencOk hc1
                  exact wp_lin_accum_const_branch hMul hnvPos haccLen hstkLen hasBv hstkPtrEq
                    hspLe hspPos hsp1 hmW haccB hstkOk hconsPop hshLt hcvEv
                    (hret0_any accWs stkWs mlV haccLen hstkLen
                      (by rw [hstkPtrEq] at hmW; exact hmW))
                    hJc
              · -- non-constant operator expansion: toReal / neg / add / pooled add / sub / mul
                fsteps_nogrp
                ftactic =>
                  obtain ⟨nd, hnd, hnd0, hnd1, hndop, hndar, hndsid⟩ :=
                    hpv.node_get tidBv.toNat htidLt
                  have hsidLt : nd.sortId.toNat < prob.sorts.size :=
                    (hwf.1.2 tidBv.toNat htidLt nd hnd).2.1
                  have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := tidBv) (by bv_omega)
                  have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tidBv) (k := 4#64)
                    (by bv_omega)
                  have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tidBv) (k := 8#64)
                    (by bv_omega)
                  have hnr12 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tidBv)
                    (k := 12#64) (by bv_omega)
                  refine wp_rd32_at hRd32 hpbMem hplen60
                    (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_rd32_at hRd32 hpbMem hplen60
                    (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _
                        rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_rd32_at hRd32 hpbMem hplen60
                    (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _
                        rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_rd32_at hRd32 hpbMem hplen60
                    (by change (nodeOff + tidBv * 16#64 + 12#64).toNat + 4 ≤ _
                        rw [hnr12]; change _ + _ + 12 + 4 ≤ _; omega) ?_
                  have ha0E := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64)
                    (by rw [hnr0]; omega) hnd0
                  have ha1E := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64)
                    (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd1
                  have hopE := rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
                    (by rw [hnr8]; change _ + _ + 8 = _; omega) hndop
                  have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64)
                    (by rw [hnr8]; change _ + _ + 8 = _; omega) hndar
                  have hsidE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 12#64)
                    (by rw [hnr12]; change _ + _ + 12 = _; omega) hndsid
                  generalize hga0 : rd32Bv64 probBytes (nodeOff + tidBv * 16).toNat = a0Bv
                  generalize hga1 : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 4).toNat = a1Bv
                  generalize hgw2 : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 8).toNat = w2Bv
                  generalize hgsid : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 12).toNat = sidBv
                  change (rd32Bv64 probBytes (nodeOff + tidBv * 16).toNat).toNat = _ at ha0E
                  change (rd32Bv64 probBytes (nodeOff + tidBv * 16 + 4).toNat).toNat = _ at ha1E
                  change (rd32Bv64 probBytes (nodeOff + tidBv * 16 + 8).toNat &&&
                    65535#64).toNat = _ at hopE
                  change (rd32Bv64 probBytes (nodeOff + tidBv * 16 + 8).toNat >>>
                    (16 : BitVec 64)).toNat = _ at harE
                  change (rd32Bv64 probBytes (nodeOff + tidBv * 16 + 12).toNat).toNat = _ at hsidE
                  rw [hga0] at ha0E; rw [hga1] at ha1E; rw [hgw2] at hopE harE; rw [hgsid] at hsidE
                  clear hga0 hga1 hgw2 hgsid
                  have hret0V : Q (0#64, ()) mlV :=
                    hret0_any accWs stkWs mlV haccLen hstkLen (by rw [hstkPtrEq] at hmW; exact hmW)
                  have hNegInt : (-scBv).toInt = -scBv.toInt :=
                    bv64_neg_toInt_exact (by omega) (by omega)
                fsteps_nogrp
                ftactic =>
                  refine wp_fwd_sp_grp fun Jc0 hJc0 => ?_
                  refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · -- else of TO_REAL: read tid_sk, compute use_int, dispatch neg/add/pooled/sub/mul
                  ftactic =>
                    rintro _ _
                    have hskO := bv64_add_mul16_add_toNat_fast (b := sortOff) (i := sidBv)
                      (k := 4#64) (by bv_omega)
                  fsteps_nogrp
                  ftactic =>
                    refine wp_rd32_at hRd32 hpbMem hplen60
                      (by change (sortOff + sidBv * 16#64 + 4#64).toNat + 4 ≤ _
                          rw [hskO]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                    generalize hgtsk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = tidSkBv
                    clear hgtsk
                    refine wp_join_grp_mem (fun (useIntBv, ()) =>
                      (useIntBv = 0#64 ∨ useIntBv = 1#64) ∧ (arithSort = 0 → useIntBv = 1#64)) ?_ ?_
                  · ftactic =>
                      rintro ⟨useIntBv, ⟨⟩⟩ ⟨hui01, has0_uiBv⟩
                      let useInt : Bool := decide (useIntBv = 1#64)
                      have huiEq : useIntBv = 1#64 ↔ useInt = true := by simp [useInt]
                      have has0_ui : arithSort = 0 → useInt = true := fun h =>
                        huiEq.mp (has0_uiBv h)
                      refine wp_ternary_eq1 (vT := 32#64) (vF := 51#64) ?_
                      refine wp_ternary_eq1 (vT := 34#64) (vF := 53#64) ?_
                      refine wp_ternary_eq1 (vT := 35#64) (vF := 54#64) ?_
                      refine wp_ternary_eq1 (vT := 36#64) (vF := 55#64) ?_
                      refine wp_fwd_sp_grp fun Jc1 hJc1 => ?_
                      refine wp_if_and_eq_split (fun har1 hopNeg => ?_) (fun _ => ?_)
                    · -- ar == inline1 && op == op_neg
                      tactic =>
                        have harI1 : nd.ar = .inline1 :=
                          (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har1 (by decide))).1 rfl
                        have hopNeg' := op_code_from_ternary (opI := .intNegOp) (opR := .realNegOp)
                          huiEq hopE hopNeg
                        have ha0K := ha0E ▸
                          lin_arith_kind_neg htyp htidLt hnd hasLe has0_ui harI1 hopNeg'
                        exact wp_lin_accum_op_neg hwf htyp haccLen hstkLen hstkPtrEq hspLe hspPos
                          hsp1 hNegInt hnd harI1 ha0E has0_ui hopNeg' ha0K hmW haccB hstkOk hconsPop
                          (fun xs m' h => hJc1 xs m' (hJc0 xs m' (hJc xs m' h)))
                    · ftactic =>
                        refine wp_fwd_sp_grp fun Jc2 hJc2 => ?_
                        refine wp_if_and_eq_split (fun har2 hopAdd => ?_) (fun _ => ?_)
                      · -- ar == inline2 && op == op_add
                        tactic =>
                          have harI2 : nd.ar = .inline2 :=
                            (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har2
                              (by decide))).2.1 rfl
                          have hopAdd' := op_code_from_ternary (opI := .intAdd) (opR := .realAdd)
                            huiEq hopE hopAdd
                          have haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
                              prob_node_kind_is prob a1Bv.toNat arithSort :=
                            ha0E ▸ ha1E ▸ lin_arith_kind_bin htyp htidLt hnd hasLe has0_ui harI2
                              (by by_cases hu : useInt = true <;>
                                  simp only [hu, ↓reduceIte] at hopAdd' ⊢ <;> exact Or.inl hopAdd')
                          exact wp_lin_accum_op_add hwf htyp haccLen hstkLen hstkPtrEq hspLe hspPos
                            hsp1 hnd harI2 ha0E ha1E has0_ui hopAdd' haK hmW haccB hstkOk hconsPop
                            hret0V
                            (fun xs m' h => hJc2 xs m' (hJc1 xs m' (hJc0 xs m' (hJc xs m' h))))
                      · ftactic =>
                          refine wp_fwd_sp_grp fun Jc3 hJc3 => ?_
                          refine wp_if_and_eq_split (fun har3 hopAdd => ?_) (fun _ => ?_)
                        · -- ar == pooled && op == op_add
                          tactic =>
                            have harP : nd.ar = .pooled :=
                              (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har3
                                (by decide))).2.2.1 rfl
                            have hopAdd' := op_code_from_ternary (opI := .intAdd) (opR := .realAdd)
                              huiEq hopE hopAdd
                            have hpoolOk :=
                              lin_arith_kind_pooled htyp htidLt hnd hasLe has0_ui harP hopAdd'
                            exact wp_lin_accum_op_pooled hRd32 hpv hwf htyp haccLen hstkLen hpoEq
                              hstkPtrEq hspLe hspPos hsp1 hnd harP ha0E ha1E has0_ui hopAdd' hpoolOk
                              hmW haccB hstkOk hconsPop hret0V
                              (fun xs m' h =>
                                hJc3 xs m' (hJc2 xs m' (hJc1 xs m' (hJc0 xs m' (hJc xs m' h)))))
                        · ftactic =>
                            refine wp_fwd_sp_grp fun Jc4 hJc4 => ?_
                            refine wp_if_and_eq_split (fun har2 hopSub => ?_) (fun _ => ?_)
                          · -- ar == inline2 && op == op_sub
                            tactic =>
                              have harI2 : nd.ar = .inline2 :=
                                (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har2
                                  (by decide))).2.1 rfl
                              have hopSub' := op_code_from_ternary (opI := .intSub)
                                (opR := .realSub) huiEq hopE hopSub
                              have haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
                                  prob_node_kind_is prob a1Bv.toNat arithSort :=
                                ha0E ▸ ha1E ▸ lin_arith_kind_bin htyp htidLt hnd hasLe has0_ui harI2
                                  (by by_cases hu : useInt = true <;>
                                      simp only [hu, ↓reduceIte] at hopSub' ⊢ <;>
                                      exact Or.inr (Or.inl hopSub'))
                              exact wp_lin_accum_op_sub hwf htyp haccLen hstkLen hstkPtrEq hspLe
                                hspPos hsp1 hNegInt hnd harI2 ha0E ha1E has0_ui hopSub' haK hmW
                                haccB hstkOk hconsPop hret0V (fun xs m' h =>
                                  hJc4 xs m' (hJc3 xs m' (hJc2 xs m' (hJc1 xs m' (hJc0 xs m'
                                    (hJc xs m' h))))))
                          · ftactic =>
                              refine wp_let_cmp_eq_imm_split (fun har2 => ?_)
                                (fun _ => by simp only [wp]; exact hret0V)
                              refine wp_let_cmp_eq_split (fun hopMul => ?_)
                                (fun _ => by simp only [wp]; exact hret0V)
                            · -- ar == inline2 && op == op_mul
                              tactic =>
                                have harI2 : nd.ar = .inline2 :=
                                  (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har2
                                    (by decide))).2.1 rfl
                                have hopMul' := op_code_from_ternary (opI := .intMul)
                                  (opR := .realMul) huiEq hopE hopMul
                                have haK : prob_node_kind_is prob a0Bv.toNat arithSort ∧
                                    prob_node_kind_is prob a1Bv.toNat arithSort :=
                                  ha0E ▸ ha1E ▸ lin_arith_kind_bin htyp htidLt hnd hasLe has0_ui
                                    harI2 (by by_cases hu : useInt = true <;>
                                      simp only [hu, ↓reduceIte] at hopMul' ⊢ <;>
                                      exact Or.inr (Or.inr hopMul'))
                                exact wp_lin_accum_op_mul hReadC hMul hprob hwf htyp haccLen hstkLen
                                  hnoEq hloEq hnlEq hasLe hasBv hstkPtrEq hspLe hspPos hsp1
                                  hnd harI2 ha0E ha1E has0_ui hopMul' haK hpbMem hmW haccB hstkOk
                                  hconsPop hret0V
                                  (fun xs m' h =>
                                    hJc4 xs m' (hJc3 xs m' (hJc2 xs m' (hJc1 xs m' (hJc0 xs m'
                                      (hJc xs m' h))))))
                  · ftactic => rintro Jui hJui
                    fsteps_nogrp
                    · tactic => exact ⟨Or.inr rfl, fun _ => rfl⟩
                    · tactic => exact ⟨Or.inr rfl, fun _ => rfl⟩
                    · tactic =>
                        refine ⟨Or.inl rfl, fun h0 => ?_⟩
                        exfalso; apply (by assumption : ¬ nvAndSort >>> (32 : BitVec 64) = 0#64)
                        exact BitVec.eq_of_toNat_eq (hasBv.trans h0)
                · -- entry of TO_REAL check: arith_sort != 0 && ar == INLINE1 && op == TO_REAL
                  ftactic => rintro Jelse hJelse
                  tactic =>
                    refine wp_if_ne0_and_eq_and_eq_split (fun hasBvNe har1 hop48 => ?_)
                      (hJelse () trivial)
                    have hasNe : arithSort ≠ 0 := by
                      intro hz; apply hasBvNe
                      exact BitVec.eq_of_toNat_eq (hasBv.trans hz)
                    have hKids := probTyped_arith_children htyp htidLt hnd
                    have harI1 : nd.ar = .inline1 :=
                      (arityCode_eq_of_u16_eq (arity_u16_of_shr16 harE har1 (by decide))).1 rfl
                    have hopTR : nd.op = NodeOp.toReal.toUInt16 := u16_eq_of_toNat (by
                      have h48 := congrArg BitVec.toNat hop48
                      rw [← hopE]; exact h48)
                    have ha0K : prob_node_kind_is prob a0Bv.toNat arithSort := by
                      rw [ha0E]; exact prob_node_kind_is_of_int (hKids.2.2.2.2.2.2 ⟨harI1, hopTR⟩)
                    exact wp_lin_accum_op_toReal hwf htyp haccLen hstkLen hstkPtrEq hspLe hspPos
                      hsp1
                      hasNe hnd harI1 ha0E hopTR ha0K hmW haccB hstkOk hconsPop
                      (fun xs m' h => hJc0 xs m' (hJc xs m' h))
            · -- matched_var != 0
              tactic =>
                rcases hinvV with ⟨hmv0, _⟩ | ⟨_, hok'⟩
                · exact absurd hmv0 hmvNe
                · simp only [wp]
                  exact hJm (sp - 1#64, ()) mlV (by dsimp only; rw [hsp1]; exact hok')
        · tactic => exact trivial
        · tactic => exact trivial

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
