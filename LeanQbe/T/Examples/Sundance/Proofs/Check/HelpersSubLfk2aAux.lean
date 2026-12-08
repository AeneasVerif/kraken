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
# FrameCalc WP Helpers: LFK Atom Matcher Support (`HelpersSubLfk2aAux`)

Internal helper lemmas supporting `HelpersSubLfk2a` (`sc_match_lfk_atom_wp` and
`sc_justify_lfk_hyp_wp`).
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

private theorem bv64_sub_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_shr1_and1_toNat (x : BitVec 64) :
    ((x >>> (1 : BitVec 64)) &&& 1#64).toNat = (x.toNat / 2) % 2 := by
  have h1 : (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : ((x >>> (1 : BitVec 64)) &&& 1#64).toNat =
      (x >>> (1 : BitVec 64)).toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [h2, h1]

theorem bv64_shr32_toNat' (x : BitVec 64) :
    (x >>> (32 : BitVec 64)).toNat = x.toNat / 2 ^ 32 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv64_and1_toNat (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem bv64_and_ff_toNat (x : BitVec 64) :
    (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem bv64_shr8_toNat (x : BitVec 64) :
    (x >>> (8 : BitVec 64)).toNat = x.toNat / 256 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_toInt_gt_neg52 {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) :
    -0x10000000000000 < x.toInt := by
  have hlt := BitVec.sle_iff_toInt_le (x := x) (y := -4503599627370496#64)
  rw [show (-4503599627370496#64).toInt = -4503599627370496 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem bv64_toInt_lt_pos52 {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) :
    x.toInt < 0x10000000000000 := by
  have hlt := BitVec.sle_iff_toInt_le (x := 4503599627370496#64) (y := x)
  rw [show (4503599627370496#64).toInt = 4503599627370496 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem probTyped_cmp_rhs {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tid : Nat} {n c0 : NodeRec} {sk0 : SortRec} {isIntAtom : Bool}
    (htid : tid < prob.nodes.size) (hn : prob.nodes[tid]? = some n) (har : n.ar = .inline2)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk0Eq : sk0.kind = if isIntAtom then .int else .real)
    (hop : (isIntAtom = true ∧
        (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intLt.toUInt16 ∨
         n.op = NodeOp.intGe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16 ∨
         n.op = NodeOp.eq.toUInt16)) ∨
      (isIntAtom = false ∧
        (n.op = NodeOp.realLe.toUInt16 ∨ n.op = NodeOp.realLt.toUInt16 ∨
         n.op = NodeOp.realGe.toUInt16 ∨ n.op = NodeOp.realGt.toUInt16 ∨
         n.op = NodeOp.eq.toUInt16))) :
    n.a0.toNat < prob.nodes.size ∧ n.a1.toNat < prob.nodes.size ∧
    ∃ c1 : NodeRec, prob.nodes[n.a1.toNat]? = some c1 ∧
      ∃ sk1 : SortRec, prob.sorts[c1.sortId.toNat]? = some sk1 ∧
        sk1.kind = if isIntAtom then .int else .real := by
  have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf htid hn har
  obtain ⟨n', hn', sr, _, hbody⟩ := htyp.2 tid htid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  obtain ⟨c0', c1, hc0', hc1, sk0', sk1, hsk0', hsk1, hcases⟩ := hbody
  rw [hc0, Option.some.injEq] at hc0'; subst hc0'
  rw [hsk0, Option.some.injEq] at hsk0'; subst hsk0'
  refine ⟨by omega, by omega, c1, hc1, sk1, hsk1, ?_⟩
  rcases hop with ⟨rfl, hopI⟩ | ⟨rfl, hopR⟩
  · simp only [↓reduceIte] at hsk0Eq ⊢
    rcases hopI with h | h | h | h | h
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases
      rw [← hcases.1, hsk0, Option.some.injEq] at hsk1; subst hsk1; exact hsk0Eq
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsk0Eq ⊢
    rcases hopR with h | h | h | h | h
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases; exact hcases.2.1
    · rw [h, NodeOp.ofUInt16?_toUInt16] at hcases
      rw [← hcases.1, hsk0, Option.some.injEq] at hsk1; subst hsk1; exact hsk0Eq

private theorem denoteTerms_append_single {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (ts : List Linarith.LinTerm) (t : Linarith.LinTerm) :
    Linarith.denoteTerms ctx (ts ++ [t]) =
      Linarith.denoteTerms ctx ts + t.coeff • ctx.get t.var := by
  induction ts with
  | nil =>
    simp [Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero,
      Lean.Grind.AddCommMonoid.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, Linarith.denoteTerms, ih, Lean.Grind.AddCommMonoid.add_assoc]

theorem linHypFromBytes_unpack {hypBytes : List UInt8} {h : Linarith.LinHyp}
    (hh : linHypFromBytes hypBytes = some h)
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24) :
    Linarith.decodeKind ((rd64Bs hypBytes 0).toNat % 256) = some h.kind ∧
    h.terms = (List.range ((rd64Bs hypBytes 0).toNat / 256)).map fun j =>
      { var := (rd64Bs hypBytes (8 * (1 + 2 * j))).toNat
        coeff := (rd64Bs hypBytes (8 * (2 + 2 * j))).toBitVec.toInt } := by
  unfold linHypFromBytes at hh
  dsimp only at hh
  cases hk : Linarith.decodeKind ((rd64Bs hypBytes 0).toNat % 256) with
  | none => rw [hk] at hh; cases hh
  | some k =>
    rw [hk] at hh; cases hh
    refine ⟨rfl, ?_⟩
    rw [Nat.mod_eq_of_lt hntLt]

theorem decodeKind_cases {k : Nat} {hk : Linarith.HypKind}
    (h : Linarith.decodeKind k = some hk) :
    (k = 0 → hk = .le) ∧ (k = 1 → hk = .lt) ∧ (k = 2 → hk = .eq) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro rfl <;> (simp [Linarith.decodeKind] at h; exact h.symm)

theorem lfk_ctx0_int (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    (mkLfkIntCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

theorem lfk_ctx0_real (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    letI : RealField M.R := M.realField
    (mkLfkRealCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkRealCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

theorem evalLinAcc_set_tight {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) {accWs : List (BitVec 64)} {nVars : Nat}
    (h0 : 0 < nVars) (hlen : accWs.length = nVars)
    (hz : ∀ v < nVars, accWs.getD v 0#64 = 0#64) :
    evalLinAcc ctx ((accWs.set 0 1#64).map BitVec.toInt) nVars = ctx.get 0 := by
  have hmap : (accWs.set 0 1#64).map BitVec.toInt =
      (accWs.map BitVec.toInt).set 0 ((accWs.map BitVec.toInt).getD 0 0 + 1) := by
    have h0z : (accWs.map BitVec.toInt).getD 0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : 0 < accWs.length)]
      have := hz 0 h0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < accWs.length),
        Option.getD_some] at this
      simp [this]
    rw [h0z, Int.zero_add, List.map_set]; rfl
  rw [hmap, sumRange_update_add ctx (accWs.map BitVec.toInt) 0 1 nVars h0 (by simp [hlen])]
  have hzAcc : evalLinAcc ctx (accWs.map BitVec.toInt) nVars = 0 := by
    apply evalLinAcc_zero
    intro v hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : v < accWs.length)]
    have := hz v hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : v < accWs.length),
      Option.getD_some] at this
    simp [this]
  rw [hzAcc, Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.IntModule.one_zsmul]

private theorem evalLinAcc_sub_one {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) {accWs : List (BitVec 64)} {nVars tv : Nat}
    {tc : BitVec 64} (htv : tv < nVars) (hlen : accWs.length = nVars)
    (hsub : (accWs.getD tv 0#64 - tc).toInt = (accWs.getD tv 0#64).toInt - tc.toInt) :
    evalLinAcc ctx ((accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt) nVars +
      tc.toInt • ctx.get tv =
      evalLinAcc ctx (accWs.map BitVec.toInt) nVars := by
  have hg : (accWs.map BitVec.toInt).getD tv 0 = (accWs.getD tv 0#64).toInt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : tv < accWs.length)]
  have hmap : (accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt =
      (accWs.map BitVec.toInt).set tv ((accWs.map BitVec.toInt).getD tv 0 + (-tc.toInt)) := by
    rw [List.map_set, hg, hsub]; rfl
  rw [hmap, sumRange_update_add ctx (accWs.map BitVec.toInt) tv (-tc.toInt) nVars htv
      (by simp [hlen]),
    Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.IntModule.neg_zsmul,
    Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero]

theorem wp_ternary_eq1_lfk {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x vT vF : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (body (if x = 1#64 then vT else vF, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => .cons body .nil)
        fun ⟨J, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var x, Arg.imm 1, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem (fun ⟨v, ⟨⟩⟩ => v = if x = 1#64 then vT else vF)
    (fun ⟨v, ⟨⟩⟩ hv => by subst hv; exact h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => simp [show x = 1#64 from by assumption]
    · tactic => simp [show x ≠ 1#64 from by assumption]

theorem wp_fwd_grp3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jo : Cont [i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64]] → Expr Val Cont [i64]}
    (h : ∀ J : Cont [i64, i64, i64], (∀ xs m', Jo xs m' → J xs m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64]])
        (fun _ => .cons (fun p => .jump Jo (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
          .nil)
        body) m :=
  wp_join_grp (fun xs m' => Jo xs m') (fun _ _ hJ => hJ) h

theorem wp_unwrap_not_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr nodeOff tid : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hsz32 : prob.nodes.size < 2 ^ 32)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff) (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ inner : BitVec 64,
      (inner ≠ 0xFFFFFFFF#64 → inner.toNat < prob.nodes.size ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat) ↔
            ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat inner.toNat)) →
      wp Γ Q X (k (inner, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var tid, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hUnwrap (probPtr, nodeOff, tid, ()) m _ X
      ⟨prob, probBytes, R, hm, hprob, hwf, hno, htid, fun inner hok => hk inner fun hne => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  obtain ⟨n, hn, hop, har, hinEq, ha0Lt⟩ := hok hne
  refine ⟨by omega, fun M ρ => ?_⟩
  have htU : (UInt32.ofNat tid.toNat).toNat = tid.toNat := u32_ofNat_toNat (by omega)
  have hiU : UInt32.ofNat inner.toNat = n.a0 :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hinEq])
  rw [hiU]
  exact evalBoolNode_not_iff hwf htyp M ρ (by rwa [htU]) hop har

abbrev LfkVmapOk (prob : SundanceProb) (vmapBytes : List UInt8) (nVars arithSort : Nat) :
    Prop :=
  ∀ v, 1 ≤ v → v < nVars →
    let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
    vt < prob.nodes.size ∧
    ∃ vn, prob.nodes[vt]? = some vn ∧
    ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧ ArithSortKindOk arithSort vsr.kind

abbrev LfkAccBounds (accWs : List (BitVec 64)) (nVars : Nat) : Prop :=
  ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
    (accWs.getD v 0#64).toInt < 0x10000000000000

abbrev MatchSumEq (prob : SundanceProb) (vmapBytes : List UInt8)
    (accWs : List (BitVec 64)) (ts : List Linarith.LinTerm)
    (nVars arithSort tight : Nat) (aBv bBv : BitVec 64) : Prop :=
  let vmap := vmapListFromBytes vmapBytes nVars
  ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
    let _ : RealField M.R := M.realField
    if arithSort = 0 then
      evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
        Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) ts =
      (if tight = 1 then (1 : Int) else 0) +
        evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
    else
      evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
        Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) ts =
      (if tight = 1 then (1 : M.R) else 0) +
        evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat

abbrev MatchAccEq (prob : SundanceProb) (vmapBytes : List UInt8)
    (accWs : List (BitVec 64)) (nVars arithSort tight : Nat) (aBv bBv : BitVec 64) : Prop :=
  let vmap := vmapListFromBytes vmapBytes nVars
  ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
    let _ : RealField M.R := M.realField
    if arithSort = 0 then
      evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars =
        (if tight = 1 then (1 : Int) else 0) +
          evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
    else
      evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars =
        (if tight = 1 then (1 : M.R) else 0) +
          evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat

abbrev MatchTightOk (h : Linarith.LinHyp) (isIntAtom : Bool) (relBv tightBv : BitVec 64) :
    Prop :=
  (tightBv = 0#64 ∨ (tightBv = 1#64 ∧ isIntAtom = true)) ∧
  ((h.kind = .le ∧ ((relBv.toNat = 1 ∧ tightBv.toNat = 1) ∨
      ((relBv.toNat = 0 ∨ relBv.toNat = 2) ∧ tightBv.toNat = 0))) ∨
   (h.kind = .lt ∧ relBv.toNat = 1 ∧ tightBv.toNat = 0) ∨
   (h.kind = .eq ∧ relBv.toNat = 2 ∧ tightBv.toNat = 0))

theorem wp_lin_accum_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcc : Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr rootTid scale vmapPtr nvAndSort scratchPtr : BitVec 64}
    {nVars arithSort : Nat} {accWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnvEq : nvAndSort.toNat % 2 ^ 32 = nVars) (hasEq : nvAndSort.toNat / 2 ^ 32 = arithSort)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097) (hasLe : arithSort ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (haccLen : accWs.length = nVars)
    (hrootLt : rootTid.toNat < prob.nodes.size)
    (hrootK : ∃ rn, prob.nodes[rootTid.toNat]? = some rn ∧
      ∃ rsr, prob.sorts[rn.sortId.toNat]? = some rsr ∧
        ArithSortKindOk arithSort rsr.kind)
    (hvmapOk : LfkVmapOk prob vmapBytes nVars arithSort)
    (haccB : LfkAccBounds accWs nVars)
    (hk : ∀ (rc : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' →
      (rc = 1#64 →
        LfkAccBounds accWs' nVars ∧
        let vmap := vmapListFromBytes vmapBytes nVars
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars =
              evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
              scale.toInt • evalIntNode prob M ρ rootTid.toNat
          else
            evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars =
              evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
              scale.toInt • evalRealNode prob M ρ rootTid.toNat) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lin_accum_expr"
      (Arg.var probPtr, Arg.var rootTid, Arg.var scale, Arg.var vmapPtr,
       Arg.var nvAndSort, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hAcc (probPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m _ X
      ⟨prob, probBytes, vmapBytes, accWs, R,
      by rw [hnvEq]; exact hm, hprob, hwf, htyp, by rw [hnvEq]; exact hnvPos,
      by rw [hnvEq]; exact hnvLe, by rw [hasEq]; exact hasLe,
      by rw [hnvEq]; exact hvmLen, by rw [hnvEq]; exact haccLen, hrootLt,
      by rw [hasEq]; exact hrootK, by rw [hnvEq, hasEq]; exact hvmapOk,
      by rw [hnvEq]; exact haccB, fun rc accWs' m' h01 hlen hm' hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [hnvEq] at hlen hm' hok
  rw [hasEq] at hok
  exact hk rc accWs' m' h01 hlen hm' hok

/-! ## 2. `sc_match_lfk_atom_wp` -/

@[expose] def MatchAtomRelOk (prob : SundanceProb) (atomTid : BitVec 64) (neg : Nat)
    (isIntAtom : Bool) (st : Tup Val [i64, i64, i64]) : Prop :=
  let (rel, a, b, ()) := st
  rel.toNat ≤ 2 ∧ a.toNat < prob.nodes.size ∧ b.toNat < prob.nodes.size ∧
  (∃ na, prob.nodes[a.toNat]? = some na ∧
    ∃ sra, prob.sorts[na.sortId.toNat]? = some sra ∧
      sra.kind = if isIntAtom then .int else .real) ∧
  (∃ nb, prob.nodes[b.toNat]? = some nb ∧
    ∃ srb, prob.sorts[nb.sortId.toNat]? = some srb ∧
      srb.kind = if isIntAtom then .int else .real) ∧
  ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
    let _ : RealField M.R := M.realField
    (if neg = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
     else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
    if isIntAtom then
      (rel.toNat = 0 ∧ evalIntNode prob M ρ a.toNat ≤ evalIntNode prob M ρ b.toNat) ∨
      (rel.toNat = 1 ∧ evalIntNode prob M ρ a.toNat < evalIntNode prob M ρ b.toNat) ∨
      (rel.toNat = 2 ∧ evalIntNode prob M ρ a.toNat = evalIntNode prob M ρ b.toNat)
    else
      (rel.toNat = 0 ∧ evalRealNode prob M ρ a.toNat ≤ evalRealNode prob M ρ b.toNat) ∨
      (rel.toNat = 1 ∧ evalRealNode prob M ρ a.toNat < evalRealNode prob M ρ b.toNat) ∨
      (rel.toNat = 2 ∧ evalRealNode prob M ρ a.toNat = evalRealNode prob M ρ b.toNat)

@[expose] def MatchZeroInv (probPtr vmapPtr hypPtr scratchPtr : BitVec 64)
    (probBytes vmapBytes hypBytes : List UInt8) (nVars : Nat) (R : Mem 64 → Prop)
    (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (v, ()) := st
  v.toNat ≤ nVars ∧
  ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
    (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml ∧
    ∀ i < v.toNat, accWs.getD i 0#64 = 0#64

private def MatchSubInv (prob : SundanceProb)
    (probPtr vmapPtr hypPtr scratchPtr aBv bBv : BitVec 64)
    (probBytes vmapBytes hypBytes : List UInt8) (h : Linarith.LinHyp)
    (nVars arithSort tight : Nat) (R : Mem 64 → Prop)
    (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (j, ()) := st
  j.toNat ≤ h.terms.length ∧
  ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
    (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml ∧
    LfkAccBounds accWs nVars ∧
    MatchSumEq prob vmapBytes accWs (h.terms.take j.toNat) nVars arithSort tight aBv bBv

theorem wp_match_lfk_atom_check_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr vmapPtr hypPtr scratchPtr nvBv aBv bBv : BitVec 64}
    {nVars arithSort tight : Nat} {h : Linarith.LinHyp}
    {accWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnvLe : nVars ≤ 4097) (hnvEq : nvBv.toNat = nVars) (haccLen : accWs.length = nVars)
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml)
    (hsum : MatchSumEq prob vmapBytes accWs h.terms nVars arithSort tight aBv bBv)
    (hret0 : Q (0#64, ()) ml)
    (hret1 : (∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let _ : RealField M.R := M.realField
        let vmap := vmapListFromBytes vmapBytes nVars
        if arithSort = 0 then
          Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) h.terms =
            (if tight = 1 then (1 : Int) else 0) +
              evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
        else
          Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) h.terms =
            (if tight = 1 then (1 : M.R) else 0) +
              evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat) →
      Q (1#64, ()) ml) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jv, ⟨⟩⟩ => .cons (fun ⟨v, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var v, Arg.var nvBv, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.mul i64) (Arg.var v, Arg.imm 8, ())) fun ⟨o, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o, ())) fun ⟨p, ⟨⟩⟩ =>
                    .load i64 (Arg.var p) fun val =>
                      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var val, Arg.imm 0, ()))
                        fun ⟨nz, ⟨⟩⟩ =>
                          .jnz (Arg.var nz) (.ret (Arg.imm 0, ()))
                            (.let_ (Op.mk (.add i64) (Arg.var v, Arg.imm 1, ())) fun ⟨v', ⟨⟩⟩ =>
                              .jump Jv (Arg.var v', ())))
                (.ret (Arg.imm 1, ()))) .nil)
        fun ⟨Jv, ⟨⟩⟩ => .jump Jv (Arg.imm 0, ())) ml := by
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) m' => m' = ml ∧ v.toNat ≤ nVars ∧ ∀ i < v.toNat, accWs.getD i 0#64 = 0#64)
    (fun (v, ()) _ => nVars - v.toNat) ?_ ?_
  · rintro Jv hJv; simp only [wp]
    exact hJv (0#64, ()) ml ⟨rfl, Nat.zero_le _, fun _ h => by change _ < 0 at h; omega⟩
  · rintro Jv ⟨v, ⟨⟩⟩ ml2 ⟨rfl, hvLe, hvZ⟩ ihV
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
    · dsimp only at hvLt
      have hvLt' : v.toNat < nVars := by omega
      have hmA : (array (t := i64) scratchPtr accWs ⋆
          (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
            region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R)) ml2 := by
        framecalc using hm
      clear hm
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact hret0
        · tactic =>
            have hvn : (v + 1#64).toNat = v.toNat + 1 := bv64_toNat_add_one (by omega)
            change nVars - (v + 1#64).toNat < nVars - v.toNat; omega
        · tactic =>
            have hvn : (v + 1#64).toNat = v.toNat + 1 := bv64_toNat_add_one (by omega)
            have hvIdx : (v * 8#64).toNat / 8 = v.toNat := by
              rw [bv64_mul8_toNat_fast (by omega)]; omega
            have hv0 : accWs.getD v.toNat 0#64 = 0#64 := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : v.toNat < accWs.length), Option.getD_some]
              have hEq : accWs[(v * 8#64).toNat / 8]'(by omega) = 0#64 := by assumption
              simpa only [hvIdx] using hEq
            refine ⟨rfl, by change (v + 1#64).toNat ≤ nVars; omega, fun i hi => ?_⟩
            have hi' : i < v.toNat + 1 := by
              change i < (v + 1#64).toNat at hi; omega
            by_cases hvi : i = v.toNat
            · subst hvi; exact hv0
            · exact hvZ i (by omega)
    · dsimp only at hvGe
      simp only [wp]
      refine hret1 fun M ρ => ?_
      have hs := hsum M ρ
      have hzero : ∀ i < nVars, (accWs.map BitVec.toInt).getD i 0 = 0 := by
        intro i hi
        have hi0 := hvZ i (by omega)
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < accWs.length), Option.getD_some] at hi0
        simp [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : i < accWs.length), hi0]
      dsimp only at hs ⊢
      by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hs ⊢
      · rw [evalLinAcc_zero _ _ _ hzero, Lean.Grind.AddCommMonoid.zero_add] at hs; exact hs
      · letI : RealField M.R := M.realField
        rw [evalLinAcc_zero _ _ _ hzero, Lean.Grind.AddCommMonoid.zero_add] at hs; exact hs

theorem wp_match_lfk_atom_sub_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr vmapPtr hypPtr scratchPtr nvBv ntBv aBv bBv : BitVec 64}
    {nVars arithSort tight : Nat} {h : Linarith.LinHyp}
    {accWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnvLe : nVars ≤ 4097) (hnvEq : nvBv.toNat = nVars) (haccLen : accWs.length = nVars)
    (hhLen : hypBytes.length = 8 * (1 + 2 * h.terms.length))
    (hhLen60 : hypBytes.length < 2 ^ 60)
    (hntEq : ntBv.toNat = h.terms.length)
    (hntLt : h.terms.length < 2 ^ 24)
    (hterms : h.terms = (List.range h.terms.length).map fun j =>
      { var := (rd64Bs hypBytes (8 * (1 + 2 * j))).toNat
        coeff := (rd64Bs hypBytes (8 * (2 + 2 * j))).toBitVec.toInt })
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml)
    (haccB : LfkAccBounds accWs nVars)
    (hsum0 : MatchAccEq prob vmapBytes accWs nVars arithSort tight aBv bBv)
    (hret0_any : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' → Q (0#64, ()) m')
    {afterSub : Expr Val Cont [i64]}
    (hAfter : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' →
      MatchSumEq prob vmapBytes accWs' h.terms nVars arithSort tight aBv bBv →
      wp Γ Q X afterSub m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jj, ⟨⟩⟩ => .cons (fun ⟨j, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var j, Arg.var ntBv, ()))
            fun ⟨cj, ⟨⟩⟩ =>
              .jnz (Arg.var cj)
                (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var j, ())) fun ⟨j2, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var j2, ())) fun ⟨j21, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.var j21, Arg.imm 8, ())) fun ⟨o1, ⟨⟩⟩ =>
                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
                    (Arg.var hypPtr, Arg.var o1, ()) fun ⟨tv, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var j, ())) fun ⟨j2', ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.imm 2, Arg.var j2', ())) fun ⟨j22, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.var j22, Arg.imm 8, ())) fun ⟨o2, ⟨⟩⟩ =>
                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
                    (Arg.var hypPtr, Arg.var o2, ()) fun ⟨tc, ⟨⟩⟩ =>
                  .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var tv, Arg.var nvBv, ()))
                    fun ⟨ctv, ⟨⟩⟩ =>
                  .jnz (Arg.var ctv) (.ret (Arg.imm 0, ()))
                    (.let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun ⟨nb, ⟨⟩⟩ =>
                     .let_ (Op.mk (.cmp .sle i64 .bool (by decide)) (Arg.var tc, Arg.var nb, ()))
                       fun ⟨cl1, ⟨⟩⟩ =>
                     .jnz (Arg.var cl1) (.ret (Arg.imm 0, ()))
                       (.let_ (Op.mk (.cmp .sge i64 .bool (by decide))
                           (Arg.var tc, Arg.imm 4503599627370496, ())) fun ⟨cg1, ⟨⟩⟩ =>
                        .jnz (Arg.var cg1) (.ret (Arg.imm 0, ()))
                          (.let_ (Op.mk (.mul i64) (Arg.var tv, Arg.imm 8, ())) fun ⟨to1, ⟨⟩⟩ =>
                           .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var to1, ()))
                             fun ⟨tp1, ⟨⟩⟩ =>
                           .load i64 (Arg.var tp1) fun av =>
                           .let_ (Op.mk (.sub i64) (Arg.var av, Arg.var tc, ())) fun ⟨nv, ⟨⟩⟩ =>
                           .let_ (Op.mk (.neg i64) (Arg.imm 4503599627370496, ())) fun ⟨nb2, ⟨⟩⟩ =>
                           .let_ (Op.mk (.cmp .sle i64 .bool (by decide))
                               (Arg.var nv, Arg.var nb2, ())) fun ⟨cl2, ⟨⟩⟩ =>
                           .jnz (Arg.var cl2) (.ret (Arg.imm 0, ()))
                             (.let_ (Op.mk (.cmp .sge i64 .bool (by decide))
                                 (Arg.var nv, Arg.imm 4503599627370496, ())) fun ⟨cg2, ⟨⟩⟩ =>
                              .jnz (Arg.var cg2) (.ret (Arg.imm 0, ()))
                                (.let_ (Op.mk (.mul i64) (Arg.var tv, Arg.imm 8, ()))
                                   fun ⟨to2, ⟨⟩⟩ =>
                                 .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var to2, ()))
                                   fun ⟨tp2, ⟨⟩⟩ =>
                                 .store (t := i64) (Arg.var nv) (Arg.var tp2)
                                   (.let_ (Op.mk (.add i64) (Arg.var j, Arg.imm 1, ()))
                                      fun ⟨j', ⟨⟩⟩ =>
                                    .jump Jj (Arg.var j', ()))))))))
                afterSub) .nil)
        fun ⟨Jj, ⟨⟩⟩ => .jump Jj (Arg.imm 0, ())) ml := by
  refine wp_loop_inv (ts := [i64])
    (MatchSubInv prob probPtr vmapPtr hypPtr scratchPtr aBv bBv
      probBytes vmapBytes hypBytes h nVars arithSort tight R)
    (fun (j, ()) _ => h.terms.length - j.toNat) ?_ ?_
  · rintro Jj hJj; simp only [wp]
    refine hJj (0#64, ()) ml ⟨Nat.zero_le _, accWs, haccLen, hm, haccB, fun M ρ => ?_⟩
    have h0 := hsum0 M ρ; dsimp only at h0 ⊢
    by_cases has0 : arithSort = 0 <;>
      simp only [has0, ↓reduceIte, show (0#64).toNat = 0 from rfl, List.take_zero,
        Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero] at h0 ⊢ <;> exact h0
  · rintro Jj ⟨j, ⟨⟩⟩ mlJ ⟨hjLe, accJ, haccJLen, hmJ, haccJB, hsumJ⟩ ihJ
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
    · dsimp only at hjLt
      have hjLt' : j.toNat < h.terms.length := by omega
      have hhbEx : ∃ Rh, (bytes hypPtr hypBytes ⋆ Rh) mlJ := ⟨_, by framecalc using hmJ⟩
      obtain ⟨Rh, hhbMem⟩ := hhbEx
      have ho1 : ((1#64 + 2#64 * j) * 8#64).toNat = 8 * (1 + 2 * j.toNat) := by bv_omega
      have ho2 : ((2#64 + 2#64 * j) * 8#64).toNat = 8 * (2 + 2 * j.toNat) := by bv_omega
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_rd64_at hRd64 hhbMem hhLen60
            (by change ((1#64 + 2#64 * j) * 8#64).toNat + 8 ≤ _; rw [ho1]; omega) ?_
        fsteps_nogrp
        ftactic =>
          refine wp_rd64_at hRd64 hhbMem hhLen60
            (by change ((2#64 + 2#64 * j) * 8#64).toNat + 8 ≤ _; rw [ho2]; omega) ?_
          dsimp only
          have htvR := rd64Bv64_eq_rd64Bs_of_off hypBytes ((1#64 + 2#64 * j) * 8#64)
            (8 * (1 + 2 * j.toNat)) ho1
          have htcR := rd64Bv64_eq_rd64Bs_of_off hypBytes ((2#64 + 2#64 * j) * 8#64)
            (8 * (2 + 2 * j.toNat)) ho2
          generalize hgtv : rd64Bv64 hypBytes ((1#64 + 2#64 * j) * 8#64).toNat = tvBv
          generalize hgtc : rd64Bv64 hypBytes ((2#64 + 2#64 * j) * 8#64).toNat = tcBv
          rw [hgtv] at htvR; rw [hgtc] at htcR; clear hgtv hgtc
          have hret0J := hret0_any accJ mlJ haccJLen hmJ
          clear hhbMem Rh
          refine wp_let_cmp_uge_ret0 hret0J fun htvLt' => ?_
          have htvLt : tvBv.toNat < nVars := by omega
        fsteps_nogrp
        all_goals ftactic => try exact hret0J
        · tactic =>
            have hjn : (j + 1#64).toNat = j.toNat + 1 := bv64_toNat_add_one (by omega)
            change h.terms.length - (j + 1#64).toNat < h.terms.length - j.toNat; omega
        · tactic =>
            rename_i pk hpkEq hpkLen hm1
            have htcSle : BitVec.sle tcBv (-4503599627370496#64) = false := by assumption
            have htcSge : BitVec.sle 4503599627370496#64 tcBv = false := by assumption
            have htvIdx : (tvBv * 8#64).toNat / 8 = tvBv.toNat := by
              rw [bv64_mul8_toNat_fast (by omega)]; omega
            have hnvSle : BitVec.sle (accJ[(tvBv * 8#64).toNat / 8]'(by omega) - tcBv)
                (-4503599627370496#64) = false := by assumption
            have hnvSge : BitVec.sle 4503599627370496#64
                (accJ[(tvBv * 8#64).toNat / 8]'(by omega) - tcBv) = false := by assumption
            have htcLo := bv64_toInt_gt_neg52 htcSle
            have htcHi := bv64_toInt_lt_pos52 htcSge
            have hnvLo := bv64_toInt_gt_neg52 hnvSle
            have hnvHi := bv64_toInt_lt_pos52 hnvSge
            have hpkF : pk = accJ.set tvBv.toNat (accJ.getD tvBv.toNat 0#64 - tcBv) := by
              rw [hpkEq]; simp only [htvIdx, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : tvBv.toNat < accJ.length), Option.getD_some]
            have hjn : (j + 1#64).toNat = j.toNat + 1 := bv64_toNat_add_one (by omega)
            have havB := haccJB tvBv.toNat htvLt
            have hsubEq : (accJ.getD tvBv.toNat 0#64 - tcBv).toInt =
                (accJ.getD tvBv.toNat 0#64).toInt - tcBv.toInt :=
              bv64_sub_toInt_exact (by omega) (by omega)
            have hnvEq' : (accJ.getD tvBv.toNat 0#64 - tcBv).toInt =
                (accJ[(tvBv * 8#64).toNat / 8]'(by omega) - tcBv).toInt := by
              simp only [htvIdx, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : tvBv.toNat < accJ.length), Option.getD_some]
            refine ⟨by change (j + 1#64).toNat ≤ _; omega, pk, by rw [hpkLen, haccJLen],
              by framecalc using hm1, ?_, ?_⟩
            · intro v hv; rw [hpkF]
              by_cases hve : v = tvBv.toNat
              · subst hve
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_set_self (by omega : tvBv.toNat < accJ.length),
                  Option.getD_some, hnvEq']
                exact ⟨hnvLo, hnvHi⟩
              · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hve),
                  ← List.getD_eq_getElem?_getD]
                exact haccJB v hv
            · intro M ρ
              let vmap := vmapListFromBytes vmapBytes nVars
              have htk : h.terms.take (j.toNat + 1) =
                  h.terms.take j.toNat ++ [{ var := tvBv.toNat, coeff := tcBv.toInt }] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hjLt']
                simp only [Option.toList_some]; congr 1; congr 1
                have hti : h.terms[j.toNat]'hjLt' =
                    { var := (rd64Bs hypBytes (8 * (1 + 2 * j.toNat))).toNat
                      coeff := (rd64Bs hypBytes (8 * (2 + 2 * j.toNat))).toBitVec.toInt } := by
                  have hge : h.terms[j.toNat]? = some
                      { var := (rd64Bs hypBytes (8 * (1 + 2 * j.toNat))).toNat
                        coeff := (rd64Bs hypBytes (8 * (2 + 2 * j.toNat))).toBitVec.toInt } := by
                    rw [hterms, List.getElem?_map, List.getElem?_range hjLt']; rfl
                  rw [List.getElem?_eq_getElem hjLt', Option.some.injEq] at hge; exact hge
                rw [hti]; congr 1
                · rw [htvR]; rfl
                · rw [htcR]
              have hsj := hsumJ M ρ
              change if arithSort = 0 then
                  evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (pk.map BitVec.toInt) nVars +
                    Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars)
                      (h.terms.take (j + 1#64).toNat) = _
                else
                  evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (pk.map BitVec.toInt) nVars +
                    Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars)
                      (h.terms.take (j + 1#64).toNat) = _
              rw [hjn, htk, hpkF]
              dsimp only at hsj ⊢
              by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hsj ⊢ <;> (
                try letI : RealField M.R := M.realField
                rw [denoteTerms_append_single, ← Lean.Grind.AddCommMonoid.add_assoc,
                  Lean.Grind.AddCommMonoid.add_comm
                    (evalLinAcc _ _ nVars) (Linarith.denoteTerms _ _),
                  Lean.Grind.AddCommMonoid.add_assoc,
                  evalLinAcc_sub_one _ htvLt haccJLen hsubEq, Lean.Grind.AddCommMonoid.add_comm]
                exact hsj)
    · dsimp only at hjGe
      have hjEq : j.toNat = h.terms.length := by omega
      rw [hjEq, List.take_length] at hsumJ
      exact hAfter accJ mlJ haccJLen hmJ hsumJ


theorem cmp_branch_rel_ok {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {atomTid lhsBv rhsBv : BitVec 64} {n c0 : NodeRec} {sk0 : SortRec}
    {neg : Nat} {isIntAtom : Bool}
    (hsz : prob.nodes.size < 2 ^ 32)
    (htid : atomTid.toNat < prob.nodes.size) (hn : prob.nodes[atomTid.toNat]? = some n)
    (har : n.ar = .inline2) (hlhs : lhsBv.toNat = n.a0.toNat) (hrhs : rhsBv.toNat = n.a1.toNat)
    (hc0 : prob.nodes[n.a0.toNat]? = some c0) (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk0Eq : sk0.kind = if isIntAtom then .int else .real) :
    ((if isIntAtom then n.op = NodeOp.intLe.toUInt16 else n.op = NodeOp.realLe.toUInt16) →
      (neg = 0 → MatchAtomRelOk prob atomTid neg isIntAtom (0#64, lhsBv, rhsBv, ())) ∧
      (neg ≠ 0 → MatchAtomRelOk prob atomTid neg isIntAtom (1#64, rhsBv, lhsBv, ()))) ∧
    ((if isIntAtom then n.op = NodeOp.intLt.toUInt16 else n.op = NodeOp.realLt.toUInt16) →
      (neg = 0 → MatchAtomRelOk prob atomTid neg isIntAtom (1#64, lhsBv, rhsBv, ())) ∧
      (neg ≠ 0 → MatchAtomRelOk prob atomTid neg isIntAtom (0#64, rhsBv, lhsBv, ()))) ∧
    ((if isIntAtom then n.op = NodeOp.intGe.toUInt16 else n.op = NodeOp.realGe.toUInt16) →
      (neg = 0 → MatchAtomRelOk prob atomTid neg isIntAtom (0#64, rhsBv, lhsBv, ())) ∧
      (neg ≠ 0 → MatchAtomRelOk prob atomTid neg isIntAtom (1#64, lhsBv, rhsBv, ()))) ∧
    ((if isIntAtom then n.op = NodeOp.intGt.toUInt16 else n.op = NodeOp.realGt.toUInt16) →
      (neg = 0 → MatchAtomRelOk prob atomTid neg isIntAtom (1#64, rhsBv, lhsBv, ())) ∧
      (neg ≠ 0 → MatchAtomRelOk prob atomTid neg isIntAtom (0#64, lhsBv, rhsBv, ()))) ∧
    (n.op = NodeOp.eq.toUInt16 → neg = 0 →
      MatchAtomRelOk prob atomTid neg isIntAtom (2#64, lhsBv, rhsBv, ())) := by
  have hatU : (UInt32.ofNat atomTid.toNat).toNat = atomTid.toNat :=
    u32_ofNat_toNat (by omega)
  have hnU : prob.nodes[(UInt32.ofNat atomTid.toNat).toNat]? = some n := by rwa [hatU]
  have mkKids : ∀
      (hop : (isIntAtom = true ∧
        (n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intLt.toUInt16 ∨
         n.op = NodeOp.intGe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16 ∨
         n.op = NodeOp.eq.toUInt16)) ∨
      (isIntAtom = false ∧
        (n.op = NodeOp.realLe.toUInt16 ∨ n.op = NodeOp.realLt.toUInt16 ∨
         n.op = NodeOp.realGe.toUInt16 ∨ n.op = NodeOp.realGt.toUInt16 ∨
         n.op = NodeOp.eq.toUInt16))),
      lhsBv.toNat < prob.nodes.size ∧ rhsBv.toNat < prob.nodes.size ∧
      (∃ na, prob.nodes[lhsBv.toNat]? = some na ∧
        ∃ sra, prob.sorts[na.sortId.toNat]? = some sra ∧
          sra.kind = if isIntAtom then .int else .real) ∧
      (∃ nb, prob.nodes[rhsBv.toNat]? = some nb ∧
        ∃ srb, prob.sorts[nb.sortId.toNat]? = some srb ∧
          srb.kind = if isIntAtom then .int else .real) := by
    intro hop
    obtain ⟨hl, hr, c1, hc1, sk1, hsk1, hsk1Eq⟩ :=
      probTyped_cmp_rhs hwf htyp htid hn har hc0 hsk0 hsk0Eq hop
    exact ⟨by omega, by omega, ⟨c0, by rw [hlhs]; exact hc0, sk0, hsk0, hsk0Eq⟩,
      ⟨c1, by rw [hrhs]; exact hc1, sk1, hsk1, hsk1Eq⟩⟩
  have mkOrd : ∀ (isStrict swap : Bool)
      (hI : isIntAtom = true → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat) ↔
          let x := evalIntNode prob M ρ (if swap then n.a1 else n.a0).toNat
          let y := evalIntNode prob M ρ (if swap then n.a0 else n.a1).toNat
          if isStrict then x < y else x ≤ y)
      (hR : isIntAtom = false → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let _ : RealField M.R := M.realField
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat) ↔
          let x := evalRealNode prob M ρ (if swap then n.a1 else n.a0).toNat
          let y := evalRealNode prob M ρ (if swap then n.a0 else n.a1).toNat
          if isStrict then x < y else x ≤ y)
      (hK : lhsBv.toNat < prob.nodes.size ∧ rhsBv.toNat < prob.nodes.size ∧
        (∃ na, prob.nodes[lhsBv.toNat]? = some na ∧
          ∃ sra, prob.sorts[na.sortId.toNat]? = some sra ∧
            sra.kind = if isIntAtom then .int else .real) ∧
        (∃ nb, prob.nodes[rhsBv.toNat]? = some nb ∧
          ∃ srb, prob.sorts[nb.sortId.toNat]? = some srb ∧
            srb.kind = if isIntAtom then .int else .real)),
      (neg = 0 → MatchAtomRelOk prob atomTid neg isIntAtom
        (if isStrict then 1#64 else 0#64, if swap then rhsBv else lhsBv,
          if swap then lhsBv else rhsBv, ())) ∧
      (neg ≠ 0 → MatchAtomRelOk prob atomTid neg isIntAtom
        (if isStrict then 0#64 else 1#64, if swap then lhsBv else rhsBv,
          if swap then rhsBv else lhsBv, ())) := by
    intro isStrict swap hI hR hK
    constructor
    · intro hneg0
      refine ⟨by cases isStrict <;> decide,
        by cases swap <;> (first | exact hK.1 | exact hK.2.1),
        by cases swap <;> (first | exact hK.2.1 | exact hK.1),
        by cases swap <;> (first | exact hK.2.2.1 | exact hK.2.2.2),
        by cases swap <;> (first | exact hK.2.2.2 | exact hK.2.2.1), fun M ρ hA => ?_⟩
      simp only [hneg0, ↓reduceIte] at hA
      cases hi : isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · letI : RealField M.R := M.realField; have h := (hR hi M ρ).mp hA
        cases isStrict <;> cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩)
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩)
      · have h := (hI hi M ρ).mp hA
        cases isStrict <;> cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩)
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact h⟩)
    · intro hneg1
      refine ⟨by cases isStrict <;> decide,
        by cases swap <;> (first | exact hK.2.1 | exact hK.1),
        by cases swap <;> (first | exact hK.1 | exact hK.2.1),
        by cases swap <;> (first | exact hK.2.2.2 | exact hK.2.2.1),
        by cases swap <;> (first | exact hK.2.2.1 | exact hK.2.2.2), fun M ρ hA => ?_⟩
      simp only [hneg1, ↓reduceIte] at hA
      cases hi : isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · letI : RealField M.R := M.realField; have h := fun x => hA ((hR hi M ρ).mpr x)
        cases isStrict <;> cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_le.mp h⟩)
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_le.mp h⟩)
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_lt.mp h⟩
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_lt.mp h⟩
      · have h := fun x => hA ((hI hi M ρ).mpr x)
        cases isStrict <;> cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Int.not_le.mp h⟩)
        · exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Int.not_le.mp h⟩)
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Int.not_lt.mp h⟩
        · exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Int.not_lt.mp h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    exact mkOrd false false
      (fun hi M ρ => (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).1 (by simp [hi] at hop; exact hop))
      (fun hi M ρ => (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).1 (by simp [hi] at hop; exact hop))
      (mkKids (by cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
                  · exact Or.inr ⟨rfl, Or.inl hop⟩
                  · exact Or.inl ⟨rfl, Or.inl hop⟩))
  · intro hop
    exact mkOrd true false
      (fun hi M ρ => (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.1 (by simp [hi] at hop; exact hop))
      (fun hi M ρ => (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.1 (by simp [hi] at hop; exact hop))
      (mkKids (by cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
                  · exact Or.inr ⟨rfl, Or.inr (Or.inl hop)⟩
                  · exact Or.inl ⟨rfl, Or.inr (Or.inl hop)⟩))
  · intro hop
    exact mkOrd false true
      (fun hi M ρ => (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.2.1 (by simp [hi] at hop; exact hop))
      (fun hi M ρ => (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.2.1 (by simp [hi] at hop; exact hop))
      (mkKids (by cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
                  · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl hop))⟩
                  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hop))⟩))
  · intro hop
    exact mkOrd true true
      (fun hi M ρ => (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.2.2.1 (by simp [hi] at hop; exact hop))
      (fun hi M ρ => (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0
        (by simp [hi] at hsk0Eq; exact hsk0Eq)).2.2.2.1 (by simp [hi] at hop; exact hop))
      (mkKids (by cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
                  · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hop)))⟩
                  · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hop)))⟩))
  · intro hop hneg0
    have hK := mkKids (by
      cases isIntAtom
      · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hop)))⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hop)))⟩)
    refine ⟨by decide, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, fun M ρ hA => ?_⟩
    simp only [hneg0, ↓reduceIte] at hA
    cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsk0Eq ⊢
    · letI : RealField M.R := M.realField
      have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.2 hop
      exact Or.inr (Or.inr ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)
    · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.2 hop
      exact Or.inr (Or.inr ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)

theorem op_eq_of_ternary_lfk {isIntBv opBv : BitVec 64} {isIntAtom : Bool}
    {nd : NodeRec} {opI opR : NodeOp}
    (hiiEq : isIntBv = 1#64 ↔ isIntAtom = true) (hopE : opBv.toNat = nd.op.toNat)
    (hEq : opBv = if isIntBv = 1#64 then BitVec.ofNat 64 opI.toUInt16.toNat
                  else BitVec.ofNat 64 opR.toUInt16.toNat) :
    if isIntAtom then nd.op = opI.toUInt16 else nd.op = opR.toUInt16 := by
  cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hne : isIntBv ≠ 1#64 := fun h => Bool.false_ne_true (hiiEq.mp h)
    simp only [hne, ↓reduceIte] at hEq
    exact u16_eq_of_toNat (by
      rw [← hopE, hEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans opR.toUInt16.toBitVec.isLt (by decide)))
  · have h1 : isIntBv = 1#64 := hiiEq.mpr rfl
    simp only [h1, ↓reduceIte] at hEq
    exact u16_eq_of_toNat (by
      rw [← hopE, hEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans opI.toUInt16.toBitVec.isLt (by decide)))

theorem wp_cmp_neg_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {negBv rT aT bT rF aF bF : BitVec 64} {J : Cont [i64, i64, i64]}
    (hT : negBv = 0#64 → J (rT, aT, bT, ()) m)
    (hF : negBv ≠ 0#64 → J (rF, aF, bF, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var negBv, Arg.imm 0, ()))
      fun ⟨c, ⟨⟩⟩ =>
        .jnz (Arg.var c)
          (.jump J (Arg.imm rT, Arg.var aT, Arg.var bT, ()))
          (.jump J (Arg.imm rF, Arg.var aF, Arg.var bF, ()))) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

theorem lfk_match_atom_finish {prob : SundanceProb} {vmapBytes : List UInt8}
    {h : Linarith.LinHyp} {atomTid atBv relBv aBv bBv tightBv : BitVec 64}
    {nVars arithSort neg0 neg' : Nat} {isIntAtom : Bool}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (has0_int : arithSort = 0 → isIntAtom = true)
    (hRelOk : MatchAtomRelOk prob atBv neg' isIntAtom (relBv, aBv, bBv, ()))
    (htight01 : tightBv = 0#64 ∨ (tightBv = 1#64 ∧ isIntAtom = true))
    (htightOk : MatchTightOk h isIntAtom relBv tightBv)
    (hnegImpl : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      (if neg0 = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
       else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
      (if neg' = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atBv.toNat)
       else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atBv.toNat)))
    (hdenAll : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      let vmap := vmapListFromBytes vmapBytes nVars
      if arithSort = 0 then
        Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) h.terms =
          (if tightBv.toNat = 1 then (1 : Int) else 0) +
            evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
      else
        Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) h.terms =
          (if tightBv.toNat = 1 then (1 : M.R) else 0) +
            evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    (hAtom : if neg0 = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
      else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) :
    let _ : RealField M.R := M.realField
    let vmap := vmapListFromBytes vmapBytes nVars
    if arithSort = 0 then Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars) h
    else Linarith.LinHyp.holds (mkLfkRealCtx prob M ρ vmap nVars) h := by
  have hrel := hRelOk.2.2.2.2.2 M ρ (hnegImpl M ρ hAtom)
  have hden := hdenAll M ρ
  have hη : (⟨h.kind, h.terms⟩ : Linarith.LinHyp) = h := by cases h; rfl
  dsimp only at hrel hden ⊢
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hden ⊢
  · have hi := has0_int has0; simp only [hi, ↓reduceIte] at hrel
    rw [← hη]; exact lfk_atom_holds_of_acc_zero_int hrel htightOk.2 hden
  · letI : RealField M.R := M.realField
    cases hi : isIntAtom <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at hrel
    · have ht0 : tightBv.toNat = 0 := by
        rcases htight01 with rfl | ⟨_, ht⟩; · rfl
        · rw [hi] at ht; cases ht
      simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
        Lean.Grind.AddCommMonoid.zero_add] at hden
      have hmatchR : (h.kind = .le ∧ (relBv.toNat = 0 ∨ relBv.toNat = 2)) ∨
          (h.kind = .lt ∧ relBv.toNat = 1) ∨ (h.kind = .eq ∧ relBv.toNat = 2) := by
        rcases htightOk.2 with ⟨hk, ⟨_, ht1⟩ | ⟨hr02, _⟩⟩ | ⟨hk, hr1, _⟩ | ⟨hk, hr2, _⟩
        · omega
        · exact Or.inl ⟨hk, hr02⟩
        · exact Or.inr (Or.inl ⟨hk, hr1⟩)
        · exact Or.inr (Or.inr ⟨hk, hr2⟩)
      rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrel hmatchR hden
    · obtain ⟨na, hna, sra, hsra, hka⟩ := hRelOk.2.2.2.1
      obtain ⟨nb, hnb, srb, hsrb, hkb⟩ := hRelOk.2.2.2.2.1
      simp only [hi, ↓reduceIte] at hka hkb
      have hea := evalRealNode_of_typed_int hwf htyp M ρ hna hsra hka
      have heb := evalRealNode_of_typed_int hwf htyp M ρ hnb hsrb hkb
      have hrelR_all :
          (relBv.toNat = 0 ∧ evalRealNode prob M ρ aBv.toNat ≤ evalRealNode prob M ρ bBv.toNat) ∨
          (relBv.toNat = 1 ∧ evalRealNode prob M ρ aBv.toNat < evalRealNode prob M ρ bBv.toNat) ∨
          (relBv.toNat = 2 ∧
            evalRealNode prob M ρ aBv.toNat = evalRealNode prob M ρ bBv.toNat) := by
        rw [hea, heb]
        rcases hrel with ⟨h0, hle⟩ | ⟨h1, hlt⟩ | ⟨h2, heq⟩
        · exact Or.inl ⟨h0, RealField.ofInt_le_iff.mpr hle⟩
        · exact Or.inr (Or.inl ⟨h1, Std.not_le.mp fun hle => by
            have := RealField.ofInt_le_iff.mp hle; omega⟩)
        · exact Or.inr (Or.inr ⟨h2, congrArg RealField.ofInt heq⟩)
      rcases htightOk.2 with ⟨hk, ⟨hr1, ht1⟩ | ⟨hr02, ht0⟩⟩ | ⟨hk, hr1, ht0⟩ | ⟨hk, hr2, ht0⟩
      · have hltZ : evalIntNode prob M ρ aBv.toNat < evalIntNode prob M ρ bBv.toNat := by
          rcases hrel with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩ <;> first | exact hlt | omega
        simp only [ht1, ↓reduceIte, hea, heb] at hden
        rw [← hη, hk]; exact lfk_atom_holds_of_acc_zero_real_tight hltZ hden
      · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
          Lean.Grind.AddCommMonoid.zero_add] at hden
        rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inl ⟨hk, hr02⟩) hden
      · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
          Lean.Grind.AddCommMonoid.zero_add] at hden
        rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inr (Or.inl ⟨hk, hr1⟩)) hden
      · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
          Lean.Grind.AddCommMonoid.zero_add] at hden
        rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inr (Or.inr ⟨hk, hr2⟩)) hden

theorem lfk_match_unwrap_ok {prob : SundanceProb} {atomTid negAndSort inner : BitVec 64}
    (hinnerOk : inner ≠ 0xFFFFFFFF#64 → inner.toNat < prob.nodes.size ∧
      ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat) ↔
          ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat inner.toNat))
    (hne : inner ≠ 0xFFFFFFFF#64) :
    inner.toNat < prob.nodes.size ∧ (1#64 - (negAndSort &&& 1#64)).toNat ≤ 1 ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      (if negAndSort.toNat % 2 = 0 then
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
       else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
      (if (1#64 - (negAndSort &&& 1#64)).toNat = 0 then
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat inner.toNat)
       else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat inner.toNat)) := by
  obtain ⟨hiLt, hiIff⟩ := hinnerOk hne
  have hnegB := bv64_and1_toNat negAndSort
  have hsub : (1#64 - (negAndSort &&& 1#64)).toNat = 1 - negAndSort.toNat % 2 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - (negAndSort &&& 1#64).toNat + 1) % 2 ^ 64 = _; omega
  refine ⟨hiLt, by omega, fun M ρ hA => ?_⟩
  have hi := hiIff M ρ; rw [hsub]
  by_cases hn0 : negAndSort.toNat % 2 = 0 <;> simp only [hn0, ↓reduceIte] at hA ⊢
  · intro hIn; exact hi.mp hA hIn
  · have hn1 : negAndSort.toNat % 2 = 1 := by omega
    simp only [hn1, Nat.sub_self, ↓reduceIte]
    exact Classical.byContradiction fun hni => hA (hi.mpr hni)


end

end LeanQbe.T.Examples.Sundance.Proofs.Check
