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
# FrameCalc WP Proofs: LFK Atom Matcher & Hypothesis Justifier (`HelpersSubLfk2a`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_match_lfk_atom`
- `sc_justify_lfk_hyp`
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

/-! ## 1. Pure Helpers for `sc_match_lfk_atom` & `sc_justify_lfk_hyp` -/

theorem region_carve_acc_and_stk {p : BitVec 64} {nVars : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvLe : nVars ≤ 4097)
    (hm : (region p (8 * nVars + 1024) ⋆ R) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
      (array (t := i64) p accWs ⋆
        region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m := by
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := nVars)
    (by omega) (by omega) hm
  have hlen' : 8 * nVars + 1024 - 8 * nVars = 1024 := by omega
  rw [hlen'] at hm1
  exact ⟨accWs, hlen, by framecalc using hm1⟩

theorem acc_and_stk_to_region {p : BitVec 64} {nVars : Nat} {accWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnvLe : nVars ≤ 4097) (haccLen : accWs.length = nVars)
    (hm : (array (t := i64) p accWs ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m) :
    (region p (8 * nVars + 1024) ⋆ R) m := by
  have hmA : (array64 p accWs ⋆ (region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R)) m := by
    rw [array64_eq_array]; framecalc using hm
  have hreg : (region p (8 * nVars) ⋆
      (region (p + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R)) m :=
    sep_mono (P := array64 p accWs) (P' := region p (8 * nVars))
      (fun _ h => array64_to_region_len haccLen (by omega) h) hmA
  have h2 : ((region p (8 * nVars) ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) 1024) ⋆ R) m := by
    framecalc using hreg
  rwa [region_merge_of_sum rfl rfl (by omega : 8 * nVars + 1024 ≤ 2 ^ 64)] at h2

private theorem bv64_sub_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_shr1_and1_toNat (x : BitVec 64) :
    ((x >>> (1 : BitVec 64)) &&& 1#64).toNat = (x.toNat / 2) % 2 := by
  have h1 : (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : ((x >>> (1 : BitVec 64)) &&& 1#64).toNat =
      (x >>> (1 : BitVec 64)).toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [h2, h1]

private theorem bv64_shr32_toNat' (x : BitVec 64) :
    (x >>> (32 : BitVec 64)).toNat = x.toNat / 2 ^ 32 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and1_toNat (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

private theorem bv64_and_ff_toNat (x : BitVec 64) :
    (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

private theorem bv64_shr8_toNat (x : BitVec 64) :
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

private theorem linHypFromBytes_unpack {hypBytes : List UInt8} {h : Linarith.LinHyp}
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

private theorem decodeKind_cases {k : Nat} {hk : Linarith.HypKind}
    (h : Linarith.decodeKind k = some hk) :
    (k = 0 → hk = .le) ∧ (k = 1 → hk = .lt) ∧ (k = 2 → hk = .eq) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro rfl <;> (simp [Linarith.decodeKind] at h; exact h.symm)

private theorem lfk_ctx0_int (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    (mkLfkIntCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

private theorem lfk_ctx0_real (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmap : List UInt32) (nVars : Nat) :
    letI : RealField M.R := M.realField
    (mkLfkRealCtx prob M ρ vmap nVars).get 0 = 1 := by
  unfold mkLfkRealCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl

private theorem evalLinAcc_set_tight {α : Type} [Lean.Grind.IntModule α]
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

private theorem wp_ternary_eq0_lfk {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x vT vF : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (body (if x = 0#64 then vT else vF, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => .cons body .nil)
        fun ⟨J, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var x, Arg.imm 0, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem (fun ⟨v, ⟨⟩⟩ => v = if x = 0#64 then vT else vF)
    (fun ⟨v, ⟨⟩⟩ hv => by subst hv; exact h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => simp [show x = 0#64 from by assumption]
    · tactic => simp [show x ≠ 0#64 from by assumption]

private theorem wp_ternary_eq1_lfk {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

private theorem wp_fwd_grp3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jo : Cont [i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64]] → Expr Val Cont [i64]}
    (h : ∀ J : Cont [i64, i64, i64], (∀ xs m', Jo xs m' → J xs m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64]])
        (fun _ => .cons (fun p => .jump Jo (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
          .nil)
        body) m :=
  wp_join_grp (fun xs m' => Jo xs m') (fun _ _ hJ => hJ) h

private theorem wp_unwrap_not_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

private theorem wp_lin_accum_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hk : ∀ (rc : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' →
      (rc = 1#64 →
        (∀ v < nVars, -0x10000000000000 < (accWs'.getD v 0#64).toInt ∧
          (accWs'.getD v 0#64).toInt < 0x10000000000000) ∧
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

private def MatchAtomRelOk (prob : SundanceProb) (atomTid : BitVec 64) (neg : Nat)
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

private def MatchZeroInv (probPtr vmapPtr hypPtr scratchPtr : BitVec 64)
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
    (∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000) ∧
    let vmap := vmapListFromBytes vmapBytes nVars
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let _ : RealField M.R := M.realField
      if arithSort = 0 then
        evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) (h.terms.take j.toNat) =
        (if tight = 1 then (1 : Int) else 0) +
          evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
      else
        evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
          Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) (h.terms.take j.toNat) =
        (if tight = 1 then (1 : M.R) else 0) +
          evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat

private theorem wp_match_lfk_atom_check_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr vmapPtr hypPtr scratchPtr nvBv aBv bBv : BitVec 64}
    {nVars arithSort tight : Nat} {h : Linarith.LinHyp}
    {accWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hnvLe : nVars ≤ 4097) (hnvEq : nvBv.toNat = nVars) (haccLen : accWs.length = nVars)
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i64) scratchPtr accWs ⋆
      region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml)
    (hsum : let vmap := vmapListFromBytes vmapBytes nVars
      ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let _ : RealField M.R := M.realField
        if arithSort = 0 then
          evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
            Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) h.terms =
          (if tight = 1 then (1 : Int) else 0) +
            evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
        else
          evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
            Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) h.terms =
          (if tight = 1 then (1 : M.R) else 0) +
            evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat)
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

private theorem wp_match_lfk_atom_sub_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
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
    (haccB : ∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
      (accWs.getD v 0#64).toInt < 0x10000000000000)
    (hsum0 : let vmap := vmapListFromBytes vmapBytes nVars
      ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let _ : RealField M.R := M.realField
        if arithSort = 0 then
          evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars =
            (if tight = 1 then (1 : Int) else 0) +
              evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
        else
          evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars =
            (if tight = 1 then (1 : M.R) else 0) +
              evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat)
    (hret0_any : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' → Q (0#64, ()) m')
    {afterSub : Expr Val Cont [i64]}
    (hAfter : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' →
      (let vmap := vmapListFromBytes vmapBytes nVars
       ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
         let _ : RealField M.R := M.realField
         if arithSort = 0 then
           evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars +
             Linarith.denoteTerms (mkLfkIntCtx prob M ρ vmap nVars) h.terms =
           (if tight = 1 then (1 : Int) else 0) +
             evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
         else
           evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars +
             Linarith.denoteTerms (mkLfkRealCtx prob M ρ vmap nVars) h.terms =
           (if tight = 1 then (1 : M.R) else 0) +
             evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat) →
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
            · intro vmap M ρ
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
              by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hsj ⊢
              · rw [denoteTerms_append_single, ← Lean.Grind.AddCommMonoid.add_assoc,
                  Lean.Grind.AddCommMonoid.add_comm
                    (evalLinAcc _ _ nVars) (Linarith.denoteTerms _ _),
                  Lean.Grind.AddCommMonoid.add_assoc,
                  evalLinAcc_sub_one _ htvLt haccJLen hsubEq,
                  Lean.Grind.AddCommMonoid.add_comm]
                exact hsj
              · letI : RealField M.R := M.realField
                rw [denoteTerms_append_single, ← Lean.Grind.AddCommMonoid.add_assoc,
                  Lean.Grind.AddCommMonoid.add_comm
                    (evalLinAcc _ _ nVars) (Linarith.denoteTerms _ _),
                  Lean.Grind.AddCommMonoid.add_assoc,
                  evalLinAcc_sub_one _ htvLt haccJLen hsubEq,
                  Lean.Grind.AddCommMonoid.add_comm]
                exact hsj
    · dsimp only at hjGe
      have hjEq : j.toNat = h.terms.length := by omega
      rw [hjEq, List.take_length] at hsumJ
      exact hAfter accJ mlJ haccJLen hmJ hsumJ

private theorem wp_match_lfk_atom_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcc : Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec)
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr vmapPtr hypPtr scratchPtr atomTid relBv aBv bBv tightBv nvBv asBv : BitVec 64}
    {neg arithSort nVars : Nat} {isIntAtom : Bool} {R : Mem 64 → Prop}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097) (hasLe : arithSort ≤ 1)
    (hnvEq : nvBv.toNat = nVars) (hasEq : asBv.toNat = arithSort)
    (has0_int : arithSort = 0 → isIntAtom = true)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (htight01 : tightBv = 0#64 ∨ (tightBv = 1#64 ∧ isIntAtom = true))
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (hRelOk : MatchAtomRelOk prob atomTid neg isIntAtom (relBv, aBv, bBv, ()))
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hret0_arr : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64), accWs'.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' → Q (0#64, ()) m')
    {afterB : Expr Val Cont [i64]}
    (hAfterB : ∀ (acc3 : List (BitVec 64)) (ml3 : Mem 64),
      acc3.length = nVars →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr acc3 ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml3 →
      (∀ v < nVars, -0x10000000000000 < (acc3.getD v 0#64).toInt ∧
        (acc3.getD v 0#64).toInt < 0x10000000000000) →
      (let vmap := vmapListFromBytes vmapBytes nVars
       ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
         let _ : RealField M.R := M.realField
         if arithSort = 0 then
           evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
             (if tightBv.toNat = 1 then (1 : Int) else 0) +
               evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
         else
           evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
             (if tightBv.toNat = 1 then (1 : M.R) else 0) +
               evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat) →
      wp Γ Q X afterB ml3) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jv0, ⟨⟩⟩ => .cons (fun ⟨v0, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var v0, Arg.var nvBv, ()))
            fun ⟨cv0, ⟨⟩⟩ =>
              .jnz (Arg.var cv0)
                (.let_ (Op.mk (.mul i64) (Arg.var v0, Arg.imm 8, ())) fun ⟨o0, ⟨⟩⟩ =>
                 .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o0, ())) fun ⟨p0, ⟨⟩⟩ =>
                 .store (t := i64) (Arg.imm 0) (Arg.var p0)
                   (.let_ (Op.mk (.add i64) (Arg.var v0, Arg.imm 1, ())) fun ⟨v0', ⟨⟩⟩ =>
                    .jump Jv0 (Arg.var v0', ())))
                (.group (sig := [[]])
                  (fun _ => .cons (fun _ =>
                    .let_ (Op.mk (.shl i64) (Arg.var asBv, Arg.imm 32, ())) fun ⟨ash, ⟨⟩⟩ =>
                    .let_ (Op.mk (.or i64) (Arg.var nvBv, Arg.var ash, ())) fun ⟨nvs, ⟨⟩⟩ =>
                    .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                      "sc_lin_accum_expr"
                      (Arg.var probPtr, Arg.var aBv, Arg.imm 1, Arg.var vmapPtr,
                       Arg.var nvs, Arg.var scratchPtr, ()) fun ⟨ra, ⟨⟩⟩ =>
                    .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ra, Arg.imm 0, ()))
                      fun ⟨cra, ⟨⟩⟩ =>
                    .jnz (Arg.var cra) (.ret (Arg.imm 0, ()))
                      (.let_ (Op.mk (.neg i64) (Arg.imm 1, ())) fun ⟨m1, ⟨⟩⟩ =>
                       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                         "sc_lin_accum_expr"
                         (Arg.var probPtr, Arg.var bBv, Arg.var m1, Arg.var vmapPtr,
                          Arg.var nvs, Arg.var scratchPtr, ()) fun ⟨rb, ⟨⟩⟩ =>
                       .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rb, Arg.imm 0, ()))
                         fun ⟨crb, ⟨⟩⟩ =>
                       .jnz (Arg.var crb) (.ret (Arg.imm 0, ())) afterB)) .nil)
                  fun ⟨Jt, ⟨⟩⟩ =>
                    .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                        (Arg.var tightBv, Arg.imm 1, ())) fun ⟨ct, ⟨⟩⟩ =>
                      .jnz (Arg.var ct)
                        (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun ⟨z64, ⟨⟩⟩ =>
                         .let_ (Op.mk (.mul i64) (Arg.var z64, Arg.imm 8, ())) fun ⟨oz, ⟨⟩⟩ =>
                         .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var oz, ()))
                           fun ⟨pz, ⟨⟩⟩ =>
                         .store (t := i64) (Arg.imm 1) (Arg.var pz) (.jump Jt ()))
                        (.jump Jt ()))) .nil)
        fun ⟨Jv0, ⟨⟩⟩ => .jump Jv0 (Arg.imm 0, ())) m := by
  have hcarve : ∃ accWs0 : List (BitVec 64), accWs0.length = nVars ∧
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs0 ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m := by
    have hreg : (region scratchPtr (8 * nVars + 1024) ⋆
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆ R)) m := by
      framecalc using hm
    obtain ⟨accWs0, hlen, hm1⟩ := region_carve_acc_and_stk hnvLe hreg
    exact ⟨accWs0, hlen, by framecalc using hm1⟩
  obtain ⟨accWs0, hacc0Len, hm0⟩ := hcarve
  refine wp_loop_inv (ts := [i64])
    (MatchZeroInv probPtr vmapPtr hypPtr scratchPtr probBytes vmapBytes hypBytes nVars R)
    (fun (v, ()) _ => nVars - v.toNat) ?_ ?_
  · rintro Jv0 hJv0; simp only [wp]
    exact hJv0 (0#64, ()) m
      ⟨Nat.zero_le _, accWs0, hacc0Len, hm0, fun _ h => by change _ < 0 at h; omega⟩
  · rintro Jv0 ⟨v0, ⟨⟩⟩ mlZ ⟨hv0Le, accZ, haccZLen, hmZ, haccZZ⟩ ihZ
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hv0Lt => ?_) (fun hv0Ge => ?_)
    · dsimp only at hv0Lt
      sym =>
        fsteps_nogrp
        · tactic =>
            have hvn : (v0 + 1#64).toNat = v0.toNat + 1 := bv64_toNat_add_one (by omega)
            change nVars - (v0 + 1#64).toNat < nVars - v0.toNat; omega
        · tactic =>
            rename_i pk hpkEq hpkLen hm1
            have hvn : (v0 + 1#64).toNat = v0.toNat + 1 := bv64_toNat_add_one (by omega)
            have hvIdx : (v0 * 8#64).toNat / 8 = v0.toNat := by
              rw [bv64_mul8_toNat_fast (by omega)]; omega
            refine ⟨by change (v0 + 1#64).toNat ≤ nVars; omega, pk, by rw [hpkLen, haccZLen],
              by framecalc using hm1, fun i hi => ?_⟩
            have hi' : i < v0.toNat + 1 := by change i < (v0 + 1#64).toNat at hi; omega
            rw [hpkEq, hvIdx]
            by_cases hie : i = v0.toNat
            · subst hie
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : v0.toNat < accZ.length), Option.getD_some]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hie),
                ← List.getD_eq_getElem?_getD]
              exact haccZZ i (by omega)
    · dsimp only at hv0Ge
      have hv0Eq : v0.toNat = nVars := by omega
      rw [hv0Eq] at haccZZ
      refine wp_join_grp (fun _ m1 =>
        ∃ acc1 : List (BitVec 64), acc1.length = nVars ∧
          (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
            array (t := i64) scratchPtr acc1 ⋆
            region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m1 ∧
          (∀ v < nVars, -0x10000000000000 < (acc1.getD v 0#64).toInt ∧
            (acc1.getD v 0#64).toInt < 0x10000000000000) ∧
          let vmap := vmapListFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let _ : RealField M.R := M.realField
            if arithSort = 0 then
              evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (acc1.map BitVec.toInt) nVars =
                if tightBv.toNat = 1 then 1 else 0
            else
              evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (acc1.map BitVec.toInt) nVars =
                if tightBv.toNat = 1 then 1 else 0)
        ?_ ?_
      · rintro ⟨⟩ ml1 ⟨acc1, hacc1Len, hm1, hacc1B, hacc1Ev⟩
        have hnvs := bv64_pack32_toNat (a := nvBv) (b := asBv) (by omega) (by omega)
        have hnvsLo : (nvBv ||| (asBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVars := by
          rw [← hnvEq]; exact hnvs.1
        have hnvsHi : (nvBv ||| (asBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = arithSort := by
          rw [← hasEq]; exact hnvs.2
        have hka : ∃ na, prob.nodes[aBv.toNat]? = some na ∧
            ∃ sra, prob.sorts[na.sortId.toNat]? = some sra ∧
              ArithSortKindOk arithSort sra.kind := by
          obtain ⟨na, hna, sra, hsra, hk⟩ := hRelOk.2.2.2.1
          refine ⟨na, hna, sra, hsra, ?_⟩
          by_cases ha0 : arithSort = 0
          · have hi := has0_int ha0; simp [ArithSortKindOk, ha0, hi] at hk ⊢; exact hk
          · cases isIntAtom <;> simp [ArithSortKindOk, ha0] at hk ⊢ <;> simp [hk]
        have hkb : ∃ nb, prob.nodes[bBv.toNat]? = some nb ∧
            ∃ srb, prob.sorts[nb.sortId.toNat]? = some srb ∧
              ArithSortKindOk arithSort srb.kind := by
          obtain ⟨nb, hnb, srb, hsrb, hk⟩ := hRelOk.2.2.2.2.1
          refine ⟨nb, hnb, srb, hsrb, ?_⟩
          by_cases ha0 : arithSort = 0
          · have hi := has0_int ha0; simp [ArithSortKindOk, ha0, hi] at hk ⊢; exact hk
          · cases isIntAtom <;> simp [ArithSortKindOk, ha0] at hk ⊢ <;> simp [hk]
        sym =>
          fsteps_nogrp
          ftactic =>
            have hm1' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                array (t := i64) scratchPtr acc1 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆
                (bytes hypPtr hypBytes ⋆ R)) ml1 := by framecalc using hm1
            refine wp_lin_accum_at hAcc hm1' hprob hwf htyp hnvsLo hnvsHi hnvPos hnvLe hasLe
              hvmLen hacc1Len hRelOk.2.1 hka hvmapOk hacc1B
              fun ra acc2 ml2 hra01 hacc2Len hm2 hraOk => ?_
            have hm2' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                bytes hypPtr hypBytes ⋆ array (t := i64) scratchPtr acc2 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml2 := by
              framecalc using hm2
            refine wp_let_cmp_eq_imm_ret0 (hret0_arr acc2 ml2 hacc2Len hm2') fun hraNe => ?_
            have hra1 : ra = 1#64 := hra01.resolve_left hraNe
            obtain ⟨hacc2B, hacc2Ev⟩ := hraOk hra1
          fsteps_nogrp
          ftactic =>
            refine wp_lin_accum_at hAcc hm2 hprob hwf htyp hnvsLo hnvsHi hnvPos hnvLe hasLe
              hvmLen hacc2Len hRelOk.2.2.1 hkb hvmapOk hacc2B
              fun rb acc3 ml3 hrb01 hacc3Len hm3 hrbOk => ?_
            have hm3' : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                bytes hypPtr hypBytes ⋆ array (t := i64) scratchPtr acc3 ⋆
                region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) ml3 := by
              framecalc using hm3
            refine wp_let_cmp_eq_imm_ret0 (hret0_arr acc3 ml3 hacc3Len hm3') fun hrbNe => ?_
            have hrb1 : rb = 1#64 := hrb01.resolve_left hrbNe
            obtain ⟨hacc3B, hacc3Ev⟩ := hrbOk hrb1
            have hsum3 : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
                  let _ : RealField M.R := M.realField
                  let vmap := vmapListFromBytes vmapBytes nVars
                  if arithSort = 0 then
                    evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
                      (if tightBv.toNat = 1 then (1 : Int) else 0) +
                        evalIntNode prob M ρ aBv.toNat - evalIntNode prob M ρ bBv.toNat
                  else
                    evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (acc3.map BitVec.toInt) nVars =
                      (if tightBv.toNat = 1 then (1 : M.R) else 0) +
                        evalRealNode prob M ρ aBv.toNat - evalRealNode prob M ρ bBv.toNat := by
              intro M ρ
              have h1 := hacc1Ev M ρ; have h2 := hacc2Ev M ρ; have h3 := hacc3Ev M ρ
              dsimp only at h1 h2 h3 ⊢
              by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at h1 h2 h3 ⊢
              · rw [h3, h2, h1]; change _ + (1 : Int) * _ + (-1 : Int) * _ = _; omega
              · letI : RealField M.R := M.realField
                rw [h3, h2, h1,
                  show BitVec.toInt (1 : BitVec 64) = 1 from rfl,
                  show BitVec.toInt (-1 : BitVec 64) = -1 from rfl,
                  Lean.Grind.IntModule.one_zsmul, Lean.Grind.IntModule.neg_zsmul,
                  Lean.Grind.IntModule.one_zsmul, Lean.Grind.AddCommGroup.sub_eq_add_neg]
            exact hAfterB acc3 ml3 hacc3Len hm3' hacc3B hsum3
      · rintro Jt hJt
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i pk hpkEq hpkLen hm1
              have ht1 : tightBv = 1#64 := by assumption
              have hpkF : pk = accZ.set 0 1#64 := by rw [hpkEq]
              refine ⟨pk, by rw [hpkLen, haccZLen], by framecalc using hm1, ?_, ?_⟩
              · intro v hv; rw [hpkF]
                by_cases hv0 : v = 0
                · subst hv0
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by omega : 0 < accZ.length), Option.getD_some]
                  decide
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hv0),
                    ← List.getD_eq_getElem?_getD, haccZZ v hv]
                  decide
              · intro M ρ; rw [hpkF, ht1]
                have hti : (1#64 : BitVec 64).toNat = 1 := rfl
                by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte, hti]
                · rw [evalLinAcc_set_tight _ hnvPos haccZLen haccZZ, lfk_ctx0_int]
                · letI : RealField M.R := M.realField
                  rw [evalLinAcc_set_tight _ hnvPos haccZLen haccZZ, lfk_ctx0_real]
          · tactic =>
              have htNe : tightBv ≠ 1#64 := by assumption
              have ht0 : tightBv.toNat = 0 := by
                rcases htight01 with rfl | ⟨h1, _⟩
                · rfl
                · exact absurd h1 htNe
              refine ⟨accZ, haccZLen, hmZ, ?_, ?_⟩
              · intro v hv; rw [haccZZ v hv]; decide
              · intro M ρ
                have hz : ∀ v < nVars, (accZ.map BitVec.toInt).getD v 0 = 0 := by
                  intro v hv
                  have hv0 := haccZZ v hv
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : v < accZ.length),
                    Option.getD_some] at hv0
                  simp [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem (by omega : v < accZ.length), hv0]
                by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte, ht0]
                · exact evalLinAcc_zero _ _ _ hz
                · exact evalLinAcc_zero _ _ _ hz

private theorem cmp_branch_rel_ok {prob : SundanceProb} (hwf : ProbDagWf prob)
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hop
    have hK := mkKids (by
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
      · exact Or.inr ⟨rfl, Or.inl hop⟩
      · exact Or.inl ⟨rfl, Or.inl hop⟩)
    refine ⟨fun hneg0 => ⟨by decide, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, fun M ρ hA => ?_⟩,
            fun hneg1 => ⟨by decide, hK.2.1, hK.1, hK.2.2.2, hK.2.2.1, fun M ρ hA => ?_⟩⟩
    · simp only [hneg0, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).1 hop
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).1 hop
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩
    · simp only [hneg1, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).1 hop
        have hnot : ¬ (evalRealNode prob M ρ n.a0.toNat ≤ evalRealNode prob M ρ n.a1.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_le.mp hnot⟩)
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).1 hop
        have hnot : ¬ (evalIntNode prob M ρ n.a0.toNat ≤ evalIntNode prob M ρ n.a1.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; omega⟩)
  · intro hop
    have hK := mkKids (by
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
      · exact Or.inr ⟨rfl, Or.inr (Or.inl hop)⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl hop)⟩)
    refine ⟨fun hneg0 => ⟨by decide, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, fun M ρ hA => ?_⟩,
            fun hneg1 => ⟨by decide, hK.2.1, hK.1, hK.2.2.2, hK.2.2.1, fun M ρ hA => ?_⟩⟩
    · simp only [hneg0, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.1 hop
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.1 hop
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)
    · simp only [hneg1, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.1 hop
        have hnot : ¬ (evalRealNode prob M ρ n.a0.toNat < evalRealNode prob M ρ n.a1.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_lt.mp hnot⟩
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.1 hop
        have hnot : ¬ (evalIntNode prob M ρ n.a0.toNat < evalIntNode prob M ρ n.a1.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; omega⟩
  · intro hop
    have hK := mkKids (by
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
      · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl hop))⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hop))⟩)
    refine ⟨fun hneg0 => ⟨by decide, hK.2.1, hK.1, hK.2.2.2, hK.2.2.1, fun M ρ hA => ?_⟩,
            fun hneg1 => ⟨by decide, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, fun M ρ hA => ?_⟩⟩
    · simp only [hneg0, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.1 hop
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.1 hop
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩
    · simp only [hneg1, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.1 hop
        have hnot : ¬ (evalRealNode prob M ρ n.a1.toNat ≤ evalRealNode prob M ρ n.a0.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_le.mp hnot⟩)
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.1 hop
        have hnot : ¬ (evalIntNode prob M ρ n.a1.toNat ≤ evalIntNode prob M ρ n.a0.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; omega⟩)
  · intro hop
    have hK := mkKids (by
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop
      · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hop)))⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hop)))⟩)
    refine ⟨fun hneg0 => ⟨by decide, hK.2.1, hK.1, hK.2.2.2, hK.2.2.1, fun M ρ hA => ?_⟩,
            fun hneg1 => ⟨by decide, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, fun M ρ hA => ?_⟩⟩
    · simp only [hneg0, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.1 hop
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.1 hop
        exact Or.inr (Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact hiff.mp hA⟩)
    · simp only [hneg1, ↓reduceIte] at hA
      cases isIntAtom <;> simp only [Bool.false_eq_true, ↓reduceIte] at hop hsk0Eq ⊢
      · letI : RealField M.R := M.realField
        have hiff := (evalBoolNode_real_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.1 hop
        have hnot : ¬ (evalRealNode prob M ρ n.a1.toNat < evalRealNode prob M ρ n.a0.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; exact Std.not_lt.mp hnot⟩
      · have hiff := (evalBoolNode_int_cmp hwf htyp M ρ hnU har hc0 hsk0 hsk0Eq).2.2.2.1 hop
        have hnot : ¬ (evalIntNode prob M ρ n.a1.toNat < evalIntNode prob M ρ n.a0.toNat) :=
          fun h => hA (hiff.mpr h)
        exact Or.inl ⟨rfl, by rw [hlhs, hrhs]; omega⟩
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

private theorem op_eq_of_ternary_lfk {isIntBv opBv : BitVec 64} {isIntAtom : Bool}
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

private theorem wp_cmp_neg_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

theorem sc_match_lfk_atom_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hAcc : Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec) :
    ∀ xs m Q X, scMatchLfkAtomSpec xs m Q X →
      Func.wp Γ sc_match_lfk_atom_body xs m Q X := by
  rintro ⟨probPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, hypBytes, h, R, hm, hprob, hwf, htyp, hnvPos, hnvLe,
     hvmLen, hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hatLt, hvmapOk, hQ⟩
  unfold Func.wp sc_match_lfk_atom_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsortB := hpv.sort_bound; have hnodeB := hpv.node_bound
  have hsz32 : prob.nodes.size < 2 ^ 32 := hpv.nNodes_lt
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hret0_arr : ∀ (accWs' : List (BitVec 64)) (m' : Mem 64),
      accWs'.length = negAndSort.toNat / 2 ^ 32 →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i64) scratchPtr accWs' ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * (negAndSort.toNat / 2 ^ 32))) 1024 ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro accWs' m' hlen hm'
    have hreg : (region scratchPtr (8 * (negAndSort.toNat / 2 ^ 32) + 1024) ⋆
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆ R)) m' :=
      acc_and_stk_to_region hnvLe hlen (by framecalc using hm')
    exact hQ 0#64 m' (Or.inl rfl) (by framecalc using hreg) (fun h => absurd h (by decide))
  obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes probPtr probBytes ⋆ Rpb) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rhb, hhbMem⟩ : ∃ Rhb, (bytes hypPtr hypBytes ⋆ Rhb) mem := ⟨_, by framecalc using hm⟩
  let neg0 := negAndSort.toNat % 2; let arithSort := (negAndSort.toNat / 2) % 2
  let nVars := negAndSort.toNat / 2 ^ 32
  have ⟨hasLe, hneg0Le⟩ : arithSort ≤ 1 ∧ neg0 ≤ 1 := by omega
  obtain ⟨hkDec, hterms⟩ := linHypFromBytes_unpack hhDec hntLt
  have htermsLen : h.terms.length = (rd64Bs hypBytes 0).toNat / 256 := by
    rw [hterms, List.length_map, List.length_range]
  have hhLen' : hypBytes.length = 8 * (1 + 2 * h.terms.length) := by
    rw [hhLenEq, Nat.mod_eq_of_lt hntLt, htermsLen]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      rw [hgno] at hnoEq; clear hgno
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      refine wp_unwrap_not_at hUnwrap hpbMem hprob hwf htyp hsz32 hnoEq hatLt
        fun inner hinnerOk => ?_
      refine wp_join_grp_mem (fun (at', neg', ()) =>
        at'.toNat < prob.nodes.size ∧ neg'.toNat ≤ 1 ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if neg0 = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
          (if neg'.toNat = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat at'.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat at'.toNat))) ?_ ?_
    · ftactic =>
        rintro ⟨atBv, negBv, ⟨⟩⟩ ⟨hatLt', hnegLe', hnegImpl⟩
        obtain ⟨nd, hnd, hnd0, hnd1, hndop, hndar, _⟩ := hpv.node_get atBv.toNat hatLt'
        have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := atBv) (by bv_omega)
        have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := atBv) (k := 4#64)
          (by bv_omega)
        have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := atBv) (k := 8#64)
          (by bv_omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64 + 4#64).toNat + 4 ≤ _
              rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + atBv * 16#64 + 8#64).toNat + 4 ≤ _
              rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
        have hlhsE := rd32Bv64_u32_of_off (nodeOff + atBv * 16#64) (by rw [hnr0]; omega) hnd0
        have hrhsE := rd32Bv64_u32_of_off (nodeOff + atBv * 16#64 + 4#64)
          (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd1
        have hopE := rd32Bv64_u16_of_off (nodeOff + atBv * 16#64 + 8#64)
          (by rw [hnr8]; change _ + _ + 8 = _; omega) hndop
        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + atBv * 16#64 + 8#64)
          (by rw [hnr8]; change _ + _ + 8 = _; omega) hndar
        generalize hgl : rd32Bv64 probBytes (nodeOff + atBv * 16).toNat = lhsBv
        generalize hgr : rd32Bv64 probBytes (nodeOff + atBv * 16 + 4).toNat = rhsBv
        generalize hgw : rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat = w2Bv
        change (rd32Bv64 probBytes (nodeOff + atBv * 16).toNat).toNat = _ at hlhsE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 4).toNat).toNat = _ at hrhsE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat &&& 65535#64).toNat = _ at hopE
        change (rd32Bv64 probBytes (nodeOff + atBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat = _
          at harE
        rw [hgl] at hlhsE; rw [hgr] at hrhsE; rw [hgw] at hopE harE; clear hgl hgr hgw
      fsteps_nogrp
      all_goals ftactic => try exact hret0
      ftactic =>
        have harI2 : nd.ar = .inline2 := by
          have har2 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
          exact (arityCode_eq_of_u16_eq (by rw [← harE, har2]; rfl)).2.1 rfl
        have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hatLt' hnd harI2
        obtain ⟨c0, hc0, _, _, _, _, hc0sid⟩ := hpv.node_get nd.a0.toNat (by omega)
        have hlsidLt : c0.sortId.toNat < prob.sorts.size :=
          (hwf.1.2 nd.a0.toNat (show nd.a0.toNat < prob.nodes.size by omega) c0 hc0).2.1
        obtain ⟨sk0, hsk0, hsk0k, _⟩ := hpv.sort_get c0.sortId.toNat hlsidLt
        refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
        have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64)
          (by change prob.hdr.layout.sortOff < 2 ^ 64; omega)
        generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat) = sortOff
        rw [hgso] at hsoEq; clear hgso
        change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
        have hl12 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := lhsBv) (k := 12#64)
          (by change nodeOff.toNat + 16 * lhsBv.toNat + 12 < 2 ^ 64
              rw [hnoEq, hlhsE]; omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (nodeOff + lhsBv * 16#64 + 12#64).toNat + 4 ≤ _
              rw [hl12]; change _ + _ + 12 + 4 ≤ _; omega) ?_
        have hlsidE := rd32Bv64_u32_of_off (nodeOff + lhsBv * 16#64 + 12#64)
          (by rw [hl12]; change _ + _ + 12 = _; omega) hc0sid
        generalize hgsid : rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 12).toNat = lsidBv
        change (rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 12).toNat).toNat = _ at hlsidE
        rw [hgsid] at hlsidE; clear hgsid
        have hs4 := bv64_add_mul16_add_toNat_fast (b := sortOff) (i := lsidBv) (k := 4#64)
          (by change sortOff.toNat + 16 * lsidBv.toNat + 4 < 2 ^ 64
              rw [hsoEq, hlsidE]; omega)
      fsteps_nogrp
      ftactic =>
        refine wp_rd32_at hRd32 hpbMem hplen60
          (by change (sortOff + lsidBv * 16#64 + 4#64).toNat + 4 ≤ _
              rw [hs4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
        have hskE := rd32Bv64_u32_of_off (sortOff + lsidBv * 16#64 + 4#64)
          (by rw [hs4]; change _ + _ + 4 = _; omega) hsk0k
        generalize hgsk : rd32Bv64 probBytes (sortOff + lsidBv * 16 + 4).toNat = skBv
        change (rd32Bv64 probBytes (sortOff + lsidBv * 16 + 4).toNat).toNat = _ at hskE
        rw [hgsk] at hskE; clear hgsk
        have hasBvEq : ((negAndSort >>> (1 : BitVec 64)) &&& 1#64).toNat = arithSort :=
          bv64_shr1_and1_toNat negAndSort
        have hnvBvEq : (negAndSort >>> (32 : BitVec 64)).toNat = nVars :=
          bv64_shr32_toNat' negAndSort
        refine wp_join_grp_mem (fun _ =>
          ArithSortKindOk arithSort sk0.kind ∧ (skBv = 1#64 ∨ skBv = 2#64)) ?_ ?_
      · ftactic =>
          rintro _ ⟨hskOk, hsk12⟩
          refine wp_ternary_eq1_lfk (vT := 1#64) (vF := 0#64) ?_
          let isIntBv : BitVec 64 := if skBv = 1#64 then 1#64 else 0#64
          let isIntAtom : Bool := decide (skBv = 1#64)
          have hiiEq : isIntBv = 1#64 ↔ isIntAtom = true := by
            by_cases h1 : skBv = 1#64 <;> simp [isIntBv, isIntAtom, h1]
          have hsk0Eq : sk0.kind = if isIntAtom then .int else .real := by
            rcases hsk12 with h1 | h2
            · simp [isIntAtom, h1]
              exact (sortKind_eq_of_u32_eq (by rw [← hskE, h1]; rfl)).1 rfl
            · have hne : skBv ≠ 1#64 := by rw [h2]; decide
              simp [isIntAtom, hne]
              exact (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).2 rfl
          have has0_int : arithSort = 0 → isIntAtom = true := by
            intro ha0; simp [ArithSortKindOk, ha0] at hskOk
            have h1 : skBv = 1#64 := BitVec.eq_of_toNat_eq (by rw [hskE, hskOk]; rfl)
            simp [isIntAtom, h1]
          refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 0 + 8 ≤ _; omega) ?_
          have hhdrR := rd64Bv64_eq_rd64Bs_of_off hypBytes (0 : BitVec 64) 0 rfl
          generalize hghh : rd64Bv64 hypBytes (0 : BitVec 64).toNat = hhdrBv
          rw [hghh] at hhdrR; clear hghh
        fsteps_nogrp
        ftactic =>
          refine wp_ternary_eq1_lfk (vT := 41#64) (vF := 58#64) ?_
          refine wp_ternary_eq1_lfk (vT := 42#64) (vF := 59#64) ?_
          refine wp_ternary_eq1_lfk (vT := 43#64) (vF := 60#64) ?_
          refine wp_ternary_eq1_lfk (vT := 44#64) (vF := 61#64) ?_
          have hkindEq : (hhdrBv &&& 255#64).toNat = (rd64Bs hypBytes 0).toNat % 256 := by
            rw [bv64_and_ff_toNat, hhdrR]; rfl
          have hntEq : (hhdrBv >>> (8 : BitVec 64)).toNat = h.terms.length := by
            rw [bv64_shr8_toNat, hhdrR, htermsLen]; rfl
          refine wp_join_grp_mem
            (MatchAtomRelOk prob atBv negBv.toNat isIntAtom) ?_ ?_
        · tactic =>
            rintro ⟨relBv, aBv, bBv, ⟨⟩⟩ hRelOk
            have hkindC := decodeKind_cases hkDec
            refine wp_join_grp_mem (fun (tightBv, ()) =>
              (tightBv = 0#64 ∨ (tightBv = 1#64 ∧ isIntAtom = true)) ∧
              ((h.kind = .le ∧ ((relBv.toNat = 1 ∧ tightBv.toNat = 1) ∨
                  ((relBv.toNat = 0 ∨ relBv.toNat = 2) ∧ tightBv.toNat = 0))) ∨
               (h.kind = .lt ∧ relBv.toNat = 1 ∧ tightBv.toNat = 0) ∨
               (h.kind = .eq ∧ relBv.toNat = 2 ∧ tightBv.toNat = 0))) ?_ ?_
            · rintro ⟨tightBv, ⟨⟩⟩ ⟨htight01, htightOk⟩
              refine wp_match_lfk_atom_tail hAcc hprob hwf htyp hnvPos hnvLe hasLe
                hnvBvEq hasBvEq has0_int hvmLen htight01 hvmapOk hRelOk hm hret0_arr
                fun acc3 ml3 hacc3Len hm3' hacc3B hsum3 => ?_
              refine wp_match_lfk_atom_sub_loop hRd64 hnvLe hnvBvEq hacc3Len hhLen' hhLen60
                hntEq (by rw [htermsLen]; exact hntLt) (by rw [htermsLen]; exact hterms)
                hm3' hacc3B hsum3 hret0_arr fun acc4 ml4 hacc4Len hm4 hsum4 => ?_
              refine wp_match_lfk_atom_check_zero hnvLe hnvBvEq hacc4Len hm4 hsum4
                (hret0_arr acc4 ml4 hacc4Len hm4) fun hdenAll => ?_
              have hreg4 : (region scratchPtr (8 * nVars + 1024) ⋆
                  (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
                    bytes hypPtr hypBytes ⋆ R)) ml4 :=
                acc_and_stk_to_region hnvLe hacc4Len (by framecalc using hm4)
              refine hQ 1#64 ml4 (Or.inr rfl) (by framecalc using hreg4) fun _ M ρ hAtom => ?_
              have hrel := hRelOk.2.2.2.2.2 M ρ (hnegImpl M ρ hAtom)
              have hden := hdenAll M ρ
              have hη : (⟨h.kind, h.terms⟩ : Linarith.LinHyp) = h := by cases h; rfl
              dsimp only at hrel hden ⊢
              change if arithSort = 0 then _ else _
              by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hden ⊢
              · have hi := has0_int has0; simp only [hi, ↓reduceIte] at hrel
                rw [← hη]; exact lfk_atom_holds_of_acc_zero_int hrel htightOk hden
              · letI : RealField M.R := M.realField
                cases hi : isIntAtom <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at hrel
                · have ht0 : tightBv.toNat = 0 := by
                    rcases htight01 with rfl | ⟨_, htrue⟩
                    · rfl
                    · rw [hi] at htrue; cases htrue
                  simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                    Lean.Grind.AddCommMonoid.zero_add] at hden
                  have hmatchR : (h.kind = .le ∧ (relBv.toNat = 0 ∨ relBv.toNat = 2)) ∨
                      (h.kind = .lt ∧ relBv.toNat = 1) ∨ (h.kind = .eq ∧ relBv.toNat = 2) := by
                    rcases htightOk with ⟨hk, ⟨_, ht1⟩ | ⟨hr02, _⟩⟩ | ⟨hk, hr1, _⟩ | ⟨hk, hr2, _⟩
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
                      (relBv.toNat = 0 ∧
                        evalRealNode prob M ρ aBv.toNat ≤ evalRealNode prob M ρ bBv.toNat) ∨
                      (relBv.toNat = 1 ∧
                        evalRealNode prob M ρ aBv.toNat < evalRealNode prob M ρ bBv.toNat) ∨
                      (relBv.toNat = 2 ∧
                        evalRealNode prob M ρ aBv.toNat = evalRealNode prob M ρ bBv.toNat) := by
                    rw [hea, heb]
                    rcases hrel with ⟨h0, hle⟩ | ⟨h1, hlt⟩ | ⟨h2, heq⟩
                    · exact Or.inl ⟨h0, RealField.ofInt_le_iff.mpr hle⟩
                    · exact Or.inr (Or.inl ⟨h1, Std.not_le.mp fun hle => by
                        have := RealField.ofInt_le_iff.mp hle; omega⟩)
                    · exact Or.inr (Or.inr ⟨h2, congrArg RealField.ofInt heq⟩)
                  rcases htightOk with
                    ⟨hk, ⟨hr1, ht1⟩ | ⟨hr02, ht0⟩⟩ | ⟨hk, hr1, ht0⟩ | ⟨hk, hr2, ht0⟩
                  · have hltZ :
                        evalIntNode prob M ρ aBv.toNat < evalIntNode prob M ρ bBv.toNat := by
                      rcases hrel with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩
                      · omega
                      · exact hlt
                      · omega
                    simp only [ht1, ↓reduceIte, hea, heb] at hden
                    rw [← hη, hk]; exact lfk_atom_holds_of_acc_zero_real_tight hltZ hden
                  · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                      Lean.Grind.AddCommMonoid.zero_add] at hden
                    rw [← hη]
                    exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inl ⟨hk, hr02⟩) hden
                  · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                      Lean.Grind.AddCommMonoid.zero_add] at hden
                    rw [← hη]
                    exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inr (Or.inl ⟨hk, hr1⟩)) hden
                  · simp only [ht0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
                      Lean.Grind.AddCommMonoid.zero_add] at hden
                    rw [← hη]
                    exact lfk_atom_holds_of_acc_zero_real hrelR_all (Or.inr (Or.inr ⟨hk, hr2⟩)) hden
            · rintro Jt0 hJt0
              refine wp_let_cmp_eq_imm_split (fun hk0 => ?_) (fun _ => ?_)
              · have hkLe : h.kind = .le := hkindC.1 (by
                  have h0 := congrArg BitVec.toNat hk0
                  rw [← hkindEq]; exact h0)
                refine wp_join_grp_mem (fun (v, ()) =>
                  (v = 0#64 ∨ (v = 1#64 ∧ isIntAtom = true)) ∧
                  ((h.kind = .le ∧ ((relBv.toNat = 1 ∧ v.toNat = 1) ∨
                      ((relBv.toNat = 0 ∨ relBv.toNat = 2) ∧ v.toNat = 0))) ∨
                   (h.kind = .lt ∧ relBv.toNat = 1 ∧ v.toNat = 0) ∨
                   (h.kind = .eq ∧ relBv.toNat = 2 ∧ v.toNat = 0)))
                  (fun xs h' => by simp only [wp]; exact hJt0 xs h') fun Jt0' hJt0' => ?_
                refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · rintro ⟨⟩ _
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact hret0
                    · tactic =>
                        have hr2 : relBv.toNat = 2 := by
                          have h2 : relBv = 2#64 := by assumption
                          rw [h2]; rfl
                        exact ⟨Or.inl rfl, Or.inl ⟨hkLe, Or.inr ⟨Or.inr hr2, rfl⟩⟩⟩
                    · tactic =>
                        have hr0 : relBv.toNat = 0 := by
                          have h0 : relBv = 0#64 := by assumption
                          rw [h0]; rfl
                        exact ⟨Or.inl rfl, Or.inl ⟨hkLe, Or.inr ⟨Or.inl hr0, rfl⟩⟩⟩
                · rintro Je hJe
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hr1 : relBv.toNat = 1 := by
                          have h1 : relBv = 1#64 := by assumption
                          rw [h1]; rfl
                        have hi1 : isIntAtom = true := hiiEq.mp (by assumption)
                        exact ⟨Or.inr ⟨rfl, hi1⟩, Or.inl ⟨hkLe, Or.inl ⟨hr1, rfl⟩⟩⟩
                    · tactic => exact trivial
                    · tactic => exact trivial
              · refine wp_join_grp_mem (fun _ =>
                  (h.kind = .lt ∧ relBv.toNat = 1) ∨ (h.kind = .eq ∧ relBv.toNat = 2))
                  (fun _ h' => by
                    simp only [wp]
                    exact hJt0 (0#64, ()) ⟨Or.inl rfl, h'.elim
                      (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1, h2, rfl⟩))
                      (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1, h2, rfl⟩))⟩)
                  fun Jt1 hJt1 => ?_
                sym =>
                  fsteps_nogrp
                  all_goals ftactic => try exact hret0
                  · tactic =>
                      have hkLt : h.kind = .lt := hkindC.2.1 (by
                        have h1 : hhdrBv &&& 255#64 = 1#64 := by assumption
                        rw [← hkindEq, h1]; rfl)
                      have hr1 : relBv.toNat = 1 := by
                        have h1 : relBv = 1#64 := by assumption
                        rw [h1]; rfl
                      exact Or.inl ⟨hkLt, hr1⟩
                  · tactic =>
                      have hkEq' : h.kind = .eq := hkindC.2.2 (by
                        have h2 : hhdrBv &&& 255#64 = 2#64 := by assumption
                        rw [← hkindEq, h2]; rfl)
                      have hr2 : relBv.toNat = 2 := by
                        have h2 : relBv = 2#64 := by assumption
                        rw [h2]; rfl
                      exact Or.inr ⟨hkEq', hr2⟩
        · ftactic =>
            rintro Jo hJo
            refine wp_let_cmp_eq_split (fun hopLe => ?_) (fun _ => ?_)
          · tactic =>
              refine wp_fwd_grp3 fun Jo1 hJo1 => ?_
              have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd harI2
                hlhsE hrhsE hc0 hsk0 hsk0Eq
              have hop' := op_eq_of_ternary_lfk (opI := .intLe) (opR := .realLe)
                hiiEq hopE hopLe
              exact wp_cmp_neg_jump
                (fun h0 => hJo1 _ _ (hJo _ ((hCmp.1 hop').1 (by rw [h0]; rfl))))
                (fun hne => hJo1 _ _ (hJo _ ((hCmp.1 hop').2
                  (fun h => hne (BitVec.eq_of_toNat_eq h)))))
          · ftactic =>
              refine wp_fwd_grp3 fun Jo2 hJo2 => ?_
              refine wp_let_cmp_eq_split (fun hopLt => ?_) (fun _ => ?_)
            · tactic =>
                refine wp_fwd_grp3 fun Jo2' hJo2' => ?_
                have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd harI2
                  hlhsE hrhsE hc0 hsk0 hsk0Eq
                have hop' := op_eq_of_ternary_lfk (opI := .intLt) (opR := .realLt)
                  hiiEq hopE hopLt
                exact wp_cmp_neg_jump
                  (fun h0 => hJo2' _ _ (hJo2 _ _ (hJo _ ((hCmp.2.1 hop').1 (by rw [h0]; rfl)))))
                  (fun hne => hJo2' _ _ (hJo2 _ _ (hJo _ ((hCmp.2.1 hop').2
                    (fun h => hne (BitVec.eq_of_toNat_eq h))))))
            · ftactic =>
                refine wp_fwd_grp3 fun Jo3 hJo3 => ?_
                refine wp_let_cmp_eq_split (fun hopGe => ?_) (fun _ => ?_)
              · tactic =>
                  refine wp_fwd_grp3 fun Jo3' hJo3' => ?_
                  have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd
                    harI2 hlhsE hrhsE hc0 hsk0 hsk0Eq
                  have hop' := op_eq_of_ternary_lfk (opI := .intGe) (opR := .realGe)
                    hiiEq hopE hopGe
                  exact wp_cmp_neg_jump
                    (fun h0 => hJo3' _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      ((hCmp.2.2.1 hop').1 (by rw [h0]; rfl))))))
                    (fun hne => hJo3' _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      ((hCmp.2.2.1 hop').2 (fun h => hne (BitVec.eq_of_toNat_eq h)))))))
              · ftactic =>
                  refine wp_fwd_grp3 fun Jo4 hJo4 => ?_
                  refine wp_let_cmp_eq_split (fun hopGt => ?_) (fun _ => ?_)
                · tactic =>
                    refine wp_fwd_grp3 fun Jo4' hJo4' => ?_
                    have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd
                      harI2 hlhsE hrhsE hc0 hsk0 hsk0Eq
                    have hop' := op_eq_of_ternary_lfk (opI := .intGt) (opR := .realGt)
                      hiiEq hopE hopGt
                    exact wp_cmp_neg_jump
                      (fun h0 => hJo4' _ _ (hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                        ((hCmp.2.2.2.1 hop').1 (by rw [h0]; rfl)))))))
                      (fun hne => hJo4' _ _ (hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                        ((hCmp.2.2.2.1 hop').2 (fun h => hne (BitVec.eq_of_toNat_eq h))))))))
                · ftactic =>
                    refine wp_let_cmp_eq_imm_split (fun hopEq => ?_)
                      (fun _ => by simp only [wp]; exact hret0)
                    refine wp_let_cmp_eq_imm_split (fun hneg0' => ?_)
                      (fun _ => by simp only [wp]; exact hret0)
                  tactic =>
                    have hCmp := cmp_branch_rel_ok (neg := negBv.toNat) hwf htyp hsz32 hatLt' hnd
                      harI2 hlhsE hrhsE hc0 hsk0 hsk0Eq
                    have hop' : nd.op = NodeOp.eq.toUInt16 :=
                      u16_eq_of_toNat (by
                        have h13 := congrArg BitVec.toNat hopEq
                        rw [← hopE]; exact h13)
                    simp only [wp]
                    exact hJo4 _ _ (hJo3 _ _ (hJo2 _ _ (hJo _
                      (hCmp.2.2.2.2 hop' (by rw [hneg0']; rfl)))))
      · ftactic => rintro Jsk hJsk
        fsteps_nogrp
        · tactic => exact hret0
        · tactic =>
            have h1 : ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64 := by assumption
            have ha0 : arithSort = 0 := by rw [← hasBvEq, h1]; rfl
            have h2 : skBv = 1#64 := by assumption
            have hk : sk0.kind = .int := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
            exact ⟨by simp [ArithSortKindOk, ha0, hk], Or.inl h2⟩
        · tactic => exact hret0
        · tactic =>
            have haNe : arithSort ≠ 0 := fun hz =>
              (by assumption : ¬ ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64)
                (BitVec.eq_of_toNat_eq (by rw [hasBvEq, hz]; rfl))
            have h2 : skBv = 2#64 := by assumption
            have hk : sk0.kind = .real := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).2 rfl
            exact ⟨by simp [ArithSortKindOk, haNe, hk], Or.inr h2⟩
        · tactic =>
            have haNe : arithSort ≠ 0 := fun hz =>
              (by assumption : ¬ ((negAndSort >>> (1 : BitVec 64)) &&& 1#64) = 0#64)
                (BitVec.eq_of_toNat_eq (by rw [hasBvEq, hz]; rfl))
            have h2 : skBv = 1#64 := by assumption
            have hk : sk0.kind = .int := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
            exact ⟨by simp [ArithSortKindOk, haNe, hk], Or.inl h2⟩
    · ftactic => rintro J0 hJ0
      fsteps_nogrp
      · tactic =>
          have hne : inner ≠ 0xFFFFFFFF#64 := by assumption
          obtain ⟨hiLt, hiIff⟩ := hinnerOk hne
          have hnegB : (negAndSort &&& 1#64).toNat = neg0 := bv64_and1_toNat negAndSort
          have hsub : (1#64 - (negAndSort &&& 1#64)).toNat = 1 - neg0 := by
            rw [BitVec.toNat_sub]; change (2 ^ 64 - (negAndSort &&& 1#64).toNat + 1) % 2 ^ 64 = _
            omega
          refine ⟨hiLt, by change (1#64 - (negAndSort &&& 1#64)).toNat ≤ 1; omega, fun M ρ hA => ?_⟩
          have hi := hiIff M ρ
          change if (1#64 - (negAndSort &&& 1#64)).toNat = 0 then _ else _
          rw [hsub]
          by_cases hn0 : neg0 = 0 <;> simp only [hn0, ↓reduceIte] at hA ⊢
          · intro hIn; exact hi.mp hA hIn
          · have hn1 : neg0 = 1 := by omega
            simp only [hn1, Nat.sub_self, ↓reduceIte]
            exact Classical.byContradiction fun hni => hA (hi.mpr hni)
      · tactic =>
          have hnegB : (negAndSort &&& 1#64).toNat = neg0 := bv64_and1_toNat negAndSort
          exact ⟨hatLt, by change (negAndSort &&& 1#64).toNat ≤ 1; omega, fun M ρ hA => by
            change if (negAndSort &&& 1#64).toNat = 0 then _ else _; rwa [hnegB]⟩

/-! ## 3. `sc_justify_lfk_hyp_wp` -/

private theorem rd32Bs_take_eq {bs : List UInt8} {k off : Nat} (h : off + 4 ≤ k) :
    rd32Bs (bs.take k) off = rd32Bs bs off := by
  unfold rd32Bs
  have h1 : ∀ j < 4, (bs.take k).getD (off + j) 0 = bs.getD (off + j) 0 := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + j < k)]
  have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
  simp only [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]

private theorem wp_match_lfk_atom_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMatch : Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec)
    {prob : SundanceProb} {probBytes vmapBytes hypBytes : List UInt8}
    {probPtr atomTid negAndSort vmapPtr hypPtr scratchPtr : BitVec 64}
    {neg arithSort nVars : Nat} {h : Linarith.LinHyp} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnegEq : negAndSort.toNat % 2 = neg)
    (hasEq : (negAndSort.toNat / 2) % 2 = arithSort)
    (hnvEq : negAndSort.toNat / 2 ^ 32 = nVars)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (hhLen8 : 8 ≤ hypBytes.length) (hhLen60 : hypBytes.length < 2 ^ 60)
    (hhLenEq : hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)))
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (hatLt : atomTid.toNat < prob.nodes.size)
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes nVars
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let _ : RealField M.R := M.realField
          (if neg = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M ρ vmap nVars) h) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_match_lfk_atom"
      (Arg.var probPtr, Arg.var atomTid, Arg.var negAndSort, Arg.var vmapPtr,
       Arg.var hypPtr, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMatch (probPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m _ X
      ⟨prob, probBytes, vmapBytes, hypBytes, h, R,
      by rw [hnvEq]; exact hm, hprob, hwf, htyp, by rw [hnvEq]; exact hnvPos,
      by rw [hnvEq]; exact hnvLe, by rw [hnvEq]; exact hvmLen,
      hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hatLt, by rw [hnvEq, hasEq]; exact hvmapOk,
      fun rc m' h01 hm' hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [hnvEq] at hm' hok
  rw [hnegEq, hasEq] at hok
  exact hk rc m' h01 hm' hok

private def JustifyLfkPremInv (st : SundanceStateView) (cert : SundanceCert)
    (probBytes certBytes vmapBytes hypBytes : List UInt8) (factTerms : List (BitVec 32))
    (vmapPtr hypPtr scratchPtr : BitVec 64) (nVars np : Nat) (R : Mem 64 → Prop)
    (s : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (p, ()) := s
  p.toNat ≤ np ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region scratchPtr (8 * nVars + 1024) ⋆ R) ml

private def JustifyLfkOrInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes vmapBytes hypBytes : List UInt8) (factTerms : List (BitVec 32))
    (vmapPtr hypPtr scratchPtr : BitVec 64) (nVars : Nat) (concl : TermId) (R : Mem 64 → Prop)
    (s : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (cur, _budget, ()) := s
  cur.toNat < prob.nodes.size ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region scratchPtr (8 * nVars + 1024) ⋆ R) ml ∧
  ∀ (M : Model (probToSig prob)),
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)

private theorem wp_let_cmp_ne_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_let_cmp_ugt_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m)
    (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem bv64_tag_pack_pos {asBv nvBv : BitVec 64} {arithSort nVars : Nat}
    (has : asBv.toNat = arithSort) (hnv : nvBv.toNat = nVars)
    (hasLe : arithSort ≤ 1) (hnvLe : nVars ≤ 4097) :
    let tag := (asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))
    tag.toNat % 2 = 0 ∧ (tag.toNat / 2) % 2 = arithSort ∧ tag.toNat / 2 ^ 32 = nVars := by
  have ha : (asBv <<< (1 : BitVec 64)).toNat = 2 * arithSort := by
    change (asBv <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, has,
      Nat.mod_eq_of_lt (by omega : arithSort * 2 ^ 1 < 2 ^ 64)]; omega
  have hp := bv64_pack32_toNat (a := asBv <<< (1 : BitVec 64)) (b := nvBv)
    (by omega) (by omega)
  refine ⟨?_, ?_, by rw [hp.2, hnv]⟩
  · have h1 : ((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 =
        (((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) % 2 := by
      omega
    rw [h1, hp.1, ha]; omega
  · have h1 : (((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat / 2) % 2 =
        ((((asBv <<< (1 : BitVec 64)) ||| (nvBv <<< (32 : BitVec 64))).toNat %
          2 ^ 32) / 2) % 2 := by omega
    rw [h1, hp.1, ha]; omega

private theorem bv64_tag_pack_neg {asBv nvBv : BitVec 64} {arithSort nVars : Nat}
    (has : asBv.toNat = arithSort) (hnv : nvBv.toNat = nVars)
    (hasLe : arithSort ≤ 1) (hnvLe : nVars ≤ 4097) :
    let tag := (1#64 ||| (asBv <<< (1 : BitVec 64))) ||| (nvBv <<< (32 : BitVec 64))
    tag.toNat % 2 = 1 ∧ (tag.toNat / 2) % 2 = arithSort ∧ tag.toNat / 2 ^ 32 = nVars := by
  have ha1 : (asBv <<< (1 : BitVec 64)).toNat = 2 * arithSort := by
    change (asBv <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, has,
      Nat.mod_eq_of_lt (by omega : arithSort * 2 ^ 1 < 2 ^ 64)]; omega
  have ha : (1#64 ||| (asBv <<< (1 : BitVec 64))).toNat = 2 * arithSort + 1 := by
    rw [BitVec.toNat_or, ha1]
    rcases (by omega : arithSort = 0 ∨ arithSort = 1) with rfl | rfl <;> decide
  have hp := bv64_pack32_toNat (a := 1#64 ||| (asBv <<< (1 : BitVec 64))) (b := nvBv)
    (by omega) (by omega)
  refine ⟨?_, ?_, by rw [hp.2, hnv]⟩
  · have h1 : ((1#64 ||| (asBv <<< (1 : BitVec 64))) ||| (nvBv <<< (32 : BitVec 64))).toNat % 2 =
        (((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
          (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) % 2 := by omega
    rw [h1, hp.1, ha]; omega
  · have h1 : (((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
        (nvBv <<< (32 : BitVec 64))).toNat / 2) % 2 =
        ((((1#64 ||| (asBv <<< (1 : BitVec 64))) |||
          (nvBv <<< (32 : BitVec 64))).toNat % 2 ^ 32) / 2) % 2 := by omega
    rw [h1, hp.1, ha]; omega

theorem sundanceStateAt_cells {st : SundanceStateView} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 st.workPtr st.probPtr ⋆
       cell64 (st.workPtr + 16#64) st.certPtr ⋆
       cell64 (st.workPtr + 32#64) st.workPtr ⋆
       cell64 (st.workPtr + 48#64) st.nProbNodes ⋆
       cell64 (st.workPtr + 80#64) st.factOff ⋆
       cell64 (st.workPtr + 104#64) st.subWorkOff ⋆
       cell64 (st.workPtr + 112#64) st.subWorkLen ⋆ R') m := by
  rw [SundanceStateAt_eq_array64] at hm
  dsimp only [SundanceStateView.toWords64] at hm
  repeat rw [array64_cons] at hm
  simp only [BitVec.add_assoc] at hm
  exact ⟨_, by framecalc using hm⟩

private theorem justify_lfk_const_taut_ok {prob : SundanceProb} {hypBytes vmapBytes : List UInt8}
    {hhdr0 tv0Bv tc0Bv : BitVec 64} {nVars arithSort : Nat} {h : Linarith.LinHyp}
    (hh0R : hhdr0 = (rd64Bs hypBytes 0).toBitVec)
    (htvR : tv0Bv = (rd64Bs hypBytes 8).toBitVec)
    (htcR : tc0Bv = (rd64Bs hypBytes 16).toBitVec)
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (h1 : hhdr0 &&& 255#64 = 1#64) (h2 : hhdr0 >>> (8 : BitVec 64) = 1#64)
    (htv0 : tv0Bv = 0#64) (hslt : BitVec.slt tc0Bv 0#64 = true)
    (M : Model (probToSig prob)) :
    let _ : RealField M.R := M.realField
    let vmap := vmapListFromBytes vmapBytes nVars
    if arithSort = 0 then
      Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap nVars) h
    else
      Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap nVars) h := by
  have hnt1 : (rd64Bs hypBytes 0).toNat / 256 = 1 := by
    have : (hhdr0 >>> (8 : BitVec 64)).toNat = 1 := by rw [h2]; rfl
    rw [bv64_shr8_toNat, hh0R] at this; exact this
  have htcNeg : tc0Bv.toInt < 0 := BitVec.slt_iff_toInt_lt.mp hslt
  obtain ⟨hkDec, hterms⟩ := linHypFromBytes_unpack hhDec hntLt
  have hkLt : h.kind = .lt := (decodeKind_cases hkDec).2.1 (by
    have : (hhdr0 &&& 255#64).toNat = 1 := by rw [h1]; rfl
    rw [bv64_and_ff_toNat, hh0R] at this; exact this)
  have hts : h.terms = [⟨0, tc0Bv.toInt⟩] := by
    rw [hterms, hnt1]; simp only [List.range_one, List.map_cons, List.map_nil]
    congr 1; congr 1
    · change (rd64Bs hypBytes 8).toNat = 0
      exact congrArg BitVec.toNat (htvR.symm.trans htv0)
    · change (rd64Bs hypBytes 16).toBitVec.toInt = tc0Bv.toInt; rw [← htcR]
  have hhEq : h = ⟨.lt, [⟨0, tc0Bv.toInt⟩]⟩ := by
    cases h; simp only at hkLt hts; subst hkLt hts; rfl
  rw [hhEq]
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte]
  · exact lfk_const_taut_int (lfk_ctx0_int prob M (defaultVarEnv M) _ nVars) htcNeg
  · letI : RealField M.R := M.realField
    exact lfk_const_taut_real (lfk_ctx0_real prob M (defaultVarEnv M) _ nVars) htcNeg

private theorem justify_lfk_prem_holds {prob : SundanceProb} {factTerms : List (BitVec 32)}
    {pidBv : BitVec 64} {stepIdx : Nat} {M : Model (probToSig prob)}
    (hpidLt : pidBv.toNat < stepIdx) (hftLt : pidBv.toNat < factTerms.length)
    (hfi : (pidBv * 4#64).toNat / 4 = pidBv.toNat)
    (hneNone : BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)) ≠
      0xFFFFFFFF#64)
    (hftLtN : (BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat <
      prob.nodes.size)
    (hFacts : ∀ k < stepIdx,
      let raw := factTerms.getD k 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) :
    evalBoolNode (probToDag prob) M (defaultVarEnv M)
      (UInt32.ofNat (BitVec.setWidth 64
        (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat) := by
  have hgetD : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 =
      factTerms[(pidBv * 4#64).toNat / 4]'(by omega) := by
    simp only [hfi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hftLt, Option.getD_some]
  have hrawNe : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    rw [hgetD]; intro hE; apply hneNone; rw [hE]; rfl
  have hrawLt : (factTerms.getD pidBv.toNat 0xFFFFFFFF#32).toNat < prob.nodes.size := by
    rw [hgetD]
    have hsw : (BitVec.setWidth 64 (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
        (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)).toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    omega
  have htidEq : UInt32.ofNat (BitVec.setWidth 64
      (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
      UInt32.ofBitVec (factTerms.getD pidBv.toNat 0xFFFFFFFF#32) := by
    rw [hgetD]; apply u32_eq_of_toNat
    rw [u32_ofNat_toNat (by
      have := (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)).isLt
      rw [BitVec.toNat_setWidth]; omega)]
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  rw [htidEq]; exact hFacts pidBv.toNat hpidLt hrawNe hrawLt

private theorem justify_lfk_or_inline2_not {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob))
    {cur l0Bv l1Bv : BitVec 64} {nc : NodeRec}
    (hsz : prob.nodes.size < 2 ^ 32) (hcurLt : cur.toNat < prob.nodes.size)
    (hnc : prob.nodes[cur.toNat]? = some nc) (hoOr : nc.op = NodeOp.or.toUInt16)
    (har2 : nc.ar = .inline2) (hl0E : l0Bv.toNat = nc.a0.toNat) (hl1E : l1Bv.toNat = nc.a1.toNat)
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)) :
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l0Bv.toNat) ∧
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l1Bv.toNat) := by
  have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
  have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat := u32_ofNat_toNat (by omega)
  have ⟨h0, h1⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
    (by rwa [hcurU]) hoOr har2 hnot
  have hl0U : UInt32.ofNat l0Bv.toNat = nc.a0 :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl0E])
  have hl1U : UInt32.ofNat l1Bv.toNat = nc.a1 :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl1E])
  rw [hl0U, hl1U]; exact ⟨h0, h1⟩

private theorem justify_lfk_or_pooled_not {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (M : Model (probToSig prob)) {probBytes : List UInt8}
    {cur lkBv : BitVec 64} {nc : NodeRec} {k : Nat}
    (hsz : prob.nodes.size < 2 ^ 32) (hcurLt : cur.toNat < prob.nodes.size)
    (hnc : prob.nodes[cur.toNat]? = some nc) (hoOr : nc.op = NodeOp.or.toUInt16)
    (harP : nc.ar = .pooled) (hkLt : k < nc.a1.toNat)
    (hpk : prob.pool[nc.a0.toNat + k]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k))))
    (hlkR : lkBv.toNat = (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k))).toNat)
    (hlkLt : lkBv.toNat < prob.nodes.size)
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur.toNat)) :
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat lkBv.toNat) := by
  have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat := u32_ofNat_toNat (by omega)
  have hnpk := not_evalBoolNode_or_pooled hwf htyp M (defaultVarEnv M)
    (by rwa [hcurU]) hoOr harP hnot k hkLt _ hpk
  have hlkU : UInt32.ofNat lkBv.toNat =
      rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k)) :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hlkR])
  rwa [hlkU]

theorem sc_justify_lfk_hyp_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMatch : Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec) :
    ∀ xs m Q X, scJustifyLfkHypSpec xs m Q X →
      Func.wp Γ sc_justify_lfk_hyp_body xs m Q X := by
  rintro ⟨statePtr, soff, vmapPtr, nvAndSort, hypPtr, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, vmapBytes, hypBytes, factTerms, stepIdx, step, h, R,
     hstPtr, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt, hftLen, hsoffEq,
     hnvPos, hnvLe, hasLe, hvmLen, hhLen8, hhLen60, hhLenEq, hntLt, hhDec, hvmapOk, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_justify_lfk_hyp_body
  have hpv := ProbWireView.of_decode hprob
  have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  have hauxLe : cert.hdr.layout.auxOff ≤ certBytes.length := by have := hcv.aux_bound; omega
  have hcpLen : (certBytes.take cert.hdr.layout.auxOff).length = cert.hdr.layout.auxOff :=
    List.length_take_of_le hauxLe
  have hcpLen60 : (certBytes.take cert.hdr.layout.auxOff).length < 2 ^ 60 := by
    have := hcv.len_lt; omega
  have hstepIdx : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl hlt => exact hlt | inr hge => rw [Array.getElem?_eq_none hge] at hstepAt; cases hstepAt
  obtain ⟨step', hstepE, hwEnd, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepIdx
  rw [hstepAt, Option.some.injEq] at hstepE; subst step'
  have hstepB := hcv.step_bound
  have hstepOffAux : cert.hdr.layout.stepOff + 4 * cert.hdr.stepWords.toNat ≤
      cert.hdr.layout.auxOff := by have := (certLayout_bounds cert.hdr).2.2.2.2.2.2.1; omega
  let nVars := nvAndSort.toNat % 2 ^ 32
  let arithSort := nvAndSort.toNat / 2 ^ 32
  let JMem := fun m' =>
    (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m'
  have hret0 : ∀ m', JMem m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hJ2M : ∀ {m'}, JMem m' → (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      bytes hypPtr hypBytes ⋆ region scratchPtr (8 * nVars + 1024) ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) m' := fun hm' => by
    dsimp only [JMem] at hm'; framecalc using hm'
  have hJ2P : ∀ {m'}, JMem m' → ∃ Rp, (bytes st.probPtr probBytes ⋆ Rp) m' := fun hm' => by
    dsimp only [JMem] at hm'; exact ⟨_, by framecalc using hm'⟩
  have hhbEx : ∃ Rh, (bytes hypPtr hypBytes ⋆ Rh) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rh, hhbMem⟩ := hhbEx
  sym =>
    ftactic =>
      refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 0 + 8 ≤ _; omega) ?_
      have hh0R := rd64Bv64_eq_rd64Bs_of_off hypBytes (0 : BitVec 64) 0 rfl
      generalize hgh0 : rd64Bv64 hypBytes (0 : BitVec 64).toNat = hhdr0
      rw [hgh0] at hh0R; clear hgh0
      refine wp_join_grp_mem (fun _ => True) ?_ ?_
    · -- After constant tautology check: load state, check premises, then check concl OR chain
      ftactic =>
        rintro ⟨⟩ _
        clear hhbMem Rh
        obtain ⟨Rst, hmC⟩ := sundanceStateAt_cells (m := mem) (by framecalc using hm)
        obtain ⟨Rpb, hpbMem⟩ := hJ2P hm
        have hcpEx : ∃ Rcp, (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ Rcp) mem :=
          ⟨_, by framecalc using hm⟩
        obtain ⟨Rcp, hcpMem⟩ := hcpEx
      fsteps_nogrp
      ftactic =>
        refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
        refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
        have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
          (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
        have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
          (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
        generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (2 : BitVec 64).toNat) = nodeOff
        generalize hgpo : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (3 : BitVec 64).toNat) = poolOff
        rw [hgno] at hnoEq; rw [hgpo] at hpoEq; clear hgno hgpo
        change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
        change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
      fsteps_nogrp
      ftactic =>
        have hso4 : (soff + 4#64).toNat = soff.toNat + 4 := by
          rw [BitVec.toNat_add]; change (soff.toNat + 4) % 2 ^ 64 = _; omega
        refine wp_rd32_at hRd32 hcpMem hcpLen60
          (by change (soff + 4#64).toNat + 4 ≤ _; rw [hso4, hcpLen]; omega) ?_
      fsteps_nogrp
      ftactic =>
        have hso8 : (soff + 8#64).toNat = soff.toNat + 8 := by
          rw [BitVec.toNat_add]; change (soff.toNat + 8) % 2 ^ 64 = _; omega
        refine wp_rd32_at hRd32 hcpMem hcpLen60
          (by change (soff + 8#64).toNat + 4 ≤ _; rw [hso8, hcpLen]; omega) ?_
        have hconclE : (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
            (soff + 4#64).toNat).toNat = step.hdr.concl.toNat := by
          rw [hso4, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
            show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff
              stepIdx + 4 = cert.hdr.layout.stepOff + (stepWordOff certBytes
                cert.hdr.layout.stepOff stepIdx + 1) * 4 by omega, ← hconclW]
        have hnpE : (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
            (soff + 8#64).toNat).toNat = step.hdr.nPrem.toNat := by
          rw [hso8, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
            show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff
              stepIdx + 8 = cert.hdr.layout.stepOff + (stepWordOff certBytes
                cert.hdr.layout.stepOff stepIdx + 2) * 4 by omega, ← hnpW]
        generalize hgc : rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 4).toNat = conclBv
        generalize hgnp : rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 8).toNat = npBv
        change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 4).toNat).toNat = _
          at hconclE
        change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff) (soff + 8).toNat).toNat = _ at hnpE
        rw [hgc] at hconclE; rw [hgnp] at hnpE; clear hgc hgnp
      fsteps_nogrp
      ftactic =>
        have hnvBv : (nvAndSort &&& 0xFFFFFFFF#64).toNat = nVars := bv64_and_u32_toNat nvAndSort
        have hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort :=
          bv64_shr32_toNat nvAndSort
        -- Premise loop `p = 0 .. np - 1`
        refine wp_loop_inv (ts := [i64])
          (JustifyLfkPremInv st cert probBytes certBytes vmapBytes hypBytes factTerms
            vmapPtr hypPtr scratchPtr nVars step.hdr.nPrem.toNat R)
          (fun (p, ()) _ => step.hdr.nPrem.toNat - p.toNat) ?_ ?_
      · ftactic => rintro Jp hJp; simp only [wp]
        exact hJp (0#64, ()) mem ⟨Nat.zero_le _, hm⟩
      · ftactic =>
          rintro Jp ⟨p, ⟨⟩⟩ mlP ⟨hpLe, hmP⟩ ihP
          try dsimp only [Blocks.get]
          refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun hpGe => ?_)
        · tactic =>
            have hpLt' : p.toNat < step.hdr.nPrem.toNat := by omega
            have hpo : (soff + (4#64 + p) * 4#64).toNat = soff.toNat + 4 * (4 + p.toNat) := by
              bv_omega
            have hcpP : ∃ Rcp',
                (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ Rcp') mlP :=
              ⟨_, by framecalc using hmP⟩
            obtain ⟨Rcp', hcpMemP⟩ := hcpP
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_rd32_at hRd32 hcpMemP hcpLen60
                  (by change (soff + (4#64 + p) * 4#64).toNat + 4 ≤ _
                      rw [hpo, hcpLen]; omega) ?_
                have hpidW := hpremW p.toNat hpLt'
                have hpidE : (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                    (soff + (4#64 + p) * 4#64).toNat).toNat =
                    (step.prems[p.toNat]'(by omega)).toNat := by
                  rw [hpo, rd32Bv64_toNat, rd32Bs_take_eq (by omega), hsoffEq,
                    show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes
                      cert.hdr.layout.stepOff stepIdx + 4 * (4 + p.toNat) =
                      cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff
                        stepIdx + 4 + p.toNat) * 4 by omega]
                  rw [Array.getElem?_eq_getElem (by omega : p.toNat < step.prems.size),
                    Option.some.injEq] at hpidW
                  rw [hpidW]
                generalize hgpid : rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                  (soff + (4 + p) * 4).toNat = pidBv
                change (rd32Bv64 (certBytes.take cert.hdr.layout.auxOff)
                  (soff + (4 + p) * 4).toNat).toNat = _ at hpidE
                rw [hgpid] at hpidE; clear hgpid
                have hpidLt : pidBv.toNat < stepIdx := by
                  have hmem : step.prems[p.toNat]'(by omega) ∈ step.prems.toList :=
                    Array.mem_toList_iff.mpr (Array.getElem_mem _)
                  have := (hcdag.2.2.1 stepIdx hstepIdx step hstepAt).2.2 _ hmem; omega
                have hftLt : pidBv.toNat < factTerms.length := by omega
                have hstLt30 := hcv.steps_size_lt
              fsteps_nogrp
              ftactic =>
                have hfi : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
                  rw [bv64_mul4_toNat_fast (by omega)]; omega
                refine wp_join_grp (fun _ m' => JMem m') ?_ ?_
              · ftactic => rintro ⟨⟩ m' hm'
                fsteps_nogrp
                · tactic =>
                    have hpn : (p + 1#64).toNat = p.toNat + 1 := bv64_toNat_add_one (by omega)
                    change step.hdr.nPrem.toNat - (p + 1#64).toNat <
                      step.hdr.nPrem.toNat - p.toNat; omega
                · tactic =>
                    have hpn : (p + 1#64).toNat = p.toNat + 1 := bv64_toNat_add_one (by omega)
                    exact ⟨by change (p + 1#64).toNat ≤ _; omega, hm'⟩
              · tactic =>
                  rintro Jf hJf
                  have htagPos := bv64_tag_pack_pos hasBv hnvBv hasLe hnvLe
                  refine wp_let_cmp_ne_imm_split (fun hneNone => ?_)
                    (fun _ => by simp only [wp]; exact hJf () mlP hmP)
                  obtain ⟨Rst', hmCP⟩ := sundanceStateAt_cells (m := mlP) (by framecalc using hmP)
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic => try exact hmP
                    ftactic =>
                      clear hmCP Rst'
                      have hftLtN : (BitVec.setWidth 64
                          (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat <
                          prob.nodes.size := by
                        have hlt :
                            (factTerms[pidBv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat %
                            2 ^ 64 < st.nProbNodes.toNat := by assumption
                        have heqIdx : (pidBv * 4#64).toNat / 4 =
                            pidBv.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 := by
                          rw [BitVec.toNat_mul]; rfl
                        simp only [BitVec.toNat_setWidth, heqIdx]; omega
                      refine wp_match_lfk_atom_at hMatch (hJ2M hmP) hprob hwf htyp htagPos.1
                        htagPos.2.1 htagPos.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq hntLt
                        hhDec hftLtN hvmapOk fun rc m' h01 hm' hok => ?_
                      have hmP' : JMem m' := by dsimp only [JMem]; framecalc using hm'
                      refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_)
                        (fun _ => by simp only [wp]; exact hJf () m' hmP')
                      simp only [wp]
                      refine hQ 1#64 m' (Or.inr rfl) hmP' fun _ M _ hFacts _ => ?_
                      have hok' := hok hrc1 M (defaultVarEnv M)
                      simp only [↓reduceIte] at hok'
                      exact hok' (justify_lfk_prem_holds hpidLt hftLt hfi hneNone hftLtN hFacts)
        · tactic =>
            -- Conclusion OR-chain loop `budget = 1024`
            clear hcpMem hpbMem Rpb Rcp
            have htagNeg := bv64_tag_pack_neg hasBv hnvBv hasLe hnvLe
            refine wp_loop_inv (ts := [i64, i64])
              (JustifyLfkOrInv st prob cert probBytes certBytes vmapBytes hypBytes factTerms
                vmapPtr hypPtr scratchPtr nVars step.hdr.concl R)
              (fun (_, b, ()) _ => b.toNat) ?_ ?_
            · rintro Jo hJo; simp only [wp]
              refine hJo (conclBv, 1024#64, ()) mlP ⟨by omega, hmP, fun M hnc => ?_⟩
              have hcU : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
                u32_eq_of_toNat (by rw [u32_ofNat_toNat (by have := hpv.nNodes_lt; omega), hconclE])
              rwa [hcU]
            · rintro Jo ⟨cur, budget, ⟨⟩⟩ mlO ⟨hcurLt, hmO, hcurNot⟩ ihO
              try dsimp only [Blocks.get]
              refine wp_let_cmp_ugt_imm_split (fun hbPos => ?_)
                (fun _ => by simp only [wp]; exact hret0 mlO hmO)
              have hbPos' : 0 < budget.toNat := by
                change (0#64).toNat < budget.toNat at hbPos; change 0 < budget.toNat at hbPos
                exact hbPos
              have hb1 : (budget - 1#64).toNat = budget.toNat - 1 := by
                rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + budget.toNat) % 2 ^ 64 = _; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  have htagN := bv64_tag_pack_neg hasBv hnvBv hasLe hnvLe
                  refine wp_match_lfk_atom_at hMatch (hJ2M hmO) hprob hwf htyp htagN.1 htagN.2.1
                    htagN.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq hntLt hhDec hcurLt
                    hvmapOk fun rcC mlO1 h01 hm1 hokC => ?_
                  have hmO1 : JMem mlO1 := by dsimp only [JMem]; framecalc using hm1
                  refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
                  · simp only [wp]
                    refine hQ 1#64 mlO1 (Or.inr rfl) hmO1 fun _ M _ _ hnc => ?_
                    have hk := hokC hrc1 M (defaultVarEnv M)
                    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
                    exact hk (hcurNot M hnc)
                  · obtain ⟨nc, hnc, hnc0, hnc1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
                    obtain ⟨R1, hpbMem1⟩ := hJ2P hmO1
                    have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur) (k := 8#64)
                      (by bv_omega)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_rd32_at hRd32 hpbMem1 hplen60
                          (by change (nodeOff + cur * 16#64 + 8#64).toNat + 4 ≤ _
                              rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
                        have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16#64 + 8#64)
                          (by rw [hnr8]; change _ + _ + 8 = _; omega) hncop
                        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16#64 + 8#64)
                          (by rw [hnr8]; change _ + _ + 8 = _; omega) hncar
                        generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
                        change (rd32Bv64 probBytes
                          (nodeOff + cur * 16 + 8).toNat &&& 65535#64).toNat = _ at hopE
                        change (rd32Bv64 probBytes
                          (nodeOff + cur * 16 + 8).toNat >>> (16 : BitVec 64)).toNat = _ at harE
                        rw [hgw] at hopE harE; clear hgw
                      fsteps_nogrp
                      all_goals ftactic => try exact hret0 mlO1 hmO1
                      · -- inline2 OR
                        ftactic =>
                          have hoOr : nc.op = NodeOp.or.toUInt16 :=
                            u16_eq_of_toNat (by
                              have h10 : w2Bv &&& 65535#64 = 10#64 := by assumption
                              rw [← hopE, h10]; rfl)
                          have har2 : nc.ar = .inline2 :=
                            (arityCode_eq_of_u16_eq (by
                              have h2 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
                              rw [← harE, h2]; rfl)).2.1 rfl
                          have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
                          have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := cur)
                            (by bv_omega)
                          refine wp_rd32_at hRd32 hpbMem1 hplen60
                            (by change (nodeOff + cur * 16#64).toNat + 4 ≤ _
                                rw [hnr0]; omega) ?_
                          have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16#64)
                            (by rw [hnr0]; omega) hnc0
                          generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
                          change (rd32Bv64 probBytes (nodeOff + cur * 16).toNat).toNat = _ at hl0E
                          rw [hgl0] at hl0E; clear hgl0
                          refine wp_match_lfk_atom_at hMatch (hJ2M hmO1) hprob hwf htyp htagNeg.1
                            htagNeg.2.1 htagNeg.2.2 hnvPos hnvLe hvmLen hhLen8 hhLen60 hhLenEq
                            hntLt hhDec (by rw [hl0E]; omega) hvmapOk
                            fun rc0 mlO2 h01 hm2 hok0 => ?_
                          have hmO2 : JMem mlO2 := by dsimp only [JMem]; framecalc using hm2
                          refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
                          · simp only [wp]
                            refine hQ 1#64 mlO2 (Or.inr rfl) hmO2 fun _ M _ _ hncM => ?_
                            have ha1B : (BitVec.ofNat 64 nc.a1.toNat).toNat = nc.a1.toNat := by
                              rw [BitVec.toNat_ofNat]
                              exact Nat.mod_eq_of_lt (Nat.lt_trans nc.a1.toBitVec.isLt (by decide))
                            have hnl0 := (justify_lfk_or_inline2_not
                              (l1Bv := BitVec.ofNat 64 nc.a1.toNat) hwf htyp M hpv.nNodes_lt
                              hcurLt hnc hoOr har2 hl0E ha1B (hcurNot M hncM)).1
                            have hk := hok0 hrc1 M (defaultVarEnv M)
                            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
                            exact hk hnl0
                          · obtain ⟨R2, hpbMem2⟩ := hJ2P hmO2
                            have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur)
                              (k := 4#64) (by bv_omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_rd32_at hRd32 hpbMem2 hplen60
                                  (by change (nodeOff + cur * 16#64 + 4#64).toNat + 4 ≤ _
                                      rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                                have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16#64 + 4#64)
                                  (by rw [hnr4]; change _ + _ + 4 = _; omega) hnc1
                                generalize hgl1 :
                                  rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = l1Bv
                                change (rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat).toNat = _
                                  at hl1E
                                rw [hgl1] at hl1E; clear hgl1
                              fsteps_nogrp
                              · tactic => change (budget - 1#64).toNat < budget.toNat; omega
                              · tactic =>
                                  exact ⟨by rw [hl1E]; omega, hmO2, fun M hncM =>
                                    (justify_lfk_or_inline2_not hwf htyp M hpv.nNodes_lt hcurLt
                                      hnc hoOr har2 hl0E hl1E (hcurNot M hncM)).2⟩
                      · -- pooled OR
                        ftactic =>
                          have hoOr : nc.op = NodeOp.or.toUInt16 :=
                            u16_eq_of_toNat (by
                              have h10 : w2Bv &&& 65535#64 = 10#64 := by assumption
                              rw [← hopE, h10]; rfl)
                          have harP : nc.ar = .pooled :=
                            (arityCode_eq_of_u16_eq (by
                              have h3 : w2Bv >>> (16 : BitVec 64) = 3#64 := by assumption
                              rw [← harE, h3]; rfl)).2.2.1 rfl
                          have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
                          have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := cur)
                            (by bv_omega)
                          have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := cur)
                            (k := 4#64) (by bv_omega)
                          refine wp_rd32_at hRd32 hpbMem1 hplen60
                            (by change (nodeOff + cur * 16#64).toNat + 4 ≤ _
                                rw [hnr0]; omega) ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_rd32_at hRd32 hpbMem1 hplen60
                                (by change (nodeOff + cur * 16#64 + 4#64).toNat + 4 ≤ _
                                    rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
                              have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16#64)
                                (by rw [hnr0]; omega) hnc0
                              have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16#64 + 4#64)
                                (by rw [hnr4]; change _ + _ + 4 = _; omega) hnc1
                              generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
                              generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat =
                                lenBv
                              change (rd32Bv64 probBytes (nodeOff + cur * 16).toNat).toNat = _
                                at hpoE
                              change (rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat).toNat = _
                                at hlnE
                              rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
                              refine wp_loop_inv (ts := [i64])
                                (fun (k, ()) ml => k.toNat ≤ nc.a1.toNat ∧ JMem ml)
                                (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
                            · ftactic => rintro Jk hJk; simp only [wp]
                              exact hJk (0#64, ()) mlO1 ⟨Nat.zero_le _, hmO1⟩
                            · ftactic =>
                                rintro Jk ⟨k, ⟨⟩⟩ mlK ⟨hkLe, hmK⟩ ihK
                                try dsimp only [Blocks.get]
                                refine wp_let_cmp_ult_split (fun hkLt => ?_)
                                  (fun _ => by simp only [wp]; exact hret0 mlK hmK)
                              tactic =>
                                have hkLt' : k.toNat < nc.a1.toNat := by omega
                                have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
                                obtain ⟨RK, hpbMemK⟩ := hJ2P hmK
                                have hpO := bv64_add_add_mul4_toNat_fast (b := poolOff) (p := poBv)
                                  (k := k) (by bv_omega)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_rd32_at hRd32 hpbMemK hplen60
                                      (by change (poolOff + (poBv + k) * 4#64).toNat + 4 ≤ _
                                          rw [hpO]; omega) ?_
                                    have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                                      (poolOff + (poBv + k) * 4#64)
                                      (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat))
                                      (by rw [hpO]; omega)
                                    generalize hglk : rd32Bv64 probBytes
                                      (poolOff + (poBv + k) * 4).toNat = lkBv
                                    change (rd32Bv64 probBytes
                                      (poolOff + (poBv + k) * 4).toNat).toNat = _ at hlkR
                                    rw [hglk] at hlkR; clear hglk
                                    have hlkLt : lkBv.toNat < prob.nodes.size := by
                                      have hlt := pooled_child_lt hwf hcurLt hnc harP
                                        (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt' hpk
                                      omega
                                    refine wp_match_lfk_atom_at hMatch (hJ2M hmK) hprob hwf htyp
                                      htagNeg.1 htagNeg.2.1 htagNeg.2.2 hnvPos hnvLe hvmLen hhLen8
                                      hhLen60 hhLenEq hntLt hhDec hlkLt hvmapOk
                                      fun rcK mlK1 h01 hmK1 hokK => ?_
                                    have hmK1' : JMem mlK1 := by
                                      dsimp only [JMem]; framecalc using hmK1
                                    refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
                                    · simp only [wp]
                                      refine hQ 1#64 mlK1 (Or.inr rfl) hmK1' fun _ M _ _ hncM => ?_
                                      have hk := hokK hrc1 M (defaultVarEnv M)
                                      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hk
                                      exact hk (justify_lfk_or_pooled_not hwf htyp M hpv.nNodes_lt
                                        hcurLt hnc hoOr harP hkLt' hpk hlkR hlkLt (hcurNot M hncM))
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hkn := bv64_toNat_add_one (x := k) (by omega)
                                            change nc.a1.toNat - (k + 1#64).toNat <
                                              nc.a1.toNat - k.toNat; omega
                                        · tactic =>
                                            have hkn := bv64_toNat_add_one (x := k) (by omega)
                                            exact ⟨by change (k + 1#64).toNat ≤ _; omega, hmK1'⟩
    · -- Constant tautology check: `if ((hhdr0 & 0xFF) == 1 && (hhdr0 >> 8) == 1)`
      ftactic => rintro Jc0 hJc0
      fsteps_nogrp
      all_goals ftactic => try exact trivial
      ftactic =>
        have h1 : hhdr0 &&& 255#64 = 1#64 := by assumption
        have h2 : hhdr0 >>> (8 : BitVec 64) = 1#64 := by assumption
        have hnt1 : (rd64Bs hypBytes 0).toNat / 256 = 1 := by
          have : (hhdr0 >>> (8 : BitVec 64)).toNat = 1 := by rw [h2]; rfl
          rw [bv64_shr8_toNat, hh0R] at this; exact this
        have hhLen24 : hypBytes.length = 24 := by
          rw [hhLenEq, Nat.mod_eq_of_lt hntLt, hnt1]
        refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 8 + 8 ≤ _; omega) ?_
        refine wp_rd64_imm hRd64 hhbMem hhLen60 (by change 16 + 8 ≤ _; omega) ?_
        have htvR := rd64Bv64_eq_rd64Bs_of_off hypBytes (8 : BitVec 64) 8 rfl
        have htcR := rd64Bv64_eq_rd64Bs_of_off hypBytes (16 : BitVec 64) 16 rfl
        generalize hgtv : rd64Bv64 hypBytes (8 : BitVec 64).toNat = tv0Bv
        generalize hgtc : rd64Bv64 hypBytes (16 : BitVec 64).toNat = tc0Bv
        rw [hgtv] at htvR; rw [hgtc] at htcR; clear hgtv hgtc
      fsteps_nogrp
      all_goals ftactic => try exact trivial
      tactic =>
        exact hQ 1#64 mem (Or.inr rfl) hm fun _ M _ _ _ =>
          justify_lfk_const_taut_ok hh0R htvR htcR hntLt hhDec h1 h2
            (by assumption) (by assumption) M

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
