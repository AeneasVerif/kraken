/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate4
import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: DAG Node Type Checkers Part 2 (`HelpersValidate4b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the top-level
DAG typing checkers of `Sundance/Check/Validate.lean`:
- `sc_check_pooled_typed`
- `sc_check_node_typed_one`
- `sc_check_prob_typed`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem wp_let_cmp_ult_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hge : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hge (by bv_omega)

private theorem wp_ret_cmp3_vvv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c d e f : BitVec 64} (h0 : Q (0#64, ()) m)
    (h1 : a = b → c = d → e = f → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var c, Arg.var d, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2)
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var e, Arg.var f, ())) fun ⟨c3,
                  ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
                (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0
    · tactic => exact h0

private theorem wp_if_op_or4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op x1 x2 x3 x4 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4 → wp Γ Q X eT m)
    (hF : op ≠ x1 → op ≠ x2 → op ≠ x3 → op ≠ x4 → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eT) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J ())
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x2, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J ())
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x3,
                  ())) fun ⟨c3, ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J ())
                    (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x4,
                      ())) fun ⟨c4, ⟨⟩⟩ =>
                      .jnz (Arg.var c4) (.jump J ()) eF))))) m := by
  refine wp_join_grp_mem (fun _ => op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4)
    (fun _ h => hT h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
    · tactic => exact hF (by assumption) (by assumption) (by assumption) (by assumption)

private theorem wp_if_op_or5 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op x1 x2 x3 x4 x5 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4 ∨ op = x5 → wp Γ Q X eT m)
    (hF : wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eT) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J ())
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x2, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J ())
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x3,
                  ())) fun ⟨c3, ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J ())
                    (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x4,
                      ())) fun ⟨c4, ⟨⟩⟩ =>
                      .jnz (Arg.var c4) (.jump J ())
                        (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x5,
                          ())) fun ⟨c5, ⟨⟩⟩ =>
                          .jnz (Arg.var c5) (.jump J ()) eF)))))) m := by
  refine wp_join_grp_mem (fun _ => op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4 ∨ op = x5)
    (fun _ h => hT h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (by assumption))))
    · tactic => exact hF

private theorem bv64_and1_eq1_of_ne0 {x : BitVec 64} (h1 : ¬ (x &&& 1#64) = 0#64) :
    (x &&& 1#64) = 1#64 := by
  have hm : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq; rw [hm]
  have hne : x.toNat % 2 ≠ 0 := fun hz => h1 (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
  change x.toNat % 2 = 1; omega

private theorem pooled_3kids {prob : SundanceProb} {probBytes : List UInt8}
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) {i : Nat} {nd : NodeRec}
    (hiLt : i < prob.nodes.size) (hnd : prob.nodes[i]? = some nd)
    (har : nd.ar = .pooled) (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (ha13 : nd.a1.toNat = 3) :
    let p0 := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)
    let p1 := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1))
    let p2 := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 2))
    prob.pool[nd.a0.toNat]? = some p0 ∧
    prob.pool[nd.a0.toNat + 1]? = some p1 ∧
    prob.pool[nd.a0.toNat + 2]? = some p2 ∧
    p0.toNat < prob.nodes.size ∧ p1.toNat < prob.nodes.size ∧ p2.toNat < prob.nodes.size := by
  have hp0 := hv.pool_get nd.a0.toNat (by omega)
  have hp1 := hv.pool_get (nd.a0.toNat + 1) (by omega)
  have hp2 := hv.pool_get (nd.a0.toNat + 2) (by omega)
  refine ⟨hp0, hp1, hp2, ?_, ?_, ?_⟩
  · exact Nat.lt_trans (probDagWf_pooled_child_lt' hwf hiLt hnd har hpb (k := 0) (by omega)
      (by simpa using hp0)) hiLt
  · exact Nat.lt_trans
      (probDagWf_pooled_child_lt' hwf hiLt hnd har hpb (k := 1) (by omega) hp1) hiLt
  · exact Nat.lt_trans
      (probDagWf_pooled_child_lt' hwf hiLt hnd har hpb (k := 2) (by omega) hp2) hiLt

private theorem rd32_bv_eq {bs : List UInt8} {off : BitVec 64} {n val : Nat}
    (hoff : off.toNat = n) (hval : (rd32Bs bs n).toNat = val) :
    (rd32Bv64 bs off.toNat).toNat = val := by
  rw [rd32Bv64_toNat, hoff, hval]

private theorem rd32_bv_u32_eq {bs : List UInt8} {off : BitVec 64} {n : Nat} {val : UInt32}
    (hoff : off.toNat = n) (hval : val = rd32Bs bs n) :
    (rd32Bv64 bs off.toNat).toNat = val.toNat := by
  rw [rd32Bv64_toNat, hoff, ← hval]

private theorem pooled_post_bool4 {prob : SundanceProb} {nd : NodeRec} {sr' : SortRec}
    {a0Bv a1Bv opBv rkindBv : BitVec 64}
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat)
    (hrk : rkindBv = 0#64) (himp : opBv = 12#64 → 2 ≤ nd.a1.toNat)
    (hbo : opBv = 9#64 ∨ opBv = 10#64 ∨ opBv = 11#64 ∨ opBv = 12#64)
    (hrcOk : ∀ k < a1Bv.toNat, ∃ pk, prob.pool[a0Bv.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
      ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind.toUInt32.toNat = 0) :
    ProbPooledTyped prob nd sr' := by
  refine ⟨hpb, ?_⟩
  have hkrB := sortKind_eq_bool (by rw [← hrkBv, hrk]; rfl)
  have hallB : ∀ k < nd.a1.toNat,
      ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
      ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bool := by
    intro k hk; have := hrcOk k (by omega); rw [ha0Bv] at this
    obtain ⟨pk, hpk, ck, hck, sk, hsk, hsk0⟩ := this
    exact ⟨pk, hpk, ck, hck, sk, hsk, sortKind_eq_bool hsk0⟩
  rcases hbo with h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .and (by rw [← hopBv, h]; rfl)]; exact ⟨hkrB, hallB⟩
  · rw [nodeOp_ofUInt16?_of_toNat .or (by rw [← hopBv, h]; rfl)]; exact ⟨hkrB, hallB⟩
  · rw [nodeOp_ofUInt16?_of_toNat .xor (by rw [← hopBv, h]; rfl)]; exact ⟨hkrB, hallB⟩
  · rw [nodeOp_ofUInt16?_of_toNat .implies (by rw [← hopBv, h]; rfl)]; exact ⟨himp h, hkrB, hallB⟩

private theorem pooled_post_eq2 {prob : SundanceProb} {nd c0 : NodeRec} {sr' : SortRec}
    {p0 : UInt32} {a0Bv a1Bv opBv rkindBv cs0Bv : BitVec 64}
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size) (ha1Ge2 : 2 ≤ nd.a1.toNat)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat)
    (hrk : rkindBv = 0#64) (hs0 : cs0Bv.toNat = c0.sortId.toNat)
    (hp0 : prob.pool[nd.a0.toNat]? = some p0) (hc0 : prob.nodes[p0.toNat]? = some c0)
    (heq : opBv = 13#64 ∨ opBv = 14#64)
    (hrcOk : ∀ k < a1Bv.toNat, ∃ pk, prob.pool[a0Bv.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId.toNat = cs0Bv.toNat) :
    ProbPooledTyped prob nd sr' := by
  refine ⟨hpb, ?_⟩
  have hkrB := sortKind_eq_bool (by rw [← hrkBv, hrk]; rfl)
  have hallS : ∀ k < nd.a1.toNat,
      ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId = c0.sortId := by
    intro k hk; have := hrcOk k (by omega); rw [ha0Bv, hs0] at this
    obtain ⟨pk, hpk, ck, hck, hsidC⟩ := this; exact ⟨pk, hpk, ck, hck, u32_eq_of_toNat hsidC⟩
  rcases heq with h | h
  · rw [nodeOp_ofUInt16?_of_toNat .eq (by rw [← hopBv, h]; rfl)]
    exact ⟨ha1Ge2, hkrB, p0, c0, hp0, hc0, hallS⟩
  · rw [nodeOp_ofUInt16?_of_toNat .distinct (by rw [← hopBv, h]; rfl)]
    exact ⟨ha1Ge2, hkrB, p0, c0, hp0, hc0, hallS⟩

private theorem pooled_post_arith4 {prob : SundanceProb} {nd : NodeRec} {sr' : SortRec}
    {a0Bv a1Bv opBv rkindBv want : BitVec 64}
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat)
    (hrk : rkindBv = want)
    (hwant : (want = 1#64 ∧ (opBv = 34#64 ∨ opBv = 36#64)) ∨
      (want = 2#64 ∧ (opBv = 53#64 ∨ opBv = 55#64)))
    (hrcOk : ∀ k < a1Bv.toNat, ∃ pk, prob.pool[a0Bv.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
      ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind.toUInt32.toNat = want.toNat) :
    ProbPooledTyped prob nd sr' := by
  refine ⟨hpb, ?_⟩
  rcases hwant with ⟨rfl, hInt⟩ | ⟨rfl, hReal⟩
  · have hkrI := sortKind_eq_int (by rw [← hrkBv, hrk]; rfl)
    have hallI : ∀ k < nd.a1.toNat,
        ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .int := by
      intro k hk; have := hrcOk k (by omega); rw [ha0Bv] at this
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hsk1⟩ := this
      exact ⟨pk, hpk, ck, hck, sk, hsk, sortKind_eq_int hsk1⟩
    rcases hInt with h | h
    · rw [nodeOp_ofUInt16?_of_toNat .intAdd (by rw [← hopBv, h]; rfl)]; exact ⟨hkrI, hallI⟩
    · rw [nodeOp_ofUInt16?_of_toNat .intMul (by rw [← hopBv, h]; rfl)]; exact ⟨hkrI, hallI⟩
  · have hkrR := sortKind_eq_real (by rw [← hrkBv, hrk]; rfl)
    have hallR : ∀ k < nd.a1.toNat,
        ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .real := by
      intro k hk; have := hrcOk k (by omega); rw [ha0Bv] at this
      obtain ⟨pk, hpk, ck, hck, sk, hsk, hsk2⟩ := this
      exact ⟨pk, hpk, ck, hck, sk, hsk, sortKind_eq_real hsk2⟩
    rcases hReal with h | h
    · rw [nodeOp_ofUInt16?_of_toNat .realAdd (by rw [← hopBv, h]; rfl)]; exact ⟨hkrR, hallR⟩
    · rw [nodeOp_ofUInt16?_of_toNat .realMul (by rw [← hopBv, h]; rfl)]; exact ⟨hkrR, hallR⟩

private theorem pooled_post_bv5 {prob : SundanceProb} {nd : NodeRec} {sr' : SortRec}
    {a0Bv a1Bv opBv sidBv rkindBv : BitVec 64}
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size) (ha1Ge1 : 1 ≤ nd.a1.toNat)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hsidBv : sidBv.toNat = nd.sortId.toNat)
    (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat) (hrk : rkindBv = 3#64)
    (hbv : opBv = 67#64 ∨ opBv = 68#64 ∨ opBv = 69#64 ∨ opBv = 73#64 ∨ opBv = 75#64)
    (hrcOk : ∀ k < a1Bv.toNat, ∃ pk, prob.pool[a0Bv.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId.toNat = sidBv.toNat) :
    ProbPooledTyped prob nd sr' := by
  refine ⟨hpb, ?_⟩
  have hkrBv := sortKind_eq_bv (by rw [← hrkBv, hrk]; rfl)
  have hallS : ∀ k < nd.a1.toNat,
      ∃ pk, prob.pool[nd.a0.toNat + k]? = some pk ∧
      ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId = nd.sortId := by
    intro k hk; have := hrcOk k (by omega); rw [ha0Bv, hsidBv] at this
    obtain ⟨pk, hpk, ck, hck, hsidC⟩ := this; exact ⟨pk, hpk, ck, hck, u32_eq_of_toNat hsidC⟩
  rcases hbv with h | h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .bvand (by rw [← hopBv, h]; rfl)]; exact ⟨ha1Ge1, hkrBv, hallS⟩
  · rw [nodeOp_ofUInt16?_of_toNat .bvor (by rw [← hopBv, h]; rfl)]; exact ⟨ha1Ge1, hkrBv, hallS⟩
  · rw [nodeOp_ofUInt16?_of_toNat .bvxor (by rw [← hopBv, h]; rfl)]; exact ⟨ha1Ge1, hkrBv, hallS⟩
  · rw [nodeOp_ofUInt16?_of_toNat .bvadd (by rw [← hopBv, h]; rfl)]; exact ⟨ha1Ge1, hkrBv, hallS⟩
  · rw [nodeOp_ofUInt16?_of_toNat .bvmul (by rw [← hopBv, h]; rfl)]; exact ⟨ha1Ge1, hkrBv, hallS⟩

private theorem sc_check_pooled_arrayStore_wp {Γ : Env}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {Q : Post [i64]} {X : XPost} {probPtr i sortOff nodeOff poolOff : BitVec 64}
    {a0Bv a1Bv opBv sidBv rkindBv : BitVec 64}
    {prob : SundanceProb} {probBytes : List UInt8} {nd : NodeRec} {sr' : SortRec}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hiLt : i.toNat < prob.nodes.size) (hnd : prob.nodes[i.toNat]? = some nd)
    (har : nd.ar = ArityCode.pooled) (hsidLt : nd.sortId.toNat < prob.sorts.size)
    (hsr' : prob.sorts[nd.sortId.toNat]? = some sr')
    (hsrA : sr'.a = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8))
    (hso : sortOff.toNat = prob.hdr.layout.sortOff) (hno : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpo : poolOff.toNat = prob.hdr.layout.poolOff)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hsidBv : sidBv.toNat = nd.sortId.toNat)
    (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat)
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (hop : opBv = 129#64) (ha1 : a1Bv = 3#64) (hrk : rkindBv = 4#64)
    (hQ : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbPooledTyped prob nd sr') → Q (rc, ()) mem) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (Arg.var a0Bv, Arg.imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p.fst, ())) fun p =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p.fst, ())
         fun p =>
       .let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.imm 1, ())) fun p_1 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_1.fst, Arg.imm 4, ())) fun p_2 =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p_2.fst, ())) fun p_3 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_3.fst, ())
         fun p_4 =>
       .let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.imm 2, ())) fun p_5 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p_6.fst, ())) fun p_7 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_7.fst, ())
         fun p_8 =>
       .let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 16, ())) fun p =>
       .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var p.fst, ())) fun p =>
       .let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 12, ())) fun p =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p.fst, ())
         fun p =>
       .let_ (Op.mk (.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_9 =>
       .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var p_9.fst, ())) fun p_10 =>
       .let_ (Op.mk (.add i64) (Arg.var p_10.fst, Arg.imm 12, ())) fun p_11 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_11.fst, ())
         fun p_12 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_8.fst, Arg.imm 16, ())) fun p_13 =>
       .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var p_13.fst, ())) fun p_14 =>
       .let_ (Op.mk (.add i64) (Arg.var p_14.fst, Arg.imm 12, ())) fun p_15 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_15.fst, ())
         fun p_16 =>
       .let_ (Op.mk (.mul i64) (Arg.var sidBv, Arg.imm 16, ())) fun p_17 =>
       .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p_17.fst, ())) fun p_18 =>
       .let_ (Op.mk (.add i64) (Arg.var p_18.fst, Arg.imm 8, ())) fun p_19 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_19.fst, ())
         fun p_20 =>
       .let_ (Op.mk (.mul i64) (Arg.var sidBv, Arg.imm 16, ())) fun p_21 =>
       .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p_21.fst, ())) fun p_22 =>
       .let_ (Op.mk (.add i64) (Arg.var p_22.fst, Arg.imm 12, ())) fun p_23 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_23.fst, ())
         fun p_24 =>
       .group (sig := [[i64]])
         (fun _ => .cons (fun (p : Tup Val [i64]) => .ret (Arg.var p.fst, ())) .nil) fun Js =>
       .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p.fst, Arg.var sidBv, ())) fun p =>
       .jnz (Arg.var p.fst)
         (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_12.fst, Arg.var p_20.fst, ()))
            fun p =>
          .jnz (Arg.var p.fst)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide))
               (Arg.var p_16.fst, Arg.var p_24.fst, ())) fun p =>
             .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 1, ())) (.jump Js.fst (Arg.imm 0, ())))
            (.jump Js.fst (Arg.imm 0, ())))
         (.jump Js.fst (Arg.imm 0, ()))) mem := by
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have ha13 : nd.a1.toNat = 3 := by rw [← ha1Bv, ha1]; rfl
  have hsrB := prob_sort_b_eq hprob hsidLt hsr'
  obtain ⟨hp0, hp1, hp2, hc0Lt, hc1Lt, hc2Lt⟩ :=
    pooled_3kids hv hwf hiLt hnd har hpb ha13
  obtain ⟨c0, hc0, _, _, _, _, hc0Sid⟩ := hv.node_get _ hc0Lt
  obtain ⟨c1, hc1, _, _, _, _, hc1Sid⟩ := hv.node_get _ hc1Lt
  obtain ⟨c2, hc2, _, _, _, _, hc2Sid⟩ := hv.node_get _ hc2Lt
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    fsteps_nogrp
    ftactic =>
      have h0 := rd32_bv_eq (bs := probBytes) (off := poolOff + a0Bv * 4)
        (by bv_omega : (poolOff + a0Bv * 4).toNat =
          prob.hdr.layout.poolOff + 4 * nd.a0.toNat) rfl
      have h1 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 1) * 4)
        (by bv_omega : (poolOff + (a0Bv + 1) * 4).toNat =
          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1)) rfl
      have h2 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 2) * 4)
        (by bv_omega : (poolOff + (a0Bv + 2) * 4).toNat =
          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 2)) rfl
      generalize g0 : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = c0Bv
      generalize g1 : rd32Bv64 probBytes (poolOff + (a0Bv + 1) * 4).toNat = c1Bv
      generalize g2 : rd32Bv64 probBytes (poolOff + (a0Bv + 2) * 4).toNat = c2Bv
      rw [g0] at h0; rw [g1] at h1; rw [g2] at h2; clear g0 g1 g2
      sym =>
        fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hs0 := rd32_bv_u32_eq (bs := probBytes)
            (off := nodeOff + c0Bv * 16 + 12) (by bv_omega) hc0Sid
          have hs1 := rd32_bv_u32_eq (bs := probBytes)
            (off := nodeOff + c1Bv * 16 + 12) (by bv_omega) hc1Sid
          have hs2 := rd32_bv_u32_eq (bs := probBytes)
            (off := nodeOff + c2Bv * 16 + 12) (by bv_omega) hc2Sid
          have hidx := rd32_bv_u32_eq (bs := probBytes)
            (off := sortOff + sidBv * 16 + 8) (by bv_omega) hsrA
          have hel := rd32_bv_u32_eq (bs := probBytes)
            (off := sortOff + sidBv * 16 + 12) (by bv_omega) hsrB
          generalize gs0 : rd32Bv64 probBytes (nodeOff + c0Bv * 16 + 12).toNat = cs0Bv
          generalize gs1 : rd32Bv64 probBytes (nodeOff + c1Bv * 16 + 12).toNat = cs1Bv
          generalize gs2 : rd32Bv64 probBytes (nodeOff + c2Bv * 16 + 12).toNat = cs2Bv
          generalize gi : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat = idxBv
          generalize ge : rd32Bv64 probBytes (sortOff + sidBv * 16 + 12).toNat = elBv
          rw [gs0] at hs0; rw [gs1] at hs1; rw [gs2] at hs2
          rw [gi] at hidx; rw [ge] at hel; clear gs0 gs1 gs2 gi ge
          exact wp_ret_cmp3_vvv hret0 fun a b c => hQ 1#64 (Or.inr rfl) fun _ =>
            ⟨hpb, by
            rw [nodeOp_ofUInt16?_of_toNat .arrayStore (by rw [← hopBv, hop]; rfl)]
            exact ⟨ha13, sortKind_eq_array (by rw [← hrkBv, hrk]; rfl),
              _, _, _, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2,
              u32_eq_of_toNat (by rw [← hs0, ← hsidBv, a]),
              u32_eq_of_toNat (by rw [← hs1, ← hidx, b]),
              u32_eq_of_toNat (by rw [← hs2, ← hel, c])⟩⟩

private theorem sc_check_pooled_bvextract_wp {Γ : Env}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hNatLit : Γ.Has "sc_read_nat_lit" scReadNatLitSpec)
    {Q : Post [i64]} {X : XPost} {probPtr i sortOff nodeOff poolOff : BitVec 64}
    {a0Bv a1Bv opBv sidBv rkindBv : BitVec 64}
    {prob : SundanceProb} {probBytes : List UInt8} {nd : NodeRec} {sr' : SortRec}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hiLt : i.toNat < prob.nodes.size) (hnd : prob.nodes[i.toNat]? = some nd)
    (har : nd.ar = ArityCode.pooled) (hsidLt : nd.sortId.toNat < prob.sorts.size)
    (hsrA : sr'.a = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8))
    (hso : sortOff.toNat = prob.hdr.layout.sortOff) (hno : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpo : poolOff.toNat = prob.hdr.layout.poolOff)
    (ha0Bv : a0Bv.toNat = nd.a0.toNat) (ha1Bv : a1Bv.toNat = nd.a1.toNat)
    (hopBv : opBv.toNat = nd.op.toNat) (hsidBv : sidBv.toNat = nd.sortId.toNat)
    (hrkBv : rkindBv.toNat = sr'.kind.toUInt32.toNat)
    (hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size)
    (hop : opBv = 86#64) (ha1 : a1Bv = 3#64) (hrk : rkindBv = 3#64)
    (hQ : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbPooledTyped prob nd sr') → Q (rc, ()) mem) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
         (Arg.var probPtr, Arg.imm 4, ()) fun p =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.imm 24, ())
         fun p_1 =>
       .let_ (Op.mk (.mul i64) (Arg.var a0Bv, Arg.imm 4, ())) fun p_2 =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p_2.fst, ())) fun p_3 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_3.fst, ())
         fun p_4 =>
       .let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.imm 1, ())) fun p_5 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p_6.fst, ())) fun p_7 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_7.fst, ())
         fun p_8 =>
       .let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.imm 2, ())) fun p_9 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_9.fst, Arg.imm 4, ())) fun p_10 =>
       .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p_10.fst, ())) fun p_11 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p_11.fst, ())
         fun p_12 =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_read_nat_lit"
         (Arg.var probPtr, Arg.var sortOff, Arg.var nodeOff, Arg.var p.fst, Arg.var p_1.fst,
           Arg.var p_4.fst, ()) fun p_13 =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_read_nat_lit"
         (Arg.var probPtr, Arg.var sortOff, Arg.var nodeOff, Arg.var p.fst, Arg.var p_1.fst,
           Arg.var p_8.fst, ()) fun p =>
       .let_ (Op.mk (.and i64) (Arg.var p_13.fst, Arg.imm 1, ())) fun p_14 =>
       .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_14.fst, Arg.imm 0, ())) fun p_15 =>
       .jnz (Arg.var p_15.fst) (.ret (Arg.imm 0, ()))
         (.let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 1, ())) fun p_16 =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_16.fst, Arg.imm 0, ()))
            fun p_17 =>
          .jnz (Arg.var p_17.fst) (.ret (Arg.imm 0, ()))
            (.let_ (Op.mk (.lshr i64) (Arg.var p_13.fst, Arg.imm 1, ())) fun p_18 =>
             .let_ (Op.mk (.lshr i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
             .let_ (Op.mk (.mul i64) (Arg.var p_12.fst, Arg.imm 16, ())) fun p_19 =>
             .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var p_19.fst, ())) fun p_20 =>
             .let_ (Op.mk (.add i64) (Arg.var p_20.fst, Arg.imm 12, ())) fun p_21 =>
             .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var probPtr, Arg.var p_21.fst, ()) fun p_22 =>
             .let_ (Op.mk (.mul i64) (Arg.var p_22.fst, Arg.imm 16, ())) fun p_23 =>
             .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p_23.fst, ())) fun p_24 =>
             .let_ (Op.mk (.add i64) (Arg.var p_24.fst, Arg.imm 4, ())) fun p_25 =>
             .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var probPtr, Arg.var p_25.fst, ()) fun p_26 =>
             .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p_26.fst, Arg.imm 3, ()))
               fun p_27 =>
             .jnz (Arg.var p_27.fst) (.ret (Arg.imm 0, ()))
               (.let_ (Op.mk (.mul i64) (Arg.var p_22.fst, Arg.imm 16, ())) fun p_28 =>
                .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p_28.fst, ())) fun p_29 =>
                .let_ (Op.mk (.add i64) (Arg.var p_29.fst, Arg.imm 8, ())) fun p_30 =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var probPtr, Arg.var p_30.fst, ()) fun p_31 =>
                .let_ (Op.mk (.mul i64) (Arg.var sidBv, Arg.imm 16, ())) fun p_32 =>
                .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p_32.fst, ())) fun p_33 =>
                .let_ (Op.mk (.add i64) (Arg.var p_33.fst, Arg.imm 8, ())) fun p_34 =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var probPtr, Arg.var p_34.fst, ()) fun p_35 =>
                .group (sig := [[i64]])
                  (fun _ => .cons (fun (p : Tup Val [i64]) => .ret (Arg.var p.fst, ())) .nil)
                  fun Js =>
                .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var p.fst, Arg.var p_18.fst,
                  ())) fun p_36 =>
                .jnz (Arg.var p_36.fst)
                  (.let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                     (Arg.var p_18.fst, Arg.var p_31.fst, ())) fun p_37 =>
                   .jnz (Arg.var p_37.fst)
                     (.let_ (Op.mk (.sub i64) (Arg.var p_18.fst, Arg.var p.fst, ())) fun p_38 =>
                      .let_ (Op.mk (.add i64) (Arg.var p_38.fst, Arg.imm 1, ())) fun p_39 =>
                      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                        (Arg.var p_35.fst, Arg.var p_39.fst, ())) fun p_40 =>
                      .jnz (Arg.var p_40.fst) (.jump Js.fst (Arg.imm 1, ()))
                        (.jump Js.fst (Arg.imm 0, ())))
                     (.jump Js.fst (Arg.imm 0, ())))
                  (.jump Js.fst (Arg.imm 0, ())))))) mem := by
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have ha13 : nd.a1.toNat = 3 := by rw [← ha1Bv, ha1]; rfl
  have hlitB := hv.lit_bound
  obtain ⟨hp0, hp1, hp2, hc0Lt, hc1Lt, hc2Lt⟩ :=
    pooled_3kids hv hwf hiLt hnd har hpb ha13
  obtain ⟨c2, hc2, _, _, _, _, hc2Sid⟩ := hv.node_get _ hc2Lt
  have hc2sLt := (hwf.1.2 _ hc2Lt c2 hc2).2.1
  obtain ⟨sk2, hsk2, hsk2K, hsk2A⟩ := hv.sort_get c2.sortId.toNat hc2sLt
  sym =>
    fcall hProbSec; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hlo : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (4 : BitVec 64).toNat)).toNat = prob.hdr.layout.litOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.litOff).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hnl := rd32_bv_eq (bs := probBytes) (off := (24 : BitVec 64)) rfl hv.nLit_eq
      have h0 := rd32_bv_eq (bs := probBytes) (off := poolOff + a0Bv * 4)
        (by bv_omega : (poolOff + a0Bv * 4).toNat =
          prob.hdr.layout.poolOff + 4 * nd.a0.toNat) rfl
      have h1 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 1) * 4)
        (by bv_omega : (poolOff + (a0Bv + 1) * 4).toNat =
          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1)) rfl
      have h2 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 2) * 4)
        (by bv_omega : (poolOff + (a0Bv + 2) * 4).toNat =
          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 2)) rfl
      generalize glo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (4 : BitVec 64).toNat) = litOffBv
      generalize gnl : rd32Bv64 probBytes (24 : BitVec 64).toNat = nLitBv
      generalize g0 : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = c0Bv
      generalize g1 : rd32Bv64 probBytes (poolOff + (a0Bv + 1) * 4).toNat = c1Bv
      generalize g2 : rd32Bv64 probBytes (poolOff + (a0Bv + 2) * 4).toNat = c2Bv
      rw [glo] at hlo; rw [gnl] at hnl; rw [g0] at h0; rw [g1] at h1; rw [g2] at h2
      clear glo gnl g0 g1 g2
      sym =>
        fcall hNatLit; rename_i hiEnc hhiEnc; fsteps_nogrp
        fcall hNatLit; rename_i loEnc hloEnc; fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        · fcall hRd32; fsteps_nogrp
          ftactic =>
            have hs2 := rd32_bv_u32_eq (bs := probBytes)
              (off := nodeOff + c2Bv * 16 + 12) (by bv_omega) hc2Sid
            generalize gs2 : rd32Bv64 probBytes (nodeOff + c2Bv * 16 + 12).toNat = cs2Bv
            rw [gs2] at hs2; clear gs2
            have hc2sLt' : c2.sortId.toNat < prob.sorts.size := hc2sLt
            sym =>
              fcall hRd32
              ftactic =>
                have hk2 := rd32_bv_u32_eq (bs := probBytes)
                  (off := sortOff + cs2Bv * 16 + 4) (by bv_omega) hsk2K
                generalize gk2 : rd32Bv64 probBytes (sortOff + cs2Bv * 16 + 4).toNat = ck2Bv
                rw [gk2] at hk2; clear gk2
                refine wp_let_cmp_ne_imm_ret0 hret0 fun hck2 => ?_
                sym =>
                  fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hw2 := rd32_bv_u32_eq (bs := probBytes)
                      (off := sortOff + cs2Bv * 16 + 8) (by bv_omega) hsk2A
                    have hrw := rd32_bv_u32_eq (bs := probBytes)
                      (off := sortOff + sidBv * 16 + 8) (by bv_omega) hsrA
                    generalize gw2 : rd32Bv64 probBytes (sortOff + cs2Bv * 16 + 8).toNat = w2Bv
                    generalize grw : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat = rwBv
                    rw [gw2] at hw2; rw [grw] at hrw; clear gw2 grw
                    have hhiOk := bv64_and1_eq1_of_ne0
                      (by assumption : ¬ (hiEnc &&& 1#64) = 0#64)
                    have hloOk := bv64_and1_eq1_of_ne0
                      (by assumption : ¬ (loEnc &&& 1#64) = 0#64)
                    obtain ⟨hhi32, hnatHi⟩ := hhiEnc hhiOk
                    obtain ⟨hlo32, hnatLo⟩ := hloEnc hloOk
                    rw [h0] at hnatHi; rw [h1] at hnatLo
                    refine wp_ret_val_grp fun J2 hJ2 => ?_
                    sym =>
                      fsteps
                      · tactic =>
                          apply hQ 1#64 (Or.inr rfl); intro _; refine ⟨hpb, ?_⟩
                          rw [nodeOp_ofUInt16?_of_toNat .bvextract
                            (by rw [← hopBv, hop]; rfl)]
                          have hle1 : (loEnc >>> (1 : BitVec 64)).toNat ≤
                            (hiEnc >>> (1 : BitVec 64)).toNat := by
                            change (loEnc >>> OfNat.ofNat 1).toNat ≤
                              (hiEnc >>> OfNat.ofNat 1).toNat
                            exact (by assumption)
                          have hlt1 : (hiEnc >>> (1 : BitVec 64)).toNat < w2Bv.toNat := by
                            change (hiEnc >>> OfNat.ofNat 1).toNat < w2Bv.toNat
                            exact (by assumption)
                          have hsub1 : rwBv =
                            (hiEnc >>> (1 : BitVec 64)) - (loEnc >>> (1 : BitVec 64)) + 1#64 := by
                            assumption
                          exact ⟨ha13, sortKind_eq_bv (by rw [← hrkBv, hrk]; rfl),
                            _, _, _, hp0, hp1, hp2,
                            (hiEnc >>> (1 : BitVec 64)).toNat, (loEnc >>> (1 : BitVec 64)).toNat,
                            hnatHi, hnatLo, c2, hc2, sk2, hsk2,
                            sortKind_eq_bv (by rw [← hk2, hck2]; rfl),
                            hle1, by omega, by rw [← hrw, hsub1]; bv_omega⟩
                      · tactic => exact hret0
                      · tactic => exact hret0
                      · tactic => exact hret0

/-- `sc_check_pooled_typed` satisfies `scCheckPooledTypedSpec`. -/
theorem sc_check_pooled_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hBinder : Γ.Has "sc_check_binder_pool" scCheckBinderPoolSpec)
    (hNatLit : Γ.Has "sc_read_nat_lit" scReadNatLitSpec)
    (hPoolK : Γ.Has "sc_check_pool_kinds_eq" scCheckPoolKindsEqSpec)
    (hPoolS : Γ.Has "sc_check_pool_sorts_eq" scCheckPoolSortsEqSpec)
    (hPoolBv : Γ.Has "sc_check_pool_bv_concat" scCheckPoolBvConcatSpec) :
    ∀ xs m Q X, scCheckPooledTypedSpec xs m Q X →
      Func.wp Γ sc_check_pooled_typed_body xs m Q X := by
  rintro ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, n, sr, R, hm, hprob, hwf, hiLt, hn, har, hsr, hso, hsy, hno, hpo, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  obtain ⟨nd, hnd, ha0Eq, ha1Eq, hopEq, _, hsidEq⟩ := hv.node_get i.toNat hiLt
  rw [hnd, Option.some.injEq] at hn; subst hn
  have hsidLt : nd.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hiLt nd hnd).2.1
  obtain ⟨sr', hsr', hsrK, hsrA⟩ := hv.sort_get nd.sortId.toNat hsidLt
  rw [hsr', Option.some.injEq] at hsr; subst hsr
  unfold Func.wp sc_check_pooled_typed_body
  sym =>
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have hnpBv : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat]; exact hv.nPool_eq
      have ha0Bv : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = nd.a0.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat by bv_omega, ← ha0Eq]
      have ha1Bv : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = nd.a1.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 4).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 4 by bv_omega, ← ha1Eq]
      have hopBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
          nd.op.toNat := by
        rw [rd32Bv64_and_65535_toNat, show (nodeOff + i * 16 + 8).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 8 by bv_omega, ← hopEq]
      have hsidBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
          nd.sortId.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 12).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 12 by bv_omega, ← hsidEq]
      generalize gnp : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      generalize ga0 : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
      generalize ga1 : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
      generalize gop : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64 = opBv
      generalize gsid : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
      rw [gnp] at hnpBv; rw [ga0] at ha0Bv; rw [ga1] at ha1Bv; rw [gop] at hopBv;
        rw [gsid] at hsidBv
      clear gnp ga0 ga1 gop gsid
      sym =>
        fcall hRd32
        ftactic =>
          have hrkBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
              sr'.kind.toUInt32.toNat := by
            rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 4).toNat =
              prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 4 by bv_omega, ← hsrK]
          generalize grk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
          rw [grk] at hrkBv; clear grk
          sym =>
            fsteps_nogrp
            · tactic => exact hret0
            · tactic => exact hret0
            · ftactic =>
                have hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
                  rw [← ha0Bv, ← ha1Bv]
                  exact pool_sum_le_v4 hnpBv (by omega) (by assumption) (by assumption)
                have hallN : ∀ k < a1Bv.toNat,
                    ∃ pk, prob.pool[a0Bv.toNat + k]? = some pk ∧ pk.toNat < prob.nodes.size := by
                  intro k hk; rw [ha0Bv]; rw [ha1Bv] at hk
                  have hpk := hv.pool_get (nd.a0.toNat + k) (by omega)
                  exact ⟨_, hpk, Nat.lt_trans
                    (probDagWf_pooled_child_lt' hwf hiLt hnd har hpb hk hpk) hiLt⟩
                refine wp_if_op_or2 (fun hq =>
                  wp_let_cmp_ult_imm_ret0 hret0 fun ha1Ge2 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ _ => ?_
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      simp only [wp, vals, Arg.val]
                      refine ⟨fun r m' => Q r m', X, hBinder _ mem _ X
                        ⟨prob, probBytes, R, hm, hprob, hsy, hno, hpo, ?_, ?_, ?_⟩,
                        fun _ _ h => h, fun _ _ _ _ h => h⟩
                      · have : (a1Bv - 1).toNat = nd.a1.toNat - 1 := by bv_omega
                        omega
                      · intro k hk
                        have : (a1Bv - 1).toNat = nd.a1.toNat - 1 := by bv_omega
                        exact hallN k (by omega)
                      · intro rc hrc01 hrcOk
                        apply hQ rc hrc01; intro hrc1; refine ⟨hpb, ?_⟩
                        have hkrB := sortKind_eq_bool (by rw [← hrkBv, hrk]; rfl)
                        have hsub : (a1Bv - 1).toNat = nd.a1.toNat - 1 := by bv_omega
                        have hbind := hrcOk hrc1; rw [ha0Bv, hsub] at hbind
                        rcases hq with h | h
                        · rw [nodeOp_ofUInt16?_of_toNat .forallOp (by rw [← hopBv, h]; rfl)]
                          exact ⟨by bv_omega, hkrB, hbind⟩
                        · rw [nodeOp_ofUInt16?_of_toNat .existsOp (by rw [← hopBv, h]; rfl)]
                          exact ⟨by bv_omega, hkrB, hbind⟩
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun ha1 => ?_) fun _ => ?_
                · have ha13 : nd.a1.toNat = 3 := by rw [← ha1Bv, ha1]; rfl
                  obtain ⟨hp0, hp1, hp2, hc0Lt, hc1Lt, hc2Lt⟩ :=
                    pooled_3kids hv hwf hiLt hnd har hpb ha13
                  obtain ⟨c0, hc0, _, _, _, _, hc0Sid⟩ := hv.node_get _ hc0Lt
                  obtain ⟨c1, hc1, _, _, _, _, hc1Sid⟩ := hv.node_get _ hc1Lt
                  obtain ⟨c2, hc2, _, _, _, _, hc2Sid⟩ := hv.node_get _ hc2Lt
                  have hc0sLt := (hwf.1.2 _ hc0Lt c0 hc0).2.1
                  obtain ⟨sk0, hsk0, hsk0K, _⟩ := hv.sort_get c0.sortId.toNat hc0sLt
                  sym =>
                    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have h0 := rd32_bv_eq (bs := probBytes) (off := poolOff + a0Bv * 4)
                        (by bv_omega : (poolOff + a0Bv * 4).toNat =
                          prob.hdr.layout.poolOff + 4 * nd.a0.toNat) rfl
                      have h1 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 1) * 4)
                        (by bv_omega : (poolOff + (a0Bv + 1) * 4).toNat =
                          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1)) rfl
                      have h2 := rd32_bv_eq (bs := probBytes) (off := poolOff + (a0Bv + 2) * 4)
                        (by bv_omega : (poolOff + (a0Bv + 2) * 4).toNat =
                          prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 2)) rfl
                      generalize g0 : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = c0Bv
                      generalize g1 : rd32Bv64 probBytes (poolOff + (a0Bv + 1) * 4).toNat = c1Bv
                      generalize g2 : rd32Bv64 probBytes (poolOff + (a0Bv + 2) * 4).toNat = c2Bv
                      rw [g0] at h0; rw [g1] at h1; rw [g2] at h2; clear g0 g1 g2
                      sym =>
                        fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                        fsteps_nogrp
                        ftactic =>
                          have hs0 := rd32_bv_u32_eq (bs := probBytes)
                            (off := nodeOff + c0Bv * 16 + 12) (by bv_omega) hc0Sid
                          have hs1 := rd32_bv_u32_eq (bs := probBytes)
                            (off := nodeOff + c1Bv * 16 + 12) (by bv_omega) hc1Sid
                          have hs2 := rd32_bv_u32_eq (bs := probBytes)
                            (off := nodeOff + c2Bv * 16 + 12) (by bv_omega) hc2Sid
                          generalize gs0 : rd32Bv64 probBytes (nodeOff + c0Bv * 16 + 12).toNat =
                            cs0Bv
                          generalize gs1 : rd32Bv64 probBytes (nodeOff + c1Bv * 16 + 12).toNat =
                            cs1Bv
                          generalize gs2 : rd32Bv64 probBytes (nodeOff + c2Bv * 16 + 12).toNat =
                            cs2Bv
                          rw [gs0] at hs0; rw [gs1] at hs1; rw [gs2] at hs2; clear gs0 gs1 gs2
                          have hc0sLt' : c0.sortId.toNat < prob.sorts.size := hc0sLt
                          sym =>
                            fcall hRd32
                            ftactic =>
                              have hk0 := rd32_bv_u32_eq (bs := probBytes)
                                (off := sortOff + cs0Bv * 16 + 4) (by bv_omega) hsk0K
                              generalize gk0 : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat =
                                ck0Bv
                              rw [gk0] at hk0; clear gk0
                              exact wp_ret_cmp3_ivv hret0 fun a b c => hQ 1#64 (Or.inr rfl) fun _ =>
                                ⟨hpb, by
                                rw [nodeOp_ofUInt16?_of_toNat .ite (by rw [← hopBv, hop]; rfl)]
                                exact ⟨ha13, _, _, _, hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2, sk0,
                                  hsk0, sortKind_eq_bool (by rw [← hk0, a]; rfl),
                                  u32_eq_of_toNat (by rw [← hs1, ← hsidBv, b]),
                                  u32_eq_of_toNat (by rw [← hs2, ← hsidBv, c])⟩⟩
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun ha1 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk =>
                    sc_check_pooled_arrayStore_wp hRd32 hm hprob hwf hiLt hnd har hsidLt hsr' hsrA
                      hso hno hpo ha0Bv ha1Bv hopBv hsidBv hrkBv hpb hop ha1 hrk hQ) fun _ => ?_
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun ha1 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk =>
                    sc_check_pooled_bvextract_wp hRd32 hProbSec hNatLit hm hprob hwf hiLt hnd har
                      hsidLt hsrA hso hno hpo ha0Bv ha1Bv hopBv hsidBv hrkBv hpb hop ha1 hrk hQ)
                  fun _ => ?_
                refine wp_if_op_or4 (fun hbo => ?_) fun _ _ _ _ => ?_
                · refine wp_join_grp_mem (fun _ => opBv = 12#64 → 2 ≤ nd.a1.toNat)
                    (fun _ himp => wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) (fun Jc hJc => ?_)
                  · sym =>
                      fcall hPoolK
                      rename_i rc hrc01 hrcOk
                      tactic =>
                        exact hQ rc hrc01 fun hrc1 =>
                          pooled_post_bool4 hpb ha0Bv ha1Bv hopBv hrkBv hrk himp hbo (hrcOk hrc1)
                  · sym =>
                      fsteps_nogrp
                      · tactic => exact hret0
                      · tactic => intro _; bv_omega
                      · tactic => intro h12; exact absurd h12 (by assumption)
                refine wp_if_op_or2 (fun heq =>
                  wp_let_cmp_ult_imm_ret0 hret0 fun ha1Ge2 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ _ => ?_
                · have ha1Ge2' : 2 ≤ nd.a1.toNat := by bv_omega
                  have hp0 := hv.pool_get nd.a0.toNat (by omega)
                  have hc0Lt := Nat.lt_trans (probDagWf_pooled_child_lt' hwf hiLt hnd har hpb
                    (k := 0) (by omega) (by simpa using hp0)) hiLt
                  obtain ⟨c0, hc0, _, _, _, _, hc0Sid⟩ := hv.node_get _ hc0Lt
                  sym =>
                    fsteps_nogrp; fcall hRd32; fsteps_nogrp
                    ftactic =>
                      have h0 : (rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat).toNat =
                          (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat := by
                        rw [rd32Bv64_toNat, show (poolOff + a0Bv * 4).toNat =
                          prob.hdr.layout.poolOff + 4 * nd.a0.toNat by bv_omega]
                      generalize g0 : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = c0Bv
                      rw [g0] at h0; clear g0
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hs0 : (rd32Bv64 probBytes (nodeOff + c0Bv * 16 + 12).toNat).toNat =
                            c0.sortId.toNat := by
                            rw [rd32Bv64_toNat, show (nodeOff + c0Bv * 16 + 12).toNat =
                              prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat + 12 by bv_omega,
                                  ← hc0Sid]
                          generalize gs0 : rd32Bv64 probBytes (nodeOff + c0Bv * 16 + 12).toNat =
                            cs0Bv
                          rw [gs0] at hs0; clear gs0
                          sym =>
                            fcall hPoolS
                            rename_i rc hrc01 hrcOk
                            tactic =>
                              exact hQ rc hrc01 fun hrc1 =>
                                pooled_post_eq2 hpb ha1Ge2' ha0Bv ha1Bv hopBv hrkBv hrk hs0 hp0
                                  hc0 heq (hrcOk hrc1)
                refine wp_if_op_or4 (fun harith => ?_) fun _ _ _ _ => ?_
                · refine wp_join_grp_mem (fun (want, ()) =>
                    (want = 1#64 ∧ (opBv = 34#64 ∨ opBv = 36#64)) ∨
                    (want = 2#64 ∧ (opBv = 53#64 ∨ opBv = 55#64)))
                    (fun (want, ()) hwant => wp_let_cmp_ne_ret0 hret0 fun hrk => ?_) (fun Jw hJw =>
                      ?_)
                  · sym =>
                      fcall hPoolK
                      rename_i rc hrc01 hrcOk
                      tactic =>
                        exact hQ rc hrc01 fun hrc1 =>
                          pooled_post_arith4 hpb ha0Bv ha1Bv hopBv hrkBv hrk hwant (hrcOk hrc1)
                  · sym =>
                      fsteps_nogrp
                      · tactic => exact Or.inl ⟨rfl, Or.inl (by assumption)⟩
                      · tactic => exact Or.inl ⟨rfl, Or.inr (by assumption)⟩
                      · tactic =>
                          refine Or.inr ⟨rfl, ?_⟩
                          rcases harith with h | h | h | h
                          · exact absurd h (by assumption)
                          · exact absurd h (by assumption)
                          · exact Or.inl h
                          · exact Or.inr h
                refine wp_if_op_or5 (fun hbv =>
                  wp_let_cmp_ult_imm_ret0 hret0 fun ha1Ge1 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) ?_
                · sym =>
                    fcall hPoolS
                    rename_i rc hrc01 hrcOk
                    tactic =>
                      exact hQ rc hrc01 fun hrc1 =>
                        pooled_post_bv5 hpb (by bv_omega) ha0Bv ha1Bv hopBv hsidBv hrkBv hrk hbv
                          (hrcOk hrc1)
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ult_imm_ret0 hret0 fun ha1Ge2 =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ => by sym => fsteps; tactic =>
                    exact hret0
                have hso8 : (sortOff + sidBv * 16#64 + 8#64).toNat =
                    prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 := by
                  have := bv64_add_mul16_add_toNat_fast (b := sortOff) (i := sidBv) (k := 8#64)
                    (by rw [hso, hsidBv]
                        change prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 < _; omega)
                  rw [this, hso, hsidBv]; rfl
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_rd32_at hRd32 hm hlen60
                      (by change (sortOff + sidBv * 16#64 + 8#64).toNat + 4 ≤ _
                          rw [hso8]; omega) ?_
                    have hrw : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat).toNat =
                      sr'.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 from hso8, ← hsrA]
                    generalize grw : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat = rwBv
                    rw [grw] at hrw; clear grw
                    simp only [wp, vals, Arg.val]
                    refine ⟨fun r m' => Q r m', X, hPoolBv _ mem _ X
                      ⟨prob, probBytes, R, hm, hprob, hwf, hno, hpo,
                       by rw [ha0Bv, ha1Bv]; exact hpb,
                       by rw [hrw]; exact UInt32.toNat_lt_size _, hallN, fun rc hrc01 hrcOk => ?_⟩,
                      fun _ _ h => h, fun _ _ _ _ h => h⟩
                    apply hQ rc hrc01; intro hrc1; refine ⟨hpb, ?_⟩
                    rw [nodeOp_ofUInt16?_of_toNat .bvconcat (by rw [← hopBv, hop]; rfl)]
                    have hres := hrcOk hrc1; rw [ha0Bv, ha1Bv, hrw] at hres
                    exact ⟨by bv_omega, sortKind_eq_bv (by rw [← hrkBv, hrk]; rfl), hres.1, hres.2⟩

/-- `sc_check_node_typed_one` satisfies `scCheckNodeTypedOneSpec`. -/
theorem sc_check_node_typed_one_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hLit : Γ.Has "sc_check_lit_typed" scCheckLitTypedSpec)
    (hInl1 : Γ.Has "sc_check_inline1_typed" scCheckInline1TypedSpec)
    (hInl2 : Γ.Has "sc_check_inline2_typed" scCheckInline2TypedSpec)
    (hPool : Γ.Has "sc_check_pooled_typed" scCheckPooledTypedSpec) :
    ∀ xs m Q X, scCheckNodeTypedOneSpec xs m Q X →
      Func.wp Γ sc_check_node_typed_one_body xs m Q X := by
  rintro ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hiLt, hso, hsy, hno, hpo, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  obtain ⟨nd, hnd, ha0Eq, ha1Eq, hopEq, harEq, hsidEq⟩ := hv.node_get i.toNat hiLt
  have hsidLt : nd.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hiLt nd hnd).2.1
  obtain ⟨sr, hsr, hsrK, _⟩ := hv.sort_get nd.sortId.toNat hsidLt
  unfold Func.wp sc_check_node_typed_one_body
  sym =>
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have hnyBv : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat]; exact hv.nSyms_eq
      have hnpBv : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat]; exact hv.nPool_eq
      have ha0Bv : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = nd.a0.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat by bv_omega, ← ha0Eq]
      have ha1Bv : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = nd.a1.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 4).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 4 by bv_omega, ← ha1Eq]
      have hw2Off : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 := by
        bv_omega
      have hopBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&&
        65535#64).toNat = nd.op.toNat := by
        rw [rd32Bv64_and_65535_toNat, hw2Off, ← hopEq]
      have harBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          nd.ar.toUInt16.toNat := by
        rw [rd32Bv64_shr16_toNat, hw2Off, ← harEq]
      have hsidBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat = nd.sortId.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 12).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 12 by bv_omega, ← hsidEq]
      generalize gny : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      generalize gnp : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      generalize ga0 : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
      generalize ga1 : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
      generalize gw2 : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
      generalize gsid : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
      rw [gny] at hnyBv; rw [gnp] at hnpBv; rw [ga0] at ha0Bv; rw [ga1] at ha1Bv
      rw [gw2] at hopBv harBv; rw [gsid] at hsidBv
      clear gny gnp ga0 ga1 gw2 gsid
      sym =>
        fcall hRd32
        ftactic =>
          have hrkBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
              sr.kind.toUInt32.toNat := by
            rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 4).toNat =
              prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 4 by bv_omega, ← hsrK]
          generalize grk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
          rw [grk] at hrkBv; clear grk
          change (w2Bv &&& 65535).toNat = nd.op.toNat at hopBv
          change (w2Bv >>> OfNat.ofNat 16).toNat = nd.ar.toUInt16.toNat at harBv
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => ?_
          · have har0 : nd.ar = .inline0 := (arityCode_of_toNat harBv.symm).1 (by rw [har]; rfl)
            refine wp_if_op_or2 (fun hopB => wp_ret_cmp3_iii hret0 fun a b c =>
              hQ 1#64 (Or.inr rfl) fun _ => ⟨nd, hnd, sr, hsr, by
                rw [har0]
                have hopE : nd.op = NodeOp.boolTrue.toUInt16 ∨ nd.op = NodeOp.boolFalse.toUInt16 :=
                  by
                  rcases hopB with h | h
                  · left; exact u16_eq_of_toNat (by rw [← hopBv, h]; rfl)
                  · right; exact u16_eq_of_toNat (by rw [← hopBv, h]; rfl)
                exact ⟨hopE, sortKind_eq_bool (by rw [← hrkBv, a]; rfl),
                  u32_eq_of_toNat (by rw [← ha0Bv, b]; rfl),
                  u32_eq_of_toNat (by rw [← ha1Bv, c]; rfl)⟩⟩)
              fun _ _ => by sym => fsteps; tactic => exact hret0
          refine wp_let_cmp_eq_imm_split (fun har =>
            wp_let_cmp_ne_imm_ret0 hret0 fun hop =>
            wp_let_cmp_ne_imm_ret0 hret0 fun ha1 =>
            wp_let_cmp_uge_ret0 hret0 fun ha0Lt0 => ?_) fun _ => ?_
          · have harS := arityCode_eq_symRef_of_shr16 harBv har
            have ha0Lt : nd.a0.toNat < prob.syms.size := by omega
            obtain ⟨sym, hsym, _, hsymAr, hsymRet, _⟩ := hv.sym_get nd.a0.toNat ha0Lt
            sym =>
              fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
              ftactic =>
                have hsar : (rd32Bv64 probBytes (symOff + a0Bv * 16 +
                  4).toNat >>> (8 : BitVec 64)).toNat = sym.arity.toNat := by
                  rw [rd32Bv64_shr8_toNat, show (symOff + a0Bv * 16 + 4).toNat =
                    prob.hdr.layout.symOff + 16 * nd.a0.toNat + 4 by bv_omega, ← hsymAr]
                have hsret : (rd32Bv64 probBytes (symOff + a0Bv * 16 + 8).toNat).toNat =
                  sym.retSort.toNat := by
                  rw [rd32Bv64_toNat, show (symOff + a0Bv * 16 + 8).toNat =
                    prob.hdr.layout.symOff + 16 * nd.a0.toNat + 8 by bv_omega, ← hsymRet]
                generalize gsw : rd32Bv64 probBytes (symOff + a0Bv * 16 + 4).toNat = sw1Bv
                generalize grt : rd32Bv64 probBytes (symOff + a0Bv * 16 + 8).toNat = sretBv
                rw [gsw] at hsar; rw [grt] at hsret; clear gsw grt
                change (sw1Bv >>> OfNat.ofNat 8).toNat = sym.arity.toNat at hsar
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact wp_ret_cmp2_iv hret0 fun a b => hQ 1#64 (Or.inr rfl) fun _ => ⟨nd, hnd,
                      sr, hsr, by
                      rw [harS]
                      exact ⟨u16_eq_of_toNat (by rw [← hopBv, hop]; rfl),
                        u32_eq_of_toNat (by rw [← ha1Bv, ha1]; rfl), sym, hsym,
                        u32_eq_of_toNat (by rw [← hsar, a]; rfl),
                        u32_eq_of_toNat (by rw [← hsret, ← hsidBv, b])⟩⟩
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => ?_
          · have harL : nd.ar = .literal :=
              (arityCode_of_toNat harBv.symm).2.2.2.2.1 (by rw [har]; rfl)
            simp only [wp, vals, Arg.val]
            refine ⟨fun r m' => Q r m', X, hLit _ mem _ X
              ⟨prob, probBytes, sr, R, hm, hprob, by rw [ha0Bv]; exact UInt32.toNat_lt_size _,
               by rw [ha1Bv]; exact UInt32.toNat_lt_size _,
               by rw [hopBv]; exact UInt16.toNat_lt_size _,
               hrkBv, fun rc hrc01 hrcOk => ?_⟩,
              fun _ _ h => h, fun _ _ _ _ h => h⟩
            apply hQ rc hrc01; intro hrc1; refine ⟨nd, hnd, sr, hsr, ?_⟩; rw [harL]
            have hres := hrcOk hrc1
            have hopId : UInt16.ofNat (w2Bv &&& 65535).toNat = nd.op :=
              u16_eq_of_toNat (by rw [UInt16.toNat_ofNat', hopBv,
                Nat.mod_eq_of_lt (UInt16.toNat_lt_size _)])
            rw [ha0Bv, ha1Bv, hopId] at hres; exact hres
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => ?_
          · have har1 := arityCode_eq_inline1_of_shr16 harBv har
            sym =>
              fcall hInl1; rename_i rc hrc01 hrcOk
              tactic =>
                apply hQ rc hrc01; intro hrc1; refine ⟨nd, hnd, sr, hsr, ?_⟩
                rw [har1]; exact hrcOk hrc1
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => ?_
          · have har2 := arityCode_eq_inline2_of_shr16 harBv har
            sym =>
              fcall hInl2; rename_i rc hrc01 hrcOk
              tactic =>
                apply hQ rc hrc01; intro hrc1; refine ⟨nd, hnd, sr, hsr, ?_⟩
                rw [har2]; exact hrcOk hrc1
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => ?_
          · have harP := arityCode_eq_pooled_of_shr16 harBv har
            sym =>
              fcall hPool; rename_i rc hrc01 hrcOk
              tactic =>
                apply hQ rc hrc01; intro hrc1; refine ⟨nd, hnd, sr, hsr, ?_⟩
                rw [harP]; exact hrcOk hrc1
          refine wp_let_cmp_eq_imm_split (fun har => ?_) fun _ => by sym => fsteps; tactic =>
            exact hret0
          have harA := arityCode_eq_symApp_of_shr16 harBv har
          sym =>
            fsteps_nogrp
            · tactic => exact hret0
            · tactic => exact hret0
            · tactic => exact hret0
            · ftactic =>
                have ha1Ge : 1 ≤ nd.a1.toNat := by bv_omega
                have hpb : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
                  rw [← ha0Bv, ← ha1Bv]
                  exact pool_sum_le_v4 hnpBv (by omega) (by assumption) (by assumption)
                have hp0 := hv.pool_get nd.a0.toNat (by omega)
                sym =>
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hsymIdBv : (rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat).toNat =
                        (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat := by
                      rw [rd32Bv64_toNat, show (poolOff + a0Bv * 4).toNat =
                        prob.hdr.layout.poolOff + 4 * nd.a0.toNat by bv_omega]
                    generalize gsid0 : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = symIdBv
                    rw [gsid0] at hsymIdBv; clear gsid0
                    refine wp_let_cmp_uge_ret0 hret0 fun hsymLt0 => ?_
                    have hsymLt : (rd32Bs probBytes (prob.hdr.layout.poolOff +
                      4 * nd.a0.toNat)).toNat <
                        prob.syms.size := by omega
                    obtain ⟨sym, hsym, _, hsymAr, hsymRet, hsymOff⟩ := hv.sym_get _ hsymLt
                    sym =>
                      fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp;
                        fcall hRd32
                      ftactic =>
                        have hsar : (rd32Bv64 probBytes (symOff + symIdBv * 16 +
                          4).toNat >>> (8 : BitVec 64)).toNat = sym.arity.toNat := by
                          rw [rd32Bv64_shr8_toNat, show (symOff + symIdBv * 16 + 4).toNat =
                            prob.hdr.layout.symOff + 16 * (rd32Bs probBytes
                              (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat + 4 by bv_omega,
                                ← hsymAr]
                        have hsret : (rd32Bv64 probBytes (symOff + symIdBv * 16 + 8).toNat).toNat =
                          sym.retSort.toNat := by
                          rw [rd32Bv64_toNat, show (symOff + symIdBv * 16 + 8).toNat =
                            prob.hdr.layout.symOff + 16 * (rd32Bs probBytes
                              (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat + 8 by bv_omega,
                                ← hsymRet]
                        have hsoff : (rd32Bv64 probBytes (symOff + symIdBv * 16 + 12).toNat).toNat =
                          sym.argPoolOff.toNat := by
                          rw [rd32Bv64_toNat, show (symOff + symIdBv * 16 + 12).toNat =
                            prob.hdr.layout.symOff + 16 * (rd32Bs probBytes
                              (prob.hdr.layout.poolOff + 4 * nd.a0.toNat)).toNat + 12 by bv_omega,
                                ← hsymOff]
                        generalize gsw : rd32Bv64 probBytes (symOff + symIdBv * 16 + 4).toNat =
                          sw1Bv
                        generalize grt : rd32Bv64 probBytes (symOff + symIdBv * 16 + 8).toNat =
                          sretBv
                        generalize gof : rd32Bv64 probBytes (symOff + symIdBv * 16 + 12).toNat =
                          soffBv
                        rw [gsw] at hsar; rw [grt] at hsret; rw [gof] at hsoff; clear gsw grt gof
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · ftactic =>
                              have hsarEq : sym.arity.toNat = nd.a1.toNat - 1 := by
                                have h1 : sw1Bv >>> (8 : BitVec 64) = a1Bv - 1#64 := by assumption
                                rw [← hsar, h1]; bv_omega
                              have hsretEq : sym.retSort = nd.sortId :=
                                u32_eq_of_toNat (by rw [← hsret, ← hsidBv,
                                  (by assumption : sretBv = sidBv)])
                              have hsoffPb : sym.argPoolOff.toNat +
                                sym.arity.toNat ≤ prob.pool.size := by
                                rw [← hsoff, ← hsar]
                                exact pool_sum_le_v4 hnpBv (by omega) (by assumption) (by
                                  assumption)
                              refine wp_loop_inv (ts := [i64])
                                (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ sym.arity.toNat ∧
                                  ∀ j < k.toNat,
                                    ∃ cid, prob.pool[nd.a0.toNat + 1 + j]? = some cid ∧
                                    ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
                                    prob.pool[sym.argPoolOff.toNat + j]? = some cn.sortId)
                                (fun (k, ()) _ => sym.arity.toNat - k.toNat)
                                (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
                              · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h =>
                                  by bv_omega⟩
                              · rcases hinv with ⟨rfl, hkLe, hall⟩
                                dsimp only [Blocks.get]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hkLt : k.toNat < sym.arity.toNat := by bv_omega
                                      have hcidP :=
                                        hv.pool_get (nd.a0.toNat + 1 + k.toNat) (by omega)
                                      have hcnLt := Nat.lt_trans
                                        (probDagWf_symApp_child_lt hwf hiLt hnd harA ha1Ge hpb (by
                                          omega) hcidP) hiLt
                                      obtain ⟨cn, hcn, _, _, _, _, hcnSid⟩ := hv.node_get _ hcnLt
                                      have hexpP :=
                                        hv.pool_get (sym.argPoolOff.toNat + k.toNat) (by omega)
                                      sym =>
                                        fcall hRd32; fsteps_nogrp
                                        ftactic =>
                                          have hcidEq : (rd32Bv64 probBytes (poolOff + (a0Bv + 1 +
                                            k) * 4).toNat).toNat =
                                              (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                                4 * (nd.a0.toNat + 1 + k.toNat))).toNat := by
                                            rw [rd32Bv64_toNat,
                                              show (poolOff + (a0Bv + 1 + k) * 4).toNat =
                                              prob.hdr.layout.poolOff + 4 * (nd.a0.toNat + 1 +
                                                k.toNat) by bv_omega]
                                          generalize gc : rd32Bv64 probBytes (poolOff + (a0Bv + 1 +
                                            k) * 4).toNat = cidBv
                                          rw [gc] at hcidEq; clear gc
                                          sym =>
                                            fcall hRd32; fsteps_nogrp; fcall hRd32
                                            ftactic =>
                                              have hcsEq : (rd32Bv64 probBytes (nodeOff +
                                                cidBv * 16 + 12).toNat).toNat = cn.sortId.toNat :=
                                                  by
                                                rw [rd32Bv64_toNat,
                                                  show (nodeOff + cidBv * 16 + 12).toNat =
                                                  prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                                    (prob.hdr.layout.poolOff + 4 * (nd.a0.toNat +
                                                      1 + k.toNat))).toNat + 12 by bv_omega,
                                                        ← hcnSid]
                                              have hesEq : (rd32Bv64 probBytes (poolOff + (soffBv +
                                                k) * 4).toNat).toNat =
                                                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                                    4 * (sym.argPoolOff.toNat + k.toNat))).toNat :=
                                                      by
                                                rw [rd32Bv64_toNat,
                                                  show (poolOff + (soffBv + k) * 4).toNat =
                                                  prob.hdr.layout.poolOff +
                                                    4 * (sym.argPoolOff.toNat + k.toNat) by
                                                      bv_omega]
                                              generalize gcs : rd32Bv64 probBytes (nodeOff +
                                                cidBv * 16 + 12).toNat = csidBv
                                              generalize ges : rd32Bv64 probBytes (poolOff +
                                                (soffBv + k) * 4).toNat = esidBv
                                              rw [gcs] at hcsEq; rw [ges] at hesEq; clear gcs ges
                                              sym =>
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · tactic => bv_omega
                                                · tactic =>
                                                    have hEq : rd32Bs probBytes
                                                      (prob.hdr.layout.poolOff +
                                                        4 * (sym.argPoolOff.toNat + k.toNat)) =
                                                          cn.sortId :=
                                                      u32_eq_of_toNat (by rw [← hesEq, ← hcsEq,
                                                        (by assumption : csidBv = esidBv)])
                                                    have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                                      bv_omega
                                                    refine ⟨rfl, by omega, fun j hj => ?_⟩
                                                    rw [hk1] at hj
                                                    by_cases hje : j < k.toNat
                                                    · exact hall j hje
                                                    · have hjEq : j = k.toNat := by omega
                                                      subst hjEq
                                                      exact ⟨_, hcidP, cn, hcn,
                                                        by rwa [hEq] at hexpP⟩
                                  · tactic =>
                                      have hkEq : k.toNat = sym.arity.toNat := by bv_omega
                                      rw [hkEq] at hall
                                      apply hQ 1#64 (Or.inr rfl); intro _
                                      refine ⟨nd, hnd, sr, hsr, ?_⟩
                                      rw [harA]
                                      exact ⟨ha1Ge, hpb, _, hp0, sym, hsym, hsarEq, hsretEq,
                                        hsoffPb, hall⟩

/-- `sc_check_prob_typed` satisfies `scCheckProbTypedSpec`. -/
theorem sc_check_prob_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hOne : Γ.Has "sc_check_node_typed_one" scCheckNodeTypedOneSpec) :
    ∀ xs m Q X, scCheckProbTypedSpec xs m Q X →
      Func.wp Γ sc_check_prob_typed_body xs m Q X := by
  rintro ⟨probPtr, upto, ⟨⟩⟩ mem Q X ⟨prob, probBytes, R, hm, hprob, hwf, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsb := hv.sort_bound; have hsyb := hv.sym_bound
  have hnb := hv.node_bound; have hpb := hv.pool_bound
  unfold Func.wp sc_check_prob_typed_body
  sym =>
    fcall hRd32
    fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        have huptoLe : upto.toNat ≤ prob.nodes.size := by
          have h1 : ¬ (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat < upto.toNat := by
            assumption
          rw [rd32Bv64_toNat, show (16 : BitVec 64).toNat = 16 from rfl, hv.nNodes_eq] at h1; omega
        sym =>
          fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp
          fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp
          ftactic =>
            have hso : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hsy : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (1 : BitVec 64).toNat)).toNat = prob.hdr.layout.symOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.symOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hno : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (2 : BitVec 64).toNat)).toNat = prob.hdr.layout.nodeOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.nodeOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hpo : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (3 : BitVec 64).toNat)).toNat = prob.hdr.layout.poolOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.poolOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            generalize hg0 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOff
            generalize hg1 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat) = symOff
            generalize hg2 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat) = nodeOff
            generalize hg3 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat) = poolOff
            rw [hg0] at hso; rw [hg1] at hsy; rw [hg2] at hno; rw [hg3] at hpo
            clear hg0 hg1 hg2 hg3
            refine wp_loop_inv (ts := [i64])
              (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ upto.toNat ∧
                ∀ j < i.toNat, ProbNodeTyped prob j)
              (fun (i, ()) _ => upto.toNat - i.toNat)
              (fun Jl hJl => ?_) (fun Jl (i, ()) ml hinv ih => ?_)
            · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
            · rcases hinv with ⟨rfl, hiLe, hall⟩
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · fcall hOne
                  rename_i rc hrc01 hrcOk
                  fsteps_nogrp
                  · tactic => exact hret0
                  · tactic => bv_omega
                  · tactic =>
                      have hrc1 : rc = 1#64 := by
                        rcases hrc01 with rfl | rfl
                        · exfalso; exact absurd rfl (by assumption)
                        · rfl
                      have hti := hrcOk hrc1
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      refine ⟨rfl, by omega, fun j hj => ?_⟩
                      rw [hi1] at hj
                      by_cases hje : j < i.toNat
                      · exact hall j hje
                      · have hjEq : j = i.toNat := by omega
                        subst hjEq; exact hti
                · tactic =>
                    have hiEq : i.toNat = upto.toNat := by bv_omega
                    rw [hiEq] at hall
                    exact hQ 1#64 (Or.inr rfl) fun _ => ⟨huptoLe, hall⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
