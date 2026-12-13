/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc V2 WP Proof of `kissat_congruence_match_and`
(`Proofs.Congruence.kissat_congruence_match_and`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem ma_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMatchAndArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark vs.lit_mark) := by
  simp only [congMatchAndArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem ma_arrSet_upd (h : FullHdr) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) :
    ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr repr' ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.lit_mark lm') := by
  rw [ma_arrSet_eq]; rfl

private abbrev maHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' : List (BitVec 32)) (lm' : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.repr repr' ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark lm') ⋆ R

private def maLoop1Inv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (ua : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [i32, i32] → Mem 64 → Prop
  | (marked, k, _), m1 =>
    k.toNat ≤ ua.toNat ∧ marked.toNat ≤ k.toNat ∧
    ∃ lm1 : List (BitVec 8),
      lm1.length = 2 * h.max_vars.toNat ∧
      (∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8) ∧
      (∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
        ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat) ∧
      (∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
      mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat ∧
      maHeap h hp vs vs.repr lm1 R m1

private def maLoop2Inv (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [i32, i32] → Mem 64 → Prop
  | (cnt, j, _), mc =>
    cnt.toNat ≤ marked.toNat ∧ j.toNat ≤ congGateArity mword ∧
    ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
      repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
      mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
      (∀ x, x < 2 * h.max_vars.toNat →
        lm2[x]?.getD 0#8 = 0#8 ∨ lm2[x]?.getD 0#8 = 1#8 ∨ lm2[x]?.getD 0#8 = 2#8) ∧
      (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
      (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
         lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8)) ∧
      (∀ idx, idx < j.toNat → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
        ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
      (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
        ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
          (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
      maHeap h hp vs repr2 lm2 R mc

private def maLoop2Post (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent ua marked mword : BitVec 32)
    (R : Mem 64 → Prop) : Tup Val [.bool, i32, i32] → Mem 64 → Prop
  | (ok, cnt, _), mc =>
    ∃ (repr2 : List (BitVec 32)) (lm2 : List (BitVec 8)),
      repr2.length = 2 * h.max_vars.toNat ∧ lm2.length = 2 * h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
      (∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
        ∃ k, k < ua.toNat ∧ (vs.tmp_lits[k]?.getD 0#32).toNat = x) ∧
      (ok = true →
        mhLmCount lm2 (2 * h.cur_vars.toNat) 1#8 + cnt.toNat = marked.toNat ∧
        (∀ idx, idx < congGateArity mword → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
          evalLitVal α (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat = true ∨
          ∃ k, k < ua.toNat ∧ LitEquiv (cnfOfClauses F_cur)
            (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat (vs.tmp_lits[k]?.getD 0#32).toNat) ∧
        (∀ x, x < 2 * h.cur_vars.toNat → lm2[x]?.getD 0#8 = 2#8 →
          ∃ idx, idx < congGateArity mword ∧ LitEquiv (cnfOfClauses F_cur)
            (scr0[ent.toNat + 2 + idx]?.getD 0#32).toNat x) ∧
        (∀ k, k < ua.toNat → (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
          (lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
           lm2[(vs.tmp_lits[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8))) ∧
      maHeap h hp vs repr2 lm2 R mc

private theorem ma_loop1_mark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (_hua_le : ua.toNat ≤ h.cur_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat)
    (hl0_raw : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) = 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat)
    (hm' : maHeap h hp vs vs.repr (lm1.set vs.tmp_lits[k.toNat].toNat 1#8) R m') :
    (marked + 1#32).toNat ≤ k.toNat + 1 ∧
    maLoop1Inv h hp vs ua R (marked + 1#32, k + 1#32, ()) m' := by
  have hl0 : lm1[vs.tmp_lits[k.toNat].toNat]?.getD 0#8 = 0#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hl0_raw
  have hstep := mh_andMatch_loop1_mark_inv hlml1 hcv_le (by omega) hl_lt
    (by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]) hl0 hcnt1 hdom1 hnz1 htmp1
  refine ⟨by bv_alg, by bv_alg, by bv_alg, lm1.set vs.tmp_lits[k.toNat].toNat 1#8,
    by simp [hlml1], hstep.1, ?_, ?_, ?_, hm'⟩
  · intro x hx; obtain ⟨p, hp, hpx⟩ := hstep.2.1 x hx; exact ⟨p, by bv_alg, hpx⟩
  · intro p hp; exact hstep.2.2.1 p (by bv_alg)
  · rw [hstep.2.2.2]; bv_alg

private theorem ma_loop1_nomark_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ua marked k : BitVec 32} {R : Mem 64 → Prop} {lm1 : List (BitVec 8)} {m' : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hk_lt : k.toNat < ua.toNat)
    (_hua_le : ua.toNat ≤ h.cur_vars.toNat) (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hk_tl : k.toNat < vs.tmp_lits.length)
    (hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat)
    (hne0 : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) ≠ 0#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < k.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < k.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmr_le : marked.toNat ≤ k.toNat) (hm' : maHeap h hp vs vs.repr lm1 R m') :
    marked.toNat ≤ k.toNat + 1 ∧ maLoop1Inv h hp vs ua R (marked, k + 1#32, ()) m' := by
  refine ⟨by omega, by bv_alg, by bv_alg, lm1, hlml1, hdom1, ?_, ?_, hcnt1, hm'⟩
  · intro x hx; obtain ⟨p, hp, hpx⟩ := hnz1 x hx; exact ⟨p, by bv_alg, hpx⟩
  · intro p hp
    by_cases hpk : p = k.toNat
    · subst p
      refine ⟨by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hl_lt, ?_⟩
      have hlm_lt : vs.tmp_lits[k.toNat].toNat < lm1.length := by omega
      rcases hdom1 vs.tmp_lits[k.toNat].toNat (by omega) with h0 | h1
      · rw [List.getElem?_eq_getElem hlm_lt, Option.getD_some] at h0
        exact absurd h0 hne0
      · rw [List.getElem?_eq_getElem hlm_lt, Option.getD_some] at h1
        rw [List.getElem?_eq_getElem hk_tl, Option.getD_some,
          List.getElem?_eq_getElem hlm_lt, Option.getD_some]
        exact h1
    · exact htmp1 p (by bv_alg)

private noncomputable abbrev maRawTrueExpr {V : Ty → Type} {L : List Ty → Type}
    (scr_p tmp_p : V i64) (ent ua ea_bv : V i32) : Expr V L [.bool] :=
  .group (sig := [[]]) (fun (_Js, ()) => .cons (fun () =>
  .group (sig := [[i32]]) (fun (Jl, ()) => .cons (fun (j, ()) =>
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var j, (.var ua, ()))⟩ fun (cj, ()) =>
  .jnz (.var cj) (
    .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (e0, ()) =>
    .let_ ⟨.add i64, (.var e0, (.imm 2, ()))⟩ fun (e1, ()) =>
    .let_ ⟨.zext 32 64, (.var j, ())⟩ fun (j0, ()) =>
    .let_ ⟨.add i64, (.var e1, (.var j0, ()))⟩ fun (e2, ()) =>
    .let_ ⟨.mul i64, (.var e2, (.imm 4, ()))⟩ fun (e3, ()) =>
    .let_ ⟨.add i64, (.var scr_p, (.var e3, ()))⟩ fun (e4, ()) =>
    .load i32 (.var e4) fun ld_s =>
    .let_ ⟨.zext 32 64, (.var j, ())⟩ fun (j1, ()) =>
    .let_ ⟨.mul i64, (.var j1, (.imm 4, ()))⟩ fun (t0, ()) =>
    .let_ ⟨.add i64, (.var tmp_p, (.var t0, ()))⟩ fun (t1, ()) =>
    .load i32 (.var t1) fun ld_t =>
    .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld_s, (.var ld_t, ()))⟩ fun (cne, ()) =>
    .jnz (.var cne) (.ret (.imm false, ())) (
      .let_ ⟨.add i32, (.var j, (.imm 1, ()))⟩ fun (j2, ()) =>
      .jump Jl (.var j2, ()))
  ) (.ret (.imm true, ()))
  ) .nil) fun (Jl, ()) => .jump Jl (.imm 0, ())
  ) .nil) fun (Js, ()) =>
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var ua, (.var ea_bv, ()))⟩ fun (c1, ()) =>
  .jnz (.var c1) (
    .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (e0, ()) =>
    .let_ ⟨.add i64, (.var e0, (.imm 2, ()))⟩ fun (e1, ()) =>
    .let_ ⟨.zext 32 64, (.var ua, ())⟩ fun (u0, ()) =>
    .let_ ⟨.add i64, (.var e1, (.var u0, ()))⟩ fun (e2, ()) =>
    .let_ ⟨.mul i64, (.var e2, (.imm 4, ()))⟩ fun (e3, ()) =>
    .let_ ⟨.add i64, (.var scr_p, (.var e3, ()))⟩ fun (e4, ()) =>
    .load i32 (.var e4) fun ld =>
    .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun (c2, ()) =>
    .jnz (.var c2) (.ret (.imm false, ())) (.jump Js ())
  ) (.jump Js ())

private theorem ma_raw_true_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr0 : List (BitVec 32)} {g_len eff_arity : Nat} {ent ua ea_bv lhs mword : BitVec 32}
    {R : Mem 64 → Prop} {mj : Mem 64}
    (hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat) (hg_le : g_len ≤ h.scratch_cap.toNat)
    (htl : vs.tmp_lits.length = h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hua_ge2 : 2 ≤ ua.toNat) (_hua_le_max : ua.toNat ≤ congAndArityMax)
    (hua_le : ua.toNat ≤ h.cur_vars.toNat) (hua_ar : ua.toNat ≤ congGateArity mword)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length)
    (hlhs : scr0[ent.toNat]? = some lhs)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (heff_ge2 : 2 ≤ eff_arity) (heff_le : eff_arity ≤ congGateArity mword)
    (heff_term : eff_arity < congGateArity mword →
      scr0[ent.toNat + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (heff_rhs : ∀ k < eff_arity, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * h.cur_vars.toNat)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent.toNat + 2)).take eff_arity).map BitVec.toNat))
    (htmp_lt : ∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : maHeap h hp vs vs.repr vs.lit_mark R mj)
    (hfail : ∀ m', maHeap h hp vs vs.repr vs.lit_mark R m' → Q (false, ()) m')
    (hsucc : ∀ m',
      (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
        evalLitVal α (scr0[ent.toNat]?.getD 0#32).toNat =
          (List.range ua.toNat).all fun k => evalLitVal α (vs.tmp_lits[k]?.getD 0#32).toNat) →
      maHeap h hp vs vs.repr vs.lit_mark R m' → Q (true, ()) m') :
    wp Γ Q X (maRawTrueExpr h.scratch_buf h.tmp_lits ent ua ea_bv) mj := by
  unfold maRawTrueExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [])
        (fun _ m => m = mj ∧ (ua.toNat < congGateArity mword →
          scr0[ent.toNat + 2 + ua.toNat]? = some 0xFFFFFFFF#32)) ?_ ?_
      · rintro _ ⟨⟩ mj2 ⟨rfl, hua_term⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i32])
              (fun (j, ()) mc => j.toNat ≤ ua.toNat ∧
                (∀ idx < j.toNat,
                  scr0[ent.toNat + 2 + idx]?.getD 0#32 = vs.tmp_lits[idx]?.getD 0#32) ∧
                mc = mj2)
              (fun (j, ()) _ => ua.toNat - j.toNat)
              (fun Jj hJj => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩)
              (fun Jj ⟨j, ()⟩ mc ⟨hj_le, hmatch, rfl⟩ ihj => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hfail mc hm0
                  · ftactic => have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_alg
                               rw [hj1]; omega
                  · ftactic =>
                      have hj_lt : j.toNat < ua.toNat := by bv_alg
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_alg
                      refine ⟨by rw [hj1]; omega, fun idx hidx => ?_, rfl⟩
                      rw [hj1] at hidx
                      by_cases he : idx = j.toNat
                      · subst he
                        have h1 : vs.scratch_buf[ent.toNat + 2 + j.toNat]? =
                            vs.scratch_buf[ent.toNat + j.toNat + 2]? := by
                          simp only [show ent.toNat + 2 + j.toNat = ent.toNat + j.toNat + 2
                            by omega]
                        have hscr_j : scr0[ent.toNat + 2 + j.toNat]?.getD 0#32 =
                            vs.scratch_buf[ent.toNat + j.toNat + 2]'(by omega) := by
                          rw [← hscr_eq (ent.toNat + 2 + j.toNat) (by omega), h1,
                            List.getElem?_eq_getElem (by omega), Option.getD_some]
                        rw [hscr_j, List.getElem?_eq_getElem (by omega), Option.getD_some]
                        exact hc
                      · exact hmatch idx (by omega)
                  · ftactic =>
                      have hj_eq : j.toNat = ua.toNat := by bv_alg
                      rw [hj_eq] at hmatch
                      have hua_scr : ent.toNat + 2 + ua.toNat ≤ scr0.length := by omega
                      have hpost := mh_andMatch_raw_post hcv_bd heff_ge2 heff_le
                        hua_ar hua_scr hua_term heff_term heff_rhs htmp_lt hmatch hand
                      exact hsucc mc (fun α hα => by
                        rw [hlhs, Option.getD_some]; exact hpost.2.2 α hα) hm0)
      · intro Jp hJp
        sym =>
          fsteps_nogrp
          · ftactic => exact hfail mj hm0
          · ftactic =>
              refine ⟨rfl, fun hlt => ?_⟩
              have h1 : vs.scratch_buf[ent.toNat + 2 + ua.toNat]? =
                  vs.scratch_buf[ent.toNat + ua.toNat + 2]? := by
                simp only [show ent.toNat + 2 + ua.toNat = ent.toNat + ua.toNat + 2 by omega]
              rw [← hscr_eq (ent.toNat + 2 + ua.toNat) (by omega), h1,
                List.getElem?_eq_getElem (by omega)]
              exact congrArg some (BitVec.eq_of_toNat_eq (by rw [hc]; rfl))
          · ftactic => exact ⟨rfl, fun hlt => absurd hlt (by rw [← hea_eq]; bv_alg)⟩

private noncomputable abbrev maLoop2Expr {V : Ty → Type} {L : List Ty → Type}
    (scr_p repr_p vals_p lm_p : V i64) (ent ea_bv : V i32)
    (J2 : L [.bool, i32, i32]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32]]) (fun Jw => .cons (fun p =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.snd.fst, (.var ea_bv, ()))⟩ fun c_lt =>
    .jnz (.var c_lt.fst) (
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
      .let_ ⟨.add i64, (.var e0.fst, (.imm 2, ()))⟩ fun e1 =>
      .let_ ⟨.zext 32 64, (.var p.snd.fst, ())⟩ fun j0 =>
      .let_ ⟨.add i64, (.var e1.fst, (.var j0.fst, ()))⟩ fun e2 =>
      .let_ ⟨.mul i64, (.var e2.fst, (.imm 4, ()))⟩ fun e3 =>
      .let_ ⟨.add i64, (.var scr_p, (.var e3.fst, ()))⟩ fun e4 =>
      .load i32 (.var e4.fst) fun ld_g =>
      .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
        (.var repr_p, (.var ld_g, ())) fun er =>
      .let_ ⟨.zext 32 64, (.var er.fst, ())⟩ fun er0 =>
      .let_ ⟨.add i64, (.var vals_p, (.var er0.fst, ()))⟩ fun vp =>
      .load i8 (.var vp.fst) fun ev =>
      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
      .let_ ⟨.sext 8 32, (.var ev, ())⟩ fun ev32 =>
      .let_ ⟨.sext 8 32, (.var z8.fst, ())⟩ fun z32 =>
      .let_ ⟨.cmp .slt i32 .bool rfl, (.var ev32.fst, (.var z32.fst, ()))⟩ fun c_neg =>
      .jnz (.var c_neg.fst) (.jump J2 (.imm false, (.var p.fst, (.var p.snd.fst, ())))) (
        .group (sig := [[.bool, i32]]) (fun _Jm2 => .cons (fun pm2 =>
          .let_ ⟨.add i32, (.var p.snd.fst, (.imm 1, ()))⟩ fun j1 =>
          .jump Jw.fst (.var pm2.snd.fst, (.var j1.fst, ()))
        ) .nil) fun Jm2 =>
        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8b =>
        .let_ ⟨.sext 8 32, (.var ev, ())⟩ fun ev32b =>
        .let_ ⟨.sext 8 32, (.var z8b.fst, ())⟩ fun z32b =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var ev32b.fst, (.var z32b.fst, ()))⟩ fun c_eq0 =>
        .jnz (.var c_eq0.fst) (
          .let_ ⟨.zext 32 64, (.var er.fst, ())⟩ fun er1 =>
          .let_ ⟨.add i64, (.var lm_p, (.var er1.fst, ()))⟩ fun lmp =>
          .load i8 (.var lmp.fst) fun mv =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8c =>
          .let_ ⟨.zext 8 32, (.var mv, ())⟩ fun mv32 =>
          .let_ ⟨.zext 8 32, (.var z8c.fst, ())⟩ fun z32c =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var mv32.fst, (.var z32c.fst, ()))⟩ fun c_mv0 =>
          .jnz (.var c_mv0.fst) (.jump J2 (.imm false, (.var p.fst, (.var p.snd.fst, ())))) (
            .group (sig := [[i32]]) (fun _Js => .cons (fun cnt2 =>
              .jump Jm2.fst (.imm true, (.var cnt2.fst, ()))
            ) .nil) fun Js =>
            .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun o8 =>
            .let_ ⟨.zext 8 32, (.var mv, ())⟩ fun mv32b =>
            .let_ ⟨.zext 8 32, (.var o8.fst, ())⟩ fun o32 =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var mv32b.fst, (.var o32.fst, ()))⟩ fun c_mv1 =>
            .jnz (.var c_mv1.fst) (
              .let_ ⟨.zext 32 64, (.var er.fst, ())⟩ fun er2 =>
              .let_ ⟨.add i64, (.var lm_p, (.var er2.fst, ()))⟩ fun lmp2 =>
              .let_ ⟨.trunc 32 8, (.imm 2, ())⟩ fun two8 =>
              .store (.var two8.fst) (.var lmp2.fst) (
                .let_ ⟨.add i32, (.var p.fst, (.imm 1, ()))⟩ fun cnt1 =>
                .jump Js.fst (.var cnt1.fst, ()))
            ) (.jump Js.fst (.var p.fst, ())))
        ) (.jump Jm2.fst (.imm true, (.var p.fst, ())))
      )
    ) (.jump J2 (.imm true, (.var p.fst, (.var p.snd.fst, ()))))
  ) .nil) fun Jw => .jump Jw.fst (.imm 0, (.imm 0, ()))

private theorem ma_loop2_wp {Γ : Env}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {g_len : Nat}
    {ent ua marked mword ea_bv : BitVec 32}
    {lm1 : List (BitVec 8)} {R : Mem 64 → Prop} {ml : Mem 64}
    {J2 : Cont [.bool, i32, i32]}
    (hJ2 : ∀ xs m, maLoop2Post F_cur h hp vs scr0 ent ua marked mword R xs m → J2 xs m)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrl : vs.repr.length = 2 * h.max_vars.toNat)
    (hvl : vs.values.length = 2 * h.max_vars.toNat)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hg_le : g_len ≤ h.scratch_cap.toNat)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (hrhs : ∀ k < congGateArity mword, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat)
    (_hmr_le : marked.toNat ≤ ua.toNat) (_hua_le : ua.toNat ≤ h.cur_vars.toNat)
    (hlml1 : lm1.length = 2 * h.max_vars.toNat)
    (hdom1 : ∀ x, x < 2 * h.max_vars.toNat → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ p, p < ua.toNat ∧ (vs.tmp_lits[p]?.getD 0#32).toNat = x ∧ x < 2 * h.cur_vars.toNat)
    (htmp1 : ∀ p, p < ua.toNat → (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      lm1[(vs.tmp_lits[p]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hcnt1 : mhLmCount lm1 (2 * h.cur_vars.toNat) 1#8 = marked.toNat)
    (hml : maHeap h hp vs vs.repr lm1 R ml) :
    wp Γ Q X (maLoop2Expr h.scratch_buf h.repr h.values h.lit_mark ent ea_bv J2) ml := by
  unfold maLoop2Expr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i32])
        (maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R)
        (fun (_, j, _) _ => congGateArity mword - j.toNat) ?_ ?_
      · intro Jw hJw
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨Nat.zero_le _, Nat.zero_le _, vs.repr, lm1, hrl, hlml1, hrepr,
              by rw [show BitVec.toNat (0 : BitVec 32) = 0 from rfl, Nat.add_zero]; exact hcnt1,
              fun x hx => (hdom1 x hx).elim Or.inl (fun h1 => Or.inr (Or.inl h1)),
              fun x hx => by obtain ⟨p, hp, hpx, _⟩ := hnz1 x hx; exact ⟨p, hp, hpx⟩,
              fun k hk => ⟨(htmp1 k hk).1, Or.inl (htmp1 k hk).2⟩,
              fun idx hi => absurd hi (Nat.not_lt_zero _),
              fun x _ h2 => absurd h2 (by
                intro h
                have hdomx : lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8 :=
                  hdom1 x (by omega)
                rcases hdomx with h0 | h1
                · rw [h] at h0; cases h0
                · rw [h] at h1; cases h1),
              hml⟩
      · rintro Jw ⟨cnt, j, _⟩ mc ⟨hcnt_le, hj_le, repr2, lm2, hrl2, hlml2, hrepr2,
            hcnt_m, hdom2, hnz2, htmp2, hclosed2, h2_rev, hmc⟩ _ih2
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < congGateArity mword := by bv_alg
              obtain ⟨gl, hgl_eq, hgl_cv⟩ := hrhs j.toNat hj_lt
              have hgl_buf : vs.scratch_buf[ent.toNat + j.toNat + 2]'(by omega) = gl := by
                have hs := hscr_eq (ent.toNat + 2 + j.toNat) (by omega)
                rw [List.getElem?_eq_getElem (by omega), hgl_eq, Option.some_inj] at hs
                simpa only [show ent.toNat + j.toNat + 2 = ent.toNat + 2 + j.toNat by omega]
                  using hs
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
                  refine ⟨F_cur, 2 * h.cur_vars.toNat, repr2,
                    Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                      array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                      array (t := i8) h.lit_mark lm2 ⋆ R,
                    hrepr2, by rw [hgl_buf]; exact hgl_cv, by framecalc, ?_⟩
                  intro r repr_f m_f hrl_f hrepr_f _ hr_lt heq_gl hm_f
                  rw [hgl_buf] at heq_gl
                  have hmc_f : maHeap h hp vs repr_f lm2 R m_f := by
                    dsimp only [maHeap]; framecalc
                  clear hm_f
                  have hr_vl : r.toNat < vs.values.length := by omega
                  have hr_dom := hvals.domain r.toNat hr_lt
                  rw [List.getElem?_eq_getElem hr_vl, Option.getD_some] at hr_dom
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f, hnz2,
                          fun hf => absurd hf (by decide), hmc_f⟩
                    · ftactic =>
                        have hnslt := hc
                        refine wp_join_group (ts := [.bool, i32])
                          (fun (_, cnt', _) mj => cnt'.toNat ≤ marked.toNat ∧
                            maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R
                              (cnt', j + 1#32, ()) mj) ?_ ?_
                        · rintro _ ⟨_, cnt', _⟩ mj ⟨_, hinv_nxt⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_alg
                            · ftactic => exact hinv_nxt
                        · intro Jm2 hJm2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨repr_f, lm2, hrl_f.trans hrl2, hlml2, hrepr_f, hnz2,
                                  fun hf => absurd hf (by decide), hmc_f⟩
                            · ftactic =>
                                refine wp_join_group (ts := [i32])
                                  (fun (cnt2, ()) mj => cnt2.toNat ≤ marked.toNat ∧
                                    maLoop2Inv F_cur h hp vs scr0 ent ua marked mword R
                                      (cnt2, j + 1#32, ()) mj) ?_ ?_
                                · rintro _ ⟨cnt2, _⟩ mj ⟨_, hinv_nxt⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨by assumption, hinv_nxt⟩
                                · intro Js hJs
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hmv1 : lm2[r.toNat]'(by omega) = 1#8 := by
                                          rcases hdom2 r.toNat (by omega) with h0 | h1 | h2
                                          · exfalso
                                            have hq : lm2[r.toNat]'(by omega) = 0#8 := by
                                              rw [List.getElem?_eq_getElem (by omega),
                                                Option.getD_some] at h0; exact h0
                                            rw [hq] at hc; cases hc
                                          · rw [List.getElem?_eq_getElem (by omega),
                                              Option.getD_some] at h1; exact h1
                                          · exfalso
                                            have hq : lm2[r.toNat]'(by omega) = 2#8 := by
                                              rw [List.getElem?_eq_getElem (by omega),
                                                Option.getD_some] at h2; exact h2
                                            rw [hq] at hc; cases hc
                                        have hrlm1 : lm2[r.toNat]?.getD 0#8 = 1#8 := by
                                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                          exact hmv1
                                        obtain ⟨kr, hkr_ua, hkr_eq⟩ :=
                                          hnz2 r.toNat (by rw [hrlm1]; decide)
                                        have hst := mh_andMatch_loop2_mark_inv hlml2 hcv_le hj_lt
                                          hr_lt (by rw [hgl_eq, Option.getD_some]) heq_gl hrlm1
                                          hcnt_m hkr_ua hkr_eq hdom2 hnz2
                                          (fun k hk => (htmp2 k hk).2) h2_rev
                                        have hcl := mh_andMatch_closed_step hgl_eq heq_gl hclosed2
                                          kr hkr_ua hkr_eq
                                        have _ := hst.2.2.2.1
                                        refine ⟨by bv_alg, by bv_alg, by bv_alg, repr_f,
                                          lm2.set r.toNat 2#8, hrl_f.trans hrl2, by simp [hlml2],
                                          hrepr_f, by rw [← hst.2.2.2.1]; bv_alg, hst.2.1,
                                          hst.2.2.1,
                                          (fun k hk => ⟨(htmp2 k hk).1, hst.2.2.2.2.1 k hk⟩),
                                          fun idx hi => hcl idx (by bv_alg), hst.2.2.2.2.2,
                                          by dsimp only [maHeap]; framecalc⟩
                                    · ftactic =>
                                        have hne0 : lm2[r.toNat]'(by omega) ≠ 0#8 := by
                                          intro h0
                                          have hs0 : BitVec.setWidth 32
                                              (lm2[r.toNat]'(by omega)) = 0#32 := by
                                            rw [h0]; rfl
                                          exact absurd hs0 (by assumption)
                                        obtain ⟨kr, hkr_ua, hkr_eq⟩ := hnz2 r.toNat (by
                                          rwa [List.getElem?_eq_getElem (by omega),
                                            Option.getD_some])
                                        have hcl := mh_andMatch_closed_step hgl_eq heq_gl hclosed2
                                          kr hkr_ua hkr_eq
                                        exact ⟨hcnt_le, hcnt_le, by bv_alg, repr_f, lm2,
                                          hrl_f.trans hrl2, hlml2, hrepr_f, hcnt_m, hdom2, hnz2,
                                          htmp2, fun idx hi => hcl idx (by bv_alg), h2_rev, hmc_f⟩
                            · ftactic =>
                                have hne0 : vs.values[r.toNat]'(by omega) ≠ 0#8 := by
                                  intro h0
                                  have hs0 : BitVec.signExtend 32
                                      (vs.values[r.toNat]'(by omega)) = 0#32 := by rw [h0]; rfl
                                  exact absurd hs0 (by assumption)
                                have hv1 : vs.values[r.toNat]?.getD 0#8 = 1#8 := by
                                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                  rcases hr_dom with h0 | h1 | hff
                                  · exact absurd h0 hne0
                                  · exact h1
                                  · exfalso
                                    have hslt := (mh_sext32_slt0_iff (Or.inr (Or.inr hff))).mpr hff
                                    rw [hnslt] at hslt; cases hslt
                                have hcl := mh_andMatch_closed_true_step hvals hr_lt hv1 hgl_eq
                                  heq_gl hclosed2
                                exact ⟨hcnt_le, hcnt_le, by bv_alg, repr_f, lm2,
                                  hrl_f.trans hrl2, hlml2, hrepr_f, hcnt_m, hdom2, hnz2, htmp2,
                                  fun idx hi => hcl idx (by bv_alg), h2_rev, hmc_f⟩
          · ftactic =>
              have hj_eq : j.toNat = congGateArity mword := by bv_alg
              rw [hj_eq] at hclosed2
              exact ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2,
                fun _ => ⟨hcnt_m, hclosed2, h2_rev, htmp2⟩, hmc⟩

private noncomputable abbrev maLoop1Expr {V : Ty → Type} {L : List Ty → Type}
    (scr_p repr_p vals_p tmp_p lm_p cv2 : V i64) (ent ua ea_bv : V i32) : Expr V L [.bool] :=
  .group (sig := [[i32, i32]]) (fun Js => .cons (fun p =>
    .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.snd.fst, (.var ua, ()))⟩ fun c_lt =>
    .jnz (.var c_lt.fst) (
      .let_ ⟨.zext 32 64, (.var p.snd.fst, ())⟩ fun k64 =>
      .let_ ⟨.mul i64, (.var k64.fst, (.imm 4, ()))⟩ fun off =>
      .let_ ⟨.add i64, (.var tmp_p, (.var off.fst, ()))⟩ fun tp =>
      .load i32 (.var tp.fst) fun ld =>
      .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun ld64 =>
      .let_ ⟨.cmp .uge i64 .bool rfl, (.var ld64.fst, (.var cv2, ()))⟩ fun c_oob =>
      .jnz (.var c_oob.fst) (
        .group (sig := [[i32]]) (fun Jc => .cons (fun pc =>
          .let_ ⟨.cmp .ult i32 .bool rfl, (.var pc.fst, (.var p.snd.fst, ()))⟩ fun cc =>
          .jnz (.var cc.fst) (
            .let_ ⟨.zext 32 64, (.var pc.fst, ())⟩ fun c64 =>
            .let_ ⟨.mul i64, (.var c64.fst, (.imm 4, ()))⟩ fun coff =>
            .let_ ⟨.add i64, (.var tmp_p, (.var coff.fst, ()))⟩ fun ctp =>
            .load i32 (.var ctp.fst) fun cld =>
            .let_ ⟨.zext 32 64, (.var cld, ())⟩ fun cld64 =>
            .let_ ⟨.add i64, (.var lm_p, (.var cld64.fst, ()))⟩ fun clp =>
            .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8 =>
            .store (.var z8.fst) (.var clp.fst) (
              .let_ ⟨.add i32, (.var pc.fst, (.imm 1, ()))⟩ fun c1 =>
              .jump Jc.fst (.var c1.fst, ()))
          ) (.ret (.imm false, ()))
        ) .nil) fun Jc => .jump Jc.fst (.imm 0, ())
      ) (
        .group (sig := [[i32]]) (fun _Jm => .cons (fun mk' =>
          .let_ ⟨.add i32, (.var p.snd.fst, (.imm 1, ()))⟩ fun k1 =>
          .jump Js.fst (.var mk'.fst, (.var k1.fst, ()))
        ) .nil) fun Jm =>
        .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun ld64b =>
        .let_ ⟨.add i64, (.var lm_p, (.var ld64b.fst, ()))⟩ fun lp =>
        .load i8 (.var lp.fst) fun lm_v =>
        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8b =>
        .let_ ⟨.zext 8 32, (.var lm_v, ())⟩ fun lv32 =>
        .let_ ⟨.zext 8 32, (.var z8b.fst, ())⟩ fun z32b =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var lv32.fst, (.var z32b.fst, ()))⟩ fun c_z =>
        .jnz (.var c_z.fst) (
          .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun ld64c =>
          .let_ ⟨.add i64, (.var lm_p, (.var ld64c.fst, ()))⟩ fun lp2 =>
          .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun one8 =>
          .store (.var one8.fst) (.var lp2.fst) (
            .let_ ⟨.add i32, (.var p.fst, (.imm 1, ()))⟩ fun mk1 =>
            .jump Jm.fst (.var mk1.fst, ()))
        ) (.jump Jm.fst (.var p.fst, ()))
      )
    ) (
      .group (sig := [[.bool, i32, i32]]) (fun _J2 => .cons (fun p2 =>
        .group (sig := [[i32]]) (fun J3 => .cons (fun pkc =>
          .let_ ⟨.cmp .ult i32 .bool rfl, (.var pkc.fst, (.var ua, ()))⟩ fun c3 =>
          .jnz (.var c3.fst) (
            .let_ ⟨.zext 32 64, (.var pkc.fst, ())⟩ fun kc64 =>
            .let_ ⟨.mul i64, (.var kc64.fst, (.imm 4, ()))⟩ fun koff =>
            .let_ ⟨.add i64, (.var tmp_p, (.var koff.fst, ()))⟩ fun ktp =>
            .load i32 (.var ktp.fst) fun kld =>
            .let_ ⟨.zext 32 64, (.var kld, ())⟩ fun kld64 =>
            .let_ ⟨.add i64, (.var lm_p, (.var kld64.fst, ()))⟩ fun klp =>
            .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z8c =>
            .store (.var z8c.fst) (.var klp.fst) (
              .let_ ⟨.add i32, (.var pkc.fst, (.imm 1, ()))⟩ fun kc1 =>
              .jump J3.fst (.var kc1.fst, ()))
          ) (
            .group (sig := [[.bool]]) (fun _Jres => .cons (fun pres =>
              .ret (.var pres.fst, ())
            ) .nil) fun Jres =>
            .jnz (.var p2.fst) (
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p2.snd.fst, (.var p.fst, ()))⟩ fun c_eq =>
              .jnz (.var c_eq.fst) (.jump Jres.fst (.imm true, ()))
                (.jump Jres.fst (.imm false, ()))
            ) (.jump Jres.fst (.imm false, ()))
          )
        ) .nil) fun J3 => .jump J3.fst (.imm 0, ())
      ) .nil) fun J2 =>
      maLoop2Expr scr_p repr_p vals_p lm_p ent ea_bv J2.fst
    )
  ) .nil) fun Js => .jump Js.fst (.imm 0, (.imm 0, ()))

private theorem ma_loop1_wp {Γ : Env}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {Q : Post [.bool]} {X : XPost} {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {g_len : Nat}
    {cv2 : BitVec 64} {ent ua ea_bv lhs mword : BitVec 32}
    {R : Mem 64 → Prop} {mj : Mem 64}
    (hcv2 : cv2.toNat = 2 * h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrl : vs.repr.length = 2 * h.max_vars.toNat)
    (hvl : vs.values.length = 2 * h.max_vars.toNat)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat)
    (htl : vs.tmp_lits.length = h.max_vars.toNat)
    (hlml : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hlm_clr : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hrepr : CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr)
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hg_le : g_len ≤ h.scratch_cap.toNat)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length)
    (hlhs : scr0[ent.toNat]? = some lhs)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (hrhs : ∀ k < congGateArity mword, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r.toNat < 2 * h.cur_vars.toNat)
    (hua_le : ua.toNat ≤ h.cur_vars.toNat)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent.toNat + 2)).take (congGateArity mword)).map BitVec.toNat))
    (hm0 : maHeap h hp vs vs.repr vs.lit_mark R mj)
    (hfail : ∀ repr' lm' m', repr'.length = 2 * h.max_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      maHeap h hp vs repr' lm' R m' → Q (false, ()) m')
    (hsucc : ∀ repr' lm' m', repr'.length = 2 * h.max_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        evalLitVal α (scr0[ent.toNat]?.getD 0#32).toNat =
          (List.range ua.toNat).all fun k =>
            evalLitVal α (vs.tmp_lits[k]?.getD 0#32).toNat) →
      maHeap h hp vs repr' lm' R m' → Q (true, ()) m') :
    wp Γ Q X (maLoop1Expr h.scratch_buf h.repr h.values h.tmp_lits h.lit_mark
      cv2 ent ua ea_bv) mj := by
  unfold maLoop1Expr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i32]) (maLoop1Inv h hp vs ua R)
        (fun (_, k, _) _ => ua.toNat - k.toNat)
        (fun J1 hJ1 => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨Nat.zero_le _, Nat.zero_le _, vs.lit_mark,
                hlml, fun x hx => Or.inl (hlm_clr x hx),
                fun x hx => by
                  by_cases hlt : x < 2 * h.max_vars.toNat
                  · exact absurd (hlm_clr x hlt) hx
                  · rw [List.getElem?_eq_none (by omega)] at hx
                    exact absurd hx (by decide),
                fun _ hp => absurd hp (Nat.not_lt_zero _), ?_, hm0⟩
              unfold mhLmCount
              rw [show BitVec.toNat (0 : BitVec 32) = 0 from rfl, List.countP_eq_zero]
              intro x hx; rw [List.mem_range] at hx
              rw [hlm_clr x (by omega)]; decide)
        (fun J1 ⟨marked, k, _⟩ ml ⟨hk_le, hmr_le, lm1, hlml1, hdom1, hnz1,
            htmp1, hcnt1, hml⟩ ih1 => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk_lt : k.toNat < ua.toNat := by bv_alg
                have hoob : 2 * h.cur_vars.toNat ≤ vs.tmp_lits[k.toNat].toNat := by
                  bv_alg
                refine wp_loop_inv (ts := [i32])
                  (fun (c, ()) mc => c.toNat ≤ k.toNat ∧ ∃ lmc : List (BitVec 8),
                    lmc.length = 2 * h.max_vars.toNat ∧
                    (∀ y, lmc[y]?.getD 0#8 ≠ 0#8 →
                      ∃ p, c.toNat ≤ p ∧ p < k.toNat ∧
                        (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧
                        y < 2 * h.cur_vars.toNat) ∧
                    (∀ p, c.toNat ≤ p → p < k.toNat →
                      (vs.tmp_lits[p]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                    maHeap h hp vs vs.repr lmc R mc)
                  (fun (c, ()) _ => k.toNat - c.toNat)
                  (fun Jc hJc => by
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Nat.zero_le _, lm1, hlml1, fun y hy => by
                          obtain ⟨p, hp, hpy, hyl⟩ := hnz1 y hy
                          exact ⟨p, Nat.zero_le _, hp, hpy, hyl⟩,
                          fun p _ hp => (htmp1 p hp).1, hml⟩)
                  (fun Jc ⟨c, ()⟩ mc ⟨hc_le, lmc, hlmlc, hnzc, hltc, hmc⟩ ihc => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_lt : c.toNat < k.toNat := by bv_alg
                          have hval_lt : (vs.tmp_lits[c.toNat]' (by omega)).toNat <
                              2 * h.cur_vars.toNat := by
                            have q := hltc c.toNat (Nat.le_refl _) hc_lt
                            rwa [List.getElem?_eq_getElem (by omega),
                              Option.getD_some] at q
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_alg
                            · ftactic =>
                                refine ⟨by bv_alg,
                                  lmc.set vs.tmp_lits[c.toNat].toNat 0#8,
                                  by simp [hlmlc], fun y hy => ?_,
                                  fun p hp1 hp2 => hltc p (by bv_alg) hp2, ?_⟩
                                · have hc_tl : c.toNat < vs.tmp_lits.length := by omega
                                  have hy' : (lmc.set (vs.tmp_lits[c.toNat]?.getD
                                      0#32).toNat 0#8)[y]?.getD 0#8 ≠ 0#8 := by
                                    rw [List.getElem?_eq_getElem hc_tl,
                                      Option.getD_some]; exact hy
                                  obtain ⟨p, hp1, hp2, hpy, _⟩ := mh_clear_lm_nz_step
                                    hc_lt (by rw [List.getElem?_eq_getElem hc_tl,
                                      Option.getD_some]; omega)
                                    (fun z hz => by
                                      obtain ⟨q, hq1, hq2, hqz, hzl⟩ := hnzc z hz
                                      exact ⟨q, hq1, hq2, hqz, by omega⟩) hy'
                                  have hlt_p := hltc p (by omega) hp2
                                  rw [hpy] at hlt_p
                                  exact ⟨p, by bv_alg, hp2, hpy, hlt_p⟩
                                · framecalc
                      · ftactic =>
                          have hc_eq : c.toNat = k.toNat := by bv_alg
                          rw [hc_eq] at hnzc
                          have hclr := mh_congLitMarksClear_of_clear (mv :=
                            h.max_vars.toNat) fun y hy => by
                            obtain ⟨p, hp1, hp2, _, hyl⟩ := hnzc y hy
                            exact ⟨p, hp1, hp2, by omega⟩
                          exact hfail vs.repr lmc mc hrl hlmlc hclr hrepr hmc)
            · ftactic =>
                have hk_lt : k.toNat < ua.toNat := by bv_alg
                have hl_lt : vs.tmp_lits[k.toNat].toNat < 2 * h.cur_vars.toNat := by
                  bv_alg
                refine wp_join_group (ts := [i32])
                  (fun (mk_out, ()) m' => mk_out.toNat ≤ k.toNat + 1 ∧
                    maLoop1Inv h hp vs ua R (mk_out, k + 1#32, ()) m') ?_ ?_
                · rintro _ ⟨mk_out, _⟩ m' ⟨hmk_le, hinv_nxt⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic => bv_alg
                    · ftactic => exact hinv_nxt
                · intro Jm hJm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hl0_raw : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) =
                            0#8 := by bv_alg
                        exact ma_loop1_mark_step hcv_le hk_lt hua_le hlml1 (by omega)
                          hl_lt hl0_raw hcnt1 hdom1 hnz1 htmp1 hmr_le
                          (by dsimp only [maHeap]; framecalc)
                    · ftactic =>
                        have hne0 : lm1[vs.tmp_lits[k.toNat].toNat]'(by omega) ≠
                            0#8 := fun h => absurd (by rw [h]; rfl) hc
                        exact ma_loop1_nomark_step hcv_le hk_lt hua_le hlml1 (by omega)
                          hl_lt hne0 hcnt1 hdom1 hnz1 htmp1 hmr_le hml
            · ftactic =>
                have hk_eq : k.toNat = ua.toNat := by bv_alg
                rw [hk_eq] at hmr_le hnz1 htmp1
                refine wp_join_group (ts := [.bool, i32, i32])
                  (maLoop2Post F_cur h hp vs scr0 ent ua marked mword R) ?_ ?_
                · rintro _ ⟨ok, cnt, _⟩ mp ⟨repr2, lm2, hrl2, hlml2, hrepr2, hnz2,
                      hok2, hmp⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i32])
                        (fun (kc, _) m3 => kc.toNat ≤ ua.toNat ∧
                          ∃ lm3 : List (BitVec 8), lm3.length = 2 * h.max_vars.toNat ∧
                            (∀ y, lm3[y]?.getD 0#8 ≠ 0#8 →
                              ∃ p, kc.toNat ≤ p ∧ p < ua.toNat ∧
                                (vs.tmp_lits[p]?.getD 0#32).toNat = y ∧
                                y < 2 * h.cur_vars.toNat) ∧
                            maHeap h hp vs repr2 lm3 R m3)
                        (fun (kc, _) _ => ua.toNat - kc.toNat) ?_ ?_
                      · intro J3 hJ3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨Nat.zero_le _, lm2, hlml2, fun y hy => by
                              obtain ⟨q, hq1, hq2⟩ := hnz2 y hy
                              exact ⟨q, Nat.zero_le _, hq1, hq2, by
                                rw [← hq2]; exact (htmp1 q hq1).1⟩, hmp⟩
                      · rintro J3 ⟨kc, _⟩ m3 ⟨hkc_le, lm3, hlml3, hnz3, hmk3⟩ ih3
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkc_lt : kc.toNat < ua.toNat := by bv_alg
                              have hval_lt : (vs.tmp_lits[kc.toNat]' (by omega)).toNat <
                                  2 * h.cur_vars.toNat := by
                                have q := (htmp1 kc.toNat hkc_lt).1
                                rwa [List.getElem?_eq_getElem (by omega),
                                  Option.getD_some] at q
                              sym =>
                                fsteps_nogrp
                                · ftactic => bv_alg
                                · ftactic =>
                                    refine ⟨by bv_alg,
                                      lm3.set vs.tmp_lits[kc.toNat].toNat 0#8,
                                      by simp [hlml3], fun y hy => ?_, ?_⟩
                                    · have hkc_tl : kc.toNat < vs.tmp_lits.length :=
                                        by omega
                                      have hy' : (lm3.set (vs.tmp_lits[kc.toNat]?.getD
                                          0#32).toNat 0#8)[y]?.getD 0#8 ≠ 0#8 := by
                                        rw [List.getElem?_eq_getElem hkc_tl,
                                          Option.getD_some]; exact hy
                                      obtain ⟨p, hp1, hp2, hpy, _⟩ :=
                                        mh_clear_lm_nz_step hkc_lt
                                          (by rw [List.getElem?_eq_getElem hkc_tl,
                                            Option.getD_some]; omega)
                                          (fun z hz => by
                                            obtain ⟨q, hq1, hq2, hqz, hzl⟩ := hnz3 z hz
                                            exact ⟨q, hq1, hq2, hqz, by omega⟩) hy'
                                      exact ⟨p, by bv_alg, hp2, hpy,
                                        (htmp1 p hp2).1 |> fun hlt => hpy ▸ hlt⟩
                                    · framecalc
                          · ftactic =>
                              have hkc_eq : kc.toNat = ua.toNat := by bv_alg
                              rw [hkc_eq] at hnz3
                              have hclr3 := mh_congLitMarksClear_of_clear (mv :=
                                h.max_vars.toNat) fun y hy => by
                                obtain ⟨p, hp1, hp2, _, _⟩ := hnz3 y hy
                                exact ⟨p, hp1, hp2, by omega⟩
                              refine wp_join_group (ts := [.bool])
                                (fun (res, _) m' => m' = m3 ∧
                                  (res = true → ok = true ∧ cnt = marked)) ?_ ?_
                              · rintro _ ⟨res, _⟩ m' ⟨rfl, hres⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    cases res
                                    · exact hfail repr2 lm3 m' hrl2 hlml3 hclr3 hrepr2 hmk3
                                    · obtain ⟨hok_t, hcnt_t⟩ := hres rfl
                                      obtain ⟨hcnt_m, hclosed, h2_rev, htmp2_ok⟩ :=
                                        hok2 hok_t
                                      have hsound := mh_andMatch_sound_post hcnt_m
                                        (by rw [hcnt_t]) hand hscr_len hclosed h2_rev
                                        htmp2_ok
                                      exact hsucc repr2 lm3 m' hrl2 hlml3 hclr3 hrepr2
                                        (fun α hα => by
                                          rw [hlhs, Option.getD_some]
                                          exact hsound α hα) hmk3
                              · intro Jres hJres
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨rfl, fun _ =>
                                        ⟨by assumption, by assumption⟩⟩
                                  · ftactic => exact ⟨rfl, fun hf => absurd hf (by decide)⟩
                                  · ftactic => exact ⟨rfl, fun hf => absurd hf (by decide)⟩
                · intro J2 hJ2
                  exact ma_loop2_wp hFind hJ2 hcv_le hrl hvl hsl hrepr hvals hg_le hge_g
                    hea_eq hscr_eq hrhs hmr_le hua_le hlml1 hdom1 hnz1 htmp1 hcnt1 hml)

public theorem kissat_congruence_match_and_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec) :
    ∀ a m Q X, congMatchAndSpec a m Q X →
      Func.wp Γ kissat_congruence_match_and_body a m Q X := by
  rintro ⟨hp, ent, ua, raw, ⟨⟩⟩ m0 Q X ⟨maxA, F_cur, h, vs, scr0, g_len, R,
    hmaxA, hmx, hcv_le, hsc_bd, hlen, hvals, hlm_clr, hrepr, hg_le, hscr_eq, hgat, htag,
    hraw_false, hraw_true, hua_le, hm0, hQ⟩
  unfold dimacsBound at hmx hsc_bd
  unfold congAndArityMax at hmaxA
  obtain ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, hge_g, har_le_cv, har_le_max,
    heff_le, heff_term, heff_rhs, hand_ng⟩ := mh_andMatch_gate_facts hgat htag
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hrl : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length := by
    have hidx : ent.toNat + 2 + congGateArity mword - 1 < g_len := by omega
    have hs := hscr_eq _ hidx
    rw [List.getElem?_eq_getElem (by omega)] at hs
    by_cases hl : ent.toNat + 2 + congGateArity mword ≤ scr0.length
    · exact hl
    · rw [List.getElem?_eq_none (by omega)] at hs; cases hs
  have hmword_buf : vs.scratch_buf[ent.toNat + 1]'(by omega) = mword := by
    have h := hscr_eq (ent.toNat + 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega), hmword, Option.some_inj] at h
    exact h
  have hfail : ∀ repr' lm' m', repr'.length = 2 * h.max_vars.toNat →
      lm'.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      maHeap h hp vs repr' lm' R m' → Q (false, ()) m' := by
    intro repr' lm' m' hr' hl' hclr' hrep' hm'
    exact hQ false repr' lm' m' hr' hl' hclr' hrep' (by simp)
      (by rw [ma_arrSet_upd]; exact hm')
  rw [ma_arrSet_eq] at hm0
  unfold Func.wp kissat_congruence_match_and_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail vs.repr vs.lit_mark m0 hrl hlml hlm_clr hrepr hm0
    · ftactic => exact hfail vs.repr vs.lit_mark m0 hrl hlml hlm_clr hrepr hm0
    · ftactic => exact hfail vs.repr vs.lit_mark m0 hrl hlml hlm_clr hrepr hm0
    · ftactic =>
        have hng : (mword &&& congGarbFlag) = 0#32 := by
          unfold congGarbFlag
          rw [hmword_buf] at hc
          bv_alg
        obtain ⟨heff_ge2, hand⟩ := hand_ng hng
        have har_ge2 : 2 ≤ congGateArity mword := Nat.le_trans heff_ge2 heff_le
        refine wp_join_group (ts := [i32])
          (fun (ea_bv, ()) m => ea_bv.toNat = congGateArity mword ∧ m = m0) ?_ ?_
        · rintro _ ⟨ea_bv, ⟨⟩⟩ mj ⟨hea_eq, rfl⟩
          have hua_ge2 : 2 ≤ ua.toNat := by bv_alg
          have hua_le_max : ua.toNat ≤ congAndArityMax := by
            unfold congAndArityMax; bv_alg
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => exact hfail vs.repr vs.lit_mark mj hrl hlml hlm_clr hrepr hm0
            · ftactic =>
                have hua_ar : ua.toNat ≤ congGateArity mword := by rw [← hea_eq]; bv_alg
                have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat := by
                  rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega
                exact ma_raw_true_wp hcv_bd hsl hg_le htl hcv_le hua_ge2 hua_le_max hua_le
                  hua_ar hea_eq hge_g hscr_len hlhs hscr_eq heff_ge2 heff_le heff_term
                  heff_rhs hand (hraw_true (by assumption)) hm0
                  (fun m' hm' => hfail vs.repr vs.lit_mark m' hrl hlml hlm_clr hrepr hm')
                  (fun m' hsound hm' => hQ true vs.repr vs.lit_mark m' hrl hlml hlm_clr hrepr
                    (fun _ => ⟨hua_ge2, hua_le_max, hsound⟩) (by rw [ma_arrSet_upd]; exact hm'))
            · ftactic =>
                have hrhs := hraw_false hc
                rw [hmword, Option.getD_some] at hrhs
                have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat := by
                  rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega
                have heff_eq : eff_arity = congGateArity mword :=
                  mh_eff_eq_arity_of_all_lt hcv_bd heff_le heff_term hrhs
                rw [heff_eq] at hand
                have hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by
                  rw [BitVec.toNat_shiftLeft]
                  have : h.cur_vars.toNat < 2 ^ 63 := by omega
                  simp only [Nat.shiftLeft_eq, Nat.pow_one]
                  omega
                exact ma_loop1_wp hFind hcv2 hcv_le hrl hvl hsl htl hlml hlm_clr
                  hrepr hvals hg_le hge_g hscr_len hlhs hea_eq hscr_eq hrhs hua_le hand hm0
                  hfail (fun repr' lm' m' hr' hl' hclr' hrep' hsound hm' =>
                    hQ true repr' lm' m' hr' hl' hclr' hrep'
                      (fun _ => ⟨hua_ge2, hua_le_max, hsound⟩) (by rw [ma_arrSet_upd]; exact hm'))
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [hmword_buf] at hc ⊢
                exact ⟨(congGateArity_of_eq3 hc).symm, rfl⟩
            · ftactic =>
                rw [hmword_buf] at hc ⊢
                exact ⟨(congGateArity_of_ne3 hc).symm, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
