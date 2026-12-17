/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHash
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag0
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Gate Re-Evaluation WP Proof (`Proofs.Congruence.kissat_congruence_eval_gate`)

Canonical V2 `Func.wp` proof for `kissat_congruence_eval_gate` against `congEvalGateSpec`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Extracted Sub-Expressions (`SubExpr` v2) & Pure Micro-Kit -/

private c0_subexpr_slice! evPrologueSub from kissat_congruence_eval_gate_body at []
  cut [k_j233 at [to_jnz, jnzF, to_group, body 0, to_group, body 0,
    to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]
private c0_subexpr! evJ233Full from kissat_congruence_eval_gate_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0,
    to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]
private c0_subexpr_slice! evJ233Slice from evJ233Full at []
  cut [k_copy at [entry],
       k_fin at [body 0, to_jnz, jnzF, to_group, body 0],
       k_raw at [body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry,
         to_jnz, jnzT],
       k_norm at [body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry,
         to_jnz, jnzF]]
private c0_subexpr! evCopySub from evJ233Full at [entry]
private c0_subexpr! evRawSub from evJ233Full at
  [body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
private c0_subexpr! evNormSub from evJ233Full at
  [body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]
private c0_subexpr_slice! evRawSlice from evRawSub at []
  cut [k_t0 at [entry, to_jnz, jnzT],
       k_t2 at [entry, to_jnz, jnzF, entry, to_jnz, jnzT, to_jnz, jnzT, to_load]]
private c0_subexpr! evRawTag0Sub from evRawSub at [entry, to_jnz, jnzT]
private c0_subexpr! evRawTag2LoadSub from evRawSub at
  [entry, to_jnz, jnzF, entry, to_jnz, jnzT, to_jnz, jnzT, to_load]
private c0_subexpr_slice! evNormSlice from evNormSub at []
  cut [k_disp at [body 0, body 0],
       k_scl at [body 0, entry, to_jnz, jnzT],
       k_scm at [body 0, entry, to_jnz, jnzF, body 0],
       k_grb1 at [body 0, entry, to_jnz, jnzF, entry, to_jnz, jnzT, body 0],
       k_grb0 at [entry, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr! evScanLoopSub from evNormSub at [body 0, entry, to_jnz, jnzT]
private c0_subexpr! evScanModeSub from evNormSub at [body 0, entry, to_jnz, jnzF, body 0]
private c0_subexpr! evHtGarbSub from evNormSub at [entry, to_jnz, jnzT, to_jnz, jnzT]

private noncomputable def evFinishJoinExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g ht_off64 ht_sz64 ctrl64 scrPtr tmpPtr : V i64)
    (next_ep lhs' htag' har' : V i32) (nh' ch' irw is_rehash : V .bool) : Expr V L [i64] :=
  evL2 (.mul i64) (.var ht_sz64) (.imm 3) fun v434 =>
  .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun (v435, ()) =>
  evL2 (.lshr i64) (.var v434) (.var v435) fun v436 =>
  .group (sig := [[.bool, .bool]]) (fun (_J437, ()) => .cons (fun (p437_0, (p437_1, ())) =>
    evFinishExpr hp g scrPtr tmpPtr lhs' is_rehash irw p437_0 p437_1) .nil) fun (J437, ()) =>
  evHashExpr hp g ht_off64 ht_sz64 ctrl64 scrPtr tmpPtr v436 next_ep lhs' htag' har' nh' ch' irw
    J437

private noncomputable def evNormalDispatchExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g ht64 sz64 ctrl64 scrPtr tmpPtr valPtr : V i64)
    (next_ep arity gtype eff_a raw_lhs mode dst_lit : V i32) (is_simp : V .bool)
    (J335 : L [i32, i32, i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var gtype, ())⟩ fun (v536, ()) =>
  .let_ ⟨.sext 32 64, (.imm 32, ())⟩ fun (v537, ()) =>
  evL2 (.shl i64) (.var v536) (.var v537) fun v538 =>
  .let_ ⟨.zext 32 64, (.var eff_a, ())⟩ fun (v539, ()) =>
  evL2 (.or i64) (.var v538) (.var v539) fun v540 =>
  .call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
    (.var hp, (.var ht64, (.var sz64, (.var g, (.var v540, ()))))) fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool]]) (fun (_J541, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, (p5, ())))))) =>
      .jump J335 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, (.var p5, ()))))))) .nil)
    fun (J541, ()) =>
  evCmp32 .eq (.var gtype) (.imm 0) fun v542 => .jnz (.var v542) (
    evTag0Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep arity gtype eff_a
      raw_lhs mode dst_lit is_simp J541) (
    .group (sig := [[i32, i32, i32, .bool, .bool, .bool]]) (fun (_J543, ()) =>
      .cons (fun (q0, (q1, (q2, (q3, (q4, (q5, ())))))) =>
        .jump J541 (.var q0, (.var q1, (.var q2, (.var q3, (.var q4, (.var q5, ()))))))) .nil)
      fun (J543, ()) =>
    .group (sig := [[]]) (fun (_J544, ()) => .cons (fun () =>
      evTag2Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep eff_a gtype raw_lhs
        mode dst_lit is_simp J543) .nil) fun (J544, ()) =>
    evCmp32 .eq (.var gtype) (.imm 1) fun v545 => .jnz (.var v545) (
      evTag1Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep arity gtype eff_a
        raw_lhs mode dst_lit is_simp J543 J544) (.jump J544 ()))

private theorem ev_bridge_prologue (hp g ht_off ht_sz : Val i64) (next_ep : Val i32)
    (ctrl_off : Val i64) :
    kissat_congruence_eval_gate_body Val Cont (hp, g, ht_off, ht_sz, next_ep, ctrl_off, ()) =
    evPrologueSub hp g ctrl_off fun scr tmp vals rl mw ar gt md ir ireh ismp dst =>
      evJ233Full hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md ir ireh ismp dst :=
  evPrologueSub_eq hp g ht_off ht_sz next_ep ctrl_off

private theorem ev_bridge_j233 (hp g ht_off ht_sz : Val i64) (next_ep : Val i32)
    (ctrl_off scr tmp vals : Val i64) (rl mw ar gt md : Val i32) (ir ireh ismp : Val .bool)
    (dst : Val i32) :
    evJ233Full hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md ir ireh ismp dst =
    evJ233Slice g scr rl mw gt ir ireh
      (fun J233 => evCopySub g scr tmp ar J233)
      (fun lhs' htag' har' nh' ch' irw =>
        evFinishJoinExpr hp g ht_off ht_sz ctrl_off scr tmp next_ep lhs' htag' har' nh' ch' irw
          ireh)
      (fun eff_a J335 => evRawSub hp g next_ep ctrl_off scr tmp rl gt eff_a J335)
      (fun eff_a J335 => evNormSub hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md
        ismp dst eff_a J335) :=
  evJ233Slice_eq hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md ir ireh ismp dst

private theorem ev_bridge_raw (hp g : Val i64) (next_ep : Val i32) (ctrl_off scr tmp : Val i64)
    (rl gt eff_a : Val i32) (J335 : Tup Cont [[i32, i32, i32, .bool, .bool, .bool]]) :
    evRawSub hp g next_ep ctrl_off scr tmp rl gt eff_a J335 =
    evRawSlice tmp rl gt eff_a J335
      (fun J336 => evRawTag0Sub g scr tmp rl eff_a J336)
      (fun J338 addr => evRawTag2LoadSub hp g next_ep ctrl_off scr tmp rl J338 addr) :=
  evRawSlice_eq hp g next_ep ctrl_off scr tmp rl gt eff_a J335

private theorem ev_bridge_norm (hp g ht_off ht_sz : Val i64) (next_ep : Val i32)
    (ctrl_off scr tmp vals : Val i64) (rl mw ar gt md : Val i32) (ismp : Val .bool)
    (dst eff_a : Val i32) (J335 : Tup Cont [[i32, i32, i32, .bool, .bool, .bool]]) :
    evNormSub hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md ismp dst eff_a J335 =
    evNormSlice vals rl gt ismp dst
      (evNormalDispatchExpr hp g ht_off ht_sz ctrl_off scr tmp vals next_ep ar gt eff_a rl md dst
        ismp J335.1)
      (fun J436 => evScanLoopSub tmp vals eff_a J436)
      (fun J436 => evScanModeSub tmp md eff_a J436)
      (evHtGarbSub hp g ht_off ht_sz scr mw gt eff_a)
      (evHtGarbSub hp g ht_off ht_sz scr mw gt eff_a) :=
  evNormSlice_eq hp g ht_off ht_sz next_ep ctrl_off scr tmp vals rl mw ar gt md ismp dst eff_a J335

private theorem ev_ite_pos {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private theorem ev_ite_neg {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)
private theorem ev_eq_of_le_le {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2
private theorem ev_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.not_lt.mp h2)
private theorem ev_sub_lt_succ {n j : Nat} (h : j < n) : n - (j + 1) < n - j :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self j)
private theorem ev_lt_of_lt_succ_ne {k j : Nat} (hk : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne
private theorem ev_add2_comm (g j : Nat) : g + j + 2 = g + 2 + j := by
  rw [Nat.add_assoc, Nat.add_comm j 2, ← Nat.add_assoc]
private theorem ev_add_ne_of_ne (c : Nat) {a b : Nat} (h : a ≠ b) : c + b ≠ c + a :=
  fun he => h (Nat.add_left_cancel he).symm
private theorem ev_add1_lt_of_add2_le {a b c : Nat} (h : a + 2 + b ≤ c) : a + 1 < c :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + 1)) (Nat.le_add_right _ _)) h
private theorem ev_add2_k_lt {g k n c : Nat} (hk : k < n) (hn : g + 2 + n ≤ c) : g + 2 + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (g + 2)) hn
private theorem ev_zext64_lt {x : BitVec 32} {n : Nat} (h : x.toNat < n) :
    (x.setWidth 64).toNat < n := by rwa [Common.bv32_setWidth64_toNat]
private theorem ev_scr_buf_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hc
private theorem ev_tmp_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hc

private theorem ev_disj_step {g j idx : Nat} (h : idx < g + 2 ∨ g + 2 + (j + 1) ≤ idx) :
    g + 2 + j ≠ idx ∧ (idx < g + 2 ∨ g + 2 + j ≤ idx) := by
  rcases h with h1 | h2
  · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), Or.inl h1⟩
  · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2),
      Or.inr (Nat.le_of_succ_le h2)⟩

private theorem ev_bv32_succ {j : BitVec 32} {n b : Nat}
    (hj : j.toNat < n) (hn : n ≤ b) (hb : b < 2 * 2 ^ 28) : (j + 1#32).toNat = j.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hj hn))
    (Nat.lt_trans (Nat.succ_lt_succ hb) (by decide)))

private theorem ev_bv64_off_lt (k : Nat) {g : BitVec 64} {len scap : Nat}
    (hlen : len = scap) (hsc : scap < 2 ^ 28) (hlt : g.toNat + k < scap) :
    (g + BitVec.ofNat 64 k).toNat = g.toNat + k ∧ (g + BitVec.ofNat 64 k).toNat < len := by
  have heq := Common.bv64_add_off_toNat k (Nat.lt_trans hlt (Nat.lt_trans hsc (by decide)))
  exact ⟨heq, hlen.symm ▸ heq.symm ▸ hlt⟩

private theorem ev_ne_ffff_of_lt {x : BitVec 32} {cv mv : Nat}
    (h1 : x.toNat < 2 * cv) (h2 : cv ≤ mv) (h3 : mv < 2 * 2 ^ 28) : x ≠ 0xFFFFFFFF#32 := by
  intro h; subst h
  exact absurd (Nat.lt_of_lt_of_le h1
    (Nat.mul_le_mul_left 2 (Nat.le_trans h2 (Nat.le_of_lt h3)))) (by decide)
private theorem ev_gl_le_cap {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs) : g_len ≤ h.scratch_cap.toNat :=
  Nat.le_trans hok.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.le_of_lt hok.2.2.2.2.2.2.2.1.2.1)
private theorem ev_len_drop_take {α : Type _} {xs : List α} {off n : Nat}
    (h : off + n ≤ xs.length) : ((xs.drop off).take n).length = n := by
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left
    ((Nat.le_sub_iff_add_le (Nat.le_trans (Nat.le_add_right off n) h)).mpr (Nat.add_comm off n ▸ h))

private theorem ev_take_eq_drop_take {α : Type _} {xs ys : List α} {off n : Nat}
    (hxs : n ≤ xs.length) (hys : off + n ≤ ys.length) (heq : ∀ k < n, xs[k]? = ys[off + k]?) :
    xs.take n = (ys.drop off).take n := by
  have hlx : (xs.take n).length = n := List.length_take_of_le hxs
  refine List.ext_getElem (hlx.trans (ev_len_drop_take hys).symm) fun k hk1 _ => ?_
  have hk : k < n := hlx ▸ hk1
  have h := heq k hk
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hxs),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hys)] at h
  rw [List.getElem_take, List.getElem_take, List.getElem_drop]; exact Option.some.inj h

private theorem ev_drop_take_congr {α : Type _} {xs ys : List α} {off n : Nat}
    (hxs : off + n ≤ xs.length) (hys : off + n ≤ ys.length)
    (heq : ∀ k < n, xs[off + k]? = ys[off + k]?) : (xs.drop off).take n = (ys.drop off).take n := by
  have hlx := ev_len_drop_take hxs
  refine List.ext_getElem (hlx.trans (ev_len_drop_take hys).symm) fun k hk1 _ => ?_
  have hk : k < n := hlx ▸ hk1
  have h := heq k hk
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hxs),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hys)] at h
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  exact Option.some.inj h

private theorem ev_map_take_eq_range {α β : Type _} (f : α → β) (d : α) {xs : List α} {n : Nat}
    (hn : n ≤ xs.length) : (xs.take n).map f = (List.range n).map fun k => f (xs[k]?.getD d) := by
  have hlx : ((xs.take n).map f).length = n := by rw [List.length_map, List.length_take_of_le hn]
  have hlr : ((List.range n).map fun k => f (xs[k]?.getD d)).length = n := by
    rw [List.length_map, List.length_range]
  refine List.ext_getElem (hlx.trans hlr.symm) fun k hk1 _ => ?_
  have hk : k < n := hlx ▸ hk1
  rw [List.getElem_map, List.getElem_take, List.getElem_map, List.getElem_range,
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hn), Option.getD_some]

private theorem ev_scr_ge_of_tmp {tmp scr0 : List (BitVec 32)} {g_n n : Nat}
    (hn : 0 < n) (htl : n ≤ tmp.length) (heq : tmp[n - 1]? = scr0[g_n + 2 + (n - 1)]?) :
    g_n + 2 + n ≤ scr0.length := by
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.sub_lt hn Nat.zero_lt_one) htl)] at heq
  have hsum : g_n + 2 + (n - 1) + 1 = g_n + 2 + n := by
    rw [Nat.add_assoc (g_n + 2), Nat.sub_add_cancel hn]
  exact hsum ▸ Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp heq.symm).1

private theorem ev_scr_ge_of_rhs {scr0 : List (BitVec 32)} {g_n eff_n cv : Nat} (hge2 : 2 ≤ eff_n)
    (hrhs : ∀ k < eff_n, ∃ r, scr0[g_n + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * cv) : g_n + 2 + eff_n ≤ scr0.length := by
  have hpos : 0 < eff_n := Nat.lt_of_lt_of_le (by decide) hge2
  obtain ⟨r, hr, _, _⟩ := hrhs (eff_n - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
  have hsum : g_n + 2 + (eff_n - 1) + 1 = g_n + 2 + eff_n := by
    rw [Nat.add_assoc (g_n + 2), Nat.sub_add_cancel hpos]
  exact hsum ▸ Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hr).1

private theorem ev_set3_props {xs : List (BitVec 32)} {a b c : BitVec 32} {n : Nat}
    (h0 : 0 < xs.length) (h1 : 1 < xs.length) (h2 : 2 < xs.length)
    (ha : a.toNat < n) (hb : b.toNat < n) (hc : c.toNat < n) :
    let ys := ((xs.set 0 a).set 1 b).set 2 c
    ys[0]?.getD 0#32 = a ∧ ys[1]?.getD 0#32 = b ∧ ys[2]?.getD 0#32 = c ∧
    ∀ k < 3, (ys[k]?.getD 0#32).toNat < n := by
  dsimp only
  have h0s : (((xs.set 0 a).set 1 b).set 2 c)[0]?.getD 0#32 = a := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self h0, Option.getD_some]
  have h1s : (((xs.set 0 a).set 1 b).set 2 c)[1]?.getD 0#32 = b := by
    rw [List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by rw [List.length_set]; exact h1), Option.getD_some]
  have h2s : (((xs.set 0 a).set 1 b).set 2 c)[2]?.getD 0#32 = c := by
    rw [List.getElem?_set_self (by rw [List.length_set, List.length_set]; exact h2),
      Option.getD_some]
  refine ⟨h0s, h1s, h2s, fun k hk => ?_⟩
  rcases k with _ | _ | _ | k
  · rw [h0s]; exact ha
  · rw [h1s]; exact hb
  · rw [h2s]; exact hc
  · exact absurd (Nat.lt_of_add_lt_add_right
      (Nat.lt_of_add_lt_add_right (Nat.lt_of_add_lt_add_right hk))) (Nat.not_lt_zero k)

private abbrev EvGateKind (m : BitVec 32) : Prop :=
  ((m >>> 28).toNat = 0 ∧ 2 ≤ congGateArity m ∧ congGateArity m ≤ 64 ∨
    (m >>> 28).toNat = 3 ∧ 65 ≤ congGateArity m) ∨
  (m >>> 28).toNat = 1 ∧ 2 ≤ congGateArity m ∧ congGateArity m ≤ 4 ∨
  (m >>> 28).toNat = 2 ∧ congGateArity m = 3

private theorem ev_kind_decode {m gtype : BitVec 32} (hk : EvGateKind m)
    (hgt : gtype = if m >>> 28 = 3#32 then 0#32 else m >>> 28) :
    (gtype = 0#32 ∨ gtype = 1#32 ∨ gtype = 2#32) ∧
    (gtype = 0#32 → ((m >>> 28).toNat = 0 ∧ 2 ≤ congGateArity m ∧ congGateArity m ≤ 64 ∨
      (m >>> 28).toNat = 3 ∧ 65 ≤ congGateArity m)) ∧
    (gtype = 1#32 → (m >>> 28).toNat = 1 ∧ 2 ≤ congGateArity m ∧ congGateArity m ≤ 4) ∧
    (gtype = 2#32 → (m >>> 28).toNat = 2 ∧ congGateArity m = 3) := by
  have hec := ev_egtype_cases hgt.symm
  refine ⟨?_, fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · rcases hk with (⟨h0, _⟩ | ⟨h3, _⟩) | ⟨h1, _⟩ | ⟨h2, _⟩
    · left; rw [hgt, ev_ite_neg (fun h => by rw [h] at h0; cases h0)]
      exact BitVec.eq_of_toNat_eq h0
    · left; rw [hgt, ev_ite_pos (BitVec.eq_of_toNat_eq h3)]
    · right; left; rw [hgt, ev_ite_neg (fun h => by rw [h] at h1; cases h1)]
      exact BitVec.eq_of_toNat_eq h1
    · right; right; rw [hgt, ev_ite_neg (fun h => by rw [h] at h2; cases h2)]
      exact BitVec.eq_of_toNat_eq h2
  · rcases hec.1 h0 with hm0 | hm3 <;>
      (rcases hk with h03 | ⟨ht, _⟩ | ⟨ht, _⟩; · exact h03
       · first | (rw [hm0] at ht; cases ht) | (rw [hm3] at ht; cases ht)
       · first | (rw [hm0] at ht; cases ht) | (rw [hm3] at ht; cases ht))
  · have hm1 := hec.2.1 h1
    rcases hk with (⟨ht, _⟩ | ⟨ht, _⟩) | h14 | ⟨ht, _⟩ <;>
      first | exact h14 | (rw [hm1] at ht; cases ht)
  · have hm2 := hec.2.2 h2
    rcases hk with (⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩ | h23 <;>
      first | exact h23 | (rw [hm2] at ht; cases ht)

private theorem ev_tag2_stride3 {m : BitVec 32} (ha3 : congGateArity m = 3)
    (hcol : (m &&& 0x08000000#32) ≠ 0#32 →
      ((m >>> 28).toNat = 0 ∨ (m >>> 28).toNat = 1) ∧ congGateArity m = 2) :
    (m &&& 0x08000000#32) = 0#32 ∧ congGateStride m = 3 := by
  have hnc : (m &&& 0x08000000#32) = 0#32 := by
    by_cases h : (m &&& 0x08000000#32) = 0#32
    · exact h
    · exfalso; have hc := (hcol h).2; rw [ha3] at hc; cases hc
  refine ⟨hnc, ?_⟩; unfold congGateStride; rw [ev_ite_neg (fun h => h hnc), ha3]

private theorem ev_carve_scr_tl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  sep_perm [EvHeap] using hm
private theorem ev_pack_set_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits tmp' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits tmp') R m := by sep_perm [EvHeap] using hm
private theorem ev_pack_set_scr_tl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by sep_perm [EvHeap] using hm

private theorem ev_tag_arity_lo (gtype eff_a : BitVec 32) :
    (((gtype.setWidth 64 <<< (32 : BitVec 64)) ||| eff_a.setWidth 64) &&&
      0xFFFFFFFF#64).toNat = eff_a.toNat := by
  rw [BitVec.and_or_distrib_right]
  have h1 : ((gtype.setWidth 64 <<< (32 : BitVec 64)) &&& 0xFFFFFFFF#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change ((gtype.setWidth 64 <<< (32 : Nat)) &&& 0xFFFFFFFF#64).toNat = 0
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod_left]
  rw [h1, BitVec.zero_or, BitVec.toNat_and, Common.bv32_setWidth64_toNat,
    show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt eff_a.isLt]

private theorem ev_hash_gate_ok_self {maxA : Nat} {F_cur : List (List Nat)} {cv : Nat}
    {gtype htag harity lhs : BitVec 32} {tmp : List (BitVec 32)}
    (h : EvHashGateOk maxA F_cur cv gtype htag harity lhs tmp) :
    EvHashGateOk maxA F_cur cv htag htag harity lhs tmp :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Or.inl rfl,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem ev_and_gate_perm {F_cur : List (List Nat)} {lhs : Nat} {xs ys : List Nat}
    (hp : xs.Perm ys) (h : AndGateDef (cnfOfClauses F_cur) lhs ys) :
    AndGateDef (cnfOfClauses F_cur) lhs xs := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, fun x hx => h.2 x (hp.subset hx)⟩
  have h1 := andGateDef_eval hα h
  cases hl : evalLitVal α lhs
  · have hf : ys.all (evalLitVal α) = false := by rw [← h1, hl]
    rw [List.all_eq_false] at hf; obtain ⟨y, hy, hyf⟩ := hf
    exact ⟨litNeg y, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hp.symm.subset hy, rfl⟩),
      by rw [evalLitVal_litNeg, Bool.eq_false_iff.mpr hyf]; rfl⟩
  · exact ⟨lhs, List.mem_cons_self .., hl⟩

private theorem ev_and_all_of_perm {F_cur : List (List Nat)} {lhs : BitVec 32}
    {scr tmp : List (BitVec 32)} {g_n eff_n : Nat}
    (_hscr_ge : g_n + 2 + eff_n ≤ scr.length) (htmp_ge : eff_n ≤ tmp.length)
    (hp : (tmp.take eff_n).Perm ((scr.drop (g_n + 2)).take eff_n))
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat)) :
    AndGateDef (cnfOfClauses F_cur) lhs.toNat ((tmp.take eff_n).map BitVec.toNat) ∧
    (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      (List.range eff_n).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) := by
  have hand' := ev_and_gate_perm (hp.map BitVec.toNat) hand
  refine ⟨hand', fun α hα => ?_⟩
  rw [andGateDef_eval hα hand', ev_map_take_eq_range BitVec.toNat 0#32 htmp_ge, List.all_map]; rfl

private theorem ev_and_all_of_def {F_cur : List (List Nat)} {lhs : BitVec 32}
    {scr tmp : List (BitVec 32)} {g_n eff_n : Nat}
    (hscr_ge : g_n + 2 + eff_n ≤ scr.length) (htmp_ge : eff_n ≤ tmp.length)
    (htmp_eq : ∀ k < eff_n, tmp[k]? = scr[g_n + 2 + k]?)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat)) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      (List.range eff_n).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat :=
  (ev_and_all_of_perm hscr_ge htmp_ge
    (ev_take_eq_drop_take htmp_ge hscr_ge htmp_eq ▸ List.Perm.refl _) hand).2

private theorem ev_hash_gate_ok_of_gate {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g_n : Nat}
    {scr0 tmp : List (BitVec 32)} {raw_lhs mword gtype eff_a : BitVec 32}
    (hgat : CongGateAt maxA F_cur cv scr0 g_len g_n)
    (hg0 : scr0[g_n]? = some raw_lhs) (hg1 : scr0[g_n + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff_eq : eff_a.toNat ≤ congGateArity mword) (heff_lo : 2 ≤ eff_a.toNat)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ scr0.length) (htmp_ge : eff_a.toNat ≤ tmp.length)
    (htmp_i : ∀ k < eff_a.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      tmp[k]? = scr0[g_n + 2 + k]?)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ congGateArity mword → congGateArity mword ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hite_g : gtype = 2#32 → congGateArity mword = 3 →
      eff_a.toNat = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g_n + 2]?.getD 0#32).toNat (scr0[g_n + 3]?.getD 0#32).toNat
        (scr0[g_n + 4]?.getD 0#32).toNat) :
    EvHashGateOk maxA F_cur cv gtype gtype eff_a raw_lhs tmp := by
  obtain ⟨l', m', _, hl', hm', hraw_lt, _, _, har_cv, har_max, _, _, _, _, hsem⟩ := hgat
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  have hk0 : EvGateKind m' := by
    rcases (hsem hng).2 with ⟨h03, _⟩ | ⟨h1, h2, h4, _⟩ | ⟨h2, h3, _⟩
    · exact Or.inl h03
    · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
  have hkd := ev_kind_decode hk0 hgt
  refine ⟨hraw_lt, Nat.le_trans heff_eq har_cv, Nat.le_trans heff_eq har_max, heff_lo,
    fun k hk => (htmp_i k hk).1, Or.inl rfl,
    fun hg0' => ev_and_all_of_def hscr_ge htmp_ge (fun k hk => (htmp_i k hk).2) (hand_g hg0'),
    fun hg1' => ?_, fun hg2' => ?_, hkd.1⟩
  · obtain ⟨_, h2, h4⟩ := hkd.2.2.1 hg1'
    refine ⟨Nat.le_trans heff_eq h4, fun α hα => ?_⟩
    rw [ev_take_eq_drop_take htmp_ge hscr_ge (fun k hk => (htmp_i k hk).2)]
    exact hxor_g hg1' h2 h4 α hα
  · obtain ⟨_, har3⟩ := hkd.2.2.2 hg2'
    obtain ⟨heff3, hite⟩ := hite_g hg2' har3
    refine ⟨BitVec.eq_of_toNat_eq heff3, fun α hα => ?_⟩
    rw [(htmp_i 0 (heff3.symm ▸ by decide)).2, (htmp_i 1 (heff3.symm ▸ by decide)).2,
      (htmp_i 2 (heff3.symm ▸ by decide)).2]
    exact iteGateDef_eval hα hite

/-! ## 2. Post-Dispatch Hash & Finish Join (`ev_finish_join_wp`) -/

private abbrev EvJ334Pred (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool, .bool] → Mem 64 → Prop :=
  fun p mp => ∃ hp' vsp,
    (p.2.2.2.1 = true →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hp' vs0 vsp ∧
      EvHashGateOk maxA F_cur h0.cur_vars.toNat p.2.1 p.2.1 p.2.2.1 p.1 vsp.tmp_lits) ∧
    (p.2.2.2.1 = false →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp) ∧
    (p.2.2.2.2.2.1 = true → p.2.2.2.1 = true ∧ p.2.1 = 0#32 ∧ p.2.2.1 = 2#32) ∧
    EvHeap hp' hp vsp R mp

private theorem ev_finish_join_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hp' : FullHdr} {vs0 vsp : ArrVals} {hp g ht_off64 ht_sz64 ctrl64 : BitVec 64} {mp : Mem 64}
    {next_ep lhs' htag' har' : BitVec 32} {nh' ch' irw is_rehash : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hht_pos : 0 < ht_sz) (hg_lt : g.toNat < g_len)
    (hg_ht : g_len ≤ ht_off) (hht_le : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hht_o : ht_off64.toNat = ht_off) (hht_s : ht_sz64.toNat = ht_sz)
    (hctrl : ctrl64.toNat = ctrl_off)
    (hnh_t : nh' = true →
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp ∧
      EvHashGateOk maxA F_cur h0.cur_vars.toNat htag' htag' har' lhs' vsp.tmp_lits)
    (hnh_f : nh' = false →
      EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp)
    (hirw : irw = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32)
    (hmp : EvHeap hp' hp vsp R mp)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evFinishJoinExpr hp g ht_off64 ht_sz64 ctrl64 h0.scratch_buf h0.tmp_lits
      next_ep lhs' htag' har' nh' ch' irw is_rehash) mp := by
  subst hht_o hht_s hctrl; unfold evFinishJoinExpr
  have hQ2 : ∀ h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off64.toNat ht_sz64.toNat
        scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok huns hm' => hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  cases nh'
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [.bool, .bool]) (fun p mt => p.2.1 = false ∧ mt = mp)
          (fun _ p mt hp_mt => by
            rcases p with ⟨ch_o, keep_o, ⟨⟩⟩; rcases hp_mt with ⟨hkp, hmt⟩
            subst hkp hmt; rw [Blocks.get_here]
            have hokg := hnh_f rfl
            have hcfg := evCoreOkGarb_cfg hokg
            rw [← ev_scr_buf_congr hcfg, ← ev_tmp_congr hcfg]
            exact ev_finish_garb_wp Γ rfl hokg hmp hQ_all) ?_
        intro J437 hJ437
        unfold evHashExpr
        sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
  · obtain ⟨hokp, hgatep⟩ := hnh_t rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [.bool, .bool])
          (fun _ mt => ∃ ht' vst, vst.tmp_lits = vsp.tmp_lits ∧
            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off64.toNat
              ht_sz64.toNat scr0 scr_in h0 ht' vs0 vst ∧ EvHeap ht' hp vst R mt)
          (fun _ p mt hex => by
            rcases p with ⟨ch_o, keep_o, ⟨⟩⟩; rcases hex with ⟨ht', vst, htmp_eq, hokt, hmt⟩
            rw [Blocks.get_here, ← ev_scr_buf_congr hokt.1.hdr.cfg, ← ev_tmp_congr hokt.1.hdr.cfg]
            refine ev_finish_wp Γ hAddBin hDenseProp rfl hokt ?_ hmt hQ_all
            intro _ hir _
            obtain ⟨_, ht0, ha2⟩ := hirw hir
            have hcv_le := hokt.1.core.bounds.cur_vars_le
            have hcv_eq : ht'.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat hokt.1.hdr.cur_vars
            have hha2 : har'.toNat = 2 := by rw [ha2]; decide
            have h0_lt := hgatep.2.2.2.2.1 0 (hha2.symm ▸ by decide)
            have h1_lt := hgatep.2.2.2.2.1 1 (hha2.symm ▸ by decide)
            have hand_ev : ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs'.toNat =
                (evalLitVal α (vsp.tmp_lits[0]?.getD 0#32).toNat &&
                  evalLitVal α (vsp.tmp_lits[1]?.getD 0#32).toNat) := fun α hα => by
              have h := hgatep.2.2.2.2.2.2.1 ht0 α hα
              rw [hha2, List.range_succ, List.all_append, List.range_one, List.all_cons,
                List.all_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_true] at h
              exact h
            rw [htmp_eq]
            exact ⟨hgatep.1, Nat.le_trans (hha2 ▸ hgatep.2.1) (hcv_eq ▸ hcv_le), h0_lt, h1_lt,
              t2_and2_entails_bin hand_ev (Or.inl rfl),
              t2_and2_entails_bin hand_ev (Or.inr rfl)⟩) ?_
        intro J437 hJ437
        rw [← ev_scr_buf_congr hokp.1.hdr.cfg, ← ev_tmp_congr hokp.1.hdr.cfg]
        have hscp_p : hp'.scratch_cap = h0.scratch_cap :=
          congrArg FullHdrCfg.scratch_cap hokp.1.hdr.cfg
        exact ev_hash_wp Γ hEquiv hAndMatch hXorMatch hAddBin hDenseProp hmaxA hht_pos hg_lt
          hg_ht (hscp_p ▸ hht_le) rfl rfl rfl hokp (fun _ => hgatep)
          (fun _ h => ⟨(hirw h).2.1, (hirw h).2.2⟩) hmp hQ2
          fun ch_o keep_o h' vs' m' htmp' hok' hm' =>
            hJ437 (ch_o, keep_o, ()) m' ⟨h', vs', htmp', hok', hm'⟩

/-! ## 3. Raw-Extraction Mode (`is_raw_ext`, `ev_raw_ext_wp`) -/

private theorem ev_raw_ext_tag0_wp (Γ : Env) (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {raw_lhs mword gtype eff_a : BitVec 32} {J336 : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgtype : gtype = 0#32) (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff_lo : 2 ≤ eff_a.toNat) (heff_le : eff_a.toNat ≤ congGateArity mword)
    (hscr_eq : vsi.scratch_buf = scr_in) (hpref : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (hsent : eff_a.toNat < congGateArity mword →
      scr0[g.toNat + 2 + eff_a.toNat]? = some 0xFFFFFFFF#32)
    (hand_g : AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat))
    (htmp_i : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hJ336 : ∀ lhs' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J336 (lhs', nh', ch', ()) m') :
    wp Γ Q X (evRawTag0Sub g h0.scratch_buf h0.tmp_lits raw_lhs eff_a (J336, ())) m0 := by
  have hmx := hok.1.core.bounds.max_vars_lt
  have hsc := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hmx hsc
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl0 : vsi.tmp_lits.length = h0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hsl0 : vsi.scratch_buf.length = h0.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨l', m', _, hl', hm', hraw_lt, hbd_g, har_str, har_cv, har_max, _, hcol_g, _, _,
    hsem⟩ := hgat0
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  have hk0 : EvGateKind m' := by
    rcases (hsem hng).2 with ⟨h03, _⟩ | ⟨h1, h2, h4, _⟩ | ⟨h2, h3, _⟩
    · exact Or.inl h03
    · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
  have hmw_tag := (ev_kind_decode hk0 hgt).2.1 hgtype
  have hgl_cap : g_len ≤ h0.scratch_cap.toNat := ev_gl_le_cap hok
  have heff_pos : 0 < eff_a.toNat := Nat.lt_of_lt_of_le (by decide) heff_lo
  have heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat := Nat.le_trans heff_le har_cv
  have heff_max : eff_a.toNat ≤ maxA := Nat.le_trans heff_le har_max
  have heff_mv : eff_a.toNat ≤ h0.max_vars.toNat := Nat.le_trans heff_cv hcv_le
  have heff_tl : eff_a.toNat ≤ vsi.tmp_lits.length := htl0.symm ▸ heff_mv
  have hbd_ar : g.toNat + 2 + congGateArity m' ≤ g_len :=
    Nat.le_trans (Nat.add_le_add_left har_str _) hbd_g
  have hbd_eff : g.toNat + 2 + eff_a.toNat ≤ g_len :=
    Nat.le_trans (Nat.add_le_add_left heff_le _) hbd_ar
  have hscr_ge : g.toNat + 2 + eff_a.toNat ≤ scr0.length :=
    ev_scr_ge_of_tmp heff_pos heff_tl
      (htmp_i (eff_a.toNat - 1) (Nat.sub_lt heff_pos Nat.zero_lt_one)).2
  have htake_eq : vsi.tmp_lits.take eff_a.toNat = (scr0.drop (g.toNat + 2)).take eff_a.toNat :=
    ev_take_eq_drop_take heff_tl hscr_ge (fun k hk => (htmp_i k hk).2)
  unfold evRawTag0Sub
  refine wp_join_group (ts := [])
    (fun _ ms => ∃ tmps : List (BitVec 32), tmps.length = h0.max_vars.toNat ∧
      (tmps.take eff_a.toNat).Perm ((scr0.drop (g.toNat + 2)).take eff_a.toNat) ∧
      (∀ k < eff_a.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
      EvHeap h0 hp (vsi.set .tmp_lits tmps) R ms) ?_ ?_
  · intro _ _ ms hex
    rcases hex with ⟨tmps, htl_s, hperm, hlt_s, hms⟩
    rw [Blocks.get_here]
    let vsi_s := vsi.set .tmp_lits tmps
    have hok_s := evCoreOk_tmp hok htl_s
    have hscr_s : vsi_s.scratch_buf = vsi.scratch_buf :=
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi (by decide) tmps
    have htmp_s : vsi_s.tmp_lits = tmps := ArrVals.get_set_self vsi .tmp_lits tmps
    have heff_tms : eff_a.toNat ≤ tmps.length := htl_s.symm ▸ heff_mv
    refine wp_loop_inv (ts := [i32])
      (fun p mj => p.1.toNat ≤ eff_a.toNat ∧ ∃ scr : List (BitVec 32),
        scr.length = h0.scratch_cap.toNat ∧
        (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + p.1.toNat ≤ idx) →
          scr[idx]? = vsi.scratch_buf[idx]?) ∧
        (∀ k < p.1.toNat, scr[g.toNat + 2 + k]? = tmps[k]?) ∧
        (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf scr ⋆
          array (t := i32) h0.tmp_lits tmps ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi_s ⋆ R)) mj)
      (fun p _ => eff_a.toNat - p.1.toNat)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmc := ev_carve_scr_tl hms; rw [hscr_s, htmp_s] at hmc
            exact ⟨Nat.zero_le _, vsi.scratch_buf, hsl0, fun _ _ => rfl,
              fun _ h => absurd h (Nat.not_lt_zero _), hmc⟩)
      (fun _ pj mj hinv _ => by
        rcases pj with ⟨j, ⟨⟩⟩; rcases hinv with ⟨hj_le, scr, hsl, hfr, hcp, hmj⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < eff_a.toNat := hc
              rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from ev_bv32_succ hj_lt heff_mv hmx]
              exact ev_sub_lt_succ hj_lt
          · ftactic =>
              have hj_lt : j.toNat < eff_a.toNat := hc
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := ev_bv32_succ hj_lt heff_mv hmx
              have hj_tm : j.toNat < tmps.length := Nat.lt_of_lt_of_le hj_lt heff_tms
              have hj_sc : g.toNat + 2 + j.toNat < scr.length :=
                hsl.symm ▸ Nat.lt_of_lt_of_le (ev_add2_k_lt hj_lt hbd_eff) hgl_cap
              rename_i m_new _pk hpk_eq _ hm_new; rw [hpk_eq] at hm_new
              refine ⟨by rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]
                         exact Nat.succ_le_of_lt hj_lt,
                scr.set (g.toNat + 2 + j.toNat) (tmps[j.toNat]'hj_tm),
                by rw [List.length_set]; exact hsl,
                (fun idx hdis => by
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hdis
                  obtain ⟨hne, hdis'⟩ := ev_disj_step hdis
                  rw [List.getElem?_set_ne hne]; exact hfr idx hdis'),
                (fun k hk => by
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hk
                  by_cases hkj : k = j.toNat
                  · subst hkj; rw [List.getElem?_set_self hj_sc, List.getElem?_eq_getElem hj_tm]
                  · rw [List.getElem?_set_ne (ev_add_ne_of_ne (g.toNat + 2) hkj)]
                    exact hcp k (ev_lt_of_lt_succ_ne hk hkj)),
                by rw [ev_add2_comm g.toNat j.toNat] at hm_new; fperm hm_new⟩
          · ftactic =>
              have hj_eq : j.toNat = eff_a.toNat := ev_eq_of_le_not_lt hj_le hc
              rw [hj_eq] at hfr hcp
              have hm_p : EvHeap h0 hp (vsi_s.set .scratch_buf scr) R mj :=
                ev_pack_set_scr_tl (by rw [htmp_s]; fperm hmj)
              have hscr_ge_s : g.toNat + 2 + eff_a.toNat ≤ scr.length :=
                hsl.symm ▸ Nat.le_trans hbd_eff hgl_cap
              have htake_scr : (scr.drop (g.toNat + 2)).take eff_a.toNat = tmps.take eff_a.toNat :=
                (ev_take_eq_drop_take heff_tms hscr_ge_s fun k hk => (hcp k hk).symm).symm
              obtain ⟨hand_s, hev_s⟩ := ev_and_all_of_perm hscr_ge heff_tms hperm hand_g
              have hg0_gl : g.toNat < g_len :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
                  (Nat.le_trans (Nat.le_add_right _ _) hbd_eff)
              have hg1_gl : g.toNat + 1 < g_len := ev_add1_lt_of_add2_le hbd_eff
              have hget0 : scr[g.toNat]? = some l' := by
                rw [hfr g.toNat (Or.inl (Nat.lt_add_of_pos_right (by decide : 0 < 2))), hscr_eq,
                  hpref g.toNat hg0_gl, hg0]
              have hget1 : scr[g.toNat + 1]? = some m' := by
                rw [hfr (g.toNat + 1) (Or.inl (Nat.lt_succ_self _)), hscr_eq,
                  hpref (g.toNat + 1) hg1_gl, hg1]
              have hgat' : CongGateAt maxA F_cur h0.cur_vars.toNat scr g_len g.toNat := by
                refine ⟨l', m', eff_a.toNat, hget0, hget1, hraw_lt, hbd_g, har_str, har_cv,
                  har_max, heff_le, hcol_g, ?_, ?_, fun _ => ⟨heff_lo, Or.inl ⟨hmw_tag, by
                    rw [htake_scr]; exact hand_s⟩⟩⟩
                · intro hlt
                  rw [hfr (g.toNat + 2 + eff_a.toNat) (Or.inr (Nat.le_refl _)), hscr_eq,
                    hpref (g.toNat + 2 + eff_a.toNat) (ev_add2_k_lt hlt hbd_ar)]
                  exact hsent hlt
                · intro k hk
                  have hk_tm : k < tmps.length := Nat.lt_of_lt_of_le hk heff_tms
                  have hlt_k : (tmps[k]'hk_tm).toNat < 2 * h0.cur_vars.toNat := by
                    have h := hlt_s k hk
                    rwa [List.getElem?_eq_getElem hk_tm, Option.getD_some] at h
                  exact ⟨tmps[k]'hk_tm, by rw [hcp k hk, List.getElem?_eq_getElem hk_tm],
                    ev_ne_ffff_of_lt hlt_k hcv_le hmx, hlt_k⟩
              have hok' := evCoreOk_rewrite_g hok_s hsl
                (fun idx hdis => by
                  rw [hscr_s]; apply hfr idx
                  rcases hdis with h | h
                  · exact Or.inl (Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
                  · rw [hg1, Option.getD_some] at h
                    exact Or.inr
                      (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans heff_le har_str) _) h))
                (by rw [hscr_s, hget1, hscr_eq, hpref (g.toNat + 1) hg1_gl, hg1])
                (by rw [hget1, hg1]; exact Nat.le_refl _) hgat'
              have htmp_fin : (vsi_s.set .scratch_buf scr).tmp_lits = tmps :=
                (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi_s
                  (by decide) scr).trans htmp_s
              exact hJ336 l' true false h0 (vsi_s.set .scratch_buf scr) mj
                (fun _ => ⟨hok', hraw_lt, heff_cv, heff_max, heff_lo,
                  by rw [htmp_fin]; exact hlt_s, Or.inl rfl,
                  fun _ => by rw [htmp_fin]; exact hev_s,
                  fun h => absurd (hgtype.symm.trans h) (by decide),
                  fun h => absurd (hgtype.symm.trans h) (by decide), Or.inl hgtype⟩)
                (fun h => Bool.noConfusion h) hm_p)
  · intro J338 hJ338
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
        change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
        refine ⟨vsi.tmp_lits, _, heff_tl, fperm% hm_tl, fun tmps m1 htl_s hperm _ hm1 => ?_⟩
        have htl_s' : tmps.length = h0.max_vars.toNat := htl_s.trans htl0
        have heff_tms : eff_a.toNat ≤ tmps.length := htl_s'.symm ▸ heff_mv
        have hperm' : (tmps.take eff_a.toNat).Perm ((scr0.drop (g.toNat + 2)).take eff_a.toNat) :=
          htake_eq ▸ hperm
        have hlt_s : ∀ k < eff_a.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
          intro k hk
          have hk_tm : k < tmps.length := Nat.lt_of_lt_of_le hk heff_tms
          have hmem : tmps[k]'hk_tm ∈ vsi.tmp_lits.take eff_a.toNat :=
            hperm.subset (ev_mem_take_of_lt hk heff_tms)
          obtain ⟨j, hj, hget⟩ := ev_lt_take_of_mem hmem
          have h1 := (htmp_i j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).1
          rwa [hget, Option.getD_some, ← Option.getD_some (a := tmps[k]'hk_tm) (b := 0#32),
            ← List.getElem?_eq_getElem hk_tm] at h1
        have hms : EvHeap h0 hp (vsi.set .tmp_lits tmps) R m1 :=
          ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmps) (by
            change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits
              ((vsi.set .tmp_lits tmps).get .tmp_lits) ⋆
              (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m1
            rw [ArrVals.get_set_self vsi .tmp_lits tmps]; fperm hm1)
        sym => fsteps_nogrp; ftactic => exact ⟨tmps, htl_s', hperm', hlt_s, hms⟩

private theorem ev_raw_ext_tag2_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ctrl64 addr0 : BitVec 64} {m0 : Mem 64}
    {next_ep raw_lhs mword gtype eff_a : BitVec 32} {J338 : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off) (haddr0 : addr0 = h0.tmp_lits + BitVec.ofNat 64 0 * 4)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgtype : gtype = 2#32) (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff3 : eff_a = 3#32) (hscr_eq : vsi.scratch_buf = scr_in)
    (hpref : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hite_g : IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
      (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ338 : ∀ lhs' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J338 (lhs', nh', ch', ()) m') :
    wp Γ Q X (evRawTag2LoadSub hp g next_ep ctrl64 h0.scratch_buf h0.tmp_lits
      raw_lhs (J338, ()) addr0) m0 := by
  subst hctrl haddr0
  have hsc := hok.1.core.caps.scratch_cap_lt
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl0 : vsi.tmp_lits.length = h0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hsl0 : vsi.scratch_buf.length = h0.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨l', m', _, hl', hm', hraw_lt, _, _, har_cv, har_max, _, hcol_g, _, _, hsem⟩ := hgat0
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  have hk0 : EvGateKind m' := by
    rcases (hsem hng).2 with ⟨h03, _⟩ | ⟨h1, h2, h4, _⟩ | ⟨h2, h3, _⟩
    · exact Or.inl h03
    · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
  obtain ⟨htag2, har3⟩ := (ev_kind_decode hk0 hgt).2.2.2 hgtype
  obtain ⟨hno_col, hstr3⟩ := ev_tag2_stride3 har3 hcol_g
  have hstr0 : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = 3 := by
    rw [hg1, Option.getD_some]; exact hstr3
  have hcap5 := t2_gn5_le_cap hstr0 hok
  have heff3n : eff_a.toNat = 3 := by rw [heff3]; decide
  have h3_cv : 3 ≤ h0.cur_vars.toNat := har3 ▸ har_cv
  have h3_max : 3 ≤ maxA := har3 ▸ har_max
  have h3_tl : 3 ≤ vsi.tmp_lits.length := htl0.symm ▸ Nat.le_trans h3_cv hcv_le
  have h0_tmp : 0 < vsi.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h3_tl
  have h1_tmp : 1 < vsi.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h3_tl
  have h2_tmp : 2 < vsi.tmp_lits.length := Nat.lt_of_lt_of_le (by decide) h3_tl
  let lc := vsi.tmp_lits[0]'h0_tmp
  let lt := vsi.tmp_lits[1]'h1_tmp
  let le := vsi.tmp_lits[2]'h2_tmp
  have h0_ef : 0 < eff_a.toNat := heff3n.symm ▸ by decide
  have h1_ef : 1 < eff_a.toNat := heff3n.symm ▸ by decide
  have h2_ef : 2 < eff_a.toNat := heff3n.symm ▸ by decide
  have hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat := by
    have h := (htmp_i 0 h0_ef).1; rwa [List.getElem?_eq_getElem h0_tmp, Option.getD_some] at h
  have hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat := by
    have h := (htmp_i 1 h1_ef).1; rwa [List.getElem?_eq_getElem h1_tmp, Option.getD_some] at h
  have hle_lt : le.toNat < 2 * h0.cur_vars.toNat := by
    have h := (htmp_i 2 h2_ef).1; rwa [List.getElem?_eq_getElem h2_tmp, Option.getD_some] at h
  have hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α l'.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat := by
    intro α hα; have h := iteGateDef_eval hα hite_g
    rw [← (htmp_i 0 h0_ef).2, ← (htmp_i 1 h1_ef).2, ← (htmp_i 2 h2_ef).2,
      List.getElem?_eq_getElem h0_tmp, List.getElem?_eq_getElem h1_tmp,
      List.getElem?_eq_getElem h2_tmp, Option.getD_some, Option.getD_some, Option.getD_some] at h
    exact h
  have h0_sext : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat < vsi.tmp_lits.length :=
    (show (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 from rfl).symm ▸ h0_tmp
  have h1_sext : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat < vsi.tmp_lits.length :=
    (show (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 from rfl).symm ▸ h1_tmp
  have h2_sext : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat < vsi.tmp_lits.length :=
    (show (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat = 2 from rfl).symm ▸ h2_tmp
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
  let P_out : Tup Val [i32, .bool, .bool, i32, i32, i32] → Mem 64 → Prop :=
    fun p mj => ∃ hj vsj,
      (p.2.1 = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hj vs0 vsj ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a p.1 vsj.tmp_lits) ∧
      (p.2.1 = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hj vs0 vsj) ∧
      EvHeap hj hp vsj R mj
  unfold evRawTag2LoadSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_p := ev_pack_single_heap (a := .tmp_lits) (by decide)
        (by simpa only [arrset_simp] using hm_tl)
      clear hm_tl
      refine wp_join_group P_out
        (fun _ p mj hex => by
          rcases p with ⟨lhs', nh', ch', _, _, _, ⟨⟩⟩; rcases hex with ⟨hj, vsj, ht, hf, hmj⟩
          rw [Blocks.get_here]; exact hJ338 lhs' nh' ch' hj vsj mj ht hf hmj) ?_
      intro J353 hJ353
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨h0, vsi, fun h => Bool.noConfusion h,
              fun _ => evCoreOkGarb_of_evCoreOk hok, hm_p⟩
        · ftactic =>
            refine wp_join_group P_out
              (fun _ p mj h => by
                rcases p with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
                rw [Blocks.get_here]; exact hJ353 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
            intro J356 hJ356
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heqv : LitEquiv (cnfOfClauses F_cur) l'.toNat lt.toNat :=
                    ev_litEquiv_of_eval fun α hα => by
                      rw [hite α hα, show le = lt from hc]; cases evalLitVal α lc.toNat <;> rfl
                  refine ev_equiv_wp Γ hEquiv
                    (k := fun (p360 : Val .bool) =>
                      Expr.jump (ts := [i32, .bool, .bool, i32, i32, i32]) J356
                        (.var l', (.imm false, (.var p360, (.var lc, (.var lt, (.var le, ())))))))
                    rfl hok hraw_lt hlt_lt heqv hm_p hQ2
                    fun ch' h' vs' m' _ _ hok' hm' => ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h', vs', fun h => Bool.noConfusion h,
                        fun _ => evCoreOkGarb_of_evCoreOk hok', hm'⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, i32, i32])
                    (fun p m88 => m0 = m88 ∧ p.1.toNat < 2 * h0.cur_vars.toNat ∧
                      p.2.1.toNat < 2 * h0.cur_vars.toNat ∧ p.2.2.1.toNat < 2 * h0.cur_vars.toNat ∧
                      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l'.toNat =
                        if evalLitVal α p.1.toNat then evalLitVal α p.2.1.toNat
                        else evalLitVal α p.2.2.1.toNat) ?_ ?_
                  · intro _ p88 m88 h88
                    rcases p88 with ⟨c1, t1, e1, ⟨⟩⟩
                    rcases h88 with ⟨rfl, hc1_lt, ht1_lt, he1_lt, hite1⟩
                    rw [Blocks.get_here]
                    refine wp_join_group (ts := [i32, i32, i32])
                      (fun p m92 => m0 = m92 ∧ p.1.toNat < 2 * h0.cur_vars.toNat ∧
                        p.2.1.toNat < 2 * h0.cur_vars.toNat ∧
                        p.2.2.1.toNat < 2 * h0.cur_vars.toNat ∧
                        ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α p.1.toNat =
                          if evalLitVal α c1.toNat then evalLitVal α p.2.1.toNat
                          else evalLitVal α p.2.2.1.toNat) ?_ ?_
                    · intro _ p92 m92 h92
                      rcases p92 with ⟨lhs2, t2, e2, ⟨⟩⟩
                      rcases h92 with ⟨rfl, hl2_lt, ht2_lt, he2_lt, hite2⟩
                      rw [Blocks.get_here]
                      have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                        (by decide) (by decide) hm_p
                      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                      rw [Std.ExtHashMap.sep_emp] at hm_ts
                      have hg0_lt : g.toNat < vsi.scratch_buf.length :=
                        hsl0.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 5))
                          hcap5.2
                      have hg2_lt : (g + 2#64).toNat < vsi.scratch_buf.length :=
                        (ev_bv64_off_lt 2 hsl0 hsc
                          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcap5.2)).2
                      have hg3_lt : (g + 3#64).toNat < vsi.scratch_buf.length :=
                        (ev_bv64_off_lt 3 hsl0 hsc
                          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcap5.2)).2
                      have hg4_lt : (g + 4#64).toNat < vsi.scratch_buf.length :=
                        (ev_bv64_off_lt 4 hsl0 hsc
                          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcap5.2)).2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i h1 _ _ _ _ h2 _ _ _ pk3 h3 _ _ _ _ h4 _ _ _ _ h5 _ _ _ _
                            h6 _ _ m_new pk7 h7 _ hm_new
                          let tmp' := ((vsi.tmp_lits.set 0 c1).set 1 t2).set 2 e2
                          let scr' := (((vsi.scratch_buf.set g.toNat lhs2).set (g.toNat + 2)
                            c1).set (g.toNat + 3) t2).set (g.toNat + 4) e2
                          have htl_eq : pk3 = tmp' := by rw [h3, h2, h1]
                          have hsc_eq : pk7 = scr' := by rw [h7, h6, h5, h4]
                          have hm_fin : EvHeap h0 hp ((vsi.set .tmp_lits tmp').set
                              .scratch_buf scr') R m_new :=
                            t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
                              rw [htl_eq, hsc_eq] at hm_new; fperm hm_new)
                          have htl' : tmp'.length = h0.max_vars.toNat := by
                            dsimp only [tmp']
                            rw [List.length_set, List.length_set, List.length_set, htl0]
                          have hok_t := evCoreOk_tmp hok htl'
                          have hmw_i : vsi.scratch_buf[g.toNat + 1]? = some m' := by
                            rw [hscr_eq, hpref (g.toNat + 1)
                              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcap5.1)]
                            exact hg1
                          have hgat' := t2_congGateAt_ite (by rw [hsl0]; exact hcap5.2) hcap5.1
                            (Nat.lt_of_le_of_lt hcv_le hmx) h3_cv h3_max hmw_i htag2 har3 hstr3
                            hno_col hl2_lt hc1_lt ht2_lt he2_lt (iteGateDef_of_eval_eq hite2)
                          have hok' := t2_evCoreOk_rewrite_ite hstr0 hok_t hgat'
                          obtain ⟨h0_s, h1_s, h2_s, htmp'_lt⟩ :=
                            ev_set3_props h0_tmp h1_tmp h2_tmp hc1_lt ht2_lt he2_lt
                          have htmp_self : ((vsi.set .tmp_lits tmp').set .scratch_buf
                              scr').tmp_lits = tmp' :=
                            ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
                              (vsi.set .tmp_lits tmp') (by decide) scr'
                          exact ⟨h0, (vsi.set .tmp_lits tmp').set .scratch_buf scr',
                            fun _ => ⟨hok', hl2_lt, heff3n.symm ▸ h3_cv, heff3n.symm ▸ h3_max,
                              heff3n.symm ▸ (by decide : 2 ≤ 3),
                              by rw [htmp_self]; exact fun k hk => htmp'_lt k (heff3n ▸ hk),
                              Or.inl rfl,
                              fun h => absurd (hgtype.symm.trans h) (by decide),
                              fun h => absurd (hgtype.symm.trans h) (by decide),
                              fun _ => ⟨heff3, fun α hα => by
                                rw [htmp_self, h0_s, h1_s, h2_s]; exact hite2 α hα⟩,
                              Or.inr (Or.inr hgtype)⟩,
                            fun h => Bool.noConfusion h, hm_fin⟩
                    · intro J458 hJ458
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, ev_bv32_xor1_lt_cv hraw_lt, ev_bv32_xor1_lt_cv ht1_lt,
                              ev_bv32_xor1_lt_cv he1_lt, fun α hα => ?_⟩
                            simp only [show (1 : BitVec 32) = 1#32 from rfl]
                            rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg,
                              cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, evalLitVal_litNeg,
                              evalLitVal_litNeg, hite1 α hα]
                            cases evalLitVal α c1.toNat <;> rfl
                        · ftactic => exact ⟨rfl, hraw_lt, ht1_lt, he1_lt, hite1⟩
                  · intro J358 hJ358
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, hlt_lt, fun α hα => ?_⟩
                          simp only [show (1 : BitVec 32) = 1#32 from rfl]
                          rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα]
                          cases evalLitVal α lc.toNat <;> rfl
                      · ftactic => exact ⟨rfl, hlc_lt, hlt_lt, hle_lt, hite⟩

/-! ## 4. Normal Mode: Pre-Scans, `ht_remove`, and Tag 0/1/2 Dispatch (`ev_normal_dispatch_wp`) -/

private theorem ev_ht_remove_pre_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g ht64 sz64 tag_arity : BitVec 64} {m : Mem 64}
    {k : Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz)
    (har_mv : (tag_arity &&& 0xFFFFFFFF#64).toNat ≤ h.max_vars.toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hm : EvHeap h hp vs R m)
    (hk : ∀ vs' m', vs'.tmp_lits = vs.tmp_lits →
      (∀ idx < ht_off, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs' →
      EvHeap h hp vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (.call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var hp, (.var ht64, (.var sz64, (.var g, (.var tag_arity, ()))))) fun () => k) m := by
  subst hht_o hht_s
  have hm_sub := ev_carve_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup hm
  have hlay := hok.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHtRemove
      refine ⟨h, vs, _, hok.1.core.bounds.max_vars_lt, hok.1.core.caps.scratch_cap_lt,
        fun a ha => hok.1.arr_lens a (congHtRemoveArrs_sub_evalGate ha), har_mv,
        hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm_sub, ?_⟩
      intro scr' m' hlen' hfr hslots hm'
      have hok' := evCoreOk_htRemove hok hlen' hfr hslots
      have hm_pack := ev_overlay_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup
        (rfl : h.CfgEq h) hm'
      have hov : cgOverlay congHtRemoveArrs (vs.set .scratch_buf scr') vs =
          vs.set .scratch_buf scr' := by
        apply ArrVals.ext; intro a
        by_cases ha : a ∈ congHtRemoveArrs
        · exact cgOverlay_mem ha
        · rw [cgOverlay_not_mem ha]
          exact (ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs
            (fun h => ha (h ▸ by decide)) scr').symm
      rw [hov] at hm_pack
      exact hk _ m' (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) scr')
        (fun idx hi => hfr idx (Or.inl hi)) hok' hm_pack

private theorem ev_ht_remove_garb_call_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 tag_arity : BitVec 64} {m0 : Mem 64}
    {mword : BitVec 32} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hg_ht : g_len ≤ ht_off)
    (har_mv : (tag_arity &&& 0xFFFFFFFF#64).toNat ≤ h0.max_vars.toNat)
    (hmw : vsi.scratch_buf[g.toNat + 1]? = some mword)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (
      .call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var hp, (.var ht64, (.var sz64, (.var g, (.var tag_arity, ()))))) fun () =>
      evL2 (.add i64) (.var g) (.imm 1) fun v6 =>
      evL2 (.mul i64) (.var v6) (.imm 4) fun v7 =>
      evL2 (.add i64) (.var h0.scratch_buf) (.var v7) fun v8 =>
      evL2 (.or i32) (.var mword) (.imm 67108864) fun v9 =>
      .store (t := i32) (.var v9) (.var v8) (.ret (.imm 0, ()))) m0 := by
  have hsc := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hgl_cap : g_len ≤ h0.scratch_cap.toNat := ev_gl_le_cap hok
  have hgn_bd : g.toNat + 2 ≤ g_len :=
    Nat.le_trans (Nat.le_add_right _ _)
      (congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1))
  have hg1_gl : g.toNat + 1 < g_len := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgn_bd
  refine ev_ht_remove_pre_wp Γ hHtRemove hht_o hht_s har_mv hok hm0
    fun vs1 m1 _ hpre1 hok1 hm1 => ?_
  have hsl1 : vs1.scratch_buf.length = h0.scratch_cap.toNat :=
    hok1.1.arr_lens .scratch_buf (by decide)
  obtain ⟨_, hidx_lt⟩ := ev_bv64_off_lt 1 hsl1 hsc (Nat.lt_of_lt_of_le hg1_gl hgl_cap)
  have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm1
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs1 ⋆ R)) m1 at hm_sc
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_new _ hpk _ hm_new
      have hmw1 : vs1.scratch_buf[g.toNat + 1]? = some mword := by
        rw [hpre1 (g.toNat + 1) (Nat.lt_of_lt_of_le hg1_gl hg_ht)]; exact hmw
      let scr' := vs1.scratch_buf.set (g.toNat + 1) (mword ||| 67108864#32)
      have hm_pack : EvHeap h0 hp (vs1.set .scratch_buf scr') R m_new :=
        ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr') (by
          change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf
            ((vs1.set .scratch_buf scr').get .scratch_buf) ⋆
            (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs1 ⋆ R)) m_new
          rw [ArrVals.get_set_self vs1 .scratch_buf scr']
          dsimp only [scr']; rw [hpk] at hm_new; fperm hm_new)
      exact hQ_all 0#64 h0 (vs1.set .scratch_buf scr') m_new
        (evCoreOk_set_garb hok1 hmw1) (fun _ => trivial) (fun h => absurd rfl h) hm_pack

private theorem ev_ht_remove_garb_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 : BitVec 64} {m0 : Mem 64}
    {mword gtype eff_a : BitVec 32} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hg_ht : g_len ≤ ht_off)
    (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat) (hmw : vsi.scratch_buf[g.toNat + 1]? = some mword)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evHtGarbSub hp g ht64 sz64 h0.scratch_buf mword gtype eff_a) m0 := by
  unfold evHtGarbSub
  sym =>
    fsteps_nogrp
    ftactic =>
      exact ev_ht_remove_garb_call_wp Γ hHtRemove hht_o hht_s hg_ht
        ((ev_tag_arity_lo gtype eff_a) ▸ heff_mv) hmw hok hm0 hQ_all

private theorem ev_scan_loop_wp (Γ : Env) {h0 : FullHdr} {vsi : ArrVals} {hp : BitVec 64}
    {m0 : Mem 64} {eff_a : BitVec 32} {J436 : Cont []} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hmx : h0.max_vars.toNat < 2 * 2 ^ 28) (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (htl0 : vsi.tmp_lits.length = h0.max_vars.toNat)
    (hvlen0 : vsi.values.length = 2 * h0.max_vars.toNat)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htmp_lt : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hm0 : EvHeap h0 hp vsi R m0) (hJ436 : J436 () m0) (hQ4 : Q (4#64, ()) m0) :
    wp Γ Q X (evScanLoopSub h0.tmp_lits h0.values eff_a (J436, ())) m0 := by
  unfold evScanLoopSub
  refine wp_join_group (ts := [.bool, i32]) (fun _ mj => mj = m0)
    (fun _ p mj hmj => by
      rcases p with ⟨b, _, ⟨⟩⟩; subst hmj; rw [Blocks.get_here]; cases b <;> (sym => fsteps_nogrp))
    ?_
  intro J437 hJ437
  have hm_tv := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm0
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_tv; rw [Std.ExtHashMap.sep_emp] at hm_tv
  refine wp_loop_inv (ts := [i32]) (fun p mk => p.1.toNat ≤ eff_a.toNat ∧ mk = m0)
    (fun p _ => eff_a.toNat - p.1.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨Nat.zero_le _, rfl⟩)
    (fun _ pk mk hinv _ => by
      rcases pk with ⟨k, ⟨⟩⟩; rcases hinv with ⟨_, hmk⟩; subst hmk; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < eff_a.toNat := hc
            have hk_tl : k.toNat < vsi.tmp_lits.length :=
              htl0.symm ▸ Nat.lt_of_lt_of_le hk_lt heff_mv
            have hk_z : (k.setWidth 64).toNat < vsi.tmp_lits.length := ev_zext64_lt hk_tl
            have hl_lt : (vsi.tmp_lits[k.toNat]'hk_tl).toNat < 2 * h0.cur_vars.toNat := by
              have h := htmp_lt k.toNat hk_lt
              rwa [List.getElem?_eq_getElem hk_tl, Option.getD_some] at h
            have hl_z : ((vsi.tmp_lits[k.toNat]'hk_tl).setWidth 64).toNat < vsi.values.length :=
              ev_zext64_lt (hvlen0.symm ▸ Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le))
            have hk1 : (k + 1#32).toNat = k.toNat + 1 := ev_bv32_succ hk_lt heff_mv hmx
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic =>
                  rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from hk1]
                  exact ev_sub_lt_succ hk_lt
              · ftactic =>
                  exact ⟨by rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from hk1]
                            exact Nat.succ_le_of_lt hk_lt, rfl⟩
        · ftactic => rfl)

private theorem ev_scan_mode_wp (Γ : Env) {h0 : FullHdr} {vsi : ArrVals} {hp : BitVec 64}
    {m0 : Mem 64} {eff_a mode : BitVec 32} {J436 : Cont []} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hmx : h0.max_vars.toNat < 2 * 2 ^ 28) (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (htl0 : vsi.tmp_lits.length = h0.max_vars.toNat) (hm0 : EvHeap h0 hp vsi R m0)
    (hJ436 : J436 () m0) (hQ4 : Q (4#64, ()) m0) :
    wp Γ Q X (evScanModeSub h0.tmp_lits mode eff_a (J436, ())) m0 := by
  unfold evScanModeSub
  refine wp_join_group (ts := [.bool, i32]) (fun _ mj => mj = m0)
    (fun _ p mj hmj => by
      rcases p with ⟨b, _, ⟨⟩⟩; subst hmj; rw [Blocks.get_here]; cases b <;> (sym => fsteps_nogrp))
    ?_
  intro J537 hJ537
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
  refine wp_loop_inv (ts := [i32]) (fun p mk => p.1.toNat ≤ eff_a.toNat ∧ mk = m0)
    (fun p _ => eff_a.toNat - p.1.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨Nat.zero_le _, rfl⟩)
    (fun _ pk mk hinv _ => by
      rcases pk with ⟨k, ⟨⟩⟩; rcases hinv with ⟨_, hmk⟩; subst hmk; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl
        · ftactic =>
            have hk_lt : k.toNat < eff_a.toNat := ‹k < eff_a›
            rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from ev_bv32_succ hk_lt heff_mv hmx]
            exact ev_sub_lt_succ hk_lt
        · ftactic =>
            have hk_lt : k.toNat < eff_a.toNat := ‹k < eff_a›
            exact ⟨by rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from
                        ev_bv32_succ hk_lt heff_mv hmx]
                      exact Nat.succ_le_of_lt hk_lt, rfl⟩
        · ftactic => rfl)

private theorem ev_normal_dispatch_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hctrl : ctrl64.toNat = ctrl_off)
    (hg_lt : g.toNat < g_len) (hg_ht : g_len ≤ ht_off) (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n)
    (heff_le : eff_n ≤ congGateArity mword) (hraw_lt : raw_lhs.toNat < 2 * h0.cur_vars.toNat)
    (hbd_g : g.toNat + 2 + congGateStride mword ≤ g_len)
    (har_str0 : congGateArity mword ≤ congGateStride mword)
    (har_cv0 : congGateArity mword ≤ h0.cur_vars.toNat) (har_max0 : congGateArity mword ≤ maxA)
    (har_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (hcol0 : (mword &&& 0x08000000#32) ≠ 0#32 →
      ((mword >>> 28).toNat = 0 ∨ (mword >>> 28).toNat = 1) ∧ congGateArity mword = 2)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hkind : EvGateKind mword)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hmode_ev : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (evNormalDispatchExpr hp g ht64 sz64 ctrl64 h0.scratch_buf h0.tmp_lits h0.values
      next_ep arity gtype eff_a raw_lhs mode dst_lit is_simp J335) me := by
  subst hht_o hht_s hctrl
  have hkd := ev_kind_decode hkind hgt_eq
  have hbd_eff : g.toNat + 2 + eff_a.toNat ≤ g_len :=
    heff_eq.symm ▸ Nat.le_trans (Nat.add_le_add_left (Nat.le_trans heff_le har_str0) _) hbd_g
  have hg1_gl : g.toNat + 1 < g_len := ev_add1_lt_of_add2_le hbd_eff
  have heff_ar : eff_a.toNat ≤ arity.toNat := heff_eq.symm ▸ har_n.symm ▸ heff_le
  have heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat := Nat.le_trans (heff_eq ▸ heff_le) har_cv0
  have heff_max : eff_a.toNat ≤ maxA := Nat.le_trans (heff_eq ▸ heff_le) har_max0
  unfold evNormalDispatchExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ev_ht_remove_pre_wp Γ hHtRemove rfl rfl
        ((ev_tag_arity_lo gtype eff_a) ▸ har_mv) hoki hme fun vs1 m1 htmp1 hpre1 hok1 hm1 => ?_
      have hscr1_pre : ∀ idx < g_len, vs1.scratch_buf[idx]? = scr0[idx]? := fun idx hi => by
        rw [hpre1 idx (Nat.lt_of_lt_of_le hi hg_ht), hscr_i, hpref0 idx hi]
      have hsl1 : vs1.scratch_buf.length = h0.scratch_cap.toNat :=
        hok1.1.arr_lens .scratch_buf (by decide)
      have hscr_ge1 : g.toNat + 2 + eff_a.toNat ≤ vs1.scratch_buf.length :=
        hsl1.symm ▸ Nat.le_trans hbd_eff hgl_cap
      have hscr_ge0 : g.toNat + 2 + eff_a.toNat ≤ scr0.length :=
        heff_eq.symm ▸ ev_scr_ge_of_rhs heff_ge2 hrhs_n
      have hdrop1 := ev_drop_take_congr hscr_ge1 hscr_ge0
        fun k hk => hscr1_pre (g.toNat + 2 + k) (ev_add2_k_lt hk hbd_eff)
      have htmp1_i : ∀ k < eff_a.toNat,
          (vs1.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
            vs1.tmp_lits[k]? = vs1.scratch_buf[g.toNat + 2 + k]? := fun k hk => by
        rw [htmp1, hscr1_pre (g.toNat + 2 + k) (ev_add2_k_lt hk hbd_eff)]
        exact htmp_i k (heff_eq ▸ hk)
      refine wp_join_group
        (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat sz64.toNat scr0
          scr_in h0 vs0 hp R)
        (fun _ p mj h => by
          rcases p with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
          rw [Blocks.get_here]; exact hJ335 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
      intro J541 hJ541
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hg0' : gtype = 0#32 := hc
            have hand1 : AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
                (((vs1.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat) := by
              rw [hdrop1, heff_eq]; exact hand_g hg0'
            exact ev_tag0_wp Γ hSort hUnit hEquiv rfl rfl hg0'
              ((hscr1_pre g.toNat hg_lt).trans hg0) ((hscr1_pre (g.toNat + 1) hg1_gl).trans hg1)
              har_n (hkd.2.1 hg0') heff_ar heff_cv heff_max hscr_ge1 hraw_lt hand1 hmode_ev
              htmp1_i hok1 hm1 hQ2 fun har' nh' ch' h' vs' m' hok' hg' hm' =>
                hJ541 (raw_lhs, gtype, har', nh', ch', false, ()) m'
                  ⟨h', vs', fun h => ⟨hok', hg' h⟩, fun _ => evCoreOkGarb_of_evCoreOk hok',
                   fun h => Bool.noConfusion h, hm'⟩
        · ftactic =>
            refine wp_join_group
              (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat sz64.toNat
                scr0 scr_in h0 vs0 hp R)
              (fun _ p mj h => by
                rcases p with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
                rw [Blocks.get_here]; exact hJ541 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
            intro J543 hJ543
            refine wp_join_group (ts := []) (fun _ m2 => m2 = m1)
              (fun _ _ m2 hm2 => by
                subst hm2; rw [Blocks.get_here]
                have htag2 : gtype = 2#32 → (mword >>> 28).toNat = 2 := fun h => (hkd.2.2.2 h).1
                have har3 : gtype = 2#32 → congGateArity mword = 3 := fun h => (hkd.2.2.2 h).2
                have hstr3 : gtype = 2#32 → congGateStride mword = 3 :=
                  fun h => (ev_tag2_stride3 (har3 h) hcol0).2
                exact ev_tag2_wp Γ hUnit hEquiv rfl rfl
                  (fun _ => (hscr1_pre (g.toNat + 1) hg1_gl).trans hg1) htag2 har3 hstr3
                  (fun hg2 => by rw [hg1, Option.getD_some]; exact hstr3 hg2)
                  heff_cv heff_max hraw_lt
                  (fun hg2 _ => (hite_g hg2 (BitVec.eq_of_toNat_eq (har_n.trans (har3 hg2)))).2)
                  hmode_ev
                  (fun k hk => by
                    have h := htmp_i k (heff_eq ▸ hk); rw [htmp1]
                    exact ⟨h.1, by rw [h.2]; exact ev_litEquiv_of_eval fun _ _ => rfl⟩)
                  hok1 hm1 hQ2
                  fun l' ht' ha' nh' ch' irw h' vs' m' hok' hg' hirw hm' =>
                    hJ543 (l', ht', ha', nh', ch', irw, ()) m'
                      ⟨h', vs', fun h => ⟨hok', ev_hash_gate_ok_self (hg' h)⟩,
                       fun _ => evCoreOkGarb_of_evCoreOk hok', hirw, hm'⟩) ?_
            intro J544 hJ544
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hg1' : gtype = 1#32 := hc
                  obtain ⟨htag1, h2, h4⟩ := hkd.2.2.1 hg1'
                  have h0_ef : 0 < eff_n := Nat.lt_of_lt_of_le (by decide) heff_ge2
                  have h1_ef : 1 < eff_n := Nat.lt_of_lt_of_le (by decide) heff_ge2
                  have hns0 : vs1.scratch_buf[g.toNat + 2]? ≠ some 0xFFFFFFFF#32 := by
                    rw [hscr1_pre (g.toNat + 2)
                      (ev_add2_k_lt (k := 0) (heff_eq.symm ▸ h0_ef) hbd_eff)]
                    obtain ⟨r, hr, hne, _⟩ := hrhs_n 0 h0_ef
                    rw [Nat.add_zero] at hr; rw [hr]; exact fun h => hne (Option.some.inj h)
                  have hns1 : vs1.scratch_buf[g.toNat + 3]? ≠ some 0xFFFFFFFF#32 := by
                    rw [hscr1_pre (g.toNat + 3)
                      (ev_add2_k_lt (k := 1) (heff_eq.symm ▸ h1_ef) hbd_eff)]
                    obtain ⟨r, hr, hne, _⟩ := hrhs_n 1 h1_ef
                    rw [hr]; exact fun h => hne (Option.some.inj h)
                  have hxor1 : XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
                      (((vs1.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat) :=
                    by rw [hdrop1, heff_eq]; exact hxor_g hg1' (har_n.symm ▸ h2) (har_n.symm ▸ h4)
                  exact ev_tag1_wp Γ hSort hUnit hEquiv rfl rfl hg1'
                    ((hscr1_pre g.toNat hg_lt).trans hg0)
                    ((hscr1_pre (g.toNat + 1) hg1_gl).trans hg1)
                    har_n htag1 h2 h4 hns0 hns1 heff_ar heff_cv heff_max hscr_ge1 hraw_lt
                    hxor1 hmode_ev htmp1_i hok1 hm1 hQ2
                    (fun l' ha' nh' ch' h' vs' m' ht hf hm' =>
                      hJ543 (l', gtype, ha', nh', ch', false, ()) m'
                        ⟨h', vs', ht, hf, fun h => Bool.noConfusion h, hm'⟩)
                    (hJ544 () m1 rfl)
              · ftactic => rfl

private theorem ev_copy_j_lt {scr0 : List (BitVec 32)} {g_n j eff_n ar : Nat} {v : BitVec 32}
    (hj_le : j ≤ eff_n) (hj_ar : j < ar)
    (hsent : eff_n < ar → scr0[g_n + 2 + eff_n]? = some 0xFFFFFFFF#32)
    (hv : v = scr0[g_n + 2 + j]?.getD 0#32) (hne : v ≠ 0xFFFFFFFF#32) : j < eff_n :=
  Nat.lt_of_le_of_ne hj_le fun heq => by
    subst heq; rw [hsent hj_ar, Option.getD_some] at hv; exact hne hv

private theorem ev_copy_j_eq {scr0 : List (BitVec 32)} {g_n j eff_n cv : Nat} {v : BitVec 32}
    (hj_le : j ≤ eff_n)
    (hrhs : ∀ k < eff_n, ∃ r, scr0[g_n + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv)
    (hv : v = scr0[g_n + 2 + j]?.getD 0#32) (heq_ff : v = 0xFFFFFFFF#32) : j = eff_n :=
  ev_eq_of_le_not_lt hj_le fun hlt => by
    obtain ⟨r, hr, hne, _⟩ := hrhs j hlt
    rw [hr, Option.getD_some] at hv; exact hne (hv.symm.trans heq_ff)

private theorem ev_copy_tmp_loop_wp (Γ : Env) {g_len eff_n : Nat} {scr0 : List (BitVec 32)}
    {h0 : FullHdr} {vs0 : ArrVals} {hp g : BitVec 64} {m : Mem 64} {arity : BitVec 32}
    {J233 : Cont [i32]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (_hsc : h0.scratch_cap.toNat < 2 ^ 28) (hmx : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (htl0 : vs0.tmp_lits.length = h0.max_vars.toNat) (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hbd_ar : g.toNat + 2 + arity.toNat ≤ g_len) (har_mv : arity.toNat ≤ h0.max_vars.toNat)
    (heff_le : eff_n ≤ arity.toNat) (hpref0 : ∀ idx < g_len, vs0.scratch_buf[idx]? = scr0[idx]?)
    (hsent_n : eff_n < arity.toNat → scr0[g.toNat + 2 + eff_n]? = some 0xFFFFFFFF#32)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hm : EvHeap h0 hp vs0 R m)
    (hJ233 : ∀ eff_a me, (eff_a.toNat = eff_n ∧ ∃ tmp : List (BitVec 32),
      tmp.length = h0.max_vars.toNat ∧
      (∀ k < eff_n, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) ∧
      EvHeap h0 hp (vs0.set .tmp_lits tmp) R me) → J233 (eff_a, ()) me) :
    wp Γ Q X (evCopySub g h0.scratch_buf h0.tmp_lits arity (J233, ())) m := by
  unfold evCopySub
  refine wp_loop_inv (ts := [i32])
    (fun p mj => p.1.toNat ≤ eff_n ∧ ∃ tmp : List (BitVec 32),
      tmp.length = h0.max_vars.toNat ∧
      (∀ k < p.1.toNat, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) ∧ EvHeap h0 hp (vs0.set .tmp_lits tmp) R mj)
    (fun p _ => eff_n - p.1.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨Nat.zero_le _, vs0.tmp_lits, htl0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
          rwa [show vs0.set .tmp_lits vs0.tmp_lits = vs0 from
            ArrVals.ext fun a => by cases a <;> rfl])
    (fun _ pj mj hinv _ => by
      rcases pj with ⟨j, ⟨⟩⟩; rcases hinv with ⟨hj_le, tmp, htl, htmp_j, hmj⟩
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_ar : j.toNat < arity.toNat := hc
            have hscr_self : (vs0.set .tmp_lits tmp).scratch_buf = vs0.scratch_buf :=
              ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs0 (by decide) tmp
            have htmp_self : (vs0.set .tmp_lits tmp).tmp_lits = tmp :=
              ArrVals.get_set_self vs0 .tmp_lits tmp
            have hm_st := ev_carve_scr_tl hmj; rw [hscr_self, htmp_self] at hm_st
            have hsc_gl : g.toNat + 2 + j.toNat < g_len := ev_add2_k_lt hj_ar hbd_ar
            have hsc_lt : g.toNat + j.toNat + 2 < vs0.scratch_buf.length :=
              hscrl0.symm ▸ (ev_add2_comm g.toNat j.toNat).symm ▸
                Nat.lt_of_lt_of_le hsc_gl hgl_cap
            have hsc_val : vs0.scratch_buf[g.toNat + j.toNat + 2]'hsc_lt =
                scr0[g.toNat + 2 + j.toNat]?.getD 0#32 := by
              have h1 := hpref0 (g.toNat + 2 + j.toNat) hsc_gl
              rw [← ev_add2_comm g.toNat j.toNat, List.getElem?_eq_getElem hsc_lt] at h1
              rw [← ev_add2_comm g.toNat j.toNat, ← h1, Option.getD_some]
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := ev_bv32_succ hj_ar har_mv hmx
            have hj_tm : j.toNat < tmp.length := htl.symm ▸ Nat.lt_of_lt_of_le hj_ar har_mv
            have hj_tm_z : (j.setWidth 64).toNat < tmp.length := ev_zext64_lt hj_tm
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hj_eq := ev_copy_j_eq hj_le hrhs_n hsc_val hc
                  exact ⟨hj_eq, tmp, htl, hj_eq ▸ htmp_j, hmj⟩
              · ftactic =>
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]
                  exact ev_sub_lt_succ (ev_copy_j_lt hj_le hj_ar hsent_n hsc_val hc)
              · ftactic =>
                  have hj_lt := ev_copy_j_lt hj_le hj_ar hsent_n hsc_val hc
                  rename_i m_new _pk hpk_eq _ hm_new; rw [hpk_eq] at hm_new
                  obtain ⟨r, hr, _, hr_lt⟩ := hrhs_n j.toNat hj_lt
                  have hval_r : vs0.scratch_buf[g.toNat + j.toNat + 2]'hsc_lt = r := by
                    rw [hsc_val, hr, Option.getD_some]
                  let tmp' := tmp.set j.toNat r
                  have hm_p' : EvHeap h0 hp (vs0.set .tmp_lits tmp') R m_new :=
                    ev_pack_set_tmp (by
                      rw [hval_r, ArrSet.congr_vals fun a ha => ArrVals.get_set_ne (a := .tmp_lits)
                        (b := a) vs0 (fun he => by
                          rw [he] at ha; exact absurd (List.mem_filter.mp ha).2 (by decide)) tmp]
                        at hm_new
                      fperm hm_new)
                  refine ⟨by rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]
                             exact Nat.succ_le_of_lt hj_lt,
                    tmp', by dsimp only [tmp']; rw [List.length_set, htl], fun k hk => ?_, hm_p'⟩
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hk
                  by_cases hkj : k = j.toNat
                  · subst hkj; rw [List.getElem?_set_self hj_tm, Option.getD_some, hr]
                    exact ⟨hr_lt, rfl⟩
                  · rw [List.getElem?_set_ne (Ne.symm hkj)]
                    exact htmp_j k (ev_lt_of_lt_succ_ne hk hkj)
        · ftactic =>
            have hj_eq : j.toNat = eff_n :=
              ev_eq_of_le_le hj_le (Nat.le_trans heff_le (Nat.not_lt.mp hc))
            exact ⟨hj_eq, tmp, htl, hj_eq ▸ htmp_j, hmj⟩)

private theorem ev_raw_ext_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword : BitVec 32}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n) (heff_le : eff_n ≤ congGateArity mword)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (hsent_n : eff_n < congGateArity mword → scr0[g.toNat + 2 + eff_n]? = some 0xFFFFFFFF#32)
    (hkind : EvGateKind mword)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hgate_cur : EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a raw_lhs vsi.tmp_lits)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (evRawSub hp g next_ep ctrl64 h0.scratch_buf h0.tmp_lits
      raw_lhs gtype eff_a (J335, ())) me := by
  subst hctrl; rw [ev_bridge_raw]; dsimp only [evRawSlice]
  let P_re : Tup Val [i32, .bool, .bool] → Mem 64 → Prop := fun p mp => ∃ hp' vsp,
    (p.2.1 = true →
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp ∧
      EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a p.1 vsp.tmp_lits) ∧
    (p.2.1 = false →
      EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp) ∧ EvHeap hp' hp vsp R mp
  refine wp_join_group P_re
    (fun _ p mp hex => by
      rcases p with ⟨lhs', nh', ch', ⟨⟩⟩; rcases hex with ⟨hp', vsp, ht, hf, hmp⟩
      rw [Blocks.get_here]
      exact hJ335 (lhs', gtype, eff_a, nh', ch', false, ()) mp
        ⟨hp', vsp, ht, hf, fun h => Bool.noConfusion h, hmp⟩) ?_
  intro J336 hJ336
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ev_raw_ext_tag0_wp Γ hSort hg0 hg1 hng hc hgt_eq (heff_eq.symm ▸ heff_ge2)
          (heff_eq.symm ▸ heff_le) hscr_i hpref0 hgat0 (by rw [heff_eq]; exact hsent_n)
          (by rw [heff_eq]; exact hand_g hc) (by rw [heff_eq]; exact htmp_i) hoki hme
          fun l' nh' ch' h' vs' m' ht hf hm' => hJ336 (l', nh', ch', ()) m' ⟨h', vs', ht, hf, hm'⟩
    · ftactic =>
        refine wp_join_group P_re
          (fun _ p mp h => by
            rcases p with ⟨l', nh', ch', ⟨⟩⟩
            rw [Blocks.get_here]; exact hJ336 (l', nh', ch', ()) mp h) ?_
        intro J338 hJ338
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hg2 : gtype = 2#32 := by assumption
              have har3 : arity = 3#32 :=
                BitVec.eq_of_toNat_eq (har_n.trans ((ev_kind_decode hkind hgt_eq).2.2.2 hg2).2)
              exact ev_raw_ext_tag2_wp Γ hEquiv rfl rfl hg0 hg1 hng hg2 hgt_eq hc hscr_i hpref0
                hgat0 (by rw [heff_eq]; exact htmp_i) (hite_g hg2 har3).2 hoki hme hQ2
                fun l' nh' ch' h' vs' m' ht hf hm' =>
                  hJ338 (l', nh', ch', ()) m' ⟨h', vs', ht, hf, hm'⟩
          · ftactic => exact ⟨h0, vsi, fun _ => ⟨hoki, hgate_cur⟩, fun h => Bool.noConfusion h, hme⟩
          · ftactic => exact ⟨h0, vsi, fun _ => ⟨hoki, hgate_cur⟩, fun h => Bool.noConfusion h, hme⟩

private theorem ev_normal_mode_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hctrl : ctrl64.toNat = ctrl_off)
    (hmx : h0.max_vars.toNat < 2 * 2 ^ 28) (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htl : vsi.tmp_lits.length = h0.max_vars.toNat)
    (hvl0 : vsi.values.length = 2 * h0.max_vars.toNat)
    (hg_lt : g.toNat < g_len) (hg_ht : g_len ≤ ht_off) (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n)
    (heff_le : eff_n ≤ congGateArity mword) (hraw_lt : raw_lhs.toNat < 2 * h0.cur_vars.toNat)
    (hbd_g : g.toNat + 2 + congGateStride mword ≤ g_len)
    (har_str0 : congGateArity mword ≤ congGateStride mword)
    (har_cv0 : congGateArity mword ≤ h0.cur_vars.toNat) (har_max0 : congGateArity mword ≤ maxA)
    (hcol0 : (mword &&& 0x08000000#32) ≠ 0#32 →
      ((mword >>> 28).toNat = 0 ∨ (mword >>> 28).toNat = 1) ∧ congGateArity mword = 2)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hkind : EvGateKind mword)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hmode_ev : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (evNormSub hp g ht64 sz64 next_ep ctrl64 h0.scratch_buf h0.tmp_lits h0.values
      raw_lhs mword arity gtype mode is_simp dst_lit eff_a (J335, ())) me := by
  subst hht_o hht_s hctrl; rw [ev_bridge_norm]; dsimp only [evNormSlice]
  have hg1_gl : g.toNat + 1 < g_len :=
    ev_add1_lt_of_add2_le
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans heff_le har_str0) _) hbd_g)
  have hmw_i : vsi.scratch_buf[g.toNat + 1]? = some mword := by
    rw [hscr_i, hpref0 (g.toNat + 1) hg1_gl]; exact hg1
  have heff_mv : eff_a.toNat ≤ h0.max_vars.toNat :=
    Nat.le_trans (heff_eq ▸ heff_le) (Nat.le_trans har_cv0 hcv_le0)
  have hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat
      sz64.toNat scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok huns hm' => hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  have hQ4 : Q (4#64, ()) me :=
    hQ_all 4#64 h0 vsi me hoki (fun _ => trivial)
      (fun h => absurd (by decide : (4#64 &&& 2#64) = 0#64) h) hme
  refine wp_join_group (ts := []) (fun _ m3 => m3 = me)
    (fun _ _ m3 hm3 => by
      subst m3; rw [Blocks.get_here]
      refine wp_join_group (ts := []) (fun _ m4 => m4 = me)
        (fun _ _ m4 hm4 => by
          subst m4; rw [Blocks.get_here]
          exact ev_normal_dispatch_wp Γ hSort hUnit hEquiv hHtRemove rfl rfl rfl hg_lt hg_ht
            hgl_cap hscr_i hpref0 hg0 hg1 hgt_eq har_n heff_eq heff_ge2 heff_le hraw_lt
            hbd_g har_str0 har_cv0 har_max0 heff_mv hcol0 hrhs_n hkind hand_g hxor_g hite_g
            hmode_ev htmp_i hoki hme hQ2 hJ335) ?_
      intro J436 hJ436
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ev_scan_loop_wp Γ hmx heff_mv htl hvl0 hcv_le0
              (fun k hk => (htmp_i k (heff_eq ▸ hk)).1) hme (hJ436 () me rfl) hQ4
        · ftactic =>
            refine wp_join_group (ts := []) (fun _ m5 => m5 = me)
              (fun _ _ m5 hm5 => by
                subst m5; rw [Blocks.get_here]
                exact ev_scan_mode_wp Γ hmx heff_mv htl hme (hJ436 () me rfl) hQ4) ?_
            intro J437 hJ437
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group (ts := []) (fun _ m6 => m6 = me)
                    (fun _ _ m6 hm6 => by
                      subst m6; rw [Blocks.get_here]
                      exact ev_ht_remove_garb_wp Γ hHtRemove rfl rfl hg_ht heff_mv hmw_i hoki hme
                        hQ_all) ?_
                  intro J439 hJ439
                  sym => fsteps_nogrp <;> ftactic => rfl
              · ftactic => rfl) ?_
  intro J336 hJ336
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hl_v : (raw_lhs.setWidth 64).toNat < vsi.values.length :=
          ev_zext64_lt (hvl0.symm ▸ Nat.lt_of_lt_of_le hraw_lt (Nat.mul_le_mul_left 2 hcv_le0))
        have hm_vl := ev_carve_single_heap (a := .values) (by decide) hme
        change (Eq (h0.At hp) ⋆ array (t := i8) h0.values vsi.values ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ≠ .values)) vsi ⋆ R)) me at hm_vl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hm_p := ev_pack_single_heap (a := .values) (by decide)
                (by simpa only [arrset_simp] using hm_vl)
              exact ev_ht_remove_garb_call_wp Γ hHtRemove rfl rfl hg_ht
                ((ev_tag_arity_lo gtype eff_a) ▸ heff_mv) hmw_i hoki hm_p hQ_all
          · ftactic => rfl
    · ftactic => rfl

/-! ## 5. Entry Prologue & Canonical Top-Level WP Theorem (`kissat_congruence_eval_gate_wp`) -/

private theorem ev_prologue_wp (Γ : Env)
    {maxA : Nat} {F_cur : List (List Nat)} {cv g_len : Nat} {scr0 : List (BitVec 32)}
    {h0 : FullHdr} {vs0 : ArrVals} {hp g ctrl_off : BitVec 64} {m : Mem 64}
    {raw_lhs mword : BitVec 32} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {K : Val i64 → Val i64 → Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val .bool → Val .bool → Val .bool → Val i32 → Expr Val Cont [i64]}
    (_hmaxA : maxA ≤ congAndArityMax) (hsc : h0.scratch_cap.toNat < 2 ^ 28)
    (hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hctrl12 : ctrl_off.toNat + 12 ≤ h0.scratch_cap.toNat)
    (hgl_cap0 : g_len ≤ h0.scratch_cap.toNat) (hg_lt : g.toNat < g_len)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hpref0 : ∀ idx < g_len, vs0.scratch_buf[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur cv scr0 g_len g.toNat) (hcv_eq : cv = h0.cur_vars.toNat)
    (hm : EvHeap h0 hp vs0 R m) (_hQ0 : Q (0#64, ()) m)
    (hK : ∀ (arity gtype : BitVec 32) (hc10 : ctrl_off.toNat + 10 < vs0.scratch_buf.length)
        (hc11 : ctrl_off.toNat + 11 < vs0.scratch_buf.length),
      (mword &&& congGarbFlag) = 0#32 →
      arity = (if mword >>> 28 = 3#32 then mword &&& 0x03FFFFFF#32 else mword &&& 0xFF#32) →
      gtype = (if mword >>> 28 = 3#32 then 0#32 else mword >>> 28) →
      let mode := vs0.scratch_buf[ctrl_off.toNat + 10]'hc10
      let dst_lit := vs0.scratch_buf[ctrl_off.toNat + 11]'hc11
      wp Γ Q X (K h0.scratch_buf h0.tmp_lits h0.values raw_lhs mword arity gtype mode
        (mode == 0xFFFFFFFF#32) (mode == 0xFFFFFFFE#32) (mode == 0xFFFFFFFD#32) dst_lit) m) :
    wp Γ Q X (evPrologueSub hp g ctrl_off K) m := by
  subst hcv_eq
  obtain ⟨_, _, _, _, _, _, hbd_g, _, _, _, _, _, _, _, _⟩ := hgat0
  have hgn_bd2 : g.toNat + 2 ≤ g_len := Nat.le_trans (Nat.le_add_right _ _) hbd_g
  have hg1_gl : g.toNat + 1 < g_len := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgn_bd2
  have hg0_arr : g.toNat < vs0.scratch_buf.length :=
    hscrl0.symm ▸ Nat.lt_of_lt_of_le hg_lt hgl_cap0
  have hg1_scr : g.toNat + 1 < vs0.scratch_buf.length :=
    hscrl0.symm ▸ Nat.lt_of_lt_of_le hg1_gl hgl_cap0
  have hg1_arr : (g + 1#64).toNat < vs0.scratch_buf.length :=
    (ev_bv64_off_lt 1 hscrl0 hsc (Nat.lt_of_lt_of_le hg1_gl hgl_cap0)).2
  have hst_g0 : vs0.scratch_buf[g.toNat]'hg0_arr = raw_lhs := by
    have h := (hpref0 g.toNat hg_lt).trans hg0
    rw [List.getElem?_eq_getElem hg0_arr] at h; exact Option.some.inj h
  have hst_g1 : vs0.scratch_buf[g.toNat + 1]'hg1_scr = mword := by
    have h := (hpref0 (g.toNat + 1) hg1_gl).trans hg1
    rw [List.getElem?_eq_getElem hg1_scr] at h; exact Option.some.inj h
  have hm_init := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  clear hm; dsimp only [arrAtom] at hm_init; unfold evPrologueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hst_g0, hst_g1]
      have hng : (mword &&& congGarbFlag) = 0#32 := by simpa [hst_g1, congGarbFlag] using hc
      have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
        (by simpa only [arrset_simp] using hm_init)
      clear hm_init
      refine wp_join_group (ts := [i32])
        (fun p ma => ma = m ∧
          p.1 = if mword >>> 28 = 3#32 then mword &&& 0x03FFFFFF#32 else mword &&& 0xFF#32) ?_ ?_
      · intro _ pa ma ha
        rcases pa with ⟨arity, ⟨⟩⟩; rcases ha with ⟨rfl, har_eq⟩
        rw [Blocks.get_here]; dsimp only
        refine wp_join_group (ts := [i32])
          (fun p mg => mg = ma ∧
            p.1 = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28) ?_ ?_
        · intro _ pg mg hg_eq
          rcases pg with ⟨gtype, ⟨⟩⟩; rcases hg_eq with ⟨rfl, hgt_eq⟩
          rw [Blocks.get_here]; dsimp only
          have hc10 : ctrl_off.toNat + 10 < vs0.scratch_buf.length :=
            hscrl0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hctrl12
          have hc11 : ctrl_off.toNat + 11 < vs0.scratch_buf.length :=
            hscrl0.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hctrl12
          have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm_p0
          clear hm_p0
          change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
            (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs0 ⋆ R)) mg at hm_sc
          sym =>
            fsteps_nogrp
            ftactic => exact hK arity gtype hc10 hc11 hng har_eq hgt_eq
        · intro J116 hJ116
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, (ev_ite_pos hc).symm⟩
            · ftactic => exact ⟨rfl, (ev_ite_neg hc).symm⟩
      · intro J16 hJ16
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, (ev_ite_pos hc).symm⟩
          · ftactic => exact ⟨rfl, (ev_ite_neg hc).symm⟩

private theorem ev_j233_wp (Γ : Env) {eff_n : Nat} {g scrPtr : BitVec 64}
    {raw_lhs mword gtype mode : BitVec 32} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {P_copy : BitVec 32 → Mem 64 → Prop}
    {P_j334 : Tup Val [i32, i32, i32, .bool, .bool, .bool] → Mem 64 → Prop}
    {k_copy : Tup Cont [[i32]] → Expr Val Cont [i64]}
    {k_fin : Val i32 → Val i32 → Val i32 → Val .bool → Val .bool → Val .bool → Expr Val Cont [i64]}
    {k_raw k_norm :
      Val i32 → Tup Cont [[i32, i32, i32, .bool, .bool, .bool]] → Expr Val Cont [i64]}
    (heff_ge2 : 2 ≤ eff_n)
    (heff_eq_of : ∀ eff_a me, P_copy eff_a me → eff_a.toNat = eff_n)
    (h_copy : ∀ J233 : Cont [i32],
      (∀ eff_a me, P_copy eff_a me → J233 (eff_a, ()) me) → wp Γ Q X (k_copy (J233, ())) m)
    (h_fin : ∀ lhs' htag' har' nh' ch' irw mp,
      P_j334 (lhs', htag', har', nh', ch', irw, ()) mp →
      wp Γ Q X (k_fin lhs' htag' har' nh' ch' irw) mp)
    (h_reh : ∀ eff_a me, P_copy eff_a me →
      P_j334 (raw_lhs, gtype, eff_a, true, false, false, ()) me)
    (h_raw : ∀ eff_a me (J335 : Cont [i32, i32, i32, .bool, .bool, .bool]),
      P_copy eff_a me → mode ≠ 0xFFFFFFFE#32 →
      (∀ args mp, P_j334 args mp → J335 args mp) → wp Γ Q X (k_raw eff_a (J335, ())) me)
    (h_norm : ∀ eff_a me (J335 : Cont [i32, i32, i32, .bool, .bool, .bool]),
      P_copy eff_a me → mode ≠ 0xFFFFFFFE#32 → mode ≠ 0xFFFFFFFF#32 →
      (∀ args mp, P_j334 args mp → J335 args mp) → wp Γ Q X (k_norm eff_a (J335, ())) me) :
    wp Γ Q X (evJ233Slice g scrPtr raw_lhs mword gtype (mode == 0xFFFFFFFF#32)
      (mode == 0xFFFFFFFE#32) k_copy k_fin k_raw k_norm) m := by
  dsimp only [evJ233Slice]
  refine wp_join_group (ts := [i32]) (fun p me => P_copy p.1 me) ?_
    fun J233 hJ233 => h_copy J233 fun eff_a me h => hJ233 (eff_a, ()) me h
  intro _ pe me hpc; rcases pe with ⟨eff_a, ⟨⟩⟩; rw [Blocks.get_here]; dsimp only
  have heff_ge : 2 ≤ eff_a.toNat := (heff_eq_of eff_a me hpc).symm ▸ heff_ge2
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32, i32, i32, .bool, .bool, .bool]) P_j334 (fun _ p mp hp => by
        rcases p with ⟨l', ht', ha', nh', ch', irw, ⟨⟩⟩
        rw [Blocks.get_here]; exact h_fin l' ht' ha' nh' ch' irw mp hp) ?_
      intro J334 hJ334
      sym =>
        fsteps_nogrp
        ftactic =>
          have hne_reh : mode ≠ 0xFFFFFFFE#32 := by simpa using hc
          refine wp_join_group (ts := [i32, i32, i32, .bool, .bool, .bool]) P_j334
            (fun _ p mp hp => by
              rcases p with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
              rw [Blocks.get_here]; exact hJ334 (p0, p1, p2, p3, p4, p5, ()) mp hp) ?_
          intro J335 hJ335
          sym =>
            fsteps_nogrp
            · ftactic => exact h_raw eff_a me J335 hpc hne_reh hJ335
            · ftactic => exact h_norm eff_a me J335 hpc hne_reh (by simpa using hc) hJ335

/-- Canonical V2 WP proof for `kissat_congruence_eval_gate` (`congEvalGateSpec`). -/
public theorem kissat_congruence_eval_gate_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congEvalGateSpec args m Q X →
      Func.wp Γ kissat_congruence_eval_gate_body args m Q X := by
  intro args m Q X hspec
  let hp := args.1; let g := args.2.1; let ht_off := args.2.2.1
  let ht_sz := args.2.2.2.1; let next_ep := args.2.2.2.2.1; let ctrl_off := args.2.2.2.2.2.1
  rcases hspec with ⟨maxA, F0, F_cur, h0, vs0, scr0, g_len, o, b, t, i_off, q_off, R,
    hmaxA, hlen0, hd0, hclr0, hrepr0, hht_pos, _, hg_lt, hg_ht, hht_le,
    hpref0, hgat0, hseq0, hin0, hht0, hlay0, hmode_spec, hm, hQ⟩
  have hsc := hd0.caps.scratch_cap_lt
  have hmx := hd0.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have htl0 : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hd0.bounds.cur_vars_le
  have hctrl12 : ctrl_off.toNat + 12 ≤ h0.scratch_cap.toNat := hlay0.2.2.1
  have hgl_cap0 : g_len ≤ h0.scratch_cap.toNat :=
    Nat.le_trans hlay0.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) hctrl12)
  have hgat0_c := hgat0
  rcases hgat0_c with ⟨raw_lhs, mword, _, hg0, hg1, hraw_lt, hbd_g, har_str0, har_cv0, har_max0,
    _, hcol0, _, _, hsem0⟩
  have hg1_gl : g.toNat + 1 < g_len :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ _) hbd_g)
  have hst0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0, rfl⟩
  have hok_init : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
      ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h0 vs0 vs0 :=
    ⟨hst0, hclr0, (fun idx hi _ => hpref0 idx hi),
      congGateSeqOk_frame_slice (fun idx _ hi => hpref0 idx hi) hseq0,
      congGateInSeq_frame hpref0 hin0, (by rw [hpref0 (g.toNat + 1) hg1_gl]),
      evCongHtInv_frame_g hht0 hpref0 (fun _ _ => rfl), hlay0,
      rfl, rfl, rfl, rfl, (fun _ _ _ _ _ _ _ => rfl),
      (by rw [hpref0 (g.toNat + 1) hg1_gl]; exact Nat.le_refl _)⟩
  have hc9_cap : ctrl_off.toNat + 9 < h0.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hctrl12
  have hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
        ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m' := fun r h' vs' m' hok _ huns hm' => by
    refine hQ r h' vs' m' hok.1.hdr.cfg hok.1.arr_lens hok.1.core hok.2.1 hok.1.hdr.cur_vars
      hok.1.hdr.fuel hok.1.hdr.arena_len hok.1.hdr.tmp_len hok.1.hdr.min_clr_len
      hok.1.hdr.extend_len hok.1.hdr.delayed_len hok.1.hdr.d_eq hok.1.arena_refs hok.1.repr_inv
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2
      hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1
      ⟨hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1, ?_,
        hok.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ huns hok.1.glue_used23_eq hm'
    have h9 := hok.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hlen' : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
      hok.1.arr_lens .scratch_buf (by decide)
    have hsc'_n : h'.scratch_cap.toNat = h0.scratch_cap.toNat :=
      congrArg BitVec.toNat (congrArg FullHdrCfg.scratch_cap hok.1.hdr.cfg)
    have hc9' : ctrl_off.toNat + 9 < vs'.scratch_buf.length :=
      hlen'.symm ▸ hsc'_n.symm ▸ hc9_cap
    rw [List.getElem?_eq_getElem hc9', Option.getD_some] at h9
    rw [List.getElem?_eq_getElem hc9', h9]
  have hQ2 : ∀ h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
        ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h' vs0 vs' →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' := fun h' vs' m' hok huns hm' =>
    hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  have hQ0 : Q (0#64, ()) m :=
    hQ_all 0#64 h0 vs0 m hok_init (fun _ => trivial) (fun h => absurd rfl h) hm
  refine LeanQbe.T.FC.Ext.func_wp_eq (ev_bridge_prologue hp g ht_off ht_sz next_ep ctrl_off) ?_
  refine ev_prologue_wp Γ hmaxA hsc hscrl0 hctrl12 hgl_cap0 hg_lt hg0 hg1 hpref0 hgat0 rfl
    hm hQ0 fun arity gtype hc10 hc11 hng har_eq hgt_eq => ?_
  dsimp only
  let mode := vs0.scratch_buf[ctrl_off.toNat + 10]'hc10
  let dst_lit := vs0.scratch_buf[ctrl_off.toNat + 11]'hc11
  have hmode_g : mode = vs0.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32 := by
    dsimp only [mode]; rw [List.getElem?_eq_getElem hc10, Option.getD_some]
  have hdst_g : dst_lit = vs0.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32 := by
    dsimp only [dst_lit]; rw [List.getElem?_eq_getElem hc11, Option.getD_some]
  obtain ⟨har_n, _, eff_n, heff_ge2, heff_le, hsent_n, hrhs_n, hand_g,
    hxor_g, hite_g⟩ := ev_gate_decode hgat0 hg0 hg1 hng
  rw [← har_eq] at har_n heff_le hsent_n hxor_g hite_g
  rw [← hgt_eq] at hand_g hxor_g hite_g
  rw [ev_bridge_j233]
  have hkind0 : EvGateKind mword := by
    rcases (hsem0 hng).2 with ⟨h03, _⟩ | ⟨h1, h2, h4, _⟩ | ⟨h2, h3, _⟩
    · exact Or.inl h03
    · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
  have heff_cg : eff_n ≤ congGateArity mword := har_n ▸ heff_le
  have hscr_ge0 : g.toNat + 2 + eff_n ≤ scr0.length := ev_scr_ge_of_rhs heff_ge2 hrhs_n
  have hgate_of : ∀ (eff_a : BitVec 32) (tmp : List (BitVec 32)),
      eff_a.toNat = eff_n → tmp.length = h0.max_vars.toNat →
      (∀ k < eff_n, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) →
      EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a raw_lhs tmp :=
    fun eff_a tmp heff_eq htl htmp_i =>
      ev_hash_gate_ok_of_gate hgat0 hg0 hg1 hng hgt_eq (heff_eq.symm ▸ heff_cg)
        (heff_eq.symm ▸ heff_ge2) (heff_eq.symm ▸ hscr_ge0)
        (htl.symm ▸ heff_eq.symm ▸ Nat.le_trans heff_cg (Nat.le_trans har_cv0 hcv_le0))
        (by rw [heff_eq]; exact htmp_i) (fun h => by rw [heff_eq]; exact hand_g h)
        (fun h h2 h4 => by rw [heff_eq]; exact hxor_g h (har_n.symm ▸ h2) (har_n.symm ▸ h4))
        (fun h h3 => by rw [heff_eq]; exact hite_g h (BitVec.eq_of_toNat_eq (har_n.trans h3)))
  refine ev_j233_wp Γ
    (P_copy := fun eff_a me => eff_a.toNat = eff_n ∧ ∃ tmp : List (BitVec 32),
      tmp.length = h0.max_vars.toNat ∧
      (∀ k < eff_n, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) ∧ EvHeap h0 hp (vs0.set .tmp_lits tmp) R me)
    (P_j334 := EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
      ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 vs0 hp R)
    heff_ge2 (fun _ _ h => h.1)
    (fun J233 hJ233 => ev_copy_tmp_loop_wp Γ hsc hmx hscrl0 htl0 hgl_cap0
      (har_n.symm ▸ Nat.le_trans (Nat.add_le_add_left har_str0 _) hbd_g)
      (har_n.symm ▸ Nat.le_trans har_cv0 hcv_le0) heff_le hpref0 hsent_n hrhs_n hm hJ233)
    (fun _ _ _ _ _ _ mp hex => by
      rcases hex with ⟨hp', vsp, hnt, hnf, hirw, hmp⟩
      exact ev_finish_join_wp Γ hEquiv hAndMatch hXorMatch hAddBin hDenseProp hmaxA hht_pos hg_lt
        hg_ht hht_le rfl rfl rfl hnt hnf hirw hmp hQ_all)
    (fun eff_a me hpc => by
      rcases hpc with ⟨heff_eq, tmp, htl, htmp_i, hme⟩
      have htmp_self : (vs0.set .tmp_lits tmp).tmp_lits = tmp :=
        ArrVals.get_set_self vs0 .tmp_lits tmp
      exact ⟨h0, vs0.set .tmp_lits tmp,
        fun _ => ⟨evCoreOk_tmp hok_init htl,
          htmp_self.symm ▸ hgate_of eff_a tmp heff_eq htl htmp_i⟩,
        fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, hme⟩)
    (fun eff_a me J335 hpc _ hJ335 => by
      rcases hpc with ⟨heff_eq, tmp, htl, htmp_i, hme⟩
      have htmp_self : (vs0.set .tmp_lits tmp).tmp_lits = tmp :=
        ArrVals.get_set_self vs0 .tmp_lits tmp
      exact ev_raw_ext_wp Γ hSort hEquiv rfl hg0 hg1 hng hgt_eq har_n heff_eq heff_ge2 heff_cg
        (ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs0 (by decide) tmp) hpref0 hgat0
        (by rw [← har_n]; exact hsent_n) hkind0 hand_g hite_g (htmp_self.symm ▸ htmp_i)
        (htmp_self.symm ▸ hgate_of eff_a tmp heff_eq htl htmp_i) (evCoreOk_tmp hok_init htl) hme
        hQ2 hJ335)
    (fun eff_a me J335 hpc hne_rehash hne_raw hJ335 => by
      rcases hpc with ⟨heff_eq, tmp, htl, htmp_i, hme⟩
      have hoki := evCoreOk_tmp hok_init htl
      have htmp_self : (vs0.set .tmp_lits tmp).tmp_lits = tmp :=
        ArrVals.get_set_self vs0 .tmp_lits tmp
      have hmode_ev : (mode == 0xFFFFFFFD#32) = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
          LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat := fun hs => by
        have hne_s : mode ≠ 0xFFFFFFFD#32 := by simpa using hs
        rw [hmode_g, hdst_g]
        exact hmode_spec ⟨hmode_g ▸ hne_raw, hmode_g ▸ hne_rehash, hmode_g ▸ hne_s⟩
      exact ev_normal_mode_wp Γ hSort hUnit hEquiv hHtRemove rfl rfl rfl hmx hcv_le0
        (htmp_self.symm ▸ htl) (hoki.1.arr_lens .values (by decide)) hg_lt hg_ht hgl_cap0
        (ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs0 (by decide) tmp) hpref0 hg0
        hg1 hgt_eq har_n heff_eq heff_ge2 heff_cg hraw_lt hbd_g har_str0 har_cv0 har_max0 hcol0
        hrhs_n hkind0 hand_g hxor_g hite_g hmode_ev (htmp_self.symm ▸ htmp_i) hoki hme
        hQ_all hJ335)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
