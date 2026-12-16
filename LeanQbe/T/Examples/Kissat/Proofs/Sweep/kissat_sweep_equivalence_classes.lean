/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesMerge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_equivalence_classes`
(`Proofs.Sweep.kissat_sweep_equivalence_classes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Kitten LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

c0_arr_set_lens!

private c0_subexpr_slice! swClsTopSlice from kissat_sweep_equivalence_classes_body at []
  cut [k_lp at [to_jnz 2, jnzF, to_group]]
private c0_subexpr! swClsLoopSub from kissat_sweep_equivalence_classes_body at [to_jnz 2, jnzF,
  to_group]
private c0_subexpr! swClsRetSub from swClsLoopSub at [body 0]
private c0_subexpr_slice! swClsLoopSlice from swClsLoopSub at []
  cut [k_ret at [body 0],
       k_cmp at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz,
         jnzT, to_jnz, jnzT, to_group, entry],
       k_pc at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT,
         to_jnz, jnzT, to_group, body 0]]
private c0_subexpr! swClsIterRoot from swClsLoopSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz,
    jnzT, to_group]
private c0_subexpr! swClsCompactSub from swClsIterRoot at [entry]
private c0_subexpr_slice! swClsCompactSlice from swClsCompactSub at []
  cut [k_out at [to_jnz, jnzT]]
private c0_subexpr! swClsCompactOuterSub from swClsCompactSub at [to_jnz, jnzT]
private c0_subexpr_slice! swClsCompactOuterSlice from swClsCompactOuterSub at []
  cut [k_end at [body 0, to_jnz, jnzT]]
private c0_subexpr_slice! swClsCompactEndSlice from swClsCompactOuterSub at [body 0, to_jnz, jnzT]
  cut [k_seg at [body 0, to_jnz, jnzF]]
private c0_subexpr! swClsCompactSegSub from swClsCompactSub at
  [to_jnz, jnzT, body 0, to_jnz, jnzT, body 0, to_jnz, jnzF]
private c0_subexpr_slice! swClsCompactSegSlice from swClsCompactSegSub at []
  cut [k_in at [to_group, entry]]
private c0_subexpr! swClsCompactInnerSub from swClsCompactSegSub at [to_group, entry]
private c0_subexpr! swClsPostCompactSub from swClsIterRoot at [body 0]
private c0_subexpr_slice! swClsPostCompactSlice from swClsPostCompactSub at []
  cut [k_jth at [to_jnz 2, jnzF, to_group, body 0]]
private c0_subexpr! swClsJthBodySub from swClsPostCompactSub at [to_jnz 2, jnzF, to_group, body 0]
private c0_subexpr_slice! swClsJthBodySlice from swClsJthBodySub at []
  cut [k_js5 at [entry, body 0],
       k_pl at [entry, entry, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr! swClsPopLitSub from swClsJthBodySub at [entry, entry, to_jnz, jnzT, to_jnz,
  jnzT]
private c0_subexpr! swClsJs5Sub from swClsJthBodySub at [entry, body 0]
private c0_subexpr_slice! swClsJs5Slice from swClsJs5Sub at []
  cut [k_sb at [entry, body 0],
       k_po at [entry, entry, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr! swClsPopOtherSub from swClsJs5Sub at [entry, entry, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr! swClsSolveBlockSub from swClsJs5Sub at [entry, body 0]
private c0_subexpr_slice! swClsSolveBlockSlice from swClsSolveBlockSub at []
  cut [k_rem at [entry],
       k_s2 at [body 0, to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, body 0]]
private c0_subexpr! swClsRemSub from swClsSolveBlockSub at [entry]
private c0_subexpr! swClsSolve2BranchSub from swClsSolveBlockSub at
  [body 0, to_jnz 2, jnzF, to_group, body 0, to_jnz, jnzF, body 0]

private theorem swClsCompactSeg_decomp (hp part : Val i64) (J_outer : Tup Cont [[i32, i32]])
    (dst src end_src : Val i32) :
    swClsCompactSegSub hp part J_outer dst src end_src =
      swClsCompactSegSlice part J_outer dst src end_src
        (fun sz0 Jend => swClsCompactInnerSub hp part dst src end_src sz0 Jend) := rfl
private theorem swClsCompactOuter_decomp (hp tlim k part : Val i64)
    (J_ret : Tup Cont [[i32, i32, i32]]) (part_n neq steps1 : Val i32)
    (J_after : Tup Cont [[i32]]) :
    swClsCompactOuterSub hp tlim k part J_ret part_n neq steps1 J_after =
      swClsCompactOuterSlice hp tlim k J_ret part_n neq steps1 J_after
        (fun Jo dst src => swClsCompactEndSlice part src
          (fun end_src => swClsCompactSegSub hp part Jo dst src end_src)) := rfl
private theorem swClsCompact_decomp (hp tlim k part : Val i64)
    (J_ret : Tup Cont [[i32, i32, i32]]) (part_n neq steps1 : Val i32)
    (J_after : Tup Cont [[i32]]) :
    swClsCompactSub hp tlim k part J_ret part_n neq steps1 J_after =
      swClsCompactSlice k part_n J_after
        (swClsCompactOuterSub hp tlim k part J_ret part_n neq steps1 J_after) := rfl
private theorem swClsSolveBlock_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret J_lp : Tup Cont [[i32, i32, i32]]) (J_after : Tup Cont [[i32, i32]]) :
    swClsSolveBlockSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
        neq steps1 part_n lit other third J_after =
      swClsSolveBlockSlice hp nv tlim k assump k_ext J_ret J_lp neq steps1 part_n lit other
        (fun J_rem => swClsRemSub tlim k J_rem)
        (fun c0_cnt c0_off rem2 =>
          swClsSolve2BranchSub hp nv k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n lit other third J_after c0_cnt c0_off rem2) := rfl
private theorem swClsJs5_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret J_lp : Tup Cont [[i32, i32, i32]]) (J_cont : Tup Cont [[i32, i32]]) :
    swClsJs5Sub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
        neq steps1 part_n lit other third J_cont =
      swClsJs5Slice hp k other J_cont
        (fun J_after =>
          swClsSolveBlockSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n lit other third J_after)
        (fun J_after => swClsPopOtherSub part neq part_n third J_after) := rfl
private theorem swClsJthBody_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 third lit other : Val i32)
    (J_ret J_lp : Tup Cont [[i32, i32, i32]]) :
    swClsJthBodySub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
        neq steps1 part_n lit other third =
      swClsJthBodySlice hp k J_lp steps1 lit
        (fun J_cont =>
          swClsJs5Sub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n lit other third J_cont)
        (fun J_cont => swClsPopLitSub part neq part_n other third J_cont) := rfl
private theorem swClsPostCompact_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 : Val i32) (J_ret J_lp : Tup Cont [[i32, i32, i32]]) :
    swClsPostCompactSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
        neq steps1 part_n =
      swClsPostCompactSlice part J_ret neq steps1 part_n
        (fun lit other third =>
          swClsJthBodySub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n lit other third) := rfl
private theorem swClsLoop_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv rbit_in steps0 : Val i32) :
    swClsLoopSub hp nv rbit_in tlim k assump k_ext eqb part cone_elim steps0 =
      swClsLoopSlice hp rbit_in tlim k steps0 (swClsRetSub hp)
        (fun J_ret part_n neq steps1 J_after =>
          swClsCompactSub hp tlim k part J_ret part_n neq steps1 J_after)
        (fun J_ret J_lp neq steps1 part_n =>
          swClsPostCompactSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n) := by rw [swClsLoopSlice_eq]
private theorem swClsTop_eq (hp tlim : Val i64) (nv rbit_in : Val i32) :
    kissat_sweep_equivalence_classes_body Val Cont (hp, nv, rbit_in, tlim, ()) =
      swClsTopSlice hp nv (fun k assump k_ext eqb part cone_elim steps0 =>
        swClsLoopSub hp nv rbit_in tlim k assump k_ext eqb part cone_elim steps0) := by
  refine (swClsTopSlice_eq hp nv rbit_in tlim).trans (congrArg (swClsTopSlice hp nv) ?_)
  funext k assump k_ext eqb part cone_elim steps0; dsimp only

set_option allowUnsafeReducibility true in
attribute [irreducible] swClsRetSub swClsCompactInnerSub swClsCompactSegSub swClsCompactOuterSub
  swClsCompactSub swClsRemSub swClsSolve2BranchSub swClsSolveBlockSub swClsPopOtherSub
  swClsJs5Sub swClsPopLitSub swClsJthBodySub swClsPostCompactSub swClsLoopSub

/-! ## 1b. Pure `Nat` / `BitVec` Micro-Lemmas -/

private theorem cls_bv32_add1 {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ 2 * mv) (hmv : mv < 2 ^ 30) : (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hx hn)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two) (by decide)))
private theorem cls_bv32_sub {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem cls_eq_pred_of_lt_ge {a b : Nat} (hlt : a < b) (hge : b ≤ a + 1) : a = b - 1 := by
  rw [← Nat.le_antisymm hlt hge]; rfl
private theorem cls_sub_lt_sub {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1
private theorem cls_lt_of_lt_succ_ne {i e : Nat} (hlt : i < e + 1) (hne : i ≠ e) : i < e :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
private theorem cls_sz_add_sub {e p q d s : Nat} (hpe : p < e) (hdq : d ≤ q)
    (hsz : s = (e - p) + (q - d)) : s = (e - (p + 1)) + (q + 1 - d) := by
  have h1 : e - p = e - (p + 1) + 1 := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hpe)]
  rw [hsz, h1, Nat.sub_add_comm hdq, Nat.add_right_comm, Nat.add_assoc]
private theorem cls_sz_sub1 {e p q d s : Nat} (hpe : p < e)
    (hsz : s = (e - p) + (q - d)) : s - 1 = (e - (p + 1)) + (q - d) := by
  have h1 : e - p = e - (p + 1) + 1 := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hpe)]
  rw [hsz, h1, Nat.add_right_comm, Nat.add_sub_cancel]
private theorem cls_sz_pos {e p q d s : Nat} (hpe : p < e)
    (hsz : s = (e - p) + (q - d)) : 1 ≤ s :=
  hsz ▸ Nat.le_trans (Nat.sub_pos_of_lt hpe) (Nat.le_add_right _ _)
private theorem cls_kb_lt {kb len : Nat} (k : Nat) (h : kb + 25 ≤ len)
    (hk : decide (k < 25) = true) : kb + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (of_decide_eq_true hk) kb) h
private theorem cls_mv_lt30 {mv : Nat} (h : mv < 2 * dimacsBound) : mv < 2 ^ 30 :=
  Nat.lt_trans h (by decide)
private theorem cls_mv_8_le64 {mv : Nat} (h : mv < 2 ^ 30) : 8 * mv ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))
private theorem cls_mv_4_2_le64 {mv : Nat} (h : mv < 2 ^ 30) : 4 * (2 * mv) ≤ 2 ^ 64 := by
  rw [← Nat.mul_assoc]; exact cls_mv_8_le64 h
private theorem cls_pn_sub_lt {pn mv k : Nat} (hpn : pn ≤ 2 * mv) (hk : k ≤ pn)
    (hk0 : decide (0 < k) = true) : pn - k < 2 * mv :=
  Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.lt_of_lt_of_le (of_decide_eq_true hk0) hk) (of_decide_eq_true hk0)) hpn
private theorem cls_ge4_of_ge3_ne3 {x : BitVec 32} (h3 : 3 ≤ x.toNat) (hne : x ≠ 3#32) :
    4 ≤ x.toNat := Nat.lt_of_le_of_ne h3 fun h => hne (BitVec.eq_of_toNat_eq h.symm)
private theorem cls_gl_lt {gv l cv mv : Nat} (hgv : gv < cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) : 2 * gv + l % 2 < 2 ^ 32 ∧ 2 * gv + l % 2 < 2 * cv := by
  have h1 : 2 * gv + l % 2 < 2 * cv := by
    have h2 : 2 * gv + 2 = 2 * (gv + 1) := (Nat.mul_add 2 gv 1).symm
    exact Nat.lt_of_lt_of_le (h2 ▸ Nat.add_lt_add_left (Nat.mod_lt l Nat.zero_lt_two) (2 * gv))
      (Nat.mul_le_mul_left 2 hgv)
  exact ⟨Nat.lt_trans h1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_le_of_lt hcv (cls_mv_lt30 hmv)) Nat.zero_lt_two) (by decide)), h1⟩
private theorem cls_xor1_div2 (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  have hx : n ^^^ 1 = 2 * (n / 2) + (1 - n % 2) := by
    have h := nat_xor1_lit2 (n / 2) (n % 2) (Nat.mod_lt n Nat.zero_lt_two)
    rwa [Nat.div_add_mod] at h
  rw [hx, Nat.mul_add_div Nat.zero_lt_two,
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide)), Nat.add_zero]
private theorem cls_k6_sub_add_lt {maxV k len : Nat} (hk : k < maxV)
    (hle : 1280 + 2 * maxV ≤ len) : 1280 + maxV + k < len :=
  Nat.lt_of_lt_of_le (by rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.add_lt_add_left hk _) hle
private theorem cls_comm_1280 (m k : Nat) : 1280 + m + k = m + k + 1280 := by
  rw [Nat.add_comm 1280 m, Nat.add_right_comm]
private theorem cls_sub_add_le_add {a b c : Nat} (hb : b ≤ a) : a - b + b ≤ a + c := by
  rw [Nat.sub_add_cancel hb]; exact Nat.le_add_right a c
private theorem cls_scr_lt61 {i len cap : Nat} (hi : i < len) (hl : len = cap)
    (hc : cap < dimacsBound) : i < 2 ^ 61 := Nat.lt_trans (hl ▸ hi) (Nat.lt_trans hc (by decide))
private theorem cls_ptr_off (p : BitVec 64) (base off : Nat) :
    p + BitVec.ofNat 64 (4 * base) + BitVec.ofNat 64 (4 * off) =
      p + BitVec.ofNat 64 (4 * (base + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
private theorem cls_ptr_u32 (p : BitVec 64) (base : Nat) (i : BitVec 32) {k : Nat}
    (hk : i.toNat = k) :
    p + BitVec.ofNat 64 (4 * base) + BitVec.setWidth 64 i * 4#64 =
      p + BitVec.ofNat 64 (4 * (base + k)) := by
  rw [← hk, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_u32_mul_ofNat, cls_ptr_off]
private theorem cls_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepClassesArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf)) vs) := by
  simpa only [ArrSet.cons, ArrSet.nil, sep_emp, List.mem_singleton, arrAtom] using
    ArrSet.carve (h := h) (as := sweepClassesArrs) (vs := vs) [.scratch_buf]
      (by decide) sweepClassesArrs_nodup (by decide)
private theorem wp_ld32_scr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (haddr : addr = h.scratch_buf + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) (hi : idx < vs.scratch_buf.length)
    (hidx61 : idx < 2 ^ 61) (hk : wp Γ Q X (k (vs.scratch_buf[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  rw [cls_carve_scr] at hm
  have hm1 : (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf)) vs ⋆ R)) m := by
    fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < vs.scratch_buf.length := by rw [hidx_eq]; exact hi
  have hld := c0_load_array (t := i32) hm1 hi' rfl (by decide)
  have hget : vs.scratch_buf[(BitVec.ofNat 64 idx).toNat]'hi' = vs.scratch_buf[idx]'hi := by
    congr 1
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hget, hmul, ← haddr] at hld; exact wp_load_of hld hk
private theorem wp_st32_scr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr : BitVec 64} {v : Arg Val i32} {vs : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [i64]}
    (haddr : addr = h.scratch_buf + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs (vs.set .scratch_buf xs) ⋆ R) m)
    (hi : idx < xs.length) (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs
        (vs.set .scratch_buf (xs.set idx v.val)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m := by
  rw [cls_carve_scr] at hm; dsimp only [ArrVals.set] at hm
  have hm1 : (array (t := i32) h.scratch_buf xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf))
        (vs.set .scratch_buf xs) ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm1 hi' rfl (by decide)
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hmul, ← haddr] at hok hm'; rw [hidx_eq] at hm'
  refine ⟨hok, hk _ ?_⟩; rw [cls_carve_scr]
  have hrest : ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf))
      (vs.set .scratch_buf (xs.set idx v.val)) =
      ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf)) (vs.set .scratch_buf xs) :=
    ArrSet.congr_vals fun a ha =>
      let hne := of_decide_eq_true (List.mem_filter.mp ha).2
      (ArrVals.get_set_ne vs hne _).trans (ArrVals.get_set_ne vs hne _).symm
  rw [hrest]
  change (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (xs.set idx v.val) ⋆
    ArrSet h (sweepClassesArrs.filter (· ≠ .scratch_buf)) (vs.set .scratch_buf xs)) ⋆ R)
    (storeMem m i32 addr v.val)
  fperm hm'
private theorem cls_set_scr_self (vs : ArrVals) : vs.set .scratch_buf vs.scratch_buf = vs := by
  cases vs; rfl

/-! ## 2. Partition Compaction Proof (`classes_compact_wp`) -/

private theorem classes_compact_end_wp {Γ Q X} {part0 : List (BitVec 32)}
    {part_ptr : BitVec 64} {part : List (BitVec 32)}
    {ks_nv max_vars src part_n : Nat} {src32 : BitVec 32} {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hp0 : SweepPartU32Ok ks_nv max_vars part_n part0) (hmv : max_vars < 2 ^ 30)
    (hlen : part.length = 2 * max_vars)
    (hsrc_lt : src < part_n) (hsrc_eq : src32.toNat = src)
    (htail : ∀ i, src ≤ i → part[i]? = part0[i]?)
    (hm : (array (t := i32) part_ptr part ⋆ R_rem) m)
    (k : BitVec 32 → Expr Val Cont [i64])
    (hk : ∀ (end_src : BitVec 32), src ≤ end_src.toNat → end_src.toNat < part_n →
      part0[end_src.toNat]?.getD 0#32 = 0xFFFFFFFF#32 →
      (∀ i, src ≤ i → i < end_src.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) →
      wp Γ Q X (k end_src) m) :
    wp Γ Q X (swClsCompactEndSlice part_ptr src32 k) m := by
  unfold swClsCompactEndSlice
  sym =>
    fwhile (proj := fun es : BitVec 32 => (es, ()))
      (μ := fun es => part_n - es.toNat)
      (inv := fun es => src ≤ es.toNat ∧ es.toNat < part_n ∧
        ∀ i, src ≤ i → i < es.toNat → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    · fsteps_nogrp
      ftactic =>
        exact ⟨hsrc_eq ▸ Nat.le_refl _, hsrc_eq ▸ hsrc_lt,
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hsrc_eq ▸ h2)) (Nat.lt_irrefl _)⟩
    · ftactic =>
        rename_i Je es ih hse hep hne
        have hpn_le : part_n ≤ 2 * max_vars := hp0.1
        have hes_bd : es.toNat < part.length := hlen ▸ Nat.lt_of_lt_of_le hep hpn_le
        have hlast : part0[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32 :=
          hp0.2.2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hep)
        have htail_es : part[es.toNat] = part0[es.toNat]?.getD 0#32 := by
          have ht := htail es.toNat hse; rw [List.getElem?_eq_getElem hes_bd] at ht
          rw [← ht, Option.getD_some]
        have hes1 : (es + 1).toNat = es.toNat + 1 := cls_bv32_add1 hep hpn_le hmv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt1 : es.toNat + 1 < part_n := Nat.lt_of_not_ge fun hge => by
                apply hc; rw [htail_es, cls_eq_pred_of_lt_ge hep hge, hlast]; rfl
              rw [hes1]; exact cls_sub_lt_sub (Nat.lt_succ_self _) (Nat.le_of_lt hlt1)
          · ftactic =>
              have hne_ff : part0[es.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                intro hff; apply hc; rw [htail_es, hff]; rfl
              have hlt1 : es.toNat + 1 < part_n := Nat.lt_of_not_ge fun hge =>
                hne_ff (cls_eq_pred_of_lt_ge hep hge ▸ hlast)
              exact ⟨hes1 ▸ Nat.le_succ_of_le hse, hes1 ▸ hlt1, fun i hi1 hi2 => by
                rw [hes1] at hi2
                by_cases hie : i = es.toNat
                · rcases hie with rfl; exact hne_ff
                · exact hne i hi1 (cls_lt_of_lt_succ_ne hi2 hie)⟩
          · ftactic =>
              exact hk es hse hep (by rw [← htail_es]; exact hc) hne

private structure ClassesCompactState (F_cur : List (List Nat)) (h : FullHdr)
    (vs_base : ArrVals) (ks0_nv ks0_mv neq : BitVec 32) (scr part : List (BitVec 32)) : Prop where
  scr_len : scr.length = h.scratch_cap.toNat
  scr_inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
    (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs_base.scratch_buf)
      ks0_nv.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv = ks0_nv
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v = ks0_mv
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq = neq
  scr_pre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr[i]? = vs_base.scratch_buf[i]?
  hwm : SweepHwmOk h vs_base.glue_used scr
  part_len : part.length = 2 * h.max_vars.toNat

private theorem classes_compact_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur h vs_base ks0_nv ks0_mv neq} {scr part : List (BitVec 32)} {hp64 : BitVec 64}
    {lit : BitVec 32} {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hc : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr part)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hlit : lit.toNat < 2 * ks0_nv.toNat)
    (hm : (Eq (h.At hp64) ⋆ array (t := i32) h.scratch_buf scr ⋆
      array (t := i32) h.sim_sig part ⋆ R_rem) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) (scr' : List (BitVec 32)) m',
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part →
      (Eq (h.At hp64) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part ⋆ R_rem) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp64, Arg.var lit, ()) k) m := by
  refine FC.Head.head_wp_call rfl (hFlip _ _ _ _ ?_)
  refine ⟨ConeModelSet F_cur
      (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs_base.scratch_buf) ks0_nv.toNat,
    h, scr, array (t := i32) h.sim_sig part ⋆ R_rem,
    ⟨hscr_ge, hcap_lt, hc.scr_len, hc.scr_inv, hc.nv_eq ▸ hlit⟩,
    by fperm hm, fun ok scr' m' hpost hm' => ?_⟩
  have hc' : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part :=
    { scr_len := hpost.scr_len
      scr_inv := hpost.inv
      nv_eq := hpost.nv_eq.trans hc.nv_eq
      mv_eq := hpost.tail_eq.2.1.trans hc.mv_eq
      neq_eq := hpost.neq_eq.trans hc.neq_eq
      scr_pre := fun i hi => (hpost.prefix_eq i hi).trans (hc.scr_pre i hi)
      hwm := sweepHwmOk_of_tailEq hc.hwm rfl hpost.tail_eq hpost.nv_eq
      part_len := hc.part_len }
  exact hk ok scr' m' hc' (by fperm hm')

private theorem classes_compact_inner_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur h hp vs_base} {ks0_nv ks0_mv neq : BitVec 32} {part0 scr0 part_in : List (BitVec 32)}
    {dst src end_src part_n : Nat} {dst32 src32 end_src32 sz0 : BitVec 32}
    {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hp0 : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat part_n part0)
    (hc0 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr0 part_in)
    (hp_dst : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst part_in)
    (hdst_le : dst ≤ src) (hsrc_le : src ≤ end_src) (hend_lt : end_src < part_n)
    (hdst32 : dst32.toNat = dst) (hsrc32 : src32.toNat = src) (hend32 : end_src32.toNat = end_src)
    (hsz0_def : sz0 = end_src32 - src32)
    (htail0 : ∀ i, src ≤ i → part_in[i]? = part0[i]?)
    (hne_seg : ∀ i, src ≤ i → i < end_src → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig0 : ∀ i < dst, part_in[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part_in[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆
      array (t := i32) h.sim_sig part_in ⋆ R_rem) m)
    (Jend : Cont [i32, i32, i32])
    (hJend : ∀ (sz_e q_e p_e : BitVec 32) scr' part' m',
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' →
      (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) →
      (∀ i < dst, part'[i]? = part_in[i]?) →
      (1 < sz_e.toNat →
        (∀ i, end_src ≤ i → part'[i]? = part0[i]?) ∧
        dst ≤ q_e.toNat ∧ q_e.toNat ≤ end_src ∧ 2 ≤ q_e.toNat - dst ∧
        (∀ i < q_e.toNat, part'[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
          (part'[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
        (∀ i, dst ≤ i → i < q_e.toNat → part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
        (∀ i < q_e.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          ∃ k < end_src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            part'[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
        (∀ i < q_e.toNat, ∀ j < q_e.toNat, i ≠ j →
          part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part'[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
          (part'[i]?.getD 0#32).toNat / 2 ≠ (part'[j]?.getD 0#32).toNat / 2)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part' ⋆ R_rem) m' →
      Jend (sz_e, q_e, p_e, ()) m') :
    wp Γ Q X (swClsCompactInnerSub hp h.sim_sig dst32 src32 end_src32 sz0 (Jend, ())) m := by
  unfold swClsCompactInnerSub; subst hsz0_def; have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hsz0 : (end_src32 - src32).toNat = end_src - src := by
    rw [cls_bv32_sub (hsrc32 ▸ hend32 ▸ hsrc_le), hend32, hsrc32]
  let Inv (st : BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32))
      (m' : Mem 64) : Prop :=
    let (sz, q, p, scr, part) := st
    ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr part ∧
    dst ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ src ≤ p.toNat ∧ p.toNat ≤ end_src ∧
    sz.toNat = (end_src - p.toNat) + (q.toNat - dst) ∧
    (∀ i, p.toNat ≤ i → part[i]? = part0[i]?) ∧
    (∀ i < dst, part[i]? = part_in[i]?) ∧
    (∀ i < q.toNat, part[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
      (part[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
    (∀ i, dst ≤ i → i < q.toNat → part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
    (∀ i < q.toNat, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < p.toNat, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
    (∀ i < q.toNat, ∀ j < q.toNat, i ≠ j →
      part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      (part[i]?.getD 0#32).toNat / 2 ≠ (part[j]?.getD 0#32).toNat / 2) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.sim_sig part ⋆ R_rem) m'
  refine wp_while_record_mem
    (proj := fun st => (st.1, st.2.1, st.2.2.1, ()))
    (μ := fun st => end_src - st.2.2.1.toNat) (Inv := Inv) ?_ ?_
  · intro Jp hJp
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hJp (end_src32 - src32, dst32, src32, scr0, part_in) m
          ⟨hc0, hdst32 ▸ Nat.le_refl _, hdst32 ▸ hsrc32 ▸ hdst_le, hsrc32 ▸ Nat.le_refl _,
            hsrc32 ▸ hsrc_le, by rw [hsz0, hsrc32, hdst32, Nat.sub_self, Nat.add_zero],
            hsrc32 ▸ htail0, fun _ _ => rfl, ?_, ?_, hdst32 ▸ hsrc32 ▸ horig0, ?_, hm⟩
        · intro i hi; exact hp_dst.2.1 i (hdst32 ▸ hi)
        · intro i h1 h2; exact absurd (Nat.lt_of_le_of_lt h1 (hdst32 ▸ h2)) (Nat.lt_irrefl _)
        · intro i hi j hj; exact hp_dst.2.2.2.2 i (hdst32 ▸ hi) j (hdst32 ▸ hj)
  · rintro Jp ⟨sz, q, p, scr, part⟩ m' ⟨hc_cur, hdq, hqp, hsp, hpe, hsz, htp, hpre, hval,
      hns, horig, hnd, hm_cur⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end_src := hend32 ▸ ‹p.toNat < end_src32.toNat›
          have hp_bd : p.toNat < part.length :=
            hc_cur.part_len ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hp_lt hend_lt) hpn_le
          have hstep := classes_compact_inner_step hp0 hp_lt hend_lt hdq hqp hc_cur.part_len
            htp hne_seg hsp hval hns horig hnd hsz
          have hp1_eq : (p + 1).toNat = p.toNat + 1 :=
            cls_bv32_add1 (Nat.lt_trans hp_lt hend_lt) hpn_le hmv
          sym =>
            fsteps_nogrp
            ftactic =>
              have hlit_eq : part[p.toNat] = part[p.toNat]?.getD 0#32 := by
                rw [List.getElem?_eq_getElem hp_bd, Option.getD_some]
              have hlit_lt : part[p.toNat].toNat < 2 * ks0_nv.toNat := hlit_eq ▸ hstep.2.2.1
              refine wp_join_group (fun (pn : Tup Val [i32, i32]) (m2 : Mem 64) =>
                ∃ scr2 part2,
                  ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr2 part2 ∧
                  dst ≤ pn.2.1.toNat ∧ pn.2.1.toNat ≤ p.toNat + 1 ∧
                  pn.1.toNat = (end_src - (p.toNat + 1)) + (pn.2.1.toNat - dst) ∧
                  (∀ i, p.toNat + 1 ≤ i → part2[i]? = part0[i]?) ∧
                  (∀ i < dst, part2[i]? = part_in[i]?) ∧
                  (∀ i < pn.2.1.toNat, part2[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
                    (part2[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
                  (∀ i, dst ≤ i → i < pn.2.1.toNat → part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
                  (∀ i < pn.2.1.toNat, part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                    ∃ k < p.toNat + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                      part2[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
                  (∀ i < pn.2.1.toNat, ∀ j < pn.2.1.toNat, i ≠ j →
                    part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                    part2[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                    (part2[i]?.getD 0#32).toNat / 2 ≠ (part2[j]?.getD 0#32).toNat / 2) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
                    array (t := i32) h.sim_sig part2 ⋆ R_rem) m2) ?_ ?_
              · rintro Jn ⟨sz_n, q_n, ⟨⟩⟩ m2 ⟨scr2, part2, hc2, h2dq, h2qp, h2sz, h2tp, h2pr,
                  h2val, h2ns, h2or, h2nd, hm2⟩
                rw [Blocks.get_here]; dsimp only
                exact ih (sz_n, q_n, p + 1, scr2, part2) m2
                  (by dsimp only; rw [hp1_eq]; exact cls_sub_lt_sub (Nat.lt_succ_self _) hp_lt)
                  ⟨hc2, h2dq, hp1_eq ▸ h2qp, hp1_eq ▸ Nat.le_succ_of_le hsp, hp1_eq ▸ hp_lt,
                    hp1_eq ▸ h2sz, hp1_eq ▸ h2tp, h2pr, h2val, h2ns, hp1_eq ▸ h2or, h2nd, hm2⟩
              · intro Jn hJn
                refine classes_compact_flip_wp hFlip
                  hc_cur hscr_ge hcap_lt hlit_lt hm_cur _ fun ok scr' m2 hc' hm2 => ?_
                dsimp only
                cases ok
                · have hq_lt_end : q.toNat < end_src := Nat.lt_of_le_of_lt hqp hp_lt
                  have hq_bd : q.toNat < part.length :=
                    hc_cur.part_len ▸ Nat.lt_of_lt_of_le (Nat.lt_trans hq_lt_end hend_lt) hpn_le
                  have hq1_eq : (q + 1).toNat = q.toNat + 1 :=
                    cls_bv32_add1 (Nat.lt_trans hq_lt_end hend_lt) hpn_le hmv
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m3 pk hpk _ hm3
                      rw [hpk, hlit_eq] at hm3
                      have hc'2 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq
                          scr' (part.set q.toNat (part[p.toNat]?.getD 0#32)) :=
                        { hc' with part_len := hstep.2.2.2.1 }
                      exact ⟨scr', _, hc'2, hq1_eq ▸ Nat.le_succ_of_le hdq,
                        hq1_eq ▸ Nat.add_le_add_right hqp 1,
                        hq1_eq ▸ cls_sz_add_sub hp_lt hdq hsz,
                        hstep.2.2.2.2.1,
                        fun i hi => by
                          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hdq))]
                          exact hpre i hi,
                        hq1_eq ▸ hstep.2.2.2.2.2.1,
                        fun i hi1 hi2 => hstep.2.2.2.2.2.2.1 i hi1 (hq1_eq ▸ hi2),
                        hq1_eq ▸ hstep.2.2.2.2.2.2.2.1,
                        fun i hi j hj =>
                          hstep.2.2.2.2.2.2.2.2 i (hq1_eq ▸ hi) j (hq1_eq ▸ hj),
                        by fperm hm3⟩
                · have hsz_pos : 1 ≤ sz.toNat := cls_sz_pos hp_lt hsz
                  have hsz1 : (sz - 1).toNat = sz.toNat - 1 := cls_bv32_sub hsz_pos
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsz_lt2 : (sz - 1).toNat < 2 := hsz1.symm ▸ hc
                        refine hJend (sz - 1) q (p + 1) scr' part m2 hc'
                          (fun i hi => htp i (Nat.le_trans (Nat.le_of_lt hp_lt)
                            (Nat.le_trans (Nat.le_succ _) hi))) hpre
                          (fun hgt => absurd (Nat.lt_of_le_of_lt hgt hsz_lt2) (Nat.lt_irrefl 2)) hm2
                    · ftactic =>
                        exact ⟨scr', part, hc', hdq, Nat.le_succ_of_le hqp,
                          hsz1 ▸ cls_sz_sub1 hp_lt hsz,
                          fun i hi => htp i (Nat.le_trans (Nat.le_succ _) hi), hpre,
                          hval, hns,
                          fun i hi hni => by
                            obtain ⟨k, hk1, hk2, hk3⟩ := horig i hi hni
                            exact ⟨k, Nat.lt_succ_of_lt hk1, hk2, hk3⟩,
                          hnd, hm2⟩
      · ftactic =>
          have hp_ge : end_src ≤ p.toNat := hend32 ▸ Nat.not_lt.mp ‹¬ p.toNat < end_src32.toNat›
          have hp_eq : p.toNat = end_src := Nat.le_antisymm hpe hp_ge
          have hsz_eq : sz.toNat = q.toNat - dst := by
            rw [hsz, hp_eq, Nat.sub_self, Nat.zero_add]
          refine hJend sz q p scr part m' hc_cur
            (fun i hi => htp i (hp_eq ▸ Nat.le_trans (Nat.le_succ _) hi)) hpre
            (fun hgt => ⟨fun i hi => htp i (hp_eq ▸ hi), hdq, hp_eq ▸ hqp, hsz_eq ▸ hgt, hval, hns,
              fun i hi hni => by
                obtain ⟨k, hk1, hk2, hk3⟩ := horig i hi hni
                exact ⟨k, hp_eq ▸ hk1, hk2, hk3⟩,
              hnd⟩) hm_cur

private theorem classes_compact_seg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur h hp vs_base ks0_nv ks0_mv neq part0 scr0 part_in}
    {dst src end_src part_n : Nat} {dst32 src32 end_src32 : BitVec 32}
    {R_rem : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat) (hcap_lt : h.scratch_cap.toNat < dimacsBound)
    (hmv : h.max_vars.toNat < 2 ^ 30)
    (hp0 : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat part_n part0)
    (hc0 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr0 part_in)
    (hp_dst : SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst part_in)
    (hdst_ge : dst = 0 ∨ 2 < dst) (hdst_le : dst ≤ src) (hsrc_le : src ≤ end_src)
    (hend_lt : end_src < part_n)
    (hdst32 : dst32.toNat = dst) (hsrc32 : src32.toNat = src) (hend32 : end_src32.toNat = end_src)
    (htail0 : ∀ i, src ≤ i → part_in[i]? = part0[i]?)
    (hne_seg : ∀ i, src ≤ i → i < end_src → part0[i]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (horig0 : ∀ i < dst, part_in[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧ part_in[i]?.getD 0#32 = part0[k]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆
      array (t := i32) h.sim_sig part_in ⋆ R_rem) m)
    (J_outer : Cont [i32, i32])
    (hJ_outer : ∀ (dst' src' : BitVec 32) (scr' part' : List (BitVec 32)) (m' : Mem 64),
      ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' →
      SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat dst'.toNat part' →
      (dst'.toNat = 0 ∨ 2 < dst'.toNat) → dst'.toNat ≤ src'.toNat → src'.toNat = end_src + 1 →
      (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) →
      (∀ i < dst'.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
        ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
          part'[i]?.getD 0#32 = part0[k]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
        array (t := i32) h.sim_sig part' ⋆ R_rem) m' →
      J_outer (dst', src', ()) m') :
    wp Γ Q X (swClsCompactSegSub hp h.sim_sig (J_outer, ()) dst32 src32 end_src32) m := by
  rw [swClsCompactSeg_decomp]; have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hend1 : (end_src32 + 1).toNat = end_src + 1 :=
    hend32 ▸ cls_bv32_add1 (hend32.symm ▸ hend_lt) hpn_le hmv
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun (pe : Tup Val [i32, i32, i32]) (m2 : Mem 64) =>
        ∃ scr' part',
          ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part' ∧
          (∀ i, end_src + 1 ≤ i → part'[i]? = part0[i]?) ∧
          (∀ i < dst, part'[i]? = part_in[i]?) ∧
          (1 < pe.1.toNat →
            (∀ i, end_src ≤ i → part'[i]? = part0[i]?) ∧
            dst ≤ pe.2.1.toNat ∧ pe.2.1.toNat ≤ end_src ∧ 2 ≤ pe.2.1.toNat - dst ∧
            (∀ i < pe.2.1.toNat, part'[i]?.getD 0#32 = 0xFFFFFFFF#32 ∨
              (part'[i]?.getD 0#32).toNat < 2 * ks0_nv.toNat) ∧
            (∀ i, dst ≤ i → i < pe.2.1.toNat → part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
            (∀ i < pe.2.1.toNat, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
              ∃ k < end_src, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                part'[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
            (∀ i < pe.2.1.toNat, ∀ j < pe.2.1.toNat, i ≠ j →
              part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 → part'[j]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
              (part'[i]?.getD 0#32).toNat / 2 ≠ (part'[j]?.getD 0#32).toNat / 2)) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
            array (t := i32) h.sim_sig part' ⋆ R_rem) m2) ?_ ?_
      · rintro Jend ⟨sz_e, q_e, p_e, ⟨⟩⟩ m2 ⟨scr', part', hc', htp', hpre', hge1, hm2⟩
        rw [Blocks.get_here]; dsimp only
        refine wp_join_group (fun (pd : Tup Val [i32]) (m3 : Mem 64) =>
          ∃ scr2 part2,
            ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr2 part2 ∧
            SweepPartU32Ok ks0_nv.toNat h.max_vars.toNat pd.1.toNat part2 ∧
            (pd.1.toNat = 0 ∨ 2 < pd.1.toNat) ∧ pd.1.toNat ≤ end_src + 1 ∧
            (∀ i, end_src + 1 ≤ i → part2[i]? = part0[i]?) ∧
            (∀ i < pd.1.toNat, part2[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
              ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                part2[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr2 ⋆
              array (t := i32) h.sim_sig part2 ⋆ R_rem) m3) ?_ ?_
        · rintro Jnxt ⟨d_o, ⟨⟩⟩ m3 ⟨scr2, part2, hc2, hp2, hd2, hle2, htp2, hor2, hm3⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ_outer d_o (end_src32 + 1) scr2 part2 m3 hc2 hp2 hd2
                (by rw [hend1]; exact hle2) hend1 htp2 hor2 hm3
        · intro Jnxt hJnxt
          sym =>
            fsteps_nogrp
            · ftactic =>
                dsimp only at hge1
                have hsz1 : 1 < sz_e.toNat := ‹(1 : BitVec 32).toNat < sz_e.toNat›
                obtain ⟨htp_e, hdq, hqe, hsz2, hval, hns, horig, hnd⟩ := hge1 hsz1
                have hqe_pn : q_e.toNat < part_n := Nat.lt_of_le_of_lt hqe hend_lt
                have hq_bd : q_e.toNat < part'.length :=
                  hc'.part_len ▸ Nat.lt_of_lt_of_le hqe_pn hpn_le
                have hq1_eq : (q_e + 1).toNat = q_e.toNat + 1 := cls_bv32_add1 hqe_pn hpn_le hmv
                have hp_dst' := sweepPartU32Ok_prefix_eq hp_dst hpre'
                have hcl := classes_compact_close_seg hp0 hp_dst' hdst_ge hend_lt hqe hsz2
                  hc'.part_len htp_e hval hns horig hnd
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m3 pk hpk _ hm3
                    rw [hpk] at hm3
                    exact ⟨scr', part'.set q_e.toNat 0xFFFFFFFF#32, { hc' with part_len := hcl.1 },
                      hq1_eq ▸ hcl.2.2.2.2.1, Or.inr (hq1_eq ▸ hcl.2.2.1),
                      by rw [hq1_eq]; exact hcl.2.1, hcl.2.2.2.1, hq1_eq ▸ hcl.2.2.2.2.2,
                      by fperm hm3⟩
            · ftactic =>
                have hp_dst' := sweepPartU32Ok_prefix_eq hp_dst hpre'
                have h_or : ∀ i < dst, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                    ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                      part'[i]?.getD 0#32 = part0[k]?.getD 0#32 := fun i hi hni => by
                  rw [hpre' i hi] at hni ⊢; obtain ⟨k, hk1, hk2, hk3⟩ := horig0 i hi hni
                  exact ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hk1 hsrc_le), hk2, hk3⟩
                exact ⟨scr', part', hc', hdst32 ▸ hp_dst', hdst32 ▸ hdst_ge,
                  hdst32 ▸ Nat.le_succ_of_le (Nat.le_trans hdst_le hsrc_le), htp',
                  hdst32 ▸ h_or, hm2⟩
      · intro Jend hJend
        exact classes_compact_inner_wp hFlip hscr_ge hcap_lt hmv hp0 hc0 hp_dst hdst_le hsrc_le
          hend_lt hdst32 hsrc32 hend32 rfl htail0 hne_seg horig0 hm Jend
          fun sz q p scr' part' m' hc' htp' hpre' hge1 hm' =>
            hJend (sz, q, p, ()) m' ⟨scr', part', hc', htp', hpre', hge1, hm'⟩

private theorem classes_compact_outer_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret : Cont [i32, i32, i32]) (J_after : Cont [i32])
    (hJ_ret : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_ret (dst, neq, steps1, ()) m')
    (hJ_after : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (dst.toNat = 0 ∨ 2 < dst.toNat) →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs'.scratch_buf).ticks.toNat < tlim.toNat →
      h.fuel ≠ 0#64 →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (dst, ()) m') :
    wp Γ Q X (swClsCompactOuterSub hp tlim k h.sim_sig (J_ret, ()) part_n neq steps1
      (J_after, ())) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L vs.scratch_buf
  let part0 := swpUnpackU64List vs.sim_sig
  let R_rem := Ws.Rest (arrSetLens h sweepClassesArrs sweepClassesArrs_nodup).toStateLens vs
    [.scratch_buf, .sim_sig] ⋆ R
  have hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat := hu.cone.scr_ge
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hu.bounds.scratch_cap_lt
  have hmv : h.max_vars.toNat < 2 ^ 30 := cls_mv_lt30 hu.bounds.dense.max_vars_lt
  have hL : L.Valid := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hp0 : SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat part_n.toNat part0 :=
    sweepPartStackOk_to_u32 hu.part_ok
  have hp0_empty : SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat 0 part0 :=
    ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun hgt => absurd hgt (Nat.not_lt_zero _),
      fun hgt => absurd hgt (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hpart0_len : part0.length = 2 * h.max_vars.toNat := by
    dsimp only [part0]; rw [swpUnpackU64List_length, hsig_len]
  have hsig_fit : 8 * vs.sim_sig.length ≤ 2 ^ 64 := hsig_len ▸ cls_mv_8_le64 hmv
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm; focus_slice [.scratch_buf, .sim_sig] at hm
  try (rw [ArrVals.get_set_self] at hm)
  try (dsimp only [ArrVals.get, id] at hm)
  rw [array64_eq_array, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig hsig_fit] at hm
  rw [swClsCompactOuter_decomp]
  let Inv (st : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32)) (m' : Mem 64) :
      Prop :=
    let (dst, src, scr, part) := st
    ClassesCompactState F_cur h vs ks0.nv ks0.max_v neq scr part ∧
    SweepPartU32Ok ks0.nv.toNat h.max_vars.toNat dst.toNat part ∧
    (dst.toNat = 0 ∨ 2 < dst.toNat) ∧ dst.toNat ≤ src.toNat ∧ src.toNat ≤ part_n.toNat ∧
    (∀ i, src.toNat ≤ i → part[i]? = part0[i]?) ∧
    (∀ i < dst.toNat, part[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
      ∃ k < src.toNat, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
        part[i]?.getD 0#32 = part0[k]?.getD 0#32) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.sim_sig part ⋆ R_rem) m'
  refine wp_while_record_mem (proj := fun st => (st.1, st.2.1, ()))
    (μ := fun st => part_n.toNat - st.2.1.toNat) (Inv := Inv) ?_ ?_
  · intro Jo hJo
    sym =>
      fsteps_nogrp
      ftactic =>
        have hc_in : ClassesCompactState F_cur h vs ks0.nv ks0.max_v neq vs.scratch_buf part0 :=
          { scr_len := hscr_len, scr_inv := hu.cone.inv, nv_eq := rfl, mv_eq := rfl,
            neq_eq := hu.neq_eq, scr_pre := fun _ _ => rfl, hwm := hu.hwm, part_len := hpart0_len }
        exact hJo (0#32, 0#32, vs.scratch_buf, part0) m
          ⟨hc_in, hp0_empty, Or.inl rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl,
            fun _ hi => absurd hi (Nat.not_lt_zero _),
            by fperm [R_rem] hm⟩
  · rintro Jo ⟨dst, src, scr, part⟩ m' ⟨hc_cur, hp_dst, hdst_ge, hds, hsp, htp, horig, hm'⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsrc_lt : src.toNat < part_n.toNat := ‹src.toNat < part_n.toNat›
          let R0 := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R_rem
          have hm_end : (array (t := i32) h.sim_sig part ⋆ R0) m' := by
            fperm [R0] hm'
          refine classes_compact_end_wp (part_ptr := h.sim_sig) (R_rem := R0)
            hp0 hmv hc_cur.part_len hsrc_lt rfl htp hm_end
            (fun end_src => swClsCompactSegSub hp h.sim_sig (Jo, ()) dst src end_src)
            fun end_src hs_es he_pn _ hne_seg => ?_
          refine classes_compact_seg_wp hFlip hscr_ge hcap_lt hmv hp0 hc_cur hp_dst hdst_ge hds
            hs_es he_pn rfl rfl rfl htp hne_seg horig hm' Jo ?_
          intro dst' src' scr' part' m2 hc' hp_dst' hdst' hds' hse' htp' horig' hm2
          exact ih (dst', src', scr', part') m2
            (by dsimp only; rw [hse']; exact cls_sub_lt_sub (Nat.lt_succ_of_le hs_es) he_pn)
            ⟨hc', hp_dst', hdst', hds', hse' ▸ he_pn, hse' ▸ htp', hse' ▸ horig', hm2⟩
      · ftactic =>
          have hpeq : part.length % 2 = 0 := hc_cur.part_len ▸ Nat.mul_mod_right 2 _
          have hp_fit : 4 * part.length ≤ 2 ^ 64 := hc_cur.part_len ▸ cls_mv_4_2_le64 hmv
          have hsig'_len : (swpPackU32List part).length = h.max_vars.toNat := by
            rw [swpPackU32List_length, hc_cur.part_len, Nat.mul_div_right _ Nat.zero_lt_two]
          have hm_pack : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs
              ((vs.set .scratch_buf scr).set .sim_sig (swpPackU32List part)) ⋆ R) m' := by
            have hm_p' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr ⋆
                array64 h.sim_sig (swpPackU32List part) ⋆ R_rem)) m' := by
              rw [array64_eq_array, swp_array_i64_pack_eq_i32 h.sim_sig part hpeq hp_fit]
              dsimp only [R_rem] at hm' ⊢; framecalc
            dsimp only [R_rem] at hm_p'
            (try (fold_pk at hm_p'); try (fold_pk at hm_p'); try (fold_pk at hm_p')
             try (fold_pk at hm_p'); try (fold_pk at hm_p')
             unfocus_slice at hm_p'
             try (rw [wsAt_eq_arrSet] at hm_p')
             try (dsimp only [SetLens.set, arrSetLens, id] at hm_p')); framecalc
          have hscr_u := classesInv_scr_only_upd hu hc_cur.scr_len hc_cur.scr_pre hc_cur.scr_inv
            hc_cur.nv_eq hc_cur.mv_eq hc_cur.neq_eq hc_cur.hwm
          have hu' := classesInv_set_sig hscr_u hsig'_len (by
            change SweepPartStackOk (kittenStateOfScratch L scr).nv.toNat h.max_vars.toNat
              dst.toNat (swpPackU32List part)
            rw [hc_cur.nv_eq]; exact sweepPartStackOk_of_u32 hpeq hp_dst)
          obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat (vs := vs.set .scratch_buf scr)
            hscr_ge hcap_lt hc_cur.scr_len hpt
          have h11 : L.k6Base + 11 < scr.length := cls_kb_lt 11 hkb25 rfl
          have htk_eq := (classes_ks_hdr_words hL (hc_cur.scr_len.trans hL_scr.symm)).1
          have htk_val : scr[L.k6Base + 11]'h11 = (kittenStateOfScratch L scr).ticks :=
            Option.some.inj (by rwa [List.getElem?_eq_getElem h11] at htk_eq)
          fbox_ctx hb_pack := [hm_pack]
          rw [hk_eq]
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_ret dst _ m' hu' hb_pack.elim
            · ftactic => exact hJ_ret dst _ m' hu' hb_pack.elim
            · ftactic =>
                dsimp only [L] at htk_val; simp only [htk_val] at *
                have hfl_ne : h.fuel ≠ 0#64 := fun h0 => ‹¬ h.fuel = 0› h0
                exact hJ_after dst _ m' hu' hdst_ge
                  (by dsimp only [ArrVals.set]; assumption) hfl_ne hb_pack.elim

private theorem classes_compact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (htlim : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).ticks.toNat < tlim.toNat)
    (hfl : h.fuel ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret : Cont [i32, i32, i32]) (J_after : Cont [i32])
    (hJ_ret : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_ret (dst, neq, steps1, ()) m')
    (hJ_after : ∀ (dst : BitVec 32) vs' m', ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' dst neq →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
        vs'.scratch_buf).ticks.toNat < tlim.toNat →
      h.fuel ≠ 0#64 →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (dst, ()) m') :
    wp Γ Q X (swClsCompactSub hp tlim k h.sim_sig (J_ret, ()) part_n neq steps1
      (J_after, ())) m := by
  rw [swClsCompact_decomp]
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  obtain ⟨hkb25, hk_eq, _⟩ :=
    classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hpt
  have h18 := cls_kb_lt 18 hkb25 rfl; c0_hfast_nogrp_nobound
  refine wp_ld32_scr (hk_eq ▸ cls_ptr_off h.scratch_buf _ 18) hm h18
    (cls_scr_lt61 h18 hscr_len hu.bounds.scratch_cap_lt) ?_; c0_hfast_nogrp_nobound
  · exact classes_compact_outer_wp hFlip hu hpt hm J_ret J_after hJ_ret
      fun dst vs' m' hu' _ htk' hfl' hm' => hJ_after dst vs' m' hu' htk' hfl' hm'
  · exact hJ_after part_n vs m hu htlim hfl hm

/-! ## 3. Solver Dispatch, Partition Popping, & Post-Compaction Step -/

private theorem classes_rem_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J : Cont [i64]) (hJ : ∀ (rem : BitVec 64), J (rem, ()) m) :
    wp Γ Q X (swClsRemSub tlim k (J, ())) m := by
  unfold swClsRemSub
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  obtain ⟨hkb25, hk_eq, _⟩ :=
    classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hpt
  have h11 := cls_kb_lt 11 hkb25 rfl
  have haddr11 : (k + 11#64 * 4, ()).fst =
      h.scratch_buf + BitVec.ofNat 64 (4 * ((kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 11)) :=
    by dsimp only; rw [hk_eq]; exact cls_ptr_off h.scratch_buf _ 11
  c0_hfast_nogrp_nobound
  refine wp_ld32_scr haddr11 hm h11 (cls_scr_lt61 h11 hscr_len hu.bounds.scratch_cap_lt) ?_
  c0_hfast_nogrp_nobound
  · refine wp_ld32_scr haddr11 hm h11 (cls_scr_lt61 h11 hscr_len hu.bounds.scratch_cap_lt) ?_
    c0_hfast_nogrp_nobound; exact hJ _
  · exact hJ _

private theorem classes_filterCore_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp k assump k_ext : BitVec 64}
    {nv part_n neq c_off c_cnt : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Jdone : Cont []}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hbd : c_off.toNat + c_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (halen : 0 < c_cnt.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).alen.toNat ≤
        c_off.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (hDone : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') part_n neq →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap →
      sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
        sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs (vs.set .scratch_buf scr') ⋆ R) m' →
      Jdone () m') :
    wp Γ Q X (swFilterCoreSub hp k k_ext c_cnt c_off (Jdone, ())) m := by
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  obtain ⟨_, _, hk_eq, _, hkext_eq⟩ := classes_assump_bounds
    hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hu.fr.hdr.cfg hu.mv_eq hpt
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm; focus_slice [.scratch_buf, .values] at hm
  try (rw [ArrVals.get_set_self] at hm)
  try (dsimp only [ArrVals.get, id] at hm)
  have hflt := sweep_filter_core_wp (Γ := Γ) (Q := Q) (X := X) (hp := hp) (m := m)
    (c_off := c_off) (c_cnt := c_cnt) (Jdone := (Jdone, ()))
    hu.cone.scr_ge hu.bounds.scratch_cap_lt hu.bounds.dense.max_vars_lt
    hu.bounds.dense.cur_vars_le hscr_len hval_len hu.cone.inv hu.cone.kext_lt hbd halen
    (by framecalc)
    (fun scrF mF hlenF hpreF hinvF hnvF hmvF hacF hneqF htlF hmF => by
      (try (fold_pk at hmF); try (fold_pk at hmF); try (fold_pk at hmF)
       try (fold_pk at hmF); try (fold_pk at hmF)
       unfocus_slice at hmF
       try (rw [wsAt_eq_arrSet] at hmF)
       try (dsimp only [SetLens.set, arrSetLens, id] at hmF))
      exact hDone scrF mF
        (classesInv_scr_only_upd hu hlenF hpreF hinvF hnvF hmvF (hneqF.trans hu.neq_eq)
          (sweepHwmOk_of_tailEq hu.hwm rfl htlF hnvF))
        hacF (classes_kext_eq_of_pre hpreF) (by framecalc))
  have hk_p : (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf =
      h.scratch_buf + BitVec.ofNat 64 (4 * (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) := rfl
  have heq_e : swFilterCoreSub hp
      ((kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 +
        (kittenLayoutOfCap h.scratch_cap.toNat).maxV))) c_cnt c_off (Jdone, ()) =
      swFilterCoreSub hp k k_ext c_cnt c_off (Jdone, ()) := by
    have h1 := hk_p.trans hk_eq.symm; have h2 := hkext_eq.symm
    rw [h1, h2]
  exact heq_e ▸ hflt

private theorem classes_solve2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {rem2 : BitVec 64} {nv part_n neq steps1 third lit other c0_off c0_cnt : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hc0 : c0_off.toNat + c0_cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hc0_ent : let ws := sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf;
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [2 * (ws[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
         2 * (ws[other.toNat / 2]?.getD 0#32).toNat + (other.toNat ^^^ 1) % 2]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_after : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsSolve2BranchSub hp nv k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      (J_ret, ()) (J_lp, ()) neq steps1 part_n lit other third (J_after, ())
      c0_cnt c0_off rem2) m := by
  unfold swClsSolve2BranchSub; let L := kittenLayoutOfCap h.scratch_cap.toNat
  let Ek := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
  have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hlt2 := classes_part_m3_m2_lt hp_u32 hpart3
  have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat := hlit ▸ hlt2.1
  have hoth_lt : other.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat := hoth ▸ hlt2.2
  have hoth1_lt : (other ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
    classes_xor1_lt hoth_lt
  obtain ⟨hkb25, hla1, hk_eq, hass_eq, hkext_eq⟩ := classes_assump_bounds
    hscr_ge hcap_lt hscr_len hu.fr.hdr.cfg hu.mv_eq hpt
  obtain ⟨hlen3, hpre3, hass3, hu3⟩ := classes_prep_solve2_inv hu hlit_lt hoth1_lt
  let scr3 := ((vs.scratch_buf.set (L.k6Base + 15) 2#32).set (L.k6Base + Ek.oAssump) lit).set
    (L.k6Base + (Ek.oAssump + 1)) (other ^^^ 1#32)
  have hl15 : L.k6Base + 15 < vs.scratch_buf.length := cls_kb_lt 15 hkb25 rfl
  have hla0 : L.k6Base + Ek.oAssump < vs.scratch_buf.length := Nat.lt_of_succ_lt hla1
  c0_hfast_nogrp_nobound
  refine wp_st32_scr (by dsimp only; rw [hk_eq]; exact cls_ptr_off h.scratch_buf L.k6Base 15)
    (cls_set_scr_self vs ▸ hm) hl15 (cls_scr_lt61 hl15 hscr_len hcap_lt) fun _ hm_s1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_scr (by dsimp only; rw [show (0#64 : BitVec 64) * 4 = 0#64 from rfl,
      BitVec.add_zero, hass_eq]) hm_s1 (by rw [List.length_set]; exact hla0)
    (cls_scr_lt61 hla0 hscr_len hcap_lt) fun _ hm_s2 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_scr (by dsimp only; rw [hass_eq]; exact cls_ptr_off h.scratch_buf _ 1) hm_s2
    (by rw [List.length_set, List.length_set]; exact hla1)
    (cls_scr_lt61 hla1 hscr_len hcap_lt) fun _ hm_s3 => ?_; c0_hfast_nogrp_nobound
  rw [Nat.add_assoc L.k6Base Ek.oAssump 1] at hm_s3
  refine classes_solve_wp (R := R) E.hSolve hu3 hass3 hm_s3 _ ?_
  intro d2 fuel2 gu2 scr2_out m2 hu2 hd2 hkext2 hunsat2 hm2
  have hvs2_simp : ((vs.set .scratch_buf scr3).set .glue_used gu2).set .scratch_buf scr2_out =
      (vs.set .glue_used gu2).set .scratch_buf scr2_out := by cases vs; rfl
  rw [hvs2_simp] at hu2 hm2; let h2 := h.set_fuel fuel2
  let vs2 := (vs.set .glue_used gu2).set .scratch_buf scr2_out
  have hpt2 := classesPtrs_congr (h' := h2) hpt rfl
  rcases hd2 with rfl | rfl | rfl
  · c0_hsteps_nogrp_nobound; exact hJ_ret h2 vs2 part_n neq m2 hu2 hpt2 hm2
  · c0_hsteps_nogrp_nobound
    refine classes_refine_wp E.hRefine hu2 hm2 _ fun pn_r vs_r m_r hu_r hm_r => ?_
    c0_hfast_nogrp_nobound; exact hJ_lp h2 vs_r pn_r neq m_r hu_r hpt2 hm_r
  · c0_hsteps_nogrp_nobound
    have hc0_2 : c0_off.toNat + c0_cnt.toNat ≤ (kittenStateOfScratch
        (kittenLayoutOfCap h2.scratch_cap.toNat) vs2.scratch_buf).acap.toNat := by
      have hac := classes_acap_eq_of_mv hu2.cone.inv hu.cone.inv (hu2.mv_eq.trans hu.mv_eq.symm)
      change (kittenStateOfScratch L scr2_out).acap =
        (kittenStateOfScratch L vs.scratch_buf).acap at hac
      rw [show vs2.scratch_buf = scr2_out from ArrVals.get_set_self _ .scratch_buf scr2_out,
        show h2.scratch_cap = h.scratch_cap from rfl, hac]
      exact hc0
    refine classes_saveCore_wp E.hSaveCore hu2
      (Nat.le_trans (Nat.le_add_right _ _) hc0_2) hm2 _ ?_
    intro c1_cnt scr_sc0 m_sc0 hu_sc0 hc1_le hacap_sc0 hkext_sc0 halen_sc0 hm_sc0
    have hvs_sc0_simp : vs2.set .scratch_buf scr_sc0 =
        (vs.set .glue_used gu2).set .scratch_buf scr_sc0 := by cases vs; rfl
    rw [hvs_sc0_simp] at hu_sc0 hm_sc0; c0_hfast_nogrp_nobound
    have hc1_off_nat : (c0_off - c1_cnt).toNat = c0_off.toNat - c1_cnt.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc1_le)
    have hc1_bd0 : (c0_off - c1_cnt).toNat + c1_cnt.toNat ≤
        (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
          ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf).acap.toNat := by
      rw [show ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf = scr_sc0 by
          simp only [arrset_simp], hacap_sc0, hc1_off_nat]
      exact Nat.le_trans (cls_sub_add_le_add hc1_le) hc0_2
    refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
      (fun scr_sc m_sc =>
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h2
          ((vs.set .glue_used gu2).set .scratch_buf scr_sc) part_n neq ∧
        (kittenStateOfScratch L scr_sc).acap = (kittenStateOfScratch L scr2_out).acap ∧
        sweepKExt L scr_sc = sweepKExt L scr2_out ∧
        (Eq (h2.At hp) ⋆ ArrSet h2 sweepClassesArrs
          ((vs.set .glue_used gu2).set .scratch_buf scr_sc) ⋆ R) m_sc) ?_
      (fun Jflt hJflt =>
        classes_filterCore_wp (Jdone := Jflt) hu_sc0 hpt2 hc1_bd0
          (fun hpos => by
            rw [show ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf =
                scr_sc0 by simp only [arrset_simp], hc1_off_nat]
            exact halen_sc0 hpos)
          hm_sc0 fun scrF mF huF hacF hkxF hmF => by
            have hvsF : ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).set
                .scratch_buf scrF = (vs.set .glue_used gu2).set .scratch_buf scrF := by
              cases vs; rfl
            rw [hvsF] at huF hmF
            exact hJflt scrF mF ⟨huF, hacF.trans hacap_sc0, hkxF.trans hkext_sc0, hmF⟩)
    rintro _ scr_sc m_sc ⟨hu_sc, hacap_sc, hkext_sc, hm_sc⟩
    rw [Blocks.get_here]; let vs_sc := (vs.set .glue_used gu2).set .scratch_buf scr_sc
    have hpt_sc := classesPtrs_congr (h' := h2) hpt rfl
    have hc0_sc : c0_off.toNat + c0_cnt.toNat ≤
        (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
          vs_sc.scratch_buf).acap.toNat := by
      rw [show vs_sc.scratch_buf = scr_sc by dsimp only [vs_sc]; simp only [arrset_simp],
        show h2.scratch_cap = h.scratch_cap from rfl,
        show (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr_sc).acap =
          (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr2_out).acap
          from hacap_sc]
      exact hc0_2
    have hkext_all : sweepKExt L scr_sc = sweepKExt L vs.scratch_buf :=
      (show sweepKExt L scr_sc = sweepKExt L scr2_out from hkext_sc).trans
        ((show sweepKExt L scr2_out = sweepKExt L scr3 from hkext2).trans
          (classes_kext_eq_of_pre hpre3))
    have hnv_sc_eq : (kittenStateOfScratch L scr_sc).nv =
        (kittenStateOfScratch L vs.scratch_buf).nv :=
      (show (kittenStateOfScratch L scr_sc).nv =
        (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat)
          vs₀.scratch_buf).nv from hu_sc.nv_eq).trans hu.nv_eq.symm
    have hlit_sc : lit.toNat < 2 * (kittenStateOfScratch
        (kittenLayoutOfCap h2.scratch_cap.toNat) vs_sc.scratch_buf).nv.toNat := by
      change lit.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat; rwa [hnv_sc_eq]
    have hoth_sc : other.toNat < 2 * (kittenStateOfScratch
        (kittenLayoutOfCap h2.scratch_cap.toNat) vs_sc.scratch_buf).nv.toNat := by
      change other.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat; rwa [hnv_sc_eq]
    have hks := sweep_ks_nv_le_kmv hu.cone
    have hnv_le_L : (kittenStateOfScratch L vs.scratch_buf).nv.toNat ≤ L.maxV :=
      Nat.le_trans hks.1 hks.2.1
    have hl_maxv : lit.toNat / 2 < L.maxV :=
      Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (Nat.mul_comm 2 _ ▸ hlit_lt)) hnv_le_L
    have ho_maxv : other.toNat / 2 < L.maxV :=
      Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (Nat.mul_comm 2 _ ▸ hoth_lt)) hnv_le_L
    have hscr_len_sc : vs_sc.scratch_buf.length = h.scratch_cap.toNat :=
      hu_sc.lens .scratch_buf (by decide)
    have hle_sc : 1280 + 2 * L.maxV ≤ vs_sc.scratch_buf.length :=
      Nat.le_trans (Nat.le_add_right _ 32)
        (classes_k6_scr_le h vs_sc.scratch_buf.length
          (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat
          hu.cone.scr_ge hcap_lt hscr_len_sc).1
    have hvs_eq : vs_sc.scratch_buf = scr_sc := by dsimp only [vs_sc]; simp only [arrset_simp]
    have hl_bd : 1280 + L.maxV + lit.toNat / 2 < vs_sc.scratch_buf.length :=
      cls_k6_sub_add_lt hl_maxv hle_sc
    have ho_bd : 1280 + L.maxV + other.toNat / 2 < vs_sc.scratch_buf.length :=
      cls_k6_sub_add_lt ho_maxv hle_sc
    let gv_l := vs_sc.scratch_buf[1280 + L.maxV + lit.toNat / 2]'hl_bd
    let gv_o := vs_sc.scratch_buf[1280 + L.maxV + other.toNat / 2]'ho_bd
    have hgvl_getD : vs_sc.scratch_buf[1280 + L.maxV + lit.toNat / 2]?.getD 0#32 = gv_l := by
      simp only [gv_l, List.getElem?_eq_getElem hl_bd, Option.getD_some]
    have hgvo_getD : vs_sc.scratch_buf[1280 + L.maxV + other.toNat / 2]?.getD 0#32 = gv_o := by
      simp only [gv_o, List.getElem?_eq_getElem ho_bd, Option.getD_some]
    have hl_ks : lit.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
      Nat.div_lt_of_lt_mul hlit_sc
    have ho_ks : other.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
      Nat.div_lt_of_lt_mul hoth_sc
    have hgvl_cv : gv_l.toNat < h.cur_vars.toNat := hgvl_getD ▸ hu_sc.cone.kext_lt _ hl_ks
    have hgvo_cv : gv_o.toNat < h.cur_vars.toNat := hgvo_getD ▸ hu_sc.cone.kext_lt _ ho_ks
    have hcv_max := hu.bounds.dense.cur_vars_le; have hmv_dim := hu.bounds.dense.max_vars_lt
    have hgvl_30 : gv_l.toNat < 2 ^ 30 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hgvl_cv hcv_max) (cls_mv_lt30 hmv_dim)
    have hgvo_30 : gv_o.toNat < 2 ^ 30 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hgvo_cv hcv_max) (cls_mv_lt30 hmv_dim)
    have hgl_eq := classes_gl_eq gv_l lit hgvl_30; have hgo_eq := classes_gl_eq gv_o other hgvo_30
    let gl := (gv_l <<< 1#32) ||| (lit &&& 1#32)
    let go := (gv_o <<< 1#32) ||| (other &&& 1#32)
    have hgl_bds := cls_gl_lt hgvl_cv hcv_max hmv_dim (l := lit.toNat)
    have hgo_bds := cls_gl_lt hgvo_cv hcv_max hmv_dim (l := other.toNat)
    have hgl_n : gl.toNat = 2 * gv_l.toNat + lit.toNat % 2 := by
      dsimp only [gl]; rw [hgl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl_bds.1]
    have hgo_n : go.toNat = 2 * gv_o.toNat + other.toNat % 2 := by
      dsimp only [go]; rw [hgo_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgo_bds.1]
    have hgl_lt : gl.toNat < 2 * h2.cur_vars.toNat := hgl_n ▸ hgl_bds.2
    have hgo_lt : go.toNat < 2 * h2.cur_vars.toNat := hgo_n ▸ hgo_bds.2
    have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by dsimp only [vs_sc]; simp only [arrset_simp]
    have hks_sc := sweep_ks_nv_le_kmv hu_sc.cone
    have hnv_le_mv : (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat ≤ L.maxV :=
      Nat.le_trans hks_sc.1 hks_sc.2.1
    have hbd_ne : 1280 + L.maxV + (kittenStateOfScratch
        (kittenLayoutOfCap h2.scratch_cap.toNat) vs_sc.scratch_buf).nv.toNat ≤
        vs_sc.scratch_buf.length := by
      have h2m : 1280 + L.maxV + L.maxV ≤ vs_sc.scratch_buf.length := by
        rw [Nat.add_assoc, ← Nat.two_mul]; exact hle_sc
      exact Nat.le_trans (Nat.add_le_add_left hnv_le_mv _) h2m
    have hvne := classes_var_ne_exact (L := L) (scr := vs_sc.scratch_buf)
      (hsig_sc ▸ sweepPartStackOk_to_u32 hu_sc.part_ok) hpart3 hbd_ne
      (fun a ha b hb hne => hu_sc.cone.kext_nodup a ha b hb hne)
      (fun ki hki => Nat.lt_trans (Nat.lt_of_lt_of_le (hu_sc.cone.kext_lt ki hki)
        hcv_max) (cls_mv_lt30 hmv_dim))
    have hdiv : gl.toNat / 2 ≠ go.toNat / 2 := by
      have hd := hvne.2.2.2.2.2.1; rw [← hlit, ← hoth] at hd
      change (BitVec.ofNat 32 (2 * (vs_sc.scratch_buf[1280 + L.maxV +
        lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2)).toNat / 2 ≠
        (BitVec.ofNat 32 (2 * (vs_sc.scratch_buf[1280 + L.maxV +
          other.toNat / 2]?.getD 0#32).toNat + other.toNat % 2)).toNat / 2 at hd
      rwa [hgvl_getD, hgvo_getD, ← hgl_eq, ← hgo_eq] at hd
    have hgvl_pre : (sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD 0#32 = gv_l := by
      rw [← hkext_all, classes_sweepKExt_get hl_maxv]; exact hvs_eq ▸ hgvl_getD
    have hgvo_pre : (sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD 0#32 = gv_o := by
      rw [← hkext_all, classes_sweepKExt_get ho_maxv]; exact hvs_eq ▸ hgvo_getD
    have hent1 : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [gl.toNat, (go ^^^ 1#32).toNat]) := by
      have h1 := hc0_ent
      change (cnfOfClauses F_cur).EntailsClause (cnfClause
        [2 * ((sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
         2 * ((sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD 0#32).toNat +
           (other.toNat ^^^ 1) % 2]) at h1
      rw [hgvl_pre, hgvo_pre, classes_go_xor1_eq gv_o other hgvo_30, ← hgo_eq] at h1
      rwa [← hgl_n] at h1
    have hent2 : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(gl ^^^ 1#32).toNat, go.toNat]) := by
      have h2c := (coneModelSet_unsat_bin (hunsat2 rfl)).2
      have hkext_3 : sweepKExt L scr3 = sweepKExt L vs.scratch_buf :=
        classes_kext_eq_of_pre hpre3
      have ho_div2 : ((other ^^^ 1#32).toNat ^^^ 1) / 2 = other.toNat / 2 := by
        rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hox1 : ((other ^^^ 1#32).toNat ^^^ 1) % 2 = other.toNat % 2 := by
        rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      change (cnfOfClauses F_cur).EntailsClause (cnfClause
        [2 * ((sweepKExt L scr3)[(lit.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
           (lit.toNat ^^^ 1) % 2,
         2 * ((sweepKExt L scr3)[((other ^^^ 1#32).toNat ^^^ 1) / 2]?.getD
           0#32).toNat + ((other ^^^ 1#32).toNat ^^^ 1) % 2]) at h2c
      rw [hkext_3, cls_xor1_div2, ho_div2, hgvl_pre, hgvo_pre, hox1, ← hgo_n,
        classes_go_xor1_eq gv_l lit hgvl_30, ← hgl_eq] at h2c
      exact h2c
    c0_hfast_nogrp_nobound
    refine wp_ld32_scr (hkext_eq ▸ cls_ptr_u32 h2.scratch_buf (1280 + L.maxV) (lit >>> (1 : Nat))
      (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one])) hm_sc hl_bd
      (cls_scr_lt61 hl_bd hscr_len_sc hcap_lt) ?_; c0_hfast_nogrp_nobound
    refine wp_ld32_scr (hkext_eq ▸ cls_ptr_u32 h2.scratch_buf (1280 + L.maxV) (other >>> (1 : Nat))
      (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one])) hm_sc ho_bd
      (cls_scr_lt61 ho_bd hscr_len_sc hcap_lt) ?_; c0_hfast_nogrp_nobound
    have hbp := classes_applyBinPair_wp (steps1 := steps1) (lit := lit)
      (other := other) (third := third) (c1_off := c0_off - c1_cnt) (c1_cnt := c1_cnt)
      E hu_sc hpt_sc hpart3
      (hsig_sc.symm ▸ hlit) (hsig_sc.symm ▸ hoth) (hsig_sc.symm ▸ hthird)
      hgl_lt hgo_lt hdiv hc0_sc
      (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc1_le)]
          exact Nat.le_trans (cls_sub_add_le_add hc1_le) hc0_sc)
      hent1 hent2 hm_sc J_after hJ_after
    dsimp only [gl, go, gv_l, gv_o, h2] at hbp ⊢; exact hbp

private theorem classes_solveBlock_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_after : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_after : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq', ()) m') :
    wp Γ Q X (swClsSolveBlockSub hp nv tlim k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      (J_ret, ()) (J_lp, ()) neq steps1 part_n lit other third (J_after, ())) m := by
  rw [swClsSolveBlock_decomp]
  refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
  · intro _ ⟨rem1, _⟩ m1 hm1
    have hm_1 : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m1 := hm1 ▸ hm
    rw [Blocks.get_here]; let L := kittenLayoutOfCap h.scratch_cap.toNat
    let Ek := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    have hscr_ge := hu.cone.scr_ge; have hcap_lt := hu.bounds.scratch_cap_lt
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
    have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
    have hlt2 := classes_part_m3_m2_lt hp_u32 hpart3
    have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat := hlit ▸ hlt2.1
    have hlit1_lt : (lit ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
      classes_xor1_lt hlit_lt
    have hoth_lt : other.toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
      hoth ▸ hlt2.2
    obtain ⟨hkb25, hla1, hk_eq, hass_eq, _⟩ := classes_assump_bounds
      hscr_ge hcap_lt hscr_len hu.fr.hdr.cfg hu.mv_eq hpt
    obtain ⟨hlen3, hpre3, hass3, hu3⟩ := classes_prep_solve2_inv hu hlit1_lt hoth_lt
    let scr3 := ((vs.scratch_buf.set (L.k6Base + 15) 2#32).set
      (L.k6Base + Ek.oAssump) (lit ^^^ 1#32)).set (L.k6Base + (Ek.oAssump + 1)) other
    have hl15 : L.k6Base + 15 < vs.scratch_buf.length := cls_kb_lt 15 hkb25 rfl
    have hla0 : L.k6Base + Ek.oAssump < vs.scratch_buf.length := Nat.lt_of_succ_lt hla1
    c0_hfast_nogrp_nobound
    refine wp_st32_scr (by dsimp only; rw [hk_eq]; exact cls_ptr_off h.scratch_buf L.k6Base 15)
      (cls_set_scr_self vs ▸ hm_1) hl15 (cls_scr_lt61 hl15 hscr_len hcap_lt) fun _ hm_s1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32_scr (by dsimp only; rw [show (0#64 : BitVec 64) * 4 = 0#64 from rfl,
        BitVec.add_zero, hass_eq]) hm_s1 (by rw [List.length_set]; exact hla0)
      (cls_scr_lt61 hla0 hscr_len hcap_lt) fun _ hm_s2 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_scr (by dsimp only; rw [hass_eq]; exact cls_ptr_off h.scratch_buf _ 1) hm_s2
      (by rw [List.length_set, List.length_set]; exact hla1)
      (cls_scr_lt61 hla1 hscr_len hcap_lt) fun _ hm_s3 => ?_; c0_hfast_nogrp_nobound
    rw [Nat.add_assoc L.k6Base Ek.oAssump 1] at hm_s3
    refine classes_solve_wp (R := R) E.hSolve hu3 hass3 hm_s3 _
      fun d1 fuel1 gu1 scr1_out m1_s hu1 hd1 hkext1 hunsat1 hm1_s => ?_
    have hvs1_simp : ((vs.set .scratch_buf scr3).set .glue_used gu1).set .scratch_buf scr1_out =
        (vs.set .glue_used gu1).set .scratch_buf scr1_out := by cases vs; rfl
    rw [hvs1_simp] at hu1 hm1_s; let h1 := h.set_fuel fuel1
    let vs1 := (vs.set .glue_used gu1).set .scratch_buf scr1_out
    have hpt1 := classesPtrs_congr (h' := h1) hpt rfl
    rcases hd1 with rfl | rfl | rfl
    · c0_hsteps_nogrp_nobound; exact hJ_ret h1 vs1 part_n neq m1_s hu1 hpt1 hm1_s
    · c0_hsteps_nogrp_nobound
      refine classes_refine_wp E.hRefine hu1 hm1_s _ fun pn_r vs_r m_r hu_r hm_r => ?_
      c0_hfast_nogrp_nobound; exact hJ_lp h1 vs_r pn_r neq m_r hu_r hpt1 hm_r
    · have hscr1_len : vs1.scratch_buf.length = h.scratch_cap.toNat :=
        hu1.lens .scratch_buf (by decide)
      have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
      have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
      have hw1 := classes_ks_hdr_words hL (hscr1_len.trans hL_scr.symm)
      have hkb25' : L.k6Base + 25 ≤ vs1.scratch_buf.length := hscr1_len.symm ▸ hscr_len ▸ hkb25
      have hl14 : L.k6Base + 14 < vs1.scratch_buf.length := cls_kb_lt 14 hkb25' rfl
      c0_hsteps_nogrp_nobound
      refine wp_ld32_scr (hk_eq ▸ cls_ptr_off h1.scratch_buf L.k6Base 14) hm1_s hl14
        (cls_scr_lt61 hl14 hscr1_len hcap_lt) ?_; c0_hfast_nogrp_nobound
      have h14_eq : vs1.scratch_buf[L.k6Base + 14]'hl14 = (kittenStateOfScratch L scr1_out).acap :=
        Option.some.inj (by have h0 := hw1.2.1; rwa [List.getElem?_eq_getElem hl14] at h0)
      refine classes_saveCore_wp E.hSaveCore hu1
        (by rw [h14_eq, show vs1.scratch_buf = scr1_out from rfl]; exact Nat.le_refl _)
        hm1_s _ fun c0_cnt scr_sc0 m_sc0 hu_sc0 hc0_le hacap_sc0 hkext_sc0 halen_sc0 hm_sc0 => ?_
      have hvs_sc0_simp : vs1.set .scratch_buf scr_sc0 =
          (vs.set .glue_used gu1).set .scratch_buf scr_sc0 := by cases vs; rfl
      rw [hvs_sc0_simp] at hu_sc0 hm_sc0; let c0_off := vs1.scratch_buf[L.k6Base + 14]'hl14 - c0_cnt
      have hc0_off_nat : c0_off.toNat =
          (vs1.scratch_buf[L.k6Base + 14]'hl14).toNat - c0_cnt.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc0_le)
      have hc0_bd0 : c0_off.toNat + c0_cnt.toNat ≤
          (kittenStateOfScratch (kittenLayoutOfCap h1.scratch_cap.toNat)
            ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).scratch_buf).acap.toNat := by
        rw [show ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).scratch_buf = scr_sc0 by
            simp only [arrset_simp], hacap_sc0, show h1.scratch_cap = h.scratch_cap from rfl,
          show vs1.scratch_buf = scr1_out from rfl, hc0_off_nat, h14_eq]
        rw [h14_eq] at hc0_le; exact Nat.le_of_eq (Nat.sub_add_cancel hc0_le)
      c0_hfast_nogrp_nobound
      refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
        (fun scr_sc m_sc =>
          ClassesStateInv F0 F_cur h₀ hp nv vs₀ h1
            ((vs.set .glue_used gu1).set .scratch_buf scr_sc) part_n neq ∧
          (kittenStateOfScratch L scr_sc).acap = (kittenStateOfScratch L scr1_out).acap ∧
          sweepKExt L scr_sc = sweepKExt L scr1_out ∧
          (Eq (h1.At hp) ⋆ ArrSet h1 sweepClassesArrs
            ((vs.set .glue_used gu1).set .scratch_buf scr_sc) ⋆ R) m_sc) ?_
        (fun Jflt hJflt =>
          classes_filterCore_wp (Jdone := Jflt) hu_sc0
            (classesPtrs_congr (h' := h1) hpt rfl) hc0_bd0
            (fun hpos => by
              rw [show ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).scratch_buf =
                  scr_sc0 by simp only [arrset_simp], hc0_off_nat]
              exact halen_sc0 hpos)
            hm_sc0 fun scrF mF huF hacF hkxF hmF => by
              have hvsF : ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).set
                  .scratch_buf scrF = (vs.set .glue_used gu1).set .scratch_buf scrF := by
                cases vs; rfl
              rw [hvsF] at huF hmF
              exact hJflt scrF mF ⟨huF, hacF.trans hacap_sc0, hkxF.trans hkext_sc0, hmF⟩)
      rintro _ scr_sc m_sc ⟨hu_sc, hacap_sc, hkext_sc, hm_sc⟩
      rw [Blocks.get_here]; let vs_sc := (vs.set .glue_used gu1).set .scratch_buf scr_sc
      have hpt_sc := classesPtrs_congr (h' := h1) hpt rfl
      have hsc_len : vs_sc.scratch_buf.length = h.scratch_cap.toNat :=
        hu_sc.lens .scratch_buf (by decide)
      have hl11_sc : L.k6Base + 11 < vs_sc.scratch_buf.length :=
        cls_kb_lt 11 (hsc_len.symm ▸ hscr_len ▸ hkb25) rfl
      c0_hfast_nogrp_nobound
      refine wp_ld32_scr (hk_eq ▸ cls_ptr_off h1.scratch_buf L.k6Base 11) hm_sc hl11_sc
        (cls_scr_lt61 hl11_sc hsc_len hcap_lt) ?_; c0_hfast_nogrp_nobound
      · exact hJ_lp h1 vs_sc part_n neq m_sc hu_sc hpt_sc hm_sc
      · refine wp_join_group (fun _ m2 => m2 = m_sc) ?_ ?_
        · intro _ ⟨rem2, _⟩ m2 hm2; rcases hm2 with rfl; rw [Blocks.get_here]
          have hc0_bd : c0_off.toNat + c0_cnt.toNat ≤
              (kittenStateOfScratch (kittenLayoutOfCap h1.scratch_cap.toNat)
                vs_sc.scratch_buf).acap.toNat := by
            rw [show vs_sc.scratch_buf = scr_sc from rfl,
              show h1.scratch_cap = h.scratch_cap from rfl,
              show (kittenStateOfScratch L scr_sc).acap =
                (kittenStateOfScratch L scr1_out).acap from hacap_sc, hc0_off_nat, h14_eq]
            rw [h14_eq] at hc0_le; exact Nat.le_of_eq (Nat.sub_add_cancel hc0_le)
          have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by
            dsimp only [vs_sc]; simp only [arrset_simp]
          let ws := sweepKExt (kittenLayoutOfCap h1.scratch_cap.toNat) vs_sc.scratch_buf
          have hc0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
              [2 * (ws[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
               2 * (ws[other.toNat / 2]?.getD 0#32).toNat + (other.toNat ^^^ 1) % 2]) := by
            have h2c := (coneModelSet_unsat_bin (hunsat1 rfl)).2
            have hkext_all : sweepKExt L scr_sc = sweepKExt L scr3 :=
              (show sweepKExt L scr_sc = sweepKExt L scr1_out from hkext_sc).trans hkext1
            have hlx_div : ((lit ^^^ 1#32).toNat ^^^ 1) / 2 = lit.toNat / 2 := by
              rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            have hlx_mod : ((lit ^^^ 1#32).toNat ^^^ 1) % 2 = lit.toNat % 2 := by
              rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            change (cnfOfClauses F_cur).EntailsClause (cnfClause
              [2 * ((sweepKExt L scr_sc)[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
               2 * ((sweepKExt L scr_sc)[other.toNat / 2]?.getD 0#32).toNat +
                 (other.toNat ^^^ 1) % 2])
            rw [hkext_all]
            change (cnfOfClauses F_cur).EntailsClause (cnfClause
              [2 * ((sweepKExt L scr3)[((lit ^^^ 1#32).toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                 ((lit ^^^ 1#32).toNat ^^^ 1) % 2,
               2 * ((sweepKExt L scr3)[(other.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                 (other.toNat ^^^ 1) % 2]) at h2c
            rwa [hlx_div, hlx_mod, cls_xor1_div2 other.toNat] at h2c
          exact classes_solve2_wp E hu_sc hpt_sc hpart3
            (hsig_sc.symm ▸ hlit) (hsig_sc.symm ▸ hoth) (hsig_sc.symm ▸ hthird)
            hc0_bd hc0_ent hm_sc J_ret J_lp J_after hJ_ret hJ_lp hJ_after
        · intro Jr2 hJr2
          have haddr11 : (k + 11#64 * 4, ()).fst =
              h1.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 11)) := by
            dsimp only; rw [hk_eq]; exact cls_ptr_off h1.scratch_buf L.k6Base 11
          c0_hfast_nogrp_nobound
          refine wp_ld32_scr haddr11 hm_sc hl11_sc (cls_scr_lt61 hl11_sc hsc_len hcap_lt) ?_
          c0_hfast_nogrp_nobound
          · refine wp_ld32_scr haddr11 hm_sc hl11_sc (cls_scr_lt61 hl11_sc hsc_len hcap_lt) ?_
            c0_hfast_nogrp_nobound; exact hJr2 _ _ rfl
          · exact hJr2 _ _ rfl
  · intro Jr1 hJr1
    exact classes_rem_wp hu hpt hm Jr1 fun rem => hJr1 (rem, ()) m rfl

private theorem classes_pop3_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv part_n neq third : BitVec 32} {vs₀ vs : ArrVals}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq) (hpart3 : 3 ≤ part_n.toNat)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hth_eq : third = 0xFFFFFFFF#32) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs (part_n - 3#32) neq := by
  have hpop : part_n.toNat = 3 ∨
      (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
    by_cases h3 : part_n = 3#32
    · exact Or.inl (by rw [h3]; rfl)
    · exact Or.inr ((by rw [hthird]; simp only [h3, ↓reduceIte] :
        third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32) ▸ hth_eq)
  have hpok := sweepPartStackOk_of_u32
    (by rw [swpUnpackU64List_length]; exact Nat.mul_mod_right 2 _)
    (sweepPartU32Ok_pop3 (sweepPartStackOk_to_u32 hu.part_ok) hpart3 hpop)
  rw [swpPackU32List_unpack] at hpok
  exact { hu with part_ok := by rw [cls_bv32_sub (b := 3#32) hpart3]; exact hpok }

private theorem classes_pop_other_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq third : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpart3 : 3 ≤ part_n.toNat)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_after : Cont [i32, i32])
    (hJ_after : ∀ vs' part_n' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n' neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_after (part_n', neq, ()) m') :
    wp Γ Q X (swClsPopOtherSub h.sim_sig neq part_n third (J_after, ())) m := by
  unfold swClsPopOtherSub; have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨p, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_after vs' p m' hu' hm'
  · intro Ja hJa
    c0_hfast_nogrp_nobound
    · exact hJa _ _ ⟨vs, classes_pop3_inv hu hpart3 hthird ‹_›, hm⟩
    · have hth_ne' : third ≠ 0xFFFFFFFF#32 := ‹_›
      have hne3 : part_n ≠ 3#32 := fun c =>
        hth_ne' (by rw [c] at hthird; simpa only [↓reduceIte] using hthird)
      have hpart4 : 4 ≤ part_n.toNat := cls_ge4_of_ge3_ne3 hpart3 hne3
      have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
        (by rw [hthird]; simp only [hne3, ↓reduceIte] :
          third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32) ▸ hth_ne'
      have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
        rw [swpUnpackU64List_length, hsig_len]
      have hidx_bd : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length :=
        hlen_u32 ▸ cls_pn_sub_lt hp_u32.1 (Nat.le_trans (by decide) hpart4) rfl
      rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
        (hsig_len ▸ cls_mv_8_le64 (cls_mv_lt30 hmv_dim))] at hm
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_s _ _ _ hm_s; fold_pk at hm_s
          let part' := (swpUnpackU64List vs.sim_sig).set (part_n.toNat - 2) 0xFFFFFFFF#32
          refine ⟨vs.set .sim_sig (swpPackU32List part'),
            classes_part_upd_inv hu (part_u32' := part')
            (by dsimp only [part']; rw [List.length_set, hlen_u32])
            (by rw [cls_bv32_sub (Nat.le_trans (by decide) hpart3)]
                exact sweepPartU32Ok_drop_last1 hp_u32 hpart4 hth_ne hidx_bd)
            (by dsimp only [part']; framecalc)⟩

private theorem classes_pop_lit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv part_n neq third other : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpart3 : 3 ≤ part_n.toNat)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_cont : Cont [i32, i32])
    (hJ_cont : ∀ vs' part_n' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n' neq →
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m' →
      J_cont (part_n', neq, ()) m') :
    wp Γ Q X (swClsPopLitSub h.sim_sig neq part_n other third (J_cont, ())) m := by
  unfold swClsPopLitSub; have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pc, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_cont vs' pc m' hu' hm'
  · intro Jc hJc
    c0_hfast_nogrp_nobound
    · exact hJc _ _ ⟨vs, classes_pop3_inv hu hpart3 hthird ‹_›, hm⟩
    · have hth_ne' : third ≠ 0xFFFFFFFF#32 := ‹_›
      have hne3 : part_n ≠ 3#32 := fun c =>
        hth_ne' (by rw [c] at hthird; simpa only [↓reduceIte] using hthird)
      have hpart4 : 4 ≤ part_n.toNat := cls_ge4_of_ge3_ne3 hpart3 hne3
      have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
        (by rw [hthird]; simp only [hne3, ↓reduceIte] :
          third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32) ▸ hth_ne'
      have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
        rw [swpUnpackU64List_length, hsig_len]
      have hid3 : part_n.toNat - 3 < (swpUnpackU64List vs.sim_sig).length :=
        hlen_u32 ▸ cls_pn_sub_lt hp_u32.1 hpart3 rfl
      have hid2 : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length :=
        hlen_u32 ▸ cls_pn_sub_lt hp_u32.1 (Nat.le_trans (by decide) hpart3) rfl
      rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
        (hsig_len ▸ cls_mv_8_le64 (cls_mv_lt30 hmv_dim))] at hm
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_s _ _ _ hm_s; fold_pk at hm_s; fold_pk at hm_s
          let part' := ((swpUnpackU64List vs.sim_sig).set (part_n.toNat - 3) other).set
            (part_n.toNat - 2) 0xFFFFFFFF#32
          refine ⟨vs.set .sim_sig (swpPackU32List part'),
            classes_part_upd_inv hu (part_u32' := part')
            (by dsimp only [part']; rw [List.length_set, List.length_set, hlen_u32])
            (by rw [cls_bv32_sub (Nat.le_trans (by decide) hpart3)]
                exact sweepPartU32Ok_replace_drop1 hp_u32 hpart4 hth_ne (Or.inr hoth) hid3 hid2)
            (by dsimp only [part']; framecalc)⟩

private theorem classes_postCompact_js5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32]) (J_cont : Cont [i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m')
    (hJ_cont : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_cont (part_n', neq', ()) m') :
    wp Γ Q X (swClsJs5Sub hp nv tlim k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      (J_ret, ()) (J_lp, ()) neq steps1 part_n lit other third (J_cont, ())) m := by
  rw [swClsJs5_decomp]
  refine wp_join_group (fun pb m' => ∃ h' vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pb.1 pb.2.1 ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pn, nq, _⟩ m' ⟨h', vs', hu', hpt', hm'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_cont h' vs' pn nq m' hu' hpt' hm'
  · intro J_after hJ_after
    refine wp_join_group (fun _ m' => ∃ vs',
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n neq ∧
        vs'.sim_sig = vs.sim_sig ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
    · rintro _ _ m' ⟨vs', hu', hsig', hm'⟩
      rw [Blocks.get_here]
      exact classes_solveBlock_wp E hu' hpt hpart3 (hsig' ▸ hlit) (hsig' ▸ hoth) (hsig' ▸ hthird)
        hm' J_ret J_lp J_after hJ_ret hJ_lp fun h' vs'' pn' nq' m'' hu'' hpt'' hm'' =>
        hJ_after (pn', nq', ()) m'' ⟨h', vs'', hu'', hpt'', hm''⟩
    · intro Js7 hJs7
      have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
        hu.lens .scratch_buf (by decide)
      obtain ⟨hkb25, hk_eq, _⟩ :=
        classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hpt
      have h18 := cls_kb_lt 18 hkb25 rfl
      have hoth_lt : other.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hoth ▸ (classes_part_m3_m2_lt (sweepPartStackOk_to_u32 hu.part_ok) hpart3).2
      c0_hfast_nogrp_nobound
      refine wp_ld32_scr (hk_eq ▸ cls_ptr_off h.scratch_buf _ 18) hm h18
        (cls_scr_lt61 h18 hscr_len hu.bounds.scratch_cap_lt) ?_; c0_hfast_nogrp_nobound
      · refine classes_flip_wp E.hFlip hu hoth_lt hm _ fun ok vs' m' hu' hsig' hm' => ?_
        dsimp only; cases ok <;> c0_hsteps_nogrp_nobound
        · exact hJs7 _ _ ⟨vs', hu', hsig', hm'⟩
        · exact classes_pop_other_wp hu' hpart3 (hsig' ▸ hthird) hm' J_after
            fun vs'' pn'' m'' hu'' hm'' => hJ_after (pn'', neq, ()) m'' ⟨h, vs'', hu'', hpt, hm''⟩
      · exact hJs7 _ _ ⟨vs, hu, rfl, hm⟩

private theorem classes_jth_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 third lit other : BitVec 32}
    {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hpart3 : 3 ≤ part_n.toNat)
    (hlit : lit = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 3]?.getD 0#32)
    (hoth : other = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 2]?.getD 0#32)
    (hthird : third = if part_n = 3#32 then 0xFFFFFFFF#32
      else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m') :
    wp Γ Q X (swClsJthBodySub hp nv tlim k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      (J_ret, ()) (J_lp, ()) neq steps1 part_n lit other third) m := by
  rw [swClsJthBody_decomp]; have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  refine wp_join_group (fun pa m' => ∃ h' vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pa.1 pa.2.1 ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pn, nq, _⟩ m' ⟨h', vs', hu', hpt', hm'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_lp h' vs' pn nq m' hu' hpt' hm'
  · intro J_cont hJ_cont
    refine wp_join_group (fun _ m' => ∃ vs',
        ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' part_n neq ∧
        vs'.sim_sig = vs.sim_sig ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
    · rintro _ _ m' ⟨vs', hu', hsig', hm'⟩
      rw [Blocks.get_here]
      exact classes_postCompact_js5_wp E hu' hpt hpart3 (hsig' ▸ hlit) (hsig' ▸ hoth)
        (hsig' ▸ hthird) hm' J_ret J_lp J_cont hJ_ret hJ_lp
        (fun h'' vs'' pn'' nq'' m'' hu'' hpt'' hm'' =>
          hJ_cont (pn'', nq'', ()) m'' ⟨h'', vs'', hu'', hpt'', hm''⟩)
    · intro Js5 hJs5
      have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat :=
        hu.lens .scratch_buf (by decide)
      obtain ⟨hkb25, hk_eq, _⟩ :=
        classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hpt
      have h18 := cls_kb_lt 18 hkb25 rfl
      have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hlit ▸ (classes_part_m3_m2_lt hp_u32 hpart3).1
      c0_hfast_nogrp_nobound
      refine wp_ld32_scr (hk_eq ▸ cls_ptr_off h.scratch_buf _ 18) hm h18
        (cls_scr_lt61 h18 hscr_len hu.bounds.scratch_cap_lt) ?_; c0_hfast_nogrp_nobound
      · refine classes_flip_wp E.hFlip hu hlit_lt hm _ fun ok vs' m' hu' hsig' hm' => ?_
        dsimp only; cases ok <;> c0_hsteps_nogrp_nobound
        · exact hJs5 _ _ ⟨vs', hu', hsig', hm'⟩
        · exact classes_pop_lit_wp hu' hpart3 (hsig' ▸ hoth) (hsig' ▸ hthird) hm' J_cont
            fun vs'' pn'' m'' hu'' hm'' => hJ_cont (pn'', neq, ()) m'' ⟨h, vs'', hu'', hpt, hm''⟩
      · exact hJs5 _ _ ⟨vs, hu, rfl, hm⟩

private theorem classes_postCompact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv part_n neq steps1 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs part_n neq)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m)
    (J_ret J_lp : Cont [i32, i32, i32])
    (hJ_ret : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_ret (part_n', neq', steps1, ()) m')
    (hJ_lp : ∀ h' vs' part_n' neq' m',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' part_n' neq' →
      ClassesPtrs h₀ h' vs₀ k assump k_ext →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
      J_lp (part_n', neq', steps1, ()) m') :
    wp Γ Q X (swClsPostCompactSub hp nv tlim k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      (J_ret, ()) (J_lp, ()) neq steps1 part_n) m := by
  rw [swClsPostCompact_decomp]
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ_ret h vs part_n neq m hu hpt hm
    · ftactic =>
        have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
        let ks_nv := (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs.scratch_buf).nv.toNat
        have hpok := sweepPartStackOk_of_u32
          (by rw [swpUnpackU64List_length]; exact Nat.mul_mod_right 2 _)
          (sweepPartU32Ok_zero ks_nv h.max_vars.toNat (swpUnpackU64List vs.sim_sig))
        rw [swpPackU32List_unpack] at hpok
        exact hJ_ret h vs 0#32 neq m { hu with part_ok := hpok } hpt hm
    · ftactic =>
        have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
        have hpart3 : 3 ≤ part_n.toNat := Nat.lt_of_not_ge ‹¬ part_n.toNat ≤ (2 : BitVec 32).toNat›
        have hpn_le := hp_u32.1
        have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
        have hmv_dim := hu.bounds.dense.max_vars_lt
        have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
          rw [swpUnpackU64List_length, hsig_len]
        have hbd3 : part_n.toNat - 3 < (swpUnpackU64List vs.sim_sig).length :=
          hlen_u32 ▸ cls_pn_sub_lt hpn_le hpart3 rfl
        have hbd2 : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length :=
          hlen_u32 ▸ cls_pn_sub_lt hpn_le (Nat.le_trans (by decide) hpart3) rfl
        have hm_p := hm; fbox_ctx hb_m := [hm]
        rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_p; focus_slice [.sim_sig] at hm_p
        try (rw [ArrVals.get_set_self] at hm_p)
        try (dsimp only [ArrVals.get, id] at hm_p)
        rw [array64_eq_array, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
          (hsig_len ▸ cls_mv_8_le64 (cls_mv_lt30 hmv_dim))] at hm_p
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (fun pt m' =>
                pt.1 = (if part_n = 3#32 then 0xFFFFFFFF#32
                  else (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32) ∧
                m' = m) ?_ ?_
            · rintro _ ⟨third, _⟩ m' ⟨hthird, rfl⟩
              rw [Blocks.get_here]
              refine classes_jth_body_wp E hu hpt hpart3 ?_ ?_ hthird hb_m.elim J_ret J_lp
                hJ_ret hJ_lp
              · rw [List.getElem?_eq_getElem hbd3, Option.getD_some]
              · rw [List.getElem?_eq_getElem hbd2, Option.getD_some]
            · intro Jth hJth
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hp3 : part_n = 3#32 := ‹part_n = 3#32›
                    exact ⟨by simp only [hp3, ↓reduceIte]; rfl, rfl⟩
                · ftactic =>
                    have hne3 : part_n ≠ 3#32 := ‹part_n ≠ 3#32›
                    have hpart4 : 4 ≤ part_n.toNat := cls_ge4_of_ge3_ne3 hpart3 hne3
                    have hbd4 : part_n.toNat - 4 < (swpUnpackU64List vs.sim_sig).length :=
                      hlen_u32 ▸ cls_pn_sub_lt hpn_le hpart4 rfl
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have h4eq' : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]'hbd4 =
                            (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                          rw [List.getElem?_eq_getElem hbd4, Option.getD_some]
                        exact ⟨by simp only [hne3, ↓reduceIte]; exact h4eq', rfl⟩

/-! ## 4. Main Loop, Initialization, & Top-Level `kissat_sweep_equivalence_classes` WP -/

private theorem classes_ret_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h' : FullHdr} {hp tlim : BitVec 64}
    {nv pn' nq' : BitVec 32} {vs₀ vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn' nq')
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') :
    wp Γ Q X (swClsRetSub hp) m' := by
  unfold swClsRetSub
  refine wp_join_group (fun pr m'' => ∃ h'' vs'' pn'' nq'',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h'' vs'' pn'' nq'' ∧
      (pr.1 = 1#64 ∨ pr.1 = 20#64) ∧ (pr.1 = 1#64 → h''.inconsistent = 0#64) ∧
      (pr.1 = 20#64 → h''.inconsistent ≠ 0#64) ∧
      (Eq (h''.At hp) ⋆ ArrSet h'' sweepClassesArrs vs'' ⋆ R) m'') ?_ ?_
  · rintro _ ⟨pr, _⟩ m'' ⟨h'', vs'', pn'', nq'', hu'', h12, h1, h20, hm''⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    exact classes_finish_post E hu'' pr h12 h1 h20 hm''
  · intro Jr hJr
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inr rfl, fun c => absurd c (by decide),
            fun _ => ‹h'.inconsistent ≠ 0#64›, hm'⟩
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inl rfl, fun _ => ‹h'.inconsistent = 0#64›,
            fun c => absurd c (by decide), hm'⟩

private theorem classes_main_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim k assump k_ext : BitVec 64}
    {nv rbit_in steps0 : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (E : ClassesEnv Γ Q X F0 F_cur h₀ hp tlim nv vs₀ R)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit_in 0#32)
    (hpt : ClassesPtrs h₀ h vs₀ k assump k_ext)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) :
    wp Γ Q X (swClsLoopSub hp nv rbit_in tlim k assump k_ext h.work_stk2 h.sim_sig h.min_clr
      steps0) m := by
  rw [swClsLoop_decomp]
  refine wp_join_group (fun _ m' => ∃ h' vs' pn' nq',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn' nq' ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨_, _, _, _⟩ m' ⟨h', vs', pn', nq', hu', hm'⟩
    rw [Blocks.get_here]; exact classes_ret_wp E hu' hm'
  · intro J_ret hJ_ret
    let LoopSt := BitVec 32 × BitVec 32 × BitVec 32 × FullHdr × ArrVals
    let Inv : LoopSt → Mem 64 → Prop := fun ⟨pn, nq, steps, h', vs'⟩ m' =>
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pn nq ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m'
    refine wp_while_record_mem (proj := fun st : LoopSt => (st.1, st.2.1, st.2.2.1, ()))
      (μ := fun st : LoopSt => st.2.2.1.toNat) (Inv := Inv) ?_ ?_
    · intro J_lp hJ_lp
      c0_hfast_nogrp_nobound; exact hJ_lp (rbit_in, 0#32, steps0, h, vs) m ⟨hu, hpt, hm⟩
    · rintro J_lp ⟨pn, nq, steps, h', vs'⟩ m' ⟨hu', hpt', hm'⟩ ih
      rw [Blocks.get_here]; dsimp only; let L := kittenLayoutOfCap h'.scratch_cap.toNat
      have hscr_ge := hu'.cone.scr_ge; have hcap_lt := hu'.bounds.scratch_cap_lt
      have hscr_len : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
        hu'.lens .scratch_buf (by decide)
      have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
      have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
      obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hscr_ge hcap_lt hscr_len hpt'
      have h11 : L.k6Base + 11 < vs'.scratch_buf.length := cls_kb_lt 11 hkb25 rfl
      have htk_eq := (classes_ks_hdr_words hL (hscr_len.trans hL_scr.symm)).1
      have hm_s := hm'; fbox_ctx hb_m' := [hm']
      rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_s; focus_slice [.scratch_buf] at hm_s
      try (rw [ArrVals.get_set_self] at hm_s)
      try (dsimp only [ArrVals.get, id] at hm_s)
      rw [hk_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [← hk_eq]
            have htk_val :
                vs'.scratch_buf[(kittenLayoutOfCap h'.scratch_cap.toNat).k6Base + 11]'h11 =
                (kittenStateOfScratch L vs'.scratch_buf).ticks :=
              Option.some.inj (by rwa [List.getElem?_eq_getElem h11] at htk_eq)
            have hlt_steps : (steps - 1#32).toNat < steps.toNat := by
              have hpos : 0 < steps.toNat := ‹(0 : BitVec 32).toNat < steps.toNat›
              rw [cls_bv32_sub (b := 1#32) hpos]; exact Nat.sub_lt hpos Nat.zero_lt_one
            have hlt_tlim : (kittenStateOfScratch L vs'.scratch_buf).ticks.toNat < tlim.toNat := by
              rw [← htk_val]; assumption
            have hfl_nz : h'.fuel ≠ 0#64 := fun h0 => by
              have hpos := ‹(0 : BitVec 64).toNat < h'.fuel.toNat›
              rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
            have hcfg_hh' := hu.fr.hdr.cfg.symm.trans hu'.fr.hdr.cfg
            have hcfg_s : h'.sim_sig = h.sim_sig := congrArg FullHdrCfg.sim_sig hcfg_hh'
            have hcfg_w : h'.work_stk2 = h.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg_hh'
            have hcfg_m : h'.min_clr = h.min_clr := congrArg FullHdrCfg.min_clr hcfg_hh'
            rw [← hcfg_s, ← hcfg_w, ← hcfg_m]
            refine wp_join_group (fun pa m_a => ∃ vs_a,
                ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs_a pa.1 nq ∧
                (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
                  vs_a.scratch_buf).ticks.toNat < tlim.toNat ∧
                h'.fuel ≠ 0#64 ∧
                (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs_a ⋆ R) m_a) ?_ ?_
            · rintro _ ⟨pa, _⟩ m_a ⟨vs_a, hu_a, _, _, hm_a⟩
              rw [Blocks.get_here]
              exact classes_postCompact_wp E hu_a hpt' hm_a J_ret J_lp
                (fun h'' vs'' pn'' nq'' m'' hu'' _ hm'' =>
                  hJ_ret (pn'', nq'', steps - 1#32, ()) m'' ⟨h'', vs'', pn'', nq'', hu'', hm''⟩)
                (fun h'' vs'' pn'' nq'' m'' hu'' hpt'' hm'' =>
                  ih (pn'', nq'', steps - 1#32, h'', vs'') m'' hlt_steps ⟨hu'', hpt'', hm''⟩)
            · intro J_after hJ_after
              exact classes_compact_wp E.hFlip hu' hpt' hlt_tlim hfl_nz hb_m'.elim
                J_ret J_after
                (fun dst vs_r m_r hu_r hm_r =>
                  hJ_ret (dst, nq, steps - 1#32, ()) m_r ⟨h', vs_r, dst, nq, hu_r, hm_r⟩)
                (fun dst vs_a m_a hu_a htk_a hfl_a hm_a =>
                  hJ_after (dst, ()) m_a ⟨vs_a, hu_a, htk_a, hfl_a, hm_a⟩)
        all_goals ftactic => exact ⟨h', vs', pn, nq, hu', hb_m'.elim⟩

private theorem classes_init_ptrs (sb : BitVec 64) (mv32 kmv : BitVec 32)
    (maxV oAss : Nat) (hmv : mv32.toNat = maxV) (hle : maxV ≤ 8192)
    (hkmv : kmv.toNat ≤ 8192) (ho : oAss = 32 + 9 * kmv.toNat) :
    let k6 := 1280 + 2 * maxV
    sb + BitVec.setWidth 64 ((1280 : BitVec 32) + mv32 <<< (1 : Nat)) * (4 : BitVec 64) =
      sb + BitVec.ofNat 64 (4 * k6) ∧
    sb + BitVec.ofNat 64 (4 * k6) =
      sb + BitVec.setWidth 64 (BitVec.ofNat 32 k6) * 4#64 ∧
    sb + BitVec.ofNat 64 (4 * k6) +
        BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * kmv) * (4 : BitVec 64) =
      sb + BitVec.setWidth 64 (BitVec.ofNat 32 (k6 + oAss)) * 4#64 ∧
    sb + BitVec.setWidth 64 ((1280 : BitVec 32) + mv32) * (4 : BitVec 64) =
      sb + BitVec.setWidth 64 (BitVec.ofNat 32 (1280 + maxV)) * 4#64 := by
  intro k6; dsimp only [k6]; subst ho
  have c4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have h32_64 : 2 ^ 32 < 2 ^ 64 := by decide
  have h1 : BitVec.setWidth 64 ((1280 : BitVec 32) + mv32 <<< (1 : Nat)) =
      BitVec.ofNat 64 (1280 + 2 * maxV) := by
    have hm1 : maxV * 2 ^ 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 hle) (by decide)
    have hm2 : 1280 + maxV * 2 ^ 1 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hle) 1280) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, hmv, show ((1280 : BitVec 32)).toNat = 1280 from rfl, Nat.mod_eq_of_lt hm1,
      Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (Nat.lt_trans hm2 h32_64), Nat.mul_comm 2 maxV]
  have h2 : BitVec.setWidth 64 (BitVec.ofNat 32 (1280 + 2 * maxV)) =
      BitVec.ofNat 64 (1280 + 2 * maxV) := by
    have hm3 : 1280 + 2 * maxV < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hle) 1280) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm3,
      Nat.mod_eq_of_lt (Nat.lt_trans hm3 h32_64)]
  have h3 : BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * kmv) =
      BitVec.ofNat 64 (32 + 9 * kmv.toNat) := by
    have h9 : 9 * kmv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 9 hkmv) (by decide)
    have h32 : 32 + 9 * kmv.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hkmv) 32) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show ((32 : BitVec 32)).toNat = 32 from rfl, show ((9 : BitVec 32)).toNat = 9 from rfl,
      Nat.mod_eq_of_lt h9, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 h32_64)]
  have h4 : BitVec.setWidth 64 (BitVec.ofNat 32 (1280 + 2 * maxV + (32 + 9 * kmv.toNat))) =
      BitVec.ofNat 64 (1280 + 2 * maxV + (32 + 9 * kmv.toNat)) := by
    have hs : 1280 + 2 * maxV + (32 + 9 * kmv.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hle) 1280)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hkmv) 32)) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt (Nat.lt_trans hs h32_64)]
  have h5 : (1280 : BitVec 32) + mv32 = BitVec.ofNat 32 (1280 + maxV) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmv]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [h2, c4, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [h3, h4, c4, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm _ 4,
      Nat.mul_comm _ 4, ← Nat.mul_add]
  · rw [h5]; rfl

public theorem kissat_sweep_equivalence_classes_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" Clause.addBinRawSpec)
    (hSubLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec) :
    ∀ args m Q X, sweepClassesSpec args m Q X →
      Func.wp Γ kissat_sweep_equivalence_classes_body args m Q X := by
  rintro ⟨hp, nv, rbit_in, tlim, _⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hkhdr, hdense, hlens, hcone, hpart, hrepr, hhwm, hm, hpost⟩
  let E : ClassesEnv Γ Q X F0 F_cur h hp tlim nv vs R :=
    ⟨hpost, hFlip, hSolve, hRefine, hSaveCore, hApplyCore, hAddBin, hSubLit⟩
  unfold Func.wp; rw [swClsTop_eq]; let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hcone.scr_ge; have hcap_lt := hkhdr.1.scratch_cap_lt
  have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hmv_bds := sweep_maxV_bounds hscr_ge; have hmv_le : L.maxV ≤ 8192 := hmv_bds.2.1
  have hmv_pos : 512 ≤ L.maxV := hL.1
  have hmv_toNat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  have hmv32 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmv_toNat]
    have hlt32 : L.maxV < 2 ^ 32 := Nat.lt_of_le_of_lt hmv_le (by decide)
    change L.maxV % 2 ^ 64 % 2 ^ 32 = L.maxV
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide)), Nat.mod_eq_of_lt hlt32]
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    rw [hmv32]; intro he; have hz : L.maxV = 0 := hmv_toNat.symm.trans (congrArg BitVec.toNat he)
    exact Nat.not_lt.mpr (hz ▸ hmv_pos) (by decide)
  have hnv_le32 : ¬ (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 < nv := by
    rw [hmv32]; intro hlt; have h1 : L.mv32.toNat < nv.toNat := BitVec.lt_def.mp hlt
    rw [hmv_toNat] at h1; exact Nat.not_lt.mpr hcone.nv_le_maxV h1
  obtain ⟨hkb_scr, hkb_len, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
  have hkb25_t : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 25 ≤ vs.scratch_buf.length := by
    rw [hL_scr] at hkb_scr; rw [hscr_len]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 25 ≤ 32) _) hkb_scr
  have hl21 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 21 < vs.scratch_buf.length :=
    cls_kb_lt 21 hkb25_t rfl
  have hl24 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 24 < vs.scratch_buf.length :=
    cls_kb_lt 24 hkb25_t rfl
  have hk_ofnat : h.scratch_buf +
      BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32 <<< (1 : Nat)) * (4 : BitVec 64) =
      h.scratch_buf + BitVec.ofNat 64 (4 * (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) :=
    (classes_init_ptrs h.scratch_buf L.mv32 0#32 L.maxV 32 hmv_toNat hmv_le (by decide) rfl).1
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only; rw [hmv32, hk_ofnat]
          rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm; focus_slice [.scratch_buf] at hm
          try (rw [ArrVals.get_set_self] at hm)
          try (dsimp only [ArrVals.get, id] at hm)
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m' _ _ _ hm'
              (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
               try (fold_pk at hm'); try (fold_pk at hm')
               unfocus_slice at hm'
               try (rw [wsAt_eq_arrSet] at hm')
               try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
              have hw := classes_ks_hdr_words hL (hscr_len.trans hL_scr.symm)
              have hkmv_rd :
                  vs.scratch_buf[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 21]'hl21 =
                  (kittenStateOfScratch L vs.scratch_buf).max_v :=
                Option.some.inj (by
                  have h1 := hw.2.2.2.1; rwa [List.getElem?_eq_getElem hl21] at h1)
              have heff := Proofs.Kitten.kittenSubOf_effV hcone.inv.heff
              have hks_inv := sweep_ks_nv_le_kmv hcone
              have hkmv_le8 : (kittenStateOfScratch L vs.scratch_buf).max_v.toNat ≤ 8192 :=
                hks_inv.2.2.1
              have hpt_all := classes_init_ptrs h.scratch_buf L.mv32
                (vs.scratch_buf[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 21]'hl21) L.maxV
                (kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat).oAssump
                hmv_toNat hmv_le (by rw [hkmv_rd]; exact hkmv_le8)
                (by dsimp only [KittenSub.oAssump]; rw [heff, hkmv_rd])
              have hpt' : ClassesPtrs h h vs
                  (h.scratch_buf +
                    BitVec.ofNat 64 (4 * (kittenLayoutOfCap h.scratch_cap.toNat).k6Base))
                  (h.scratch_buf +
                    BitVec.ofNat 64 (4 * (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) +
                    BitVec.setWidth 64 (32#32 + 9#32 *
                      vs.scratch_buf[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 21]'hl21) *
                      4#64)
                  (h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32) * 4#64) :=
                ⟨hpt_all.2.1, hpt_all.2.2.1, hpt_all.2.2.2⟩
              let scr' := vs.scratch_buf.set
                ((kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 24) 0#32
              obtain ⟨hlen', hpre', hks'⟩ := kittenStateOfScratch_set_neq
                hL (hscr_len.trans hL_scr.symm) hcone.inv 0#32
              have hinv' : KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf)
                  (kittenStateOfScratch L vs.scratch_buf).nv.toNat)
                  (kittenStateOfScratch L scr') := by
                rw [hks']; exact kittenInv_set_neq 0#32 hcone.inv
              have hhwm' : SweepHwmOk h vs.glue_used scr' :=
                sweepHwmOk_of_tailEq hhwm rfl
                  (by rw [hks']; exact ⟨rfl, rfl, fun _ _ _ =>
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
                  (by rw [hks'])
              have hcone' : SweepConeOk F_cur h (vs.set .scratch_buf scr') nv.toNat :=
                sweepConeOk_congr hcone rfl rfl rfl (fun i hi => hpre' i hi) hinv'
                  (by change (kittenStateOfScratch L scr').nv = _; rw [hks'])
              have hlen_scr' : scr'.length = h.scratch_cap.toNat := by
                dsimp only [scr']; rw [List.length_set]; exact hscr_len
              have hu' : ClassesStateInv F0 F_cur h hp nv vs h
                  (vs.set .scratch_buf scr') rbit_in 0#32 :=
                { fr := ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, hdense.cur_level_zero⟩
                  cv := rfl, fuel := Nat.le_refl _, bounds := hkhdr.1, khdr := hkhdr
                  dense := sweepDenseInvW_congr hdense rfl rfl rfl rfl
                    hdense.cur_level_zero rfl hdense.witness.inconsistent_sound
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl hdense.lit_marks_clear
                  lens := arrLensOk_set hlens .scratch_buf scr' hlen_scr'
                  out := fun a ha =>
                    arrVals_get_set_ne_of_not_mem (b := .scratch_buf) ha (by decide) scr'
                  ws1 := rfl, refs := rfl, repr_ok := hrepr
                  gu_other := fun _ _ _ _ _ _ => rfl
                  cone := hcone', hwm := hhwm'
                  mv_eq := by change (kittenStateOfScratch L scr').max_v = _; rw [hks']
                  nv_eq := by change (kittenStateOfScratch L scr').nv = _; rw [hks']
                  neq_eq := by change (kittenStateOfScratch L scr').neq = 0#32; rw [hks']
                  eqb_ok := ⟨Nat.zero_le _, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
                  part_ok := by
                    change SweepPartStackOk (kittenStateOfScratch L scr').nv.toNat
                      h.max_vars.toNat rbit_in.toNat vs.sim_sig
                    rw [hks']; exact hpart }
              have h0_eq : (0 : BitVec 32) = 0#32 := rfl
              try simp only [h0_eq] at hm'
              exact classes_main_wp E hu' hpt' (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
