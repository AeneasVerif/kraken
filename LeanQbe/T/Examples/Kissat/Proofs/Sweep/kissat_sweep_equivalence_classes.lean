/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_equivalence_classes
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_solve
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition_stack
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_apply_core
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_save_core_to_top
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesMerge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_equivalence_classes`
(`Proofs.Sweep.kissat_sweep_equivalence_classes`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Kissat.Ref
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

set_option maxRecDepth 8192 in
private theorem swClsCompactSeg_decomp (hp part : Val i64) (J_outer : Tup Cont [[i32, i32]])
    (dst src end_src : Val i32) :
    swClsCompactSegSub hp part J_outer dst src end_src =
      swClsCompactSegSlice part J_outer dst src end_src
        (fun sz0 Jend => swClsCompactInnerSub hp part dst src end_src sz0 Jend) := rfl

set_option maxRecDepth 8192 in
private theorem swClsCompactOuter_decomp (hp tlim k part : Val i64)
    (J_ret : Tup Cont [[i32, i32, i32]]) (part_n neq steps1 : Val i32)
    (J_after : Tup Cont [[i32]]) :
    swClsCompactOuterSub hp tlim k part J_ret part_n neq steps1 J_after =
      swClsCompactOuterSlice hp tlim k J_ret part_n neq steps1 J_after
        (fun Jo dst src => swClsCompactEndSlice part src
          (fun end_src => swClsCompactSegSub hp part Jo dst src end_src)) := rfl

set_option maxRecDepth 8192 in
private theorem swClsCompact_decomp (hp tlim k part : Val i64)
    (J_ret : Tup Cont [[i32, i32, i32]]) (part_n neq steps1 : Val i32)
    (J_after : Tup Cont [[i32]]) :
    swClsCompactSub hp tlim k part J_ret part_n neq steps1 J_after =
      swClsCompactSlice k part_n J_after
        (swClsCompactOuterSub hp tlim k part J_ret part_n neq steps1 J_after) := rfl

set_option maxRecDepth 8192 in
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

set_option maxRecDepth 8192 in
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

set_option maxRecDepth 8192 in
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

set_option maxRecDepth 8192 in
private theorem swClsPostCompact_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv part_n neq steps1 : Val i32) (J_ret J_lp : Tup Cont [[i32, i32, i32]]) :
    swClsPostCompactSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
        neq steps1 part_n =
      swClsPostCompactSlice part J_ret neq steps1 part_n
        (fun lit other third =>
          swClsJthBodySub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n lit other third) := rfl

set_option maxRecDepth 8192 in
private theorem swClsLoop_decomp (hp tlim k assump k_ext part eqb cone_elim : Val i64)
    (nv rbit_in steps0 : Val i32) :
    swClsLoopSub hp nv rbit_in tlim k assump k_ext eqb part cone_elim steps0 =
      swClsLoopSlice hp rbit_in tlim k steps0 (swClsRetSub hp)
        (fun J_ret part_n neq steps1 J_after =>
          swClsCompactSub hp tlim k part J_ret part_n neq steps1 J_after)
        (fun J_ret J_lp neq steps1 part_n =>
          swClsPostCompactSub hp nv tlim k assump k_ext eqb part cone_elim J_ret J_lp
            neq steps1 part_n) := rfl

set_option maxRecDepth 8192 in
private theorem swClsTop_eq (hp tlim : Val i64) (nv rbit_in : Val i32) :
    kissat_sweep_equivalence_classes_body Val Cont (hp, nv, rbit_in, tlim, ()) =
      swClsTopSlice hp nv (fun k assump k_ext eqb part cone_elim steps0 =>
        swClsLoopSub hp nv rbit_in tlim k assump k_ext eqb part cone_elim steps0) := rfl

set_option allowUnsafeReducibility true in
attribute [irreducible] swClsRetSub swClsCompactInnerSub swClsCompactSegSub swClsCompactOuterSub
  swClsCompactSub swClsRemSub swClsSolve2BranchSub swClsSolveBlockSub swClsPopOtherSub
  swClsJs5Sub swClsPopLitSub swClsJthBodySub swClsPostCompactSub swClsLoopSub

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
        exact ⟨hsrc_eq ▸ Nat.le_refl _, hsrc_eq ▸ hsrc_lt, fun _ h1 h2 => by omega⟩
    · ftactic =>
        rename_i Je es ih hse hep hne
        have hpn_le : part_n ≤ 2 * max_vars := hp0.1
        have hes_bd : es.toNat < part.length := by omega
        have hlast : part0[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32 := hp0.2.2.1 (by omega)
        have htail_es : part[es.toNat] = part0[es.toNat]?.getD 0#32 := by
          have ht := htail es.toNat hse; rw [List.getElem?_eq_getElem hes_bd] at ht
          rw [← ht, Option.getD_some]
        have hes1 : (es + 1).toNat = es.toNat + 1 := by grind
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt1 : es.toNat + 1 < part_n := Nat.lt_of_not_ge fun hge => by
                apply hc; rw [htail_es, (show es.toNat = part_n - 1 by omega), hlast]; rfl
              omega
          · ftactic =>
              have hne_ff : part0[es.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
                intro hff; apply hc; rw [htail_es, hff]; rfl
              have hlt1 : es.toNat + 1 < part_n :=
                Nat.lt_of_not_ge fun hge => hne_ff ((show es.toNat = part_n - 1 by omega) ▸ hlast)
              exact ⟨by omega, by omega, fun i hi1 hi2 => by
                by_cases hie : i = es.toNat
                · rcases hie with rfl; exact hne_ff
                · exact hne i hi1 (by omega)⟩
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
    sep_cast hm (by ac_rfl), fun ok scr' m' hpost hm' => ?_⟩
  have hc' : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq scr' part :=
    { scr_len := hpost.scr_len
      scr_inv := hpost.inv
      nv_eq := hpost.nv_eq.trans hc.nv_eq
      mv_eq := hpost.tail_eq.2.1.trans hc.mv_eq
      neq_eq := hpost.neq_eq.trans hc.neq_eq
      scr_pre := fun i hi => (hpost.prefix_eq i hi).trans (hc.scr_pre i hi)
      hwm := sweepHwmOk_of_tailEq hc.hwm rfl hpost.tail_eq hpost.nv_eq
      part_len := hc.part_len }
  exact hk ok scr' m' hc' (sep_cast hm' (by ac_rfl))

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
  unfold swClsCompactInnerSub; subst hsz0_def
  have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hsz0 : (end_src32 - src32).toNat = end_src - src := by grind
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
          ⟨hc0, by omega, by omega, by omega, by omega, by omega, hsrc32 ▸ htail0,
            fun _ _ => rfl, ?_, ?_, hdst32 ▸ hsrc32 ▸ horig0, ?_, hm⟩
        · intro i hi; exact hp_dst.2.1 i (by omega)
        · intro i _ hi2; omega
        · intro i hi j hj; exact hp_dst.2.2.2.2 i (by omega) j (by omega)
  · rintro Jp ⟨sz, q, p, scr, part⟩ m' ⟨hc_cur, hdq, hqp, hsp, hpe, hsz, htp, hpre, hval,
      hns, horig, hnd, hm_cur⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end_src := by grind
          have hp_bd : p.toNat < part.length := by rw [hc_cur.part_len]; omega
          have hstep := classes_compact_inner_step hp0 hp_lt hend_lt hdq hqp hc_cur.part_len
            htp hne_seg hsp hval hns horig hnd hsz
          have hp1_eq : (p + 1).toNat = p.toNat + 1 := by grind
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
                  (by dsimp only; rw [hp1_eq]; omega)
                  ⟨hc2, h2dq, by rw [hp1_eq]; omega, by rw [hp1_eq]; omega,
                    by rw [hp1_eq]; omega, by rw [hp1_eq]; omega,
                    hp1_eq ▸ h2tp, h2pr, h2val, h2ns, hp1_eq ▸ h2or, h2nd, hm2⟩
              · intro Jn hJn
                refine classes_compact_flip_wp hFlip
                  hc_cur hscr_ge hcap_lt hlit_lt hm_cur _ fun ok scr' m2 hc' hm2 => ?_
                dsimp only
                cases ok
                · have hq_bd : q.toNat < part.length := by rw [hc_cur.part_len]; omega
                  have hq1_eq : (q + 1).toNat = q.toNat + 1 := by grind
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m3 pk hpk _ hm3
                      rw [hpk, hlit_eq] at hm3
                      have hc'2 : ClassesCompactState F_cur h vs_base ks0_nv ks0_mv neq
                          scr' (part.set q.toNat (part[p.toNat]?.getD 0#32)) :=
                        { hc' with part_len := hstep.2.2.2.1 }
                      exact ⟨scr', _, hc'2, by rw [hq1_eq]; omega,
                        by rw [hq1_eq]; omega, by rw [hq1_eq]; omega,
                        hstep.2.2.2.2.1,
                        fun i hi => by
                          rw [List.getElem?_set_ne (by omega)]; exact hpre i hi,
                        hq1_eq ▸ hstep.2.2.2.2.2.1,
                        fun i hi1 hi2 =>
                          hstep.2.2.2.2.2.2.1 i hi1 (by rw [hq1_eq] at hi2; omega),
                        hq1_eq ▸ hstep.2.2.2.2.2.2.2.1,
                        fun i hi j hj => hstep.2.2.2.2.2.2.2.2 i
                          (by rw [hq1_eq] at hi; omega) j (by rw [hq1_eq] at hj; omega),
                        sep_cast hm3 (by ac_rfl)⟩
                · have hsz_pos : 1 ≤ sz.toNat := by omega
                  have hsz1 : (sz - 1).toNat = sz.toNat - 1 := by grind
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsz_lt2 : (sz - 1).toNat < 2 := by grind
                        refine hJend (sz - 1) q (p + 1) scr' part m2 hc'
                          (fun i hi => htp i (by omega)) hpre
                          (fun hgt => by rw [hsz1] at hgt hsz_lt2; omega) hm2
                    · ftactic =>
                        have hsz_ge2 : 2 ≤ (sz - 1).toNat := by grind
                        exact ⟨scr', part, hc', by omega, by omega,
                          by rw [hsz1]; omega, fun i hi => htp i (by omega), hpre,
                          fun i hi => hval i (by omega),
                          fun i hi1 hi2 => hns i hi1 (by omega),
                          fun i hi hni => by
                            obtain ⟨k, hk1, hk2, hk3⟩ := horig i (by omega) hni
                            exact ⟨k, by omega, hk2, hk3⟩,
                          fun i hi j hj => hnd i (by omega) j (by omega), hm2⟩
      · ftactic =>
          have hp_eq : p.toNat = end_src := by omega
          refine hJend sz q p scr part m' hc_cur (fun i hi => htp i (by omega)) hpre
            (fun _ => ⟨fun i hi => htp i (by omega), hdq, by omega, by omega, hval, hns,
              fun i hi hni => by
                obtain ⟨k, hk1, hk2, hk3⟩ := horig i hi hni
                exact ⟨k, by omega, hk2, hk3⟩,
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
  rw [swClsCompactSeg_decomp]
  have hpn_le : part_n ≤ 2 * h.max_vars.toNat := hp0.1
  have hend1 : (end_src32 + 1).toNat = end_src + 1 := by grind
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
                have hsz1 : 1 < sz_e.toNat := by grind
                obtain ⟨htp_e, hdq, hqe, hsz2, hval, hns, horig, hnd⟩ := hge1 hsz1
                have hq_bd : q_e.toNat < part'.length := by rw [hc'.part_len]; omega
                have hq1_eq : (q_e + 1).toNat = q_e.toNat + 1 := by grind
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
                      sep_cast hm3 (by ac_rfl)⟩
            · ftactic =>
                have hp_dst' := sweepPartU32Ok_prefix_eq hp_dst hpre'
                have h_or : ∀ i < dst, part'[i]?.getD 0#32 ≠ 0xFFFFFFFF#32 →
                    ∃ k < end_src + 1, part0[k]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                      part'[i]?.getD 0#32 = part0[k]?.getD 0#32 := fun i hi hni => by
                  rw [hpre' i hi] at hni ⊢
                  obtain ⟨k, hk1, hk2, hk3⟩ := horig0 i hi hni
                  exact ⟨k, by omega, hk2, hk3⟩
                exact ⟨scr', part', hc', hdst32 ▸ hp_dst', hdst32 ▸ hdst_ge,
                  by rw [hdst32]; omega, htp', hdst32 ▸ h_or, hm2⟩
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
  have hmv : h.max_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hu.bounds.dense.max_vars_lt (by unfold dimacsBound; omega)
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
  have hsig_fit : 8 * vs.sim_sig.length ≤ 2 ^ 64 := by rw [hsig_len]; omega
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
            sep_cast hm (by dsimp only [R_rem]; ac_rfl)⟩
  · rintro Jo ⟨dst, src, scr, part⟩ m' ⟨hc_cur, hp_dst, hdst_ge, hds, hsp, htp, horig, hm'⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsrc_lt : src.toNat < part_n.toNat := by grind
          let R0 := Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R_rem
          have hm_end : (array (t := i32) h.sim_sig part ⋆ R0) m' :=
            sep_cast hm' (by dsimp only [R0]; ac_rfl)
          refine classes_compact_end_wp (part_ptr := h.sim_sig) (R_rem := R0)
            hp0 hmv hc_cur.part_len hsrc_lt rfl htp hm_end
            (fun end_src => swClsCompactSegSub hp h.sim_sig (Jo, ()) dst src end_src)
            fun end_src hs_es he_pn _ hne_seg => ?_
          refine classes_compact_seg_wp hFlip hscr_ge hcap_lt hmv hp0 hc_cur hp_dst hdst_ge hds
            hs_es he_pn rfl rfl rfl htp hne_seg horig hm' Jo ?_
          intro dst' src' scr' part' m2 hc' hp_dst' hdst' hds' hse' htp' horig' hm2
          exact ih (dst', src', scr', part') m2 (by dsimp only; omega)
            ⟨hc', hp_dst', hdst', hds', by omega, hse' ▸ htp', hse' ▸ horig', hm2⟩
      · ftactic =>
          have hpeq : part.length % 2 = 0 := by rw [hc_cur.part_len]; omega
          have hp_fit : 4 * part.length ≤ 2 ^ 64 := by rw [hc_cur.part_len]; omega
          have hsig'_len : (swpPackU32List part).length = h.max_vars.toNat := by
            rw [swpPackU32List_length, hc_cur.part_len]; omega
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
          have h11 : L.k6Base + 11 < scr.length := by
            dsimp only [ArrVals.set, L] at hkb25 ⊢; omega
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
  obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt
    (hu.lens .scratch_buf (by decide)) hpt
  have h18 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 18 < vs.scratch_buf.length := by
    omega
  have hm_s := hm; fbox_ctx hb_m := [hm]
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_s; focus_slice [.scratch_buf] at hm_s
  try (rw [ArrVals.get_set_self] at hm_s)
  try (dsimp only [ArrVals.get, id] at hm_s)
  rw [hk_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact classes_compact_outer_wp hFlip hu (hk_eq ▸ hpt) hb_m.elim J_ret J_after hJ_ret
          fun dst vs' m' hu' _ htk' hfl' hm' => hJ_after dst vs' m' hu' htk' hfl' hm'
    · ftactic => exact hJ_after part_n vs m hu htlim hfl hb_m.elim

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
  obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt
    (hu.lens .scratch_buf (by decide)) hpt
  have h11 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 11 < vs.scratch_buf.length := by
    omega
  have hm_s := hm; fbox_ctx hb_m := [hm]
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_s; focus_slice [.scratch_buf] at hm_s
  try (rw [ArrVals.get_set_self] at hm_s)
  try (dsimp only [ArrVals.get, id] at hm_s)
  rw [hk_eq]
  sym =>
    fsteps_nogrp <;> ftactic => exact hJ _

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
    have h1 := hk_p.trans hk_eq.symm
    have h2 := hkext_eq.symm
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
  unfold swClsSolve2BranchSub
  let L := kittenLayoutOfCap h.scratch_cap.toNat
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
  have hl15 : L.k6Base + 15 < vs.scratch_buf.length := by dsimp only [L] at hkb25 ⊢; omega
  have hla0 : L.k6Base + Ek.oAssump < vs.scratch_buf.length := by
    dsimp only [L, Ek] at hla1 ⊢; omega
  have hla1' : L.k6Base + Ek.oAssump + 1 < vs.scratch_buf.length := hla1
  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm; focus_slice [.scratch_buf] at hm
  try (rw [ArrVals.get_set_self] at hm)
  try (dsimp only [ArrVals.get, id] at hm)
  rw [hk_eq, hass_eq, hkext_eq]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_s3 _ _ _ hm_s3
      (try (fold_pk at hm_s3); try (fold_pk at hm_s3); try (fold_pk at hm_s3)
       try (fold_pk at hm_s3); try (fold_pk at hm_s3)
       unfocus_slice at hm_s3
       try (rw [wsAt_eq_arrSet] at hm_s3)
       try (dsimp only [SetLens.set, arrSetLens, id] at hm_s3))
      rw [show L.k6Base + Ek.oAssump + 1 = L.k6Base + (Ek.oAssump + 1) by omega] at hm_s3
      refine classes_solve_wp (R := R) E.hSolve hu3 hass3 (by framecalc) _
        fun d2 fuel2 gu2 scr2_out m2 hu2 hd2 hkext2 hunsat2 hm2 => ?_
      have hvs2_simp : ((vs.set .scratch_buf scr3).set .glue_used gu2).set .scratch_buf scr2_out =
          (vs.set .glue_used gu2).set .scratch_buf scr2_out := by cases vs; rfl
      rw [hvs2_simp] at hu2 hm2
      let h2 := h.set_fuel fuel2
      let vs2 := (vs.set .glue_used gu2).set .scratch_buf scr2_out
      have hpt2 := classesPtrs_congr (h' := h2) hpt rfl
      rcases hd2 with rfl | rfl | rfl
      · sym => fsteps_nogrp; ftactic => exact hJ_ret h2 vs2 part_n neq m2 hu2 hpt2 hm2
      · sym =>
          fsteps_nogrp
          ftactic =>
            refine classes_refine_wp E.hRefine hu2 hm2 _ fun pn_r vs_r m_r hu_r hm_r => ?_
            sym => fsteps_nogrp; ftactic => exact hJ_lp h2 vs_r pn_r neq m_r hu_r hpt2 hm_r
      · have hc0_2 : c0_off.toNat + c0_cnt.toNat ≤ (kittenStateOfScratch
            (kittenLayoutOfCap h2.scratch_cap.toNat) vs2.scratch_buf).acap.toNat := by
          have hac := classes_acap_eq_of_mv hu2.cone.inv hu.cone.inv (hu2.mv_eq.trans hu.mv_eq.symm)
          change (kittenStateOfScratch L scr2_out).acap =
            (kittenStateOfScratch L vs.scratch_buf).acap at hac
          rw [show vs2.scratch_buf = scr2_out from ArrVals.get_set_self _ .scratch_buf scr2_out,
            show h2.scratch_cap = h.scratch_cap from rfl, hac]
          exact hc0
        sym =>
          fsteps_nogrp
          ftactic =>
            refine classes_saveCore_wp E.hSaveCore hu2
              (Nat.le_trans (Nat.le_add_right _ _) hc0_2) hm2 _
              fun c1_cnt scr_sc0 m_sc0 hu_sc0 hc1_le hacap_sc0 hkext_sc0 halen_sc0 hm_sc0 => ?_
            have hvs_sc0_simp : vs2.set .scratch_buf scr_sc0 =
                (vs.set .glue_used gu2).set .scratch_buf scr_sc0 := by cases vs; rfl
            rw [hvs_sc0_simp] at hu_sc0 hm_sc0
            have hc1_off_nat : (c0_off - c1_cnt).toNat = c0_off.toNat - c1_cnt.toNat :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc1_le)
            have hc1_bd0 : (c0_off - c1_cnt).toNat + c1_cnt.toNat ≤
                (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                  ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf).acap.toNat := by
              rw [show ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf = scr_sc0 by
                  simp only [arrset_simp],
                hacap_sc0, hc1_off_nat]
              exact Nat.le_trans (by omega : c0_off.toNat - c1_cnt.toNat + c1_cnt.toNat ≤
                c0_off.toNat + c0_cnt.toNat) hc0_2
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                  (fun scr_sc m_sc =>
                    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h2
                      ((vs.set .glue_used gu2).set .scratch_buf scr_sc) part_n neq ∧
                    (kittenStateOfScratch L scr_sc).acap =
                      (kittenStateOfScratch L scr2_out).acap ∧
                    sweepKExt L scr_sc = sweepKExt L scr2_out ∧
                    (Eq (h2.At hp) ⋆ ArrSet h2 sweepClassesArrs
                      ((vs.set .glue_used gu2).set .scratch_buf scr_sc) ⋆ R) m_sc) ?_
                  (fun Jflt hJflt => by
                    rw [← hk_eq, ← hkext_eq]
                    exact classes_filterCore_wp (Jdone := Jflt) hu_sc0 hpt2 hc1_bd0
                      (fun hpos => by
                        rw [show ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).scratch_buf =
                            scr_sc0 by simp only [arrset_simp], hc1_off_nat]
                        exact halen_sc0 hpos)
                      hm_sc0 fun scrF mF huF hacF hkxF hmF => by
                        have hvsF : ((vs.set .glue_used gu2).set .scratch_buf scr_sc0).set
                            .scratch_buf scrF = (vs.set .glue_used gu2).set .scratch_buf scrF := by
                          cases vs; rfl
                        rw [hvsF] at huF hmF
                        exact hJflt scrF mF ⟨huF, hacF.trans hacap_sc0,
                          hkxF.trans hkext_sc0, hmF⟩)
                rintro _ scr_sc m_sc ⟨hu_sc, hacap_sc, hkext_sc, hm_sc⟩
                rw [Blocks.get_here]
                let vs_sc := (vs.set .glue_used gu2).set .scratch_buf scr_sc
                have hpt_sc := classesPtrs_congr (h' := h2) hpt rfl
                have hc0_sc : c0_off.toNat + c0_cnt.toNat ≤
                    (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).acap.toNat := by
                  rw [show vs_sc.scratch_buf = scr_sc by
                        dsimp only [vs_sc]; simp only [arrset_simp],
                    show h2.scratch_cap = h.scratch_cap from rfl,
                    show (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
                        scr_sc).acap =
                      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr2_out).acap
                      from hacap_sc]
                  exact hc0_2
                have hc1_off_bd : (c0_off - c1_cnt).toNat + c1_cnt.toNat ≤
                    (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).acap.toNat := by
                  rw [show h2.scratch_cap = h.scratch_cap from rfl] at hc0_sc ⊢
                  rw [hc1_off_nat]; omega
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
                  change lit.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat
                  rwa [hnv_sc_eq]
                have hoth_sc : other.toNat < 2 * (kittenStateOfScratch
                    (kittenLayoutOfCap h2.scratch_cap.toNat) vs_sc.scratch_buf).nv.toNat := by
                  change other.toNat < 2 * (kittenStateOfScratch L scr_sc).nv.toNat
                  rwa [hnv_sc_eq]
                have hks := sweep_ks_nv_le_kmv hu.cone
                have hl_maxv : lit.toNat / 2 < L.maxV := by
                  have := hks.1; have := hks.2.1; dsimp only [L] at hlit_lt ⊢; omega
                have ho_maxv : other.toNat / 2 < L.maxV := by
                  have := hks.1; have := hks.2.1; dsimp only [L] at hoth_lt ⊢; omega
                have hscr_len_sc : vs_sc.scratch_buf.length = h.scratch_cap.toNat :=
                  hu_sc.lens .scratch_buf (by decide)
                have hle_sc := (classes_k6_scr_le h vs_sc.scratch_buf.length
                  (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat
                  hu.cone.scr_ge hcap_lt hscr_len_sc).1
                have hvs_eq : vs_sc.scratch_buf = scr_sc := by
                  dsimp only [vs_sc]; simp only [arrset_simp]
                have hl_bd : 1280 + L.maxV + lit.toNat / 2 < vs_sc.scratch_buf.length := by
                  dsimp only [L] at hl_maxv hle_sc ⊢; omega
                have hl_bd' : L.maxV + lit.toNat / 2 + 1280 < scr_sc.length := by
                  rw [← hvs_eq]; omega
                have hl_sh_eq : (lit >>> 1#32).toNat = lit.toNat / 2 :=
                  classes_bv32_lshr1_toNat lit
                have hl_bd_sh : L.maxV + (lit >>> 1#32).toNat + 1280 < scr_sc.length := by
                  rw [hl_sh_eq]; exact hl_bd'
                have ho_bd : 1280 + L.maxV + other.toNat / 2 < vs_sc.scratch_buf.length := by
                  dsimp only [L] at ho_maxv hle_sc ⊢; omega
                have ho_bd' : L.maxV + other.toNat / 2 + 1280 < scr_sc.length := by
                  rw [← hvs_eq]; omega
                have ho_sh_eq : (other >>> 1#32).toNat = other.toNat / 2 :=
                  classes_bv32_lshr1_toNat other
                have ho_bd_sh : L.maxV + (other >>> 1#32).toNat + 1280 < scr_sc.length := by
                  rw [ho_sh_eq]; exact ho_bd'
                let gv_l := scr_sc[L.maxV + (lit >>> 1#32).toNat + 1280]'hl_bd_sh
                let gv_o := scr_sc[L.maxV + (other >>> 1#32).toNat + 1280]'ho_bd_sh
                have hgvl_getD :
                    vs_sc.scratch_buf[1280 + L.maxV + lit.toNat / 2]?.getD 0#32 = gv_l := by
                  have hcomm : 1280 + L.maxV + lit.toNat / 2 =
                      L.maxV + (lit >>> 1#32).toNat + 1280 := by rw [hl_sh_eq]; omega
                  simp only [gv_l, hvs_eq, hcomm, List.getElem?_eq_getElem hl_bd_sh,
                    Option.getD_some]
                have hgvo_getD :
                    vs_sc.scratch_buf[1280 + L.maxV + other.toNat / 2]?.getD 0#32 = gv_o := by
                  have hcomm : 1280 + L.maxV + other.toNat / 2 =
                      L.maxV + (other >>> 1#32).toNat + 1280 := by rw [ho_sh_eq]; omega
                  simp only [gv_o, hvs_eq, hcomm, List.getElem?_eq_getElem ho_bd_sh,
                    Option.getD_some]
                have hl_ks : lit.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
                  Nat.div_lt_of_lt_mul hlit_sc
                have ho_ks : other.toNat / 2 < (kittenStateOfScratch L scr_sc).nv.toNat :=
                  Nat.div_lt_of_lt_mul hoth_sc
                have hgvl_cv : gv_l.toNat < h.cur_vars.toNat :=
                  hgvl_getD ▸ hu_sc.cone.kext_lt _ hl_ks
                have hgvo_cv : gv_o.toNat < h.cur_vars.toNat :=
                  hgvo_getD ▸ hu_sc.cone.kext_lt _ ho_ks
                have hcv_max := hu.bounds.dense.cur_vars_le
                have hmv_dim := hu.bounds.dense.max_vars_lt
                have hgvl_30 : gv_l.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_dim; omega
                have hgvo_30 : gv_o.toNat < 2 ^ 30 := by unfold dimacsBound at hmv_dim; omega
                have hgl_eq := classes_gl_eq gv_l lit hgvl_30
                have hgo_eq := classes_gl_eq gv_o other hgvo_30
                let gl := (gv_l <<< 1#32) ||| (lit &&& 1#32)
                let go := (gv_o <<< 1#32) ||| (other &&& 1#32)
                have hgl_lt : gl.toNat < 2 * h2.cur_vars.toNat := by
                  dsimp only [gl]; rw [hgl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  change _ < 2 * h.cur_vars.toNat; omega
                have hgo_lt : go.toNat < 2 * h2.cur_vars.toNat := by
                  dsimp only [go]; rw [hgo_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  change _ < 2 * h.cur_vars.toNat; omega
                have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by
                  dsimp only [vs_sc, vs2]; simp only [arrset_simp]
                have hks_sc := sweep_ks_nv_le_kmv hu_sc.cone
                have hnv_le_mv : (kittenStateOfScratch L vs_sc.scratch_buf).nv.toNat ≤ L.maxV :=
                  Nat.le_trans hks_sc.1 hks_sc.2.1
                have hbd_ne : 1280 + L.maxV + (kittenStateOfScratch
                    (kittenLayoutOfCap h2.scratch_cap.toNat) vs_sc.scratch_buf).nv.toNat ≤
                    vs_sc.scratch_buf.length := by
                  have h1 : (kittenStateOfScratch (kittenLayoutOfCap h2.scratch_cap.toNat)
                      vs_sc.scratch_buf).nv.toNat ≤ L.maxV := hnv_le_mv
                  have h2m : 1280 + L.maxV + L.maxV ≤ vs_sc.scratch_buf.length := by
                    dsimp only [L] at hle_sc ⊢; omega
                  exact Nat.le_trans (Nat.add_le_add_left h1 _) h2m
                have hvne := classes_var_ne_exact (L := L) (scr := vs_sc.scratch_buf)
                  (hsig_sc ▸ sweepPartStackOk_to_u32 hu_sc.part_ok) hpart3 hbd_ne
                  (fun a ha b hb hne => hu_sc.cone.kext_nodup a ha b hb hne)
                  (fun ki hki => by
                    have hklt : (vs_sc.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat <
                        h2.cur_vars.toNat := hu_sc.cone.kext_lt ki hki
                    rw [show h2.cur_vars = h.cur_vars from rfl] at hklt
                    unfold dimacsBound at hmv_dim; omega)
                have hdiv : gl.toNat / 2 ≠ go.toNat / 2 := by
                  have hd := hvne.2.2.2.2.2.1
                  rw [← hlit, ← hoth] at hd
                  change (BitVec.ofNat 32 (2 * (vs_sc.scratch_buf[1280 + L.maxV +
                    lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2)).toNat / 2 ≠
                    (BitVec.ofNat 32 (2 * (vs_sc.scratch_buf[1280 + L.maxV +
                      other.toNat / 2]?.getD 0#32).toNat + other.toNat % 2)).toNat / 2 at hd
                  rwa [hgvl_getD, hgvo_getD, ← hgl_eq, ← hgo_eq] at hd
                have hgvl_pre : (sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD 0#32 = gv_l := by
                  rw [← hkext_all, classes_sweepKExt_get hl_maxv]; exact hgvl_getD
                have hgvo_pre :
                    (sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD 0#32 = gv_o := by
                  rw [← hkext_all, classes_sweepKExt_get ho_maxv]; exact hgvo_getD
                have hent1 : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [gl.toNat, (go ^^^ 1#32).toNat]) := by
                  have h1 := hc0_ent
                  change (cnfOfClauses F_cur).EntailsClause (cnfClause
                    [2 * ((sweepKExt L vs.scratch_buf)[lit.toNat / 2]?.getD 0#32).toNat +
                       lit.toNat % 2,
                     2 * ((sweepKExt L vs.scratch_buf)[other.toNat / 2]?.getD 0#32).toNat +
                       (other.toNat ^^^ 1) % 2]) at h1
                  rw [hgvl_pre, hgvo_pre, classes_go_xor1_eq gv_o other hgvo_30, ← hgo_eq] at h1
                  have hgl_n : gl.toNat = 2 * gv_l.toNat + lit.toNat % 2 := by
                    dsimp only [gl]; rw [hgl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rwa [← hgl_n] at h1
                have hent2 : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(gl ^^^ 1#32).toNat, go.toNat]) := by
                  have h2c := (coneModelSet_unsat_bin (hunsat2 rfl)).2
                  have hkext_3 : sweepKExt L scr3 = sweepKExt L vs.scratch_buf :=
                    classes_kext_eq_of_pre hpre3
                  have hl_div : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := by
                    rw [show lit.toNat = 2 * (lit.toNat / 2) + lit.toNat % 2 by omega,
                      nat_xor1_lit2 _ _ (Nat.mod_lt _ (by decide))]; omega
                  have ho_div2 : ((other ^^^ 1#32).toNat ^^^ 1) / 2 = other.toNat / 2 := by
                    rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                  have hox1 : ((other ^^^ 1#32).toNat ^^^ 1) % 2 = other.toNat % 2 := by
                    rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                  have hgo_n : go.toNat = 2 * gv_o.toNat + other.toNat % 2 := by
                    dsimp only [go]; rw [hgo_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  change (cnfOfClauses F_cur).EntailsClause (cnfClause
                    [2 * ((sweepKExt L scr3)[(lit.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                       (lit.toNat ^^^ 1) % 2,
                     2 * ((sweepKExt L scr3)[((other ^^^ 1#32).toNat ^^^ 1) / 2]?.getD
                       0#32).toNat + ((other ^^^ 1#32).toNat ^^^ 1) % 2]) at h2c
                  rw [hkext_3, hl_div, ho_div2, hgvl_pre, hgvo_pre, hox1, ← hgo_n,
                    classes_go_xor1_eq gv_l lit hgvl_30, ← hgl_eq] at h2c
                  exact h2c
                have hm_sc_s := hm_sc; fbox_ctx hb_sc := [hm_sc]
                rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_sc_s
                focus_slice [.scratch_buf] at hm_sc_s
                try (rw [ArrVals.get_set_self] at hm_sc_s)
                try (dsimp only [ArrVals.get, id] at hm_sc_s)
                have h2_scr : h2.scratch_buf = h.scratch_buf := rfl
                rw [h2_scr] at hm_sc_s
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [← hk_eq]
                    have hbp := classes_applyBinPair_wp (steps1 := steps1) (lit := lit)
                      (other := other) (third := third) (c1_off := c0_off - c1_cnt)
                      E hu_sc hpt_sc hpart3
                      (hsig_sc.symm ▸ hlit) (hsig_sc.symm ▸ hoth) (hsig_sc.symm ▸ hthird)
                      hgl_lt hgo_lt hdiv hc0_sc hc1_off_bd hent1 hent2 hb_sc.elim J_after hJ_after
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
    rw [Blocks.get_here]
    let L := kittenLayoutOfCap h.scratch_cap.toNat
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
    have hl15 : L.k6Base + 15 < vs.scratch_buf.length := by dsimp only [L] at hkb25 ⊢; omega
    have hla0 : L.k6Base + Ek.oAssump < vs.scratch_buf.length := by
      dsimp only [L, Ek] at hla1 ⊢; omega
    have hla1' : L.k6Base + Ek.oAssump + 1 < vs.scratch_buf.length := hla1
    rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_1; focus_slice [.scratch_buf] at hm_1
    try (rw [ArrVals.get_set_self] at hm_1)
    try (dsimp only [ArrVals.get, id] at hm_1)
    rw [hk_eq, hass_eq]
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m_s3 _ _ _ hm_s3
        (try (fold_pk at hm_s3); try (fold_pk at hm_s3); try (fold_pk at hm_s3)
         try (fold_pk at hm_s3); try (fold_pk at hm_s3)
         unfocus_slice at hm_s3
         try (rw [wsAt_eq_arrSet] at hm_s3)
         try (dsimp only [SetLens.set, arrSetLens, id] at hm_s3))
        rw [show L.k6Base + Ek.oAssump + 1 = L.k6Base + (Ek.oAssump + 1) by omega] at hm_s3
        refine classes_solve_wp (R := R) E.hSolve hu3 hass3 (by framecalc) _
          fun d1 fuel1 gu1 scr1_out m1_s hu1 hd1 hkext1 hunsat1 hm1_s => ?_
        have hvs1_simp : ((vs.set .scratch_buf scr3).set .glue_used gu1).set .scratch_buf scr1_out =
            (vs.set .glue_used gu1).set .scratch_buf scr1_out := by cases vs; rfl
        rw [hvs1_simp] at hu1 hm1_s
        let h1 := h.set_fuel fuel1
        let vs1 := (vs.set .glue_used gu1).set .scratch_buf scr1_out
        have hpt1 := classesPtrs_congr (h' := h1) hpt rfl
        rcases hd1 with rfl | rfl | rfl
        · sym => fsteps_nogrp; ftactic => exact hJ_ret h1 vs1 part_n neq m1_s hu1 hpt1 hm1_s
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine classes_refine_wp E.hRefine hu1 hm1_s _ fun pn_r vs_r m_r hu_r hm_r => ?_
              sym => fsteps_nogrp; ftactic => exact hJ_lp h1 vs_r pn_r neq m_r hu_r hpt1 hm_r
        · have hscr1_len : scr1_out.length = h.scratch_cap.toNat :=
            hu1.lens .scratch_buf (by decide)
          have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
          have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
          have hw1 := classes_ks_hdr_words hL (hscr1_len.trans hL_scr.symm)
          have hkb25' : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 25 ≤
              vs.scratch_buf.length := hkb25
          have hl14 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 14 < scr1_out.length := by
            omega
          have hm1_s2 := hm1_s; fbox_ctx hb1 := [hm1_s]
          rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm1_s2
          focus_slice [.scratch_buf] at hm1_s2
          try (rw [ArrVals.get_set_self] at hm1_s2)
          try (dsimp only [ArrVals.get, id] at hm1_s2)
          rw [show h1.scratch_buf = h.scratch_buf from rfl] at hm1_s2
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← hk_eq, ← hass_eq]
              have h14_eq : scr1_out[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 14]'hl14 =
                  (kittenStateOfScratch L scr1_out).acap :=
                Option.some.inj (by have h0 := hw1.2.1; rwa [List.getElem?_eq_getElem hl14] at h0)
              refine classes_saveCore_wp E.hSaveCore hu1
                (by rw [h14_eq, show vs1.scratch_buf = scr1_out from rfl]; exact Nat.le_refl _)
                hb1.elim _ fun c0_cnt scr_sc0 m_sc0 hu_sc0 hc0_le hacap_sc0 hkext_sc0 halen_sc0
                  hm_sc0 => ?_
              have hvs_sc0_simp : vs1.set .scratch_buf scr_sc0 =
                  (vs.set .glue_used gu1).set .scratch_buf scr_sc0 := by cases vs; rfl
              rw [hvs_sc0_simp] at hu_sc0 hm_sc0
              let c0_off := scr1_out[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 14]'hl14 -
                c0_cnt
              have hc0_off_nat : c0_off.toNat =
                  (scr1_out[(kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 14]'hl14).toNat -
                    c0_cnt.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc0_le)
              have hc0_bd0 : c0_off.toNat + c0_cnt.toNat ≤
                  (kittenStateOfScratch (kittenLayoutOfCap h1.scratch_cap.toNat)
                    ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).scratch_buf).acap.toNat := by
                rw [show ((vs.set .glue_used gu1).set .scratch_buf scr_sc0).scratch_buf = scr_sc0 by
                    simp only [arrset_simp],
                  hacap_sc0, show h1.scratch_cap = h.scratch_cap from rfl,
                  show vs1.scratch_buf = scr1_out from rfl, hc0_off_nat, h14_eq]
                rw [h14_eq] at hc0_le; dsimp only [L] at hc0_le ⊢; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                    (fun scr_sc m_sc =>
                      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h1
                        ((vs.set .glue_used gu1).set .scratch_buf scr_sc) part_n neq ∧
                      (kittenStateOfScratch L scr_sc).acap =
                        (kittenStateOfScratch L scr1_out).acap ∧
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
                              .scratch_buf scrF = (vs.set .glue_used gu1).set .scratch_buf scrF :=
                            by cases vs; rfl
                          rw [hvsF] at huF hmF
                          exact hJflt scrF mF ⟨huF, hacF.trans hacap_sc0,
                            hkxF.trans hkext_sc0, hmF⟩)
                  rintro _ scr_sc m_sc ⟨hu_sc, hacap_sc, hkext_sc, hm_sc⟩
                  rw [Blocks.get_here]
                  let vs_sc := (vs.set .glue_used gu1).set .scratch_buf scr_sc
                  have hpt_sc := classesPtrs_congr (h' := h1) hpt rfl
                  have hsc_len : scr_sc.length = h.scratch_cap.toNat :=
                    hu_sc.lens .scratch_buf (by decide)
                  have hl11_sc :
                      (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 11 < scr_sc.length := by
                    omega
                  have hm_sc_s := hm_sc; fbox_ctx hb_sc := [hm_sc]
                  rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_sc_s
                  focus_slice [.scratch_buf] at hm_sc_s
                  try (rw [ArrVals.get_set_self] at hm_sc_s)
                  try (dsimp only [ArrVals.get, id] at hm_sc_s)
                  rw [show h1.scratch_buf = h.scratch_buf from rfl] at hm_sc_s
                  rw [hk_eq]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hJ_lp h1 vs_sc part_n neq m_sc hu_sc hpt_sc hb_sc.elim
                    · ftactic =>
                        refine wp_join_group (fun _ m2 => m2 = m_sc) ?_ ?_
                        · intro _ ⟨rem2, _⟩ m2 hm2
                          rcases hm2 with rfl
                          rw [Blocks.get_here, ← hk_eq]
                          have hc0_bd : c0_off.toNat + c0_cnt.toNat ≤
                              (kittenStateOfScratch (kittenLayoutOfCap h1.scratch_cap.toNat)
                                vs_sc.scratch_buf).acap.toNat := by
                            rw [show vs_sc.scratch_buf = scr_sc from rfl,
                              show h1.scratch_cap = h.scratch_cap from rfl,
                              show (kittenStateOfScratch L scr_sc).acap =
                                (kittenStateOfScratch L scr1_out).acap from hacap_sc,
                              hc0_off_nat, h14_eq]
                            rw [h14_eq] at hc0_le; dsimp only [L] at hc0_le ⊢; omega
                          have hsig_sc : vs_sc.sim_sig = vs.sim_sig := by
                            dsimp only [vs_sc]; simp only [arrset_simp]
                          let ws := sweepKExt (kittenLayoutOfCap h1.scratch_cap.toNat)
                            vs_sc.scratch_buf
                          have hc0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
                              [2 * (ws[lit.toNat / 2]?.getD 0#32).toNat + lit.toNat % 2,
                               2 * (ws[other.toNat / 2]?.getD 0#32).toNat +
                                 (other.toNat ^^^ 1) % 2]) := by
                            have h2c := (coneModelSet_unsat_bin (hunsat1 rfl)).2
                            have hkext_all : sweepKExt L scr_sc = sweepKExt L scr3 :=
                              (show sweepKExt L scr_sc = sweepKExt L scr1_out from
                                hkext_sc).trans hkext1
                            have hlx_div : ((lit ^^^ 1#32).toNat ^^^ 1) / 2 = lit.toNat / 2 := by
                              rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                            have hlx_mod : ((lit ^^^ 1#32).toNat ^^^ 1) % 2 = lit.toNat % 2 := by
                              rw [bv32_lit_xor1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                            have ho_div : (other.toNat ^^^ 1) / 2 = other.toNat / 2 := by
                              rw [show other.toNat = 2 * (other.toNat / 2) + other.toNat % 2 by
                                omega, nat_xor1_lit2 _ _ (Nat.mod_lt _ (by decide))]; omega
                            change (cnfOfClauses F_cur).EntailsClause (cnfClause
                              [2 * ((sweepKExt L scr_sc)[lit.toNat / 2]?.getD 0#32).toNat +
                                 lit.toNat % 2,
                               2 * ((sweepKExt L scr_sc)[other.toNat / 2]?.getD 0#32).toNat +
                                 (other.toNat ^^^ 1) % 2])
                            rw [hkext_all]
                            change (cnfOfClauses F_cur).EntailsClause (cnfClause
                              [2 * ((sweepKExt L scr3)[((lit ^^^ 1#32).toNat ^^^ 1) / 2]?.getD
                                 0#32).toNat + ((lit ^^^ 1#32).toNat ^^^ 1) % 2,
                               2 * ((sweepKExt L scr3)[(other.toNat ^^^ 1) / 2]?.getD 0#32).toNat +
                                 (other.toNat ^^^ 1) % 2]) at h2c
                            rw [hlx_div, hlx_mod, ho_div] at h2c
                            exact h2c
                          exact classes_solve2_wp E hu_sc hpt_sc hpart3
                            (hsig_sc.symm ▸ hlit) (hsig_sc.symm ▸ hoth) (hsig_sc.symm ▸ hthird)
                            hc0_bd hc0_ent hb_sc.elim J_ret J_lp J_after hJ_ret hJ_lp hJ_after
                        · intro Jr2 hJr2
                          sym => fsteps_nogrp <;> ftactic => rfl
  · intro Jr1 hJr1
    exact classes_rem_wp hu hpt hm Jr1 fun rem => hJr1 (rem, ()) m rfl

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
  unfold swClsPopOtherSub
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨p, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact hJ_after vs' p m' hu' hm'
  · intro Ja hJa
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hth_eq : third = 0xFFFFFFFF#32 := by grind
          have hpop : part_n.toNat = 3 ∨
              (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
            by_cases h3 : part_n = 3#32
            · exact Or.inl (by rw [h3]; rfl)
            · have hth : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                rw [hthird]; simp only [h3, ↓reduceIte]
              exact Or.inr (hth ▸ hth_eq)
          have hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs (part_n - 3#32) neq := by
            have heq : (part_n - 3#32).toNat = part_n.toNat - 3 := by grind
            have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
              (sweepPartU32Ok_pop3 hp_u32 hpart3 hpop)
            rw [swpPackU32List_unpack] at hpok
            exact { hu with part_ok := by rw [heq]; exact hpok }
          sym => fsteps_nogrp; ftactic => exact ⟨vs, hu', hm⟩
      · ftactic =>
          have hth_ne' : third ≠ 0xFFFFFFFF#32 := by grind
          have hne3 : part_n ≠ 3#32 := fun c =>
            hth_ne' (by rw [c] at hthird; simpa only [↓reduceIte] using hthird)
          have hpart4 : 4 ≤ part_n.toNat := by grind
          have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠
              0xFFFFFFFF#32 := by
            have : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
              rw [hthird]; simp only [hne3, ↓reduceIte]
            exact this ▸ hth_ne'
          have hpn_le := hp_u32.1
          have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
            rw [swpUnpackU64List_length, hsig_len]
          have hidx_bd : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length := by omega
          rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
            (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_s _ _ _ hm_s
              fold_pk at hm_s
              let part' := (swpUnpackU64List vs.sim_sig).set (part_n.toNat - 2) 0xFFFFFFFF#32
              have hok' := sweepPartU32Ok_drop_last1 hp_u32 hpart4 hth_ne (by omega)
              have hdst_eq : (part_n - 1).toNat = part_n.toNat - 1 := by grind
              refine ⟨vs.set .sim_sig (swpPackU32List part'), ?_⟩
              exact classes_part_upd_inv hu (part_u32' := part')
                (by dsimp only [part']; rw [List.length_set, hlen_u32])
                (by rw [hdst_eq]; exact hok')
                (by dsimp only [part']; framecalc)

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
  unfold swClsPopLitSub
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
  have hmv_dim := hu.bounds.dense.max_vars_lt
  refine wp_join_group (fun p m' => ∃ vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' p.1 neq ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pc, _⟩ m' ⟨vs', hu', hm'⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact hJ_cont vs' pc m' hu' hm'
  · intro Jc hJc
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hth_eq : third = 0xFFFFFFFF#32 := by grind
          have hpop : part_n.toNat = 3 ∨
              (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 = 0xFFFFFFFF#32 := by
            by_cases h3 : part_n = 3#32
            · exact Or.inl (by rw [h3]; rfl)
            · have hth : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                rw [hthird]; simp only [h3, ↓reduceIte]
              exact Or.inr (hth ▸ hth_eq)
          have hu' : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs (part_n - 3#32) neq := by
            have heq : (part_n - 3#32).toNat = part_n.toNat - 3 := by grind
            have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
              (sweepPartU32Ok_pop3 hp_u32 hpart3 hpop)
            rw [swpPackU32List_unpack] at hpok
            exact { hu with part_ok := by rw [heq]; exact hpok }
          sym => fsteps_nogrp; ftactic => exact ⟨vs, hu', hm⟩
      · ftactic =>
          have hth_ne' : third ≠ 0xFFFFFFFF#32 := by grind
          have hne3 : part_n ≠ 3#32 := fun c =>
            hth_ne' (by rw [c] at hthird; simpa only [↓reduceIte] using hthird)
          have hpart4 : 4 ≤ part_n.toNat := by grind
          have hth_ne : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 ≠
              0xFFFFFFFF#32 := by
            have : third = (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
              rw [hthird]; simp only [hne3, ↓reduceIte]
            exact this ▸ hth_ne'
          have hpn_le := hp_u32.1
          have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
            rw [swpUnpackU64List_length, hsig_len]
          have hid3 : part_n.toNat - 3 < (swpUnpackU64List vs.sim_sig).length := by omega
          have hid2 : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length := by omega
          rw [sweepClasses_carve_sig h vs, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
            (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_s _ _ _ hm_s
              fold_pk at hm_s; fold_pk at hm_s
              let part' := ((swpUnpackU64List vs.sim_sig).set (part_n.toNat - 3) other).set
                (part_n.toNat - 2) 0xFFFFFFFF#32
              have hok' := sweepPartU32Ok_replace_drop1 hp_u32 hpart4 hth_ne (Or.inr hoth)
                (by omega) (by omega)
              have hdst_eq : (part_n - 1).toNat = part_n.toNat - 1 := by grind
              refine ⟨vs.set .sim_sig (swpPackU32List part'), ?_⟩
              exact classes_part_upd_inv hu (part_u32' := part')
                (by dsimp only [part']; rw [List.length_set, List.length_set, hlen_u32])
                (by rw [hdst_eq]; exact hok')
                (by dsimp only [part']; framecalc)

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
    rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hJ_cont h' vs' pn nq m' hu' hpt' hm'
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
      obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt
        (hu.lens .scratch_buf (by decide)) hpt
      have h18 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 18 < vs.scratch_buf.length := by
        omega
      have hoth_lt : other.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hoth ▸ (classes_part_m3_m2_lt (sweepPartStackOk_to_u32 hu.part_ok) hpart3).2
      have hm_s := hm; fbox_ctx hb_m := [hm]
      rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_s; focus_slice [.scratch_buf] at hm_s
      try (rw [ArrVals.get_set_self] at hm_s)
      try (dsimp only [ArrVals.get, id] at hm_s)
      rw [hk_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine classes_flip_wp E.hFlip hu hoth_lt hb_m.elim _ fun ok vs' m' hu' hsig' hm' => ?_
            dsimp only
            cases ok
            · sym => fsteps_nogrp; ftactic => exact ⟨vs', hu', hsig', hm'⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact classes_pop_other_wp hu' hpart3 (hsig' ▸ hthird) hm' J_after
                    fun vs'' pn'' m'' hu'' hm'' => hJ_after (pn'', neq, ()) m''
                      ⟨h, vs'', hu'', hpt, hm''⟩
        · ftactic => exact ⟨vs, hu, rfl, hb_m.elim⟩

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
  rw [swClsJthBody_decomp]
  have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
  refine wp_join_group (fun pa m' => ∃ h' vs',
      ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' vs' pa.1 pa.2.1 ∧
      ClassesPtrs h₀ h' vs₀ k assump k_ext ∧
      (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m') ?_ ?_
  · rintro _ ⟨pn, nq, _⟩ m' ⟨h', vs', hu', hpt', hm'⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact hJ_lp h' vs' pn nq m' hu' hpt' hm'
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
      obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hu.cone.scr_ge hu.bounds.scratch_cap_lt
        (hu.lens .scratch_buf (by decide)) hpt
      have h18 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 18 < vs.scratch_buf.length := by
        omega
      have hlit_lt : lit.toNat < 2 * (kittenStateOfScratch
          (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat :=
        hlit ▸ (classes_part_m3_m2_lt hp_u32 hpart3).1
      have hm_s := hm; fbox_ctx hb_m := [hm]
      rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_s; focus_slice [.scratch_buf] at hm_s
      try (rw [ArrVals.get_set_self] at hm_s)
      try (dsimp only [ArrVals.get, id] at hm_s)
      rw [hk_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine classes_flip_wp E.hFlip hu hlit_lt hb_m.elim _ fun ok vs' m' hu' hsig' hm' => ?_
            dsimp only
            cases ok
            · sym => fsteps_nogrp; ftactic => exact ⟨vs', hu', hsig', hm'⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  exact classes_pop_lit_wp hu' hpart3 (hsig' ▸ hoth) (hsig' ▸ hthird) hm' J_cont
                    fun vs'' pn'' m'' hu'' hm'' =>
                      hJ_cont (pn'', neq, ()) m'' ⟨h, vs'', hu'', hpt, hm''⟩
        · ftactic => exact ⟨vs, hu, rfl, hb_m.elim⟩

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
        have hpok := sweepPartStackOk_of_u32 (by rw [swpUnpackU64List_length]; omega)
          (sweepPartU32Ok_zero ks_nv h.max_vars.toNat (swpUnpackU64List vs.sim_sig))
        rw [swpPackU32List_unpack] at hpok
        exact hJ_ret h vs 0#32 neq m { hu with part_ok := hpok } hpt hm
    · ftactic =>
        have hp_u32 := sweepPartStackOk_to_u32 hu.part_ok
        have hpart3 : 3 ≤ part_n.toNat := by grind
        have hpn_le := hp_u32.1
        have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hu.lens .sim_sig (by decide)
        have hmv_dim := hu.bounds.dense.max_vars_lt
        have hlen_u32 : (swpUnpackU64List vs.sim_sig).length = 2 * h.max_vars.toNat := by
          rw [swpUnpackU64List_length, hsig_len]
        have hbd3 : part_n.toNat - 3 < (swpUnpackU64List vs.sim_sig).length := by omega
        have hbd2 : part_n.toNat - 2 < (swpUnpackU64List vs.sim_sig).length := by omega
        have hm_p := hm; fbox_ctx hb_m := [hm]
        rw [arrSet_eq_wsAt _ _ sweepClassesArrs_nodup] at hm_p; focus_slice [.sim_sig] at hm_p
        try (rw [ArrVals.get_set_self] at hm_p)
        try (dsimp only [ArrVals.get, id] at hm_p)
        rw [array64_eq_array, swp_array_i64_eq_i32_unpack h.sim_sig vs.sim_sig
          (by rw [hsig_len]; unfold dimacsBound at hmv_dim; omega)] at hm_p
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
                    exact ⟨by split <;> first | rfl | exact absurd hp3 ‹_›, rfl⟩
                · ftactic =>
                    have hne3 : part_n ≠ 3#32 := ‹part_n ≠ 3#32›
                    have hpart4 : 4 ≤ part_n.toNat := by grind
                    have hbd4 : part_n.toNat - 4 < (swpUnpackU64List vs.sim_sig).length := by omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have h4eq' : (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]'hbd4 =
                            (swpUnpackU64List vs.sim_sig)[part_n.toNat - 4]?.getD 0#32 := by
                          rw [List.getElem?_eq_getElem hbd4, Option.getD_some]
                        exact ⟨by split <;> first | exact absurd ‹_› hne3 | exact h4eq', rfl⟩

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
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact classes_finish_post E hu'' pr h12 h1 h20 hm''
  · intro Jr hJr
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inr rfl, fun c => absurd c (by decide),
            fun _ => by grind, hm'⟩
      · ftactic =>
          exact ⟨h', vs', pn', nq', hu', Or.inl rfl, fun _ => by grind,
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
      sym => fsteps_nogrp; ftactic => exact hJ_lp (rbit_in, 0#32, steps0, h, vs) m ⟨hu, hpt, hm⟩
    · rintro J_lp ⟨pn, nq, steps, h', vs'⟩ m' ⟨hu', hpt', hm'⟩ ih
      rw [Blocks.get_here]; dsimp only
      let L := kittenLayoutOfCap h'.scratch_cap.toNat
      have hscr_ge := hu'.cone.scr_ge; have hcap_lt := hu'.bounds.scratch_cap_lt
      have hscr_len : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
        hu'.lens .scratch_buf (by decide)
      have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
      have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
      obtain ⟨hkb25, hk_eq, _⟩ := classes_k_ptrs_ofNat hscr_ge hcap_lt hscr_len hpt'
      have h11 : L.k6Base + 11 < vs'.scratch_buf.length := by dsimp only [L] at hkb25 ⊢; omega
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
              have hpos : 0 < steps.toNat := by
                have h0 := ‹(0 : BitVec 32).toNat < steps.toNat›
                rwa [show (0 : BitVec 32).toNat = 0 from rfl] at h0
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega))]
              rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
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
  have c1280 : ((1280 : BitVec 32)).toNat = 1280 := rfl
  have c32 : ((32 : BitVec 32)).toNat = 32 := rfl
  have c9 : ((9 : BitVec 32)).toNat = 9 := rfl
  have c4 : ((4 : BitVec 64)).toNat = 4 := rfl
  have c4' : (4#64).toNat = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; apply BitVec.eq_of_toNat_eq
    have hm1 : maxV * 2 ^ 1 < 2 ^ 32 := by omega
    have hm2 : 1280 + maxV * 2 ^ 1 < 2 ^ 32 := by omega
    have hm2_64 : 1280 + maxV * 2 ^ 1 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, hmv, c1280, c4,
      Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm2_64]; omega
  · congr 1; apply BitVec.eq_of_toNat_eq
    have hm3 : 1280 + 2 * maxV < 2 ^ 32 := by omega
    have hm3_64 : 1280 + 2 * maxV < 2 ^ 64 := by omega
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, c4',
      Nat.mod_eq_of_lt hm3, Nat.mod_eq_of_lt hm3_64]; omega
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h9 : 9 * kmv.toNat < 2 ^ 32 := by omega
    have h32 : 32 + 9 * kmv.toNat < 2 ^ 32 := by omega
    have h32_64 : 32 + 9 * kmv.toNat < 2 ^ 64 := by omega
    have hsum : 1280 + 2 * maxV + (32 + 9 * kmv.toNat) < 2 ^ 32 := by omega
    have hsum_64 : 1280 + 2 * maxV + (32 + 9 * kmv.toNat) < 2 ^ 64 := by omega
    have hk4 : 4 * (1280 + 2 * maxV) < 2 ^ 64 := by omega
    have ha4 : (32 + 9 * kmv.toNat) * 4 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      c32, c9, c4, c4', Nat.mod_eq_of_lt h9, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h32_64,
      Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hsum_64, Nat.mod_eq_of_lt hk4, Nat.mod_eq_of_lt ha4]
    omega
  · congr 1; apply BitVec.eq_of_toNat_eq
    have hm4 : 1280 + maxV < 2 ^ 32 := by omega
    have hm4_64 : 1280 + maxV < 2 ^ 64 := by omega
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hmv,
      c1280, c4, c4', Nat.mod_eq_of_lt hm4, Nat.mod_eq_of_lt hm4_64]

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
  unfold Func.wp; rw [swClsTop_eq]
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hscr_ge := hcone.scr_ge; have hcap_lt := hkhdr.1.scratch_cap_lt
  have hL := kittenLayoutOfCap_valid hscr_ge hcap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  have hmv_bds := sweep_maxV_bounds hscr_ge
  have hmv_le : L.maxV ≤ 8192 := hmv_bds.2.1
  have hmv_pos : 512 ≤ L.maxV := hL.1
  have hmv_toNat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  have hmv32 : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmv_toNat]
    have : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl; omega
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    rw [hmv32]; intro he; have : L.mv32.toNat = 0 := congrArg BitVec.toNat he; omega
  have hnv_le32 : ¬ (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 < nv := by
    rw [hmv32]; intro hlt; have h1 : L.mv32.toNat < nv.toNat := hlt
    have h2 : nv.toNat ≤ L.maxV := hcone.nv_le_maxV; omega
  obtain ⟨hkb_scr, hkb_len, hkb32⟩ := classes_k6Base_lt hscr_ge hcap_lt
  have hl21 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 21 < vs.scratch_buf.length := by
    omega
  have hl24 : (kittenLayoutOfCap h.scratch_cap.toNat).k6Base + 24 < vs.scratch_buf.length := by
    omega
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
          dsimp only
          rw [hmv32, hk_ofnat]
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
