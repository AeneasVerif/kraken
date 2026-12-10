/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Loop & Branch WP Proofs for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsLoops`)

Extracts the binary-watch rewrite branch (`rb_bin_step`), the post-scan trim/push/oom phase
(`rb_post_scan`), and the final clear/defrag/emit/propagate phase (`rb_final`) directly from
`kissat_substitute_binaries_body` via `c0_subexpr!` and proves them via `StateLens`
(`c0_arr_set_lens!`), `LoopTactic`, `normIdx`/`foldPk`, and `c0_grind`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 1. `h0`-Anchored Spatial View, `StateLens` Workspace & Common Helpers -/

/-- `8`-array + `M6HdrExt` + `rbScanRest` spatial predicate with `h0`-anchored array pointers
so every array step inside the scan/clear/trim/push loops matches syntactically. -/
public abbrev RbScanMem0 (F : SubstExtraFrame) (hp : BitVec 64) (ext : List (BitVec 64))
    (h0 h_out h1 : FullHdr) (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i8) h0.lit_mark vs1.lit_mark ⋆
  array (t := i32) h0.watch_vec vs1.watch_vec ⋆ array (t := i32) h0.repr vs1.repr ⋆
  array (t := i32) h0.watch_stk vs1.watch_stk ⋆ array (t := i32) h0.wsort vs1.wsort ⋆
  array (t := i32) h0.shrink_stk vs1.shrink_stk ⋆
  array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆
  array (t := i32) h0.flags vs1.flags ⋆
  array64 (hp - 2304#64) ext ⋆ ArrSet h_out rbScanRest vs1 ⋆ F hp h_out ⋆ R

public theorem rb_open_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr}
    (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RbHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h1 ext substBinsArrs vs ⋆ F hp h1 ⋆ R) m) :
    RbScanMem0 F hp ext h0 h_out h1 vs R m := by
  have hm1 := rb_open_scan hF heq hm
  have h1 : h_out.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr0.cfg
  have h2 : h_out.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr0.cfg
  have h3 : h_out.repr = h0.repr := congrArg FullHdrCfg.repr hfr0.cfg
  have h4 : h_out.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr0.cfg
  have h5 : h_out.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr0.cfg
  have h6 : h_out.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr0.cfg
  have h7 : h_out.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hfr0.cfg
  have h8 : h_out.flags = h0.flags := congrArg FullHdrCfg.flags hfr0.cfg
  unfold RbScanOpen at hm1; unfold RbScanMem0
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at hm1; exact hm1

public theorem rb_close_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr}
    (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RbHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    (SubstM6Mem hp h1 ext substBinsArrs vs ⋆ F hp h1 ⋆ R) m := by
  have h1 : h_out.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr0.cfg
  have h2 : h_out.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr0.cfg
  have h3 : h_out.repr = h0.repr := congrArg FullHdrCfg.repr hfr0.cfg
  have h4 : h_out.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr0.cfg
  have h5 : h_out.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr0.cfg
  have h6 : h_out.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr0.cfg
  have h7 : h_out.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hfr0.cfg
  have h8 : h_out.flags = h0.flags := congrArg FullHdrCfg.flags hfr0.cfg
  unfold RbScanMem0 at hm
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8] at hm
  exact rb_close_scan hF heq hm

public theorem rb_arrSet_scanRest_lm {h_out : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)} :
    ArrSet h_out rbScanRest { vs with lit_mark := lm } = ArrSet h_out rbScanRest vs := by
  arr_congr

public theorem rb_arrSet_scanRest_wv {h_out : FullHdr} {vs : ArrVals} {wv : List (BitVec 32)} :
    ArrSet h_out rbScanRest { vs with watch_vec := wv } = ArrSet h_out rbScanRest vs := by
  arr_congr

c0_arr_set_lens!

private abbrev rbLens (h0 : FullHdr) :=
  arrSetLens h0 substBinsArrs substBinsArrs_nodup

private def RbWsMem (F : SubstExtraFrame) (hp : BitVec 64) (ext : List (BitVec 64))
    (h0 h_out h1 : FullHdr) (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ Ws.At (rbLens h0).toStateLens vs1 ⋆
    array64 (hp - 2304#64) ext ⋆ F hp h_out ⋆ R

local macro "rb_focus " t:term " at " h:ident : tactic =>
  `(tactic| (unfold RbWsMem at $h:ident; dsimp only [FullHdr.At] at $h:ident;
             focus_slice $t at $h:ident; dsimp only [ArrVals.get] at $h:ident))

local macro "rb_unfocus " "at " h:ident : tactic =>
  `(tactic| (try fold_pk at $h:ident; try fold_pk at $h:ident;
             try fold_pk at $h:ident; try fold_pk at $h:ident;
             unfocus_slice at $h:ident;
             try dsimp only [SetLens.set, ArrVals.set, id] at $h:ident))

private theorem rb_scanMem0_to_ws {F : SubstExtraFrame} {hp : BitVec 64}
    {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    RbWsMem F hp ext h0 h_out h1 vs R m := by
  unfold RbWsMem; rw [wsAt_eq_arrSet]
  rw [ArrSet.carve (as := substBinsArrs) rbScanArrs (by decide) substBinsArrs_nodup (by decide)]
  simp only [rbScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  unfold RbScanMem0 at hm; rw [ArrSet.congr_hdr hfr0.cfg.symm] at hm
  framecalc using hm

private theorem rb_ws_to_scanMem0 {F : SubstExtraFrame} {hp : BitVec 64}
    {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbWsMem F hp ext h0 h_out h1 vs R m) :
    RbScanMem0 F hp ext h0 h_out h1 vs R m := by
  unfold RbWsMem at hm
  rw [wsAt_eq_arrSet, ArrSet.carve (as := substBinsArrs) rbScanArrs (by decide)
    substBinsArrs_nodup (by decide), ArrSet.congr_hdr hfr0.cfg] at hm
  simp only [rbScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  unfold RbScanMem0; framecalc using hm

private theorem rb_substM6_to_ws {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h1 ext substBinsArrs vs ⋆ F hp h1 ⋆ R) m) :
    RbWsMem F hp ext h0 h_out h1 vs R m := by
  unfold SubstM6Mem at hm
  rw [← hF hp h_out h1 hfr1, ArrSet.congr_hdr (DenseHdrFrame.trans hfr0 hfr1).cfg.symm,
    arrSet_eq_wsAt h0 substBinsArrs substBinsArrs_nodup] at hm
  unfold RbWsMem; framecalc using hm

private theorem rb_ws_to_substM6 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h0 h_out h1 : FullHdr}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RbWsMem F hp ext h0 h_out h1 vs R m) :
    (SubstM6Mem hp h1 ext substBinsArrs vs ⋆ F hp h1 ⋆ R) m := by
  unfold RbWsMem at hm
  rw [wsAt_eq_arrSet, ArrSet.congr_hdr (DenseHdrFrame.trans hfr0 hfr1).cfg,
    hF hp h_out h1 hfr1] at hm
  unfold SubstM6Mem; framecalc using hm

private theorem rb_wp_call {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    (P : Post bs) (hcall : Γ f as bs (vals args) m P X)
    (hcont : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (Expr.call f args k) m :=
  ⟨P, X, hcall, hcont, fun _ _ _ _ h => h⟩

private theorem rb_m6Ext_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

private theorem rb_set_oom_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substBinsArrs vs)
    (hinv : SubstRewriteInvW F0 F_cur h vs) (oom : BitVec 64) :
    let h' := h.set_oom oom
    DenseHdrFrame h h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substBinsArrs vs ∧
    SubstRewriteInvW F0 F_cur h' vs := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb' : SubstHdrBounds (h.set_oom oom) :=
    substHdrBounds_of_denseFrame hfr { hb.dense with } hb
  have hlen' : ArrLensOk (h.set_oom oom) substBinsArrs vs :=
    arrLensOk_subset_congr_hdr rfl (fun _ ha => ha) hlen
  have hinv' : SubstRewriteInvW F0 F_cur (h.set_oom oom) vs :=
    { core :=
        { witness := coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom)
            rfl rfl rfl rfl rfl rfl rfl hinv.core.witness
          cur_level_zero := hinv.core.cur_level_zero
          arena_nodup := hinv.core.arena_nodup
          dense_zero := hinv.core.dense_zero }
      lit_mark_zero := hinv.lit_mark_zero }
  exact ⟨hfr, hb', hlen', hinv'⟩

private theorem rb_push_to_outer {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c)
    (hl_lt : l < 2 * h0.cur_vars.toNat) :
    RbOuterPure F0 F_cur h0 h4 vs0 vs4 (l + 1) un :=
  have hfr := rbHdrEq_denseFrame hp.hdr_eq
  have hmv : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  ⟨hp.hdr_eq, hp.hb, hp.len, hp.inv_core, hp.wat, hp.oom_z, hp.fuel_eq, hp.alen_eq, hp.ar_eq,
   hp.repr_ok, by omega, by rw [← hmv]; exact hp.un_le,
   fun k hk => by rw [← hfr.cur_vars]; exact hp.ustk_ok k hk,
   fun x hx hnz => hp.lm_cov x (hmv ▸ hx) hnz,
   fun l' hl' => hp.cleared_below l' (by omega), hp.rest_eq⟩

private theorem rb_push_to_clear {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c) :
    RbClearLmPure F0 F_cur h0 h4 vs0 vs4 un 0 :=
  have hfr := rbHdrEq_denseFrame hp.hdr_eq
  have hmv : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  ⟨hp.hdr_eq, hp.hb, hp.len, hp.inv_core, hp.wat, hp.fuel_eq, hp.alen_eq, hp.ar_eq, hp.repr_ok,
   Nat.zero_le _, by rw [← hmv]; exact hp.un_le,
   fun k hk => by rw [← hfr.cur_vars]; exact hp.ustk_ok k hk,
   fun x hx hnz => by
     obtain ⟨k, hk, heq⟩ := hp.lm_cov x (hmv ▸ hx) hnz
     exact ⟨k, Nat.zero_le _, hk, heq⟩,
   hp.rest_eq⟩

public theorem rb_outer_to_clear {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {l un : Nat}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l un) (hge : 2 * h0.cur_vars.toNat ≤ l) :
    RbClearLmPure F0 F_cur h0 h_out vs0 vs_out un 0 ∧
    ∀ l' < 2 * h_out.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (watchOff vs_out.watch_vec l')
        (watchSize vs_out.watch_vec l') = [] :=
  have hcv : h_out.cur_vars = h0.cur_vars := (rbHdrEq_denseFrame ho.hdr_eq).cur_vars
  ⟨⟨ho.hdr_eq, ho.hb, ho.len, ho.inv_core, ho.wat, ho.fuel_eq, ho.alen_eq, ho.ar_eq, ho.repr_ok,
    Nat.zero_le _, ho.un_le, ho.ustk_ok,
    fun x hx hnz => by obtain ⟨k, hk, heq⟩ := ho.lm_cov x hx hnz; exact ⟨k, Nat.zero_le _, hk, heq⟩,
    ho.rest_eq⟩,
   fun l' hl' => ho.cleared_below l' (by rw [hcv] at hl'; omega)⟩

/-! ## 2. Sub-AST Extraction (`c0_subexpr!`) -/

c0_subexpr! computable rbBinStepSub from kissat_substitute_binaries_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group]

c0_subexpr! computable rbPostScanSub from kissat_substitute_binaries_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private c0_subexpr! rbClearOomSub from rbPostScanSub at
  [group, body 0, to_jnz, jnzF, group, body 0, to_jnz, jnzT]

c0_subexpr! computable rbFinalSub from kissat_substitute_binaries_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private c0_subexpr! rbDelBinSub from rbBinStepSub at
  [body 0, entry, body 0, entry]

/-- Exact AST of the binary-watch branch (`(w0 & PW_BIN_FLAG) != 0u`) inside the inner scan. -/
public abbrev rbBinStepAst (hp nlits l p1 q un dn : BitVec 64) (ovf : Bool)
    (rl _w0 ot : BitVec 32)
    (p_rp p_lm p_vals p_fl p_lvl cv p_ws p_ustk p_dbuf dcap ucap : BitVec 64)
    (J1 : Cont [i64, i64, .bool, i64, i64]) : Expr Val Cont [.bool] :=
  rbBinStepSub hp nlits p_rp p_lm p_vals p_fl p_lvl cv p_dbuf dcap p_ustk ucap p_ws l rl (J1, ())
    un dn ovf q p1 ot

/-- Exact AST of the post-scan phase (`p >= end`): trim loop, slice commit, `wusable`, `ovf` check,
and `kissat_push_watch` loop jumping back to the outer loop `J_out`. -/
public abbrev rbPostScanAst (hp l off_bv end_bv q un dn : BitVec 64) (ovf : Bool)
    (rl : BitVec 32) (p_wv p_ws p_lm p_ustk p_dbuf : BitVec 64)
    (J_out : Cont [i64, i64, i64, i64]) : Expr Val Cont [.bool] :=
  rbPostScanSub hp p_lm p_dbuf p_ustk (J_out, ()) p_wv p_ws l off_bv rl end_bv un dn ovf q

/-- Exact AST of the post-outer-loop tail: clear `lm`, conditional `kissat_defrag_vectors`, emit
`assign_unit` loop, `kissat_search_propagate`, and `inconsistent == 0` return. -/
public abbrev rbFinalAst (hp un p_lm p_va p_ustk : BitVec 64) : Expr Val Cont [.bool] :=
  rbFinalSub hp p_lm p_va p_ustk un

/-! ## 3. Binary-Watch Branch WP Proof (`rb_bin_step`) -/

private theorem rb_del_bin_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp l : BitVec 64} {ot : BitVec 32} {h0 h_out h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (_hmx0 : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hlen : ArrLensOk h1 substBinsArrs vs1)
    (hm : RbWsMem F hp ext h0 h_out h1 vs1 R m)
    (hJ : ∀ nb' fl' m', fl'.length = vs1.flags.length →
      RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m' →
      J () m') :
    wp Γ Q X (rbDelBinSub hp h0.values h0.flags h0.level h0.cur_vars l ot (J, ())) m := by
  have hmv1 : h1.max_vars = h0.max_vars :=
    (congrArg FullHdrCfg.max_vars hfr1.cfg).trans (congrArg FullHdrCfg.max_vars hfr0.cfg)
  have hval_len : vs1.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .values (by decide)
  have hlvl_len : vs1.level.length = h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .level (by decide)
  have hfl_len : vs1.flags.length = h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .flags (by decide)
  have hid : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
  sym =>
    fsteps_nogrp
    · ftactic =>
        fjoin0! (fun m_nb => ∃ nb',
          RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') vs1 R m_nb)
        · rename_i m_nb nb' hm_nb
          fjoin0! (fun m1 => ∃ fl1, fl1.length = vs1.flags.length ∧
            RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl1 } R m1)
          · rename_i m1 fl1 hfl1 hm1
            fjoin0! (fun m2 => ∃ fl2, fl2.length = vs1.flags.length ∧
              RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl2 } R m2)
            · rename_i m2 fl2 hfl2 hm2
              sym => fsteps_nogrp; ftactic => exact hJ nb' fl2 m2 hfl2 hm2
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hot_cv : (ot >>> 1#32).toNat < h0.cur_vars.toNat := by c0_grind
                    have hot_va : ot.toNat < vs1.values.length := by rw [hval_len]; omega
                    have hot_fl : (ot >>> 1#32).toNat < fl1.length := by
                      rw [hfl1, hfl_len]; omega
                    have hot_lv : (ot >>> 1#32).toNat < vs1.level.length := by
                      rw [hlvl_len]; omega
                    fjoin0 (fun m_b => m_b = m1)
                    · rename_i m_b hm_b
                      subst hm_b
                      have hm_f := hm1
                      rb_focus .flags at hm_f
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i hm_f'
                          rb_unfocus at hm_f'
                          refine ⟨fl1.set (ot.toNat / 2) (fl1[ot.toNat / 2] ||| 16#32),
                            by simp [hfl1], by unfold RbWsMem; framecalc using hm_f'⟩
                    · have hm_f := hm1
                      rb_focus [.values, .level] at hm_f
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                        · ftactic => exact ⟨fl1, hfl1, hm1⟩
                · ftactic => exact ⟨fl1, hfl1, hm1⟩
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hl_cv : (l >>> 1#64).toNat < h0.cur_vars.toNat := by c0_grind
                  have hl_va : l.toNat < vs1.values.length := by rw [hval_len]; omega
                  have hl_fl : (l >>> 1#64).toNat < vs1.flags.length := by
                    rw [hfl_len]; omega
                  have hl_lv : (l >>> 1#64).toNat < vs1.level.length := by
                    rw [hlvl_len]; omega
                  fjoin0 (fun m_b => m_b = m_nb)
                  · rename_i m_b hm_b
                    subst hm_b
                    have hm_f := hm_nb
                    rb_focus .flags at hm_f
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm_f'
                        rb_unfocus at hm_f'
                        refine ⟨vs1.flags.set (l.toNat / 2) (vs1.flags[l.toNat / 2] ||| 16#32),
                          by simp, by unfold RbWsMem; framecalc using hm_f'⟩
                  · have hm_f := hm_nb
                    rb_focus [.values, .level] at hm_f
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
                      · ftactic => exact ⟨vs1.flags, rfl, hm_nb⟩
              · ftactic => exact ⟨vs1.flags, rfl, hm_nb⟩
        · have hm_h := hm
          unfold RbWsMem at hm_h; dsimp only [FullHdr.At] at hm_h
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨h1.num_binary - 1#64, by unfold RbWsMem; framecalc⟩
            · ftactic => exact ⟨h1.num_binary, by rw [hid]; exact hm⟩
    · ftactic => exact hJ h1.num_binary vs1.flags m rfl (by rw [hid]; exact hm)

/-- WP proof for the binary-watch case (`(w0 & PW_BIN_FLAG) != 0u`) inside the inner scan loop. -/
public theorem rb_bin_step {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l p q un_out un dn : BitVec 64} {ovf : Bool}
    {rl w0 : BitVec 32} {h0 h_out h1 : FullHdr} {ext : List (BitVec 64)}
    {vs0 vs_out vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J1 : Cont [i64, i64, .bool, i64, i64]}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat un_out.toNat)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat (watchOff vs_out.watch_vec l.toNat)
      (watchSize vs_out.watch_vec l.toNat) dn.toNat un.toNat p.toNat q.toNat)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hp_lt : p.toNat < watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat)
    (hend_le : watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat ≤
      h_out.wcap.toNat)
    (hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 = rl)
    (hw0_eq : vs_out.watch_stk[p.toNat]? = some w0)
    (hfl_ne : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hm1 : RbScanMem0 F hp ext h0 h_out h1 vs1 R m1)
    (hJ1 : ∀ un' dn' ovf' q' m2,
      (∃ h2 vs2,
        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
          (watchSize vs_out.watch_vec l.toNat) dn'.toNat un'.toNat (p + 1).toNat q'.toNat ∧
        RbScanMem0 F hp ext h0 h_out h2 vs2 R m2) →
      J1 (un', dn', ovf', p + 1, q', ()) m2) :
    wp Γ Q X (rbBinStepAst hp (h0.cur_vars <<< (1 : Nat)) l (p + 1) q un dn ovf rl w0
      (w0 &&& 0x7FFFFFFF#32) h0.repr h0.lit_mark h0.values h0.flags h0.level h0.cur_vars
      h0.watch_stk h0.shrink_stk h0.scratch_buf h0.scratch_cap h0.max_vars J1) m1 := by
  have hfr0 := rbHdrEq_denseFrame ho.hdr_eq
  have hm1_ws := rb_scanMem0_to_ws hfr0 hm1; clear hm1
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hsc_out : h_out.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv_out ▸ hmv_out ▸ hcv_le_o
  have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    rb_u64_shl1_toNat h0.cur_vars (by omega)
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := hcv_out ▸ hl_lt
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hsc1 : h1.scratch_cap = h_out.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := hwc1 ▸ hin.len .watch_stk (by decide)
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat :=
    hmv1 ▸ hin.len .lit_mark (by decide)
  have hrpl1 : vs1.repr.length = 2 * h_out.max_vars.toNat := hmv1 ▸ hin.len .repr (by decide)
  have hustl1 : vs1.shrink_stk.length = h_out.max_vars.toNat := by
    change (vs1.get .shrink_stk).length = expectedArrLen h_out .shrink_stk
    rw [← expectedArrLen_congr_hdr hfr1.cfg]; exact hin.len .shrink_stk (by decide)
  have hdbl1 : vs1.scratch_buf.length = h_out.scratch_cap.toNat :=
    hsc1 ▸ hin.len .scratch_buf (by decide)
  have hq_lo := hin.q_lo; have hqp := hin.qp
  have hp_wcap : p.toNat < h_out.wcap.toNat := Nat.lt_of_lt_of_le hp_lt hend_le
  have hp1 : (p + 1).toNat = p.toNat + 1 := by c0_grind
  obtain ⟨hne_ff, hot_lt, hrot_lt, hrl_lt, hent_bin, hent_sub, hrem_p1⟩ :=
    rb_bin_prep ho hin hl_lt_o hp_lt hw0_eq hfl_ne
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_mod : w0.toNat % 2 ^ 31 = ot.toNat := by dsimp only [ot]; c0_grind
  have hot_rp : ot.toNat < vs1.repr.length := by rw [hrpl1]; dsimp only [ot]; omega
  let rot := vs1.repr[ot.toNat]'hot_rp
  have hrot_get : vs1.repr[ot.toNat]?.getD 0#32 = rot := by dsimp only [rot]; flist
  rw [hrot_get] at hrot_lt hent_sub
  rw [hrl_eq] at hrl_lt hent_sub
  fjoin_same (fun (rot_v, ()) => rot_v = rot)
  · rename_i rot_v hrot_v
    subst hrot_v
    fjoin (fun (un', dn', ovf', q', ()) m2 => ∃ h2 vs2,
      RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
        (watchSize vs_out.watch_vec l.toNat) dn'.toNat un'.toNat (p + 1).toNat q'.toNat ∧
      RbWsMem F hp ext h0 h_out h2 vs2 R m2)
    · rename_i m2 h2 vs2 hin2 hm2
      exact hJ1 un' dn' ovf' q' m2 ⟨h2, vs2, hin2, rb_ws_to_scanMem0 hfr0 hm2⟩
    · rename_i hBin
      fjoin0_same
      · fjoin0! (fun m_d => ∃ (nb' : BitVec 64) (fl' : List (BitVec 32)),
          fl'.length = vs1.flags.length ∧
          RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m_d)
        · rename_i m_d nb' fl' hfl' hm_d
          exact ⟨_, { vs1 with flags := fl' },
            by rw [hp1]; exact rb_bin_drop_step (rb_inner1_set_flags hin hfl') hp_lt hrem_p1,
            hm_d⟩
        · rename_i hNb
          exact rb_del_bin_wp hfr0 hfr1 hcv_le0 hmx0 hin.len hm1_ws
            fun nb' fl' m' hfl' hm' => hNb m' ⟨nb', fl', hfl', hm'⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
              fjoin! (fun (un', dn', ovf', q', ()) m2 => ∃ h2 vs2,
                RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                  (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                  dn'.toNat un'.toNat (p + 1).toNat q'.toNat ∧
                RbWsMem F hp ext h0 h_out h2 vs2 R m2)
              · rename_i un' dn' ovf' q' m2 h2 vs2 hin2 hm2
                exact ⟨h2, vs2, hin2, hm2⟩
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hrot_rl : rot = rl := by assumption
                      have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat]) :=
                        entails_unit_of_dup (hrot_rl ▸ hent_sub)
                      fjoin0! (fun m_nb => ∃ (nb' : BitVec 64) (fl' : List (BitVec 32)),
                        fl'.length = vs1.flags.length ∧
                        RbWsMem F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' }
                          R m_nb)
                      · rename_i m_nb nb' fl' hfl' hm_nb
                        let h1_nb := h1.set_num_binary nb'
                        let vs1_fl : ArrVals := { vs1 with flags := fl' }
                        have hin_fl := rb_inner1_set_flags hin hfl'
                        have hhdr_nb : RbHdrEq h_out h1_nb := rbHdrEq_set_num_binary hin.hdr_eq nb'
                        have hin_nb : RbInner1Pure F_cur h_out h1_nb vs_out vs1_fl l.toNat
                            (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                            dn.toNat un.toNat p.toNat q.toNat :=
                          ⟨hhdr_nb, hin_fl.wlen_eq, hin_fl.oom_z,
                            arrLensOk_subset_congr_hdr
                              ((rbHdrEq_denseFrame hin.hdr_eq).cfg.symm.trans
                                (rbHdrEq_denseFrame hhdr_nb).cfg)
                              (fun _ ha => ha) hin_fl.len,
                            hin_fl.wvec_eq, hin_fl.repr_eq, hin_fl.rest_eq, hin_fl.q_lo, hin_fl.qp,
                            hin_fl.p_hi, hin_fl.dn_le, hin_fl.un_le, hin_fl.tail_eq, hin_fl.out_eq,
                            hin_fl.rem, hin_fl.kept, hin_fl.kept_bin, hin_fl.dbuf_ok,
                            hin_fl.ustk_ok, hin_fl.lm_cov⟩
                        fjoin! (fun (un', ()) m_u => ∃ vs_u,
                          RbInner1Pure F_cur h_out h1_nb vs_out vs_u l.toNat
                            (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                            dn.toNat un'.toNat p.toNat q.toNat ∧
                          RbWsMem F hp ext h0 h_out h1_nb vs_u R m_u)
                        · rename_i un' m_u vs_u hin_u hm_u
                          have hid : h1_nb.set_num_binary nb' = h1_nb := by
                            dsimp only [h1_nb]; cases h1; rfl
                          exact ⟨h1_nb, vs_u, by
                            rw [hp1]
                            exact hid ▸ rb_bin_drop_step (nb' := nb') hin_u hp_lt hrem_p1,
                            hm_u⟩
                        · have hrl_lm : rl.toNat < vs1_fl.lit_mark.length := by
                            dsimp only [vs1_fl]; rw [hlml1]; omega
                          have hm_nb_f := hm_nb
                          rb_focus [.lit_mark, .shrink_stk] at hm_nb_f
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hun_lt_mv : un.toNat < h0.max_vars.toNat := by assumption
                                have hun_lt : un.toNat < h_out.max_vars.toNat := hmv_out ▸ hun_lt_mv
                                have hun1 : (un + 1).toNat = un.toNat + 1 := by c0_grind
                                have hun_us : un.toNat < vs1_fl.shrink_stk.length := by
                                  dsimp only [vs1_fl]; rw [hustl1]; exact hun_lt
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i hm_u_raw
                                    rb_unfocus at hm_u_raw
                                    let vs_u' : ArrVals :=
                                      { vs1_fl with
                                        lit_mark := vs1_fl.lit_mark.set rl.toNat 1#8
                                        shrink_stk := vs1_fl.shrink_stk.set un.toNat rl }
                                    refine ⟨vs_u', ?_, by unfold RbWsMem; framecalc using hm_u_raw⟩
                                    rw [hun1]
                                    have h' := rb_bin_unit_step ho.hb hin_nb hp_lt hun_lt hrl_lt
                                      hent_u hrem_p1 (nb' := nb')
                                    have hid : h1_nb.set_num_binary nb' = h1_nb := by
                                      dsimp only [h1_nb]; cases h1; rfl
                                    rw [hid] at h'
                                    exact ⟨hin_nb.hdr_eq, hin_nb.wlen_eq, hin_nb.oom_z, h'.len,
                                      hin_nb.wvec_eq, hin_nb.repr_eq,
                                      fun a ha hn => by
                                        have hvs : ∀ x ∉ ([.lit_mark, .shrink_stk] :
                                            List ArrayFieldTag), vs_u' x = vs1_fl x := by
                                          dsimp only [vs_u']; arr_congr
                                        rw [hvs a fun hm => hn (by revert a hm; decide)]
                                        exact hin_nb.rest_eq a ha hn,
                                      hin_nb.q_lo, hin_nb.qp, hin_nb.p_hi, hin_nb.dn_le, h'.un_le,
                                      hin_nb.tail_eq, hin_nb.out_eq, hin_nb.rem, hin_nb.kept,
                                      hin_nb.kept_bin, hin_nb.dbuf_ok, h'.ustk_ok, h'.lm_cov⟩
                            · ftactic => exact ⟨vs1_fl, hin_nb, hm_nb⟩
                            · ftactic => exact ⟨vs1_fl, hin_nb, hm_nb⟩
                      · rename_i hNb
                        exact rb_del_bin_wp hfr0 hfr1 hcv_le0 hmx0 hin.len hm1_ws
                          fun nb' fl' m' hfl' hm' => hNb m' ⟨nb', fl', hfl', hm'⟩
                  · ftactic =>
                      let dst := (rot &&& 0x7FFFFFFF#32) ||| 0x80000000#32
                      fjoin! (fun (dn', ovf', q', ()) m2 => ∃ vs2,
                        RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat
                          (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                          dn'.toNat un.toNat (p + 1).toNat q'.toNat ∧
                        RbWsMem F hp ext h0 h_out h1 vs2 R m2)
                      · rename_i dn' ovf' q' m2 vs2 hin2 hm2
                        exact ⟨h1, vs2, hin2, hm2⟩
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hq1 : (q + 1).toNat = q.toNat + 1 := by c0_grind
                              have hq_wstk : q.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                              have hrl_toNat_eq : rl.toNat = l.toNat := by c0_grind
                              have hent_l : (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause [l.toNat, rot.toNat]) := hrl_toNat_eq ▸ hent_sub
                              rb_focus .watch_stk at hm1_ws
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i hm_k
                                  rb_unfocus at hm_k
                                  refine ⟨{ vs1 with watch_stk := vs1.watch_stk.set q.toNat dst },
                                    ?_, by unfold RbWsMem; framecalc using hm_k⟩
                                  rw [hp1, hq1]
                                  exact rb_bin_keep_same_step ho.hb hin rfl hp_lt hend_le hrot_lt
                                    hent_l hrem_p1
                          · fjoin! (fun (dn', ovf', ()) m2 => ∃ vs2,
                              RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat
                                (watchOff vs_out.watch_vec l.toNat)
                                (watchSize vs_out.watch_vec l.toNat)
                                dn'.toNat un.toNat (p + 1).toNat q.toNat ∧
                              RbWsMem F hp ext h0 h_out h1 vs2 R m2)
                            · ftactic =>
                                rename_i m2 vs2 hin2 hm2
                                exact ⟨vs2, hin2, hm2⟩
                            · fsteps_nogrp
                              · ftactic =>
                                  have hdn_lt : dn.toNat < h_out.scratch_cap.toNat := by
                                    rw [hsc_out]; assumption
                                  have hsc_lt := ho.hb.caps.scratch_cap_lt
                                  unfold dimacsBound at hsc_lt
                                  have hdn1 : (dn + 1).toNat = dn.toNat + 1 := by c0_grind
                                  have hdn_db : dn.toNat < vs1.scratch_buf.length :=
                                    hdbl1 ▸ hdn_lt
                                  rb_focus .scratch_buf at hm1_ws
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i hm_b
                                      rb_unfocus at hm_b
                                      refine ⟨{ vs1 with
                                          scratch_buf := vs1.scratch_buf.set dn.toNat dst },
                                        ?_, by unfold RbWsMem; framecalc using hm_b⟩
                                      rw [hp1, hdn1]
                                      exact rb_bin_keep_buf_step ho.hb hin rfl hp_lt hdn_lt hrot_lt
                                        (by rw [hrl_eq]; exact hent_sub) hrem_p1
                              · ftactic =>
                                  refine ⟨vs1, ?_, hm1_ws⟩
                                  rw [hp1]
                                  have h' := rb_bin_drop_step hin hp_lt hrem_p1
                                    (nb' := h1.num_binary)
                                  have hid : h1.set_num_binary h1.num_binary = h1 := by
                                    cases h1; rfl
                                  rwa [hid] at h'
  · have hot_rp' : w0.toNat % 2 ^ 31 < vs1.repr.length := hot_mod.symm ▸ hot_rp
    rb_focus .repr at hm1_ws
    sym =>
      fsteps_nogrp
      ftactic => exact getElem_congr_idx _ _ hot_mod

/-! ## 4. Post-Scan OOM Clear & Watch Push WP Proof (`rb_clear_oom`, `rb_post_scan`) -/

private theorem rb_clear_oom {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp un : BitVec 64} {h0 h4 : FullHdr} {ext : List (BitVec 64)} {vs0 vs4 : ArrVals}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hc4 : RbClearLmPure F0 F_cur h0 h4 vs0 vs4 un.toNat 0)
    (hm_ext : M6Geom hp ext)
    (hm4 : (SubstM6Mem hp h4 ext substBinsArrs vs4 ⋆ F hp h4 ⋆ R) m4)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substBinsArrs vs' → SubstRewriteInvW F0 F_cur h' vs' →
      DenseWatchLargeOk (h'.set_oom 1#64) vs' → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
      (ok = true → h'.oom = 0#64 → ∀ l' < 2 * h'.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l')
          (watchSize vs'.watch_vec l') = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (rbClearOomSub hp h0.lit_mark h0.shrink_stk un) m4 := by
  have hfr04 := rbHdrEq_denseFrame hc4.hdr_eq
  have hm4_ws := rb_substM6_to_ws hF hfr04 (DenseHdrFrame.refl h4) hm4; clear hm4
  have hmv4 : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr04.cfg
  have hcv_le4 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hfr04.cur_vars ▸ hmv4 ▸ hc4.hb.dense.cur_vars_le
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv4 ▸ hc4.hb.dense.max_vars_lt
  unfold dimacsBound at hmx0
  floop_inv (fun (k, ()) mk => ∃ vsk,
    RbClearLmPure F0 F_cur h0 h4 vs0 vsk un.toNat k.toNat ∧
    RbWsMem F hp ext h0 h4 h4 vsk R mk)
    (fun (k, ()) _ => un.toNat - k.toNat)
  · sym => fsteps_nogrp; ftactic => exact ⟨vs4, hc4, hm4_ws⟩
  · rename_i mk hJk vsk hck hmk
    have hul_4 : vsk.shrink_stk.length = h0.max_vars.toNat :=
      hmv4 ▸ hck.len .shrink_stk (by decide)
    have hlml_4 : vsk.lit_mark.length = 2 * h0.max_vars.toNat :=
      hmv4 ▸ hck.len .lit_mark (by decide)
    have hun_le := hck.un_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < un.toNat := by assumption
          have hk1 : (k + 1).toNat = k.toNat + 1 := by c0_grind
          have hk_us : k.toNat < vsk.shrink_stk.length := by rw [hul_4]; omega
          obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
          have hul_eq : (vsk.shrink_stk[k.toNat]'hk_us).toNat =
              (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat := congrArg BitVec.toNat (by flist)
          have hul_lm : (vsk.shrink_stk[k.toNat]'hk_us).toNat < vsk.lit_mark.length := by
            rw [hlml_4, hul_eq]; omega
          rb_focus [.shrink_stk, .lit_mark] at hmk
          sym =>
            fsteps_nogrp
            · ftactic => rw [hk1]; omega
            · ftactic =>
                rename_i hm_next
                rb_unfocus at hm_next
                refine ⟨{ vsk with lit_mark :=
                    vsk.lit_mark.set (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat 0#8 },
                  by rw [hk1]; exact hck', ?_⟩
                rw [hul_eq] at hm_next
                unfold RbWsMem; framecalc using hm_next
      · ftactic =>
          have hlm_z : LitMarkZero h4 vsk.lit_mark := rb_clear_lm_zero hck (by omega)
          obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
            rb_set_oom_inv hck.hb hck.len ⟨hck.inv_core, hlm_z⟩ 1#64
          unfold RbWsMem at hmk; dsimp only [FullHdr.At] at hmk
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i hm_o
              exact hQ true (h4.set_oom 1#64) ext vsk _ hm_ext (rb_m6Ext_refl ext)
                (DenseHdrFrame.trans hfr04 hfr_o) hb_o hlen_o hinv_o
                (denseWatchLargeOk_set_oom_congr hck.wat rfl rfl rfl rfl rfl)
                (by change h4.fuel.toNat ≤ _; rw [hck.fuel_eq]; exact Nat.le_refl _)
                hck.alen_eq
                (by change h4.first_reducible = h0.first_reducible
                    rw [show RbHdrEq h0 h4 from hck.hdr_eq]; rfl)
                (by change arenaClauseRefs vsk.arena h4.arena_len.toNat = _
                    rw [hck.alen_eq, hck.ar_eq])
                hck.repr_ok (fun h => by cases h)
                (fun _ ho0 => by simp [FullHdr.set_oom] at ho0)
                (congrArg (·[23]?) (hck.rest_eq .glue_used (by decide) (by decide)))
                (rb_ws_to_substM6 hF hfr04 hfr_o (by unfold RbWsMem; framecalc using hm_o))

/-- WP proof for the post-scan phase (`p >= end`): trim, watch-slice commit, `wusable`, `ovf`
OOM clear/exit, and `kissat_push_watch` loop. -/
public theorem rb_post_scan {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" (substPushWatchSpecWith substBinsArrs F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp l off_bv end_bv q un_out un dn : BitVec 64}
    {ovf : Bool} {rl : BitVec 32} {h0 h_out h1 : FullHdr} {ext : List (BitVec 64)}
    {vs0 vs_out vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J_out : Cont [i64, i64, i64, i64]}
    (ho : RbOuterPure F0 F_cur h0 h_out vs0 vs_out l.toNat un_out.toNat)
    (hin : RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat (watchOff vs_out.watch_vec l.toNat)
      (watchSize vs_out.watch_vec l.toNat) dn.toNat un.toNat
      (watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat) q.toNat)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 = rl)
    (hoff_bv : off_bv.toNat = watchOff vs_out.watch_vec l.toNat)
    (hend_bv : end_bv.toNat =
      watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat)
    (hend_le : watchOff vs_out.watch_vec l.toNat + watchSize vs_out.watch_vec l.toNat ≤
      h_out.wcap.toNat)
    (hm_ext : M6Geom hp ext)
    (hm1 : RbScanMem0 F hp ext h0 h_out h1 vs1 R m1)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substBinsArrs vs' → SubstRewriteInvW F0 F_cur h' vs' →
      DenseWatchLargeOk (h'.set_oom 1#64) vs' → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
      (ok = true → h'.oom = 0#64 → ∀ l' < 2 * h'.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l')
          (watchSize vs'.watch_vec l') = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m')
    (hJ_out : ∀ h5 vs5 m5,
      RbOuterPure F0 F_cur h0 h5 vs0 vs5 (l + 1).toNat un.toNat →
      (SubstM6Mem hp h5 ext substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5 →
      J_out (h0.watch_vec, h0.watch_stk, un, l + 1, ()) m5) :
    wp Γ Q X (rbPostScanAst hp l off_bv end_bv q un dn ovf rl h0.watch_vec h0.watch_stk
      h0.lit_mark h0.shrink_stk h0.scratch_buf J_out) m1 := by
  let off := watchOff vs_out.watch_vec l.toNat
  let sz := watchSize vs_out.watch_vec l.toNat
  have hfr0 := rbHdrEq_denseFrame ho.hdr_eq
  have hm1_ws := rb_scanMem0_to_ws hfr0 hm1; clear hm1
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hsc_out : h_out.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv_out ▸ hmv_out ▸ hcv_le_o
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := hcv_out ▸ hl_lt
  have hq_lo := hin.q_lo; have hq_hi : q.toNat ≤ off + sz := hin.qp
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hl1 : (l + 1).toNat = l.toNat + 1 := by c0_grind
  floop_inv (fun (ci3, ()) m3 => ∃ vs3,
    RbTrimPure h_out h1 h1 vs_out vs1 vs3 q.toNat off sz ci3.toNat ∧
    RbWsMem F hp ext h0 h_out h1 vs3 R m3)
    (fun (ci3, ()) _ => off + sz - ci3.toNat)
  · sym => fsteps_nogrp; ftactic => exact ⟨vs1, rb_inner1_to_trim hin hq_hi, hm1_ws⟩
  · rename_i m3 hJ3 vs3 ht hm3
    have hwsl3 : vs3.watch_stk.length = h_out.wcap.toNat := hwc1 ▸ ht.len .watch_stk (by decide)
    have hwvl3 : vs3.watch_vec.length = 4 * h_out.max_vars.toNat :=
      hmv1 ▸ ht.len .watch_vec (by decide)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci3_lt : ci3.toNat < off + sz := by rw [← hend_bv]; assumption
          have hci3_1 : (ci3 + 1).toNat = ci3.toNat + 1 := by c0_grind
          have hci3_ws : ci3.toNat < vs3.watch_stk.length := by rw [hwsl3]; omega
          rb_focus .watch_stk at hm3
          sym =>
            fsteps_nogrp
            · ftactic => rw [hci3_1]; omega
            · ftactic =>
                rename_i hm3'
                rb_unfocus at hm3'
                exact ⟨{ vs3 with watch_stk := vs3.watch_stk.set ci3.toNat 0xFFFFFFFF#32 },
                  by rw [hci3_1]; exact rb_trim_step ht hci3_lt,
                  by unfold RbWsMem; framecalc using hm3'⟩
      · ftactic =>
          have h2l_lt : 2 * l.toNat < vs3.watch_vec.length := by rw [hwvl3, hmv_out]; omega
          have h2l1_lt : 2 * l.toNat + 1 < vs3.watch_vec.length := by rw [hwvl3, hmv_out]; omega
          have hqoff_bv : BitVec.setWidth 32 (q - off_bv) = BitVec.ofNat 32 (q.toNat - off) :=
            BitVec.eq_of_toNat_eq (by c0_grind)
          let wv4_n := if q.toNat = off then (vs3.watch_vec.set (2 * l.toNat) 0#32).set
              (2 * l.toNat + 1) 0#32
            else vs3.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off))
          fjoin0! (fun mw => RbWsMem F hp ext h0 h_out h1 { vs3 with watch_vec := wv4_n } R mw)
          · rename_i mw hmw
            let wu4 := h1.wusable + (end_bv - q)
            let h4 := h1.set_wusable wu4
            let vs4 : ArrVals := { vs3 with watch_vec := wv4_n }
            have hp4 := rb_trim_commit ho hin ht hl_lt hq_hi (wu4 := wu4)
            have hfr14 := rbHdrEq_denseFrame (rbHdrEq_set_wusable ht.hdr_eq wu4)
            unfold RbWsMem at hmw; dsimp only [FullHdr.At] at hmw
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hm_wu
                  exact rb_clear_oom hF (rb_push_to_clear hp4) hm_ext
                    (rb_ws_to_substM6 hF hfr0 hfr14 (by unfold RbWsMem; framecalc using hm_wu)) hQ
              · ftactic =>
                  rename_i hm_wu
                  floop_inv (fun (wv_v, ws_v, c, ()) m5 => ∃ h5 vs5,
                    wv_v = h0.watch_vec ∧ ws_v = h0.watch_stk ∧
                    RbPushPure F0 F_cur h0 h5 vs0 vs5 l.toNat rl.toNat dn.toNat un.toNat c.toNat ∧
                    (SubstM6Mem hp h5 ext substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5)
                    (fun (_, _, c, ()) _ => dn.toNat - c.toNat)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨h4, vs4, rfl, rfl, by rw [← hrl_eq]; exact hp4,
                          rb_ws_to_substM6 hF hfr0 hfr14
                            (by unfold RbWsMem; framecalc using hm_wu)⟩
                  · rename_i m5 hJ4 h5 vs5 hwv_eq hws_eq hp5 hm5
                    subst hwv_eq hws_eq
                    have hfr05 := rbHdrEq_denseFrame hp5.hdr_eq
                    have hcv5 : h5.cur_vars = h0.cur_vars := hfr05.cur_vars
                    have hsc5 : h5.scratch_cap = h0.scratch_cap :=
                      congrArg FullHdrCfg.scratch_cap hfr05.cfg
                    have hdbl5 : vs5.scratch_buf.length = h0.scratch_cap.toNat :=
                      hsc5 ▸ hp5.len .scratch_buf (by decide)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_lt : c.toNat < dn.toNat := by assumption
                          have hsc_lt := ho.hb.caps.scratch_cap_lt
                          unfold dimacsBound at hsc_lt
                          have hd_le := hp5.dn_le
                          have hc1 : (c + 1).toNat = c.toNat + 1 := by c0_grind
                          have hc_db : c.toNat < vs5.scratch_buf.length := by
                            rw [hdbl5, ← hsc5]; omega
                          let wpush := vs5.scratch_buf[c.toNat]'hc_db
                          have hwp_eq : wpush = vs5.scratch_buf[c.toNat]?.getD 0#32 := by
                            dsimp only [wpush]; flist
                          have hwp_ne : wpush ≠ 0xFFFFFFFF#32 :=
                            hwp_eq ▸ (hp5.dbuf_ok c.toNat hc_lt).2.1
                          have hl_v5 : l.toNat < 2 * h5.cur_vars.toNat := hcv5 ▸ hl_lt
                          have hrl_v5 : rl.toNat < 2 * h5.cur_vars.toNat := by
                            rw [hcv5, ← hcv_out, ← hrl_eq]; exact reprEquiv_lt ho.repr_ok hl_lt_o
                          have hm5_sub : (SubstMem hp h5 substBinsArrs vs5 ⋆ F hp h5 ⋆
                              (array64 (hp - 2304#64) ext ⋆ R)) m5 := by
                            unfold SubstM6Mem at hm5; unfold SubstMem; framecalc using hm5
                          have hm5_ws := rb_substM6_to_ws hF hfr05 (DenseHdrFrame.refl h5) hm5
                          rb_focus .scratch_buf at hm5_ws
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hm5_ws
                              refine rb_wp_call
                                (fun (ok, ()) m6 => ∃ h6 vs6,
                                  (ok = true → RbPushPure F0 F_cur h0 h6 vs0 vs6 l.toNat rl.toNat
                                    dn.toNat un.toNat (c + 1).toNat) ∧
                                  (ok = false → RbClearLmPure F0 F_cur h0 h6 vs0 vs6 un.toNat 0) ∧
                                  (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
                                (hPush _ _ _ _ ?_)
                                (fun ⟨ok, ⟨⟩⟩ m6 ⟨h6, vs6, hok_t, hok_f, hm6⟩ => ?_)
                              · dsimp only [vals, Arg.val]
                                refine ⟨h5, vs5, array64 (hp - 2304#64) ext ⋆ R, hp5.hb, hp5.len,
                                  (rb_outer_watches hp5.inv_core).layout,
                                  fun _ => hwp_ne, fun h => absurd h (by decide), hm5_sub, ?_⟩
                                intro ok wvec' wstk' wsort' wlen' wu' m6
                                dsimp only
                                intro hwb6 hlen6 hlay6 hoth6 hok6 hfail6 hm6
                                let h6 := Spec.Watch.pushWatchHdr h5 wlen' wu'
                                let vs6 := ((vs5.set .watch_vec wvec').set .watch_stk wstk').set
                                  .wsort wsort'
                                have hm6' : (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R)
                                    m6 := by
                                  unfold SubstM6Mem; unfold SubstMem at hm6; framecalc using hm6
                                refine ⟨h6, vs6, fun ht6 => ?_, fun hf6 => ?_, hm6'⟩
                                · obtain ⟨_, _, hsz6, hkp6, hap6, _⟩ := hok6 ht6
                                  rw [hc1]
                                  exact rb_push_step_ok hp5 hc_lt hl_v5 hrl_v5 hwb6 hlen6 hlay6
                                    hoth6 hsz6 hkp6 (hap6.trans (congrArg some hwp_eq))
                                · exact rb_push_step_oom hp5 hl_v5 hwb6 hlen6 hlay6 hoth6
                                    (hfail6 hf6).1
                              · have hm6_u := hm6
                                unfold SubstM6Mem at hm6_u; dsimp only [FullHdr.At] at hm6_u
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hc1]; omega
                                  · ftactic =>
                                      have hfr06 :=
                                        rbHdrEq_denseFrame (hok_t (by assumption)).hdr_eq
                                      exact ⟨h6, vs6, congrArg FullHdrCfg.watch_vec hfr06.cfg,
                                        congrArg FullHdrCfg.watch_stk hfr06.cfg,
                                        hok_t (by assumption), hm6⟩
                                  · ftactic =>
                                      exact wp_congr_expr (by c0_ast_rfl)
                                        (rb_clear_oom hF (hok_f (by assumption)) hm_ext hm6 hQ)
                      · ftactic =>
                          exact hJ_out h5 vs5 m5 (by rw [hl1]; exact rb_push_to_outer hp5 hl_lt) hm5
          · rb_focus .watch_vec at hm3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hm_wv
                  rb_unfocus at hm_wv
                  have hq_t : q.toNat = off := by dsimp only [off]; c0_grind
                  dsimp only [wv4_n]; simp only [hq_t, ↓reduceIte]
                  unfold RbWsMem; framecalc using hm_wv
              · ftactic =>
                  rename_i hm_wv
                  rb_unfocus at hm_wv
                  have hq_f : q.toNat ≠ off := fun h =>
                    (by assumption : q ≠ off_bv) (BitVec.eq_of_toNat_eq (h.trans hoff_bv.symm))
                  rw [hqoff_bv] at hm_wv
                  dsimp only [wv4_n]; simp only [hq_f, ↓reduceIte]
                  unfold RbWsMem; framecalc using hm_wv

/-! ## 5. Final Clear / Defrag / Emit / Propagate Tail WP Proof (`rb_final`) -/

/-- WP proof for `rbFinalAst`: clears `lit_mark[ustk[0..un)]`, conditionally defragments
watch vectors, emits collected units (`vals[u] < 0` or `kissat_assign_unit`), calls
`kissat_search_propagate`, and returns `h->inconsistent == 0`. -/
public theorem rb_final {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost}
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith substBinsArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substBinsArrs F))
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp un : BitVec 64}
    {h0 h_out : FullHdr} {ext : List (BitVec 64)} {vs0 vs_out : ArrVals}
    {R : Mem 64 → Prop} {m_out : Mem 64}
    (hc0 : RbClearLmPure F0 F_cur h0 h_out vs0 vs_out un.toNat 0)
    (hoom : h_out.oom = 0#64)
    (hcleared : ∀ l' < 2 * h_out.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs_out.watch_stk (watchOff vs_out.watch_vec l')
        (watchSize vs_out.watch_vec l') = [])
    (hm_ext : M6Geom hp ext)
    (hm_out : (SubstM6Mem hp h_out ext substBinsArrs vs_out ⋆ F hp h_out ⋆ R) m_out)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substBinsArrs vs' → SubstRewriteInvW F0 F_cur h' vs' →
      DenseWatchLargeOk (h'.set_oom 1#64) vs' → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
      (ok = true → h'.oom = 0#64 → ∀ l' < 2 * h'.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l')
          (watchSize vs'.watch_vec l') = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (rbFinalAst hp un h0.lit_mark h0.values h0.shrink_stk) m_out := by
  have hfr0 := rbHdrEq_denseFrame hc0.hdr_eq
  have hm_ws := rb_substM6_to_ws hF hfr0 (DenseHdrFrame.refl h_out) hm_out; clear hm_out
  have hmv0 : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hfr0.cur_vars ▸ hmv0 ▸ hc0.hb.dense.cur_vars_le
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv0 ▸ hc0.hb.dense.max_vars_lt
  unfold dimacsBound at hmx0
  floop_inv (fun (k, ()) mk => ∃ vsk,
    RbClearLmPure F0 F_cur h0 h_out vs0 vsk un.toNat k.toNat ∧
    (∀ l' < 2 * h_out.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vsk.watch_stk (watchOff vsk.watch_vec l')
        (watchSize vsk.watch_vec l') = []) ∧
    RbWsMem F hp ext h0 h_out h_out vsk R mk)
    (fun (k, ()) _ => un.toNat - k.toNat)
  · sym => fsteps_nogrp; ftactic => exact ⟨vs_out, hc0, hcleared, hm_ws⟩
  · rename_i mk hJk vsk hck hclk hmk
    have hul_0 : vsk.shrink_stk.length = h0.max_vars.toNat :=
      hmv0 ▸ hck.len .shrink_stk (by decide)
    have hlml_0 : vsk.lit_mark.length = 2 * h0.max_vars.toNat :=
      hmv0 ▸ hck.len .lit_mark (by decide)
    have hun_le := hc0.un_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < un.toNat := by assumption
          have hk1 : (k + 1).toNat = k.toNat + 1 := by c0_grind
          have hk_us : k.toNat < vsk.shrink_stk.length := by rw [hul_0]; omega
          obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
          have hul_eq : (vsk.shrink_stk[k.toNat]'hk_us).toNat =
              (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat := congrArg BitVec.toNat (by flist)
          have hul_lm : (vsk.shrink_stk[k.toNat]'hk_us).toNat < vsk.lit_mark.length := by
            rw [hlml_0, hul_eq]; omega
          rb_focus [.shrink_stk, .lit_mark] at hmk
          sym =>
            fsteps_nogrp
            · ftactic => rw [hk1]; omega
            · ftactic =>
                rename_i hm_next
                rb_unfocus at hm_next
                refine ⟨{ vsk with lit_mark :=
                    vsk.lit_mark.set (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat 0#8 },
                  by rw [hk1]; exact hck', hclk, ?_⟩
                rw [hul_eq] at hm_next
                unfold RbWsMem; framecalc using hm_next
      · ftactic =>
          have hk_ge : ¬ k.toNat < un.toNat := by assumption
          have hmk_closed := rb_ws_to_substM6 hF hfr0 (DenseHdrFrame.refl h_out) hmk
          fjoin0 (fun md => ∃ h6 vs6,
            RbEmitPure F0 F_cur h0 h6 vs0 vsk vs6 un.toNat 0 ∧
            (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) md)
          · rename_i md h6 vs6 he0 hm6
            floop_inv (fun (k2, ()) me => ∃ h7 vs7,
              RbEmitPure F0 F_cur h0 h7 vs0 vsk vs7 un.toNat k2.toNat ∧
              (SubstM6Mem hp h7 ext substBinsArrs vs7 ⋆ F hp h7 ⋆ R) me)
              (fun (k2, ()) _ => un.toNat - k2.toNat)
            · sym => fsteps_nogrp; ftactic => exact ⟨h6, vs6, he0, hm6⟩
            · rename_i me hJe h7 vs7 he7 hme
              have hcv7 : h7.cur_vars = h0.cur_vars := he7.fr.cur_vars
              have hmv7 : h7.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars he7.fr.cfg
              have husl7 : vs7.shrink_stk.length = h0.max_vars.toNat :=
                hmv7 ▸ he7.len .shrink_stk (by decide)
              have hval7 : vs7.values.length = 2 * h0.max_vars.toNat :=
                hmv7 ▸ he7.len .values (by decide)
              have hcv_le7 := he7.hb.dense.cur_vars_le
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk2_lt : k2.toNat < un.toNat := by assumption
                    have hk2_1 : (k2 + 1).toNat = k2.toNat + 1 := by c0_grind
                    have hk2_us : k2.toNat < vs7.shrink_stk.length := by
                      rw [husl7]; have := he7.un_le; omega
                    obtain ⟨hu_lt, hu_ent⟩ := he7.ustk_ok k2.toNat hk2_lt
                    let u := vs7.shrink_stk[k2.toNat]'hk2_us
                    have hu_eq : u = vsk.shrink_stk[k2.toNat]?.getD 0#32 := by
                      dsimp only [u]
                      rw [← he7.ustk_eq, List.getElem?_eq_getElem hk2_us, Option.getD_some]
                    have hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat := by
                      rw [hcv7, hu_eq]; exact hu_lt
                    have hu_va : u.toNat < vs7.values.length := by rw [hval7, ← hmv7]; omega
                    have hme_ws := rb_substM6_to_ws hF he7.fr (DenseHdrFrame.refl h7) hme
                    rb_focus [.shrink_stk, .values] at hme_ws
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i hm_s
                          rb_unfocus at hm_s
                          have hneg_bv : BitVec.slt
                              (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va)) 0#32 := by
                            fbox_ctx; c0_grind
                          have hv_ff : vs7.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
                            rw [List.getElem?_eq_getElem hu_va, Option.getD_some]
                            rcases he7.inv.core.witness.vals_domain u.toNat hu_lt7 with
                              hv0 | hv1 | hvff
                            · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv0
                              rw [hv0] at hneg_bv; cases hneg_bv
                            · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv1
                              rw [hv1] at hneg_bv; cases hneg_bv
                            · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hvff
                              exact hvff
                          have hnl_lt : litNeg u.toNat < 2 * h7.cur_vars.toNat :=
                            Proofs.Common.litNeg_lt_two_mul hu_lt7
                          have hnl_pos : vs7.values[litNeg u.toNat]?.getD 0#8 = 1#8 :=
                            (he7.inv.core.witness.vals_neg_iff u.toNat hu_lt7).mp hv_ff
                          have hnl_lvl :
                              (vs7.level[litNeg u.toNat / 2]?.getD 0#32).toNat = 0 := by
                            have hle := he7.inv.core.witness.vals_lvl_le (litNeg u.toNat) hnl_lt
                              hnl_pos
                            rw [he7.inv.core.cur_level_zero] at hle; exact Nat.le_zero.mp hle
                          have hnl_ent : (cnfOfClauses F_cur).EntailsClause
                              (cnfClause [litNeg u.toNat]) :=
                            he7.inv.core.witness.vals_level0_sound (litNeg u.toNat) hnl_lt hnl_pos
                              hnl_lvl
                          have hunsat_cur : (cnfOfClauses F_cur).Unsat := by
                            rw [CNF.unsat_iff_not_sat]; intro σ hσ
                            have hhu := hu_ent; rw [CNF.entails_clause_def, ← hu_eq] at hhu
                            have hhn := hnl_ent; rw [CNF.entails_clause_def] at hhn
                            have h1 := (sat_cnfClause_singleton σ u.toNat).mp (hhu σ hσ)
                            have h2 := (sat_cnfClause_singleton σ (litNeg u.toNat)).mp (hhn σ hσ)
                            rw [litVar_litNeg, litSign_litNeg] at h2; simp [h1] at h2
                          have hunsat0 : F0.Unsat := he7.inv.core.witness.ext_sound.2 hunsat_cur
                          let h7_inc := h7.set_inconsistent 1#64
                          have hw_inc : CoreWitnessInv F0 F_cur h7_inc vs7 :=
                            { he7.inv.core.witness with inconsistent_sound := fun _ => hunsat_cur }
                          have hfr_inc : DenseHdrFrame h7 h7_inc :=
                            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          have hb_inc : SubstHdrBounds h7_inc :=
                            substHdrBounds_of_denseFrame hfr_inc { he7.hb.dense with } he7.hb
                          have hlen_inc : ArrLensOk h7_inc substBinsArrs vs7 :=
                            arrLensOk_subset_congr_hdr rfl (fun _ ha => ha) he7.len
                          have hinv_inc : SubstRewriteInvW F0 F_cur h7_inc vs7 :=
                            { core := ⟨hw_inc, he7.inv.core.cur_level_zero,
                                he7.inv.core.arena_nodup, he7.inv.core.dense_zero⟩
                              lit_mark_zero := he7.inv.lit_mark_zero }
                          exact hQ false h7_inc ext vs7 _ hm_ext
                            (rb_m6Ext_refl ext) (DenseHdrFrame.trans he7.fr hfr_inc) hb_inc hlen_inc
                            hinv_inc (denseWatchLargeOk_congr he7.wat_oom rfl rfl rfl rfl rfl rfl
                              rfl)
                            he7.fl_le he7.alen_eq he7.fred_eq
                            (by change arenaClauseRefs vs7.arena h7.arena_len.toNat = _
                                rw [he7.alen_eq, he7.ar_eq])
                            he7.repr_ok (fun _ => hunsat0) (fun h => by cases h)
                            (congrArg (·[23]?) he7.gu_eq)
                            (rb_ws_to_substM6 hF he7.fr hfr_inc
                              (by unfold RbWsMem; framecalc using hm_s))
                      · fjoin0! (fun me2 => ∃ h8 vs8,
                          RbEmitPure F0 F_cur h0 h8 vs0 vsk vs8 un.toNat (k2 + 1).toNat ∧
                          (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆ F hp h8 ⋆ R) me2)
                        · ftactic =>
                            rename_i me2 h8 vs8 he8 hme2
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hk2_1]; omega
                              · ftactic => exact ⟨h8, vs8, he8, hme2⟩
                        · fsteps_nogrp
                          · ftactic =>
                              clear hme_ws
                              have hme_sub : (SubstMem hp h7 substBinsArrs vs7 ⋆ F hp h7 ⋆
                                  (array64 (hp - 2304#64) ext ⋆ R)) me := by
                                unfold SubstM6Mem at hme; unfold SubstMem; framecalc using hme
                              refine rb_wp_call
                                (fun (ok1, ()) m8 => ∃ h8 vs8,
                                  RbEmitPure F0 F_cur h0 h8 vs0 vsk vs8 un.toNat (k2.toNat + 1) ∧
                                  (ok1 = false → F0.Unsat) ∧
                                  (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆ F hp h8 ⋆ R) m8)
                                (hAddUnit _ _ _ _ ?_)
                                (fun ⟨ok1, ⟨⟩⟩ m8 ⟨h8, vs8, he8, hfail8, hm8⟩ => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨h8, vs8, by rw [hk2_1]; exact he8, hm8⟩
                                    · ftactic =>
                                        exact hQ false h8 ext vs8 m8 hm_ext (rb_m6Ext_refl ext)
                                          he8.fr he8.hb he8.len he8.inv he8.wat_oom he8.fl_le
                                          he8.alen_eq he8.fred_eq (by rw [he8.alen_eq, he8.ar_eq])
                                          he8.repr_ok (fun _ => hfail8 (by assumption))
                                          (fun h => by cases h)
                                          (congrArg (·[23]?) he8.gu_eq) hm8)
                              dsimp only [vals, Arg.val]
                              refine ⟨F0, F_cur, h7, vs7, array64 (hp - 2304#64) ext ⋆ R,
                                he7.hb, he7.len, he7.inv.core.witness, he7.wat_oom,
                                he7.inv.core.cur_level_zero, he7.inv.core.dense_zero,
                                fun _ => by dsimp only [u] at hu_eq; rw [hu_eq]; exact hu_ent,
                                hme_sub, ?_⟩
                              intro ok1 h8 vs8 m8 hfr8 hb8 hlen8 hw8 hwat_f8 hwat_o8 hl08 hdm8
                                hfl8 hal8 hfrd8 har8 hpres8 hfail8 hm8
                              have hm8' : (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆
                                  F hp h8 ⋆ R) m8 := by
                                unfold SubstM6Mem; unfold SubstMem at hm8; framecalc using hm8
                              exact ⟨h8, vs8, rb_emit_after_unit he7 hk2_lt hfr8 hb8 hlen8 hw8
                                hwat_f8 hwat_o8 hl08 hdm8 hfl8 hal8 hfrd8 har8 hpres8,
                                fun hf => (hfail8 hu_lt7 hf).1, hm8'⟩
                          · ftactic =>
                              exact ⟨h7, vs7, { he7 with k_le := by rw [hk2_1]; omega }, hme⟩
                · ftactic =>
                    fjoin0! (fun mf => ∃ h8 ext8 vs8,
                      M6Geom hp ext8 ∧ M6ExtW2aRel ext ext8 ∧ DenseHdrFrame h0 h8 ∧
                      SubstHdrBounds h8 ∧ ArrLensOk h8 substBinsArrs vs8 ∧
                      SubstRewriteInvW F0 F_cur h8 vs8 ∧ DenseWatchLargeOk (h8.set_oom 1#64) vs8 ∧
                      h8.fuel.toNat ≤ h0.fuel.toNat ∧ h8.arena_len = h0.arena_len ∧
                      h8.first_reducible = h0.first_reducible ∧
                      arenaClauseRefs vs8.arena h8.arena_len.toNat =
                        arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                      ReprEquiv F_cur h8.cur_vars.toNat vs8.repr ∧
                      (∀ l' < 2 * h8.cur_vars.toNat,
                        Spec.Arena.arenaWatchLargePairs vs8.watch_stk (watchOff vs8.watch_vec l')
                          (watchSize vs8.watch_vec l') = []) ∧
                      vs8.glue_used[23]? = vs0.glue_used[23]? ∧
                      (SubstM6Mem hp h8 ext8 substBinsArrs vs8 ⋆ F hp h8 ⋆ R) mf)
                    · rename_i mf h8 ext8 vs8 hm8_g hm8_r hfr8 hb8 hlen8 hinv8 hwat8 hfl8 hal8
                        hfrd8 hrefs8 hrepr8 hnol8 hgu8 hm8
                      have hm8_u := hm8
                      unfold SubstM6Mem at hm8_u; dsimp only [FullHdr.At] at hm8_u
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hQ _ h8 ext8 vs8 mf hm8_g hm8_r hfr8 hb8 hlen8 hinv8 hwat8
                            hfl8 hal8 hfrd8 hrefs8 hrepr8 (fun hret => ?_) (fun _ _ => hnol8) hgu8
                            hm8
                          have hinc_nz : h8.inconsistent ≠ 0#64 := fun hz => by simp [hz] at hret
                          exact hinv8.core.witness.ext_sound.2
                            (hinv8.core.witness.inconsistent_sound hinc_nz)
                    · have hme_u := hme
                      unfold SubstM6Mem at hme_u; dsimp only [FullHdr.At] at hme_u
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine rb_wp_call (bs := [i64])
                              (fun (r, ()) m8 => ∃ h8 ext8 vs8,
                                M6Geom hp ext8 ∧ M6ExtW2aRel ext ext8 ∧ DenseHdrFrame h0 h8 ∧
                                SubstHdrBounds h8 ∧ ArrLensOk h8 substBinsArrs vs8 ∧
                                SubstRewriteInvW F0 F_cur h8 vs8 ∧
                                DenseWatchLargeOk (h8.set_oom 1#64) vs8 ∧
                                h8.fuel.toNat ≤ h0.fuel.toNat ∧ h8.arena_len = h0.arena_len ∧
                                h8.first_reducible = h0.first_reducible ∧
                                arenaClauseRefs vs8.arena h8.arena_len.toNat =
                                  arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                                ReprEquiv F_cur h8.cur_vars.toNat vs8.repr ∧
                                (∀ l' < 2 * h8.cur_vars.toNat,
                                  Spec.Arena.arenaWatchLargePairs vs8.watch_stk
                                    (watchOff vs8.watch_vec l')
                                    (watchSize vs8.watch_vec l') = []) ∧
                                vs8.glue_used[23]? = vs0.glue_used[23]? ∧
                                (r = 1#64 → F0.Unsat) ∧
                                (SubstM6Mem hp h8 ext8 substBinsArrs vs8 ⋆ F hp h8 ⋆ R) m8)
                              (hProp _ _ _ _ ?_)
                              (fun ⟨r, ⟨⟩⟩ m8 ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8,
                                  hwat8, hfl8, hal8, hfrd8, hrefs8, hrepr8, hnol8, hgu8, hr1,
                                  hm8⟩ => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hQ false h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8
                                        hinv8 hwat8 hfl8 hal8 hfrd8 hrefs8 hrepr8
                                        (fun _ => hr1 (by simp_all))
                                        (fun h => by cases h) hgu8 hm8
                                  · ftactic =>
                                      exact ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8,
                                        hwat8, hfl8, hal8, hfrd8, hrefs8, hrepr8, hnol8, hgu8, hm8⟩)
                            dsimp only [vals, Arg.val]
                            refine ⟨F0, F_cur, h7, ext, vs7, R, hm_ext, he7.hb, he7.len,
                              he7.inv.core.witness, he7.wat_full, he7.inv.core.arena_nodup,
                              he7.inv.core.cur_level_zero, he7.inv.core.dense_zero, hme, ?_⟩
                            intro r h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8 hw8 hwat8 hl08 hdm8
                              hal8 hfrd8 hperm8 hrp8 hlm8 _ hgu8 hfl8 _ hr1 hnol8 hm8
                            have hmv7' : h8.max_vars = h7.max_vars :=
                              congrArg FullHdrCfg.max_vars hfr8.cfg
                            refine ⟨h8, ext8, vs8, hm8_g, hm8_r, DenseHdrFrame.trans he7.fr hfr8,
                              hb8, hlen8,
                              ⟨⟨hw8, hl08,
                                  hal8 ▸ arenaPermEq_pres_nodup hperm8 he7.inv.core.arena_nodup,
                                hdm8⟩,
                               fun x hx => by
                                 rw [hlm8 (by decide)]
                                 exact he7.inv.lit_mark_zero x (hmv7' ▸ hx)⟩,
                              denseWatchLargeOk_set_oom hwat8, Nat.le_trans hfl8 he7.fl_le,
                              hal8.trans he7.alen_eq, hfrd8.trans he7.fred_eq,
                              by rw [hal8, hperm8.1, he7.alen_eq, he7.ar_eq],
                              by rw [hfr8.cur_vars, hrp8 (by decide)]; exact he7.repr_ok,
                              hnol8 he7.no_large,
                              (hgu8 (by decide)).trans (congrArg (·[23]?) he7.gu_eq),
                              hr1, hm8⟩
                        · ftactic =>
                            exact ⟨h7, ext, vs7, hm_ext, rb_m6Ext_refl ext, he7.fr, he7.hb,
                              he7.len, he7.inv, he7.wat_oom, he7.fl_le, he7.alen_eq, he7.fred_eq,
                              by rw [he7.alen_eq, he7.ar_eq], he7.repr_ok, he7.no_large,
                              congrArg (·[23]?) he7.gu_eq, hme⟩
          · rename_i hDef
            fjoin0_same
            · unfold RbWsMem at hmk; dsimp only [FullHdr.At] at hmk
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm_sub : (SubstMem hp h_out substBinsArrs vsk ⋆ F hp h_out ⋆
                        (array64 (hp - 2304#64) ext ⋆ R)) mk := by
                      unfold SubstM6Mem at hmk_closed; unfold SubstMem; framecalc using hmk_closed
                    refine rb_wp_call
                      (fun _ m6 => ∃ h6 vs6,
                        RbEmitPure F0 F_cur h0 h6 vs0 vsk vs6 un.toNat 0 ∧
                        (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
                      (hDefrag _ _ _ _ ?_)
                      (fun _ m6 ⟨h6, vs6, he6, hm6⟩ => hDef m6 ⟨h6, vs6, he6, hm6⟩)
                    dsimp only [vals, Arg.val]
                    refine ⟨h_out, vsk, array64 (hp - 2304#64) ext ⋆ R, hck.hb, hck.len,
                      (rb_outer_watches hck.inv_core).layout, hm_sub, ?_⟩
                    intro wvec' wstk' wsort' wlen' m6
                    dsimp only
                    intro hwb6 hlen6 hlay6 _ hslices6 hm6
                    have hm6' : (SubstM6Mem hp (Spec.Watch.defragHdr h_out wlen') ext substBinsArrs
                        (((vsk.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
                        F hp (Spec.Watch.defragHdr h_out wlen') ⋆ R) m6 := by
                      unfold SubstM6Mem; unfold SubstMem at hm6; framecalc using hm6
                    exact ⟨Spec.Watch.defragHdr h_out wlen',
                      ((vsk.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort',
                      rb_defrag_after hck (by omega) hoom hclk hwb6 hlen6 hlay6 hslices6, hm6'⟩
                · ftactic =>
                    exact ⟨h_out, vsk, rb_no_defrag_to_emit hck (by omega) hclk, hmk_closed⟩
            · unfold RbWsMem at hmk; dsimp only [FullHdr.At] at hmk
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨h_out, vsk, rb_no_defrag_to_emit hck (by omega) hclk, hmk_closed⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
