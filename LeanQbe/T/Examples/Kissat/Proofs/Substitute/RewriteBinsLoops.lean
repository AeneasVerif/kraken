/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Loop & Branch WP Proofs for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsLoops`)

Direct `FC.Head` + `BytesLemmas` + `ControlComb` proofs for the binary-watch rewrite branch
(`rb_bin_step`), the post-scan trim/push/oom phase (`rb_post_scan`), and the final
clear/defrag/emit/propagate phase (`rb_final`) extracted via `c0_subexpr!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Public `h0`-Anchored Spatial View, Sub-ASTs & Helpers -/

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
    ArrSet h_out rbScanRest { vs with lit_mark := lm } = ArrSet h_out rbScanRest vs :=
  rb_arrSet_scanRest_congr fun _ _ hn =>
    Lib.arrVals_get_set_ne_of_not_mem (b := .lit_mark) hn (by decide) lm

public theorem rb_arrSet_scanRest_wv {h_out : FullHdr} {vs : ArrVals} {wv : List (BitVec 32)} :
    ArrSet h_out rbScanRest { vs with watch_vec := wv } = ArrSet h_out rbScanRest vs :=
  rb_arrSet_scanRest_congr fun _ _ hn =>
    Lib.arrVals_get_set_ne_of_not_mem (b := .watch_vec) hn (by decide) wv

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
   fun l' hl' => ho.cleared_below l' (Nat.lt_of_lt_of_le (hcv ▸ hl') hge)⟩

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

private c0_subexpr! rbDelBinSub from rbBinStepSub at [body 0, entry, body 0, entry]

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

/-! ## 2. Pure, Separation & `O(1)` Head-Step Micro-Kit -/

private def RbQPost (F : SubstExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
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
    (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

private def RbFinalPure (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h8 : FullHdr) (ext ext8 : List (BitVec 64)) (vs0 vs8 : ArrVals) : Prop :=
  M6Geom hp ext8 ∧ M6ExtW2aRel ext ext8 ∧ DenseHdrFrame h0 h8 ∧ SubstHdrBounds h8 ∧
  ArrLensOk h8 substBinsArrs vs8 ∧ SubstRewriteInvW F0 F_cur h8 vs8 ∧
  DenseWatchLargeOk (h8.set_oom 1#64) vs8 ∧ h8.fuel.toNat ≤ h0.fuel.toNat ∧
  h8.arena_len = h0.arena_len ∧ h8.first_reducible = h0.first_reducible ∧
  arenaClauseRefs vs8.arena h8.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
  ReprEquiv F_cur h8.cur_vars.toNat vs8.repr ∧
  (∀ l' < 2 * h8.cur_vars.toNat, Spec.Arena.arenaWatchLargePairs vs8.watch_stk
    (watchOff vs8.watch_vec l') (watchSize vs8.watch_vec l') = []) ∧
  vs8.glue_used[23]? = vs0.glue_used[23]?

section Kit
private theorem rb_add1_64 {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem rb_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem rb_lt_2m {a m : Nat} (h : a / 2 < m) : a < 2 * m :=
  Nat.mul_comm m 2 ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp h
private theorem rb_2a1_lt {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) : 2 * a + 1 < 4 * mv :=
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)))
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)
private theorem rb_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) := by
  subst hn; congr 1
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem rb_addr1_64 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) := by
  subst hn; rw [Nat.one_mul]; congr 1
  exact BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat idx.isLt])
private theorem rb_addr1_32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) :=
  rb_addr1_64 (bv32_setWidth64_toNat idx)
private theorem rb_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem rb_nb_self (h : FullHdr) : h.set_num_binary h.num_binary = h := by cases h; rfl
private theorem rb_fl_self (vs : ArrVals) : { vs with flags := vs.flags } = vs := by cases vs; rfl
private theorem rb_m6Ext_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩
private theorem rb_mod2p31 (w : BitVec 32) : w.toNat % 2 ^ 31 = (w &&& 0x7FFFFFFF#32).toNat := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
private theorem rb_set_oom_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substBinsArrs vs)
    (hinv : SubstRewriteInvW F0 F_cur h vs) (oom : BitVec 64) :
    let h' := h.set_oom oom
    DenseHdrFrame h h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substBinsArrs vs ∧
    SubstRewriteInvW F0 F_cur h' vs :=
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ⟨hfr, substHdrBounds_of_denseFrame hfr { hb.dense with } hb,
   Lib.arrLensOk_subset_congr_hdr rfl (fun _ ha => ha) hlen,
   ⟨⟨coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom) rfl rfl rfl rfl rfl rfl rfl
      hinv.core.witness, hinv.core.cur_level_zero, hinv.core.arena_nodup, hinv.core.dense_zero⟩,
    hinv.lit_mark_zero⟩⟩
private theorem rb_push_to_outer {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c) (hl_lt : l < 2 * h0.cur_vars.toNat) :
    RbOuterPure F0 F_cur h0 h4 vs0 vs4 (l + 1) un :=
  have hfr := rbHdrEq_denseFrame hp.hdr_eq
  have hmv : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  ⟨hp.hdr_eq, hp.hb, hp.len, hp.inv_core, hp.wat, hp.oom_z, hp.fuel_eq, hp.alen_eq, hp.ar_eq,
   hp.repr_ok, Nat.succ_le_of_lt hl_lt, hmv ▸ hp.un_le, fun k hk => hfr.cur_vars ▸ hp.ustk_ok k hk,
   fun x hx hnz => hp.lm_cov x (hmv ▸ hx) hnz,
   fun l' hl' => hp.cleared_below l' (Nat.lt_succ_iff.mp hl'), hp.rest_eq⟩
private theorem rb_push_to_clear {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h4 : FullHdr} {vs0 vs4 : ArrVals} {l rl_n dn un c : Nat}
    (hp : RbPushPure F0 F_cur h0 h4 vs0 vs4 l rl_n dn un c) :
    RbClearLmPure F0 F_cur h0 h4 vs0 vs4 un 0 :=
  have hfr := rbHdrEq_denseFrame hp.hdr_eq
  have hmv : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  ⟨hp.hdr_eq, hp.hb, hp.len, hp.inv_core, hp.wat, hp.fuel_eq, hp.alen_eq, hp.ar_eq, hp.repr_ok,
   Nat.zero_le _, hmv ▸ hp.un_le, fun k hk => hfr.cur_vars ▸ hp.ustk_ok k hk,
   fun x hx hnz => by
     obtain ⟨k, hk, heq⟩ := hp.lm_cov x (hmv ▸ hx) hnz; exact ⟨k, Nat.zero_le _, hk, heq⟩,
   hp.rest_eq⟩

variable {A A' B B' C R : Mem 64 → Prop} {m : Mem 64} {G : Prop} {P : Mem 64 → Prop}
private theorem sep_ar (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_al (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem ex_l (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨B ⋆ R, sep_ar h⟩
private theorem ex_l2 (h : ∃ R, (((A ⋆ B) ⋆ C) ⋆ R) m) : ∃ R, (A ⋆ R) m := ex_l (ex_l h)
private theorem ex_r (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (B ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨A ⋆ R, sep_ar (sep_comm A B ▸ h)⟩
private theorem sep_l_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_ar h) fun m' hm' => hk m' (sep_al hm')
private theorem sep_l2_u (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : (((A ⋆ B) ⋆ C) ⋆ R) m) (hk : ∀ m', (((A' ⋆ B) ⋆ C) ⋆ R) m' → P m') : G :=
  sep_l_u (sep_l_u f) h hk
private theorem sep_r_u (f : ∀ {R}, (B ⋆ R) m → (∀ m', (B' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_ar (sep_comm A B ▸ h)) fun m' hm' => hk m' (sep_comm B' A ▸ sep_al hm')

variable {F : SubstExtraFrame} {hp : BitVec 64} {ext : List (BitVec 64)}
  {h h0 h_out h1 h2 : FullHdr} {vs : ArrVals}
private theorem rb0_hdr (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (Eq (h1.At hp) ⋆ R') m := ex_l (ex_l2 (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))))
private theorem rb0_lm (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i8) h0.lit_mark vs.lit_mark ⋆ R') m :=
  ex_r (ex_l2 (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))))
private theorem rb0_rp (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.repr vs.repr ⋆ R') m := ex_r (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem rb0_ustk (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.shrink_stk vs.shrink_stk ⋆ R') m :=
  ex_r (ex_l (ex_l2 (ex_l2 ⟨R, hm⟩)))
private theorem rb0_sb (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ R') m := ex_r (ex_l2 (ex_l2 ⟨R, hm⟩))
private theorem rb0_va (hfr0 : DenseHdrFrame h0 h_out)
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i8) h0.values vs.values ⋆ R') m := by
  obtain ⟨R', h⟩ := ex_r (ex_l ⟨R, hm⟩)
  rw [ArrSet.congr_hdr hfr0.cfg.symm,
    ArrSet.carve (as := rbScanRest) [.values] (by decide) (by decide) (by decide),
    ArrSet.cons, ArrSet.nil, sep_emp] at h
  exact ⟨_, sep_ar h⟩
private theorem rb0_lvl (hfr0 : DenseHdrFrame h0 h_out)
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.level vs.level ⋆ R') m := by
  obtain ⟨R', h⟩ := ex_r (ex_l ⟨R, hm⟩)
  rw [ArrSet.congr_hdr hfr0.cfg.symm,
    ArrSet.carve (as := rbScanRest) [.level] (by decide) (by decide) (by decide),
    ArrSet.cons, ArrSet.nil, sep_emp] at h
  exact ⟨_, sep_ar h⟩
private theorem rb_m6_hdr (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    ∃ R', (Eq (h.At hp) ⋆ R') m := ex_l (ex_l2 ⟨R, hm⟩)
private theorem rb_m6_to_sub (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m :=
  sep_al (sep_al (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_rot2))
    (sep_mono_r (fun _ => sep_rot2) (sep_ar (sep_ar (sep_ar hm))))))
private theorem rb_sub_to_m6
    (hm : (SubstMem hp h substBinsArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m) :
    (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m :=
  sep_al (sep_al (sep_al (sep_mono_r (fun _ => sep_rot2)
    (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_rot2)) (sep_ar (sep_ar hm))))))
private theorem rb0_upd_hdr (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (Eq (h1.At hp) ⋆ R') m → (∀ m', (Eq (h2.At hp) ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h2 vs R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l_u step))))) hm hk
private theorem rb0_upd_lm {lm' : List (BitVec 8)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i8) h0.lit_mark vs.lit_mark ⋆ R') m →
      (∀ m', (array (t := i8) h0.lit_mark lm' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with lit_mark := lm' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_r_u step))))) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢; rw [rb_arrSet_scanRest_lm]; exact hm')
private theorem rb0_upd_wv {wv' : List (BitVec 32)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.watch_vec vs.watch_vec ⋆ R') m →
      (∀ m', (array (t := i32) h0.watch_vec wv' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with watch_vec := wv' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step))))) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢; rw [rb_arrSet_scanRest_wv]; exact hm')
private theorem rb0_upd_ws {ws' : List (BitVec 32)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.watch_stk vs.watch_stk ⋆ R') m →
      (∀ m', (array (t := i32) h0.watch_stk ws' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with watch_stk := ws' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step)))) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢
              rw [rb_arrSet_scanRest_congr (vs' := { vs with watch_stk := ws' }) fun _ _ hn =>
                Lib.arrVals_get_set_ne_of_not_mem (b := .watch_stk) hn (by decide) ws']
              exact hm')
private theorem rb0_upd_ustk {us' : List (BitVec 32)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.shrink_stk vs.shrink_stk ⋆ R') m →
      (∀ m', (array (t := i32) h0.shrink_stk us' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with shrink_stk := us' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_l_u (sep_r_u step))) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢
              rw [rb_arrSet_scanRest_congr (vs' := { vs with shrink_stk := us' }) fun _ _ hn =>
                Lib.arrVals_get_set_ne_of_not_mem (b := .shrink_stk) hn (by decide) us']
              exact hm')
private theorem rb0_upd_sb {sb' : List (BitVec 32)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ R') m →
      (∀ m', (array (t := i32) h0.scratch_buf sb' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with scratch_buf := sb' } R m' → P m') : G :=
  sep_l2_u (sep_l2_u (sep_r_u step)) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢
              rw [rb_arrSet_scanRest_congr (vs' := { vs with scratch_buf := sb' }) fun _ _ hn =>
                Lib.arrVals_get_set_ne_of_not_mem (b := .scratch_buf) hn (by decide) sb']
              exact hm')
private theorem rb0_upd_fl {fl' : List (BitVec 32)} (hm : RbScanMem0 F hp ext h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.flags vs.flags ⋆ R') m →
      (∀ m', (array (t := i32) h0.flags fl' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RbScanMem0 F hp ext h0 h_out h1 { vs with flags := fl' } R m' → P m') : G :=
  sep_l2_u (sep_l_u (sep_r_u step)) hm fun m' hm' =>
    hk m' (by dsimp only [RbScanMem0] at hm' ⊢
              rw [rb_arrSet_scanRest_congr (vs' := { vs with flags := fl' }) fun _ _ hn =>
                Lib.arrVals_get_set_ne_of_not_mem (b := .flags) hn (by decide) fl']
              exact hm')

variable {Γ : Env} {Q : Post [.bool]} {X : XPost}
private theorem rb_wp_call {ps rets : List Ty} {f : String} {args : Tup (Arg Val) ps}
    {vs_a : Tup Val ps} {k : Tup Val rets → Expr Val Cont [.bool]} {S : Spec ps rets}
    (hf : Γ.Has f S) (hvs : vals args = vs_a)
    (hcall : S vs_a m (fun r m' => wp Γ Q X (k r) m') X) : wp Γ Q X (.call f args k) m :=
  head_wp_call hvs (hf vs_a m _ X hcall)
private theorem rb_ld_hdr {h : FullHdr} {off : Nat} {val : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  rcases hm with ⟨R, hm⟩; refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk
private theorem rb_st_hdr {h h' : FullHdr} {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem rb_st_hdr_m6 (hF : SubstExtraFrameOk F) {h h' : FullHdr} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hfr : DenseHdrFrame h h')
    (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m)
    (hk : ∀ m', (SubstM6Mem hp h' ext substBinsArrs vs ⋆ F hp h' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  rb_st_hdr hoff hslice hupd (sep_ar (sep_ar (sep_ar hm))) fun m' hm' => hk m' (by
    have h1 := sep_al (sep_al (sep_al hm')); unfold SubstM6Mem at h1 ⊢
    rw [ArrSet.congr_hdr hfr.cfg, hF hp h h' hfr] at h1; exact h1)
private theorem rb_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem rb_shr1_64 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.lshr i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := x) rfl rfl hk
private theorem rb_ld32_64 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  Exists.elim hm fun _ h => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (rb_addr4 hn) hlt h hk
private theorem rb_ld32_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| rb_ld32_64 (bv32_setWidth64_toNat idx) hlt hm hk
private theorem rb_st32_64 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (rb_addr4 hn) hlt hm hk
private theorem rb_ld8_64 {base idx : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    {k : BitVec 8 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : ∃ R, (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  Exists.elim hm fun _ h => head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (rb_addr1_64 hn) hlt h hk
private theorem rb_ld8_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {k : BitVec 8 → Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var base, .var z.1, ())) fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| rb_ld8_64 (bv32_setWidth64_toNat idx) hlt hm hk
private theorem rb_st8_u32 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {v : BitVec 32} {k : Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat (v.setWidth 8)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var base, .var z.1, ())) fun p =>
      .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun pv =>
      .store (t := i8) (.var pv.1) (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (rb_addr1_32 base idx) hlt hm hk
private theorem rb_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem rb_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem rb_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem rb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem rb_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem rb_i8_cmp0 {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : op.evalBits (v.signExtend 32) 0#32 = true → wp Γ Q X e₁ m)
    (hF : op.evalBits (v.signExtend 32) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sx =>
      .let_ (Op.mk (.sext 8 32) (.var z.1, ())) fun sz =>
      .let_ (Op.mk (.cmp op i32 .bool rfl) (.var sx.1, .var sz.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext_lit (by decide) rfl <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF
private theorem rb_u8_eq0 {v : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : v = 0#8 → wp Γ Q X e₁ m) (hF : v ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z =>
      .let_ (Op.mk (.zext 8 32) (.var v, ())) fun zx =>
      .let_ (Op.mk (.zext 8 32) (.var z.1, ())) fun zz =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var zx.1, .var zz.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext_lit (by decide) rfl <| rb_jnz_eq
    (fun heq => hT ((bv8_zext32_zero_iff v).mp heq)) (fun hne => hF (fun h => hne (h ▸ rfl)))
end Kit

/-! ## 3. Binary-Watch Branch WP Proof (`rb_del_bin_wp`, `rb_bin_step`) -/

private theorem rb_del_bin_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp l : BitVec 64} {ot : BitVec 32} {h0 h_out h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hlen : ArrLensOk h1 substBinsArrs vs1)
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs1 R m)
    (hJ : ∀ nb' fl' m', fl'.length = vs1.flags.length →
      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m' →
      J () m') :
    wp Γ Q X (rbDelBinSub hp h0.values h0.flags h0.level h0.cur_vars l ot (J, ())) m := by
  have hmv1 : h1.max_vars = h0.max_vars :=
    (congrArg FullHdrCfg.max_vars hfr1.cfg).trans (congrArg FullHdrCfg.max_vars hfr0.cfg)
  have hval_len : vs1.values.length = 2 * h0.max_vars.toNat := hmv1 ▸ hlen .values (by decide)
  have hlvl_len : vs1.level.length = h0.max_vars.toNat := hmv1 ▸ hlen .level (by decide)
  have hfl_len : vs1.flags.length = h0.max_vars.toNat := hmv1 ▸ hlen .flags (by decide)
  dsimp only [rbDelBinSub]
  refine head_wp_zext rfl (by decide) <| rb_jnz_ult (fun _ => ?_) (fun _ =>
    head_wp_jump rfl rfl (hJ h1.num_binary vs1.flags m rfl (rb_nb_self h1 ▸ rb_fl_self vs1 ▸ hm)))
  refine wp_join0 (fun m_nb => ∃ nb',
      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') vs1 R m_nb)
    (fun _ m_nb ⟨nb', hm_nb⟩ => ?_) (fun _ hJnb =>
      rb_ld_hdr (by decide) (FullHdr.slice_num_binary h1) (rb0_hdr hm) <| rb_jnz_ugt
        (fun _ => rb_ld_hdr (by decide) (FullHdr.slice_num_binary h1) (rb0_hdr hm) <|
          head_wp_sub rfl rfl <| rb0_upd_hdr hm
          (fun h hk => rb_st_hdr (by decide) (FullHdr.slice_num_binary h1)
            (FullHdr.set_num_binary_toBytes h1 _) h hk)
          fun m' hm' => head_wp_jump rfl rfl (hJnb m' ⟨h1.num_binary - 1#64, hm'⟩))
        (fun _ => head_wp_jump rfl rfl (hJnb m ⟨h1.num_binary, rb_nb_self h1 ▸ hm⟩)))
  refine wp_join0 (fun m1 => ∃ fl1, fl1.length = vs1.flags.length ∧
      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl1 } R m1)
    (fun _ m1 ⟨fl1, hfl1, hm1⟩ => ?_) (fun _ hJ1 => ?_)
  · refine wp_join0 (fun m2 => ∃ fl2, fl2.length = vs1.flags.length ∧
        RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl2 } R m2)
      (fun _ m2 ⟨fl2, hfl2, hm2⟩ => head_wp_jump rfl rfl (hJ nb' fl2 m2 hfl2 hm2)) (fun _ hJ2 => ?_)
    refine head_wp_zext rfl (by decide) <| rb_shr1_64 <| rb_jnz_ult (fun hot_cv => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ2 m1 ⟨fl1, hfl1, hm1⟩))
    have hot_d2 : (ot.setWidth 64 >>> (1 : Nat)).toNat = ot.toNat / 2 := by
      rw [bv64_ushr1_nat_toNat, bv32_setWidth64_toNat]
    have hot_mv : ot.toNat / 2 < h0.max_vars.toNat := Nat.lt_of_lt_of_le (hot_d2 ▸ hot_cv) hcv_le
    have hot_va : ot.toNat < vs1.values.length := hval_len.symm ▸ rb_lt_2m hot_mv
    have hot_fl : (ot >>> (1 : Nat)).toNat < fl1.length :=
      bv32_shr1_toNat ot ▸ hfl1.symm ▸ hfl_len.symm ▸ hot_mv
    have hot_lv : (ot >>> (1 : Nat)).toNat < vs1.level.length :=
      bv32_shr1_toNat ot ▸ hlvl_len.symm ▸ hot_mv
    have hm1_va := rb0_va hfr0 hm1; have hm1_lv := rb0_lvl hfr0 hm1
    refine wp_join0 (fun m_b => m1 = m_b) (fun _ _ hmeq => ?_) (fun _ hJb => ?_)
    · rcases hmeq with rfl; dsimp only [Blocks.get]
      refine head_wp_lshr_imm (c := 1) rfl (by decide) <| rb0_upd_fl hm1
        (fun h hk => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
          rb_ld32_u32 hot_fl ⟨_, h⟩ <| head_wp_or rfl rfl <|
          wp_store_array (t := i32) (by decide) (rb_addr4 (bv32_setWidth64_toNat _)) hot_fl h hk)
        fun m' hm' => head_wp_jump rfl rfl (hJ2 m' ⟨_, List.length_set.trans hfl1, hm'⟩)
    · exact rb_ld8_u32 hot_va hm1_va <| rb_i8_cmp0
        (fun _ => head_wp_jump rfl rfl (hJb m1 rfl))
        (fun _ => head_wp_lshr_imm (c := 1) rfl (by decide) <| rb_ld32_u32 hot_lv hm1_lv <|
          rb_jnz_ne (fun _ => head_wp_jump rfl rfl (hJb m1 rfl))
            (fun _ => head_wp_jump rfl rfl (hJ2 m1 ⟨fl1, hfl1, hm1⟩)))
  · refine rb_shr1_64 <| rb_jnz_ult (fun hl_cv => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ1 m_nb ⟨vs1.flags, rfl, rb_fl_self vs1 ▸ hm_nb⟩))
    have hl_d2 : (l >>> (1 : Nat)).toNat = l.toNat / 2 := bv64_ushr1_nat_toNat l
    have hl_mv : l.toNat / 2 < h0.max_vars.toNat := Nat.lt_of_lt_of_le (hl_d2 ▸ hl_cv) hcv_le
    have hl_va : l.toNat < vs1.values.length := hval_len.symm ▸ rb_lt_2m hl_mv
    have hl_fl : l.toNat / 2 < vs1.flags.length := hfl_len.symm ▸ hl_mv
    have hl_lv : l.toNat / 2 < vs1.level.length := hlvl_len.symm ▸ hl_mv
    have hm_va := rb0_va hfr0 hm_nb; have hm_lv := rb0_lvl hfr0 hm_nb
    refine wp_join0 (fun m_b => m_nb = m_b) (fun _ _ hmeq => ?_) (fun _ hJb => ?_)
    · rcases hmeq with rfl; dsimp only [Blocks.get]
      refine rb_shr1_64 <| rb0_upd_fl hm_nb
        (fun h hk => head_wp_mul rfl rfl <| head_wp_add rfl rfl <| rb_shr1_64 <|
          rb_ld32_64 hl_d2 hl_fl ⟨_, h⟩ <| head_wp_or rfl rfl <|
          wp_store_array (t := i32) (by decide) (rb_addr4 hl_d2) hl_fl h hk)
        fun m' hm' => head_wp_jump rfl rfl (hJ1 m' ⟨_, List.length_set, hm'⟩)
    · exact rb_ld8_64 rfl hl_va hm_va <| rb_i8_cmp0
        (fun _ => head_wp_jump rfl rfl (hJb m_nb rfl))
        (fun _ => rb_shr1_64 <| rb_ld32_64 hl_d2 hl_lv hm_lv <|
          rb_jnz_ne (fun _ => head_wp_jump rfl rfl (hJb m_nb rfl))
            (fun _ => head_wp_jump rfl rfl (hJ1 m_nb ⟨vs1.flags, rfl, rb_fl_self vs1 ▸ hm_nb⟩)))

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
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hsc_out : h_out.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hcv_out ▸ hmv_out ▸ hcv_le_o
  have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    rb_u64_shl1_toNat h0.cur_vars (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le0)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx0 (by decide)) (by decide)))
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := hcv_out ▸ hl_lt
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hsc1 : h1.scratch_cap = h_out.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := hwc1 ▸ hin.len .watch_stk (by decide)
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat :=
    hmv1 ▸ hin.len .lit_mark (by decide)
  have hrpl1 : vs1.repr.length = 2 * h_out.max_vars.toNat := hmv1 ▸ hin.len .repr (by decide)
  have hustl1 : vs1.shrink_stk.length = h_out.max_vars.toNat :=
    hmv1 ▸ hin.len .shrink_stk (by decide)
  have hdbl1 : vs1.scratch_buf.length = h_out.scratch_cap.toNat :=
    hsc1 ▸ hin.len .scratch_buf (by decide)
  have hp_wcap : p.toNat < h_out.wcap.toNat := Nat.lt_of_lt_of_le hp_lt hend_le
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := bv64_add1_toNat
    (Nat.lt_trans (Nat.succ_lt_succ hp_wcap) (Nat.lt_trans (Nat.succ_lt_succ ho.hb.dense.wcap_lt)
      (by decide)))
  obtain ⟨hne_ff, hot_lt, hrot_lt, hrl_lt, hent_bin, hent_sub, hrem_p1⟩ :=
    rb_bin_prep ho hin hl_lt_o hp_lt hw0_eq hfl_ne
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_lt_o : ot.toNat < 2 * h_out.cur_vars.toNat := (rb_mod2p31 w0).symm ▸ hot_lt
  have hot_rp : ot.toNat < vs1.repr.length :=
    hrpl1.symm ▸ Nat.lt_of_lt_of_le hot_lt_o (Nat.mul_le_mul_left 2 hcv_le_o)
  let rot := vs1.repr[ot.toNat]'hot_rp
  have hrot_get : vs1.repr[ot.toNat]?.getD 0#32 = rot := (rb_getD hot_rp).symm
  rw [hrot_get] at hrot_lt hent_sub; rw [hrl_eq] at hrl_lt hent_sub
  dsimp only [rbBinStepAst, rbBinStepSub]
  refine wp_join_state1 (α := BitVec 32) id (fun rot_v mr => rot = rot_v ∧ m1 = mr)
    (fun _ _ _ ⟨hrot_eq, hmeq⟩ => ?_) (fun _ hJrot => head_wp_zext rfl (by decide) <| rb_jnz_ult
      (fun _ => rb_ld32_u32 hot_rp (rb0_rp hm1) <| head_wp_jump rfl rfl (hJrot rot m1 ⟨rfl, rfl⟩))
      (fun hge => False.elim <| Nat.not_lt.mpr (hnlits ▸ (bv32_setWidth64_toNat ot) ▸ hge)
        (hcv_out ▸ hot_lt_o)))
  rcases hrot_eq with rfl; rcases hmeq with rfl
  refine wp_join_state (ts := [i64, i64, .bool, i64])
    (α := BitVec 64 × BitVec 64 × Bool × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s m2 => ∃ h2 vs2,
      RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
        (watchSize vs_out.watch_vec l.toNat) s.2.1.toNat s.1.toNat (p + 1).toNat s.2.2.2.toNat ∧
      RbScanMem0 F hp ext h0 h_out h2 vs2 R m2)
    (fun _ s m2 h => head_wp_jump rfl rfl (hJ1 s.1 s.2.1 s.2.2.1 s.2.2.2 m2 h)) (fun _ hBin => ?_)
  refine wp_join0 (fun md => m1 = md) (fun _ _ hmeq => ?_) (fun _ hJdel => ?_)
  · rcases hmeq with rfl; dsimp only [Blocks.get]
    refine wp_join0 (fun m_d => ∃ (nb' : BitVec 64) (fl' : List (BitVec 32)),
        fl'.length = vs1.flags.length ∧
        RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m_d)
      (fun _ m_d ⟨nb', fl', hfl', hm_d⟩ => head_wp_jump rfl rfl <|
        hBin (un, dn, ovf, q) m_d
          ⟨_, { vs1 with flags := fl' },
           hp1.symm ▸ rb_bin_drop_step (rb_inner1_set_flags hin hfl') hp_lt hrem_p1, hm_d⟩)
      (fun _ hNb => rb_del_bin_wp hfr0 hfr1 hcv_le0 hin.len hm1
        fun nb' fl' m' hfl' hm' => hNb m' ⟨nb', fl', hfl', hm'⟩)
  · refine head_wp_zext rfl (by decide) <| rb_jnz_uge
      (fun _ => head_wp_jump rfl rfl (hJdel m1 rfl)) (fun _ => head_wp_xor rfl rfl <| rb_jnz_eq
        (fun _ => head_wp_jump rfl rfl (hJdel m1 rfl)) (fun _ => ?_))
    refine wp_join_state (ts := [i64, i64, .bool, i64])
      (α := BitVec 64 × BitVec 64 × Bool × BitVec 64)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
      (fun s m2 => ∃ h2 vs2,
        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
          (watchSize vs_out.watch_vec l.toNat) s.2.1.toNat s.1.toNat (p + 1).toNat s.2.2.2.toNat ∧
        RbScanMem0 F hp ext h0 h_out h2 vs2 R m2)
      (fun _ s m2 h => head_wp_jump rfl rfl (hBin s m2 h)) (fun _ hJmid => ?_)
    refine rb_jnz_eq (fun hrot_rl => ?_) (fun _ => ?_)
    · have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat]) := by
        dsimp only [Arg.val, id] at hrot_rl; exact entails_unit_of_dup (hrot_rl ▸ hent_sub)
      refine wp_join0 (fun m_nb => ∃ (nb' : BitVec 64) (fl' : List (BitVec 32)),
          fl'.length = vs1.flags.length ∧
          RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m_nb)
        (fun _ m_nb ⟨nb', fl', hfl', hm_nb⟩ => ?_)
        (fun _ hNb => rb_del_bin_wp hfr0 hfr1 hcv_le0 hin.len hm1
          fun nb' fl' m' hfl' hm' => hNb m' ⟨nb', fl', hfl', hm'⟩)
      let h1_nb := h1.set_num_binary nb'
      let vs1_fl : ArrVals := { vs1 with flags := fl' }
      have hin_fl := rb_inner1_set_flags hin hfl'
      have hhdr_nb : RbHdrEq h_out h1_nb := rbHdrEq_set_num_binary hin.hdr_eq nb'
      have hin_nb : RbInner1Pure F_cur h_out h1_nb vs_out vs1_fl l.toNat
          (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
          dn.toNat un.toNat p.toNat q.toNat :=
        ⟨hhdr_nb, hin_fl.wlen_eq, hin_fl.oom_z,
         Lib.arrLensOk_subset_congr_hdr
           ((rbHdrEq_denseFrame hin.hdr_eq).cfg.symm.trans (rbHdrEq_denseFrame hhdr_nb).cfg)
           (fun _ ha => ha) hin_fl.len,
         hin_fl.wvec_eq, hin_fl.repr_eq, hin_fl.rest_eq, hin_fl.q_lo, hin_fl.qp, hin_fl.p_hi,
         hin_fl.dn_le, hin_fl.un_le, hin_fl.tail_eq, hin_fl.out_eq, hin_fl.rem, hin_fl.kept,
         hin_fl.kept_bin, hin_fl.dbuf_ok, hin_fl.ustk_ok, hin_fl.lm_cov⟩
      refine wp_join_state1 (α := BitVec 64) id (fun un' m_u => ∃ vs_u,
          RbInner1Pure F_cur h_out h1_nb vs_out vs_u l.toNat (watchOff vs_out.watch_vec l.toNat)
            (watchSize vs_out.watch_vec l.toNat) dn.toNat un'.toNat p.toNat q.toNat ∧
          RbScanMem0 F hp ext h0 h_out h1_nb vs_u R m_u)
        (fun _ un' m_u ⟨vs_u, hin_u, hm_u⟩ => head_wp_jump rfl rfl <|
          hJmid (un', dn, ovf, q) m_u
            ⟨h1_nb, vs_u, hp1.symm ▸ (by dsimp only [h1_nb]; cases h1; rfl :
              h1_nb.set_num_binary nb' = h1_nb) ▸ rb_bin_drop_step (nb' := nb') hin_u hp_lt hrem_p1,
             hm_u⟩)
        (fun _ hJu => ?_)
      have hrl_lm : rl.toNat < vs1_fl.lit_mark.length :=
        hlml1.symm ▸ Nat.lt_of_lt_of_le hrl_lt (Nat.mul_le_mul_left 2 hcv_le_o)
      refine head_wp_zext rfl (by decide) <| rb_jnz_ult
        (fun _ => rb_ld8_u32 hrl_lm (rb0_lm hm_nb) <|
        rb_u8_eq0 (fun _ => rb_jnz_ult (fun hun_lt_mv => ?_)
          (fun _ => head_wp_jump rfl rfl (hJu un m_nb ⟨vs1_fl, hin_nb, hm_nb⟩)))
          (fun _ => head_wp_jump rfl rfl (hJu un m_nb ⟨vs1_fl, hin_nb, hm_nb⟩)))
        (fun _ => head_wp_jump rfl rfl (hJu un m_nb ⟨vs1_fl, hin_nb, hm_nb⟩))
      have hun_lt : un.toNat < h_out.max_vars.toNat := hmv_out ▸ hun_lt_mv
      have hun1 := rb_add1_64 hun_lt_mv
      have hun_us : un.toNat < vs1_fl.shrink_stk.length := hustl1.symm ▸ hun_lt
      refine rb0_upd_lm hm_nb (fun h hk => rb_st8_u32 hrl_lm h hk) fun _ hm_u1 =>
        rb0_upd_ustk hm_u1 (fun h hk => rb_st32_64 rfl hun_us h hk) fun m_u2 hm_u2 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJu (un + 1#64) m_u2 ?_
      have h' := rb_bin_unit_step ho.hb hin_nb hp_lt hun_lt hrl_lt hent_u hrem_p1 (nb' := nb')
      have hid : h1_nb.set_num_binary nb' = h1_nb := by dsimp only [h1_nb]; cases h1; rfl
      rw [hid] at h'
      exact ⟨_, hun1.symm ▸ ⟨hin_nb.hdr_eq, hin_nb.wlen_eq, hin_nb.oom_z, h'.len, hin_nb.wvec_eq,
        hin_nb.repr_eq, fun a ha hn =>
          (Lib.arrVals_get_set_ne_of_not_mem (b := .shrink_stk) hn (by decide) _).trans <|
          (Lib.arrVals_get_set_ne_of_not_mem (b := .lit_mark) hn (by decide) _).trans
            (hin_nb.rest_eq a ha hn),
        hin_nb.q_lo, hin_nb.qp, hin_nb.p_hi, hin_nb.dn_le, h'.un_le, hin_nb.tail_eq, hin_nb.out_eq,
        hin_nb.rem, hin_nb.kept, hin_nb.kept_bin, hin_nb.dbuf_ok, h'.ustk_ok, h'.lm_cov⟩, hm_u2⟩
    · refine head_wp_and rfl rfl <| head_wp_or rfl rfl ?_
      let dst := (rot &&& 0x7FFFFFFF#32) ||| 0x80000000#32
      refine wp_join_state (ts := [i64, .bool, i64]) (α := BitVec 64 × Bool × BitVec 64)
        (fun s => (s.1, s.2.1, s.2.2, ()))
        (fun s m2 => ∃ vs2,
          RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
            (watchSize vs_out.watch_vec l.toNat) s.1.toNat un.toNat (p + 1).toNat s.2.2.toNat ∧
          RbScanMem0 F hp ext h0 h_out h1 vs2 R m2)
        (fun _ s m2 ⟨vs2, hin2, hm2⟩ => head_wp_jump rfl rfl
          (hJmid (un, s.1, s.2.1, s.2.2) m2 ⟨h1, vs2, hin2, hm2⟩)) (fun _ hJk => ?_)
      refine head_wp_trunc rfl (by decide) <| rb_jnz_eq (fun hrl_l => ?_) (fun _ => ?_)
      · have hq_wcap : q.toNat < h_out.wcap.toNat := Nat.lt_of_le_of_lt hin.qp hp_wcap
        have hq1 : (q + 1#64).toNat = q.toNat + 1 := bv64_add1_toNat
          (Nat.lt_trans (Nat.succ_lt_succ hq_wcap)
            (Nat.lt_trans (Nat.succ_lt_succ ho.hb.dense.wcap_lt) (by decide)))
        have hq_ws : q.toNat < vs1.watch_stk.length := hwsl1.symm ▸ hq_wcap
        have hrl_toNat : rl.toNat = l.toNat := (congrArg BitVec.toNat hrl_l).trans <|
          bv64_setWidth32_toNat (Nat.lt_of_lt_of_le hl_lt (Nat.le_trans
            (Nat.mul_le_mul_left 2 hcv_le0) (Nat.le_of_lt (Nat.lt_trans
              (Nat.mul_lt_mul_of_pos_left hmx0 (by decide)) (by decide)))))
        exact rb0_upd_ws hm1 (fun h hk => rb_st32_64 rfl hq_ws h hk) fun m_k hm_k =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJk (dn, ovf, q + 1#64) m_k
            ⟨_, hp1.symm ▸ hq1.symm ▸ rb_bin_keep_same_step ho.hb hin rfl hp_lt hend_le hrot_lt
              (hrl_toNat ▸ hent_sub) hrem_p1, hm_k⟩
      · refine wp_join_state (ts := [i64, .bool]) (α := BitVec 64 × Bool) (fun s => (s.1, s.2, ()))
          (fun s m2 => ∃ vs2,
            RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
              (watchSize vs_out.watch_vec l.toNat) s.1.toNat un.toNat (p + 1).toNat q.toNat ∧
            RbScanMem0 F hp ext h0 h_out h1 vs2 R m2)
          (fun _ s m2 h => head_wp_jump rfl rfl (hJk (s.1, s.2, q) m2 h)) (fun _ hJb => ?_)
        refine rb_jnz_ult (fun hdn_lt0 => ?_) (fun _ => head_wp_jump rfl rfl <|
          hJb (dn, true) m1 ⟨vs1, hp1.symm ▸ (rb_nb_self h1 ▸
            rb_bin_drop_step hin hp_lt hrem_p1 (nb' := h1.num_binary)), hm1⟩)
        have hdn_lt : dn.toNat < h_out.scratch_cap.toNat := hsc_out ▸ hdn_lt0
        have hdn1 := rb_add1_64 hdn_lt0
        exact rb0_upd_sb hm1 (fun h hk => rb_st32_64 rfl (hdbl1.symm ▸ hdn_lt) h hk) fun m_b hm_b =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJb (dn + 1#64, ovf) m_b
            ⟨_, hp1.symm ▸ hdn1.symm ▸ rb_bin_keep_buf_step ho.hb hin rfl hp_lt hdn_lt hrot_lt
              (hrl_eq.symm ▸ hent_sub) hrem_p1, hm_b⟩

/-! ## 4. Post-Scan OOM Clear & Watch Push WP Proof (`rb_clear_oom`, `rb_post_scan`) -/

private theorem rb_clear_oom {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
    {Q : Post [.bool]} {X : XPost} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp un : BitVec 64} {h0 h4 : FullHdr} {ext : List (BitVec 64)} {vs0 vs4 : ArrVals}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hc4 : RbClearLmPure F0 F_cur h0 h4 vs0 vs4 un.toNat 0)
    (hm_ext : M6Geom hp ext)
    (hm4 : (SubstM6Mem hp h4 ext substBinsArrs vs4 ⋆ F hp h4 ⋆ R) m4)
    (hQ : RbQPost F F0 F_cur hp h0 ext vs0 R Q) :
    wp Γ Q X (rbClearOomSub hp h0.lit_mark h0.shrink_stk un) m4 := by
  have hfr04 := rbHdrEq_denseFrame hc4.hdr_eq
  have hmv4 : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr04.cfg
  have hcv_le4 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hfr04.cur_vars ▸ hmv4 ▸ hc4.hb.dense.cur_vars_le
  dsimp only [rbClearOomSub]
  refine wp_while_state1 (α := BitVec 64) id (fun k => un.toNat - k.toNat)
    (fun k mk => ∃ vsk, RbClearLmPure F0 F_cur h0 h4 vs0 vsk un.toNat k.toNat ∧
      RbScanMem0 F hp ext h0 h4 h4 vsk R mk)
    (fun _ hJk => head_wp_jump rfl rfl <| hJk 0#64 m4
      ⟨vs4, hc4, rb_open_mem0 hF hfr04 (rbHdrEq_refl h4) hm4⟩) ?_
  rintro _ k mk ⟨vsk, hck, hmk⟩ hJk; dsimp only [Blocks.get]
  have hul_4 : vsk.shrink_stk.length = h0.max_vars.toNat :=
    hmv4 ▸ hck.len .shrink_stk (by decide)
  have hlml_4 : vsk.lit_mark.length = 2 * h0.max_vars.toNat :=
    hmv4 ▸ hck.len .lit_mark (by decide)
  refine rb_jnz_ult (fun hk_lt => ?_) (fun hk_ge => ?_)
  · dsimp only [Arg.val, id] at hk_lt
    have hk1 := rb_add1_64 hk_lt
    have hk_us : k.toNat < vsk.shrink_stk.length := hul_4.symm ▸ Nat.lt_of_lt_of_le hk_lt hck.un_le
    obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
    have hul_eq : vsk.shrink_stk[k.toNat]'hk_us = vsk.shrink_stk[k.toNat]?.getD 0#32 :=
      rb_getD hk_us
    have hul_lm : (vsk.shrink_stk[k.toNat]'hk_us).toNat < vsk.lit_mark.length :=
      hlml_4.symm ▸ (congrArg BitVec.toNat hul_eq).symm ▸
        Nat.lt_of_lt_of_le hul_lt (Nat.mul_le_mul_left 2 hcv_le4)
    refine rb_ld32_64 rfl hk_us (rb0_ustk hmk) <| rb0_upd_lm hmk
      (fun h hk => rb_st8_u32 hul_lm h hk) fun m' hm' => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl <| hJk (k + 1#64) m' (hk1 ▸ rb_sub_succ hk_lt)
        ⟨_, hk1.symm ▸ hck', by rw [← hul_eq]; exact hm'⟩
  · have hlm_z := rb_clear_lm_zero hck hk_ge
    obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ := rb_set_oom_inv hck.hb hck.len ⟨hck.inv_core, hlm_z⟩ 1#64
    exact rb_st_hdr_m6 hF (by decide) (FullHdr.slice_oom h4) (FullHdr.set_oom_toBytes h4 1#64)
      hfr_o (rb_close_mem0 hF hfr04 (rbHdrEq_refl h4) hmk) fun mo hmo => head_wp_ret rfl <|
      hQ true (h4.set_oom 1#64) ext vsk mo hm_ext (rb_m6Ext_refl ext)
        (DenseHdrFrame.trans hfr04 hfr_o) hb_o hlen_o hinv_o
        (denseWatchLargeOk_set_oom_congr hck.wat rfl rfl rfl rfl rfl)
        (by change h4.fuel.toNat ≤ _; rw [hck.fuel_eq]; exact Nat.le_refl _) hck.alen_eq
        (by have h := hck.hdr_eq; change h4.first_reducible = h0.first_reducible; rw [h]; rfl)
        (by change arenaClauseRefs vsk.arena h4.arena_len.toNat = _; rw [hck.alen_eq, hck.ar_eq])
        hck.repr_ok (fun h => Bool.noConfusion h)
        (fun _ ho0 => absurd (show (1#64 : BitVec 64) = 0#64 from ho0) (by decide))
        (congrArg (·[23]?) (hck.rest_eq .glue_used (by decide) (by decide))) hmo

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
  have hcv_out : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hmv_out ▸ ho.hb.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hcv_out ▸ hmv_out ▸ ho.hb.dense.cur_vars_le
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := hcv_out ▸ hl_lt
  have hq_lo := hin.q_lo; have hq_hi : q.toNat ≤ off + sz := hin.qp
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have h4mv : 4 * h0.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx0 (by decide)) (by decide)
  have h2l1_4m := rb_2a1_lt hl_lt hcv_le0
  have h2l1_64 := Nat.lt_trans h2l1_4m h4mv
  have h2l_n : (l <<< (1 : Nat)).toNat = 2 * l.toNat :=
    rb_u64_shl1_toNat l (Nat.lt_of_succ_lt h2l1_64)
  have h2l1_n : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 :=
    (bv64_add1_toNat (h2l_n.symm ▸ h2l1_64)).trans (congrArg (· + 1) h2l_n)
  have hl1 : (l + 1#64).toNat = l.toNat + 1 := bv64_add1_toNat
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hl_lt) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 hcv_le0) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx0 (by decide))
        (by decide))))
  dsimp only [rbPostScanAst, rbPostScanSub]
  refine wp_while_state1 (α := BitVec 64) id (fun ci3 => off + sz - ci3.toNat)
    (fun ci3 m3 => ∃ vs3, RbTrimPure h_out h1 h1 vs_out vs1 vs3 q.toNat off sz ci3.toNat ∧
      RbScanMem0 F hp ext h0 h_out h1 vs3 R m3)
    (fun _ hJ3 => head_wp_jump rfl rfl <| hJ3 q m1 ⟨vs1, rb_inner1_to_trim hin hq_hi, hm1⟩) ?_
  rintro _ ci3 m3 ⟨vs3, ht, hm3⟩ hJ3; dsimp only [Blocks.get]
  have hwsl3 : vs3.watch_stk.length = h_out.wcap.toNat := hwc1 ▸ ht.len .watch_stk (by decide)
  have hwvl3 : vs3.watch_vec.length = 4 * h0.max_vars.toNat :=
    hmv_out ▸ hmv1 ▸ ht.len .watch_vec (by decide)
  refine rb_jnz_ult (fun hci3_end => ?_) (fun hci3_ge => ?_)
  · dsimp only [Arg.val, id] at hci3_end
    have hci3_lt : ci3.toNat < off + sz := hend_bv ▸ hci3_end
    have hci3_1 := rb_add1_64 hci3_end
    have hci3_ws : ci3.toNat < vs3.watch_stk.length :=
      hwsl3.symm ▸ Nat.lt_of_lt_of_le hci3_lt hend_le
    exact rb0_upd_ws hm3 (fun h hk => rb_st32_64 rfl hci3_ws h hk) fun m3' hm3' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ3 (ci3 + 1#64) m3' (hci3_1 ▸ rb_sub_succ hci3_lt)
          ⟨_, hci3_1.symm ▸ rb_trim_step ht hci3_lt, hm3'⟩
  · have h2l1_lt : 2 * l.toNat + 1 < vs3.watch_vec.length := hwvl3.symm ▸ h2l1_4m
    have h2l_lt := Nat.lt_of_succ_lt h2l1_lt
    have hqoff_bv : BitVec.setWidth 32 (q - off_bv) = BitVec.ofNat 32 (q.toNat - off) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, bv64_sub_toNat (hoff_bv.symm ▸ hq_lo), hoff_bv,
          BitVec.toNat_ofNat])
    let wv4_n := if q.toNat = off then (vs3.watch_vec.set (2 * l.toNat) 0#32).set
        (2 * l.toNat + 1) 0#32
      else vs3.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off))
    refine wp_join0 (fun mw => RbScanMem0 F hp ext h0 h_out h1 { vs3 with watch_vec := wv4_n } R mw)
      (fun _ mw hmw => ?_) (fun _ hJw => ?_)
    · let wu4 := h1.wusable + (end_bv - q)
      let h4 := h1.set_wusable wu4
      let vs4 : ArrVals := { vs3 with watch_vec := wv4_n }
      have hp4 := rb_trim_commit ho hin (Nat.le_antisymm ht.ci3_hi (hend_bv ▸ hci3_ge) ▸ ht)
        hl_lt hq_hi (wu4 := wu4)
      have hheq4 : RbHdrEq h_out h4 := rbHdrEq_set_wusable ht.hdr_eq wu4
      refine rb_ld_hdr (by decide) (FullHdr.slice_wusable h1) (rb0_hdr hmw) <|
        head_wp_sub rfl rfl <| head_wp_add rfl rfl <| rb0_upd_hdr hmw
        (fun h hk => rb_st_hdr (by decide) (FullHdr.slice_wusable h1)
          (FullHdr.set_wusable_toBytes h1 wu4) h hk) fun m_wu hm_wu => ?_
      have hm_wu6 := rb_close_mem0 hF hfr0 hheq4 hm_wu
      refine head_wp_jnz rfl (fun _ => rb_clear_oom hF (rb_push_to_clear hp4) hm_ext hm_wu6 hQ)
        (fun _ => ?_)
      refine wp_while_state (ts := [i64, i64, i64]) (α := BitVec 64)
        (fun c => (h0.watch_vec, h0.watch_stk, c, ())) (fun c => dn.toNat - c.toNat)
        (fun c m5 => ∃ h5 vs5,
          RbPushPure F0 F_cur h0 h5 vs0 vs5 l.toNat rl.toNat dn.toNat un.toNat c.toNat ∧
          (SubstM6Mem hp h5 ext substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5)
        (fun _ hJ4 => head_wp_jump rfl rfl <| hJ4 0#64 m_wu ⟨h4, vs4, hrl_eq ▸ hp4, hm_wu6⟩) ?_
      rintro _ c m5 ⟨h5, vs5, hp5, hm5⟩ hJ4; dsimp only [Blocks.get]
      have hfr05 := rbHdrEq_denseFrame hp5.hdr_eq
      have hcv5 : h5.cur_vars = h0.cur_vars := hfr05.cur_vars
      have hsc5 : h5.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr05.cfg
      have hdbl5 : vs5.scratch_buf.length = h0.scratch_cap.toNat :=
        hsc5 ▸ hp5.len .scratch_buf (by decide)
      refine rb_jnz_ult (fun hc_lt => ?_) (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ_out h5 vs5 m5 (hl1.symm ▸ rb_push_to_outer hp5 hl_lt) hm5)
      dsimp only [Arg.val] at hc_lt
      have hc1 := rb_add1_64 hc_lt
      have hc_db : c.toNat < vs5.scratch_buf.length :=
        hdbl5.symm ▸ hsc5 ▸ Nat.lt_of_lt_of_le hc_lt hp5.dn_le
      let wpush := vs5.scratch_buf[c.toNat]'hc_db
      have hwp_eq : wpush = vs5.scratch_buf[c.toNat]?.getD 0#32 := rb_getD hc_db
      have hwp_ne : wpush ≠ 0xFFFFFFFF#32 := hwp_eq ▸ (hp5.dbuf_ok c.toNat hc_lt).2.1
      have hl_v5 : l.toNat < 2 * h5.cur_vars.toNat := hcv5 ▸ hl_lt
      have hrl_v5 : rl.toNat < 2 * h5.cur_vars.toNat :=
        hcv5.symm ▸ hcv_out ▸ hrl_eq ▸ reprEquiv_lt ho.repr_ok hl_lt_o
      refine rb_ld32_64 rfl hc_db (rb0_sb (rb_open_mem0 hF hfr05 (rbHdrEq_refl h5) hm5)) ?_
      refine rb_wp_call hPush rfl ⟨h5, vs5, array64 (hp - 2304#64) ext ⋆ R, hp5.hb, hp5.len,
        (rb_outer_watches hp5.inv_core).layout, fun _ => hwp_ne, fun h => absurd h (by decide),
        rb_m6_to_sub hm5, ?_⟩
      intro ok wvec' wstk' wsort' wlen' wu' m6
      dsimp only
      intro hwb6 hlen6 hlay6 hoth6 hok6 hfail6 hm6
      let h6 := Spec.Watch.pushWatchHdr h5 wlen' wu'
      let vs6 := ((vs5.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      have hm6' : (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6 := rb_sub_to_m6 hm6
      refine head_wp_jnz rfl (fun ht6 => ?_) (fun hf6 =>
        rb_clear_oom hF (rb_push_step_oom hp5 hl_v5 hwb6 hlen6 hlay6 hoth6 (hfail6 hf6).1)
          hm_ext hm6' hQ)
      obtain ⟨_, _, hsz6, hkp6, hap6, _⟩ := hok6 ht6
      have hp6 := hc1.symm ▸ rb_push_step_ok hp5 hc_lt hl_v5 hrl_v5 hwb6 hlen6 hlay6 hoth6
        hsz6 hkp6 (hap6.trans (congrArg some hwp_eq))
      have hfr06 := rbHdrEq_denseFrame hp6.hdr_eq
      exact rb_ld_hdr (by decide) (FullHdr.slice_watch_vec h6) (rb_m6_hdr hm6') <|
        rb_ld_hdr (by decide) (FullHdr.slice_watch_stk h6) (rb_m6_hdr hm6') <|
        head_wp_add rfl rfl <| head_wp_jump rfl
          (by dsimp only [vals, Arg.val]
              rw [show h6.watch_vec = h0.watch_vec from congrArg FullHdrCfg.watch_vec hfr06.cfg,
                show h6.watch_stk = h0.watch_stk from congrArg FullHdrCfg.watch_stk hfr06.cfg]
              rfl) <|
          hJ4 (c + 1#64) m6 (hc1 ▸ rb_sub_succ hc_lt) ⟨h6, vs6, hp6, hm6'⟩
    · refine rb_jnz_eq (fun hq_eq => ?_) (fun hq_ne => ?_)
      · have hq_t : q.toNat = off := (congrArg BitVec.toNat hq_eq).trans hoff_bv
        refine rb_shl1 <| rb0_upd_wv hm3 (fun h hk => rb_st32_64 h2l_n h2l_lt h hk)
          fun _ hm_w1 => rb_shl1 <| head_wp_add rfl rfl <| rb0_upd_wv hm_w1
          (fun h hk => rb_st32_64 h2l1_n (List.length_set.symm ▸ h2l1_lt) h hk)
          fun mw hmw => head_wp_jump rfl rfl (hJw mw (by
            dsimp only [wv4_n]; rw [ite_eq_left hq_t]; exact hmw))
      · have hq_f : q.toNat ≠ off :=
          fun h => hq_ne (BitVec.eq_of_toNat_eq (h.trans hoff_bv.symm))
        refine rb_shl1 <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_sub rfl rfl <| head_wp_trunc rfl (by decide) <| rb0_upd_wv hm3
          (fun h hk => wp_store_array (t := i32) (by decide) (rb_addr4 h2l1_n) h2l1_lt h hk)
          fun mw hmw => head_wp_jump rfl rfl (hJw mw (by
            dsimp only [wv4_n]; rw [ite_eq_right hq_f, ← hqoff_bv]; exact hmw))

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
  have hmv0 : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
    hfr0.cur_vars ▸ hmv0 ▸ hc0.hb.dense.cur_vars_le
  dsimp only [rbFinalAst, rbFinalSub]
  refine wp_while_state1 (α := BitVec 64) id (fun k => un.toNat - k.toNat)
    (fun k mk => ∃ vsk, RbClearLmPure F0 F_cur h0 h_out vs0 vsk un.toNat k.toNat ∧
      (∀ l' < 2 * h_out.cur_vars.toNat, Spec.Arena.arenaWatchLargePairs vsk.watch_stk
        (watchOff vsk.watch_vec l') (watchSize vsk.watch_vec l') = []) ∧
      RbScanMem0 F hp ext h0 h_out h_out vsk R mk)
    (fun _ hJk => head_wp_jump rfl rfl <| hJk 0#64 m_out
      ⟨vs_out, hc0, hcleared, rb_open_mem0 hF hfr0 (rbHdrEq_refl h_out) hm_out⟩) ?_
  rintro _ k mk ⟨vsk, hck, hclk, hmk⟩ hJk; dsimp only [Blocks.get]
  have hul_0 : vsk.shrink_stk.length = h0.max_vars.toNat := hmv0 ▸ hck.len .shrink_stk (by decide)
  have hlml_0 : vsk.lit_mark.length = 2 * h0.max_vars.toNat := hmv0 ▸ hck.len .lit_mark (by decide)
  refine rb_jnz_ult (fun hk_lt => ?_) (fun hk_ge => ?_)
  · dsimp only [Arg.val, id] at hk_lt
    have hk1 := rb_add1_64 hk_lt
    have hk_us : k.toNat < vsk.shrink_stk.length := hul_0.symm ▸ Nat.lt_of_lt_of_le hk_lt hc0.un_le
    obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
    have hul_eq : vsk.shrink_stk[k.toNat]'hk_us = vsk.shrink_stk[k.toNat]?.getD 0#32 :=
      rb_getD hk_us
    have hul_lm : (vsk.shrink_stk[k.toNat]'hk_us).toNat < vsk.lit_mark.length :=
      hlml_0.symm ▸ (congrArg BitVec.toNat hul_eq).symm ▸
        Nat.lt_of_lt_of_le hul_lt (Nat.mul_le_mul_left 2 hcv_le0)
    refine rb_ld32_64 rfl hk_us (rb0_ustk hmk) <| rb0_upd_lm hmk
      (fun h hk => rb_st8_u32 hul_lm h hk) fun m' hm' => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl <| hJk (k + 1#64) m' (hk1 ▸ rb_sub_succ hk_lt)
        ⟨{ vsk with lit_mark := vsk.lit_mark.set (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat 0#8 },
         hk1.symm ▸ hck', hclk, by rw [← hul_eq]; exact hm'⟩
  · have hmk_closed := rb_close_mem0 hF hfr0 (rbHdrEq_refl h_out) hmk
    refine wp_join0 (fun md => ∃ h6 vs6, RbEmitPure F0 F_cur h0 h6 vs0 vsk vs6 un.toNat 0 ∧
        (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) md)
      (fun _ md ⟨h6, vs6, he0, hm6⟩ => ?_) (fun _ hDef => ?_)
    · refine wp_while_state1 (α := BitVec 64) id (fun k2 => un.toNat - k2.toNat)
        (fun k2 me => ∃ h7 vs7, RbEmitPure F0 F_cur h0 h7 vs0 vsk vs7 un.toNat k2.toNat ∧
          (SubstM6Mem hp h7 ext substBinsArrs vs7 ⋆ F hp h7 ⋆ R) me)
        (fun _ hJe => head_wp_jump rfl rfl <| hJe 0#64 md ⟨h6, vs6, he0, hm6⟩) ?_
      rintro _ k2 me ⟨h7, vs7, he7, hme⟩ hJe; dsimp only [Blocks.get]
      have hcv7 : h7.cur_vars = h0.cur_vars := he7.fr.cur_vars
      have hmv7 : h7.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars he7.fr.cfg
      have husl7 : vs7.shrink_stk.length = h0.max_vars.toNat :=
        hmv7 ▸ he7.len .shrink_stk (by decide)
      have hval7 : vs7.values.length = 2 * h0.max_vars.toNat := hmv7 ▸ he7.len .values (by decide)
      refine rb_jnz_ult (fun hk2_lt => ?_) (fun _ => ?_)
      · dsimp only [Arg.val, id] at hk2_lt
        have hk2_1 := rb_add1_64 hk2_lt
        have hk2_us : k2.toNat < vs7.shrink_stk.length :=
          husl7.symm ▸ Nat.lt_of_lt_of_le hk2_lt he7.un_le
        obtain ⟨hu_lt, hu_ent⟩ := he7.ustk_ok k2.toNat hk2_lt
        let u := vs7.shrink_stk[k2.toNat]'hk2_us
        have hu_eq : u = vsk.shrink_stk[k2.toNat]?.getD 0#32 :=
          he7.ustk_eq ▸ rb_getD hk2_us
        have hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat := hcv7.symm ▸ hu_eq.symm ▸ hu_lt
        have hu_va : u.toNat < vs7.values.length := hval7.symm ▸ hmv7 ▸
          Nat.lt_of_lt_of_le hu_lt7 (Nat.mul_le_mul_left 2 he7.hb.dense.cur_vars_le)
        have hme_o := rb_open_mem0 hF he7.fr (rbHdrEq_refl h7) hme
        refine rb_ld32_64 rfl hk2_us (rb0_ustk hme_o) <|
          rb_ld8_u32 hu_va (rb0_va he7.fr hme_o) <| rb_i8_cmp0 (fun hneg => ?_) (fun _ => ?_)
        · have hneg_bv :
              BitVec.slt (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va)) 0#32 = true :=
            evalBits_slt_eq _ _ ▸ hneg
          have hv_ff : vs7.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
            rw [← rb_getD hu_va]
            rcases he7.inv.core.witness.vals_domain u.toNat hu_lt7 with hv0 | hv1 | hvff
            · rw [← rb_getD hu_va] at hv0; rw [hv0] at hneg_bv; cases hneg_bv
            · rw [← rb_getD hu_va] at hv1; rw [hv1] at hneg_bv; cases hneg_bv
            · rwa [← rb_getD hu_va] at hvff
          have hnl_lt := Proofs.Common.litNeg_lt_two_mul hu_lt7
          have hnl_pos := (he7.inv.core.witness.vals_neg_iff u.toNat hu_lt7).mp hv_ff
          have hnl_lvl : (vs7.level[litNeg u.toNat / 2]?.getD 0#32).toNat = 0 := by
            have hle := he7.inv.core.witness.vals_lvl_le _ hnl_lt hnl_pos
            rw [he7.inv.core.cur_level_zero] at hle; exact Nat.le_zero.mp hle
          have hnl_ent := he7.inv.core.witness.vals_level0_sound _ hnl_lt hnl_pos hnl_lvl
          have hunsat_cur : (cnfOfClauses F_cur).Unsat := by
            rw [CNF.unsat_iff_not_sat]; intro σ hσ
            have h1 := (sat_cnfClause_singleton σ u.toNat).mp
              (CNF.entails_clause_def.mp (hu_eq ▸ hu_ent) σ hσ)
            have h2 := (sat_cnfClause_singleton σ (litNeg u.toNat)).mp
              (CNF.entails_clause_def.mp hnl_ent σ hσ)
            rw [litVar_litNeg, litSign_litNeg, h1] at h2
            cases hs : litSign u.toNat <;> rw [hs] at h2 <;> cases h2
          let h7_inc := h7.set_inconsistent 1#64
          have hfr_inc : DenseHdrFrame h7 h7_inc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact rb_st_hdr_m6 hF (by decide) (FullHdr.slice_inconsistent h7)
            (FullHdr.set_inconsistent_toBytes h7 1#64) hfr_inc hme fun m_ret hm_ret =>
            head_wp_ret rfl <| hQ false h7_inc ext vs7 m_ret hm_ext (rb_m6Ext_refl ext)
              (DenseHdrFrame.trans he7.fr hfr_inc)
              (substHdrBounds_of_denseFrame hfr_inc { he7.hb.dense with } he7.hb)
              (Lib.arrLensOk_subset_congr_hdr rfl (fun _ ha => ha) he7.len)
              ⟨⟨{ he7.inv.core.witness with inconsistent_sound := fun _ => hunsat_cur },
                he7.inv.core.cur_level_zero, he7.inv.core.arena_nodup, he7.inv.core.dense_zero⟩,
               he7.inv.lit_mark_zero⟩
              (denseWatchLargeOk_congr he7.wat_oom rfl rfl rfl rfl rfl rfl rfl)
              he7.fl_le he7.alen_eq he7.fred_eq
              (by change arenaClauseRefs vs7.arena h7.arena_len.toNat = _
                  rw [he7.alen_eq, he7.ar_eq])
              he7.repr_ok (fun _ => he7.inv.core.witness.ext_sound.2 hunsat_cur)
              (fun h => Bool.noConfusion h) (congrArg (·[23]?) he7.gu_eq) hm_ret
        · refine wp_join0 (fun me2 => ∃ h8 vs8,
              RbEmitPure F0 F_cur h0 h8 vs0 vsk vs8 un.toNat (k2 + 1).toNat ∧
              (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆ F hp h8 ⋆ R) me2)
            (fun _ me2 ⟨h8, vs8, he8, hme2⟩ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hJe (k2 + 1#64) me2 (hk2_1 ▸ rb_sub_succ hk2_lt) ⟨h8, vs8, he8, hme2⟩)
            (fun _ hJ2 => rb_ld8_u32 hu_va (rb0_va he7.fr hme_o) <| rb_i8_cmp0
              (fun _ => rb_wp_call hAddUnit rfl
                ⟨F0, F_cur, h7, vs7, array64 (hp - 2304#64) ext ⋆ R, he7.hb, he7.len,
                 he7.inv.core.witness, he7.wat_oom, he7.inv.core.cur_level_zero,
                 he7.inv.core.dense_zero,
                 fun _ => by
                   dsimp only [Arg.val, id]
                   change (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat])
                   rw [hu_eq]; exact hu_ent,
                 rb_m6_to_sub hme,
                 fun ok1 h8 vs8 m8 hfr8 hb8 hlen8 hw8 hwat_f8 hwat_o8 hl08 hdm8 hfl8 hal8 hfrd8
                     har8 hpres8 hfail8 hm8 =>
                   let he8 := rb_emit_after_unit he7 hk2_lt hfr8 hb8 hlen8 hw8 hwat_f8 hwat_o8 hl08
                     hdm8 hfl8 hal8 hfrd8 har8 hpres8
                   let hm8' := rb_sub_to_m6 hm8
                   head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl
                     (hJ2 m8 ⟨h8, vs8, hk2_1.symm ▸ he8, hm8'⟩)) (fun hf => head_wp_ret rfl <|
                     hQ false h8 ext vs8 m8 hm_ext (rb_m6Ext_refl ext) he8.fr he8.hb he8.len he8.inv
                     he8.wat_oom he8.fl_le he8.alen_eq he8.fred_eq (by rw [he8.alen_eq, he8.ar_eq])
                     he8.repr_ok (fun _ => (hfail8 hu_lt7 hf).1) (fun h => Bool.noConfusion h)
                     (congrArg (·[23]?) he8.gu_eq) hm8')⟩)
              (fun _ => head_wp_jump rfl rfl (hJ2 me
                ⟨h7, vs7, { he7 with k_le := hk2_1.symm ▸ Nat.succ_le_of_lt hk2_lt }, hme⟩)))
      · refine wp_join0 (fun mf => ∃ h8 ext8 vs8,
            RbFinalPure F0 F_cur hp h0 h8 ext ext8 vs0 vs8 ∧
            (SubstM6Mem hp h8 ext8 substBinsArrs vs8 ⋆ F hp h8 ⋆ R) mf)
          (fun _ mf ⟨h8, ext8, vs8, ⟨h8g, h8r, hfr8, hb8, hlen8, hinv8, hwat8, hfl8, hal8, hfrd8,
              hrefs8, hrepr8, hnol8, hgu8⟩, hm8⟩ =>
            rb_ld_hdr (by decide) (FullHdr.slice_inconsistent h8) (rb_m6_hdr hm8) <|
            head_wp_cmp_eq rfl rfl <| head_wp_ret rfl <| hQ _ h8 ext8 vs8 mf h8g h8r hfr8 hb8 hlen8
              hinv8 hwat8 hfl8 hal8 hfrd8 hrefs8 hrepr8
              (fun hret => hinv8.core.witness.ext_sound.2
                (hinv8.core.witness.inconsistent_sound (beq_eq_false_iff_ne.mp hret)))
              (fun _ _ => hnol8) hgu8 hm8)
          (fun _ hJf => rb_ld_hdr (by decide) (FullHdr.slice_propagated h7) (rb_m6_hdr hme) <|
            rb_ld_hdr (by decide) (FullHdr.slice_trail_end h7) (rb_m6_hdr hme) <| rb_jnz_ult
              (fun _ => rb_wp_call hProp rfl
                ⟨F0, F_cur, h7, ext, vs7, R, hm_ext, he7.hb, he7.len, he7.inv.core.witness,
                 he7.wat_full, he7.inv.core.arena_nodup, he7.inv.core.cur_level_zero,
                 he7.inv.core.dense_zero, hme,
                 fun r h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8 hw8 hwat8 hl08 hdm8 hal8 hfrd8
                     hperm8 hrp8 hlm8 _ hgu8 hfl8 _ hr1 hnol8 hm8 =>
                   have hmv7' : h8.max_vars = h7.max_vars := congrArg FullHdrCfg.max_vars hfr8.cfg
                   have hfp8 : RbFinalPure F0 F_cur hp h0 h8 ext ext8 vs0 vs8 :=
                     ⟨hm8_g, hm8_r, DenseHdrFrame.trans he7.fr hfr8, hb8, hlen8,
                      ⟨⟨hw8, hl08, hal8 ▸ arenaPermEq_pres_nodup hperm8 he7.inv.core.arena_nodup,
                        hdm8⟩, fun x hx => (hlm8 (by decide)).symm ▸
                          he7.inv.lit_mark_zero x (hmv7' ▸ hx)⟩,
                      denseWatchLargeOk_set_oom hwat8, Nat.le_trans hfl8 he7.fl_le,
                      hal8.trans he7.alen_eq, hfrd8.trans he7.fred_eq,
                      by rw [hal8, hperm8.1, he7.alen_eq, he7.ar_eq],
                      by rw [hfr8.cur_vars, hrp8 (by decide)]; exact he7.repr_ok,
                      hnol8 he7.no_large, (hgu8 (by decide)).trans (congrArg (·[23]?) he7.gu_eq)⟩
                   rb_jnz_eq (fun hret1 => head_wp_ret rfl <| hQ false h8 ext8 vs8 m8 hfp8.1
                     hfp8.2.1 hfp8.2.2.1 hfp8.2.2.2.1 hfp8.2.2.2.2.1 hfp8.2.2.2.2.2.1
                     hfp8.2.2.2.2.2.2.1 hfp8.2.2.2.2.2.2.2.1 hfp8.2.2.2.2.2.2.2.2.1
                     hfp8.2.2.2.2.2.2.2.2.2.1 hfp8.2.2.2.2.2.2.2.2.2.2.1
                     hfp8.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ => hr1 hret1)
                     (fun h => Bool.noConfusion h) hfp8.2.2.2.2.2.2.2.2.2.2.2.2.2 hm8)
                     (fun _ => head_wp_jump rfl rfl (hJf m8 ⟨h8, ext8, vs8, hfp8, hm8⟩))⟩)
              (fun _ => head_wp_jump rfl rfl <| hJf me ⟨h7, ext, vs7,
                ⟨hm_ext, rb_m6Ext_refl ext, he7.fr, he7.hb, he7.len, he7.inv, he7.wat_oom,
                 he7.fl_le, he7.alen_eq, he7.fred_eq, by rw [he7.alen_eq, he7.ar_eq], he7.repr_ok,
                 he7.no_large, congrArg (·[23]?) he7.gu_eq⟩, hme⟩))
    · refine wp_join0 (fun m_d => mk = m_d) (fun _ _ hmeq => ?_) (fun _ hJd => ?_)
      · rcases hmeq with rfl; dsimp only [Blocks.get]
        exact rb_ld_hdr (by decide) (FullHdr.slice_wusable h_out) (rb_m6_hdr hmk_closed) <|
          head_wp_mul rfl rfl <| rb_ld_hdr (by decide) (FullHdr.slice_wlen h_out)
          (rb_m6_hdr hmk_closed) <| head_wp_mul rfl rfl <| rb_jnz_uge
            (fun _ => rb_wp_call hDefrag rfl ⟨h_out, vsk, array64 (hp - 2304#64) ext ⋆ R,
              hck.hb, hck.len, (rb_outer_watches hck.inv_core).layout, rb_m6_to_sub hmk_closed,
              fun wvec' wstk' wsort' wlen' m6 hwb6 hlen6 hlay6 _ hslices6 hm6 =>
                head_wp_jump rfl rfl <| hDef m6 ⟨Spec.Watch.defragHdr h_out wlen',
                  ((vsk.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort',
                  rb_defrag_after hck hk_ge hoom hclk hwb6 hlen6 hlay6 hslices6,
                  rb_sub_to_m6 hm6⟩⟩)
            (fun _ => head_wp_jump rfl rfl <|
              hDef mk ⟨h_out, vsk, rb_no_defrag_to_emit hck hk_ge hclk, hmk_closed⟩)
      · exact rb_ld_hdr (by decide) (FullHdr.slice_wlen h_out) (rb_m6_hdr hmk_closed) <| rb_jnz_ugt
          (fun _ => head_wp_jump rfl rfl (hJd mk rfl))
          (fun _ => rb_ld_hdr (by decide) (FullHdr.slice_wlen h_out) (rb_m6_hdr hmk_closed) <|
            head_wp_mul rfl rfl <| rb_ld_hdr (by decide) (FullHdr.slice_wcap h_out)
            (rb_m6_hdr hmk_closed) <| head_wp_mul rfl rfl <| rb_jnz_uge
              (fun _ => head_wp_jump rfl rfl (hJd mk rfl))
              (fun _ => head_wp_jump rfl rfl <|
                hDef mk ⟨h_out, vsk, rb_no_defrag_to_emit hck hk_ge hclk, hmk_closed⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
