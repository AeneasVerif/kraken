/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Factored Loop & Branch WP Proofs for `kissat_substitute_binaries`
(`Proofs.Substitute.RewriteBinsLoops`)

Splits the binary-watch rewrite branch (`rb_bin_step`), the post-scan trim/push/oom phase
(`rb_post_scan`), and the final clear/defrag/emit/propagate phase (`rb_final`) into standalone
theorems so every declaration remains compact (`set_option framecalc.check true`, zero `Src.*`
imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `h0`-Anchored Spatial View & Common Helpers -/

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

private theorem rb_scanRest_eq {h_out : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {wv rp ws wr ss sb fl : List (BitVec 32)} :
    ArrSet h_out rbScanRest
      { vs with
        lit_mark := lm, watch_vec := wv, repr := rp, watch_stk := ws,
        wsort := wr, shrink_stk := ss, scratch_buf := sb, flags := fl } =
    ArrSet h_out rbScanRest vs :=
  rb_arrSet_scanRest_congr fun a _ hnot => by
    cases a <;> first | rfl | exact absurd (by decide) hnot

public theorem rb_arrSet_scanRest_lm {h_out : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)} :
    ArrSet h_out rbScanRest { vs with lit_mark := lm } = ArrSet h_out rbScanRest vs :=
  rb_scanRest_eq

public theorem rb_arrSet_scanRest_ws {h_out : FullHdr} {vs : ArrVals} {ws : List (BitVec 32)} :
    ArrSet h_out rbScanRest { vs with watch_stk := ws } = ArrSet h_out rbScanRest vs :=
  rb_scanRest_eq

public theorem rb_arrSet_scanRest_wv {h_out : FullHdr} {vs : ArrVals} {wv : List (BitVec 32)} :
    ArrSet h_out rbScanRest { vs with watch_vec := wv } = ArrSet h_out rbScanRest vs :=
  rb_scanRest_eq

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
  have hlen' : ArrLensOk (h.set_oom oom) substBinsArrs vs := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := h) (h' := h.set_oom oom) rfl]; exact hlen a ha
  have hinv' : SubstRewriteInvW F0 F_cur (h.set_oom oom) vs :=
    { core :=
        { witness := coreWitnessInv_congr_hdr (h₁ := h) (h₂ := h.set_oom oom)
            rfl rfl rfl rfl rfl rfl rfl hinv.core.witness
          cur_level_zero := hinv.core.cur_level_zero
          arena_nodup := hinv.core.arena_nodup
          dense_zero := hinv.core.dense_zero }
      lit_mark_zero := hinv.lit_mark_zero }
  exact ⟨hfr, hb', hlen', hinv'⟩

private theorem rb_set_oom_mem {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (oom : BitVec 64)
    (hm : (Eq ((h.set_oom oom).At hp) ⋆ ArrSet h substBinsArrs vs ⋆
      array64 (hp - 2304#64) ext ⋆ F hp h ⋆ R) m) :
    (SubstM6Mem hp (h.set_oom oom) ext substBinsArrs vs ⋆ F hp (h.set_oom oom) ⋆ R) m := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ha : ArrSet h substBinsArrs vs = ArrSet (h.set_oom oom) substBinsArrs vs :=
    ArrSet.congr_hdr rfl
  rw [ha, hF hp h (h.set_oom oom) hfr] at hm
  unfold SubstM6Mem; framecalc using hm

public theorem rb_push_to_outer {F0 : CNF Nat} {F_cur : List (List Nat)}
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

public theorem rb_push_to_clear {F0 : CNF Nat} {F_cur : List (List Nat)}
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

/-! ## 2. Compact AST Abbreviations -/

public abbrev rOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }

public abbrev rOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

/-- AST for `if ((l >> 1) < cv && (vals[l] == (i8)0 || lvl[l >> 1] != 0u))` marking `FL_ELIM_C`. -/
public abbrev rbMarkUnfixedLAst (l p_vals p_fl p_lvl cv : Val i64) (J : Cont []) :
    Expr Val Cont [.bool] :=
  Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p_s1 =>
  Expr.let_ (rOp2 (.lshr i64) (Arg.var l) (Arg.var p_s1.1)) fun p_v1 =>
  Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_v1.1) (Arg.var cv)) fun p_lt =>
  Expr.jnz (Arg.var p_lt.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p_s2 =>
        Expr.let_ (rOp2 (.lshr i64) (Arg.var l) (Arg.var p_s2.1)) fun p_v2 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v2.1) (Arg.imm 4)) fun p_o1 =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o1.1)) fun p_fp1 =>
        Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p_s3 =>
        Expr.let_ (rOp2 (.lshr i64) (Arg.var l) (Arg.var p_s3.1)) fun p_v3 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v3.1) (Arg.imm 4)) fun p_o2 =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o2.1)) fun p_fp2 =>
        Expr.load i32 (Arg.var p_fp2.1) fun ld_f =>
        Expr.let_ (rOp2 (.or i32) (Arg.var ld_f) (Arg.imm 16)) fun p_fn =>
        Expr.store (Arg.var p_fn.1) (Arg.var p_fp1.1) (Expr.jump J ())) Blocks.nil)
      fun Jb =>
      Expr.let_ (rOp2 (.add i64) (Arg.var p_vals) (Arg.var l)) fun p_vp =>
      Expr.load i8 (Arg.var p_vp.1) fun ld_v =>
      Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_z8 =>
      Expr.let_ (rOp1 (.sext 8 32) (Arg.var ld_v)) fun p_v32 =>
      Expr.let_ (rOp1 (.sext 8 32) (Arg.var p_z8.1)) fun p_z32 =>
      Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_v32.1) (Arg.var p_z32.1)) fun p_veq =>
      Expr.jnz (Arg.var p_veq.1) (Expr.jump Jb.1 ())
        (Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p_s4 =>
        Expr.let_ (rOp2 (.lshr i64) (Arg.var l) (Arg.var p_s4.1)) fun p_v4 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v4.1) (Arg.imm 4)) fun p_lo =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_lvl) (Arg.var p_lo.1)) fun p_lp =>
        Expr.load i32 (Arg.var p_lp.1) fun ld_lv =>
        Expr.let_ (rOp2 (.cmp .ne i32) (Arg.var ld_lv) (Arg.imm 0)) fun p_lne =>
        Expr.jnz (Arg.var p_lne.1) (Expr.jump Jb.1 ()) (Expr.jump J ())))
    (Expr.jump J ())

/-- AST for `if (((u64)ot >> 1) < cv && (vals[ot] == (i8)0 || lvl[ot >> 1] != 0u))`
marking `FL_ELIM_C`. -/
public abbrev rbMarkUnfixedOtAst (ot : Val i32) (p_vals p_fl p_lvl cv : Val i64) (J : Cont []) :
    Expr Val Cont [.bool] :=
  Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_o64 =>
  Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p_s1 =>
  Expr.let_ (rOp2 (.lshr i64) (Arg.var p_o64.1) (Arg.var p_s1.1)) fun p_v1 =>
  Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_v1.1) (Arg.var cv)) fun p_lt =>
  Expr.jnz (Arg.var p_lt.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (rOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v2 =>
        Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_v2.1)) fun p_v2_64 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v2_64.1) (Arg.imm 4)) fun p_o1 =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o1.1)) fun p_fp1 =>
        Expr.let_ (rOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v3 =>
        Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_v3.1)) fun p_v3_64 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v3_64.1) (Arg.imm 4)) fun p_o2 =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_fl) (Arg.var p_o2.1)) fun p_fp2 =>
        Expr.load i32 (Arg.var p_fp2.1) fun ld_f =>
        Expr.let_ (rOp2 (.or i32) (Arg.var ld_f) (Arg.imm 16)) fun p_fn =>
        Expr.store (Arg.var p_fn.1) (Arg.var p_fp1.1) (Expr.jump J ())) Blocks.nil)
      fun Jb =>
      Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_vo =>
      Expr.let_ (rOp2 (.add i64) (Arg.var p_vals) (Arg.var p_vo.1)) fun p_vp =>
      Expr.load i8 (Arg.var p_vp.1) fun ld_v =>
      Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_z8 =>
      Expr.let_ (rOp1 (.sext 8 32) (Arg.var ld_v)) fun p_v32 =>
      Expr.let_ (rOp1 (.sext 8 32) (Arg.var p_z8.1)) fun p_z32 =>
      Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_v32.1) (Arg.var p_z32.1)) fun p_veq =>
      Expr.jnz (Arg.var p_veq.1) (Expr.jump Jb.1 ())
        (Expr.let_ (rOp2 (.lshr i32) (Arg.var ot) (Arg.imm 1)) fun p_v4 =>
        Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_v4.1)) fun p_v4_64 =>
        Expr.let_ (rOp2 (.mul i64) (Arg.var p_v4_64.1) (Arg.imm 4)) fun p_lo =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_lvl) (Arg.var p_lo.1)) fun p_lp =>
        Expr.load i32 (Arg.var p_lp.1) fun ld_lv =>
        Expr.let_ (rOp2 (.cmp .ne i32) (Arg.var ld_lv) (Arg.imm 0)) fun p_lne =>
        Expr.jnz (Arg.var p_lne.1) (Expr.jump Jb.1 ()) (Expr.jump J ())))
    (Expr.jump J ())

/-- AST for the binary-deletion body inside `if (l < (u64)ot)`. -/
public abbrev rbDelBinAst (hp l : Val i64) (ot : Val i32) (p_vals p_fl p_lvl cv : Val i64)
    (J : Cont []) : Expr Val Cont [.bool] :=
  Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p_44 =>
  Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var l) (Arg.var p_44.1)) fun p_45 =>
  Expr.jnz (Arg.var p_45.1)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
              fun J2 => rbMarkUnfixedOtAst ot p_vals p_fl p_lvl cv J2.1) Blocks.nil)
          fun J1 => rbMarkUnfixedLAst l p_vals p_fl p_lvl cv J1.1) Blocks.nil)
      fun Jnb =>
      Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_46 =>
      Expr.load i64 (Arg.var p_46.1) fun ld =>
      Expr.let_ (rOp2 (.cmp .ugt i64) (Arg.var ld) (Arg.imm 0)) fun p_47 =>
      Expr.jnz (Arg.var p_47.1)
        (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p_48 =>
        Expr.load i64 (Arg.var p_48.1) fun ld =>
        Expr.let_ (rOp2 (.sub i64) (Arg.var ld) (Arg.imm 1)) fun p_49 =>
        Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 504)) fun p =>
        Expr.store (Arg.var p_49.1) (Arg.var p.1) (Expr.jump Jnb.1 ()))
        (Expr.jump Jnb.1 ()))
    (Expr.jump J ())

/-- Exact AST of the binary-watch branch (`(w0 & PW_BIN_FLAG) != 0u`) inside the inner scan. -/
public abbrev rbBinStepAst (hp nlits l p1 q un dn : BitVec 64) (ovf : Bool)
    (rl _w0 ot : BitVec 32)
    (p_rp p_lm p_vals p_fl p_lvl cv p_ws p_ustk p_dbuf dcap ucap : BitVec 64)
    (J1 : Cont [i64, i64, .bool, i64, i64]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun p_42 =>
      Expr.group (sig := [[i64, i64, .bool, i64]])
        (fun _ => Blocks.cons (fun p =>
          Expr.jump J1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p1,
            Arg.var p.2.2.2.1, ())) Blocks.nil)
        fun Js =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                Expr.jump Js.1 (Arg.var un, Arg.var dn, Arg.var ovf, Arg.var q, ()))
                Blocks.nil)
              fun Js => rbDelBinAst hp l ot p_vals p_fl p_lvl cv Js.1) Blocks.nil)
          fun Js_2 =>
          Expr.let_ (rOp1 (.zext 32 64) (Arg.var p_42.1)) fun p_43 =>
          Expr.let_ (rOp2 (.cmp .uge i64) (Arg.var p_43.1) (Arg.var nlits)) fun p_44 =>
          Expr.jnz (Arg.var p_44.1) (Expr.jump Js_2.1 ())
            (Expr.let_ (rOp2 (.xor i32) (Arg.var rl) (Arg.imm 1)) fun p_45 =>
            Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_42.1) (Arg.var p_45.1)) fun p_46 =>
            Expr.jnz (Arg.var p_46.1) (Expr.jump Js_2.1 ())
              (Expr.group (sig := [[i64, i64, .bool, i64]])
                (fun _ => Blocks.cons (fun p =>
                  Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                    Arg.var p.2.2.2.1, ())) Blocks.nil)
                fun Js =>
                Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_42.1) (Arg.var rl)) fun p_47 =>
                Expr.jnz (Arg.var p_47.1)
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ =>
                      Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun p =>
                          Expr.jump Js.1 (Arg.var p.1, Arg.var dn, Arg.var ovf, Arg.var q, ()))
                          Blocks.nil)
                        fun Js =>
                        Expr.let_ (rOp1 (.zext 32 64) (Arg.var rl)) fun p =>
                        Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var nlits)) fun p =>
                        Expr.jnz (Arg.var p.1)
                          (Expr.let_ (rOp1 (.zext 32 64) (Arg.var rl)) fun p =>
                          Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
                          Expr.load i8 (Arg.var p.1) fun ld =>
                          Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p =>
                          Expr.let_ (rOp1 (.zext 8 32) (Arg.var ld)) fun p_48 =>
                          Expr.let_ (rOp1 (.zext 8 32) (Arg.var p.1)) fun p =>
                          Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_48.1) (Arg.var p.1)) fun p =>
                          Expr.jnz (Arg.var p.1)
                            (Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var un) (Arg.var ucap)) fun p =>
                            Expr.jnz (Arg.var p.1)
                              (Expr.let_ (rOp1 (.zext 32 64) (Arg.var rl)) fun p =>
                              Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
                              Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 1)) fun p_49 =>
                              Expr.store (Arg.var p_49.1) (Arg.var p.1)
                                (Expr.let_ (rOp2 (.mul i64) (Arg.var un) (Arg.imm 4)) fun p =>
                                Expr.let_ (rOp2 (.add i64) (Arg.var p_ustk) (Arg.var p.1)) fun p =>
                                Expr.store (t := i32) (Arg.var rl) (Arg.var p.1)
                                  (Expr.let_ (rOp2 (.add i64) (Arg.var un) (Arg.imm 1)) fun p =>
                                  Expr.jump Js.1 (Arg.var p.1, ()))))
                              (Expr.jump Js.1 (Arg.var un, ())))
                            (Expr.jump Js.1 (Arg.var un, ())))
                          (Expr.jump Js.1 (Arg.var un, ()))) Blocks.nil)
                    fun Js => rbDelBinAst hp l ot p_vals p_fl p_lvl cv Js.1)
                  (Expr.let_ (rOp2 (.and i32) (Arg.var p_42.1) (Arg.imm 2147483647)) fun p =>
                  Expr.let_ (rOp2 (.or i32) (Arg.var p.1) (Arg.imm 2147483648)) fun p =>
                  Expr.group (sig := [[i64, .bool, i64]])
                    (fun _ => Blocks.cons (fun p =>
                      Expr.jump Js.1 (Arg.var un, Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
                      Blocks.nil)
                    fun Js =>
                    Expr.let_ (rOp1 (.trunc 64 32) (Arg.var l)) fun p_48 =>
                    Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var rl) (Arg.var p_48.1)) fun p_49 =>
                    Expr.jnz (Arg.var p_49.1)
                      (Expr.let_ (rOp2 (.mul i64) (Arg.var q) (Arg.imm 4)) fun p_50 =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p_50.1)) fun p_51 =>
                      Expr.store (Arg.var p.1) (Arg.var p_51.1)
                        (Expr.let_ (rOp2 (.add i64) (Arg.var q) (Arg.imm 1)) fun p =>
                        Expr.jump Js.1 (Arg.var dn, Arg.var ovf, Arg.var p.1, ())))
                      (Expr.group (sig := [[i64, .bool]])
                        (fun _ => Blocks.cons (fun p =>
                          Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var q, ())) Blocks.nil)
                        fun Js =>
                        Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var dn) (Arg.var dcap)) fun p_50 =>
                        Expr.jnz (Arg.var p_50.1)
                          (Expr.let_ (rOp2 (.mul i64) (Arg.var dn) (Arg.imm 4)) fun p_51 =>
                          Expr.let_ (rOp2 (.add i64) (Arg.var p_dbuf) (Arg.var p_51.1)) fun p_52 =>
                          Expr.store (Arg.var p.1) (Arg.var p_52.1)
                            (Expr.let_ (rOp2 (.add i64) (Arg.var dn) (Arg.imm 1)) fun p =>
                            Expr.jump Js.1 (Arg.var p.1, Arg.var ovf, ())))
                          (Expr.jump Js.1 (Arg.var dn, Arg.imm true, ()))))))) Blocks.nil)
    fun Js =>
    Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p =>
    Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p.1) (Arg.var nlits)) fun p =>
    Expr.jnz (Arg.var p.1)
      (Expr.let_ (rOp1 (.zext 32 64) (Arg.var ot)) fun p =>
      Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
      Expr.let_ (rOp2 (.add i64) (Arg.var p_rp) (Arg.var p.1)) fun p =>
      Expr.load i32 (Arg.var p.1) fun ld => Expr.jump Js.1 (Arg.var ld, ()))
      (Expr.jump Js.1 (Arg.var ot, ()))

/-- Exact AST of the `clear_lm` + `oom = 1; return true` tail used on `ovf` or push failure. -/
public abbrev rbClearOomAst (hp un p_lm p_ustk : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p_k =>
      Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_k.1) (Arg.var un)) fun p_c =>
      Expr.jnz (Arg.var p_c.1)
        (Expr.let_ (rOp2 (.mul i64) (Arg.var p_k.1) (Arg.imm 4)) fun p =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_ustk) (Arg.var p.1)) fun p =>
        Expr.load i32 (Arg.var p.1) fun ld =>
        Expr.let_ (rOp1 (.zext 32 64) (Arg.var ld)) fun p =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
        Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_z =>
        Expr.store (Arg.var p_z.1) (Arg.var p.1)
          (Expr.let_ (rOp2 (.add i64) (Arg.var p_k.1) (Arg.imm 1)) fun p =>
          Expr.jump Js.1 (Arg.var p.1, ())))
        (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
          (Expr.ret (Arg.imm true, ())))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, ())

/-- Exact AST of the post-scan phase (`p >= end`): trim loop, slice commit, `wusable`, `ovf` check,
and `kissat_push_watch` loop jumping back to the outer loop `J_out`. -/
public abbrev rbPostScanAst (hp l off_bv end_bv q un dn : BitVec 64) (ovf : Bool)
    (rl : BitVec 32) (p_wv p_ws p_lm p_ustk p_dbuf : BitVec 64)
    (J_out : Cont [i64, i64, i64, i64]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js_2 => Blocks.cons (fun p_36 =>
      Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_36.1) (Arg.var end_bv)) fun p_37 =>
      Expr.jnz (Arg.var p_37.1)
        (Expr.let_ (rOp2 (.mul i64) (Arg.var p_36.1) (Arg.imm 4)) fun p =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_ws) (Arg.var p.1)) fun p =>
        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1)
          (Expr.let_ (rOp2 (.add i64) (Arg.var p_36.1) (Arg.imm 1)) fun p =>
          Expr.jump Js_2.1 (Arg.var p.1, ())))
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 464)) fun p_39 =>
            Expr.load i64 (Arg.var p_39.1) fun ld =>
            Expr.let_ (rOp2 (.sub i64) (Arg.var end_bv) (Arg.var q)) fun p_40 =>
            Expr.let_ (rOp2 (.add i64) (Arg.var ld) (Arg.var p_40.1)) fun p_41 =>
            Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 464)) fun p_42 =>
            Expr.store (Arg.var p_41.1) (Arg.var p_42.1)
              (Expr.jnz (Arg.var ovf)
                (rbClearOomAst hp un p_lm p_ustk)
                (Expr.group (sig := [[i64, i64, i64]])
                  (fun Js_4 => Blocks.cons (fun p_43 =>
                    Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_43.2.2.1) (Arg.var dn)) fun p_44 =>
                    Expr.jnz (Arg.var p_44.1)
                      (Expr.let_ (rOp2 (.mul i64) (Arg.var p_43.2.2.1) (Arg.imm 4)) fun p_45 =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var p_dbuf) (Arg.var p_45.1)) fun p_46 =>
                      Expr.load i32 (Arg.var p_46.1) fun ld =>
                      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                        "kissat_push_watch"
                        (Arg.var hp, Arg.var rl, Arg.var ld, Arg.imm 0, Arg.imm 1, ())
                        fun p_47 =>
                      Expr.jnz (Arg.var p_47.1)
                        (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 104)) fun p_48 =>
                        Expr.load i64 (Arg.var p_48.1) fun ld =>
                        Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 120)) fun p =>
                        Expr.load i64 (Arg.var p.1) fun ld_12 =>
                        Expr.let_ (rOp2 (.add i64) (Arg.var p_43.2.2.1) (Arg.imm 1)) fun p =>
                        Expr.jump Js_4.1 (Arg.var ld, Arg.var ld_12, Arg.var p.1, ()))
                        (rbClearOomAst hp un p_lm p_ustk))
                      (Expr.let_ (rOp2 (.add i64) (Arg.var l) (Arg.imm 1)) fun p =>
                      Expr.jump J_out (Arg.var p_43.1, Arg.var p_43.2.1, Arg.var un,
                        Arg.var p.1, ()))) Blocks.nil)
                  fun Js =>
                  Expr.jump Js.1 (Arg.var p_wv, Arg.var p_ws, Arg.imm 0, ())))) Blocks.nil)
          fun Js =>
          Expr.let_ (rOp2 (.cmp .eq i64) (Arg.var q) (Arg.var off_bv)) fun p =>
          Expr.jnz (Arg.var p.1)
            (Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p =>
            Expr.let_ (rOp2 (.shl i64) (Arg.var l) (Arg.var p.1)) fun p =>
            Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_wv) (Arg.var p.1)) fun p =>
            Expr.store (t := i32) (Arg.imm 0) (Arg.var p.1)
              (Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p =>
              Expr.let_ (rOp2 (.shl i64) (Arg.var l) (Arg.var p.1)) fun p =>
              Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
              Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
              Expr.let_ (rOp2 (.add i64) (Arg.var p_wv) (Arg.var p.1)) fun p =>
              Expr.store (t := i32) (Arg.imm 0) (Arg.var p.1) (Expr.jump Js.1 ())))
            (Expr.let_ (rOp1 (.sext 32 64) (Arg.imm 1)) fun p =>
            Expr.let_ (rOp2 (.shl i64) (Arg.var l) (Arg.var p.1)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
            Expr.let_ (rOp2 (.mul i64) (Arg.var p.1) (Arg.imm 4)) fun p =>
            Expr.let_ (rOp2 (.add i64) (Arg.var p_wv) (Arg.var p.1)) fun p =>
            Expr.let_ (rOp2 (.sub i64) (Arg.var q) (Arg.var off_bv)) fun p_38 =>
            Expr.let_ (rOp1 (.trunc 64 32) (Arg.var p_38.1)) fun p_39 =>
            Expr.store (Arg.var p_39.1) (Arg.var p.1) (Expr.jump Js.1 ())))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var q, ())

/-- Exact AST of the post-outer-loop tail: clear `lm`, conditional `kissat_defrag_vectors`, emit
`assign_unit` loop, `kissat_search_propagate`, and `inconsistent == 0` return. -/
public abbrev rbFinalAst (hp un p_lm p_va p_ustk : BitVec 64) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p_19 =>
      Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_19.1) (Arg.var un)) fun p_20 =>
      Expr.jnz (Arg.var p_20.1)
        (Expr.let_ (rOp2 (.mul i64) (Arg.var p_19.1) (Arg.imm 4)) fun p =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_ustk) (Arg.var p.1)) fun p =>
        Expr.load i32 (Arg.var p.1) fun ld =>
        Expr.let_ (rOp1 (.zext 32 64) (Arg.var ld)) fun p =>
        Expr.let_ (rOp2 (.add i64) (Arg.var p_lm) (Arg.var p.1)) fun p =>
        Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_21 =>
        Expr.store (Arg.var p_21.1) (Arg.var p.1)
          (Expr.let_ (rOp2 (.add i64) (Arg.var p_19.1) (Arg.imm 1)) fun p =>
          Expr.jump Js.1 (Arg.var p.1, ())))
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64]])
              (fun Js => Blocks.cons (fun p_22 =>
                Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var p_22.1) (Arg.var un)) fun p_23 =>
                Expr.jnz (Arg.var p_23.1)
                  (Expr.let_ (rOp2 (.mul i64) (Arg.var p_22.1) (Arg.imm 4)) fun p_24 =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var p_ustk) (Arg.var p_24.1)) fun p_25 =>
                  Expr.load i32 (Arg.var p_25.1) fun ld =>
                  Expr.let_ (rOp1 (.zext 32 64) (Arg.var ld)) fun p_26 =>
                  Expr.let_ (rOp2 (.add i64) (Arg.var p_va) (Arg.var p_26.1)) fun p_27 =>
                  Expr.load i8 (Arg.var p_27.1) fun ld_9 =>
                  Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_28 =>
                  Expr.let_ (rOp1 (.sext 8 32) (Arg.var ld_9)) fun p_29 =>
                  Expr.let_ (rOp1 (.sext 8 32) (Arg.var p_28.1)) fun p_30 =>
                  Expr.let_ (rOp2 (.cmp .slt i32) (Arg.var p_29.1) (Arg.var p_30.1)) fun p_31 =>
                  Expr.jnz (Arg.var p_31.1)
                    (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
                      (Expr.ret (Arg.imm false, ())))
                    (Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        Expr.let_ (rOp2 (.add i64) (Arg.var p_22.1) (Arg.imm 1)) fun p =>
                        Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_ (rOp1 (.zext 32 64) (Arg.var ld)) fun p_32 =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var p_va) (Arg.var p_32.1)) fun p_33 =>
                      Expr.load i8 (Arg.var p_33.1) fun ld_10 =>
                      Expr.let_ (rOp1 (.trunc 32 8) (Arg.imm 0)) fun p_34 =>
                      Expr.let_ (rOp1 (.sext 8 32) (Arg.var ld_10)) fun p_35 =>
                      Expr.let_ (rOp1 (.sext 8 32) (Arg.var p_34.1)) fun p_36 =>
                      Expr.let_ (rOp2 (.cmp .eq i32) (Arg.var p_35.1) (Arg.var p_36.1)) fun p_37 =>
                      Expr.jnz (Arg.var p_37.1)
                        (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                          (Arg.var hp, Arg.var ld, ()) fun p =>
                        Expr.jnz (Arg.var p.1) (Expr.jump Js.1 ())
                          (Expr.ret (Arg.imm false, ())))
                        (Expr.jump Js.1 ())))
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ =>
                      Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p =>
                      Expr.load i64 (Arg.var p.1) fun ld =>
                      Expr.let_ (rOp2 (.cmp .eq i64) (Arg.var ld) (Arg.imm 0)) fun p =>
                      Expr.ret (Arg.var p.1, ())) Blocks.nil)
                    fun Js =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 152)) fun p_24 =>
                    Expr.load i64 (Arg.var p_24.1) fun ld =>
                    Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p_25 =>
                    Expr.load i64 (Arg.var p_25.1) fun ld_9 =>
                    Expr.let_ (rOp2 (.cmp .ult i64) (Arg.var ld) (Arg.var ld_9)) fun p_26 =>
                    Expr.jnz (Arg.var p_26.1)
                      (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                        (Arg.var hp, ()) fun p =>
                      Expr.let_ (rOp2 (.cmp .eq i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
                      Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm false, ()))
                        (Expr.jump Js.1 ()))
                      (Expr.jump Js.1 ()))) Blocks.nil)
              fun Js => Expr.jump Js.1 (Arg.imm 0, ())) Blocks.nil)
          fun Js =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 464)) fun p_22 =>
              Expr.load i64 (Arg.var p_22.1) fun ld =>
              Expr.let_ (rOp2 (.mul i64) (Arg.var ld) (Arg.imm 4)) fun p_23 =>
              Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 56)) fun p_24 =>
              Expr.load i64 (Arg.var p_24.1) fun ld =>
              Expr.let_ (rOp2 (.mul i64) (Arg.var ld) (Arg.imm 3)) fun p_25 =>
              Expr.let_ (rOp2 (.cmp .uge i64) (Arg.var p_23.1) (Arg.var p_25.1)) fun p_26 =>
              Expr.jnz (Arg.var p_26.1)
                (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (Arg.var hp, ())
                  fun _ => Expr.jump Js.1 ())
                (Expr.jump Js.1 ())) Blocks.nil)
            fun Js_1 =>
            Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 56)) fun p_21 =>
            Expr.load i64 (Arg.var p_21.1) fun ld =>
            Expr.let_ (rOp2 (.cmp .ugt i64) (Arg.var ld) (Arg.imm 262144)) fun p_22 =>
            Expr.jnz (Arg.var p_22.1) (Expr.jump Js_1.1 ())
              (Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 56)) fun p_23 =>
              Expr.load i64 (Arg.var p_23.1) fun ld =>
              Expr.let_ (rOp2 (.mul i64) (Arg.var ld) (Arg.imm 4)) fun p_24 =>
              Expr.let_ (rOp2 (.add i64) (Arg.var hp) (Arg.imm 40)) fun p =>
              Expr.load i64 (Arg.var p.1) fun ld =>
              Expr.let_ (rOp2 (.mul i64) (Arg.var ld) (Arg.imm 3)) fun p =>
              Expr.let_ (rOp2 (.cmp .uge i64) (Arg.var p_24.1) (Arg.var p.1)) fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Js_1.1 ()) (Expr.jump Js.1 ())))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, ())

/-! ## 3. Binary-Watch Branch WP Proof (`rb_bin_step`) -/

private theorem rb_del_bin_wp {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp l : BitVec 64} {ot : BitVec 32} {h0 h_out h1 : FullHdr} {ext : List (BitVec 64)}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hfr0 : DenseHdrFrame h0 h_out) (hfr1 : DenseHdrFrame h_out h1)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (_hmx0 : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hlen : ArrLensOk h1 substBinsArrs vs1)
    (hm : RbScanMem0 F hp ext h0 h_out h1 vs1 R m)
    (hJ : ∀ nb' fl' m', fl'.length = vs1.flags.length →
      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m' →
      J () m') :
    wp Γ Q X (rbDelBinAst hp l ot h0.values h0.flags h0.level h0.cur_vars J) m := by
  have hmv1 : h1.max_vars = h0.max_vars :=
    (congrArg FullHdrCfg.max_vars hfr1.cfg).trans (congrArg FullHdrCfg.max_vars hfr0.cfg)
  have hva_ptr : h_out.values = h0.values := congrArg FullHdrCfg.values hfr0.cfg
  have hlv_ptr : h_out.level = h0.level := congrArg FullHdrCfg.level hfr0.cfg
  have hval_len : vs1.values.length = 2 * h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .values (by decide)
  have hlvl_len : vs1.level.length = h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .level (by decide)
  have hfl_len : vs1.flags.length = h0.max_vars.toNat := by
    rw [← hmv1]; exact hlen .flags (by decide)
  have hrest_carve : ∀ fl',
      ArrSet h_out rbScanRest { vs1 with flags := fl' } =
        (array (t := i8) h0.values vs1.values ⋆ array (t := i32) h0.level vs1.level ⋆
          ArrSet h_out rbScanRest.tail.tail vs1) := by
    intro fl'
    have hsplit : rbScanRest = .values :: .level :: rbScanRest.tail.tail := by decide
    have htail : ArrSet h_out rbScanRest.tail.tail { vs1 with flags := fl' } =
        ArrSet h_out rbScanRest.tail.tail vs1 :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .flags := fun h => by subst h; exact absurd ha (by decide)
        cases a <;> first | exact False.elim (hne rfl) | rfl
    rw [hsplit, ArrSet.cons, ArrSet.cons, htail]
    simp only [arrAtom, hva_ptr, hlv_ptr, sep_assoc]
    rfl
  let Rest := array (t := i8) h0.lit_mark vs1.lit_mark ⋆
    array (t := i32) h0.watch_vec vs1.watch_vec ⋆ array (t := i32) h0.repr vs1.repr ⋆
    array (t := i32) h0.watch_stk vs1.watch_stk ⋆ array (t := i32) h0.wsort vs1.wsort ⋆
    array (t := i32) h0.shrink_stk vs1.shrink_stk ⋆
    array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆
    array64 (hp - 2304#64) ext ⋆ ArrSet h_out rbScanRest.tail.tail vs1 ⋆ F hp h_out ⋆ R
  have hm_c : (Eq (h1.At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
      array (t := i32) h0.level vs1.level ⋆ array (t := i32) h0.flags vs1.flags ⋆ Rest) m := by
    unfold RbScanMem0 at hm
    have hr0 := hrest_carve vs1.flags
    have hv0 : ({ vs1 with flags := vs1.flags } : ArrVals) = vs1 := by cases vs1; rfl
    rw [hv0] at hr0; rw [hr0] at hm; dsimp only [Rest]; framecalc using hm
  clear hm
  have hclose : ∀ nb' fl' m',
      (Eq ((h1.set_num_binary nb').At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
        array (t := i32) h0.level vs1.level ⋆ array (t := i32) h0.flags fl' ⋆ Rest) m' →
      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') { vs1 with flags := fl' } R m' := by
    intro nb' fl' m' hm'
    unfold RbScanMem0; rw [hrest_carve fl']; dsimp only [Rest] at hm'; framecalc using hm'
  unfold rbDelBinAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m_nb => ∃ nb',
          (Eq ((h1.set_num_binary nb').At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
            array (t := i32) h0.level vs1.level ⋆ array (t := i32) h0.flags vs1.flags ⋆
            Rest) m_nb) ?_ ?_
        · rintro _ m_nb ⟨nb', hm_nb⟩
          rw [Blocks.get_here]
          refine wp_join0 (fun m1 => ∃ fl1, fl1.length = vs1.flags.length ∧
            (Eq ((h1.set_num_binary nb').At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
              array (t := i32) h0.level vs1.level ⋆ array (t := i32) h0.flags fl1 ⋆
              Rest) m1) ?_ ?_
          · rintro _ m1 ⟨fl1, hfl1, hm1⟩
            rw [Blocks.get_here]
            refine wp_join0 (fun m2 => ∃ fl2, fl2.length = vs1.flags.length ∧
              (Eq ((h1.set_num_binary nb').At hp) ⋆ array (t := i8) h0.values vs1.values ⋆
                array (t := i32) h0.level vs1.level ⋆ array (t := i32) h0.flags fl2 ⋆
                Rest) m2) ?_ ?_
            · rintro _ m2 ⟨fl2, hfl2, hm2⟩
              rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic => exact hJ nb' fl2 m2 hfl2 (hclose nb' fl2 m2 hm2)
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join0 (fun m_b => m_b = m1) ?_ ?_
                    · rintro _ m_b rfl
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨_, ?_, by framecalc⟩
                          exact Eq.trans (by assumption) hfl1
                    · intro _ _
                      sym =>
                        fsteps_nogrp
                        · ftactic => rfl
                        · ftactic => rfl
                        · ftactic => exact ⟨fl1, hfl1, hm1⟩
                · ftactic => exact ⟨fl1, hfl1, hm1⟩
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join0 (fun m_b => m_b = m_nb) ?_ ?_
                  · rintro _ m_b rfl
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨_, ?_, by framecalc⟩
                        exact Eq.trans (by assumption) rfl
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
                      · ftactic => exact ⟨vs1.flags, rfl, hm_nb⟩
              · ftactic => exact ⟨vs1.flags, rfl, hm_nb⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨h1.num_binary - 1#64, by framecalc⟩
            · ftactic =>
                exact ⟨h1.num_binary, by
                  have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                  rw [this]; exact hm_c⟩
    · ftactic =>
        have hnb_self : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
        exact hJ h1.num_binary vs1.flags m rfl
          (hclose h1.num_binary vs1.flags m (hnb_self.symm ▸ hm_c))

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
  have hcv_out : h_out.cur_vars = h0.cur_vars := (rbHdrEq_denseFrame ho.hdr_eq).cur_vars
  have hmv_out : h_out.max_vars = h0.max_vars :=
    congrArg FullHdrCfg.max_vars (rbHdrEq_denseFrame ho.hdr_eq).cfg
  have hsc_out : h_out.scratch_cap = h0.scratch_cap :=
    congrArg FullHdrCfg.scratch_cap (rbHdrEq_denseFrame ho.hdr_eq).cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hcv_le_o
  have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    rb_u64_shl1_toNat h0.cur_vars (by omega)
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by rw [hcv_out]; exact hl_lt
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hsc1 : h1.scratch_cap = h_out.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr1.cfg
  have hwsl1 : vs1.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact hin.len .watch_stk (by decide)
  have hlml1 : vs1.lit_mark.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .lit_mark (by decide)
  have hrpl1 : vs1.repr.length = 2 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact hin.len .repr (by decide)
  have hustl1 : vs1.shrink_stk.length = h_out.max_vars.toNat := by
    change (vs1.get .shrink_stk).length = expectedArrLen h_out .shrink_stk
    rw [← expectedArrLen_congr_hdr hfr1.cfg]; exact hin.len .shrink_stk (by decide)
  have hdbl1 : vs1.scratch_buf.length = h_out.scratch_cap.toNat := by
    rw [← hsc1]; exact hin.len .scratch_buf (by decide)
  have hq_lo := hin.q_lo; have hqp := hin.qp
  have hp_wcap : p.toNat < h_out.wcap.toNat := Nat.lt_of_lt_of_le hp_lt hend_le
  have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
  obtain ⟨hne_ff, hot_lt, hrot_lt, hrl_lt, hent_bin, hent_sub, hrem_p1⟩ :=
    rb_bin_prep ho hin hl_lt_o hp_lt hw0_eq hfl_ne
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_rp : ot.toNat < vs1.repr.length := by rw [hrpl1]; dsimp only [ot]; omega
  have hot_div : (BitVec.setWidth 64 ot * 4#64).toNat / 4 = ot.toNat := by grind
  let rot := vs1.repr[ot.toNat]'hot_rp
  have hrot_get : vs1.repr[ot.toNat]?.getD 0#32 = rot := by
    rw [List.getElem?_eq_getElem hot_rp, Option.getD_some]
  rw [hrot_get] at hrot_lt hent_sub
  rw [hrl_eq] at hrl_lt hent_sub
  unfold rbBinStepAst
  refine wp_join_group (ts := [i32])
    (fun (rot_v, ()) m_r => rot_v = rot ∧ RbScanMem0 F hp ext h0 h_out h1 vs1 R m_r)
    (fun _ ⟨rot_v, ⟨⟩⟩ m_r ⟨hrot_v, hm_r⟩ => ?_)
    (fun _ hJrot => ?_)
  · subst hrot_v
    rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := [i64, i64, .bool, i64])
      (fun (un', dn', ovf', q', ()) m2 => ∃ h2 vs2,
        RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat (watchOff vs_out.watch_vec l.toNat)
          (watchSize vs_out.watch_vec l.toNat) dn'.toNat un'.toNat (p + 1).toNat q'.toNat ∧
        RbScanMem0 F hp ext h0 h_out h2 vs2 R m2)
      (fun _ ⟨un', dn', ovf', q', ⟨⟩⟩ m2 hpost => by
        rw [Blocks.get_here]; dsimp only
        sym => fsteps_nogrp; ftactic => exact hpost)
      (fun _ hBin => ?_)
    refine wp_join0
      (fun m_d => ∃ nb' : BitVec 64,
        RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb') vs1 R m_d)
      (fun _ m_d ⟨nb', hm_d⟩ => ?_) (fun _ hDrop => ?_)
    · rw [Blocks.get_here]; dsimp only
      refine wp_join0
        (fun m_nb => ∃ (nb2 : BitVec 64) (fl2 : List (BitVec 32)),
          fl2.length = vs1.flags.length ∧
          RbScanMem0 F hp ext h0 h_out ((h1.set_num_binary nb').set_num_binary nb2)
            { vs1 with flags := fl2 } R m_nb)
        (fun _ m_nb ⟨nb2, fl2, hfl2, hm_nb⟩ => by
          rw [Blocks.get_here]
          have : (h1.set_num_binary nb').set_num_binary nb2 = h1.set_num_binary nb2 := by
            cases h1; rfl
          rw [this] at hm_nb
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨_, { vs1 with flags := fl2 },
                by rw [hp1]; exact rb_bin_drop_step (rb_inner1_set_flags hin hfl2) hp_lt hrem_p1,
                hm_nb⟩)
        (fun _ hNb =>
          rb_del_bin_wp (rbHdrEq_denseFrame ho.hdr_eq)
            (rbHdrEq_denseFrame (rbHdrEq_set_num_binary hin.hdr_eq nb'))
            hcv_le0 hmx0
            (fun a ha => by
              rw [expectedArrLen_congr_hdr (h := h1) (h' := h1.set_num_binary nb') rfl]
              exact hin.len a ha)
            hm_d fun nb2 fl2 m2 hfl2 hm2 => hNb m2 ⟨nb2, fl2, hfl2, hm2⟩)
    · sym =>
        fsteps_nogrp
        · ftactic =>
            have : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
            exact ⟨h1.num_binary, by rw [this]; exact hm_r⟩
        · ftactic =>
            refine wp_join_group (ts := [i64, i64, .bool, i64])
              (fun (un', dn', ovf', q', ()) m2 => ∃ h2 vs2,
                RbInner1Pure F_cur h_out h2 vs_out vs2 l.toNat
                  (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                  dn'.toNat un'.toNat (p + 1).toNat q'.toNat ∧
                RbScanMem0 F hp ext h0 h_out h2 vs2 R m2)
              (fun _ ⟨un', dn', ovf', q', ⟨⟩⟩ m2 hpost => by
                rw [Blocks.get_here]; dsimp only
                sym => fsteps_nogrp; ftactic => exact hpost)
              (fun _ hLive => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrot_rl : rot = rl := by assumption
                  have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat]) :=
                    entails_unit_of_dup (hrot_rl ▸ hent_sub)
                  refine wp_join0
                    (fun m_nb => ∃ (nb' : BitVec 64) (fl' : List (BitVec 32)),
                      fl'.length = vs1.flags.length ∧
                      RbScanMem0 F hp ext h0 h_out (h1.set_num_binary nb')
                        { vs1 with flags := fl' } R m_nb)
                    (fun _ m_nb ⟨nb', fl', hfl', hm_nb⟩ => by
                      rw [Blocks.get_here]
                      let h1_nb := h1.set_num_binary nb'
                      let vs1_fl : ArrVals := { vs1 with flags := fl' }
                      have hin_fl := rb_inner1_set_flags hin hfl'
                      have hhdr_nb : RbHdrEq h_out h1_nb := rbHdrEq_set_num_binary hin.hdr_eq nb'
                      have hin_nb : RbInner1Pure F_cur h_out h1_nb vs_out vs1_fl l.toNat
                          (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                          dn.toNat un.toNat p.toNat q.toNat :=
                        ⟨hhdr_nb, hin_fl.wlen_eq, hin_fl.oom_z,
                          fun a ha => by
                            rw [expectedArrLen_congr_hdr (rbHdrEq_denseFrame hhdr_nb).cfg]
                            rw [← expectedArrLen_congr_hdr (rbHdrEq_denseFrame hin.hdr_eq).cfg]
                            exact hin_fl.len a ha,
                          hin_fl.wvec_eq, hin_fl.repr_eq, hin_fl.rest_eq, hin_fl.q_lo, hin_fl.qp,
                          hin_fl.p_hi, hin_fl.dn_le, hin_fl.un_le, hin_fl.tail_eq, hin_fl.out_eq,
                          hin_fl.rem, hin_fl.kept, hin_fl.kept_bin, hin_fl.dbuf_ok,
                          hin_fl.ustk_ok, hin_fl.lm_cov⟩
                      refine wp_join_group (ts := [i64])
                        (fun (un', ()) m_u => ∃ vs_u,
                          (un'.toNat = un.toNat ∨ un'.toNat = un.toNat + 1) ∧
                          RbInner1Pure F_cur h_out h1_nb vs_out vs_u l.toNat
                            (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                            dn.toNat un'.toNat p.toNat q.toNat ∧
                          RbScanMem0 F hp ext h0 h_out h1_nb vs_u R m_u)
                        (fun _ ⟨un', ⟨⟩⟩ m_u ⟨vs_u, _, hin_u, hm_u⟩ => by
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hid : h1_nb.set_num_binary nb' = h1_nb := by
                                dsimp only [h1_nb]; cases h1; rfl
                              exact ⟨h1_nb, vs_u, by
                                rw [hp1]
                                exact hid ▸ rb_bin_drop_step (nb' := nb') hin_u hp_lt hrem_p1,
                                hm_u⟩)
                        (fun _ hUn => ?_)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hrl_lm : rl.toNat < vs1_fl.lit_mark.length := by
                              dsimp only [vs1_fl]; rw [hlml1]; omega
                            have hrl_zext : (BitVec.setWidth 64 rl).toNat = rl.toNat :=
                              FC.bv32_setWidth64_toNat rl
                            have hm_nb' := hm_nb
                            unfold RbScanMem0 at hm_nb'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hun_lt_mv : un.toNat < h0.max_vars.toNat := by assumption
                                  have hun_lt : un.toNat < h_out.max_vars.toNat := by
                                    rw [hmv_out]; exact hun_lt_mv
                                  have hun1 : (un + 1).toNat = un.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  have hun_us : un.toNat < vs1_fl.shrink_stk.length := by
                                    dsimp only [vs1_fl]; rw [hustl1]; exact hun_lt
                                  have hun_div : (un * 4#64).toNat / 4 = un.toNat :=
                                    bv64_mul4_div4 un (by omega)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ hm_u
                                      let lm' := vs1_fl.lit_mark.set rl.toNat 1#8
                                      let us' := vs1_fl.shrink_stk.set un.toNat rl
                                      let vs_u' : ArrVals :=
                                        { vs1_fl with lit_mark := lm', shrink_stk := us' }
                                      refine ⟨vs_u', Or.inr hun1, ?_, ?_⟩
                                      · rw [hun1]
                                        have h' := rb_bin_unit_step ho.hb hin_nb hp_lt hun_lt hrl_lt
                                          hent_u hrem_p1 (nb' := nb')
                                        have hid : h1_nb.set_num_binary nb' = h1_nb := by
                                          dsimp only [h1_nb]; cases h1; rfl
                                        rw [hid] at h'
                                        exact ⟨hin_nb.hdr_eq, hin_nb.wlen_eq, hin_nb.oom_z,
                                          by rw [← hid]; exact h'.len, hin_nb.wvec_eq,
                                          hin_nb.repr_eq,
                                          fun a ha hn => by
                                            have : vs_u' a = vs1_fl a := by
                                              dsimp only [vs_u']
                                              cases a <;> first | rfl | exact absurd (by decide) hn
                                            rw [this]; exact hin_nb.rest_eq a ha hn,
                                          hin_nb.q_lo, hin_nb.qp, hin_nb.p_hi, hin_nb.dn_le,
                                          h'.un_le, hin_nb.tail_eq, hin_nb.out_eq, hin_nb.rem,
                                          hin_nb.kept, hin_nb.kept_bin, hin_nb.dbuf_ok, h'.ustk_ok,
                                          h'.lm_cov⟩
                                      · rw [pk1_h, pk2_h] at hm_u
                                        dsimp only [vs_u', vs1_fl]
                                        rw [rb_scanRest_eq, rb_scanRest_eq (vs := vs1)] at hm_u ⊢
                                        dsimp only [lm', us', vs1_fl]
                                        rw [← hun_div]; framecalc using hm_u
                              all_goals (ftactic => exact ⟨vs1_fl, Or.inl rfl, hin_nb, hm_nb⟩)
                        all_goals (ftactic => exact ⟨vs1_fl, Or.inl rfl, hin_nb, hm_nb⟩))
                    (fun _ hNb =>
                      rb_del_bin_wp (rbHdrEq_denseFrame ho.hdr_eq) hfr1 hcv_le0 hmx0 hin.len hm_r
                        fun nb' fl' m' hfl' hm' => hNb m' ⟨nb', fl', hfl', hm'⟩)
              · ftactic =>
                  let dst := (rot &&& 0x7FFFFFFF#32) ||| 0x80000000#32
                  refine wp_join_group (ts := [i64, .bool, i64])
                    (fun (dn', ovf', q', ()) m2 => ∃ vs2,
                      RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat
                        (watchOff vs_out.watch_vec l.toNat) (watchSize vs_out.watch_vec l.toNat)
                        dn'.toNat un.toNat (p + 1).toNat q'.toNat ∧
                      RbScanMem0 F hp ext h0 h_out h1 vs2 R m2)
                    (fun _ ⟨dn', ovf', q', ⟨⟩⟩ m2 ⟨vs2, hin2, hm2⟩ => by
                      rw [Blocks.get_here]; dsimp only
                      sym => fsteps_nogrp; ftactic => exact ⟨h1, vs2, hin2, hm2⟩)
                    (fun _ hKeep => ?_)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_toNat (by omega)
                        have hq_wstk : q.toNat < vs1.watch_stk.length := by rw [hwsl1]; omega
                        have hq_div : (q * 4#64).toNat / 4 = q.toNat := bv64_mul4_div4 q (by omega)
                        have hrl_is_l : rl = BitVec.setWidth 32 l := by assumption
                        have hrl_toNat_eq : rl.toNat = l.toNat := by
                          rw [hrl_is_l, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                        have hent_l : (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [l.toNat, rot.toNat]) := by
                          rw [← hrl_toNat_eq]; exact hent_sub
                        sym +verbose =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i pk pk_h _ hm_k
                            let ws2 := vs1.watch_stk.set q.toNat dst
                            refine ⟨{ vs1 with watch_stk := ws2 }, ?_, ?_⟩
                            · rw [hp1, hq1]
                              exact rb_bin_keep_same_step ho.hb hin rfl hp_lt hend_le hrot_lt
                                hent_l hrem_p1
                            · rw [pk_h, hq_div] at hm_k
                              rw [rb_scanRest_eq]; dsimp only [ws2, dst]
                              framecalc using hm_k
                    · ftactic =>
                        refine wp_join_group (ts := [i64, .bool])
                          (fun (dn', ovf', ()) m2 => ∃ vs2,
                            RbInner1Pure F_cur h_out h1 vs_out vs2 l.toNat
                              (watchOff vs_out.watch_vec l.toNat)
                              (watchSize vs_out.watch_vec l.toNat)
                              dn'.toNat un.toNat (p + 1).toNat q.toNat ∧
                            RbScanMem0 F hp ext h0 h_out h1 vs2 R m2)
                          (fun _ ⟨dn', ovf', ⟨⟩⟩ m2 ⟨vs2, hin2, hm2⟩ => by
                            rw [Blocks.get_here]; dsimp only
                            sym => fsteps_nogrp; ftactic => exact ⟨vs2, hin2, hm2⟩)
                          (fun _ hBuf => ?_)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hdn_lt_c : dn.toNat < h0.scratch_cap.toNat := by assumption
                              have hdn_lt : dn.toNat < h_out.scratch_cap.toNat := by
                                rw [hsc_out]; exact hdn_lt_c
                              have hsc_lt : h_out.scratch_cap.toNat < 2 ^ 28 := by
                                have := ho.hb.caps.scratch_cap_lt; unfold dimacsBound at this
                                exact this
                              have hdn1 : (dn + 1).toNat = dn.toNat + 1 :=
                                bv64_add1_toNat (by omega)
                              have hdn_db : dn.toNat < vs1.scratch_buf.length := by
                                rw [hdbl1]; exact hdn_lt
                              have hdn_div : (dn * 4#64).toNat / 4 = dn.toNat :=
                                bv64_mul4_div4 dn (by omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i pk pk_h _ hm_b
                                  let db2 := vs1.scratch_buf.set dn.toNat dst
                                  refine ⟨{ vs1 with scratch_buf := db2 }, ?_, ?_⟩
                                  · rw [hp1, hdn1]
                                    exact rb_bin_keep_buf_step ho.hb hin rfl hp_lt hdn_lt hrot_lt
                                      (by rw [hrl_eq]; exact hent_sub) hrem_p1
                                  · rw [pk_h, hdn_div] at hm_b
                                    rw [rb_scanRest_eq]; dsimp only [db2, dst]
                                    framecalc using hm_b
                          · ftactic =>
                              refine ⟨vs1, by
                                rw [hp1]
                                have h' := rb_bin_drop_step hin hp_lt hrem_p1 (nb' := h1.num_binary)
                                have hid : h1.set_num_binary h1.num_binary = h1 := by cases h1; rfl
                                rwa [hid] at h', hm_r⟩
  · sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, hm1⟩

/-! ## 4. Post-Scan OOM Clear & Watch Push WP Proof (`rb_clear_oom`, `rb_post_scan`) -/

/-- WP proof for `rbClearOomAst`: clears `lit_mark[ustk[0..un)]`, sets `oom = 1`, returns
`true`. -/
public theorem rb_clear_oom {F : SubstExtraFrame} (hF : SubstExtraFrameOk F) {Γ : Env}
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
      h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
      (ok = true → h'.oom = 0#64 → ∀ l' < 2 * h'.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l')
          (watchSize vs'.watch_vec l') = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (rbClearOomAst hp un h0.lit_mark h0.shrink_stk) m4 := by
  have hfr04 := rbHdrEq_denseFrame hc4.hdr_eq
  have hmv4 : h4.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr04.cfg
  have hcv4 : h4.cur_vars = h0.cur_vars := hfr04.cur_vars
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv4]; exact hc4.hb.dense.max_vars_lt
  have hcv_le4 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv4, ← hmv4]; exact hc4.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0
  unfold rbClearOomAst
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) mk => ∃ vsk,
      RbClearLmPure F0 F_cur h0 h4 vs0 vsk un.toNat k.toNat ∧
      (SubstM6Mem hp h4 ext substBinsArrs vsk ⋆ F hp h4 ⋆ R) mk)
    (fun (k, ()) _ => un.toNat - k.toNat) ?_ ?_
  · intro _ hJk
    sym => fsteps_nogrp; ftactic => exact ⟨vs4, hc4, hm4⟩
  rintro _ ⟨k, ⟨⟩⟩ mk ⟨vsk, hck, hmk⟩ hJk
  have hul_4 : vsk.shrink_stk.length = h0.max_vars.toNat := by
    rw [← hmv4]; exact hck.len .shrink_stk (by decide)
  have hlml_4 : vsk.lit_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv4]; exact hck.len .lit_mark (by decide)
  have hlm_p : h4.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr04.cfg
  have hus_p : h4.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr04.cfg
  have hun_le := hck.un_le
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk_lt : k.toNat < un.toNat := by assumption
        have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
        have hk_div : (k * 4#64).toNat / 4 = k.toNat := bv64_mul4_div4 k (by omega)
        have hk_us : k.toNat < vsk.shrink_stk.length := by rw [hul_4]; omega
        obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
        let ul := vsk.shrink_stk[k.toNat]'hk_us
        have hul_eq : ul.toNat = (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat := by
          rw [List.getElem?_eq_getElem hk_us, Option.getD_some]
        have hul_lm : ul.toNat < vsk.lit_mark.length := by rw [hlml_4, hul_eq]; omega
        have hul_zext : (BitVec.setWidth 64 ul).toNat = ul.toNat := FC.bv32_setWidth64_toNat ul
        have hul_congr : vsk.shrink_stk[(k * 4#64).toNat / 4]'(by rw [hk_div]; exact hk_us) =
            ul := getElem_congr_idx _ _ hk_div
        have hmk_o := rb_open_mem0 hF hfr04 (rbHdrEq_refl h4) hmk
        sym =>
          fsteps_nogrp
          · ftactic => rw [hk1]; omega
          · ftactic =>
              rename_i pk pk_h _ hm_next
              let lm' := vsk.lit_mark.set (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat 0#8
              refine ⟨{ vsk with lit_mark := lm' }, by rw [hk1]; exact hck', ?_⟩
              rw [pk_h] at hm_next
              refine rb_close_mem0 hF hfr04 (rbHdrEq_refl h4) ?_
              unfold RbScanMem0; rw [rb_arrSet_scanRest_lm]
              dsimp only [lm']; rw [← hul_eq, ← hul_congr]
              framecalc using hm_next
    · ftactic =>
        have hk_ge : ¬ k.toNat < un.toNat := by assumption
        have hlm_z : LitMarkZero h4 vsk.lit_mark := rb_clear_lm_zero hck (by omega)
        obtain ⟨hfr_o, hb_o, hlen_o, hinv_o⟩ :=
          rb_set_oom_inv hck.hb hck.len ⟨hck.inv_core, hlm_z⟩ 1#64
        have hfr_tot := DenseHdrFrame.trans hfr04 hfr_o
        have hm_split : (Eq (h4.At hp) ⋆ ArrSet h4 substBinsArrs vsk ⋆
            array64 (hp - 2304#64) ext ⋆ F hp h4 ⋆ R) mk := by
          unfold SubstM6Mem at hmk; framecalc using hmk
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_o hm_o
            exact hQ true (h4.set_oom 1#64) ext vsk m_o hm_ext (rb_m6Ext_refl ext) hfr_tot
              hb_o hlen_o hinv_o (denseWatchLargeOk_set_oom_congr hck.wat rfl rfl rfl rfl rfl)
              (by change h4.fuel.toNat ≤ _; rw [hck.fuel_eq]; exact Nat.le_refl _)
              hck.alen_eq
              (by change arenaClauseRefs vsk.arena h4.arena_len.toNat = _
                  rw [hck.alen_eq, hck.ar_eq])
              hck.repr_ok (fun h => by cases h)
              (fun _ ho0 => by simp [FullHdr.set_oom] at ho0)
              (congrArg (·[23]?) (hck.rest_eq .glue_used (by decide) (by decide)))
              (rb_set_oom_mem hF 1#64 (by framecalc using hm_o))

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
      h'.arena_len = h0.arena_len →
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
  have hsc_out : h_out.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv_out]; exact ho.hb.dense.max_vars_lt
  have hwc_out : h_out.wcap.toNat < 2 * dimacsBound := ho.hb.dense.wcap_lt
  have hcv_le_o : h_out.cur_vars.toNat ≤ h_out.max_vars.toNat := ho.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0 hwc_out
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv_out, ← hmv_out]; exact hcv_le_o
  have hcv_o_lt : h_out.cur_vars.toNat < 2 * 2 ^ 28 := by rw [hcv_out]; omega
  have hl_lt_o : l.toNat < 2 * h_out.cur_vars.toNat := by rw [hcv_out]; exact hl_lt
  have hq_lo := hin.q_lo; have hqp := hin.qp
  have hq_hi : q.toNat ≤ off + sz := hqp
  have hfr1 := rbHdrEq_denseFrame hin.hdr_eq
  have hmv1 : h1.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
  have hwc1 : h1.wcap = h_out.wcap := congrArg FullHdrCfg.wcap hfr1.cfg
  have hl1 : (l + 1).toNat = l.toNat + 1 := bv64_add1_toNat (by omega)
  unfold rbPostScanAst
  refine wp_loop_inv (ts := [i64])
    (fun (ci3, ()) m3 => ∃ vs3,
      RbTrimPure h_out h1 h1 vs_out vs1 vs3 q.toNat off sz ci3.toNat ∧
      RbScanMem0 F hp ext h0 h_out h1 vs3 R m3)
    (fun (ci3, ()) _ => off + sz - ci3.toNat) ?_ ?_
  · intro _ hJ3
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨vs1, rb_inner1_to_trim hin hq_hi, hm1⟩
  rintro _ ⟨ci3, ⟨⟩⟩ m3 ⟨vs3, ht, hm3⟩ hJ3
  have hwsl3 : vs3.watch_stk.length = h_out.wcap.toNat := by
    rw [← hwc1]; exact ht.len .watch_stk (by decide)
  have hwvl3 : vs3.watch_vec.length = 4 * h_out.max_vars.toNat := by
    rw [← hmv1]; exact ht.len .watch_vec (by decide)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hci3_lt : ci3.toNat < off + sz := by
          have hc : ci3.toNat < end_bv.toNat := by assumption
          rwa [hend_bv] at hc
        have hci3_1 : (ci3 + 1).toNat = ci3.toNat + 1 := bv64_add1_toNat (by omega)
        rw [hci3_1]; omega
    · ftactic =>
        have hci3_lt : ci3.toNat < off + sz := by
          have hc : ci3.toNat < end_bv.toNat := by assumption
          rwa [hend_bv] at hc
        have hci3_1 : (ci3 + 1).toNat = ci3.toNat + 1 := bv64_add1_toNat (by omega)
        have hci3_div : (ci3 * 4#64).toNat / 4 = ci3.toNat := bv64_mul4_div4 ci3 (by omega)
        rename_i pk pk_h _ hm3'
        rw [pk_h] at hm3'
        let ws3' := vs3.watch_stk.set ci3.toNat 0xFFFFFFFF#32
        refine ⟨{ vs3 with watch_stk := ws3' }, by rw [hci3_1]; exact rb_trim_step ht hci3_lt, ?_⟩
        dsimp only [ws3']; rw [rb_scanRest_eq, ← hci3_div]
        framecalc using hm3'
    · ftactic =>
        have hci3_ge : ¬ ci3.toNat < end_bv.toNat := by assumption
        have h2l_div : ((l <<< (1 : Nat)) * 4#64).toNat / 4 = 2 * l.toNat := by grind
        have h2l1_div : (((l <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 = 2 * l.toNat + 1 := by
          grind
        have h2l_lt : 2 * l.toNat < vs3.watch_vec.length := by rw [hwvl3, hmv_out]; omega
        have h2l1_lt : 2 * l.toNat + 1 < vs3.watch_vec.length := by rw [hwvl3, hmv_out]; omega
        have hqoff_bv : BitVec.setWidth 32 (q - off_bv) = BitVec.ofNat 32 (q.toNat - off) :=
          BitVec.eq_of_toNat_eq (by grind)
        let wv4_n := if q.toNat = off then (vs3.watch_vec.set (2 * l.toNat) 0#32).set
            (2 * l.toNat + 1) 0#32
          else vs3.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 (q.toNat - off))
        refine wp_join0
          (fun mw => RbScanMem0 F hp ext h0 h_out h1 { vs3 with watch_vec := wv4_n } R mw)
          (fun _ mw hmw => ?_) (fun _ hWv => ?_)
        · rw [Blocks.get_here]
          let wu4 := h1.wusable + (end_bv - q)
          let h4 := h1.set_wusable wu4
          let vs4 : ArrVals := { vs3 with watch_vec := wv4_n }
          have hp4 := rb_trim_commit ho hin ht hl_lt hq_hi (wu4 := wu4)
          have hrl_lt4 : rl.toNat < 2 * h4.cur_vars.toNat := by
            have hcv4 : h4.cur_vars = h_out.cur_vars :=
              (rbHdrEq_denseFrame (rbHdrEq_set_wusable ht.hdr_eq wu4)).cur_vars
            rw [hcv4, ← hrl_eq]; exact reprEquiv_lt ho.repr_ok hl_lt_o
          unfold RbScanMem0 at hmw; dsimp only [FullHdr.At] at hmw
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hm_wu
                refine rb_clear_oom hF (rb_push_to_clear hp4) hm_ext
                  (rb_close_mem0 hF hfr0 (rbHdrEq_set_wusable ht.hdr_eq wu4) ?_) hQ
                unfold RbScanMem0 FullHdr.At; dsimp only [h4, wu4, vs4]; framecalc using hm_wu
            · ftactic =>
                rename_i hm_wu
                have hfr04 := rbHdrEq_denseFrame hp4.hdr_eq
                have hwv0 : h4.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr04.cfg
                have hws0 : h4.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr04.cfg
                refine wp_loop_inv (ts := [i64, i64, i64])
                  (fun (wv_v, ws_v, c, ()) m5 => ∃ h5 vs5,
                    wv_v = h0.watch_vec ∧ ws_v = h0.watch_stk ∧
                    RbPushPure F0 F_cur h0 h5 vs0 vs5 l.toNat rl.toNat dn.toNat un.toNat c.toNat ∧
                    (SubstM6Mem hp h5 ext substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5)
                  (fun (_, _, c, ()) _ => dn.toNat - c.toNat) ?_ ?_
                · intro _ hJ4
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨h4, vs4, rfl, rfl, by rw [← hrl_eq]; exact hp4,
                        rb_close_mem0 hF hfr0 (rbHdrEq_set_wusable ht.hdr_eq wu4) ?_⟩
                      unfold RbScanMem0 FullHdr.At; dsimp only [h4, wu4, vs4]; framecalc using hm_wu
                rintro _ ⟨wv_v, ws_v, c, ⟨⟩⟩ m5 ⟨h5, vs5, hwv_eq, hws_eq, hp5, hm5⟩ hJ4
                subst hwv_eq hws_eq
                have hfr05 := rbHdrEq_denseFrame hp5.hdr_eq
                have hcv5 : h5.cur_vars = h0.cur_vars := hfr05.cur_vars
                have hsc5 : h5.scratch_cap = h0.scratch_cap :=
                  congrArg FullHdrCfg.scratch_cap hfr05.cfg
                have hdbl5 : vs5.scratch_buf.length = h0.scratch_cap.toNat := by
                  rw [← hsc5]; exact hp5.len .scratch_buf (by decide)
                have hdb5 := congrArg FullHdrCfg.scratch_buf hfr05.cfg
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hc_lt : c.toNat < dn.toNat := by assumption
                      have hc1 : (c + 1).toNat = c.toNat + 1 := bv64_add1_toNat (by
                        have := hp5.dn_le; rw [hsc5] at this
                        have := ho.hb.caps.scratch_cap_lt; unfold dimacsBound at this; omega)
                      have hc_db : c.toNat < vs5.scratch_buf.length := by
                        rw [hdbl5, ← hsc5]; have := hp5.dn_le; omega
                      have hc_div : (c * 4#64).toNat / 4 = c.toNat := bv64_mul4_div4 c (by
                        have hd := hp5.dn_le; rw [hsc5] at hd
                        have hsc := ho.hb.caps.scratch_cap_lt; rw [hsc_out] at hsc
                        unfold dimacsBound at hsc; omega)
                      let wpush :=
                        vs5.scratch_buf[(c * 4#64).toNat / 4]'(by rw [hc_div]; exact hc_db)
                      have hwp_eq : wpush = vs5.scratch_buf[c.toNat]?.getD 0#32 := by
                        dsimp only [wpush]
                        rw [getElem_congr_idx _ _ hc_div, List.getElem?_eq_getElem hc_db,
                          Option.getD_some]
                      have hwp_ne : wpush ≠ 0xFFFFFFFF#32 := by
                        rw [hwp_eq]; exact (hp5.dbuf_ok c.toNat hc_lt).2.1
                      have hm5_o : (SubstM6Mem hp h5 ext substBinsArrs vs5 ⋆ F hp h5 ⋆ R) m5 := hm5
                      unfold SubstM6Mem at hm5_o
                      have hm5_db := rb_open_mem0 hF (DenseHdrFrame.refl h5) (rbHdrEq_refl h5) hm5
                      have hdb5_0 : h5.scratch_buf = h0.scratch_buf := hdb5
                      have hl_v5 : l.toNat < 2 * h5.cur_vars.toNat := by rw [hcv5]; exact hl_lt
                      have hrl_v5 : rl.toNat < 2 * h5.cur_vars.toNat := by
                        rw [hcv5, ← hcv_out, ← hrl_eq]; exact reprEquiv_lt ho.repr_ok hl_lt_o
                      have hm5_sub : (SubstMem hp h5 substBinsArrs vs5 ⋆ F hp h5 ⋆
                          (array64 (hp - 2304#64) ext ⋆ R)) m5 := by
                        unfold SubstMem; framecalc using hm5_o
                      sym =>
                        fsteps_nogrp
                        ftactic =>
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
                              have hap6' : wstk'[watchOff wvec' rl.toNat +
                                  watchSize vs5.watch_vec rl.toNat]? =
                                  some (vs5.scratch_buf[c.toNat]?.getD 0#32) :=
                                hap6.trans (congrArg some hwp_eq)
                              rw [hc1]
                              exact rb_push_step_ok hp5 hc_lt hl_v5 hrl_v5
                                hwb6 hlen6 hlay6 hoth6 hsz6 hkp6 hap6'
                            · exact rb_push_step_oom hp5 hl_v5 hwb6 hlen6 hlay6 hoth6
                                (hfail6 hf6).1
                          · have hm6_u := hm6
                            unfold SubstM6Mem at hm6_u; dsimp only [FullHdr.At] at hm6_u
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hc1]; omega
                              · ftactic =>
                                  have hfr06 := rbHdrEq_denseFrame (hok_t (by assumption)).hdr_eq
                                  have hwv6 : h6.watch_vec = h0.watch_vec :=
                                    congrArg FullHdrCfg.watch_vec hfr06.cfg
                                  have hws6 : h6.watch_stk = h0.watch_stk :=
                                    congrArg FullHdrCfg.watch_stk hfr06.cfg
                                  exact ⟨h6, vs6, hwv6, hws6, hok_t (by assumption), hm6⟩
                              · ftactic =>
                                  exact rb_clear_oom hF (hok_f (by assumption)) hm_ext hm6 hQ
                  · ftactic =>
                      exact hJ_out h5 vs5 m5 (by rw [hl1]; exact rb_push_to_outer hp5 hl_lt) hm5
        · sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hm_wv
                subst_vars
                rw [h2l_div, h2l1_div] at hm_wv
                have hq_t : q.toNat = off := (congrArg BitVec.toNat (by grind)).trans hoff_bv
                dsimp only [wv4_n]; simp only [hq_t, ↓reduceIte]; rw [rb_arrSet_scanRest_wv]
                framecalc using hm_wv
            · ftactic =>
                rename_i hm_wv
                subst_vars
                rw [h2l1_div, hqoff_bv] at hm_wv
                have hq_f : q.toNat ≠ off := fun h =>
                  (by grind : q ≠ off_bv) (BitVec.eq_of_toNat_eq (h.trans hoff_bv.symm))
                dsimp only [wv4_n]; simp only [hq_f, ↓reduceIte]; rw [rb_arrSet_scanRest_wv]
                framecalc using hm_wv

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
      h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
      (ok = true → h'.oom = 0#64 → ∀ l' < 2 * h'.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l')
          (watchSize vs'.watch_vec l') = []) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substBinsArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (rbFinalAst hp un h0.lit_mark h0.values h0.shrink_stk) m_out := by
  have hfr0 := rbHdrEq_denseFrame hc0.hdr_eq
  have hcv0 : h_out.cur_vars = h0.cur_vars := hfr0.cur_vars
  have hmv0 : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := by
    rw [← hmv0]; exact hc0.hb.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    rw [← hcv0, ← hmv0]; exact hc0.hb.dense.cur_vars_le
  unfold dimacsBound at hmx0
  unfold rbFinalAst
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) mk => ∃ vsk,
      RbClearLmPure F0 F_cur h0 h_out vs0 vsk un.toNat k.toNat ∧
      (∀ l' < 2 * h_out.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs vsk.watch_stk (watchOff vsk.watch_vec l')
          (watchSize vsk.watch_vec l') = []) ∧
      (SubstM6Mem hp h_out ext substBinsArrs vsk ⋆ F hp h_out ⋆ R) mk)
    (fun (k, ()) _ => un.toNat - k.toNat) ?_ ?_
  · intro _ hJk
    sym => fsteps_nogrp; ftactic => exact ⟨vs_out, hc0, hcleared, hm_out⟩
  rintro _ ⟨k, ⟨⟩⟩ mk ⟨vsk, hck, hclk, hmk⟩ hJk
  have hul_0 : vsk.shrink_stk.length = h0.max_vars.toNat := by
    rw [← hmv0]; exact hck.len .shrink_stk (by decide)
  have hlml_0 : vsk.lit_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv0]; exact hck.len .lit_mark (by decide)
  have hlm_p : h_out.lit_mark = h0.lit_mark := congrArg FullHdrCfg.lit_mark hfr0.cfg
  have hus_p : h_out.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr0.cfg
  have hun_le := hc0.un_le
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hk_lt : k.toNat < un.toNat := by assumption
        have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
        have hk_div : (k * 4#64).toNat / 4 = k.toNat := bv64_mul4_div4 k (by omega)
        have hk_us : k.toNat < vsk.shrink_stk.length := by rw [hul_0]; omega
        obtain ⟨hul_lt, hck'⟩ := rb_clear_lm_step hck hk_lt
        let ul := vsk.shrink_stk[k.toNat]'hk_us
        have hul_eq : ul.toNat = (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat := by
          rw [List.getElem?_eq_getElem hk_us, Option.getD_some]
        have hul_lm : ul.toNat < vsk.lit_mark.length := by rw [hlml_0, hul_eq]; omega
        have hul_zext : (BitVec.setWidth 64 ul).toNat = ul.toNat := FC.bv32_setWidth64_toNat ul
        have hul_congr : vsk.shrink_stk[(k * 4#64).toNat / 4]'(by rw [hk_div]; exact hk_us) =
            ul := getElem_congr_idx _ _ hk_div
        have hmk_o := rb_open_mem0 hF hfr0 (rbHdrEq_refl h_out) hmk
        sym =>
          fsteps_nogrp
          · ftactic => rw [hk1]; omega
          · ftactic =>
              rename_i pk pk_h _ hm_next
              let lm' := vsk.lit_mark.set (vsk.shrink_stk[k.toNat]?.getD 0#32).toNat 0#8
              refine ⟨{ vsk with lit_mark := lm' }, by rw [hk1]; exact hck', hclk, ?_⟩
              rw [pk_h] at hm_next
              refine rb_close_mem0 hF hfr0 (rbHdrEq_refl h_out) ?_
              unfold RbScanMem0; rw [rb_arrSet_scanRest_lm]
              dsimp only [lm']; rw [← hul_eq, ← hul_congr]
              framecalc using hm_next
    · ftactic =>
        have hk_ge : ¬ k.toNat < un.toNat := by assumption
        refine wp_join_group (ts := [])
          (fun _ md => ∃ h6 vs6,
            RbEmitPure F0 F_cur h0 h6 vs0 vsk vs6 un.toNat 0 ∧
            (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) md)
          (fun _ _ md ⟨h6, vs6, he0, hm6⟩ => ?_) (fun _ hDef => ?_)
        · rw [Blocks.get_here]
          refine wp_loop_inv (ts := [i64])
            (fun (k2, ()) me => ∃ h7 vs7,
              RbEmitPure F0 F_cur h0 h7 vs0 vsk vs7 un.toNat k2.toNat ∧
              (SubstM6Mem hp h7 ext substBinsArrs vs7 ⋆ F hp h7 ⋆ R) me)
            (fun (k2, ()) _ => un.toNat - k2.toNat) ?_ ?_
          · intro _ hJe
            sym => fsteps_nogrp; ftactic => exact ⟨h6, vs6, he0, hm6⟩
          rintro _ ⟨k2, ⟨⟩⟩ me ⟨h7, vs7, he7, hme⟩ hJe
          have hcv7 : h7.cur_vars = h0.cur_vars := he7.fr.cur_vars
          have hmv7 : h7.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars he7.fr.cfg
          have hus7 : h7.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk he7.fr.cfg
          have hva7 : h7.values = h0.values := congrArg FullHdrCfg.values he7.fr.cfg
          have husl7 : vs7.shrink_stk.length = h0.max_vars.toNat := by
            rw [← hmv7]; exact he7.len .shrink_stk (by decide)
          have hval7 : vs7.values.length = 2 * h0.max_vars.toNat := by
            rw [← hmv7]; exact he7.len .values (by decide)
          have hcv_le7 := he7.hb.dense.cur_vars_le
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk2_lt : k2.toNat < un.toNat := by assumption
                have hk2_1 : (k2 + 1).toNat = k2.toNat + 1 := bv64_add1_toNat (by omega)
                have hk2_div : (k2 * 4#64).toNat / 4 = k2.toNat := bv64_mul4_div4 k2 (by omega)
                have hk2_us : k2.toNat < vs7.shrink_stk.length := by
                  rw [husl7]; have := he7.un_le; omega
                obtain ⟨hu_lt, hu_ent⟩ := he7.ustk_ok k2.toNat hk2_lt
                let u := vs7.shrink_stk[(k2 * 4#64).toNat / 4]'(by rw [hk2_div]; exact hk2_us)
                have hu_eq : u = vsk.shrink_stk[k2.toNat]?.getD 0#32 := by
                  dsimp only [u]
                  rw [getElem_congr_idx _ _ hk2_div, ← he7.ustk_eq,
                    List.getElem?_eq_getElem hk2_us, Option.getD_some]
                have hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat := by
                  rw [hcv7, hu_eq]; exact hu_lt
                have hu_va : u.toNat < vs7.values.length := by rw [hval7, ← hmv7]; omega
                have hu_zext : (BitVec.setWidth 64 u).toNat = u.toNat :=
                  FC.bv32_setWidth64_toNat u
                have hme_s : (Eq (h7.At hp) ⋆ array (t := i32) h0.shrink_stk vs7.shrink_stk ⋆
                    array (t := i8) h0.values vs7.values ⋆ array64 (hp - 2304#64) ext ⋆
                    ArrSet h7 (substBinsArrs.filter (· ∉ [.shrink_stk, .values])) vs7 ⋆
                    F hp h7 ⋆ R) me := by
                  have h1 := substM6Mem_carve_sub substBinsArrs_nodup
                    (sub := [.shrink_stk, .values])
                    (by decide) (by decide) hp h7 ext vs7 (F hp h7 ⋆ R)
                    (by simpa only [sep_assoc] using hme)
                  unfold SubstM6Mem at h1
                  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
                    hus7, hva7] at h1
                  framecalc using h1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i m_ret hm_s
                      have hneg_bv : BitVec.slt (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va))
                          0#32 := by
                        have hraw : BitVec.slt (BitVec.signExtend 32
                            (vs7.values[(BitVec.setWidth 64 u).toNat]'
                              (by rw [hu_zext]; exact hu_va))) 0#32 := by assumption
                        simpa only [hu_zext] using hraw
                      have hv_ff : vs7.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
                        rw [List.getElem?_eq_getElem hu_va, Option.getD_some]
                        rcases he7.inv.core.witness.vals_domain u.toNat hu_lt7 with hv0 | hv1 | hvff
                        · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv0
                          rw [hv0] at hneg_bv; cases hneg_bv
                        · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hv1
                          rw [hv1] at hneg_bv; cases hneg_bv
                        · rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hvff
                          exact hvff
                      have hnl_lt : litNeg u.toNat < 2 * h7.cur_vars.toNat :=
                        litNeg_lt_two_mul hu_lt7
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
                      have hw_inc : CoreWitnessInv F0 F_cur (h7.set_inconsistent 1#64) vs7 :=
                        { he7.inv.core.witness with inconsistent_sound := fun _ => hunsat_cur }
                      have hfr_inc : DenseHdrFrame h7 (h7.set_inconsistent 1#64) :=
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      have hb_inc : SubstHdrBounds (h7.set_inconsistent 1#64) :=
                        substHdrBounds_of_denseFrame hfr_inc { he7.hb.dense with } he7.hb
                      have hlen_inc : ArrLensOk (h7.set_inconsistent 1#64) substBinsArrs vs7 :=
                        fun a ha => by
                          rw [expectedArrLen_congr_hdr (h := h7)
                            (h' := h7.set_inconsistent 1#64) rfl]
                          exact he7.len a ha
                      have hinv_inc : SubstRewriteInvW F0 F_cur (h7.set_inconsistent 1#64) vs7 :=
                        { core := ⟨hw_inc, he7.inv.core.cur_level_zero, he7.inv.core.arena_nodup,
                            he7.inv.core.dense_zero⟩
                          lit_mark_zero := he7.inv.lit_mark_zero }
                      refine hQ false (h7.set_inconsistent 1#64) ext vs7 m_ret hm_ext
                        (rb_m6Ext_refl ext) (DenseHdrFrame.trans he7.fr hfr_inc) hb_inc hlen_inc
                        hinv_inc (denseWatchLargeOk_congr he7.wat_oom rfl rfl rfl rfl rfl rfl rfl)
                        he7.fl_le he7.alen_eq
                        (by change arenaClauseRefs vs7.arena h7.arena_len.toNat = _
                            rw [he7.alen_eq, he7.ar_eq])
                        he7.repr_ok (fun _ => hunsat0) (fun h => by cases h)
                        (congrArg (·[23]?) he7.gu_eq) ?_
                      rw [← hF hp h7 (h7.set_inconsistent 1#64) hfr_inc]
                      have hus7_i : (h7.set_inconsistent 1#64).shrink_stk = h0.shrink_stk := hus7
                      have hva7_i : (h7.set_inconsistent 1#64).values = h0.values := hva7
                      have hm_id : mergeArrVals [.shrink_stk, .values] vs7 vs7 = vs7 := by
                        cases vs7; rfl
                      have h2 : (SubstMem hp (h7.set_inconsistent 1#64) [.shrink_stk, .values]
                          vs7 ⋆ ArrSet h7 (substBinsArrs.filter (· ∉ [.shrink_stk, .values]))
                          vs7 ⋆ (array64 (hp - 2304#64) ext ⋆ F hp h7 ⋆ R)) m_ret := by
                        unfold SubstMem
                        simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
                        rw [hus7_i, hva7_i]
                        framecalc using hm_s
                      have hsub := substMem_merge_sub substBinsArrs_nodup (sub := [.shrink_stk,
                        .values]) (by decide) (by decide) hp (h := h7)
                        (h' := h7.set_inconsistent 1#64) rfl h2
                      rw [hm_id] at hsub
                      unfold SubstM6Mem; unfold SubstMem at hsub
                      framecalc using hsub
                  · ftactic =>
                      refine wp_join_group (ts := [])
                        (fun _ me2 => ∃ h8 vs8,
                          RbEmitPure F0 F_cur h0 h8 vs0 vsk vs8 un.toNat (k2 + 1).toNat ∧
                          (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆ F hp h8 ⋆ R) me2)
                        (fun _ _ me2 ⟨h8, vs8, he8, hme2⟩ => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hk2_1]; omega
                            · ftactic => exact ⟨h8, vs8, he8, hme2⟩)
                        (fun _ hJn => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hme_sub : (SubstMem hp h7 substBinsArrs vs7 ⋆ F hp h7 ⋆
                                    (array64 (hp - 2304#64) ext ⋆ R)) me := by
                                  unfold SubstM6Mem at hme; unfold SubstMem; framecalc using hme
                                refine rb_wp_call
                                  (fun (ok1, ()) m8 => ∃ h8 vs8,
                                    RbEmitPure F0 F_cur h0 h8 vs0 vsk vs8 un.toNat
                                      (k2.toNat + 1) ∧
                                    (ok1 = false → F0.Unsat) ∧
                                    (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆ F hp h8 ⋆ R) m8)
                                  (hAddUnit _ _ _ _ ?_)
                                  (fun ⟨ok1, ⟨⟩⟩ m8 ⟨h8, vs8, he8, hfail8, hm8⟩ => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨h8, vs8, by rw [hk2_1]; exact he8, hm8⟩
                                      · ftactic =>
                                          exact hQ false h8 ext vs8 m8 hm_ext (rb_m6Ext_refl ext)
                                            he8.fr he8.hb he8.len he8.inv he8.wat_oom he8.fl_le
                                            he8.alen_eq (by rw [he8.alen_eq, he8.ar_eq])
                                            he8.repr_ok
                                            (fun _ => hfail8 (by
                                              have hok1_f : ok1 = false := by assumption
                                              exact hok1_f))
                                            (fun h => by cases h)
                                            (congrArg (·[23]?) he8.gu_eq) hm8)
                                · dsimp only [vals, Arg.val]
                                  refine ⟨F0, F_cur, h7, vs7, array64 (hp - 2304#64) ext ⋆ R,
                                    he7.hb, he7.len, he7.inv.core.witness, he7.wat_oom,
                                    he7.inv.core.cur_level_zero, he7.inv.core.dense_zero,
                                    fun _ => (by
                                      change
                                        (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat])
                                      rw [hu_eq]; exact hu_ent),
                                    hme_sub, ?_⟩
                                  intro ok1 h8 vs8 m8 hfr8 hb8 hlen8 hw8 hwat_f8 hwat_o8 hl08 hdm8
                                    hfl8 hal8 har8 hpres8 hfail8 hm8
                                  have hm8' : (SubstM6Mem hp h8 ext substBinsArrs vs8 ⋆
                                      F hp h8 ⋆ R) m8 := by
                                    unfold SubstM6Mem; unfold SubstMem at hm8; framecalc using hm8
                                  exact ⟨h8, vs8, rb_emit_after_unit he7 hk2_lt hfr8 hb8 hlen8 hw8
                                    hwat_f8 hwat_o8 hl08 hdm8 hfl8 hal8 har8 hpres8,
                                    fun hf => (hfail8 hu_lt7 hf).1, hm8'⟩
                            · ftactic =>
                                exact ⟨h7, vs7, { he7 with k_le := by rw [hk2_1]; omega }, hme⟩)
            · ftactic =>
                have hk2_ge : ¬ k2.toNat < un.toNat := by assumption
                refine wp_join0
                  (fun mf => ∃ h8 ext8 vs8,
                    M6Geom hp ext8 ∧ M6ExtW2aRel ext ext8 ∧ DenseHdrFrame h0 h8 ∧
                    SubstHdrBounds h8 ∧ ArrLensOk h8 substBinsArrs vs8 ∧
                    SubstRewriteInvW F0 F_cur h8 vs8 ∧ DenseWatchLargeOk (h8.set_oom 1#64) vs8 ∧
                    h8.fuel.toNat ≤ h0.fuel.toNat ∧ h8.arena_len = h0.arena_len ∧
                    arenaClauseRefs vs8.arena h8.arena_len.toNat =
                      arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                    ReprEquiv F_cur h8.cur_vars.toNat vs8.repr ∧
                    (∀ l' < 2 * h8.cur_vars.toNat,
                      Spec.Arena.arenaWatchLargePairs vs8.watch_stk (watchOff vs8.watch_vec l')
                        (watchSize vs8.watch_vec l') = []) ∧
                    vs8.glue_used[23]? = vs0.glue_used[23]? ∧
                    (SubstM6Mem hp h8 ext8 substBinsArrs vs8 ⋆ F hp h8 ⋆ R) mf)
                  (fun _ mf ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8, hwat8,
                      hfl8, hal8, hrefs8, hrepr8, hnol8, hgu8, hm8⟩ => by
                    rw [Blocks.get_here]
                    have hm8_u := hm8
                    unfold SubstM6Mem at hm8_u; dsimp only [FullHdr.At] at hm8_u
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hQ _ h8 ext8 vs8 mf hm8_g hm8_r hfr8 hb8 hlen8 hinv8 hwat8
                          hfl8 hal8 hrefs8 hrepr8 (fun hret => ?_) (fun _ _ => hnol8) hgu8 hm8
                        have hinc_nz : h8.inconsistent ≠ 0#64 := by
                          intro hz; simp [hz] at hret
                        exact hinv8.core.witness.ext_sound.2
                          (hinv8.core.witness.inconsistent_sound hinc_nz))
                  (fun _ hPr => by
                    have hme_u := hme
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
                              arenaClauseRefs vs8.arena h8.arena_len.toNat =
                                arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
                              ReprEquiv F_cur h8.cur_vars.toNat vs8.repr ∧
                              (∀ l' < 2 * h8.cur_vars.toNat,
                                Spec.Arena.arenaWatchLargePairs vs8.watch_stk
                                  (watchOff vs8.watch_vec l') (watchSize vs8.watch_vec l') = []) ∧
                              vs8.glue_used[23]? = vs0.glue_used[23]? ∧
                              (r = 1#64 → F0.Unsat) ∧
                              (SubstM6Mem hp h8 ext8 substBinsArrs vs8 ⋆ F hp h8 ⋆ R) m8)
                            (hProp _ _ _ _ ?_)
                            (fun ⟨r, ⟨⟩⟩ m8 ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8,
                                hwat8, hfl8, hal8, hrefs8, hrepr8, hnol8, hgu8, hr1, hm8⟩ => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact hQ false h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8
                                      hinv8 hwat8 hfl8 hal8 hrefs8 hrepr8
                                      (fun _ => hr1 (by simp_all))
                                      (fun h => by cases h) hgu8 hm8
                                · ftactic =>
                                    exact ⟨h8, ext8, vs8, hm8_g, hm8_r, hfr8, hb8, hlen8, hinv8,
                                      hwat8, hfl8, hal8, hrefs8, hrepr8, hnol8, hgu8, hm8⟩)
                          · dsimp only [vals, Arg.val]
                            refine ⟨F0, F_cur, h7, ext, vs7, R, hm_ext, he7.hb, he7.len,
                              he7.inv.core.witness, he7.wat_full, he7.inv.core.arena_nodup,
                              he7.inv.core.cur_level_zero, he7.inv.core.dense_zero, hme, ?_⟩
                            intro r h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8 hw8 hwat8 hl08 hdm8
                              hal8 hperm8 hrp8 hlm8 _ hgu8 hfl8 _ hr1 hnol8 hm8
                            have hmv7' : h8.max_vars = h7.max_vars :=
                              congrArg FullHdrCfg.max_vars hfr8.cfg
                            refine ⟨h8, ext8, vs8, hm8_g, hm8_r, DenseHdrFrame.trans he7.fr hfr8,
                              hb8, hlen8,
                              ⟨⟨hw8, hl08, by
                                  rw [hal8]
                                  exact arenaPermEq_pres_nodup hperm8 he7.inv.core.arena_nodup,
                                hdm8⟩,
                               fun x hx => by
                                 rw [hlm8 (by decide)]
                                 exact he7.inv.lit_mark_zero x (by rw [← hmv7']; exact hx)⟩,
                              denseWatchLargeOk_set_oom hwat8, Nat.le_trans hfl8 he7.fl_le,
                              hal8.trans he7.alen_eq,
                              by rw [hal8, hperm8.1, he7.alen_eq, he7.ar_eq],
                              by rw [hfr8.cur_vars, hrp8 (by decide)]; exact he7.repr_ok,
                              hnol8 he7.no_large,
                              (hgu8 (by decide)).trans (congrArg (·[23]?) he7.gu_eq),
                              hr1, hm8⟩
                      · ftactic =>
                          exact ⟨h7, ext, vs7, hm_ext, rb_m6Ext_refl ext, he7.fr, he7.hb, he7.len,
                            he7.inv, he7.wat_oom, he7.fl_le, he7.alen_eq,
                            by rw [he7.alen_eq, he7.ar_eq], he7.repr_ok, he7.no_large,
                            congrArg (·[23]?) he7.gu_eq, hme⟩)
        · refine wp_join_group (ts := [])
            (fun _ md => (SubstM6Mem hp h_out ext substBinsArrs vsk ⋆ F hp h_out ⋆ R) md)
            (fun _ _ md hmd => by
              rw [Blocks.get_here]
              have hmd_u : (SubstM6Mem hp h_out ext substBinsArrs vsk ⋆ F hp h_out ⋆ R) md := hmd
              unfold SubstM6Mem at hmd_u; dsimp only [FullHdr.At] at hmd_u
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hm_sub : (SubstMem hp h_out substBinsArrs vsk ⋆ F hp h_out ⋆
                        (array64 (hp - 2304#64) ext ⋆ R)) md := by
                      unfold SubstMem; framecalc using hmd_u
                    refine rb_wp_call
                      (fun _ m6 => ∃ h6 vs6,
                        RbEmitPure F0 F_cur h0 h6 vs0 vsk vs6 un.toNat 0 ∧
                        (SubstM6Mem hp h6 ext substBinsArrs vs6 ⋆ F hp h6 ⋆ R) m6)
                      (hDefrag _ _ _ _ ?_)
                      (fun _ m6 ⟨h6, vs6, he6, hm6⟩ => hDef ⟨⟩ m6 ⟨h6, vs6, he6, hm6⟩)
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
                    exact ⟨h_out, vsk, rb_no_defrag_to_emit hck (by omega) hclk,
                      by unfold SubstM6Mem; framecalc using hmd_u⟩)
            (fun _ hJs1 => by
              have hmk_u : (SubstM6Mem hp h_out ext substBinsArrs vsk ⋆ F hp h_out ⋆ R) mk := hmk
              unfold SubstM6Mem at hmk_u; dsimp only [FullHdr.At] at hmk_u
              sym =>
                fsteps_nogrp
                · ftactic => exact by unfold SubstM6Mem; framecalc using hmk_u
                · ftactic => exact by unfold SubstM6Mem; framecalc using hmk_u
                · ftactic =>
                    exact ⟨h_out, vsk, rb_no_defrag_to_emit hck (by omega) hclk,
                      by unfold SubstM6Mem; framecalc using hmk_u⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
