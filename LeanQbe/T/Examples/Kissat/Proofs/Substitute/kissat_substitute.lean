/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Canonical FrameCalc WP Proof for `kissat_substitute`
(`Proofs.Substitute.kissat_substitute`)

Proves `kissat_substitute_wp_framed` against `substituteSpecWith F` and specializes
`F := substEmpFrame` to `kissat_substitute_wp` against `substituteSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem sub_wp_call {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private structure SubstLoopState (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (ext0 : List (BitVec 64)) (vs0 : ArrVals)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  extRel : ExtRel ext0 ext
  fr : HFr h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substArrs vs
  inv : SubstSparseInv F0 h vs
  wat : h.oom = 0#64 → DenseWatchLargeOk h vs
  cl0 : h.cur_level = 0#64
  fuel : h.fuel.toNat ≤ h0.fuel.toNat
  gu : vs.glue_used[23]? = vs0.glue_used[23]?

private theorem substM6_focus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp h substArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
  unfold SubstM6Mem at hm; unfold SubstMem; framecalc using hm

private theorem substM6_unfocus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h substArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m) :
    (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m := by
  unfold SubstMem at hm; unfold SubstM6Mem; framecalc using hm

private theorem substSparseInvW_after_prop {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h5 h6 : FullHdr} {vs5 vs6 : ArrVals}
    (hfr : DenseHdrFrame h5 h6) (hsp5 : SubstSparseInvW F0 F_cur h5 vs5)
    (hw6 : CoreWitnessInv F0 F_cur h6 vs6) (hdm6 : h6.dense_mode = 0#64)
    (hal6 : h6.arena_len = h5.arena_len)
    (hperm6 : ArenaPermEq h5.arena_len.toNat vs5.arena vs6.arena)
    (hlm6 : vs6.lit_mark = vs5.lit_mark) (hll6 : vs6.last_learned = vs5.last_learned) :
    SubstSparseInvW F0 F_cur h6 vs6 := by
  have hmv : h6.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨hw6,
     fun x hx => by rw [hlm6]; exact hsp5.lit_mark_zero x (by rw [← hmv]; exact hx),
     by rw [hal6]; exact arenaPermEq_pres_nodup hperm6 hsp5.arena_nodup,
     by rw [hal6, hll6]; exact arenaPermEq_pres_lastLearned hperm6 hsp5.last_learned,
     hdm6⟩

private theorem watchLargeOk_of_subst {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substArrs vs)
    (hsp : SubstSparseInvW F0 F_cur h vs) :
    WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort :=
  ⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
   hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
   hlen .arena (by decide), hlen .values (by decide), hlen .level (by decide),
   hlen .watch_vec (by decide), hlen .watch_stk (by decide), hlen .wsort (by decide),
   hsp.dense_zero⟩

private theorem substSparseInv_after_gu34 {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (hinv : SubstSparseInv F0 h vs) :
    SubstSparseInv F0 h { vs with glue_used := vs.glue_used.set 34 0#32 } := by
  rcases hinv with ⟨F_cur, hsp⟩
  exact ⟨F_cur,
    { witness :=
        coreWitnessInv_congr_vals (vs₁ := vs) rfl rfl rfl rfl rfl rfl rfl rfl rfl hsp.witness
      lit_mark_zero := hsp.lit_mark_zero
      arena_nodup := hsp.arena_nodup
      last_learned := hsp.last_learned
      dense_zero := hsp.dense_zero }⟩

private theorem substM6_arr_rest_gu {h : FullHdr} {vs : ArrVals}
    {gu' : List (BitVec 32)} :
    ArrSet h (substArrs.filter (· ∉ [.glue_used])) { vs with glue_used := gu' } =
    ArrSet h (substArrs.filter (· ∉ [.glue_used])) vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private theorem subst_exit_unsat {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    (hinv : SubstSparseInv F0 h vs) (hinc : h.inconsistent ≠ 0#64) : F0.Unsat := by
  rcases hinv with ⟨_, hsp⟩
  exact hsp.witness.ext_sound.2 (hsp.witness.inconsistent_sound hinc)

private abbrev sOp2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

private abbrev substRetAst (hp : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun r => Expr.ret (.var r.fst, ())) Blocks.nil)
  (fun Js =>
    Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 1024)) fun p =>
    Expr.load (t := i64) (.var p.fst) fun ld =>
    Expr.let_ (sOp2 (.cmp .ne i64 .bool (by decide)) (.var ld) (.imm 0)) fun p_1 =>
    Expr.jnz (.var p_1.fst) (Expr.jump Js.fst (.imm 20, ())) (Expr.jump Js.fst (.imm 1, ())))

private abbrev substPostLoopAst (hp : BitVec 64) (did_strip : Bool) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => substRetAst hp) Blocks.nil)
    (fun Js_f =>
      Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 1024)) fun p23 =>
      Expr.load (t := i64) (.var p23.fst) fun ld =>
      Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var ld) (.imm 0)) fun p24 =>
      Expr.jnz (.var p24.fst) (
        Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 760)) fun p25 =>
        Expr.load (t := i64) (.var p25.fst) fun ld2 =>
        Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var ld2) (.imm 0)) fun p26 =>
        Expr.jnz (.var p26.fst) (
          Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 160)) fun p27 =>
          Expr.load (t := i64) (.var p27.fst) fun ld3 =>
          Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var ld3) (.imm 0)) fun p28 =>
          Expr.jnz (.var p28.fst) (
            Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 512)) fun p29 =>
            Expr.load (t := i64) (.var p29.fst) fun ld4 =>
            Expr.let_ (sOp2 (.cmp .ugt i64 .bool (by decide)) (.var ld4) (.imm 0)) fun p30 =>
            Expr.jnz (.var p30.fst) (
              Expr.call (as := [i64]) (bs := [i64]) "kissat_flush_trail" (.var hp, ())
                fun p31 =>
              Expr.let_ (sOp2 (.cmp .ne i64 .bool (by decide)) (.var p31.fst) (.imm 1)) fun p32 =>
              Expr.jnz (.var p32.fst) (substRetAst hp) (Expr.jump Js_f.fst ())
            ) (Expr.jump Js_f.fst ())
          ) (Expr.jump Js_f.fst ())
        ) (Expr.jump Js_f.fst ())
      ) (Expr.jump Js_f.fst ()))) Blocks.nil)
  (fun Js =>
    Expr.jnz (.var did_strip) (
      Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 1024)) fun p22 =>
      Expr.load (t := i64) (.var p22.fst) fun ld =>
      Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var ld) (.imm 0)) fun p23 =>
      Expr.jnz (.var p23.fst) (
        Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 760)) fun p24 =>
        Expr.load (t := i64) (.var p24.fst) fun ld2 =>
        Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var ld2) (.imm 0)) fun p25 =>
        Expr.jnz (.var p25.fst) (
          Expr.call (as := [i64]) (bs := []) "kissat_watch_large_clauses" (.var hp, ())
            fun _ =>
          Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 760)) fun p27 =>
          Expr.load (t := i64) (.var p27.fst) fun ld3 =>
          Expr.let_ (sOp2 (.cmp .ne i64 .bool (by decide)) (.var ld3) (.imm 0)) fun p28 =>
          Expr.jnz (.var p28.fst) (Expr.ret (.imm 1, ())) (
            Expr.call (as := [i64]) (bs := [i64]) "kissat_get_watermark4" (.var hp, ())
              fun p29 =>
            Expr.let_ (sOp2 (.or i64) (.var p29.fst) (.imm 262144)) fun p30 =>
            Expr.call (as := [i64, i64]) (bs := []) "kissat_set_watermark4"
              (.var hp, .var p30.fst, ()) fun _ =>
            Expr.let_ (sOp2 (.add i64) (.var hp) (.imm 152)) fun p32 =>
            Expr.store (t := i64) (.imm 0) (.var p32.fst) (
              Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (.var hp, ())
                fun pr =>
              Expr.let_ (sOp2 (.cmp .eq i64 .bool (by decide)) (.var pr.fst) (.imm 1)) fun pq =>
              Expr.jnz (.var pq.fst) (Expr.ret (.imm 20, ())) (Expr.jump Js.fst ())
            )
          )
        ) (Expr.jump Js.fst ())
      ) (Expr.jump Js.fst ())
    ) (Expr.jump Js.fst ()))

private theorem subst_ret_wp {F : SubstExtraFrame} {Γ : Env}
    {HFr : FullHdr → FullHdr → Prop} {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 hd : FullHdr} {ext0 extd : List (BitVec 64)} {vs0 vsd : ArrVals}
    {R : Mem 64 → Prop} {md : Mem 64}
    (hsd : SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hd extd vsd)
    (hmd : (SubstM6Mem hp hd extd substArrs vsd ⋆ F hp hd ⋆ R) md)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext0 ext' → HFr h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
      (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
      h'.fuel.toNat ≤ h0.fuel.toNat → r = 1#64 ∨ r = 20#64 → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (substRetAst hp) md := by
  have hmd' : (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) extd ⋆
      ArrSet hd substArrs vsd ⋆ F hp hd ⋆ R) md := by
    unfold SubstM6Mem at hmd; framecalc using hmd
  dsimp only [FullHdr.At] at hmd'
  unfold substRetAst
  refine wp_join_group (ts := [i64])
    (fun (ret, ()) mf => mf = md ∧
      ((ret = 20#64 ∧ hd.inconsistent ≠ 0#64) ∨ (ret = 1#64 ∧ hd.inconsistent = 0#64)))
    (fun _ ⟨ret, ⟨⟩⟩ mf ⟨hmf, hrc⟩ => by
      subst mf; rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          rcases hrc with ⟨rfl, hinc⟩ | ⟨rfl, _⟩
          · exact hQ 20#64 hd extd vsd md hsd.m6 hsd.extRel hsd.fr hsd.hb hsd.len hsd.inv
              (fun h => by cases h) hsd.cl0 hsd.fuel (Or.inr rfl)
              (fun _ => subst_exit_unsat hsd.inv hinc) hsd.gu hmd
          · exact hQ 1#64 hd extd vsd md hsd.m6 hsd.extRel hsd.fr hsd.hb hsd.len hsd.inv
              (fun _ hoom => hsd.wat hoom) hsd.cl0 hsd.fuel (Or.inl rfl) (fun h => by cases h)
              hsd.gu hmd)
    (fun _ hJret => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inl ⟨rfl, by assumption⟩⟩
        · ftactic => exact ⟨rfl, Or.inr ⟨rfl, by assumption⟩⟩)

private theorem subst_post_loop_wp (F : SubstExtraFrame) (hF : SubstExtraFrameOk F) (Γ : Env)
    {HFr : FullHdr → FullHdr → Prop} (hHFr : SubstHFrOps HFr)
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop} (hExt : SubstExtRelOps ExtRel)
    (hGetWm4 : Γ.Has "kissat_get_watermark4" (substGetWm4SpecWith substArrs F))
    (hSetWm4 : Γ.Has "kissat_set_watermark4" (substSetWm4SpecWith substArrs F))
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" (substWatchLargeSpecWith F HFr))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substArrs F ExtRel))
    (hFlushTrail : Γ.Has "kissat_flush_trail" (substFlushTrailSpecWith F HFr ExtRel))
    {Q : Post [i64]} {X : XPost} {F0 : CNF Nat} {hp : BitVec 64} {did_strip : Bool}
    {h0 hb : FullHdr} {ext0 extb : List (BitVec 64)} {vs0 vsb : ArrVals}
    {R : Mem 64 → Prop} {mb : Mem 64}
    (hsb : SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hb extb vsb)
    (hnol_b : did_strip = true → hb.oom = 0#64 → ∀ l < 2 * hb.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vsb.watch_stk (watchOff vsb.watch_vec l)
        (watchSize vsb.watch_vec l) = [])
    (hmb : (SubstM6Mem hp hb extb substArrs vsb ⋆ F hp hb ⋆ R) mb)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext0 ext' → HFr h0 h' → SubstHdrBounds h' →
      ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
      (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
      h'.fuel.toNat ≤ h0.fuel.toNat → r = 1#64 ∨ r = 20#64 → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (SubstM6Mem hp h' ext' substArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (substPostLoopAst hp did_strip) mb := by
  have hmb' : (Eq (hb.At hp) ⋆ array64 (hp - 2304#64) extb ⋆
      ArrSet hb substArrs vsb ⋆ F hp hb ⋆ R) mb := by
    unfold SubstM6Mem at hmb; framecalc using hmb
  dsimp only [FullHdr.At] at hmb'
  unfold substPostLoopAst
  refine wp_join0
    (fun mc => ∃ hc0 extc vsc, SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hc0 extc vsc ∧
      (SubstM6Mem hp hc0 extc substArrs vsc ⋆ F hp hc0 ⋆ R) mc)
    (fun _ mc ⟨hc0, extc, vsc, hsc, hmc⟩ => ?_) (fun _ hJw => ?_)
  · rw [Blocks.get_here]
    have hmc' : (Eq (hc0.At hp) ⋆ array64 (hp - 2304#64) extc ⋆
        ArrSet hc0 substArrs vsc ⋆ F hp hc0 ⋆ R) mc := by
      unfold SubstM6Mem at hmc; framecalc using hmc
    dsimp only [FullHdr.At] at hmc'
    refine wp_join0
      (fun md => ∃ hd extd vsd, SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hd extd vsd ∧
        (SubstM6Mem hp hd extd substArrs vsd ⋆ F hp hd ⋆ R) md)
      (fun _ md ⟨hd, extd, vsd, hsd, hmd⟩ => by
        rw [Blocks.get_here]; exact subst_ret_wp hsd hmd hQ)
      (fun _ hJf => ?_)
    sym =>
      fsteps_nogrp
      · ftactic =>
          obtain ⟨F_cur_c, hspw_c⟩ := hsc.inv
          refine sub_wp_call hFlushTrail ?_
          dsimp only [vals, Arg.val]
          refine ⟨F0, F_cur_c, hc0, extc, vsc, R, hsc.m6, hsc.hb, hsc.len,
            hspw_c, hsc.wat (by assumption), hsc.cl0, hmc, ?_⟩
          intro rf hf extf vsf mf hm6f hextf hfrf hbf hlenf hspf hwatf hcl0f
            hflf hguf hmf
          have hm6f_u : (Eq (hf.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
              ArrSet hf substArrs vsf ⋆ F hp hf ⋆ R) mf := by
            unfold SubstM6Mem at hmf; framecalc using hmf
          dsimp only [FullHdr.At] at hm6f_u
          have hsf : SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hf extf vsf :=
            ⟨hm6f, hExt.trans hsc.extRel hextf, hHFr.trans hsc.fr hfrf,
             hbf, hlenf, hspf, fun _ => hwatf, hcl0f, Nat.le_trans hflf hsc.fuel, hguf.trans hsc.gu⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact subst_ret_wp hsf hmf hQ
            · ftactic => exact ⟨hf, extf, vsf, hsf, hmf⟩
      · ftactic => exact ⟨hc0, extc, vsc, hsc, hmc⟩
      · ftactic => exact ⟨hc0, extc, vsc, hsc, hmc⟩
      · ftactic => exact ⟨hc0, extc, vsc, hsc, hmc⟩
      · ftactic => exact ⟨hc0, extc, vsc, hsc, hmc⟩
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hds_t : did_strip = true := by assumption
          obtain ⟨F_cur_b, hspw_b⟩ := hsb.inv
          refine sub_wp_call hWatchLarge ?_
          dsimp only [vals, Arg.val]
          refine ⟨F0, F_cur_b, hb, vsb, array64 (hp - 2304#64) extb ⋆ R,
            watchLargeOk_of_subst hsb.hb hsb.len hspw_b, hsb.hb, hsb.len, hspw_b,
            hnol_b hds_t (by assumption), hsb.cl0, substM6_focus hmb, ?_⟩
          intro hwl vswl mwl hfrwl hbwl hlenwl hspwwl hwatwl hcl0wl hflwl hguwl hmwl_f
          have hmwl := substM6_unfocus hmwl_f
          have hmwl' : (Eq (hwl.At hp) ⋆ array64 (hp - 2304#64) extb ⋆
              ArrSet hwl substArrs vswl ⋆ F hp hwl ⋆ R) mwl := by
            unfold SubstM6Mem at hmwl; framecalc using hmwl
          dsimp only [FullHdr.At] at hmwl'
          have hfr_wl : HFr h0 hwl := hHFr.trans hsb.fr hfrwl
          have hfl_wl : hwl.fuel.toNat ≤ h0.fuel.toNat := by rw [hflwl]; exact hsb.fuel
          have hgu_wl : vswl.glue_used[23]? = vs0.glue_used[23]? := hguwl.trans hsb.gu
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 1#64 hwl extb vswl mwl hsb.m6 hsb.extRel hfr_wl hbwl
                  hlenwl ⟨F_cur_b, hspwwl⟩ (fun _ _ => hwatwl) hcl0wl hfl_wl
                  (Or.inl rfl) (fun h => by cases h) hgu_wl hmwl
            · ftactic =>
                refine sub_wp_call hGetWm4 ?_
                dsimp only [vals, Arg.val]
                refine ⟨hwl, extb, vswl, R, hsb.m6, hbwl, hlenwl, hmwl, ?_⟩
                intro wm4_2 _ hm_g2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine sub_wp_call hSetWm4 ?_
                    dsimp only [vals, Arg.val]
                    refine ⟨hwl, extb, vswl, R, hsb.m6, hbwl, hlenwl, hm_g2, ?_⟩
                    intro ext_w2 m_w2 _ hm6_w2 hext_w2 hm_w2
                    have hext0_w2 : ExtRel ext0 ext_w2 :=
                      hExt.trans hsb.extRel (hExt.of_w2a hext_w2)
                    have hm_w2' : (Eq (hwl.At hp) ⋆ array64 (hp - 2304#64) ext_w2 ⋆
                        ArrSet hwl substArrs vswl ⋆ F hp hwl ⋆ R) m_w2 := by
                      unfold SubstM6Mem at hm_w2; framecalc using hm_w2
                    dsimp only [FullHdr.At] at hm_w2'
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i m_p0 hm_p0_raw
                        let hp0 := hwl.set_propagated 0#64
                        have hfr_p0 : DenseHdrFrame hwl hp0 :=
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        have hb_p0 : SubstHdrBounds hp0 :=
                          substHdrBounds_of_denseFrame hfr_p0
                            { hbwl.dense with
                              propagated_le := by
                                rw [show hp0.propagated.toNat = 0 from rfl]; exact Nat.zero_le _ }
                            hbwl
                        have hlen_p0 : ArrLensOk hp0 substArrs vswl := fun a ha => by
                          rw [expectedArrLen_congr_hdr hfr_p0.cfg]; exact hlenwl a ha
                        have hspw_p0 : SubstSparseInvW F0 F_cur_b hp0 vswl :=
                          { witness := coreWitnessInv_congr_hdr (h₁ := hwl) (h₂ := hp0)
                              rfl rfl rfl rfl rfl rfl rfl hspwwl.witness
                            lit_mark_zero := hspwwl.lit_mark_zero
                            arena_nodup := hspwwl.arena_nodup
                            last_learned := hspwwl.last_learned
                            dense_zero := hspwwl.dense_zero }
                        have hwat_p0 : DenseWatchLargeOk hp0 vswl :=
                          denseWatchLargeOk_congr hwatwl rfl rfl rfl rfl rfl rfl rfl
                        have hm_p0 : (SubstM6Mem hp hp0 ext_w2 substArrs vswl ⋆
                            F hp hp0 ⋆ R) m_p0 := by
                          rw [← hF hp hwl hp0 hfr_p0]
                          have ha_eq : ArrSet hp0 substArrs vswl = ArrSet hwl substArrs vswl :=
                            ArrSet.congr_hdr hfr_p0.cfg.symm
                          unfold SubstM6Mem; rw [ha_eq]; dsimp only [FullHdr.At]
                          framecalc using hm_p0_raw
                        refine sub_wp_call hProp ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨F0, F_cur_b, hp0, ext_w2, vswl, R, hm6_w2, hb_p0,
                          hlen_p0, hspw_p0.witness, hwat_p0, hspw_p0.arena_nodup,
                          hcl0wl, hspw_p0.dense_zero, hm_p0, ?_⟩
                        intro rp hp_out ext_p vsp mp hm6p hextp hfrp hbp hlenp hwp
                          hwatp hcl0p hdmp halp hpermp _ hlmp hllp hgup hflp _ hpr1 _ hmp
                        have hext0p := hExt.trans hext0_w2 hextp
                        have hfr0p := hHFr.trans hfr_wl
                          (hHFr.trans (hHFr.of_dense hfr_p0) (hHFr.of_dense hfrp))
                        have hfl0p : hp_out.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hflp hfl_wl
                        have hspwp := substSparseInvW_after_prop hfrp hspw_p0 hwp
                          hdmp halp hpermp (hlmp (by decide)) (hllp (by decide))
                        have hgup0 : vsp.glue_used[23]? = vs0.glue_used[23]? :=
                          (hgup (by decide)).trans hgu_wl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hrp1 : rp = 1#64 := by assumption
                              exact hQ 20#64 hp_out ext_p vsp mp hm6p hext0p hfr0p hbp
                                hlenp ⟨F_cur_b, hspwp⟩ (fun h => by cases h) hcl0p hfl0p
                                (Or.inr rfl) (fun _ => hpr1 hrp1) hgup0 hmp
                          · ftactic =>
                              exact ⟨hp_out, ext_p, vsp,
                                ⟨hm6p, hext0p, hfr0p, hbp, hlenp, ⟨F_cur_b, hspwp⟩,
                                 fun _ => hwatp, hcl0p, hfl0p, hgup0⟩, hmp⟩
      · ftactic => exact ⟨hb, extb, vsb, hsb, hmb⟩
      · ftactic => exact ⟨hb, extb, vsb, hsb, hmb⟩
      · ftactic => exact ⟨hb, extb, vsb, hsb, hmb⟩

/-- Framed `substArrs` + `M6HdrExt` WP proof for `kissat_substitute`. -/
public theorem kissat_substitute_wp_framed (F : SubstExtraFrame) (hF : SubstExtraFrameOk F)
    (Γ : Env) (HFr : FullHdr → FullHdr → Prop) (hHFr : SubstHFrOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (hExt : SubstExtRelOps ExtRel)
    (hGetWm4 : Γ.Has "kissat_get_watermark4" (substGetWm4SpecWith substArrs F))
    (hSetWm4 : Γ.Has "kissat_set_watermark4" (substSetWm4SpecWith substArrs F))
    (hBacktrack : Γ.Has "kissat_backtrack" (backtrackSpecWith F HFr))
    (hGetWm : Γ.Has "kissat_get_watermark" (substGetWmSpecWith substArrs F))
    (hF64From : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hF64Mul : Γ.Has "f64u_mul" f64uMulSpec)
    (hF64To : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hTarjan : Γ.Has "kissat_determine_representatives" (tarjanSccCallSpecWith F HFr))
    (hElimVars : Γ.Has "kissat_substitute_eliminate_vars"
      (substElimVarsCallSpecWith F HFr ExtRel))
    (hRewriteBins : Γ.Has "kissat_substitute_binaries"
      (substBinsCallSpecWith F HFr ExtRel))
    (hRewriteAr : Γ.Has "kissat_substitute_clauses"
      (substClausesCallSpecWith F HFr ExtRel))
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" (substWatchLargeSpecWith F HFr))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substArrs F ExtRel))
    (hFlushTrail : Γ.Has "kissat_flush_trail" (substFlushTrailSpecWith F HFr ExtRel)) :
    ∀ args m Q X, substituteSpecWith F HFr ExtRel args m Q X →
      Func.wp Γ kissat_substitute_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0, hm0, hQ⟩
  unfold Func.wp kissat_substitute_body
  refine sub_wp_call hGetWm4 ?_
  dsimp only [vals, Arg.val]
  refine ⟨h0, ext0, vs0, R, hm60, hb0, hlen0, hm0, ?_⟩
  intro wm4 _ hm_g
  sym =>
    fsteps_nogrp
    ftactic =>
      refine sub_wp_call hSetWm4 ?_
      dsimp only [vals, Arg.val]
      refine ⟨h0, ext0, vs0, R, hm60, hb0, hlen0, hm_g, ?_⟩
      intro ext1 m_wm _ hm6_1 hext_w1 hm_wm
      have hext01 : ExtRel ext0 ext1 := hExt.of_w2a hext_w1
      have hgu_len : vs0.glue_used.length = 64 := hlen0 .glue_used (by decide)
      have hm_wm_gu : (Eq (h0.At hp) ⋆ array (t := i32) h0.glue_used vs0.glue_used ⋆
          ArrSet h0 (substArrs.filter (· ∉ [.glue_used])) vs0 ⋆
          array64 (hp - 2304#64) ext1 ⋆ F hp h0 ⋆ R) m_wm := by
        have h1 := substM6Mem_carve_sub substArrs_nodup (sub := [.glue_used]) (by decide)
          (by decide) hp h0 ext1 vs0 (F hp h0 ⋆ R) (by simpa only [sep_assoc] using hm_wm)
        simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at h1
        framecalc using h1
      dsimp only [FullHdr.At] at hm_wm_gu
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_gu pk hpk_eq _ hm_gu_raw
          let vs_g : ArrVals := { vs0 with glue_used := vs0.glue_used.set 34 0#32 }
          have hlen_g : ArrLensOk h0 substArrs vs_g := fun a ha => by
            cases a with
            | glue_used => change (vs0.glue_used.set 34 0#32).length = 64; simp [hgu_len]
            | _ => exact hlen0 _ ha
          have hinv_g := substSparseInv_after_gu34 hinv0
          have hwat_g : (h0.oom = 0#64 ∨ h0.cur_level ≠ 0#64) → DenseWatchLargeOk h0 vs_g :=
            fun h => denseWatchLargeOk_congr (hwat0 h) rfl rfl rfl rfl rfl rfl rfl
          have hgu_23 : vs_g.glue_used[23]? = vs0.glue_used[23]? := by
            dsimp only [vs_g]; exact List.getElem?_set_ne (by decide)
          have hm_gu : (SubstM6Mem hp h0 ext1 substArrs vs_g ⋆ F hp h0 ⋆ R) m_gu := by
            have hpk_g : pk = vs_g.glue_used := hpk_eq
            have hm1 : (SubstM6Mem hp h0 ext1 [.glue_used] vs_g ⋆
                ArrSet h0 (substArrs.filter (· ∉ [.glue_used])) vs_g ⋆ (F hp h0 ⋆ R)) m_gu := by
              simp only [SubstM6Mem, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
              rw [substM6_arr_rest_gu]
              rw [hpk_g] at hm_gu_raw
              framecalc using hm_gu_raw
            have hm2 := substM6Mem_merge_sub substArrs_nodup (sub := [.glue_used]) (by decide)
              (by decide) hp (h := h0) (h' := h0) rfl hm1
            have hvs_id : mergeArrVals [.glue_used] vs_g vs_g = vs_g := by cases vs_g; rfl
            rw [hvs_id] at hm2
            framecalc using hm2
          clear hm_gu_raw hm_wm_gu
          refine wp_join0
            (fun m1 => ∃ h1 vs1, SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 h1 ext1 vs1 ∧
              (SubstM6Mem hp h1 ext1 substArrs vs1 ⋆ F hp h1 ⋆ R) m1)
            (fun _ m1 ⟨h1, vs1, hs1, hm1⟩ => ?_) (fun _ hJbt => ?_)
          · -- After `if (h->cur_level != 0) kissat_backtrack(h, 0);`
            rw [Blocks.get_here]
            have hm1' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                ArrSet h1 substArrs vs1 ⋆ F hp h1 ⋆ R) m1 := by
              unfold SubstM6Mem at hm1; framecalc using hm1
            dsimp only [FullHdr.At] at hm1'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hQ 1#64 h1 ext1 vs1 m1 hs1.m6 hs1.extRel hs1.fr hs1.hb hs1.len hs1.inv
                    (fun _ hoom => hs1.wat hoom) hs1.cl0 hs1.fuel (Or.inl rfl)
                    (fun h => by cases h) hs1.gu hm1
              · ftactic =>
                  have hoom1z : h1.oom = 0#64 := by assumption
                  have hwat1 : DenseWatchLargeOk h1 vs1 := hs1.wat hoom1z
                  refine sub_wp_call hGetWm ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨h1, ext1, vs1, R, by decide, hs1.m6, hs1.hb, hs1.len, hm1, ?_⟩
                  intro last_p ext1_wm m_w1 hm6_w1 hinit_eq hm_w1
                  have hext_wm : ExtRel ext0 ext1_wm :=
                    hExt.of_w2a fun hi0 => by
                      obtain ⟨hi1, _⟩ := hext_w1 hi0
                      rw [hinit_eq hi1]; exact hext_w1 hi0
                  have hs_w1 : SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 h1 ext1_wm vs1 :=
                    { hs1 with m6 := hm6_w1, extRel := hext_wm, wat := fun _ => hwat1 }
                  have hm_w1' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1_wm ⋆
                      ArrSet h1 substArrs vs1 ⋆ F hp h1 ⋆ R) m_w1 := by
                    unfold SubstM6Mem at hm_w1; framecalc using hm_w1
                  dsimp only [FullHdr.At] at hm_w1'
                  refine wp_join_group (ts := [i64]) (fun (_, ()) md => md = m_w1)
                    (fun _ ⟨_dt, ⟨⟩⟩ md hmd => ?_) (fun _ hDt => ?_)
                  · subst md; rw [Blocks.get_here]; dsimp only
                    refine sub_wp_call hF64From (fun dt => ?_)
                    refine sub_wp_call hF64Mul (fun prod => ?_)
                    refine sub_wp_call hF64To (fun sub_lim => ?_)
                    -- Outer loop + break (`did_strip, round`)
                    refine wp_join_group (ts := [.bool, i64])
                      (fun (did_strip, _, ()) mb =>
                        ∃ hb extb vsb, SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hb extb vsb ∧
                          (did_strip = true → hb.oom = 0#64 → ∀ l < 2 * hb.cur_vars.toNat,
                            Spec.Arena.arenaWatchLargePairs vsb.watch_stk
                              (watchOff vsb.watch_vec l) (watchSize vsb.watch_vec l) = []) ∧
                          (SubstM6Mem hp hb extb substArrs vsb ⋆ F hp hb ⋆ R) mb)
                      (fun _ ⟨did_strip, _rb, ⟨⟩⟩ mb ⟨hb, extb, vsb, hsb, hnol_b, hmb⟩ => ?_)
                      (fun _ hBrk => ?_)
                    · -- Post-loop body at `Js (did_strip, round, ())`
                      rw [Blocks.get_here]; dsimp only
                      exact subst_post_loop_wp F hF Γ hHFr hExt hGetWm4 hSetWm4 hWatchLarge hProp
                        hFlushTrail hsb hnol_b hmb hQ
                    · -- Loop `while (round < 2 && h->inconsistent == 0 && h->oom == 0)`
                      refine wp_loop_inv (ts := [.bool, i64])
                        (fun (did_strip, round, ()) ml =>
                          round.toNat ≤ 2 ∧ (0 < round.toNat → did_strip = true) ∧
                          ∃ hl extl vsl, SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 hl extl vsl ∧
                            (did_strip = true → ∀ l < 2 * hl.cur_vars.toNat,
                              Spec.Arena.arenaWatchLargePairs vsl.watch_stk
                                (watchOff vsl.watch_vec l) (watchSize vsl.watch_vec l) = []) ∧
                            (SubstM6Mem hp hl extl substArrs vsl ⋆ F hp hl ⋆ R) ml)
                        (fun (_, round, ()) _ => 2 - round.toNat) ?_ ?_
                      · intro _ hLp
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨fun h => absurd h (by decide), h1, ext1_wm, vs1, hs_w1,
                              fun h => absurd h (by decide), hm_w1⟩
                      rintro _ ⟨did_strip, round, ⟨⟩⟩ ml ⟨hr_le, hr_strip, hl, extl, vsl, hsl,
                          hnol_l, hml⟩ hLp
                      rw [Blocks.get_here]; dsimp only
                      have hml' : (Eq (hl.At hp) ⋆ array64 (hp - 2304#64) extl ⋆
                          ArrSet hl substArrs vsl ⋆ F hp hl ⋆ R) ml := by
                        unfold SubstM6Mem at hml; framecalc using hml
                      dsimp only [FullHdr.At] at hml'
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hr_lt : round.toNat < 2 := by assumption
                            have hr1 : (round + 1).toNat = round.toNat + 1 :=
                              bv64_add1_toNat (by omega)
                            obtain ⟨F_cur, hspw⟩ := hsl.inv
                            -- Call 1: `kissat_determine_representatives(h)`
                            refine sub_wp_call hTarjan ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨F0, F_cur, hl, vsl, array64 (hp - 2304#64) extl ⋆ R,
                              hsl.hb, hsl.len, hspw, hsl.wat (by assumption), hsl.cl0,
                              substM6_focus hml, ?_⟩
                            intro ucnt h2 vs2 m2 hfr2 hb2 hlen2 hspw2 hwat2 hcl02 hfl2 huc_le hus2
                              hrepr2 hnol2_pres hgu2 hm2_f
                            have hfr02 : HFr h0 h2 := hHFr.trans hsl.fr hfr2
                            have hfl02 : h2.fuel.toNat ≤ h0.fuel.toNat := by
                              rw [hfl2]; exact hsl.fuel
                            have hgu02 : vs2.glue_used[23]? = vs0.glue_used[23]? :=
                              hgu2.trans hsl.gu
                            have hm2 := substM6_unfocus hm2_f
                            have hm2' : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) extl ⋆
                                ArrSet h2 substArrs vs2 ⋆ F hp h2 ⋆ R) m2 := by
                              unfold SubstM6Mem at hm2; framecalc using hm2
                            dsimp only [FullHdr.At] at hm2'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hinc2 : h2.inconsistent ≠ 0#64 := by assumption
                                  exact hQ 20#64 h2 extl vs2 m2 hsl.m6 hsl.extRel hfr02 hb2 hlen2
                                    ⟨F_cur, hspw2⟩ (fun h => by cases h) hcl02 hfl02 (Or.inr rfl)
                                    (fun _ => hspw2.witness.ext_sound.2
                                      (hspw2.witness.inconsistent_sound hinc2))
                                    hgu02 hm2
                              · ftactic =>
                                  have hinc2z : h2.inconsistent = 0#64 := by assumption
                                  have hmv2 : h2.max_vars = hl.max_vars :=
                                    congrArg FullHdrCfg.max_vars (hHFr.cfg hfr2)
                                  -- Call 2: `kissat_substitute_eliminate_vars(h, ucnt)`
                                  refine sub_wp_call hElimVars ?_
                                  dsimp only [vals, Arg.val]
                                  refine ⟨F0, F_cur, h2, extl, vs2, R, hsl.m6, hb2, hlen2, hspw2,
                                    hwat2, hcl02, hrepr2 hinc2z, by rw [hmv2]; exact huc_le, hus2,
                                    hm2, ?_⟩
                                  intro ok3 h3 ext3 vs3 m3 hm63 hext3 hfr3 hb3 hlen3 hspw3 hwat3
                                    hcl03 hfl3 hrepr3 hfail3 hnol3_pres hgu3 hm3
                                  have hext03 := hExt.trans hsl.extRel hext3
                                  have hfr03 := hHFr.trans hfr02 hfr3
                                  have hfl03 : h3.fuel.toNat ≤ h0.fuel.toNat :=
                                    Nat.le_trans hfl3 hfl02
                                  have hgu03 := hgu3.trans hgu02
                                  have hs3 : SubstLoopState HFr ExtRel F0 hp h0 ext0 vs0 h3 ext3
                                      vs3 :=
                                    ⟨hm63, hext03, hfr03, hb3, hlen3, ⟨F_cur, hspw3⟩, fun _ =>
                                      hwat3,
                                     hcl03, hfl03, hgu03⟩
                                  have hnol3 : did_strip = true → ∀ l < 2 * h3.cur_vars.toNat,
                                      Spec.Arena.arenaWatchLargePairs vs3.watch_stk
                                        (watchOff vs3.watch_vec l) (watchSize vs3.watch_vec l) =
                                        [] := fun hds => hnol3_pres (hnol2_pres (hnol_l hds))
                                  cases ok3
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hQ 20#64 h3 ext3 vs3 m3 hm63 hext03 hfr03 hb3 hlen3
                                          ⟨F_cur, hspw3⟩ (fun h => by cases h) hcl03 hfl03
                                          (Or.inr rfl) (fun _ => hfail3 rfl) hgu03 hm3
                                  · have hm3' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                        ArrSet h3 substArrs vs3 ⋆ F hp h3 ⋆ R) m3 := by
                                      unfold SubstM6Mem at hm3; framecalc using hm3
                                    dsimp only [FullHdr.At] at hm3'
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        -- Join `any_sub` (`.bool`, lines 179 & 228-237)
                                        refine wp_join_group (ts := [.bool])
                                          (fun (_any_sub, ()) m3a => m3a = m3)
                                          (fun _ ⟨any_sub, ⟨⟩⟩ m3a hm3a => ?_)
                                          (fun _ hJas => ?_)
                                        · subst m3a; rw [Blocks.get_here]; dsimp only
                                          -- Join `Js_3`: break if `round > 0 && !any_sub`
                                          refine wp_join0 (fun m3b => m3b = m3)
                                            (fun _ m3b hm3b => ?_) (fun _ hJb3 => ?_)
                                          · subst m3b; rw [Blocks.get_here]
                                            -- Join `Js_2` (`did_strip'`): after `binaries`
                                            refine wp_join_group (ts := [.bool])
                                              (fun (did_strip', ()) m4 =>
                                                ∃ h4 ext4 vs4,
                                                  M6Geom hp ext4 ∧ ExtRel ext0 ext4 ∧ HFr h0 h4 ∧
                                                  SubstHdrBounds h4 ∧ ArrLensOk h4 substArrs vs4 ∧
                                                  SubstSparseInvW F0 F_cur h4 vs4 ∧
                                                  DenseWatchLargeOk (h4.set_oom 1#64) vs4 ∧
                                                  h4.cur_level = 0#64 ∧
                                                  h4.fuel.toNat ≤ h0.fuel.toNat ∧
                                                  ReprEquiv F_cur h4.cur_vars.toNat vs4.repr ∧
                                                  did_strip' = true ∧
                                                  (h4.oom = 0#64 → ∀ l < 2 * h4.cur_vars.toNat,
                                                    Spec.Arena.arenaWatchLargePairs vs4.watch_stk
                                                      (watchOff vs4.watch_vec l)
                                                      (watchSize vs4.watch_vec l) = []) ∧
                                                  vs4.glue_used[23]? = vs0.glue_used[23]? ∧
                                                  (SubstM6Mem hp h4 ext4 substArrs vs4 ⋆
                                                    F hp h4 ⋆ R) m4)
                                              (fun _ ⟨did_strip', ⟨⟩⟩ m4 ⟨h4, ext4, vs4, hm64,
                                                  hext04, hfr04, hb4, hlen4, hspw4, hwat4, hcl04,
                                                  hfl04, hrepr4, hds4_t, hnol4_oom, hgu04, hm4⟩ =>
                                                ?_)
                                              (fun _ hJbin => ?_)
                                            · -- Body of `Js_2`: check `oom`, then `clauses`
                                              rw [Blocks.get_here]; dsimp only
                                              have hm4' : (Eq (h4.At hp) ⋆
                                                  array64 (hp - 2304#64) ext4 ⋆
                                                  ArrSet h4 substArrs vs4 ⋆ F hp h4 ⋆ R) m4 := by
                                                unfold SubstM6Mem at hm4; framecalc using hm4
                                              dsimp only [FullHdr.At] at hm4'
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hoom4_nz : h4.oom ≠ 0#64 := by assumption
                                                    have hwat4_full :=
                                                      denseWatchLargeOk_of_oom_nz_set_oom hwat4
                                                        hoom4_nz
                                                    exact ⟨h4, ext4, vs4,
                                                      ⟨hm64, hext04, hfr04, hb4, hlen4,
                                                       ⟨F_cur, hspw4⟩, fun _ => hwat4_full, hcl04,
                                                       hfl04, hgu04⟩,
                                                      fun _ hoom4_z => absurd hoom4_z hoom4_nz,
                                                      hm4⟩
                                                · ftactic =>
                                                    have hoom4_z : h4.oom = 0#64 := by assumption
                                                    refine sub_wp_call hRewriteAr ?_
                                                    dsimp only [vals, Arg.val]
                                                    refine ⟨F0, F_cur, h4, ext4, vs4, R, hm64, hb4,
                                                      hlen4, hspw4, hwat4, hnol4_oom, hcl04,
                                                      hrepr4, hm4, ?_⟩
                                                    intro ok5 h5 ext5 vs5 m5 hm65 hext5 hfr5 hb5
                                                      hlen5 hspw5 hwat5 hcl05 hfl5 hfail5 hnol5_pres
                                                      hgu5 hm5
                                                    have hext05 := hExt.trans hext04 hext5
                                                    have hfr05 := hHFr.trans hfr04 hfr5
                                                    have hfl05 : h5.fuel.toNat ≤ h0.fuel.toNat :=
                                                      Nat.le_trans hfl5 hfl04
                                                    have hgu05 := hgu5.trans hgu04
                                                    have hnol5 : ∀ l < 2 * h5.cur_vars.toNat,
                                                        Spec.Arena.arenaWatchLargePairs
                                                          vs5.watch_stk (watchOff vs5.watch_vec l)
                                                          (watchSize vs5.watch_vec l) = [] :=
                                                      hnol5_pres (hnol4_oom hoom4_z)
                                                    have hwat5_full : DenseWatchLargeOk h5 vs5 :=
                                                      denseWatchLargeOk_of_no_large
                                                        (fun _ => hnol5)
                                                    have hs5 : SubstLoopState HFr ExtRel F0 hp h0
                                                        ext0 vs0 h5 ext5 vs5 :=
                                                      ⟨hm65, hext05, hfr05, hb5, hlen5,
                                                       ⟨F_cur, hspw5⟩, fun _ => hwat5_full,
                                                       hcl05, hfl05, hgu05⟩
                                                    have hm5' : (Eq (h5.At hp) ⋆
                                                        array64 (hp - 2304#64) ext5 ⋆
                                                        ArrSet h5 substArrs vs5 ⋆
                                                        F hp h5 ⋆ R) m5 := by
                                                      unfold SubstM6Mem at hm5; framecalc using hm5
                                                    dsimp only [FullHdr.At] at hm5'
                                                    cases ok5
                                                    · sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          exact hQ 20#64 h5 ext5 vs5 m5 hm65
                                                            hext05 hfr05 hb5 hlen5 ⟨F_cur, hspw5⟩
                                                            (fun h => by cases h) hcl05 hfl05
                                                            (Or.inr rfl) (fun _ => hfail5 rfl)
                                                            hgu05 hm5
                                                    · sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            exact ⟨h5, ext5, vs5, hs5,
                                                              fun _ _ => hnol5, hm5⟩
                                                        · ftactic =>
                                                            refine wp_join0 (fun m5a => m5a = m5)
                                                              (fun _ m5a hm5a => by
                                                                subst m5a; rw [Blocks.get_here]
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic => omega
                                                                  · ftactic =>
                                                                      exact ⟨by rw [hr1]; omega,
                                                                        fun _ => hds4_t, h5, ext5,
                                                                        vs5, hs5, fun _ => hnol5,
                                                                        hm5⟩
                                                                  · ftactic =>
                                                                      exact ⟨h5, ext5, vs5, hs5,
                                                                        fun _ _ => hnol5, hm5⟩
                                                                  · ftactic => omega
                                                                  · ftactic =>
                                                                      exact ⟨by rw [hr1]; omega,
                                                                        fun _ => hds4_t, h5, ext5,
                                                                        vs5, hs5, fun _ => hnol5,
                                                                        hm5⟩)
                                                              (fun _ _ => by
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      exact ⟨h5, ext5, vs5, hs5,
                                                                        fun _ _ => hnol5, hm5⟩
                                                                  · ftactic => rfl
                                                                  · ftactic => rfl)
                                            · -- Entry of `Js_2`: `(round == 0 || any_sub)`
                                              refine wp_join0 (fun m3c => m3c = m3)
                                                (fun _ m3c hm3c => ?_) (fun _ hJdo => ?_)
                                              · subst m3c; rw [Blocks.get_here]
                                                refine sub_wp_call hRewriteBins ?_
                                                dsimp only [vals, Arg.val]
                                                refine ⟨F0, F_cur, h3, ext3, vs3, R, hm63, hb3,
                                                  hlen3, hspw3, denseWatchLargeOk_set_oom hwat3,
                                                  hcl03, hrepr3, hm3, ?_⟩
                                                intro ok4 h4 ext4 vs4 m4 hm64 hext4 hfr4 hb4 hlen4
                                                  hspw4 hwat4 hcl04 hfl4 hrepr4 hfail4 hnol4 hgu4
                                                  hm4
                                                have hext04 := hExt.trans hext03 hext4
                                                have hfr04 := hHFr.trans hfr03 hfr4
                                                have hfl04 : h4.fuel.toNat ≤ h0.fuel.toNat :=
                                                  Nat.le_trans hfl4 hfl03
                                                have hgu04 := hgu4.trans hgu03
                                                cases ok4
                                                · sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hQ 20#64 h4 ext4 vs4 m4 hm64 hext04
                                                        hfr04 hb4 hlen4 ⟨F_cur, hspw4⟩
                                                        (fun h => by cases h) hcl04 hfl04
                                                        (Or.inr rfl) (fun _ => hfail4 rfl) hgu04
                                                        hm4
                                                · sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact ⟨h4, ext4, vs4, hm64, hext04, hfr04,
                                                        hb4, hlen4, hspw4, hwat4, hcl04, hfl04,
                                                        hrepr4, rfl, hnol4 rfl, hgu04, hm4⟩
                                              · sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rfl
                                                  · ftactic => rfl
                                                  · ftactic =>
                                                      have hr_nz : round ≠ 0#64 := by assumption
                                                      have hr_pos : 0 < round.toNat :=
                                                        Nat.pos_of_ne_zero (fun h =>
                                                          hr_nz (BitVec.eq_of_toNat_eq h))
                                                      have hds_t : did_strip = true :=
                                                        hr_strip hr_pos
                                                      exact ⟨h3, ext3, vs3, hm63, hext03, hfr03,
                                                        hb3, hlen3, hspw3,
                                                        denseWatchLargeOk_set_oom hwat3, hcl03,
                                                        hfl03, hrepr3, hds_t,
                                                        fun _ => hnol3 hds_t, hgu03, hm3⟩
                                          · sym =>
                                              fsteps_nogrp
                                              · ftactic => rfl
                                              · ftactic => exact ⟨h3, ext3, vs3, hs3,
                                                  fun h _ => hnol3 h, hm3⟩
                                              · ftactic => rfl
                                        · sym =>
                                            fsteps_nogrp <;> (ftactic => rfl)
                        · ftactic => exact ⟨hl, extl, vsl, hsl, fun h _ => hnol_l h, hml⟩
                        · ftactic => exact ⟨hl, extl, vsl, hsl, fun h _ => hnol_l h, hml⟩
                        · ftactic => exact ⟨hl, extl, vsl, hsl, fun h _ => hnol_l h, hml⟩
                  · sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
          · -- Entry of `if (h->cur_level != 0) kissat_backtrack(h, 0);`
            have hm_gu' : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
                ArrSet h0 substArrs vs_g ⋆ F hp h0 ⋆ R) m_gu := by
              unfold SubstM6Mem at hm_gu; framecalc using hm_gu
            dsimp only [FullHdr.At] at hm_gu'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcl_ne : h0.cur_level ≠ 0#64 := by assumption
                  obtain ⟨F_cur0, hspw0⟩ := hinv_g
                  refine sub_wp_call hBacktrack ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨F0, F_cur0, h0, vs_g, array64 (hp - 2304#64) ext1 ⋆ R,
                    hb0, hlen_g, hspw0, hwat_g (Or.inr hcl_ne), rfl, hcl_ne, substM6_focus hm_gu,
                    ?_⟩
                  intro h1 vs1 m1 hfr1 hb1 hlen1 hspw1 hwat1 hcl01 hfl1 hgu1 hm1_f
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h1, vs1,
                        ⟨hm6_1, hext01, hfr1, hb1, hlen1, ⟨F_cur0, hspw1⟩, fun _ => hwat1, hcl01,
                         by rw [hfl1]; exact Nat.le_refl _, hgu1.trans hgu_23⟩,
                        substM6_unfocus hm1_f⟩
              · ftactic =>
                  have hcl_z : h0.cur_level = 0#64 := by assumption
                  exact ⟨h0, vs_g,
                    ⟨hm6_1, hext01, hHFr.refl h0, hb0, hlen_g, hinv_g,
                     fun hoom => hwat_g (Or.inl hoom), hcl_z,
                     Nat.le_refl _, hgu_23⟩, hm_gu⟩

/-- Canonical standalone WP soundness theorem for `kissat_substitute` against
`Spec.Substitute.substituteSpec`. -/
public theorem kissat_substitute_wp (Γ : Env)
    (hGetWm4 : Γ.Has "kissat_get_watermark4" (substGetWm4SpecWith substArrs substEmpFrame))
    (hSetWm4 : Γ.Has "kissat_set_watermark4" (substSetWm4SpecWith substArrs substEmpFrame))
    (hBacktrack : Γ.Has "kissat_backtrack" (backtrackSpecWith substEmpFrame))
    (hGetWm : Γ.Has "kissat_get_watermark" (substGetWmSpecWith substArrs substEmpFrame))
    (hF64From : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hF64Mul : Γ.Has "f64u_mul" f64uMulSpec)
    (hF64To : Γ.Has "f64u_to_u64" f64uToU64Spec)
    (hTarjan : Γ.Has "kissat_determine_representatives" (tarjanSccCallSpecWith substEmpFrame))
    (hElimVars : Γ.Has "kissat_substitute_eliminate_vars"
      (substElimVarsCallSpecWith substEmpFrame))
    (hRewriteBins : Γ.Has "kissat_substitute_binaries" (substBinsCallSpecWith substEmpFrame))
    (hRewriteAr : Γ.Has "kissat_substitute_clauses" (substClausesCallSpecWith substEmpFrame))
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" (substWatchLargeSpecWith substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substArrs substEmpFrame))
    (hFlushTrail : Γ.Has "kissat_flush_trail" (substFlushTrailSpecWith substEmpFrame)) :
    ∀ args m Q X, substituteSpec args m Q X →
      Func.wp Γ kissat_substitute_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0, hm0, hQ⟩
  exact kissat_substitute_wp_framed substEmpFrame substEmpFrame_ok Γ SubstHdrFrame
    substHdrFrame_ops M6ExtW2aRel m6ExtW2aRel_ops hGetWm4 hSetWm4 hBacktrack hGetWm hF64From
    hF64Mul hF64To hTarjan hElimVars hRewriteBins hRewriteAr hWatchLarge hProp hFlushTrail
    (hp, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0,
      by unfold substEmpFrame; framecalc using hm0,
      fun r h' ext' vs' m' hm6' hext' hfr' hb' hlen' hinv' hwat' hcl0' hfl' hr h20 hgu hm' =>
        hQ r h' ext' vs' m' hm6' hext' hfr' hb' hlen' hinv' hwat' hcl0' hfl' hr h20 hgu
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
