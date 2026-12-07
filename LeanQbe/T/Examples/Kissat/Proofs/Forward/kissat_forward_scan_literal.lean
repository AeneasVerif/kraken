/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.ScanLitHelpers
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_scan_literal`
(`Proofs.Forward.kissat_forward_scan_literal`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem sl_lm_nz_getD {lm : List (BitVec 8)} {x : Nat}
    (hbd : x < lm.length) (hnz : (lm[x]'hbd).setWidth 32 ≠ 0#32) :
    lm[x]?.getD 0#8 ≠ 0#8 := by
  rw [List.getElem?_eq_getElem hbd, Option.getD_some]
  intro h0; apply hnz; rw [h0]; rfl

private theorem sl_lm_nz_mem {cv : Nat} {ar0 : List (BitVec 32)} {cref : BitVec 32}
    {lm : List (BitVec 8)} {x : Nat}
    (hlm_iff : ∀ y < 2 * cv, lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hx_lt : x < 2 * cv) (hbd : x < lm.length)
    (hnz : (lm[x]'hbd).setWidth 32 ≠ 0#32) :
    x ∈ arenaClauseLits ar0 cref.toNat :=
  hlm_iff x hx_lt (sl_lm_nz_getD hbd hnz)

private theorem sl_vals_ff {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)} {x : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hx_lt : x < 2 * cv) (hbd : x < vals.length)
    (hnp : ¬ ((0#32 : BitVec 32).slt ((vals[x]'hbd).signExtend 32) = true))
    (hnz : (vals[x]'hbd).signExtend 32 ≠ 0#32) :
    vals[x]?.getD 0#8 = 0xFF#8 := by
  have hdom := hvs.domain x hx_lt
  rw [List.getElem?_eq_getElem hbd, Option.getD_some] at hdom ⊢
  exact bv8_dom_neg_of_not_pos_ne0 hdom hnp hnz

private theorem sl_ng_of_and {ar : List (BitVec 32)} {cr : Nat}
    (hbd : cr < ar.length) (hc : (ar[cr]'hbd &&& 0x00080000#32) = 0#32) :
    arenaClauseGarb ar cr = false := by
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem hbd, Option.getD_some, hc]; rfl

private noncomputable def slH (h : FullHdr) (ni nr : BitVec 64) : FullHdr :=
  { h with num_irred := ni, num_redundant := nr }

@[simp] private theorem slH_cur_vars (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).cur_vars = h.cur_vars := rfl
@[simp] private theorem slH_max_vars (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).max_vars = h.max_vars := rfl
@[simp] private theorem slH_arena_cap (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).arena_cap = h.arena_cap := rfl
@[simp] private theorem slH_arena_len (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).arena_len = h.arena_len := rfl
@[simp] private theorem slH_wcap (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).wcap = h.wcap := rfl
@[simp] private theorem slH_wlen (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).wlen = h.wlen := rfl
@[simp] private theorem slH_wusable (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).wusable = h.wusable := rfl
@[simp] private theorem slH_ant_sz (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).ant_sz = h.ant_sz := rfl
@[simp] private theorem slH_arena_garbage (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).arena_garbage = h.arena_garbage := rfl
@[simp] private theorem slH_values (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).values = h.values := rfl
@[simp] private theorem slH_lit_mark (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).lit_mark = h.lit_mark := rfl
@[simp] private theorem slH_flags (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).flags = h.flags := rfl
@[simp] private theorem slH_arena (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).arena = h.arena := rfl
@[simp] private theorem slH_watch_vec (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).watch_vec = h.watch_vec := rfl
@[simp] private theorem slH_watch_stk (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).watch_stk = h.watch_stk := rfl
@[simp] private theorem slH_dense_mode (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).dense_mode = h.dense_mode := rfl

private theorem slH_self (h : FullHdr) : slH h h.num_irred h.num_redundant = h := by
  unfold slH; cases h; rfl

private theorem slH_frame (h : FullHdr) (ag wu asz ni nr : BitVec 64) :
    DenseHdrFrame h (slHdr (slH h ni nr) ag wu asz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sl_ok_slH {h : FullHdr} {ag wu asz ni0 nr0 ni1 nr1 : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk : List (BitVec 32)}
    (hok : ScanLitOk (slHdr (slH h ni0 nr0) ag wu asz) vals lm fl ar wvec wstk) :
    ScanLitOk (slHdr (slH h ni1 nr1) ag wu asz) vals lm fl ar wvec wstk :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt,
    wcap_lt := hok.wcap_lt, cur_vars_le := hok.cur_vars_le,
    arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le,
    vals_len := hok.vals_len, lm_len := hok.lm_len,
    fl_len := hok.fl_len, ar_len := hok.ar_len,
    wvec_len := hok.wvec_len, wstk_len := hok.wstk_len,
    dense_nz := hok.dense_nz }

private theorem slHdr_decClauseCount (h : FullHdr) (ag wu asz ni nr : BitVec 64)
    (chdr : BitVec 32) :
    let hc := decClauseCountHdr (slHdr (slH h ni nr) ag wu asz) chdr
    hc = slHdr (slH h hc.num_irred hc.num_redundant) ag wu asz := by
  unfold slH decClauseCountHdr; cases h
  split <;> (try split) <;> (try split) <;> rfl

private theorem slHdr_dec_set_ag (h : FullHdr) (ag wu asz ni nr ag_g : BitVec 64)
    (chdr : BitVec 32) :
    let hc := decClauseCountHdr (slHdr (slH h ni nr) ag wu asz) chdr
    hc.set_arena_garbage ag_g = slHdr (slH h hc.num_irred hc.num_redundant) ag_g wu asz := by
  unfold slH decClauseCountHdr; cases h
  split <;> (try split) <;> (try split) <;> rfl

private def SlJPost (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
    (ar0 wvec0 wstk0 wstk_p ar : List (BitVec 32)) (cref scan_lit cr dsz : BitVec 32)
    (off_s end_s p q : Nat) (R : Mem 64 → Prop) (mp : Mem 64)
    (_subs_b : Bool) (cand_b : BitVec 32) (sat_cr_b : Bool) (j_b : BitVec 32)
    (ms : Mem 64) : Prop :=
  (sat_cr_b = true → ∃ ag' ni' nr' fl' ar',
    ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 cref scan_lit off_s end_s
      (p + 2) q ag' fl' ar' wstk_p ∧
    (Eq ((slHdr (slH h ni' nr') ag' h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk_p ⋆
      F hp (slHdr (slH h ni' nr') ag' h.wusable h.ant_sz) ⋆ R) ms) ∧
  (sat_cr_b = false → ms = mp ∧
    (cand_b ≠ 0xFFFFFFFF#32 → j_b = dsz ∧
      cand_b.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
      lm[cand_b.toNat]?.getD 0#8 ≠ 0#8 ∧
      cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat ∧
      ∀ t < dsz.toNat,
        let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
        dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
        dl = cand_b.toNat ^^^ 1))

/-- Inner `j < dsz` clause literal-scan loop (`Src/Forward.lean:353-373`). -/
private def slInnerJExpr {V : Ty → Type} {K : List Ty → Type}
    (hp par plm pvals : V i64) (cr chdr dsz : V i32)
    (Bj : K [.bool, i32, .bool, i32]) : Expr V K [i32] :=
  Expr.group (sig := [[.bool, i32, i32]]) (fun Lj =>
    Blocks.cons (fun st =>
      let subs_d := st.1; let cand_j := st.2.1; let j := st.2.2.1;
      Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var j, Arg.var dsz, ())) (fun (bj, ()) =>
      Expr.jnz (Arg.var bj)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) (fun (cr64, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var cr64, Arg.imm 3, ())) (fun (c3, ()) =>
        Expr.let_ (Op.mk (.zext 32 64) (Arg.var j, ())) (fun (j64, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var c3, Arg.var j64, ())) (fun (idx, ()) =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) (fun (off, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var par, Arg.var off, ())) (fun (addr, ()) =>
        Expr.load i32 (Arg.var addr) (fun dl =>
        Expr.group (sig := [[.bool, i32, .bool]]) (fun _ =>
          Blocks.cons (fun st1 =>
            Expr.let_ (Op.mk (.add i32) (Arg.var j, Arg.imm 1, ())) (fun (jn, ()) =>
            Expr.jump Lj.fst (Arg.var st1.1, Arg.var st1.2.1, Arg.var jn, ()))) Blocks.nil)
          (fun J75 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var dl, ())) (fun (dl64, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var dl64, ())) (fun (lma, ()) =>
          Expr.load i8 (Arg.var lma) (fun lmv =>
          Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var lmv, ())) (fun (lm32, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var z8, ())) (fun (z32, ()) =>
          Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var lm32, Arg.var z32, ()))
            (fun (blm, ()) =>
          Expr.jnz (Arg.var blm)
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var dl, ())) (fun (dl64b, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var dl64b, ())) (fun (va, ()) =>
            Expr.load i8 (Arg.var va) (fun dv =>
            Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (vz8, ()) =>
            Expr.let_ (Op.mk (.sext 8 32) (Arg.var dv, ())) (fun (dv32, ()) =>
            Expr.let_ (Op.mk (.sext 8 32) (Arg.var vz8, ())) (fun (vz32, ()) =>
            Expr.let_ (Op.mk (.cmp .sgt i32 .bool rfl) (Arg.var dv32, Arg.var vz32, ()))
              (fun (bgt, ()) =>
            Expr.jnz (Arg.var bgt)
              (Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
                (Arg.var hp, Arg.var cr, ()) (fun _ =>
                Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                  (Arg.var hp, Arg.var chdr, ()) (fun _ =>
                Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) (fun (cr64g, ()) =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var cr64g, Arg.imm 4, ())) (fun (ocg, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var par, Arg.var ocg, ())) (fun (acg, ()) =>
                Expr.let_ (Op.mk (.or i32) (Arg.var chdr, Arg.imm 524288, ())) (fun (ghdr, ()) =>
                Expr.store (Arg.var ghdr) (Arg.var acg)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) (fun (pag1, ()) =>
                  Expr.load i64 (Arg.var pag1) (fun ag0 =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var ag0, Arg.imm 3, ())) (fun (ag3, ()) =>
                  Expr.let_ (Op.mk (.zext 32 64) (Arg.var dsz, ())) (fun (dsz64, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var ag3, Arg.var dsz64, ())) (fun (ag1, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) (fun (pag2, ()) =>
                  Expr.store (Arg.var ag1) (Arg.var pag2)
                    (Expr.jump Bj (Arg.var subs_d, Arg.var cand_j, Arg.imm true,
                      Arg.var j, ()))))))))))))))))
              (Expr.group (sig := [[.bool, i32]]) (fun _ =>
                Blocks.cons (fun st2 =>
                  Expr.jump J75.fst (Arg.var st2.1, Arg.var st2.2.1, Arg.imm false, ()))
                  Blocks.nil)
                (fun Jdv =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (vz8b, ()) =>
                Expr.let_ (Op.mk (.sext 8 32) (Arg.var dv, ())) (fun (dv32b, ()) =>
                Expr.let_ (Op.mk (.sext 8 32) (Arg.var vz8b, ())) (fun (vz32b, ()) =>
                Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var dv32b, Arg.var vz32b, ()))
                  (fun (bzeq, ()) =>
                Expr.jnz (Arg.var bzeq)
                  (Expr.jnz (Arg.var subs_d)
                    (Expr.let_ (Op.mk (.xor i32) (Arg.var dl, Arg.imm 1, ())) (fun (dln, ()) =>
                    Expr.let_ (Op.mk (.zext 32 64) (Arg.var dln, ())) (fun (dln64, ()) =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var dln64, ())) (fun (lna, ()) =>
                    Expr.load i8 (Arg.var lna) (fun lnv =>
                    Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (nz8, ()) =>
                    Expr.let_ (Op.mk (.zext 8 32) (Arg.var lnv, ())) (fun (ln32, ()) =>
                    Expr.let_ (Op.mk (.zext 8 32) (Arg.var nz8, ())) (fun (nz32, ()) =>
                    Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ln32, Arg.var nz32, ()))
                      (fun (bln, ()) =>
                    Expr.jnz (Arg.var bln)
                      (Expr.jump Bj (Arg.imm false, Arg.var cand_j, Arg.imm false,
                        Arg.var j, ()))
                      (Expr.let_ (Op.mk (.xor i32) (Arg.var dl, Arg.imm 1, ())) (fun (dln2, ()) =>
                      Expr.jump Jdv.fst (Arg.imm false, Arg.var dln2, ()))))))))))))
                    (Expr.jump Bj (Arg.var subs_d, Arg.imm 4294967295, Arg.imm false,
                      Arg.var j, ())))
                  (Expr.jump Jdv.fst (Arg.var subs_d, Arg.var cand_j, ()))))))))))))))))
            (Expr.jump J75.fst (Arg.var subs_d, Arg.var cand_j, Arg.imm false, ()))))))))))))))))))
        (Expr.jump Bj (Arg.var subs_d, Arg.var cand_j, Arg.imm false, Arg.var j, ()))))
    Blocks.nil) (fun Lj => Expr.jump Lj.fst (Arg.imm true, Arg.imm 4294967295, Arg.imm 0, ()))

private theorem sl_inner_j_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {hp : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit cr dsz : Val i32} {off_s end_s p q : Nat} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Bj : Cont [.bool, i32, .bool, i32]}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
      off_s end_s (p + 2) q ag_p fl_p ar_p wstk_p)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar_p cr.toNat = false)
    (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length)
    (hmp : (Eq ((slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_p ⋆
      F hp (slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz) ⋆ R) mp)
    (hBj : ∀ r m',
      (match r with
        | (subs_b, cand_b, sat_cr_b, j_b, ()) =>
          SlJPost F hp h F_cur vals lm ar0 wvec0 wstk0 wstk_p ar_p cref scan_lit cr dsz
            off_s end_s p q R mp subs_b cand_b sat_cr_b j_b m') → Bj r m') :
    wp Γ Q X (slInnerJExpr hp h.arena h.lit_mark h.values cr (ar_p[cr.toNat]'hcr_ar) dsz Bj)
      mp := by
  have hok := sl_ok_to_base hinv_skip.1
  have hmx := hok.max_vars_lt; have harc := hok.arena_cap_lt; have hcv := hok.cur_vars_le
  have hal := hok.arena_len_le
  simp only [slH_max_vars, slH_arena_cap, slH_cur_vars, slH_arena_len] at hmx harc hcv hal
  unfold dimacsBound at hmx harc
  have hlm_len : lm.length = 2 * h.max_vars.toNat := hok.lm_len
  have hvals_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
  have har_len : ar_p.length = h.arena_cap.toNat := hok.ar_len
  have hfl_len : fl_p.length = h.max_vars.toNat := hok.fl_len
  have hwf_cr := hinv_skip.2.1.refs_wf cr.toNat hcr_mem
  unfold slInnerJExpr
  refine wp_loop_inv (ts := [.bool, i32, i32])
    (fun (subs_d, cand_j, j, ()) mj => mj = mp ∧
      (subs_d = true → cand_j = 0xFFFFFFFF#32) ∧
      OccJLoopInv vals lm ar0 ar_p cref cr dsz cand_j j)
    (fun (_, _, j, ()) _ => dsz.toNat - j.toNat) ?_ ?_
  · intro _ hLoopJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, fun _ => rfl, Nat.zero_le _, fun _ _ ht => by simp at ht,
          fun h => absurd rfl h⟩
  · rintro _ ⟨subs_d, cand_j, j, ⟨⟩⟩ mj ⟨hmj, hsc, hj_le, hc_none, hc_some⟩ hLoopJ
    subst hmj
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < dsz.toNat := by assumption
          have hcrj : cr.toNat + 3 + j.toNat < ar_p.length := by omega
          have hdl_memD : (ar_p[cr.toNat + 3 + j.toNat]'hcrj).toNat ∈
              arenaClauseLits ar_p cr.toNat := by
            rw [sl_mem_clause_lits_iff (by rw [← hdsz_eq]; exact hcr_dsz)]
            refine ⟨j.toNat, by omega, ?_⟩
            rw [List.getElem?_eq_getElem hcrj, Option.getD_some]
          have hdl_lt : (ar_p[cr.toNat + 3 + j.toNat]'hcrj).toNat < 2 * h.cur_vars.toNat :=
            hinv_skip.2.1.lits_lt cr.toNat hcr_mem hng_cr _ hdl_memD
          have hj1 : (j + 1).toNat = j.toNat + 1 := by have := dsz.isLt; bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool, i32, .bool])
                (fun (s_n, c_n, _, ()) mJ => mJ = mj ∧
                  (s_n = true → c_n = 0xFFFFFFFF#32) ∧
                  OccJLoopInv vals lm ar0 ar_p cref cr dsz c_n (j + 1#32)) ?_ ?_
              · rintro _ ⟨s_n, c_n, _, ⟨⟩⟩ mJ ⟨rfl, hsn, hinv_n⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => change dsz.toNat - (j + 1).toNat < dsz.toNat - j.toNat; omega
                  · ftactic => exact ⟨rfl, hsn, hinv_n⟩
              · intro _ hJ75
                let dl := ar_p[cr.toNat + j.toNat + 3]'(by omega)
                have hi : cr.toNat + j.toNat + 3 = cr.toNat + 3 + j.toNat := by omega
                have hdl_eq' : ar_p[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl := by
                  rw [← hi, List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hdl_lt' : dl.toNat < 2 * h.cur_vars.toNat := by
                  simpa only [dl, hi] using hdl_lt
                have hdl_memD' : dl.toNat ∈ arenaClauseLits ar_p cr.toNat := by
                  simpa only [dl, hi] using hdl_memD
                have hdln_lt : (dl ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
                  change dl.toNat ^^^ 1 < 2 * h.cur_vars.toNat
                  have hdiv : (dl.toNat ^^^ 1) / 2 = dl.toNat / 2 := litVar_litNeg dl.toNat
                  omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let h_s := slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz
                      refine wp_call_of_spec _ _ (hMarkRem (hp, cr, ()) mj _ X ?_)
                      refine ⟨h_s, ar_p, vals, fl_p,
                        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec0 ⋆
                          array (t := i32) h.watch_stk wstk_p ⋆ R,
                        hmx, harc, hcv, hal, har_len, hvals_len, hfl_len, (by omega),
                        fun _ => by
                          have har2 : (ar_p[cr.toNat + 2]'(by omega)).toNat = dsz.toNat := by
                            rw [hdsz_eq]; unfold arenaClauseSize
                            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hwf_bd : cr.toNat + 3 + dsz.toNat ≤ h.arena_len.toNat := by
                            simp only [slH_arena_len] at hwf_cr
                            rw [← hdsz_eq] at hwf_cr
                            exact Nat.le_trans hwf_cr.2.2.1 hwf_cr.2.2.2.1
                          have har_len_s : h_s.arena_len = h.arena_len := rfl
                          rw [har_len_s, List.getElem?_eq_getElem (by omega),
                            Option.getD_some, har2]
                          exact hwf_bd,
                        by dsimp only [h_s, slHdr, slH]; framecalc, fun fl' m1 hfl'_len _ hm1 => ?_⟩
                      have hfl' : fl'.length = h.max_vars.toNat := hfl'_len.trans hfl_len
                      refine wp_call_of_spec _ _
                        (hDec (hp, ar_p[cr.toNat]'hcr_ar, ()) m1 _ X ?_)
                      refine ⟨h_s,
                        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec0 ⋆
                          array (t := i32) h.watch_stk wstk_p ⋆ array (t := i8) h.values vals ⋆
                          array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar_p ⋆ R,
                        by dsimp only [h_s, slHdr, slH]; framecalc, fun m2 hm2 => ?_⟩
                      let hc := decClauseCountHdr h_s (ar_p[cr.toNat]'hcr_ar)
                      let ar_g := ar_p.set cr.toNat ((ar_p[cr.toNat]'hcr_ar) ||| 0x00080000#32)
                      let ag_g := ag_p + 3#64 + dsz.setWidth 64
                      have har_g_eq : ar_g = ar_p.set cr.toNat
                          (arenaHdr ar_p cr.toNat ||| 0x00080000#32) := by
                        dsimp only [ar_g]; unfold arenaHdr
                        rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
                      have hinv_g : ScanLoopInv (slH h hc.num_irred hc.num_redundant) F_cur vals lm
                          ar0 wvec0 wstk0 cref scan_lit off_s end_s (p + 2) q ag_g fl' ar_g
                          wstk_p := by
                        have h1 := sl_mark_garb (h := slH h ni_p nr_p) (ag' := ag_g)
                          hinv_skip href0 hcr_mem hne_cref
                        rw [← har_g_eq] at h1
                        have h2 := sl_with_flags h1 hfl'
                        exact ⟨sl_ok_slH (sl_ok_of_hdr h2.1), h2.2⟩
                      have hag_hdr := slHdr_dec_set_ag h ag_p h.wusable h.ant_sz ni_p nr_p ag_g
                        (ar_p[cr.toNat]'hcr_ar)
                      have hhc_eq : hc = slHdr (slH h hc.num_irred hc.num_redundant)
                          ag_p h.wusable h.ant_sz :=
                        slHdr_decClauseCount h ag_p h.wusable h.ant_sz ni_p nr_p
                          (ar_p[cr.toNat]'hcr_ar)
                      have hF2 : F hp (slHdr (slH h hc.num_irred hc.num_redundant)
                            ag_g h.wusable h.ant_sz) =
                          F hp (slHdr (slH h hc.num_irred hc.num_redundant)
                            ag_p h.wusable h.ant_sz) :=
                        (hF hp h _ (slH_frame h ag_g h.wusable h.ant_sz _ _)).symm.trans
                          (hF hp h _ (slH_frame h ag_p h.wusable h.ant_sz _ _))
                      change (Eq (hc.At hp) ⋆ F hp hc ⋆ _) m2 at hm2
                      rw [hhc_eq] at hm2
                      dsimp only [slHdr] at hm2
                      unfold slH at hm2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine (fun {a1} (ha1 : a1 = ar_g) => ?_) (by assumption)
                          subst ha1
                          refine ⟨fun _ => ⟨ag_g, hc.num_irred, hc.num_redundant, fl', ar_g,
                              hinv_g, ?_⟩, fun hf => False.elim (Bool.noConfusion hf)⟩
                          rw [hF2]
                          dsimp only [slHdr]; unfold slH; framecalc
                  · ftactic =>
                      have hnp : ¬ ((0#32 : BitVec 32).slt
                          ((vals[dl.toNat]'(by omega)).signExtend 32) = true) := by
                        have hf : (0#32 : BitVec 32).slt
                            ((vals[dl.toNat]'(by omega)).signExtend 32) = false := by assumption
                        rw [hf]; decide
                      refine wp_join_group (ts := [.bool, i32])
                        (fun (s_n, c_n, ()) mJ => mJ = mj ∧
                          (s_n = true → c_n = 0xFFFFFFFF#32) ∧
                          OccJLoopInv vals lm ar0 ar_p cref cr dsz c_n (j + 1#32)) ?_ ?_
                      · rintro _ ⟨s_n, c_n, ⟨⟩⟩ mJ ⟨rfl, hsn, hinv_n⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨rfl, hsn, hinv_n⟩
                      · intro _ hJdv
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hst : subs_d = true := by assumption
                              have hcj : cand_j = 0xFFFFFFFF#32 := hsc hst
                              exact ⟨fun hf => False.elim (Bool.noConfusion hf),
                                fun _ => ⟨rfl, fun hne => absurd hcj hne⟩⟩
                          · ftactic =>
                              have hst : subs_d = true := by assumption
                              have hcj : cand_j = 0xFFFFFFFF#32 := hsc hst
                              have hne_c : (dl ^^^ 1#32) ≠ 0xFFFFFFFF#32 :=
                                fwd_bv32_ne_sent_of_lt (by omega)
                              have hnz_dln : (lm[(dl ^^^ 1#32).toNat]'(by omega)).setWidth 32 ≠
                                  0#32 := by assumption
                              have hmem_dln := sl_lm_nz_mem hlm_iff hdln_lt (by omega) hnz_dln
                              have hlm_dln := sl_lm_nz_getD (by omega) hnz_dln
                              exact ⟨rfl, fun hf => False.elim (Bool.noConfusion hf),
                                sl_j_cand (hc_none hcj) hdl_eq' hmem_dln hlm_dln hdl_memD'
                                  hne_c hj_lt⟩
                          · ftactic =>
                              exact ⟨fun hf => False.elim (Bool.noConfusion hf),
                                fun _ => ⟨rfl, fun hne => absurd rfl hne⟩⟩
                          · ftactic =>
                              have hnz_v : (vals[dl.toNat]'(by omega)).signExtend 32 ≠ 0#32 := by
                                assumption
                              have hff := sl_vals_ff hvs hdl_lt' (by omega) hnp hnz_v
                              exact ⟨rfl, hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq'
                                (Or.inr hff) hj_lt⟩
                  · ftactic =>
                      have hnz_lm : (lm[dl.toNat]'(by omega)).setWidth 32 ≠ 0#32 := by assumption
                      have hmem := sl_lm_nz_mem hlm_iff hdl_lt' (by omega) hnz_lm
                      exact ⟨rfl, hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq' (Or.inl hmem)
                        hj_lt⟩
      · ftactic =>
          have hj_ge : ¬ j.toNat < dsz.toNat := by assumption
          have hj_eq : j = dsz := BitVec.eq_of_toNat_eq (by omega)
          exact ⟨fun hf => False.elim (Bool.noConfusion hf),
            fun _ => ⟨rfl, fun hne =>
              let ⟨hmC, hlmC, hnD, hall⟩ := hc_some hne
              ⟨hj_eq, hmC, hlmC, hnD, fun t ht => hall t (by omega)⟩⟩⟩

/-- Combined inner `j`-scan + post-scan `wstk` push & `subs_d`/`cand` check
(`Src/Forward.lean:348-380`). -/
private def slOccScanExpr {V : Ty → Type} {K : List Ty → Type}
    (hp par plm pvals pwstk : V i64) (steps1 p2 q : V i64) (res w0 cr chdr dsz : V i32)
    (Jbrk Jlp : K [i64, i64, i64, i32]) : Expr V K [i32] :=
  Expr.group (sig := [[.bool, i32, .bool, i32]]) (fun _ =>
    Blocks.cons (fun st =>
      let subs_b := st.1; let cand_b := st.2.1; let sat_b := st.2.2.1;
      Expr.jnz (Arg.var sat_b)
        (Expr.jump Jbrk (Arg.var steps1, Arg.var p2, Arg.var q, Arg.var res, ()))
        (Expr.let_ (Op.mk (.mul i64) (Arg.var q, Arg.imm 4, ())) (fun (oq, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var oq, ())) (fun (aq, ()) =>
        Expr.store (Arg.var w0) (Arg.var aq)
          (Expr.let_ (Op.mk (.add i64) (Arg.var q, Arg.imm 1, ())) (fun (qp1, ()) =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var qp1, Arg.imm 4, ())) (fun (oq1, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var oq1, ())) (fun (aq1, ()) =>
          Expr.store (Arg.var cr) (Arg.var aq1)
            (Expr.let_ (Op.mk (.add i64) (Arg.var q, Arg.imm 2, ())) (fun (q2, ()) =>
            Expr.jnz (Arg.var subs_b)
              (Expr.jump Jbrk (Arg.var steps1, Arg.var p2, Arg.var q2,
                Arg.imm 4294967294, ()))
              (Expr.group (sig := [[i32]]) (fun _ =>
                Blocks.cons (fun (r, ()) =>
                  Expr.jump Jlp (Arg.var steps1, Arg.var p2, Arg.var q2, Arg.var r, ()))
                  Blocks.nil)
                (fun Jr =>
                Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl)
                    (Arg.var cand_b, Arg.imm 4294967295, ())) (fun (bcff, ()) =>
                Expr.jnz (Arg.var bcff)
                  (Expr.jump Jr.fst (Arg.var cand_b, ()))
                  (Expr.jump Jr.fst (Arg.var res, ()))))))))))))))) Blocks.nil)
    (fun Bj => slInnerJExpr hp par plm pvals cr chdr dsz Bj.fst)

private theorem sl_occ_scan_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {hp steps p q off_s end_s : Val i64} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit res w0 cr dsz : Val i32} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hinv_p : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
      off_s.toNat end_s.toNat p.toNat q.toNat ag_p fl_p ar_p wstk_p)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
      off_s.toNat end_s.toNat (p.toNat + 2) q.toNat ag_p fl_p ar_p wstk_p)
    (hinv_push : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
      off_s.toNat end_s.toNat (p.toNat + 2) (q.toNat + 2) ag_p fl_p ar_p
      ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr))
    (hres_p : ScanResOk F_cur lm ar0 cref res)
    (hp2 : (p + 1 + 1).toNat = p.toNat + 2) (_hq1 : (q + 1).toNat = q.toNat + 1)
    (hq2 : (q + 2).toNat = q.toNat + 2) (hq1_ws : q.toNat + 1 < wstk_p.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar_p cr.toNat = false)
    (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length)
    (hmp : (Eq ((slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_p ⋆
      F hp (slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz) ⋆ R) mp)
    (hBrk : ∀ xs m',
      (match xs with
        | (_, p_b, q_b, res_b, ()) => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
          ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
            off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
          ScanResOk F_cur lm ar0 cref res_b ∧
          (Eq ((slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz).At hp) ⋆
            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
            array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_b ⋆
            F hp (slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz) ⋆ R) m') → Jbrk xs m')
    (hLoop : ∀ xs m',
      (match xs with | (_, p', _, _, ()) => end_s.toNat - p'.toNat) < end_s.toNat - p.toNat →
      (match xs with
        | (_, p', q', r', ()) => ∃ ag' ni' nr' fl' ar' wstk',
          ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
            off_s.toNat end_s.toNat p'.toNat q'.toNat ag' fl' ar' wstk' ∧
          ScanResOk F_cur lm ar0 cref r' ∧
          (Eq ((slHdr (slH h ni' nr') ag' h.wusable h.ant_sz).At hp) ⋆
            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
            array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk' ⋆
            F hp (slHdr (slH h ni' nr') ag' h.wusable h.ant_sz) ⋆ R) m') → Jlp xs m') :
    wp Γ Q X (slOccScanExpr hp h.arena h.lit_mark h.values h.watch_stk (steps + 1) (p + 1 + 1) q
      res w0 cr (ar_p[cr.toNat]'hcr_ar) dsz Jbrk Jlp) mp := by
  have hp2_le : p.toNat + 2 ≤ end_s.toNat := hinv_skip.2.2.2.2.2.2.2.2.2.2.2.1
  unfold slOccScanExpr
  refine wp_join_group (ts := [.bool, i32, .bool, i32])
    (fun (sb, cb, satb, jb, ()) ms =>
      SlJPost F hp h F_cur vals lm ar0 wvec0 wstk0 wstk_p ar_p cref scan_lit cr dsz
        off_s.toNat end_s.toNat p.toNat q.toNat R mp sb cb satb jb ms) ?_ ?_
  · rintro _ ⟨subs_b, cand_b, sat_b, j_b, ⟨⟩⟩ ms ⟨hsat, hnsat⟩
    rw [Blocks.get_here]; dsimp only
    cases sat_b
    · obtain ⟨rfl, hcand⟩ := hnsat rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine (fun {ws1 ws2} (h1 : ws1 = wstk_p.set q.toNat w0)
                (h2 : ws2 = ws1.set (q.toNat + 1) cr) => ?_) (by assumption) (by assumption)
            subst h1 h2
            refine ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, by rw [hp2, hq2]; exact hinv_push,
              Or.inr (Or.inl rfl), ?_⟩
            framecalc
        · ftactic =>
            refine (fun {ws1 ws2} (h1 : ws1 = wstk_p.set q.toNat w0)
                (h2 : ws2 = ws1.set (q.toNat + 1) cr) => ?_) (by assumption) (by assumption)
            subst h1 h2
            refine wp_join_group (ts := [i32])
              (fun (r, ()) mJ => ScanResOk F_cur lm ar0 cref r ∧
                (Eq ((slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz).At hp) ⋆
                  array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
                  array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
                  array (t := i32) h.watch_vec wvec0 ⋆
                  array (t := i32) h.watch_stk ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr) ⋆
                  F hp (slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz) ⋆ R) mJ) ?_ ?_
            · rintro _ ⟨r, ⟨⟩⟩ mJ ⟨hr, hmJ⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change end_s.toNat - (p + 1 + 1).toNat < end_s.toNat - p.toNat; omega
                · ftactic =>
                    exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
                      by rw [hp2, hq2]; exact hinv_push, hr, hmJ⟩
            · intro _ hJr
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hne_c : cand_b ≠ 0xFFFFFFFF#32 := by assumption
                    obtain ⟨hjd, hmemC, hlmC, hnegD, hallD⟩ := hcand hne_c
                    have hss := sl_occ_subsumed hvs hinv_p.2.1 hinv_p.2.2.1 hinv_p.2.2.2.2.1
                      hinv_p.2.2.2.2.2.2.2.2.1 href0 hinv_p.2.2.2.2.2.2.1 hcr_dsz hcr_mem
                      hng_cr hdsz_eq hnegD hallD
                    exact ⟨Or.inr (Or.inr ⟨hmemC, hlmC, hss⟩), by framecalc⟩
                · ftactic => exact ⟨hres_p, by framecalc⟩
    · obtain ⟨ag', ni', nr', fl', ar', hinv_g, hmg⟩ := hsat rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨ag', ni', nr', fl', ar', wstk_p, by rw [hp2]; exact hinv_g, hres_p, hmg⟩
  · intro _ hBj
    exact sl_inner_j_wp hF hMarkRem hDec hvs href0 hlm_iff hinv_skip hcr_mem hng_cr hne_cref hcr_ar
      hdsz_eq hcr_dsz hmp hBj

/-- Binary-watch check group (`Src/Forward.lean:329-334`). -/
private def slBinGroupExpr {V : Ty → Type} {K : List Ty → Type}
    (plm : V i64) (steps p1 q1 : V i64) (w0 scan_lit res : V i32) (check_bins : V .bool)
    (Jbrk Jlp : K [i64, i64, i64, i32]) : Expr V K [i32] :=
  Expr.group (sig := [[i32]]) (fun _ =>
    Blocks.cons (fun (r, ()) =>
      Expr.jump Jlp (Arg.var steps, Arg.var p1, Arg.var q1, Arg.var r, ())) Blocks.nil)
    (fun Js =>
    Expr.jnz (Arg.var check_bins)
      (Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 2147483647, ())) (fun (ot, ()) =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64, ()) =>
      Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64, ())) (fun (lma, ()) =>
      Expr.load i8 (Arg.var lma) (fun lmv =>
      Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
      Expr.let_ (Op.mk (.zext 8 32) (Arg.var lmv, ())) (fun (lm32, ()) =>
      Expr.let_ (Op.mk (.zext 8 32) (Arg.var z8, ())) (fun (z32, ()) =>
      Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var lm32, Arg.var z32, ())) (fun (bne, ()) =>
      Expr.jnz (Arg.var bne)
        (Expr.jump Jbrk (Arg.var steps, Arg.var p1, Arg.var q1, Arg.imm 4294967294, ()))
        (Expr.let_ (Op.mk (.xor i32) (Arg.var ot, Arg.imm 1, ())) (fun (otx, ()) =>
        Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var otx, Arg.var scan_lit, ()))
          (fun (bn, ()) =>
        Expr.jnz (Arg.var bn)
          (Expr.let_ (Op.mk (.xor i32) (Arg.var ot, Arg.imm 1, ())) (fun (otx2, ()) =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var otx2, ())) (fun (otx64, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var otx64, ())) (fun (lna, ()) =>
          Expr.load i8 (Arg.var lna) (fun lnv =>
          Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (nz8, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var lnv, ())) (fun (ln32, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var nz8, ())) (fun (nz32, ()) =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var ln32, Arg.var nz32, ()))
            (fun (bnz, ()) =>
          Expr.jnz (Arg.var bnz)
            (Expr.let_ (Op.mk (.xor i32) (Arg.var ot, Arg.imm 1, ())) (fun (otx3, ()) =>
            Expr.jump Jbrk (Arg.var steps, Arg.var p1, Arg.var q1, Arg.var otx3, ())))
            (Expr.jump Js.fst (Arg.var res, ())))))))))))
          (Expr.jump Js.fst (Arg.var res, ()))))))))))))))
      (Expr.jump Js.fst (Arg.var res, ())))

private theorem sl_bin_group_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    {hp steps p q off_s end_s : Val i64} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit res w0 : Val i32} {check_bins : Bool} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hcb_mem : check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar0 cref.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hent_C : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar0 cref.toNat)))
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [scan_lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hinv_bin : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
      off_s.toNat end_s.toNat (p.toNat + 1) (q.toNat + 1) ag_p fl_p ar_p
      (wstk_p.set q.toNat w0))
    (hres_p : ScanResOk F_cur lm ar0 cref res)
    (hp_lt : p.toNat < end_s.toNat)
    (hp1 : (p + 1).toNat = p.toNat + 1) (hq1 : (q + 1).toNat = q.toNat + 1)
    (hmp : (Eq ((slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk (wstk_p.set q.toNat w0) ⋆
      F hp (slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz) ⋆ R) mp)
    (hBrk : ∀ xs m',
      (match xs with
        | (_, p_b, q_b, res_b, ()) => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
          ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
            off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
          ScanResOk F_cur lm ar0 cref res_b ∧
          (Eq ((slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz).At hp) ⋆
            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
            array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_b ⋆
            F hp (slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz) ⋆ R) m') → Jbrk xs m')
    (hLoop : ∀ xs m',
      (match xs with | (_, p', _, _, ()) => end_s.toNat - p'.toNat) < end_s.toNat - p.toNat →
      (match xs with
        | (_, p', q', r', ()) => ∃ ag' ni' nr' fl' ar' wstk',
          ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
            off_s.toNat end_s.toNat p'.toNat q'.toNat ag' fl' ar' wstk' ∧
          ScanResOk F_cur lm ar0 cref r' ∧
          (Eq ((slHdr (slH h ni' nr') ag' h.wusable h.ant_sz).At hp) ⋆
            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
            array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk' ⋆
            F hp (slHdr (slH h ni' nr') ag' h.wusable h.ant_sz) ⋆ R) m') → Jlp xs m') :
    wp Γ Q X (slBinGroupExpr h.lit_mark steps (p + 1) (q + 1) w0 scan_lit res check_bins
      Jbrk Jlp) mp := by
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_lt' : ot.toNat < 2 * h.cur_vars.toNat := hot_lt
  have hotn_lt : (ot ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
    change ot.toNat ^^^ 1 < 2 * h.cur_vars.toNat
    have hdiv : (ot.toNat ^^^ 1) / 2 = ot.toNat / 2 := litVar_litNeg ot.toNat
    omega
  unfold slBinGroupExpr
  refine wp_join_group (ts := [i32])
    (fun (res_n, ()) mJ => ScanResOk F_cur lm ar0 cref res_n ∧ mJ = mp) ?_ ?_
  · rintro _ ⟨res_n, ⟨⟩⟩ mJ ⟨hres_n, rfl⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => change end_s.toNat - (p + 1).toNat < end_s.toNat - p.toNat; omega
      · ftactic =>
          exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p.set q.toNat w0,
            by rw [hp1, hq1]; exact hinv_bin, hres_n, hmp⟩
  · intro _ hJb
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p.set q.toNat w0,
            by rw [hp1, hq1]; exact hinv_bin, Or.inr (Or.inl rfl), hmp⟩
      · ftactic =>
          have hcb_t : check_bins = true := by assumption
          have hne_sl : (ot ^^^ 1#32).toNat ≠ scan_lit.toNat := by
            have hne : ot ^^^ 1#32 ≠ scan_lit := by assumption
            exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
          have hnz : (lm[(ot ^^^ 1#32).toNat]'(by omega)).setWidth 32 ≠ 0#32 := by assumption
          have hmem := sl_lm_nz_mem hlm_iff hotn_lt (by omega) hnz
          have hlm_otn := sl_lm_nz_getD (by omega) hnz
          have hss := fwd_scan_bin_strengthen hent_C hent_bin (hcb_mem hcb_t) hne_sl
          exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p.set q.toNat w0,
            by rw [hp1, hq1]; exact hinv_bin, Or.inr (Or.inr ⟨hmem, hlm_otn, hss⟩), hmp⟩
      · ftactic => exact ⟨hres_p, rfl⟩
      · ftactic => exact ⟨hres_p, rfl⟩
      · ftactic => exact ⟨hres_p, rfl⟩

/-- `F`-framed WP soundness proof for `kissat_forward_scan_literal`. -/
public theorem kissat_forward_scan_literal_wp_framed (Γ : Env) (F : FwdExtraFrame)
    (hF : FwdFrameOk F)
    (hCount : Γ.Has "kissat_count_watches" (countWatchesSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF)) :
    ∀ a m Q X, forwardScanLiteralSpecWith F a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, vals, lm, fl0, ar0, wvec0, wstk0, R, hok0, hvs, ha0, hdw0, hnd0, hsrch0, href0,
      hng0, hsz0, hscan_lt, hcb_mem, hlm_iff, hm0, hQ⟩
  have hmx := hok0.max_vars_lt; have harc := hok0.arena_cap_lt; have hwc := hok0.wcap_lt
  have hcv := hok0.cur_vars_le; have hal_le := hok0.arena_len_le; have hwl_le := hok0.wlen_le
  unfold dimacsBound at hmx harc hwc
  have hself : slHdr (slH h h.num_irred h.num_redundant)
      h.arena_garbage h.wusable h.ant_sz = h := by
    rw [slH_self, slHdr_self]
  have hself2 : ((((h.set_arena_garbage h.arena_garbage).set_wusable h.wusable).set_ant_sz
      h.ant_sz).set_num_irred h.num_irred).set_num_redundant h.num_redundant = h := by
    cases h; rfl
  have h2sl0 : 2 * scan_lit.toNat < wvec0.length := by rw [hok0.wvec_len]; omega
  have h2sl1 : 2 * scan_lit.toNat + 1 < wvec0.length := by rw [hok0.wvec_len]; omega
  have hbd_sl := hdw0.layout.bounds scan_lit.toNat hscan_lt
  have hret_same : Q (0xFFFFFFFF#32, ()) m0 :=
    hQ 0xFFFFFFFF#32 h.arena_garbage h.wusable h.ant_sz h.num_irred h.num_redundant
      fl0 ar0 wvec0 wstk0 m0
      (by rw [hself2]; exact hok0) ha0 hdw0 hnd0 rfl hsrch0 rfl hng0 rfl rfl (Or.inl rfl)
      (by rw [hself2]; exact hm0)
  unfold Func.wp kissat_forward_scan_literal_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_same
    · ftactic =>
        refine wp_call_of_spec _ _ (hCount (hp, scan_lit, ()) m0 _ X ?_)
        refine ⟨h, wvec0, wstk0,
          array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl0 ⋆ array (t := i32) h.arena ar0 ⋆ R,
          ⟨by rw [hok0.wvec_len]; omega, by rw [hok0.wstk_len]; omega, h2sl1,
            by rw [hok0.wstk_len]; omega⟩,
          by framecalc, fun _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hret_same
          · ftactic => exact hret_same
          · ftactic =>
              let off_s := (wvec0[2 * scan_lit.toNat]'h2sl0).setWidth 64
              let sz_s := (wvec0[2 * scan_lit.toNat + 1]'h2sl1).setWidth 64
              let end_s := off_s + sz_s
              have hoff_eq : off_s.toNat = watchOff wvec0 scan_lit.toNat := by
                dsimp only [off_s]; unfold watchOff
                rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2sl0, Option.getD_some]
              have hsz_eq : sz_s.toNat = watchSize wvec0 scan_lit.toNat := by
                dsimp only [sz_s]; unfold watchSize
                rw [Common.bv32_setWidth64_toNat, List.getElem?_eq_getElem h2sl1, Option.getD_some]
              have hend_eq : end_s.toNat = off_s.toNat + sz_s.toNat := by
                dsimp only [end_s]; bv_omega
              have hend_le : end_s.toNat ≤ h.wcap.toNat := by omega
              have hsz_sub : end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat := by omega
              have hent_C := ha0.entails cref.toNat href0 hng0
              refine wp_join_group (ts := [i64, i64, i64, i32])
                (fun (steps_b, p_b, q_b, res_b, ()) mb => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
                  ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
                    off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
                  ScanResOk F_cur lm ar0 cref res_b ∧
                  (Eq ((slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz).At hp) ⋆
                    array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
                    array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
                    array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_b ⋆
                    F hp (slHdr (slH h ni_b nr_b) ag_b h.wusable h.ant_sz) ⋆ R) mb) ?_ ?_
              · rintro _ ⟨steps_b, p_b, q_b, res_b, ⟨⟩⟩ mb
                  ⟨ag_b, ni_b, nr_b, fl_b, ar_b, wstk_b, hinv_b, hres_b, hmb⟩
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := [i64, i64])
                  (fun _ mf => ∃ wu' wvec' wstk',
                    ScanPostOk (slH h ni_b nr_b) F_cur vals lm ar0 cref ag_b wu' fl_b ar_b
                      wvec' wstk' ∧
                    (Eq ((slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz).At hp) ⋆
                      array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
                      array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
                      array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
                      F hp (slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz) ⋆ R) mf) ?_ ?_
                · rintro _ ⟨_, _, ⟨⟩⟩ mf ⟨wu', wvec', wstk', hpost, hmf⟩
                  rw [Blocks.get_here]
                  have hF_eq : F hp (slHdr (slH h ni_b nr_b) ag_b wu' (h.ant_sz + steps_b)) =
                      F hp (slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz) :=
                    (hF hp h _ (slH_frame h ag_b wu' _ _ _)).symm.trans
                      (hF hp h _ (slH_frame h ag_b wu' h.ant_sz _ _))
                  have hfin_eq :
                      ((((h.set_arena_garbage ag_b).set_wusable wu').set_ant_sz
                        (h.ant_sz + steps_b)).set_num_irred ni_b).set_num_redundant nr_b =
                      slHdr (slH h ni_b nr_b) ag_b wu' (h.ant_sz + steps_b) := by
                    unfold slH; cases h; rfl
                  have hasz_hdr := slHdr_set_asz (slH h ni_b nr_b) ag_b wu' h.ant_sz
                    (h.ant_sz + steps_b)
                  unfold slH at hmf
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hQ res_b ag_b wu' (h.ant_sz + steps_b) ni_b nr_b
                        fl_b ar_b wvec' wstk' _
                        (by rw [hfin_eq]; exact sl_ok_of_hdr hpost.1)
                        hpost.2.1 hpost.2.2.1 hpost.2.2.2.1 hpost.2.2.2.2.2.1 hpost.2.2.2.2.1
                        hpost.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.2.1
                        hpost.2.2.2.2.2.2.2.2.2 hres_b ?_
                      rw [hfin_eq, hF_eq, ← hasz_hdr]
                      unfold slH at hF_eq hasz_hdr ⊢
                      framecalc
                · intro _ hJf
                  exact sl_compact_wp (h := slH h ni_b nr_b) hF
                    (by simpa only [slH_cur_vars, slH_arena_len, slH_wlen] using hdw0)
                    hinv_b hscan_lt hoff_eq hsz_sub hend_le hmb
                    (fun p_f q_f wu' wvec' wstk' mf hpost hmf =>
                      hJf (p_f, q_f, ()) mf ⟨wu', wvec', wstk', hpost, hmf⟩)
              · intro _ hBrk
                refine wp_loop_inv (ts := [i64, i64, i64, i32])
                  (fun (_, p, q, res, ()) mp => ∃ ag_p ni_p nr_p fl_p ar_p wstk_p,
                    ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 cref scan_lit
                      off_s.toNat end_s.toNat p.toNat q.toNat ag_p fl_p ar_p wstk_p ∧
                    ScanResOk F_cur lm ar0 cref res ∧
                    (Eq ((slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz).At hp) ⋆
                      array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
                      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
                      array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk_p ⋆
                      F hp (slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz) ⋆ R) mp)
                  (fun (_, p, _, _, ()) _ => end_s.toNat - p.toNat) ?_ ?_
                · intro _ hLoop
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨h.arena_garbage, h.num_irred, h.num_redundant, fl0, ar0, wstk0, ?_,
                        Or.inl rfl, hself ▸ hm0⟩
                      refine ⟨hself ▸ hok0, ha0, hnd0, hsrch0, rfl, rfl, hng0,
                        rfl, rfl, Nat.le_refl _, Nat.le_refl _,
                        by dsimp only [off_s, end_s] at hend_eq ⊢; omega,
                        fun _ _ => rfl, fun _ _ _ => rfl,
                        by rw [Nat.sub_self]; exact .empty, ?_⟩
                      rw [hsz_sub, hoff_eq]; exact hdw0.slices scan_lit.toNat hscan_lt
                · rintro _ ⟨steps, p, q, res, ⟨⟩⟩ mp
                    ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hinv_p, hres_p, hmp⟩ hLoop
                  rw [Blocks.get_here]; dsimp only
                  have hok_p := sl_ok_to_base hinv_p.1
                  have hq_ge := hinv_p.2.2.2.2.2.2.2.2.2.1
                  have hq_le := hinv_p.2.2.2.2.2.2.2.2.2.2.1
                  have hp_le := hinv_p.2.2.2.2.2.2.2.2.2.2.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hws_p : wstk_p.length = h.wcap.toNat := by simpa using hok_p.wstk_len
                        have har_p : ar_p.length = h.arena_cap.toNat := by simpa using hok_p.ar_len
                        have hp_lt : p.toNat < end_s.toNat := by assumption
                        have hp_ws : p.toNat < wstk_p.length := by rw [hws_p]; omega
                        have hp1 : (p + 1).toNat = p.toNat + 1 := by
                          rw [BitVec.toNat_add]; simp; omega
                        have hq1 : (q + 1).toNat = q.toNat + 1 := by
                          rw [BitVec.toNat_add]; simp; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hflag : (wstk_p[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 := by
                                assumption
                              obtain ⟨hq_ws, _, hot_lt, hent_bin, hinv_bin⟩ :=
                                sl_push_bin hinv_p hp_lt hp_ws hflag
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine (fun {ws1} (hws1 : ws1 =
                                      wstk_p.set q.toNat (wstk_p[p.toNat]'hp_ws)) => ?_)
                                    (by assumption)
                                  subst hws1
                                  refine sl_bin_group_wp hcv hok0.lm_len hcb_mem hlm_iff hent_C
                                    hot_lt hent_bin hinv_bin hres_p hp_lt hp1 hq1 ?_ hBrk hLoop
                                  framecalc
                          · ftactic =>
                              exfalso
                              have hflag : (wstk_p[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by
                                assumption
                              obtain ⟨hp1_lt, _⟩ := sl_occ_info hinv_p hp_lt hp_ws hflag
                              have hge : end_s.toNat ≤ (p + 1).toNat := by assumption
                              omega
                          · ftactic =>
                              have hflag : (wstk_p[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by
                                assumption
                              obtain ⟨hp1_lt, hocc_fn⟩ := sl_occ_info hinv_p hp_lt hp_ws hflag
                              have hp1_ws : p.toNat + 1 < wstk_p.length := by
                                rw [hws_p]; omega
                              let w0 := wstk_p[p.toNat]'hp_ws
                              let cr := wstk_p[p.toNat + 1]'hp1_ws
                              obtain ⟨hcr_lt, hcr_mem, hinv_skip, hq1_ws, hinv_push⟩ :=
                                hocc_fn hp1_ws
                              have hp2 : (p + 1 + 1).toNat = p.toNat + 2 := by
                                rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
                              have hq2 : (q + 2).toNat = q.toNat + 2 := by
                                rw [BitVec.toNat_add]; simp; omega
                              have hwf_cr := hinv_p.2.1.refs_wf cr.toNat hcr_mem
                              simp only [slH_arena_len] at hwf_cr
                              have hcr_ar : cr.toNat < ar_p.length := by
                                rw [har_p]; omega
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    change end_s.toNat - (p + 1 + 1).toNat < end_s.toNat - p.toNat
                                    omega
                                · ftactic =>
                                    exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p,
                                      by rw [hp2]; exact hinv_skip, hres_p, hmp⟩
                                · ftactic =>
                                    have hc_ng : (ar_p[cr.toNat]'hcr_ar &&& 0x00080000#32) =
                                        0#32 := by assumption
                                    have hng_cr := sl_ng_of_and hcr_ar hc_ng
                                    refine wp_join_group (ts := []) (fun () mJ => mJ = mp) ?_ ?_
                                    · rintro _ ⟨⟩ mJ rfl
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            change end_s.toNat - (p + 1 + 1).toNat <
                                              end_s.toNat - p.toNat; omega
                                        · ftactic =>
                                            refine (fun {ws1 ws2}
                                                (h1 : ws1 = wstk_p.set q.toNat w0)
                                                (h2 : ws2 = ws1.set (q.toNat + 1) cr) => ?_)
                                              (by assumption) (by assumption)
                                            subst h1 h2
                                            exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
                                              by rw [hp2, hq2]; exact hinv_push, hres_p,
                                              by framecalc⟩
                                    · intro _ hJkeep
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                        · ftactic =>
                                            have hne_cref : cr.toNat ≠ cref.toNat := by
                                              have hne : cr ≠ cref := by assumption
                                              exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
                                            have hcr2_ar : cr.toNat + 2 < ar_p.length := by
                                              rw [har_p]; omega
                                            let dsz := ar_p[cr.toNat + 2]'hcr2_ar
                                            have hdsz_eq : dsz.toNat =
                                                arenaClauseSize ar_p cr.toNat := by
                                              dsimp only [dsz]; unfold arenaClauseSize
                                              rw [List.getElem?_eq_getElem hcr2_ar,
                                                Option.getD_some]
                                            have hcr_dsz : cr.toNat + 3 + dsz.toNat ≤
                                                ar_p.length := by
                                              rw [har_p, hdsz_eq]; omega
                                            exact sl_occ_scan_wp hF hMarkRem hDec (steps := steps)
                                              hvs href0 hlm_iff hinv_p hinv_skip hinv_push hres_p
                                              hp2 hq1 hq2 hq1_ws hcr_mem hng_cr hne_cref hcr_ar
                                              hdsz_eq hcr_dsz hmp hBrk hLoop
                    · ftactic => exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hinv_p, hres_p, hmp⟩

/-- Canonical `Spec.Forward.forwardScanLiteralSpec` WP soundness proof for
`kissat_forward_scan_literal`. -/
public theorem kissat_forward_scan_literal_wp (Γ : Env)
    (hCount : Γ.Has "kissat_count_watches" countWatchesSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardScanLiteralSpec a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vals, lm, fl, ar, wvec, wstk, R, hok, hvs, ha, hdw, hnd, hsrch, href, hng, hsz,
      hsl, hcb, hlm, hm, hQ⟩
  exact kissat_forward_scan_literal_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (countWatchesSpecWith_emp_of_spec hCount)
    (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec)
    (hp, cref, sz, scan_lit, check_bins, ()) m Q X
    ⟨h, F_cur, vals, lm, fl, ar, wvec, wstk, R, hok, hvs, ha, hdw, hnd, hsrch, href, hng, hsz,
      hsl, hcb, hlm, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' m' hok' ha' hdw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr hm' =>
        hQ r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' m' hok' ha' hdw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
