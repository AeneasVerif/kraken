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
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_scan_literal`
(`Proofs.Forward.kissat_forward_scan_literal`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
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

/-! ## 1. Pure Helpers -/

private theorem sl_perm4_u {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by framecalc using h
private theorem sl_perm6_2 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F)) m := by framecalc using h
private theorem sl_perm6_5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F)) m := by framecalc using h
private theorem sl_perm6_5_un {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m := by framecalc using h
private theorem sl_perm6_j {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ B ⋆ D ⋆ (C ⋆ E ⋆ F)) m := by framecalc using h
private theorem sl_perm_bin {Ws Ar V L Fl HdrBox : Mem 64 → Prop} {m : Mem 64}
    (h : (Ws ⋆ (Ar ⋆ (V ⋆ L ⋆ Fl ⋆ HdrBox))) m) :
    (L ⋆ (V ⋆ Fl ⋆ Ar ⋆ Ws ⋆ HdrBox)) m := by framecalc using h
private theorem sl_perm_ob_in {Ws Ar Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (Ws ⋆ (Ar ⋆ Rest)) m) : (Ar ⋆ Ws ⋆ Rest) m := by framecalc using h
private theorem sl_perm_ob_out {Ar Ws Rest : Mem 64 → Prop} {m : Mem 64}
    (h : (Ar ⋆ Ws ⋆ Rest) m) : (Ws ⋆ (Ar ⋆ Rest)) m := by framecalc using h
private theorem sl_perm_ob_full {Ar Ws V L Fl HdrBox : Mem 64 → Prop} {m : Mem 64}
    (h : (Ar ⋆ Ws ⋆ (V ⋆ L ⋆ Fl ⋆ HdrBox)) m) :
    (V ⋆ L ⋆ Fl ⋆ Ar ⋆ Ws ⋆ HdrBox) m := by framecalc using h
private theorem sl_perm_full_outer {V L Fl Ar Ws HdrBox : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ L ⋆ Fl ⋆ Ar ⋆ Ws ⋆ HdrBox) m) :
    (Ws ⋆ (Ar ⋆ (V ⋆ L ⋆ Fl ⋆ HdrBox))) m := by framecalc using h
private theorem sl_perm_mark {V L Fl Ar Ws Hdr Wv Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ L ⋆ Fl ⋆ Ar ⋆ Ws ⋆ (Hdr ⋆ Wv ⋆ Fh ⋆ R)) m) :
    (Hdr ⋆ Ar ⋆ V ⋆ Fl ⋆ Fh ⋆ (L ⋆ Wv ⋆ Ws ⋆ R)) m := by framecalc using h
private theorem sl_perm_dec {Hdr Ar V Fl Fh L Wv Ws R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Ar ⋆ V ⋆ Fl ⋆ Fh ⋆ (L ⋆ Wv ⋆ Ws ⋆ R)) m) :
    (Hdr ⋆ Fh ⋆ (L ⋆ Wv ⋆ Ws ⋆ V ⋆ Fl ⋆ Ar ⋆ R)) m := by framecalc using h
private theorem sl_perm_ret1 {Hdr Fh L Wv Ws V Fl Ar R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Fh ⋆ (L ⋆ Wv ⋆ Ws ⋆ V ⋆ Fl ⋆ Ar ⋆ R)) m) :
    (Hdr ⋆ Ar ⋆ (L ⋆ Wv ⋆ Ws ⋆ V ⋆ Fl ⋆ Fh ⋆ R)) m := by framecalc using h
private theorem sl_perm_ret2 {Hdr Ar L Wv Ws V Fl Fh R : Mem 64 → Prop} {m : Mem 64}
    (h : (Hdr ⋆ Ar ⋆ (L ⋆ Wv ⋆ Ws ⋆ V ⋆ Fl ⋆ Fh ⋆ R)) m) :
    (V ⋆ L ⋆ Fl ⋆ Ar ⋆ Ws ⋆ (Hdr ⋆ Wv ⋆ Fh ⋆ R)) m := by framecalc using h
private theorem sl_perm10_to_outer {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    (P6 ⋆ (P4 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ (P0 ⋆ P5 ⋆ P8 ⋆ (P7 ⋆ P9))))) m := by framecalc using h
private theorem sl_perm10_compact {Ar Ws V L Fl Hdr Wv Fh Occ R : Mem 64 → Prop} {m : Mem 64}
    (h : (Ws ⋆ (Ar ⋆ (V ⋆ L ⋆ Fl ⋆ (Hdr ⋆ Wv ⋆ Fh ⋆ (Occ ⋆ R))))) m) :
    (Hdr ⋆ V ⋆ L ⋆ Fl ⋆ Ar ⋆ Wv ⋆ Ws ⋆ Occ ⋆ Fh ⋆ R) m := by framecalc using h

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
@[simp] private theorem slH_work_stk2 (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).work_stk2 = h.work_stk2 := rfl
@[simp] private theorem slH_dense_mode (h : FullHdr) (ni nr : BitVec 64) :
    (slH h ni nr).dense_mode = h.dense_mode := rfl

private theorem sl_with_flags {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl fl' ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hfl' : fl'.length = h.max_vars.toNat) :
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl' ar wstk := by
  obtain ⟨hok, rest⟩ := hinv
  exact ⟨{ hok with fl_len := hfl' }, rest⟩

private theorem slH_self (h : FullHdr) : slH h h.num_irred h.num_redundant = h := rfl

private theorem slH_frame (h : FullHdr) (ag wu asz ni nr : BitVec 64) :
    DenseHdrFrame h (slHdr (slH h ni nr) ag wu asz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sl_ok_slH {h : FullHdr} {ag wu asz ni0 nr0 ni1 nr1 : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    (hok : ScanLitOk (slHdr (slH h ni0 nr0) ag wu asz) vals lm fl ar wvec wstk occ) :
    ScanLitOk (slHdr (slH h ni1 nr1) ag wu asz) vals lm fl ar wvec wstk occ :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt,
    wcap_lt := hok.wcap_lt, cur_vars_le := hok.cur_vars_le,
    arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le,
    vals_len := hok.vals_len, lm_len := hok.lm_len,
    fl_len := hok.fl_len, ar_len := hok.ar_len,
    wvec_len := hok.wvec_len, wstk_len := hok.wstk_len,
    occ_len := hok.occ_len, dense_nz := hok.dense_nz }

private theorem slHdr_decClauseCount (h : FullHdr) (ag wu asz ni nr : BitVec 64)
    (chdr : BitVec 32) :
    let hc := decClauseCountHdr (slHdr (slH h ni nr) ag wu asz) chdr
    hc = slHdr (slH h hc.num_irred hc.num_redundant) ag wu asz := by
  dsimp only; unfold decClauseCountHdr
  split <;> (try split) <;> (try split) <;> rfl

private theorem slHdr_dec_set_ag (h : FullHdr) (ag wu asz ni nr ag_g : BitVec 64)
    (chdr : BitVec 32) :
    let hc := decClauseCountHdr (slHdr (slH h ni nr) ag wu asz) chdr
    hc.set_arena_garbage ag_g = slHdr (slH h hc.num_irred hc.num_redundant) ag_g wu asz := by
  dsimp only; unfold decClauseCountHdr
  split <;> (try split) <;> (try split) <;> rfl

private def SlHdrBox (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (ag wu asz ni nr : BitVec 64) (wvec : List (BitVec 32)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq ((slHdr (slH h ni nr) ag wu asz).At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    F hp (slHdr (slH h ni nr) ag wu asz) ⋆ R

private def SlJPost (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
    (ar0 wvec0 wstk0 occ0 wstk_p ar : List (BitVec 32)) (cref scan_lit cr dsz : BitVec 32)
    (off_s end_s p q : Nat) (R : Mem 64 → Prop) (mp : Mem 64)
    (_subs_b : Bool) (cand_b : BitVec 32) (sat_cr_b : Bool) (j_b : BitVec 32)
    (ms : Mem 64) : Prop :=
  (sat_cr_b = true → ∃ ag' ni' nr' fl' ar',
    ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit off_s end_s
      (p + 2) q ag' fl' ar' wstk_p ∧
    (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.watch_stk wstk_p ⋆
      SlHdrBox F hp h ag' h.wusable h.ant_sz ni' nr' wvec0 R) ms) ∧
  (sat_cr_b = false → ms = mp ∧
    (cand_b ≠ 0xFFFFFFFF#32 → j_b = dsz ∧
      cand_b.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
      lm[cand_b.toNat]?.getD 0#8 ≠ 0#8 ∧
      cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat ∧
      ∀ t < dsz.toNat,
        let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
        dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
        dl = cand_b.toNat ^^^ 1))

/-! ## 2. Satisfied-Clause Retirement & Inner `j < dsz` Literal-Scan Sub-Proofs -/

/-- Satisfied-clause retirement branch inside `slInnerJExpr` (`Src/Forward.lean:359-364`). -/
private noncomputable def slInnerSatRetireExpr {V : Ty → Type} {K : List Ty → Type}
    (hp par : V i64) (subs_d : V .bool) (cand_j j cr chdr dsz : V i32)
    (Bj : K [.bool, i32, .bool, i32]) : Expr V K [i32] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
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
          Arg.var j, ())))))))))))))))

private theorem sl_retire_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp par : BitVec 64} {hc : FullHdr} {ar_p : List (BitVec 32)}
    {subs_d : Bool} {cand_j j cr chdr dsz : BitVec 32}
    {R_ret : Mem 64 → Prop} {m2 : Mem 64} {Bj : Cont [.bool, i32, .bool, i32]}
    (hcr_ar : cr.toNat < ar_p.length) (harc' : ar_p.length < 2 * 2 ^ 28)
    (hm2 : (Eq (hc.At hp) ⋆ array (t := i32) par ar_p ⋆ R_ret) m2)
    (hDone : ∀ m',
      (Eq ((hc.set_arena_garbage (hc.arena_garbage + 3#64 + dsz.setWidth 64)).At hp) ⋆
        array (t := i32) par (ar_p.set cr.toNat (chdr ||| 0x00080000#32)) ⋆ R_ret) m' →
      Bj (subs_d, cand_j, true, j, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun (cr64g, ()) =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var cr64g, Arg.imm 4, ())) fun (ocg, ()) =>
      Expr.let_ (Op.mk (.add i64) (Arg.var par, Arg.var ocg, ())) fun (acg, ()) =>
      Expr.let_ (Op.mk (.or i32) (Arg.var chdr, Arg.imm 524288, ())) fun (ghdr, ()) =>
      Expr.store (Arg.var ghdr) (Arg.var acg)
        (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun (pag1, ()) =>
        Expr.load i64 (Arg.var pag1) fun ag0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var ag0, Arg.imm 3, ())) fun (ag3, ()) =>
        Expr.let_ (Op.mk (.zext 32 64) (Arg.var dsz, ())) fun (dsz64, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var ag3, Arg.var dsz64, ())) fun (ag1, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun (pag2, ()) =>
        Expr.store (Arg.var ag1) (Arg.var pag2)
          (Expr.jump Bj (Arg.var subs_d, Arg.var cand_j, Arg.imm true,
            Arg.var j, ())))) m2 := by
  have _ := hcr_ar; have _ := harc'
  sym =>
    fsteps_nogrp
    ftactic => framecalc

private theorem sl_inner_sat_retire_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {hp : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 occ0 fl_p ar_p wstk_p : List (BitVec 32)}
    {subs_d : Bool} {cand_j j cref scan_lit cr dsz : Val i32}
    {off_s end_s p q : Nat} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Bj : Cont [.bool, i32, .bool, i32]}
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s end_s (p + 2) q ag_p fl_p ar_p wstk_p)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hmp : (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_stk wstk_p ⋆
      SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R) mp)
    (hBj : ∀ r m',
      (match r with
        | (subs_b, cand_b, sat_cr_b, j_b, ()) =>
          SlJPost F hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref scan_lit cr dsz
            off_s end_s p q R mp subs_b cand_b sat_cr_b j_b m') → Bj r m') :
    wp Γ Q X (slInnerSatRetireExpr hp h.arena subs_d cand_j j cr (ar_p[cr.toNat]'hcr_ar) dsz Bj)
      mp := by
  have hok := sl_ok_to_base hinv_skip.1
  have hmx := hok.max_vars_lt; have harc := hok.arena_cap_lt
  have hcv := hok.cur_vars_le; have hal := hok.arena_len_le
  simp only [slH_max_vars, slH_arena_cap, slH_cur_vars, slH_arena_len] at hmx harc hcv hal
  have harc' := harc; unfold dimacsBound at harc'
  have hvals_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
  have har_len : ar_p.length = h.arena_cap.toNat := hok.ar_len
  have hfl_len : fl_p.length = h.max_vars.toNat := hok.fl_len
  have hwf_cr := hinv_skip.2.1.refs_wf cr.toNat hcr_mem
  simp only [slH_arena_len] at hwf_cr
  unfold SlHdrBox at hmp
  let h_s := slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz
  unfold slInnerSatRetireExpr
  refine wp_call_of_spec _ _ (hMarkRem (hp, cr, ()) mp _ X ?_)
  refine ⟨h_s, ar_p, vals, fl_p,
    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk_p ⋆ R,
    hmx, harc, hcv, hal, har_len, hvals_len, hfl_len, (by omega),
    fun _ => by
      have har2 : (ar_p[cr.toNat + 2]'(by omega)).toNat = dsz.toNat := by
        rw [hdsz_eq]; unfold arenaClauseSize
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hwf_bd : cr.toNat + 3 + dsz.toNat ≤ h.arena_len.toNat := by
        rw [← hdsz_eq] at hwf_cr
        exact Nat.le_trans hwf_cr.2.2.1 hwf_cr.2.2.2.1
      change cr.toNat + 3 + _ ≤ h.arena_len.toNat
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, har2]; exact hwf_bd,
    sl_perm_mark hmp, fun fl' m1 hfl'_len _ hm1 => ?_⟩
  have hfl' : fl'.length = h.max_vars.toNat := hfl'_len.trans hfl_len
  refine wp_call_of_spec _ _ (hDec (hp, ar_p[cr.toNat]'hcr_ar, ()) m1 _ X ?_)
  refine ⟨h_s,
    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk_p ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar_p ⋆ R,
    sl_perm_dec hm1, fun m2 hm2 => ?_⟩
  let hc := decClauseCountHdr h_s (ar_p[cr.toNat]'hcr_ar)
  let ar_g := ar_p.set cr.toNat ((ar_p[cr.toNat]'hcr_ar) ||| 0x00080000#32)
  let ag_g := ag_p + 3#64 + dsz.setWidth 64
  have har_g_eq : ar_g = ar_p.set cr.toNat (arenaHdr ar_p cr.toNat ||| 0x00080000#32) := by
    dsimp only [ar_g]; unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
  have hinv_g : ScanLoopInv (slH h hc.num_irred hc.num_redundant) F_cur vals lm
      ar0 wvec0 wstk0 occ0 cref scan_lit off_s end_s (p + 2) q ag_g fl' ar_g wstk_p := by
    have h1 := sl_mark_garb (h := slH h ni_p nr_p) (ag' := ag_g) hinv_skip href0 hcr_mem hne_cref
    rw [← har_g_eq] at h1
    have h2 := sl_with_flags h1 hfl'
    exact ⟨sl_ok_slH (sl_ok_of_hdr h2.1), h2.2⟩
  have hhc_eq : hc = slHdr (slH h hc.num_irred hc.num_redundant) ag_p h.wusable h.ant_sz :=
    slHdr_decClauseCount h ag_p h.wusable h.ant_sz ni_p nr_p (ar_p[cr.toNat]'hcr_ar)
  have hhc_ag : hc.arena_garbage = ag_p := by rw [hhc_eq]; rfl
  have hhc_set : hc.set_arena_garbage ag_g =
      slHdr (slH h hc.num_irred hc.num_redundant) ag_g h.wusable h.ant_sz :=
    slHdr_dec_set_ag h ag_p h.wusable h.ant_sz ni_p nr_p ag_g (ar_p[cr.toNat]'hcr_ar)
  have hF2 : F hp hc = F hp (slHdr (slH h hc.num_irred hc.num_redundant) ag_g h.wusable h.ant_sz) :=
    by
      rw [hhc_eq]
      exact (hF hp h _ (slH_frame h ag_p h.wusable h.ant_sz _ _)).symm.trans
        (hF hp h _ (slH_frame h ag_g h.wusable h.ant_sz _ _))
  change (Eq (hc.At hp) ⋆ F hp hc ⋆ _) m2 at hm2
  exact sl_retire_tail_wp
    (R_ret := array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk_p ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.flags fl' ⋆ F hp hc ⋆ R)
    hcr_ar (har_len ▸ harc') (sl_perm_ret1 hm2) fun m3 hm3 => by
      rw [hhc_ag] at hm3
      change (Eq ((hc.set_arena_garbage ag_g).At hp) ⋆ array (t := i32) h.arena ar_g ⋆ _) m3 at hm3
      rw [hhc_set, hF2] at hm3
      refine hBj (subs_d, cand_j, true, j, ()) m3
        ⟨fun _ => ⟨ag_g, hc.num_irred, hc.num_redundant, fl', ar_g, hinv_g, ?_⟩,
         fun hf => False.elim (Bool.noConfusion hf)⟩
      unfold SlHdrBox; exact sl_perm_ret2 hm3

private noncomputable def slInnerJUnmarkedExpr {V : Ty → Type} {K : List Ty → Type}
    (hp par plm pvals : V i64) (subs_d : V .bool) (cand_j j dl cr chdr dsz : V i32)
    (J75 : K [.bool, i32, .bool]) (Bj : K [.bool, i32, .bool, i32]) : Expr V K [i32] :=
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var dl, ())) fun (dl64b, ()) =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var dl64b, ())) fun (va, ()) =>
  Expr.load i8 (Arg.var va) fun dv =>
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun (vz8, ()) =>
  Expr.let_ (Op.mk (.sext 8 32) (Arg.var dv, ())) fun (dv32, ()) =>
  Expr.let_ (Op.mk (.sext 8 32) (Arg.var vz8, ())) fun (vz32, ()) =>
  Expr.let_ (Op.mk (.cmp .sgt i32 .bool rfl) (Arg.var dv32, Arg.var vz32, ())) fun (bgt, ()) =>
  Expr.jnz (Arg.var bgt)
    (slInnerSatRetireExpr hp par subs_d cand_j j cr chdr dsz Bj)
    (Expr.group (sig := [[.bool, i32]]) (fun _ =>
      Blocks.cons (fun st2 =>
        Expr.jump J75 (Arg.var st2.1, Arg.var st2.2.1, Arg.imm false, ()))
        Blocks.nil) fun Jdv =>
      Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun (vz8b, ()) =>
      Expr.let_ (Op.mk (.sext 8 32) (Arg.var dv, ())) fun (dv32b, ()) =>
      Expr.let_ (Op.mk (.sext 8 32) (Arg.var vz8b, ())) fun (vz32b, ()) =>
      Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var dv32b, Arg.var vz32b, ()))
        fun (bzeq, ()) =>
      Expr.jnz (Arg.var bzeq)
        (Expr.jnz (Arg.var subs_d)
          (Expr.let_ (Op.mk (.xor i32) (Arg.var dl, Arg.imm 1, ())) fun (dln, ()) =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var dln, ())) fun (dln64, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var dln64, ())) fun (lna, ()) =>
          Expr.load i8 (Arg.var lna) fun lnv =>
          Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun (nz8, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var lnv, ())) fun (ln32, ()) =>
          Expr.let_ (Op.mk (.zext 8 32) (Arg.var nz8, ())) fun (nz32, ()) =>
          Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var ln32, Arg.var nz32, ()))
            fun (bln, ()) =>
          Expr.jnz (Arg.var bln)
            (Expr.jump Bj (Arg.imm false, Arg.var cand_j, Arg.imm false, Arg.var j, ()))
            (Expr.let_ (Op.mk (.xor i32) (Arg.var dl, Arg.imm 1, ())) fun (dln2, ()) =>
            Expr.jump Jdv.fst (Arg.imm false, Arg.var dln2, ())))
          (Expr.jump Bj (Arg.var subs_d, Arg.imm 4294967295, Arg.imm false, Arg.var j, ())))
        (Expr.jump Jdv.fst (Arg.var subs_d, Arg.var cand_j, ())))

private theorem sl_inner_j_unmarked_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp par plm pvals : BitVec 64} {cv : Nat} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 : List (BitVec 32)}
    {subs_d : Bool} {cand_j j dl cref cr chdr dsz : BitVec 32}
    {R_u : Mem 64 → Prop} {mp : Mem 64}
    {J75 : Cont [.bool, i32, .bool]} {Bj : Cont [.bool, i32, .bool, i32]}
    (hcv_lt : cv < 2 * 2 ^ 28) (hcv_lm : 2 * cv ≤ lm.length) (hcv_vals : 2 * cv ≤ vals.length)
    (hvs : Level0ValsSound F_cur cv vals)
    (hlm_iff : ∀ y < 2 * cv, lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hdl_lt : dl.toNat < 2 * cv)
    (hmp : (array (t := i8) pvals vals ⋆ array (t := i8) plm lm ⋆ R_u) mp)
    (hRetire : wp Γ Q X (slInnerSatRetireExpr hp par subs_d cand_j j cr chdr dsz Bj) mp)
    (hAbort1 : subs_d = true → Bj (false, cand_j, false, j, ()) mp)
    (hAbort2 : Bj (subs_d, 0xFFFFFFFF#32, false, j, ()) mp)
    (hCand : subs_d = true → dl ^^^ 1#32 ≠ 0xFFFFFFFF#32 →
      (dl ^^^ 1#32).toNat ∈ arenaClauseLits ar0 cref.toNat →
      lm[(dl ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 →
      J75 (false, dl ^^^ 1#32, false, ()) mp)
    (hFalseLit : vals[dl.toNat]?.getD 0#8 = 0xFF#8 → J75 (subs_d, cand_j, false, ()) mp) :
    wp Γ Q X (slInnerJUnmarkedExpr hp par plm pvals subs_d cand_j j dl cr chdr dsz J75 Bj) mp := by
  have hdln_lt : (dl ^^^ 1#32).toNat < 2 * cv := by
    change dl.toNat ^^^ 1 < 2 * cv
    have hdiv : (dl.toNat ^^^ 1) / 2 = dl.toNat / 2 := litVar_litNeg dl.toNat
    omega
  unfold slInnerJUnmarkedExpr
  sym =>
    fsteps_nogrp
    · ftactic => exact hRetire
    · ftactic =>
        have hnp : ¬ ((0#32 : BitVec 32).slt
            ((vals[dl.toNat]'(by omega)).signExtend 32) = true) := by
          have hf : (0#32 : BitVec 32).slt
              ((vals[dl.toNat]'(by omega)).signExtend 32) = false := by assumption
          rw [hf]; decide
      fjoin (fun (s_n, c_n, ()) mJ => mJ = mp ∧
        ((s_n = false ∧ c_n = dl ^^^ 1#32 ∧ subs_d = true ∧ dl ^^^ 1#32 ≠ 0xFFFFFFFF#32 ∧
          (dl ^^^ 1#32).toNat ∈ arenaClauseLits ar0 cref.toNat ∧
          lm[(dl ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8) ∨
         (s_n = subs_d ∧ c_n = cand_j ∧ vals[dl.toNat]?.getD 0#8 = 0xFF#8)))
      · ftactic =>
          rename_i mJ hm_eq hcase
          subst hm_eq; rw [wp_jump]
          rcases hcase with ⟨rfl, rfl, hst, hne_c, hmem_dln, hlm_dln⟩ | ⟨rfl, rfl, hff⟩
          · exact hCand hst hne_c hmem_dln hlm_dln
          · exact hFalseLit hff
      · fsteps_nogrp
        · ftactic => exact hAbort1 (by assumption)
        · ftactic =>
            have hst : subs_d = true := by assumption
            have hne_c : (dl ^^^ 1#32) ≠ 0xFFFFFFFF#32 := fwd_bv32_ne_sent_of_lt (by omega)
            have hnz_dln : (lm[(dl ^^^ 1#32).toNat]'(by omega)).setWidth 32 ≠ 0#32 := by assumption
            exact ⟨rfl, Or.inl ⟨rfl, rfl, hst, hne_c,
              sl_lm_nz_mem hlm_iff hdln_lt (by omega) hnz_dln,
              sl_lm_nz_getD (by omega) hnz_dln⟩⟩
        · ftactic => exact hAbort2
        · ftactic =>
            have hnz_v : (vals[dl.toNat]'(by omega)).signExtend 32 ≠ 0#32 := by assumption
            exact ⟨rfl, Or.inr ⟨rfl, rfl, sl_vals_ff hvs hdl_lt (by omega) hnp hnz_v⟩⟩

/-- Inner `j < dsz` clause literal-scan loop (`Src/Forward.lean:353-373`). -/
private noncomputable def slInnerJExpr {V : Ty → Type} {K : List Ty → Type}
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
            (slInnerJUnmarkedExpr hp par plm pvals subs_d cand_j j dl cr chdr dsz J75.fst Bj)
            (Expr.jump J75.fst (Arg.var subs_d, Arg.var cand_j, Arg.imm false, ()))))))))))))))))))
        (Expr.jump Bj (Arg.var subs_d, Arg.var cand_j, Arg.imm false, Arg.var j, ()))))
    Blocks.nil) (fun Lj => Expr.jump Lj.fst (Arg.imm true, Arg.imm 4294967295, Arg.imm 0, ()))

private theorem sl_inner_j_core_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp par plm pvals : Val i64} {cv : Nat} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 ar_p : List (BitVec 32)}
    {cref cr chdr dsz : Val i32} {R_j : Mem 64 → Prop} {mp : Mem 64}
    {Bj : Cont [.bool, i32, .bool, i32]}
    (hcv_lt : cv < 2 * 2 ^ 28) (har_lt : ar_p.length < 2 * 2 ^ 28)
    (hcv_lm : 2 * cv ≤ lm.length) (hcv_vals : 2 * cv ≤ vals.length)
    (hvs : Level0ValsSound F_cur cv vals)
    (hlm_iff : ∀ y < 2 * cv, lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hlits_lt : ∀ x ∈ arenaClauseLits ar_p cr.toNat, x < 2 * cv)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length)
    (hmp : (array (t := i8) pvals vals ⋆ array (t := i8) plm lm ⋆
      array (t := i32) par ar_p ⋆ R_j) mp)
    (hRetire : ∀ (subs_d : Bool) (cand_j j : BitVec 32),
      wp Γ Q X (slInnerSatRetireExpr hp par subs_d cand_j j cr chdr dsz Bj) mp)
    (hExit : ∀ (subs_b : Bool) (cand_b j_b : BitVec 32),
      (cand_b ≠ 0xFFFFFFFF#32 → j_b = dsz ∧
        cand_b.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
        lm[cand_b.toNat]?.getD 0#8 ≠ 0#8 ∧
        cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar_p cr.toNat ∧
        ∀ t < dsz.toNat,
          let dl := (ar_p[cr.toNat + 3 + t]?.getD 0#32).toNat
          dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
          dl = cand_b.toNat ^^^ 1) →
      Bj (subs_b, cand_b, false, j_b, ()) mp) :
    wp Γ Q X (slInnerJExpr hp par plm pvals cr chdr dsz Bj) mp := by
  unfold slInnerJExpr
  sym =>
    floop_inv
      (inv := fun (subs_d, cand_j, j, ()) =>
        (subs_d = true → cand_j = 0xFFFFFFFF#32) ∧
        OccJLoopInv vals lm ar0 ar_p cref cr dsz cand_j j)
      (μ := fun (_, _, j, ()) => dsz.toNat - j.toNat)
    · fsteps
      ftactic =>
        exact ⟨fun _ => rfl, Nat.zero_le _, fun _ _ ht => by simp at ht, fun h => absurd rfl h⟩
    · ftactic =>
        rename_i _ hLoopJ hsc hocc
        rcases hocc with ⟨hj_le, hc_none, hc_some⟩
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < dsz.toNat := by assumption
          have hcrj : cr.toNat + 3 + j.toNat < ar_p.length := by omega
          have hdl_memD : (ar_p[cr.toNat + 3 + j.toNat]'hcrj).toNat ∈
              arenaClauseLits ar_p cr.toNat := by
            rw [sl_mem_clause_lits_iff (by rw [← hdsz_eq]; exact hcr_dsz)]
            refine ⟨j.toNat, by omega, ?_⟩
            rw [List.getElem?_eq_getElem hcrj, Option.getD_some]
          have hdl_lt : (ar_p[cr.toNat + 3 + j.toNat]'hcrj).toNat < 2 * cv :=
            hlits_lt _ hdl_memD
          have hj1 : (j + 1).toNat = j.toNat + 1 := by have := dsz.isLt; bv_omega
        fsteps_nogrp
        fjoin_same (fun (s_n, c_n, _, ()) =>
          (s_n = true → c_n = 0xFFFFFFFF#32) ∧
          OccJLoopInv vals lm ar0 ar_p cref cr dsz c_n (j + 1#32))
        · fsteps_nogrp
          · ftactic => change dsz.toNat - (j + 1).toNat < dsz.toNat - j.toNat; omega
          · ftactic => rename_i _ _ hsn hinv_n; exact ⟨hsn, hinv_n⟩
        · ftactic =>
            rename_i J75 hJ75
            have hcrj' : cr.toNat + j.toNat + 3 < ar_p.length := by omega
            let dl := ar_p[cr.toNat + j.toNat + 3]'hcrj'
            have hidx_eq : cr.toNat + 3 + j.toNat = cr.toNat + j.toNat + 3 := by omega
            have hdl_eq' : ar_p[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl := by
              dsimp only [dl]; simp only [hidx_eq, List.getElem?_eq_getElem hcrj', Option.getD_some]
            have hdl_dt : dl = ar_p[cr.toNat + 3 + j.toNat]'hcrj := by
              dsimp only [dl]; simp only [hidx_eq]
            have hdl_lt' : dl.toNat < 2 * cv := hdl_dt ▸ hdl_lt
            have hdl_memD' : dl.toNat ∈ arenaClauseLits ar_p cr.toNat := hdl_dt ▸ hdl_memD
          fsteps_nogrp
          · ftactic =>
              exact sl_inner_j_unmarked_wp hcv_lt hcv_lm hcv_vals hvs hlm_iff hdl_lt'
                (sl_perm4_u hmp)
                (hRetire subs_d cand_j j)
                (fun hst => hExit false cand_j j fun hne => absurd (hsc hst) hne)
                (hExit subs_d 0xFFFFFFFF#32 j fun hne => absurd rfl hne)
                (fun hst hne_c hmem_dln hlm_dln =>
                  hJ75 (false, dl ^^^ 1#32, false, ())
                    ⟨fun hf => False.elim (Bool.noConfusion hf),
                      sl_j_cand (hc_none (hsc hst)) hdl_eq' hmem_dln hlm_dln hdl_memD' hne_c hj_lt⟩)
                (fun hff =>
                  hJ75 (subs_d, cand_j, false, ())
                    ⟨hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq' (Or.inr hff) hj_lt⟩)
          · ftactic =>
              have hnz_lm : (lm[dl.toNat]'(by omega)).setWidth 32 ≠ 0#32 := by
                dsimp only [dl]; assumption
              have hmem := sl_lm_nz_mem hlm_iff hdl_lt' (by omega) hnz_lm
              exact ⟨hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq' (Or.inl hmem) hj_lt⟩
      · ftactic =>
          have hj_ge : ¬ j.toNat < dsz.toNat := by assumption
          have hj_eq : j = dsz := BitVec.eq_of_toNat_eq (by omega)
          exact fun hne =>
            let ⟨hmC, hlmC, hnD, hall⟩ := hc_some hne
            ⟨hj_eq, hmC, hlmC, hnD, fun t ht => hall t (by omega)⟩

private theorem sl_inner_j_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {hp : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 occ0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit cr dsz : Val i32} {off_s end_s p q : Nat} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Bj : Cont [.bool, i32, .bool, i32]}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s end_s (p + 2) q ag_p fl_p ar_p wstk_p)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar_p cr.toNat = false)
    (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length)
    (hmp : (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_stk wstk_p ⋆
      SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R) mp)
    (hBj : ∀ r m',
      (match r with
        | (subs_b, cand_b, sat_cr_b, j_b, ()) =>
          SlJPost F hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref scan_lit cr dsz
            off_s end_s p q R mp subs_b cand_b sat_cr_b j_b m') → Bj r m') :
    wp Γ Q X (slInnerJExpr hp h.arena h.lit_mark h.values cr (ar_p[cr.toNat]'hcr_ar) dsz Bj)
      mp := by
  have hok := sl_ok_to_base hinv_skip.1
  have hmx := hok.max_vars_lt; have harc := hok.arena_cap_lt; have hcv := hok.cur_vars_le
  unfold dimacsBound at hmx harc
  exact sl_inner_j_core_wp
    (R_j := array (t := i32) h.flags fl_p ⋆ array (t := i32) h.watch_stk wstk_p ⋆
      SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R)
    (Nat.lt_of_le_of_lt hcv hmx) (hok.ar_len ▸ harc)
    (hok.lm_len.symm ▸ Nat.mul_le_mul_left 2 hcv)
    (hok.vals_len.symm ▸ Nat.mul_le_mul_left 2 hcv)
    hvs hlm_iff (hinv_skip.2.1.lits_lt cr.toNat hcr_mem hng_cr) hdsz_eq hcr_dsz
    (sl_perm6_j hmp)
    (fun subs_d cand_j j =>
      sl_inner_sat_retire_wp hF hMarkRem hDec href0 hinv_skip hcr_mem hne_cref hcr_ar hdsz_eq
        hmp hBj)
    (fun subs_b cand_b j_b hpost =>
      hBj (subs_b, cand_b, false, j_b, ()) mp
        ⟨fun hf => False.elim (Bool.noConfusion hf), fun _ => ⟨rfl, hpost⟩⟩)

/-! ## 3. Occurrence Watch Push, `slOccScanExpr`, and `slBinGroupExpr` -/

private noncomputable def slOccPushExpr {V : Ty → Type} {K : List Ty → Type}
    (pwstk steps1 p2 q : V i64) (subs_b : V .bool) (cand_b res w0 cr : V i32)
    (Jbrk Jlp : K [i64, i64, i64, i32]) : Expr V K [i32] :=
  Expr.let_ (Op.mk (.mul i64) (Arg.var q, Arg.imm 4, ())) (fun (oq, ()) =>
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
            (Expr.jump Jr.fst (Arg.var res, ())))))))))))))

private theorem sl_occ_push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pwstk steps1 p2 q : BitVec 64} {subs_b : Bool} {cand_b res w0 cr : BitVec 32}
    {wstk_p : List (BitVec 32)} {R_ws : Mem 64 → Prop} {mp : Mem 64}
    {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    (hq1 : (q + 1).toNat = q.toNat + 1) (hq1_ws : q.toNat + 1 < wstk_p.length)
    (hws_lt : wstk_p.length < 2 * 2 ^ 28)
    (hmp : (array (t := i32) pwstk wstk_p ⋆ R_ws) mp)
    (hSub : ∀ m',
      (array (t := i32) pwstk ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr) ⋆ R_ws) m' →
      Jbrk (steps1, p2, q + 2, 0xFFFFFFFE#32, ()) m')
    (hCand : cand_b ≠ 0xFFFFFFFF#32 → ∀ m',
      (array (t := i32) pwstk ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr) ⋆ R_ws) m' →
      Jlp (steps1, p2, q + 2, cand_b, ()) m')
    (hKeep : ∀ m',
      (array (t := i32) pwstk ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr) ⋆ R_ws) m' →
      Jlp (steps1, p2, q + 2, res, ()) m') :
    wp Γ Q X (slOccPushExpr pwstk steps1 p2 q subs_b cand_b res w0 cr Jbrk Jlp) mp := by
  have _ := hq1; have _ := hws_lt
  unfold slOccPushExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine (fun {ws1 ws2} (h1 : ws1 = wstk_p.set q.toNat w0)
            (h2 : ws2 = ws1.set (q.toNat + 1) cr) => ?_) (by assumption) (by assumption)
        subst h1 h2; framecalc
    · ftactic =>
        refine (fun {ws1 ws2} (h1 : ws1 = wstk_p.set q.toNat w0)
            (h2 : ws2 = ws1.set (q.toNat + 1) cr) => ?_) (by assumption) (by assumption)
        subst h1 h2
      fjoin (fun (r, ()) mJ =>
        (r = cand_b ∧ cand_b ≠ 0xFFFFFFFF#32 ∨ r = res) ∧
        (array (t := i32) pwstk ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr) ⋆ R_ws) mJ)
      · ftactic =>
          rename_i mJ hcase hmJ
          rcases hcase with ⟨rfl, hne⟩ | rfl
          · rw [wp_jump]; exact hCand hne mJ hmJ
          · rw [wp_jump]; exact hKeep mJ hmJ
      · fsteps_nogrp
        · ftactic => exact ⟨Or.inl ⟨rfl, by assumption⟩, by framecalc⟩
        · ftactic => exact ⟨Or.inr rfl, by framecalc⟩

/-- Combined inner `j`-scan + post-scan `wstk` push & `subs_d`/`cand` check
(`Src/Forward.lean:348-380`). -/
private noncomputable def slOccScanExpr {V : Ty → Type} {K : List Ty → Type}
    (hp par plm pvals pwstk : V i64) (steps1 p2 q : V i64) (res w0 cr chdr dsz : V i32)
    (Jbrk Jlp : K [i64, i64, i64, i32]) : Expr V K [i32] :=
  Expr.group (sig := [[.bool, i32, .bool, i32]]) (fun _ =>
    Blocks.cons (fun st =>
      let subs_b := st.1; let cand_b := st.2.1; let sat_b := st.2.2.1;
      Expr.jnz (Arg.var sat_b)
        (Expr.jump Jbrk (Arg.var steps1, Arg.var p2, Arg.var q, Arg.var res, ()))
        (slOccPushExpr pwstk steps1 p2 q subs_b cand_b res w0 cr Jbrk Jlp)) Blocks.nil)
    (fun Bj => slInnerJExpr hp par plm pvals cr chdr dsz Bj.fst)

private theorem sl_occ_scan_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {hp steps p q off_s end_s : Val i64} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit res w0 cr dsz : Val i32} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hinv_p : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s.toNat end_s.toNat p.toNat q.toNat ag_p fl_p ar_p wstk_p)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s.toNat end_s.toNat (p.toNat + 2) q.toNat ag_p fl_p ar_p wstk_p)
    (hinv_push : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s.toNat end_s.toNat (p.toNat + 2) (q.toNat + 2) ag_p fl_p ar_p
      ((wstk_p.set q.toNat w0).set (q.toNat + 1) cr))
    (hres_p : ScanResOk F_cur lm ar0 cref res)
    (hp2 : (p + 1 + 1).toNat = p.toNat + 2) (hq1 : (q + 1).toNat = q.toNat + 1)
    (hq2 : (q + 2).toNat = q.toNat + 2) (hq1_ws : q.toNat + 1 < wstk_p.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar_p cr.toNat = false)
    (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length)
    (hmp : (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
      array (t := i32) h.watch_stk wstk_p ⋆
      SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R) mp)
    (hBrk : ∀ xs m',
      (match xs with
        | (_, p_b, q_b, res_b, ()) => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
          ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
            off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
          ScanResOk F_cur lm ar0 cref res_b ∧
          (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
            array (t := i32) h.watch_stk wstk_b ⋆
            SlHdrBox F hp h ag_b h.wusable h.ant_sz ni_b nr_b wvec0 R) m') → Jbrk xs m')
    (hLoop : ∀ xs m',
      (match xs with | (_, p', _, _, ()) => end_s.toNat - p'.toNat) < end_s.toNat - p.toNat →
      (match xs with
        | (_, p', q', r', ()) => ∃ ag' ni' nr' fl' ar' wstk',
          ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
            off_s.toNat end_s.toNat p'.toNat q'.toNat ag' fl' ar' wstk' ∧
          ScanResOk F_cur lm ar0 cref r' ∧
          (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
            array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
            array (t := i32) h.watch_stk wstk' ⋆
            SlHdrBox F hp h ag' h.wusable h.ant_sz ni' nr' wvec0 R) m') → Jlp xs m') :
    wp Γ Q X (slOccScanExpr hp h.arena h.lit_mark h.values h.watch_stk (steps + 1) (p + 1 + 1) q
      res w0 cr (ar_p[cr.toNat]'hcr_ar) dsz Jbrk Jlp) mp := by
  have hp2_le : p.toNat + 2 ≤ end_s.toNat := hinv_skip.2.2.2.2.2.2.2.2.2.2.2.1
  have hdec : end_s.toNat - (p + 1 + 1).toNat < end_s.toNat - p.toNat := by omega
  have hok := sl_ok_to_base hinv_skip.1
  have hws_lt : wstk_p.length < 2 * 2 ^ 28 := by
    have hwc := hok.wcap_lt; unfold dimacsBound at hwc; rw [hok.wstk_len]; exact hwc
  unfold slOccScanExpr
  refine wp_join_state (ts := [.bool, i32, .bool, i32])
    (α := Bool × BitVec 32 × Bool × BitVec 32)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2, ()))
    (fun (subs_b, cand_b, sat_b, j_b) ms =>
      SlJPost F hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref scan_lit cr dsz
        off_s.toNat end_s.toNat p.toNat q.toNat R mp subs_b cand_b sat_b j_b ms) ?_
    (fun _ hBj => sl_inner_j_wp hF hMarkRem hDec hvs href0 hlm_iff hinv_skip hcr_mem hng_cr
      hne_cref hcr_ar hdsz_eq hcr_dsz hmp fun (s, c, sat, j, ()) m' hp' =>
        hBj (s, c, sat, j) m' hp')
  rintro _ ⟨subs_b, cand_b, sat_b, _j_b⟩ ms ⟨hsat, hnsat⟩
  rw [Blocks.get_here]; dsimp only
  cases sat_b
  · obtain ⟨rfl, hcand⟩ := hnsat rfl
    refine wp_jnz_false rfl ?_
    exact sl_occ_push_wp
      (R_ws := array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl_p ⋆ array (t := i32) h.arena ar_p ⋆
        SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R)
      hq1 hq1_ws hws_lt (sl_perm6_5 hmp)
      (fun m' hm' => by
        exact hBrk _ m' ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
          by rw [hp2, hq2]; exact hinv_push, Or.inr (Or.inl rfl), sl_perm6_5_un hm'⟩)
      (fun hne_c m' hm' => by
        obtain ⟨_, hmemC, hlmC, hnegD, hallD⟩ := hcand hne_c
        have hss := sl_occ_subsumed hvs hinv_p.2.1 hinv_p.2.2.1 hinv_p.2.2.2.2.1
          hinv_p.2.2.2.2.2.2.2.2.1 href0 hinv_p.2.2.2.2.2.2.1 hcr_dsz hcr_mem
          hng_cr hdsz_eq hnegD hallD
        exact hLoop _ m' hdec ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
          by rw [hp2, hq2]; exact hinv_push, Or.inr (Or.inr ⟨hmemC, hlmC, hss⟩),
          sl_perm6_5_un hm'⟩)
      (fun m' hm' => by
        exact hLoop _ m' hdec ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
          by rw [hp2, hq2]; exact hinv_push, hres_p, sl_perm6_5_un hm'⟩)
  · obtain ⟨ag', ni', nr', fl', ar', hinv_g, hmg⟩ := hsat rfl
    refine wp_jnz_true rfl ?_
    rw [wp_jump]
    refine hBrk _ ms ⟨ag', ni', nr', fl', ar', wstk_p, ?_, hres_p, hmg⟩
    change ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s.toNat end_s.toNat (p + 1 + 1).toNat q.toNat ag' fl' ar' wstk_p
    rw [hp2]; exact hinv_g

/-- Binary-watch check group (`Src/Forward.lean:329-334`). -/
private noncomputable def slBinGroupExpr {V : Ty → Type} {K : List Ty → Type}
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

private theorem sl_bin_group_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {plm steps p1 q1 : Val i64} {cv : Nat} {F_cur : List (List Nat)}
    {lm : List (BitVec 8)} {ar0 : List (BitVec 32)}
    {cref scan_lit res w0 : Val i32} {check_bins : Bool}
    {R_bin : Mem 64 → Prop} {mp : Mem 64} {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    (hcv_lm : 2 * cv ≤ lm.length)
    (hcb_mem : check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar0 cref.toNat)
    (hlm_iff : ∀ y < 2 * cv, lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hent_C : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar0 cref.toNat)))
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [scan_lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hres_p : ScanResOk F_cur lm ar0 cref res)
    (hmp : (array (t := i8) plm lm ⋆ R_bin) mp)
    (hBrk : ∀ res_b, ScanResOk F_cur lm ar0 cref res_b → Jbrk (steps, p1, q1, res_b, ()) mp)
    (hLoop : ∀ res_n, ScanResOk F_cur lm ar0 cref res_n → Jlp (steps, p1, q1, res_n, ()) mp) :
    wp Γ Q X (slBinGroupExpr plm steps p1 q1 w0 scan_lit res check_bins Jbrk Jlp) mp := by
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_lt' : ot.toNat < 2 * cv := hot_lt
  have hotn_lt : (ot ^^^ 1#32).toNat < 2 * cv := by
    change ot.toNat ^^^ 1 < 2 * cv
    have hdiv : (ot.toNat ^^^ 1) / 2 = ot.toNat / 2 := litVar_litNeg ot.toNat
    omega
  unfold slBinGroupExpr
  sym =>
    fjoin (fun (res_n, ()) mJ => mJ = mp ∧ ScanResOk F_cur lm ar0 cref res_n)
    · ftactic =>
        rename_i mJ hm_eq hr
        subst hm_eq; rw [wp_jump]; exact hLoop res_n hr
    · fsteps_nogrp
      · ftactic => exact Or.inr (Or.inl rfl)
      · ftactic =>
          have hcb_t : check_bins = true := by assumption
          have hne_sl : (ot ^^^ 1#32).toNat ≠ scan_lit.toNat := by
            have hne : ot ^^^ 1#32 ≠ scan_lit := by assumption
            exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
          have hnz : (lm[(ot ^^^ 1#32).toNat]'(by omega)).setWidth 32 ≠ 0#32 := by assumption
          have hmem := sl_lm_nz_mem hlm_iff hotn_lt (by omega) hnz
          have hlm_otn := sl_lm_nz_getD (by omega) hnz
          have hss := fwd_scan_bin_strengthen hent_C hent_bin (hcb_mem hcb_t) hne_sl
          exact Or.inr (Or.inr ⟨hmem, hlm_otn, hss⟩)
      · ftactic => exact ⟨rfl, hres_p⟩
      · ftactic => exact ⟨rfl, hres_p⟩
      · ftactic => exact ⟨rfl, hres_p⟩

/-! ## 4. Sliced Outer Watch-Scan Loop & Main Framed / Unframed Proofs -/

private c0_subexpr_slice! slBodySlice from kissat_forward_scan_literal_body at []
  cut [jbrkGroupSub at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private c0_subexpr_slice! slJbrkGroupSlice from kissat_forward_scan_literal_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]
  cut [outerLoopSub at [entry]]

private c0_subexpr_slice! slOuterLoopSlice from kissat_forward_scan_literal_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, entry]
  cut [
    binGroupSub at [body, to_jnz, jnzT, to_jnz, jnzT, to_group],
    occBranchSub at [body, to_jnz, jnzT, to_jnz, jnzF]
  ]

private c0_subexpr_slice! slOccBranchSlice from kissat_forward_scan_literal_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, body, to_jnz, jnzT, to_jnz, jnzF]
  cut [
    occScanSub at [to_jnz, jnzF, to_jnz, jnzF, group, entry, to_jnz, jnzF, to_jnz, jnzF, to_group]
  ]

private def SlOuterRest (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (vals lm : List (BitVec 8)) (fl : List (BitVec 32)) (ag ni nr : BitVec 64)
    (wvec : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.flags fl ⋆ SlHdrBox F hp h ag h.wusable h.ant_sz ni nr wvec R

private theorem sl_occ_branch_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {par pwstk end_s steps q p1 : BitVec 64} {cref res w0 : BitVec 32}
    {ar_p wstk_p : List (BitVec 32)} {R_ob : Mem 64 → Prop} {mp : Mem 64}
    {Jbrk Jlp : Cont [i64, i64, i64, i32]}
    {occScanSub : Val i32 → Val i64 → Val i64 → Val i32 → Val i32 → Expr Val Cont [i32]}
    (hp1_lt : p1.toNat < end_s.toNat) (hp1_ws : p1.toNat < wstk_p.length)
    (hq1_ws : q.toNat + 1 < wstk_p.length) (hq1 : (q + 1).toNat = q.toNat + 1)
    (hws_lt : wstk_p.length < 2 * 2 ^ 28) (har_lt : ar_p.length < 2 * 2 ^ 28)
    (hcr_ar : (wstk_p[p1.toNat]'hp1_ws).toNat < ar_p.length)
    (hcr2_ar : (wstk_p[p1.toNat]'hp1_ws).toNat + 2 < ar_p.length)
    (hmp : (array (t := i32) par ar_p ⋆ array (t := i32) pwstk wstk_p ⋆ R_ob) mp)
    (hGarb : Jlp (steps + 1, p1 + 1, q, res, ()) mp)
    (hPush : ∀ m',
      (array (t := i32) par ar_p ⋆
        array (t := i32) pwstk ((wstk_p.set q.toNat w0).set (q.toNat + 1)
          (wstk_p[p1.toNat]'hp1_ws)) ⋆ R_ob) m' →
      Jlp (steps + 1, p1 + 1, q + 2, res, ()) m')
    (hScan :
      ((ar_p[(wstk_p[p1.toNat]'hp1_ws).toNat]'hcr_ar) &&& 0x00080000#32) = 0#32 →
      (wstk_p[p1.toNat]'hp1_ws) ≠ cref →
      wp Γ Q X
        (occScanSub (wstk_p[p1.toNat]'hp1_ws) (p1 + 1) (steps + 1)
          (ar_p[(wstk_p[p1.toNat]'hp1_ws).toNat]'hcr_ar)
          (ar_p[(wstk_p[p1.toNat]'hp1_ws).toNat + 2]'hcr2_ar)) mp) :
    wp Γ Q X
      (slOccBranchSlice cref par pwstk end_s (Jbrk, ()) (Jlp, ()) steps q res w0 p1
        occScanSub) mp := by
  have _ := hq1; have _ := hws_lt; have _ := har_lt
  unfold slOccBranchSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hGarb
    · ftactic =>
        have hc_ng :
            (ar_p[(wstk_p[p1.toNat]'hp1_ws).toNat]'hcr_ar &&& 0x00080000#32) = 0#32 := by
          assumption
      fjoin0 (fun mJ => mJ = mp)
      · ftactic =>
          rename_i mJ hm_eq
          subst hm_eq
        fsteps_nogrp
        ftactic =>
          refine (fun {ws1 ws2} (h1 : ws1 = wstk_p.set q.toNat w0)
              (h2 : ws2 = ws1.set (q.toNat + 1) (wstk_p[p1.toNat]'hp1_ws)) => ?_)
            (by assumption) (by assumption)
          subst h1 h2; exact hPush _ (by framecalc)
      · fsteps_nogrp
        · ftactic => exact rfl
        · ftactic => exact rfl
        · ftactic => exact hScan hc_ng (by assumption)

private theorem sl_outer_loop_slice_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    {hp off_s steps0 end_s : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {fl0 ar0 wvec0 wstk0 occ0 : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Jbrk : Cont [i64, i64, i64, i32]}
    {binGroupSub : Tup Cont [[i64, i64, i64, i32]] →
      Val i64 → Val i32 → Val i32 → Val i64 → Val i64 → Expr Val Cont [i32]}
    {occBranchSub : Tup Cont [[i64, i64, i64, i32]] →
      Val i64 → Val i64 → Val i32 → Val i32 → Val i64 → Expr Val Cont [i32]}
    (hok0 : ScanLitOk h vals lm fl0 ar0 wvec0 wstk0 occ0)
    (ha0 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0)
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar0 wvec0 wstk0)
    (hnd0 : ArenaVarsNodup h.arena_len.toNat ar0)
    (hsrch0 : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar0 h.arena_len.toNat) ar0)
    (hng0 : arenaClauseGarb ar0 cref.toNat = false)
    (hscan_lt : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off_s.toNat = watchOff wvec0 scan_lit.toNat)
    (hoff_le : off_s.toNat ≤ end_s.toNat)
    (hend_le : end_s.toNat ≤ h.wcap.toNat)
    (hsz_sub : end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat)
    (hm0 : (array (t := i32) h.watch_stk wstk0 ⋆
      (array (t := i32) h.arena ar0 ⋆
        SlOuterRest F hp h vals lm fl0 h.arena_garbage h.num_irred h.num_redundant wvec0 R)) m0)
    (hBrk : ∀ xs mb,
      (match xs with
        | (_, p_b, q_b, res_b, ()) => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
          ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
            off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
          ScanResOk F_cur lm ar0 cref res_b ∧
          (array (t := i32) h.watch_stk wstk_b ⋆
            (array (t := i32) h.arena ar_b ⋆
              SlOuterRest F hp h vals lm fl_b ag_b ni_b nr_b wvec0 R)) mb) → Jbrk xs mb)
    (hBin : ∀ (Jlp : Cont [i64, i64, i64, i32]) (steps p q : BitVec 64) (res w0 : BitVec 32)
        (ag_p ni_p nr_p : BitVec 64) (fl_p ar_p wstk_s : List (BitVec 32)) (m_s : Mem 64),
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [scan_lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      ScanResOk F_cur lm ar0 cref res →
      (array (t := i32) h.watch_stk wstk_s ⋆
        (array (t := i32) h.arena ar_p ⋆
          SlOuterRest F hp h vals lm fl_p ag_p ni_p nr_p wvec0 R)) m_s →
      (∀ res_b, ScanResOk F_cur lm ar0 cref res_b →
        Jbrk (steps, p + 1, q + 1, res_b, ()) m_s) →
      (∀ res_n, ScanResOk F_cur lm ar0 cref res_n →
        Jlp (steps, p + 1, q + 1, res_n, ()) m_s) →
      wp Γ Q X (binGroupSub (Jlp, ()) steps res w0 (p + 1) (q + 1)) m_s)
    (hOccBr : ∀ (Jlp : Cont [i64, i64, i64, i32]) (steps p q : BitVec 64)
        (res w0 : BitVec 32) (ag_p ni_p nr_p : BitVec 64)
        (fl_p ar_p wstk_p : List (BitVec 32)) (mp : Mem 64),
      p.toNat < end_s.toNat → (p + 1).toNat = p.toNat + 1 → (q + 1).toNat = q.toNat + 1 →
      (w0 &&& 0x80000000#32) = 0#32 →
      (∃ hp_ws : p.toNat < wstk_p.length, w0 = wstk_p[p.toNat]'hp_ws ∧
        ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
          off_s.toNat end_s.toNat p.toNat q.toNat ag_p fl_p ar_p wstk_p ∧
        ScanResOk F_cur lm ar0 cref res ∧
        (array (t := i32) h.watch_stk wstk_p ⋆
          (array (t := i32) h.arena ar_p ⋆
            SlOuterRest F hp h vals lm fl_p ag_p ni_p nr_p wvec0 R)) mp) →
      (∀ xs m',
        (match xs with
          | (_, p', _, _, ()) => end_s.toNat - p'.toNat) < end_s.toNat - p.toNat →
        (match xs with
          | (_, p', q', r', ()) => ∃ ag' ni' nr' fl' ar' wstk',
            ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
              off_s.toNat end_s.toNat p'.toNat q'.toNat ag' fl' ar' wstk' ∧
            ScanResOk F_cur lm ar0 cref r' ∧
            (array (t := i32) h.watch_stk wstk' ⋆
              (array (t := i32) h.arena ar' ⋆
                SlOuterRest F hp h vals lm fl' ag' ni' nr' wvec0 R)) m') → Jlp xs m') →
      wp Γ Q X (occBranchSub (Jlp, ()) steps q res w0 (p + 1)) mp) :
    wp Γ Q X
      (slOuterLoopSlice h.watch_stk off_s steps0 end_s (Jbrk, ())
        binGroupSub occBranchSub) m0 := by
  have hwc := hok0.wcap_lt; unfold dimacsBound at hwc
  unfold slOuterLoopSlice
  sym =>
    floop_inv
      (inv := fun (_, p, q, res, ()) mp => ∃ ag_p ni_p nr_p fl_p ar_p wstk_p,
        ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
          off_s.toNat end_s.toNat p.toNat q.toNat ag_p fl_p ar_p wstk_p ∧
        ScanResOk F_cur lm ar0 cref res ∧
        (array (t := i32) h.watch_stk wstk_p ⋆
          (array (t := i32) h.arena ar_p ⋆
            SlOuterRest F hp h vals lm fl_p ag_p ni_p nr_p wvec0 R)) mp)
      (μ := fun (_, p, _, _, ()) => end_s.toNat - p.toNat)
    · fsteps
      ftactic =>
        refine ⟨h.arena_garbage, h.num_irred, h.num_redundant, fl0, ar0, wstk0, ?_,
          Or.inl rfl, hm0⟩
        refine ⟨(slHdr_self h).symm ▸ hok0, ha0, hnd0, hsrch0, rfl, rfl, hng0,
          rfl, rfl, Nat.le_refl _, Nat.le_refl _, by omega,
          fun _ _ => rfl, fun _ _ _ => rfl,
          by rw [Nat.sub_self]; exact .empty, ?_⟩
        rw [hsz_sub, hoff_eq]; exact hdw0.slices scan_lit.toNat hscan_lt
    · ftactic =>
        rename_i _ mp hLoop ag_p ni_p nr_p fl_p ar_p wstk_p hinv_p hres_p hmp
        have hok_p := sl_ok_to_base hinv_p.1
        have hq_le := hinv_p.2.2.2.2.2.2.2.2.2.2.1
      fsteps_nogrp
      · ftactic =>
          have hws_p : wstk_p.length = h.wcap.toNat := by simpa using hok_p.wstk_len
          have hp_lt : p.toNat < end_s.toNat := by assumption
          have hp_ws : p.toNat < wstk_p.length := by rw [hws_p]; omega
          have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          have hq1 : (q + 1).toNat = q.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        fsteps_nogrp
        · ftactic =>
            have hflag : (wstk_p[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 := by assumption
            obtain ⟨hq_ws, _, hot_lt, hent_bin, hinv_bin⟩ :=
              sl_push_bin hinv_p hp_lt hp_ws hflag
          fsteps_nogrp
          ftactic =>
            refine (fun {ws1} (hws1 : ws1 = wstk_p.set q.toNat (wstk_p[p.toNat]'hp_ws)) =>
              ?_) (by assumption)
            subst hws1
            rw [slH_cur_vars] at hot_lt
            exact hBin _ _ p q res (wstk_p[p.toNat]'hp_ws) ag_p ni_p nr_p fl_p ar_p _ _
              hot_lt hent_bin hres_p (by framecalc)
              (fun res_b hr => hBrk _ _ ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
                by rw [hp1, hq1]; exact hinv_bin, hr, by framecalc⟩)
              (fun res_n hr => hLoop _ _
                (by change end_s.toNat - (p + 1).toNat < end_s.toNat - p.toNat; omega)
                ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
                  by rw [hp1, hq1]; exact hinv_bin, hr, by framecalc⟩)
        · ftactic =>
            have hflag : (wstk_p[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by assumption
            exact hOccBr _ _ p q res (wstk_p[p.toNat]'hp_ws) ag_p ni_p nr_p fl_p ar_p wstk_p mp
              hp_lt hp1 hq1 hflag ⟨hp_ws, rfl, hinv_p, hres_p, hmp⟩ hLoop
      · ftactic => exact ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hinv_p, hres_p, hmp⟩

private theorem sl_jbrk_group_wp (Γ : Env) (F : FwdExtraFrame) (hF : FwdFrameOk F)
    {hp off_s end_s : BitVec 64} {cref scan_lit : BitVec 32} {m0 : Mem 64}
    {Q : Post [i32]} {X : XPost} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ0 : List (BitVec 32)}
    {R : Mem 64 → Prop}
    {outerLoopSub : Tup Cont [[i64, i64, i64, i32]] → Expr Val Cont [i32]}
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar0 wvec0 wstk0)
    (hscan_lt : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off_s.toNat = watchOff wvec0 scan_lit.toNat)
    (hend_le : end_s.toNat ≤ h.wcap.toNat)
    (hsz_sub : end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat)
    (hOuter : ∀ Jbrk : Cont [i64, i64, i64, i32],
      (∀ xs mb,
        (match xs with
          | (_, p_b, q_b, res_b, ()) => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
            ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
              off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
            ScanResOk F_cur lm ar0 cref res_b ∧
            (array (t := i32) h.watch_stk wstk_b ⋆
              (array (t := i32) h.arena ar_b ⋆
                SlOuterRest F hp h vals lm fl_b ag_b ni_b nr_b wvec0
                  (array (t := i32) h.work_stk2 occ0 ⋆ R))) mb) → Jbrk xs mb) →
      wp Γ Q X (outerLoopSub (Jbrk, ())) m0)
    (hQ : ∀ (r : BitVec 32) (ag' wu' asz' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' occ' : List (BitVec 32)) (m' : Mem 64),
      let h' := ((((h.set_arena_garbage ag').set_wusable wu').set_ant_sz asz').set_num_irred
        ni').set_num_redundant nr'
      ScanLitOk h' vals lm fl' ar' wvec' wstk' occ' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec' wstk' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      arenaHdr ar' cref.toNat = arenaHdr ar0 cref.toNat →
      arenaClauseGarb ar' cref.toNat = false →
      arenaClauseSize ar' cref.toNat = arenaClauseSize ar0 cref.toNat →
      arenaClauseLits ar' cref.toNat = arenaClauseLits ar0 cref.toNat →
      ScanResOk F_cur lm ar0 cref r →
      (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
        array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
        array (t := i32) h.work_stk2 occ' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (slJbrkGroupSlice hp scan_lit h.watch_vec h.watch_stk off_s h.work_stk2 end_s
        outerLoopSub) m0 := by
  let R_occ : Mem 64 → Prop := array (t := i32) h.work_stk2 occ0 ⋆ R
  unfold slJbrkGroupSlice
  sym =>
    fjoin (fun (steps_b, p_b, q_b, res_b, ()) mb => ∃ ag_b ni_b nr_b fl_b ar_b wstk_b,
      ScanLoopInv (slH h ni_b nr_b) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
        off_s.toNat end_s.toNat p_b.toNat q_b.toNat ag_b fl_b ar_b wstk_b ∧
      ScanResOk F_cur lm ar0 cref res_b ∧
      (array (t := i32) h.watch_stk wstk_b ⋆
        (array (t := i32) h.arena ar_b ⋆
          SlOuterRest F hp h vals lm fl_b ag_b ni_b nr_b wvec0 R_occ)) mb)
    · ftactic => rename_i _ mb ag_b ni_b nr_b fl_b ar_b wstk_b hinv_b hres_b hmb
      fjoin (fun (_p_f, _q_f, ()) mf => ∃ wu' wvec' wstk' occ',
        ScanPostOk (slH h ni_b nr_b) F_cur vals lm ar0 cref ag_b wu' fl_b ar_b
          wvec' wstk' occ' ∧
        (Eq ((slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz).At hp) ⋆
          array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
          array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.work_stk2 occ' ⋆
          F hp (slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz) ⋆ R) mf)
      · ftactic =>
          rename_i _ mf wu' wvec' wstk' occ' hpost hmf
          have hF_eq : F hp (slHdr (slH h ni_b nr_b) ag_b wu' (h.ant_sz + steps_b)) =
              F hp (slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz) :=
            (hF hp h _ (slH_frame h ag_b wu' _ _ _)).symm.trans
              (hF hp h _ (slH_frame h ag_b wu' h.ant_sz _ _))
          have hfin_eq :
              ((((h.set_arena_garbage ag_b).set_wusable wu').set_ant_sz
                (h.ant_sz + steps_b)).set_num_irred ni_b).set_num_redundant nr_b =
              slHdr (slH h ni_b nr_b) ag_b wu' (h.ant_sz + steps_b) := rfl
          let R_post : Mem 64 → Prop :=
            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
              array (t := i32) h.flags fl_b ⋆ array (t := i32) h.arena ar_b ⋆
              array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
              array (t := i32) h.work_stk2 occ' ⋆
              F hp (slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz) ⋆ R
          have hmf_post :
              (Eq ((slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz).At hp) ⋆ R_post) mf := by
            dsimp only [R_post]; simpa only [sep_assoc] using hmf
          clear hmf hmb
          generalize hh_pre : slHdr (slH h ni_b nr_b) ag_b wu' h.ant_sz = h_pre at hmf_post
        fsteps_nogrp
        ftactic =>
          have hset_pre : h_pre.set_ant_sz (h_pre.ant_sz + steps_b) =
              ((((h.set_arena_garbage ag_b).set_wusable wu').set_ant_sz
                (h.ant_sz + steps_b)).set_num_irred ni_b).set_num_redundant nr_b := by
            subst hh_pre; rfl
          refine hQ res_b ag_b wu' (h.ant_sz + steps_b) ni_b nr_b
            fl_b ar_b wvec' wstk' occ' _
            (by rw [hfin_eq]; exact sl_ok_of_hdr hpost.1)
            hpost.2.1 hpost.2.2.1 hpost.2.2.2.1 hpost.2.2.2.2.2.1 hpost.2.2.2.2.1
            hpost.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.2.1
            hpost.2.2.2.2.2.2.2.2.2 hres_b ?_
          rename_i hm_end
          rw [hset_pre] at hm_end
          rw [hfin_eq] at hm_end ⊢
          rw [hF_eq]; dsimp only [R_post] at hm_end
          simpa only [sep_assoc] using hm_end
      · ftactic =>
          rename_i _ hJf
          exact sl_compact_wp (h := slH h ni_b nr_b) hF
            (by simpa only [slH_cur_vars, slH_arena_len, slH_wlen] using hdw0)
            hinv_b hscan_lt hoff_eq hsz_sub hend_le
            (by
              unfold SlOuterRest SlHdrBox at hmb; dsimp only [R_occ] at hmb
              exact sl_perm10_compact hmb)
            (fun p_f q_f wu' wvec' wstk' occ' mf hpost hmf =>
              hJf (p_f, q_f, ()) mf ⟨wu', wvec', wstk', occ', hpost, hmf⟩)
    · ftactic =>
        rename_i Jbrk hBrk
        exact hOuter Jbrk hBrk

private theorem sl_body_slice_wp (Γ : Env) {hp : BitVec 64} {scan_lit : BitVec 32} {m0 : Mem 64}
    {Q : Post [i32]} {X : XPost} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {fl0 ar0 wvec0 wstk0 occ0 : List (BitVec 32)}
    {R_pre : Mem 64 → Prop}
    {jbrkGroupSub : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Expr Val Cont [i32]}
    (hok0 : ScanLitOk h vals lm fl0 ar0 wvec0 wstk0 occ0)
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar0 wvec0 wstk0)
    (hscan_lt : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.work_stk2 occ0 ⋆ R_pre) m0)
    (hret_same : Q (0xFFFFFFFF#32, ()) m0)
    (hJbrk : ∀ (off_s steps0 end_s : BitVec 64),
      off_s.toNat = watchOff wvec0 scan_lit.toNat →
      off_s.toNat ≤ end_s.toNat →
      end_s.toNat ≤ h.wcap.toNat →
      end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat →
      wp Γ Q X
        (jbrkGroupSub h.arena h.lit_mark h.values h.watch_vec h.watch_stk off_s
          h.work_stk2 steps0 end_s) m0) :
    wp Γ Q X (slBodySlice hp scan_lit jbrkGroupSub) m0 := by
  have hmx := hok0.max_vars_lt; have harc := hok0.arena_cap_lt; have hwc := hok0.wcap_lt
  have hcv := hok0.cur_vars_le; have hwl_le := hok0.wlen_le
  unfold dimacsBound at hmx harc hwc
  have h2sl0 : 2 * scan_lit.toNat < wvec0.length := by rw [hok0.wvec_len]; omega
  have h2sl1 : 2 * scan_lit.toNat + 1 < wvec0.length := by rw [hok0.wvec_len]; omega
  have hsl_occ : scan_lit.toNat < occ0.length := by rw [hok0.occ_len]; omega
  have hbd_sl := hdw0.layout.bounds scan_lit.toNat hscan_lt
  unfold slBodySlice
  sym =>
    fsteps_nogrp
    ftactic =>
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
      exact hJbrk off_s _ end_s hoff_eq (by omega) (by omega) (by omega)

/-- `F`-framed WP soundness proof for `kissat_forward_scan_literal`. -/
private theorem kissat_forward_scan_literal_wp_framed (Γ : Env) (F : FwdExtraFrame)
    (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF)) :
    ∀ a m Q X, forwardScanLiteralSpecWith F a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, vals, lm, fl0, ar0, wvec0, wstk0, occ0, R, hok0, hvs, ha0, hdw0, hnd0, hsrch0,
      href0, hng0, hsz0, hscan_lt, hcb_mem, hlm_iff, hm0, hQ⟩
  have hret_same : Q (0xFFFFFFFF#32, ()) m0 :=
    hQ 0xFFFFFFFF#32 h.arena_garbage h.wusable h.ant_sz h.num_irred h.num_redundant
      fl0 ar0 wvec0 wstk0 occ0 m0 hok0 ha0 hdw0 hnd0 rfl hsrch0 rfl hng0 rfl rfl (Or.inl rfl) hm0
  let R_occ : Mem 64 → Prop := array (t := i32) h.work_stk2 occ0 ⋆ R
  have hm0_box : (array (t := i32) h.watch_stk wstk0 ⋆
      (array (t := i32) h.arena ar0 ⋆
        SlOuterRest F hp h vals lm fl0 h.arena_garbage h.num_irred h.num_redundant wvec0
          R_occ)) m0 := by
    unfold SlOuterRest SlHdrBox; rw [slH_self, slHdr_self]; exact sl_perm10_to_outer hm0
  have hm0_pre : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.work_stk2 occ0 ⋆
      (array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl0 ⋆ array (t := i32) h.arena ar0 ⋆
        array (t := i32) h.watch_stk wstk0 ⋆ F hp h ⋆ R)) m0 := by
    framecalc using hm0
  have hent_C := ha0.entails cref.toNat href0 hng0
  have hcv_lm : 2 * h.cur_vars.toNat ≤ lm.length :=
    hok0.lm_len.symm ▸ Nat.mul_le_mul_left 2 hok0.cur_vars_le
  have harc := hok0.arena_cap_lt; have hwc := hok0.wcap_lt; have hal := hok0.arena_len_le
  unfold dimacsBound at harc hwc
  unfold Func.wp
  rw [slBodySlice_eq hp cref sz scan_lit check_bins]
  refine sl_body_slice_wp Γ hok0 hdw0 hscan_lt hm0_pre hret_same
    fun off_s steps0 end_s hoff_eq hoff_le hend_le hsz_sub => ?_
  have hj := sl_jbrk_group_wp Γ F hF (m0 := m0) (Q := Q) (X := X) (occ0 := occ0)
    (outerLoopSub := fun Js =>
      slOuterLoopSlice h.watch_stk off_s steps0 end_s Js
        (fun Jlp steps res w0 p1 q1 =>
          slBinGroupExpr h.lit_mark steps p1 q1 w0 scan_lit res check_bins Js.1 Jlp.1)
        (fun Jlp steps q res w0 p1 =>
          slOccBranchSlice cref h.arena h.watch_stk end_s Js Jlp steps q res w0 p1
            fun cr p2 steps1 chdr dsz =>
              slOccScanExpr hp h.arena h.lit_mark h.values h.watch_stk steps1 p2 q res w0 cr
                chdr dsz Js.1 Jlp.1))
    hdw0 hscan_lt hoff_eq hend_le hsz_sub
    (fun Jbrk hBrk => ?_)
    (fun r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' occ' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        hm' =>
      hQ r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' occ' m' h1 h2 h3 h4 h5 h6 h7 h8
        h9 h10 h11 hm')
  · exact Eq.mp (congrFun (congrArg (wp Γ Q X) (by rfl)) m0) hj
  · refine sl_outer_loop_slice_wp (Γ := Γ) (F := F) (Q := Q) (X := X)
      (steps0 := steps0) (Jbrk := Jbrk)
      hok0 ha0 hdw0 hnd0 hsrch0 hng0 hscan_lt hoff_eq hoff_le hend_le hsz_sub hm0_box hBrk
      (fun Jlp steps p q res w0 ag_p ni_p nr_p fl_p ar_p wstk_s m_s hot_lt hent_bin hres_p hms
          hB hL =>
        sl_bin_group_wp
          (R_bin := array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl_p ⋆
            array (t := i32) h.arena ar_p ⋆ array (t := i32) h.watch_stk wstk_s ⋆
            SlHdrBox F hp h ag_p h.wusable h.ant_sz ni_p nr_p wvec0 R_occ)
          hcv_lm hcb_mem hlm_iff hent_C hot_lt hent_bin hres_p
          (by unfold SlOuterRest at hms; exact sl_perm_bin hms) hB hL)
      (fun Jlp steps p q res w0 ag_p ni_p nr_p fl_p ar_p wstk_p mp hp_lt hp1 hq1 hflag
          ⟨hp_ws, hw0_eq, hinv_p, hres_p, hmp⟩ hL => ?_)
    subst hw0_eq
    have hok_p := sl_ok_to_base hinv_p.1
    have hws_p : wstk_p.length = h.wcap.toNat := by simpa using hok_p.wstk_len
    have har_p : ar_p.length = h.arena_cap.toNat := by simpa using hok_p.ar_len
    obtain ⟨hp1_lt, hocc_fn⟩ := sl_occ_info hinv_p hp_lt hp_ws hflag
    have hp1_ws : p.toNat + 1 < wstk_p.length := by rw [hws_p]; omega
    obtain ⟨_, hcr_mem, hinv_skip, hq1_ws, hinv_push⟩ := hocc_fn hp1_ws
    have hp2 : (p + 1 + 1).toNat = p.toNat + 2 := by rw [BitVec.toNat_add, hp1]; simp; omega
    have hq2 : (q + 2).toNat = q.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
    have hwf_cr := hinv_p.2.1.refs_wf (wstk_p[p.toNat + 1]'hp1_ws).toNat hcr_mem
    simp only [slH_arena_len] at hwf_cr
    have hcr_ar : (wstk_p[p.toNat + 1]'hp1_ws).toNat < ar_p.length := by rw [har_p]; omega
    have hcr2_ar : (wstk_p[p.toNat + 1]'hp1_ws).toNat + 2 < ar_p.length := by rw [har_p]; omega
    have hmp_ob : (array (t := i32) h.arena ar_p ⋆ array (t := i32) h.watch_stk wstk_p ⋆
        SlOuterRest F hp h vals lm fl_p ag_p ni_p nr_p wvec0 R_occ) mp := sl_perm_ob_in hmp
    have hp1_ws' : (p + 1).toNat < wstk_p.length := by rw [hp1]; exact hp1_ws
    have hcr_ar' : (wstk_p[(p + 1).toNat]'hp1_ws').toNat < ar_p.length := by
      simp only [hp1]; exact hcr_ar
    have hcr2_ar' : (wstk_p[(p + 1).toNat]'hp1_ws').toNat + 2 < ar_p.length := by
      simp only [hp1]; exact hcr2_ar
    refine sl_occ_branch_wp (Jbrk := Jbrk) (Jlp := Jlp)
      (hp1 ▸ hp1_lt) hp1_ws' hq1_ws hq1 (hws_p ▸ hwc) (har_p ▸ harc)
      hcr_ar' hcr2_ar' hmp_ob
      (hL _ mp (by dsimp only; omega)
        ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, by rw [hp2]; exact hinv_skip, hres_p, hmp⟩)
      (fun m' hm' => hL _ m' (by dsimp only; omega)
        ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _,
          by simp only [hp1]; rw [hp2, hq2]; exact hinv_push, hres_p, sl_perm_ob_out hm'⟩)
      (fun hc_ng hne_cr => ?_)
    simp only [hp1] at hc_ng hne_cr ⊢
    have hdsz_eq : (ar_p[(wstk_p[p.toNat + 1]'hp1_ws).toNat + 2]'hcr2_ar).toNat =
        arenaClauseSize ar_p (wstk_p[p.toNat + 1]'hp1_ws).toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
    exact sl_occ_scan_wp hF hMarkRem hDec (R := R_occ) (steps := steps)
      hvs href0 hlm_iff hinv_p hinv_skip hinv_push hres_p
      hp2 hq1 hq2 hq1_ws hcr_mem (sl_ng_of_and hcr_ar hc_ng)
      (fun heq => hne_cr (BitVec.eq_of_toNat_eq heq)) hcr_ar hdsz_eq
      (by rw [har_p, hdsz_eq]; omega)
      (by unfold SlOuterRest at hmp_ob; exact sl_perm_ob_full hmp_ob)
      (fun xs m' ⟨ag_b, ni_b, nr_b, fl_b, ar_b, wstk_b, hinv_b, hr_b, hmb⟩ =>
        hBrk xs m' ⟨ag_b, ni_b, nr_b, fl_b, ar_b, wstk_b, hinv_b, hr_b,
          by unfold SlOuterRest; exact sl_perm_full_outer hmb⟩)
      (fun xs m' hdec ⟨ag', ni', nr', fl', ar', wstk', hinv', hr', hm'⟩ =>
        hL xs m' hdec ⟨ag', ni', nr', fl', ar', wstk', hinv', hr',
          by unfold SlOuterRest; exact sl_perm_full_outer hm'⟩)

/-- Canonical `Spec.Forward.forwardScanLiteralSpec` WP soundness proof for
`kissat_forward_scan_literal`. -/
public theorem kissat_forward_scan_literal_wp (Γ : Env)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardScanLiteralSpec a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vals, lm, fl, ar, wvec, wstk, occ, R, hok, hvs, ha, hdw, hnd, hsrch, href, hng, hsz,
      hsl, hcb, hlm, hm, hQ⟩
  exact kissat_forward_scan_literal_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec)
    (hp, cref, sz, scan_lit, check_bins, ()) m Q X
    ⟨h, F_cur, vals, lm, fl, ar, wvec, wstk, occ, R, hok, hvs, ha, hdw, hnd, hsrch, href, hng, hsz,
      hsl, hcb, hlm, by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' occ' m' hok' ha' hdw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr hm' =>
        hQ r ag' wu' asz' ni' nr' fl' ar' wvec' wstk' occ' m' hok' ha' hdw' hnd' hrefs' hsrch' hhdr'
          hng' hsz' hlits' hr (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
