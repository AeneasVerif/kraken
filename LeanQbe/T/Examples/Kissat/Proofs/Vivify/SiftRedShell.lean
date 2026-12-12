/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SiftRedLoop1
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# `mode = 10#64` Knuth Shell Sort & Merge Sort for `kissat_vivify_sort_sift`
(`Proofs.Vivify.SiftRedShell`)

Implements the AST abbreviations and WP soundness proofs (`red_k_cmp_wp`, `sift_red_shell_wp`,
`sift_red_merge_wp`) for the `mode = 10#64` lexicographic `tarjan_reach` sorts over `h.red_refs`.

`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
`set_option framecalc.foldPk true`, zero `public section`, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

c0_subexpr! redMergeSub from kissat_vivify_sort_sift_body at
  [to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF, to_jnz, jnzT]
private c0_subexpr! redMergeWSub from redMergeSub at [to_group]
private c0_subexpr! redMergeCmpSub from redMergeSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_group, body 0,
    to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr! redMergeEqVivSub from redMergeCmpSub at
  [to_group, entry, to_group, body 0]

/-! ## 1. Pure Helpers and Memory Framing -/

private theorem sh_knuth_gap_step {bn g : BitVec 64}
    (hlt : g.toNat < (bn / 3#64).toNat) :
    (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 ∧
    (g * 3#64 + 1#64).toNat ≤ bn.toNat := by
  have hdiv : (bn / 3#64).toNat = bn.toNat / 3 := bv64_udiv3_toNat bn
  have hbn_lt : bn.toNat < 2 ^ 64 := bn.isLt
  have hbv : (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 :=
    bv64_knuth_step_toNat (by pruned_omega)
  exact ⟨hbv, by pruned_omega⟩

private theorem sh_nlits_le {h : FullHdr} {nlits : BitVec 64} {cnt : List (BitVec 32)}
    (hnlits : nlits = BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat))
    (hcv_bd : h.cur_vars.toNat < 2 * 2 ^ 28) (hcv_tr : 2 * h.cur_vars.toNat ≤ cnt.length) :
    nlits.toNat ≤ cnt.length := by
  have hshl : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := by bv_arith
  rw [hnlits, BitVec.ofNat_toNat, BitVec.setWidth_eq, hshl]
  exact hcv_tr

private abbrev RedMem2 (h : FullHdr) (vs : ArrVals)
    (rr scr : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr

private abbrev RedNoRr (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (scr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ array (t := i32) h.scratch_buf scr ⋆ R

private abbrev RedNoScr (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (rr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ array (t := i32) h.red_refs rr ⋆ R

section RedFrame
variable {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {rr scr : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem redMem2_ar (hm : (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m) :
    (array (t := i32) h.arena vs.arena ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ array (t := i32) h.red_refs rr ⋆
      array (t := i32) h.scratch_buf scr ⋆ R)) m := by
  dsimp only [RedMem2] at hm; framecalc using hm

private theorem redMem2_cnt (hm : (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m) :
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ (Eq (h.At hp) ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) h.scratch_buf scr ⋆ R)) m := by
  dsimp only [RedMem2] at hm; framecalc using hm

private theorem redMem2_rr (hm : (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m) :
    (array (t := i32) h.red_refs rr ⋆ RedNoRr h hp vs scr R) m := by
  dsimp only [RedMem2, RedNoRr] at hm ⊢; framecalc using hm

private theorem redMem2_of_rr (hm : (array (t := i32) h.red_refs rr ⋆ RedNoRr h hp vs scr R) m) :
    (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m := by
  dsimp only [RedMem2, RedNoRr] at hm ⊢; framecalc using hm

private theorem redMem2_scr (hm : (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m) :
    (array (t := i32) h.scratch_buf scr ⋆ RedNoScr h hp vs rr R) m := by
  dsimp only [RedMem2, RedNoScr] at hm ⊢; framecalc using hm

private theorem redMem2_of_scr
    (hm : (array (t := i32) h.scratch_buf scr ⋆ RedNoScr h hp vs rr R) m) :
    (Eq (h.At hp) ⋆ RedMem2 h vs rr scr ⋆ R) m := by
  dsimp only [RedMem2, RedNoScr] at hm ⊢; framecalc using hm

end RedFrame

private def RefsSliceOk (ar : List (BitVec 32)) (al : Nat)
    (xs : List (BitVec 32)) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → (xs[j]?.getD 0#32).toNat ∈ arenaClauseRefs ar al

private theorem refsSliceOk_set {ar : List (BitVec 32)} {al : Nat}
    {xs : List (BitVec 32)} {lo dst : Nat} {v : BitVec 32}
    (hprev : RefsSliceOk ar al xs lo dst) (hlo : lo ≤ dst) (hdst : dst < xs.length)
    (hv : v.toNat ∈ arenaClauseRefs ar al) :
    RefsSliceOk ar al (xs.set dst v) lo (dst + 1) := by
  intro j hj1 hj2
  by_cases hjd : j = dst
  · subst hjd; rw [List.getElem?_set_self hdst, Option.getD_some]; exact hv
  · rw [List.getElem?_set_ne (Ne.symm hjd)]; exact hprev j hj1 (by pruned_omega)

/-- Discharge the shared `!decided` tie-breaker (`psz > sz ∨ (psz == sz ∧ (a < b ∨ ...))`). -/
private theorem red_tie_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {Jpw2 : Cont [.bool]} {pw dec : Bool} {psz sz a b pcr cr : BitVec 32}
    (hJpw2 : ∀ x : Bool, Jpw2 (x, ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd =>
        Expr.jump Jpw2 (.var pd.1, ())) Blocks.nil) fun Jd =>
      Expr.jnz (.var dec) (Expr.jump Jd.1 (.var pw, ()))
        (Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd2 =>
          Expr.jump Jd.1 (.var pd2.1, ())) Blocks.nil) fun Jd2 =>
        qC32 .ugt (.var psz) (.var sz) fun pg => Expr.jnz (.var pg.1)
          (Expr.jump Jd2.1 (.imm true, ()))
          (Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd3 =>
            Expr.jump Jd2.1 (.var pd3.1, ())) Blocks.nil) fun Jd3 =>
          qC32 .eq (.var psz) (.var sz) fun pe => Expr.jnz (.var pe.1)
            (qC32 .ult (.var a) (.var b) fun pa => Expr.jnz (.var pa.1)
              (Expr.jump Jd3.1 (.imm true, ()))
              (qC32 .eq (.var a) (.var b) fun pe2 => Expr.jnz (.var pe2.1)
                (qC32 .ule (.var pcr) (.var cr) fun pc => Expr.jnz (.var pc.1)
                  (Expr.jump Jd3.1 (.imm true, ()))
                  (Expr.jump Jd3.1 (.var pw, ())))
                (Expr.jump Jd3.1 (.var pw, ()))))
            (Expr.jump Jd3.1 (.var pw, ()))))) m := by
  refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x) (fun _ m3 => m3 = m)
    (fun _ x m3 hm3 => by subst m3; rw [Blocks.get_here, wp_jump]; exact hJpw2 x) fun Jd hJd => ?_
  refine bv_jnz_any (by rw [wp_jump]; exact hJd pw m rfl) ?_
  refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x) (fun _ m4 => m4 = m)
    (fun _ x m4 hm4 => by subst m4; rw [Blocks.get_here, wp_jump]; exact hJd x m rfl)
    fun Jd2 hJd2 => ?_
  refine bv_cmp32_jnz (by rw [wp_jump]; exact hJd2 true m rfl) ?_
  refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x) (fun _ m5 => m5 = m)
    (fun _ x m5 hm5 => by subst m5; rw [Blocks.get_here, wp_jump]; exact hJd2 x m rfl)
    fun Jd3 hJd3 => ?_
  have ht : wp Γ Q X (.jump Jd3 (.imm true, ())) m := by rw [wp_jump]; exact hJd3 true m rfl
  have hp : wp Γ Q X (.jump Jd3 (.var pw, ())) m := by rw [wp_jump]; exact hJd3 pw m rfl
  exact bv_cmp32_jnz (bv_cmp32_jnz ht (bv_cmp32_jnz (bv_cmp32_jnz ht hp) hp)) hp

/-! ## 2. Inner Lexicographic Guard Comparison (`redKCmpAst` + `red_k_cmp_wp`) -/

public noncomputable abbrev shTarjan (h : FullHdr) (nlits : BitVec 64) (x : Arg Val i32)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => k p.1) Blocks.nil) fun J =>
  qZ32 x fun p1 =>
  qL (OpCode.cmp .ult i64 Ty.bool rfl) (.var p1.1, .var nlits, ()) fun p2 =>
  Expr.jnz (.var p2.1)
    (qZ32 x fun p3 => qM64 (.var p3.1) (.imm 4) fun p4 =>
    qA64 (.var h.tarjan_reach) (.var p4.1) fun p5 =>
    Expr.load i32 (.var p5.1) fun ld => Expr.jump J.1 (.var ld, ()))
    (Expr.jump J.1 (.imm 0, ()))

public noncomputable abbrev shAnd1048576 (a : Arg Val i32)
    (k : Val .bool → Expr Val Cont []) : Expr Val Cont [] :=
  qL (OpCode.and i32) (a, .imm 1048576, ()) fun p =>
  qC32 .ne (.var p.1) (.imm 0) fun p1 => k p1.1

private theorem red_k_scan_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {nlits : BitVec 64} {ar cnt : List (BitVec 32)}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64} {pcr cr psz sz : BitVec 32}
    {a0 b0 k0 : Arg Val i32}
    {eT eF : BitVec 32 → BitVec 32 → Tup Val [i32, i32, i32] → Expr Val Cont []}
    {eExit : Tup Val [i32, i32, i32] → Expr Val Cont []}
    (hmAr : (array (t := i32) h.arena ar ⋆ R1) m)
    (hmCnt : (array (t := i32) h.tarjan_reach cnt ⋆ R2) m)
    (hnl_le : nlits.toNat ≤ cnt.length)
    (hpcr_end : pcr.toNat + 3 + psz.toNat ≤ ar.length)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ ar.length)
    (hk0 : k0.val.toNat ≤ psz.toNat)
    (hT : ∀ a b st, wp Γ Q X (eT a b st) m)
    (hF : ∀ a b st, wp Γ Q X (eF a b st) m)
    (hExit : ∀ st, wp Γ Q X (eExit st) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, i32]]) (fun Jk => Blocks.cons (fun st =>
        qC32 .ult (.var st.2.2.1) (.var psz) fun q1 => Expr.jnz (.var q1.1)
          (qC32 .ult (.var st.2.2.1) (.var sz) fun q2 => Expr.jnz (.var q2.1)
            (qZ32 (.var pcr) fun r0 => qA64 (.var r0.1) (.imm 3) fun r1 =>
            qZ32 (.var st.2.2.1) fun r2 => qA64 (.var r1.1) (.var r2.1) fun r3 =>
            qM64 (.var r3.1) (.imm 4) fun r4 => qA64 (.var h.arena) (.var r4.1) fun r5 =>
            Expr.load i32 (.var r5.1) fun a =>
            qZ32 (.var cr) fun s0 => qA64 (.var s0.1) (.imm 3) fun s1 =>
            qZ32 (.var st.2.2.1) fun s2 => qA64 (.var s1.1) (.var s2.1) fun s3 =>
            qM64 (.var s3.1) (.imm 4) fun s4 => qA64 (.var h.arena) (.var s4.1) fun s5 =>
            Expr.load i32 (.var s5.1) fun b =>
            shTarjan h nlits (.var a) fun pu =>
            shTarjan h nlits (.var b) fun cu =>
            qC32 .ult (.var pu) (.var cu) fun q3 => Expr.jnz (.var q3.1)
              (eT a b st)
              (qC32 .ugt (.var pu) (.var cu) fun q4 => Expr.jnz (.var q4.1)
                (eF a b st)
                (qA32 (.var st.2.2.1) (.imm 1) fun kn =>
                Expr.jump Jk.1 (.var a, .var b, .var kn.1, ()))))
            (eExit st))
          (eExit st)) Blocks.nil) fun Jk =>
      Expr.jump Jk.1 (a0, b0, k0, ())) m := by
  refine wp_while_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => psz.toNat - st.2.2.toNat)
    (fun (_, _, k) mk => mk = m ∧ k.toNat ≤ psz.toNat)
    (fun _ hJk => by rw [wp_jump]; exact hJk (a0.val, b0.val, k0.val) m ⟨rfl, hk0⟩)
    fun _ ⟨a, b, k⟩ mk ⟨hmk, hk_le⟩ hLk => ?_
  subst mk; rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hk_p => ?_) (fun _ => hExit (a, b, k, ()))
  refine bv_jnz_ult (fun hk_c => ?_) (fun _ => hExit (a, b, k, ()))
  refine bv_load_ar3_j hmAr (by pruned_omega) ?_
  refine bv_load_ar3_j hmAr (by pruned_omega) ?_
  dsimp only [shTarjan]
  refine bv_tarjan_join _ hmCnt hnl_le _ fun pu => ?_
  refine bv_tarjan_join _ hmCnt hnl_le _ fun cu => ?_
  refine bv_cmp32_jnz (hT _ _ (a, b, k, ())) (bv_cmp32_jnz (hF _ _ (a, b, k, ())) ?_)
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_arith
  rw [wp_let_add_eq, wp_jump]
  exact hLk (_, _, k + 1#32) m (by dsimp only; rw [hk1]; pruned_omega)
    ⟨rfl, by rw [hk1]; pruned_omega⟩

@[expose] public noncomputable def redKCmpAst (h : FullHdr) (nlits : BitVec 64)
    (B L : Cont [i64]) (pv0 v0 : Bool) (psz sz pcr cr : BitVec 32)
    (sj pj : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun ppw =>
    Expr.jnz (.var ppw.1)
      (Expr.jump B (.var sj, ()))
      (qM64 (.var sj) (.imm 4) fun p1 => qA64 (.var h.red_refs) (.var p1.1) fun p2 =>
      Expr.store (t := i32) (.var pcr) (.var p2.1) (Expr.jump L (.var pj, ())))) Blocks.nil)
    fun Jpw =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun ppw2 =>
      Expr.jump Jpw.1 (.var ppw2.1, ())) Blocks.nil) fun Jpw2 =>
    Expr.let_ { sig := [.bool], code := OpCode.ofBool 32, args := (.var pv0, ()) } fun b0 =>
    Expr.let_ { sig := [.bool], code := OpCode.ofBool 32, args := (.var v0, ()) } fun b1 =>
    qC32 .eq (.var b0.1) (.var b1.1) fun beq => Expr.jnz (.var beq.1)
      (Expr.group (sig := [[.bool, i32, i32, i32, .bool]]) (fun _ => Blocks.cons (fun pk =>
        Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd =>
          Expr.jump Jpw2.1 (.var pd.1, ())) Blocks.nil) fun Jd =>
        Expr.jnz (.var pk.2.2.2.2.1) (Expr.jump Jd.1 (.var pk.1, ()))
          (Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd2 =>
            Expr.jump Jd.1 (.var pd2.1, ())) Blocks.nil) fun Jd2 =>
          qC32 .ugt (.var psz) (.var sz) fun pg => Expr.jnz (.var pg.1)
            (Expr.jump Jd2.1 (.imm true, ()))
            (Expr.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pd3 =>
              Expr.jump Jd2.1 (.var pd3.1, ())) Blocks.nil) fun Jd3 =>
            qC32 .eq (.var psz) (.var sz) fun pe => Expr.jnz (.var pe.1)
              (qC32 .ult (.var pk.2.1) (.var pk.2.2.1) fun pa => Expr.jnz (.var pa.1)
                (Expr.jump Jd3.1 (.imm true, ()))
                (qC32 .eq (.var pk.2.1) (.var pk.2.2.1) fun pe2 => Expr.jnz (.var pe2.1)
                  (qC32 .ule (.var pcr) (.var cr) fun pc => Expr.jnz (.var pc.1)
                    (Expr.jump Jd3.1 (.imm true, ()))
                    (Expr.jump Jd3.1 (.var pk.1, ())))
                  (Expr.jump Jd3.1 (.var pk.1, ()))))
              (Expr.jump Jd3.1 (.var pk.1, ()))))) Blocks.nil) fun Jkbrk =>
        Expr.group (sig := [[i32, i32, i32]]) (fun Jk => Blocks.cons (fun st =>
          qC32 .ult (.var st.2.2.1) (.var psz) fun q1 => Expr.jnz (.var q1.1)
            (qC32 .ult (.var st.2.2.1) (.var sz) fun q2 => Expr.jnz (.var q2.1)
              (qZ32 (.var pcr) fun r0 => qA64 (.var r0.1) (.imm 3) fun r1 =>
              qZ32 (.var st.2.2.1) fun r2 => qA64 (.var r1.1) (.var r2.1) fun r3 =>
              qM64 (.var r3.1) (.imm 4) fun r4 => qA64 (.var h.arena) (.var r4.1) fun r5 =>
              Expr.load i32 (.var r5.1) fun a =>
              qZ32 (.var cr) fun s0 => qA64 (.var s0.1) (.imm 3) fun s1 =>
              qZ32 (.var st.2.2.1) fun s2 => qA64 (.var s1.1) (.var s2.1) fun s3 =>
              qM64 (.var s3.1) (.imm 4) fun s4 => qA64 (.var h.arena) (.var s4.1) fun s5 =>
              Expr.load i32 (.var s5.1) fun b =>
              shTarjan h nlits (.var a) fun pu =>
              shTarjan h nlits (.var b) fun cu =>
              qC32 .ult (.var pu) (.var cu) fun q3 => Expr.jnz (.var q3.1)
                (Expr.jump Jkbrk.1 (.imm true, .var a, .var b, .var st.2.2.1, .imm true, ()))
                (qC32 .ugt (.var pu) (.var cu) fun q4 => Expr.jnz (.var q4.1)
                  (Expr.jump Jkbrk.1 (.imm false, .var a, .var b, .var st.2.2.1, .imm true, ()))
                  (qA32 (.var st.2.2.1) (.imm 1) fun kn =>
                  Expr.jump Jk.1 (.var a, .var b, .var kn.1, ()))))
              (Expr.jump Jkbrk.1
                (.imm false, .var st.1, .var st.2.1, .var st.2.2.1, .imm false, ())))
            (Expr.jump Jkbrk.1 (.imm false, .var st.1, .var st.2.1, .var st.2.2.1, .imm false, ())))
          Blocks.nil) fun Jk =>
        Expr.jump Jk.1 (.imm 4294967295, .imm 4294967295, .imm 0, ()))
      (Expr.jump Jpw2.1 (.imm false, ()))) Blocks.nil) fun Jelse =>
  Expr.jnz (.var pv0) (Expr.jump Jelse.1 ())
    (Expr.jnz (.var v0) (Expr.jump Jpw.1 (.imm true, ())) (Expr.jump Jelse.1 ()))

private theorem red_k_cmp_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {hp bn nlits : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {B L : Cont [i64]} {pv0 v0 : Bool} {psz sz pcr cr : BitVec 32} {sj pj : BitVec 64}
    (hnl_le : nlits.toNat ≤ vs.tarjan_reach.length)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsj_lt : sj.toNat < bn.toNat) (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hpcr_end : pcr.toNat + 3 + psz.toNat ≤ vs.arena.length)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ vs.arena.length)
    (hm : (Eq (h.At hp) ⋆ RedMem2 h vs vs.red_refs vs.scratch_buf ⋆ R) m)
    (hB : B (sj, ()) m)
    (hL : ∀ m',
      (Eq (h.At hp) ⋆ RedMem2 h vs (vs.red_refs.set sj.toNat pcr) vs.scratch_buf ⋆ R) m' →
      L (pj, ()) m') :
    wp Γ Q X (redKCmpAst h nlits B L pv0 v0 psz sz pcr cr sj pj) m := by
  dsimp only [redKCmpAst]
  refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ mp => mp = m) ?_ ?_
  · rintro _ pw mp hmp; subst mp; rw [Blocks.get_here]; dsimp only
    refine bv_jnz_any (by rw [wp_jump]; exact hB) ?_
    refine bv_store_u32 (redMem2_rr hm) (by pruned_omega) fun m' hm' => ?_
    rw [wp_jump]; exact hL m' (redMem2_of_rr hm')
  · intro Jpw hJpw
    refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
    · rintro _ _ m1 hm1; subst m1; rw [Blocks.get_here]
      refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ m2 => m2 = m)
        (fun _ x m2 hm2 => by subst m2; rw [Blocks.get_here, wp_jump]; exact hJpw x m rfl)
        fun Jpw2 hJpw2 => ?_
      rw [wp_let_ofBool_eq, wp_let_ofBool_eq]; dsimp only
      refine bv_cmp32_jnz ?_ (by rw [wp_jump]; exact hJpw2 false m rfl)
      refine wp_join_state (ts := [.bool, i32, i32, i32, .bool])
        (α := Bool × BitVec 32 × BitVec 32 × BitVec 32 × Bool)
        (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ())) (fun _ mk => mk = m) ?_ ?_
      · rintro _ ⟨pw, a, b, k, dec⟩ mk hmk; subst mk; rw [Blocks.get_here]; dsimp only
        exact red_tie_wp fun x => hJpw2 x m rfl
      · intro Jkbrk hJkbrk
        refine red_k_scan_wp (redMem2_ar hm) (redMem2_cnt hm) hnl_le hpcr_end hcr_end
          (Nat.zero_le _) ?_ ?_ ?_
        · intro a b st; rw [wp_jump]; exact hJkbrk (true, a, b, st.2.2.1, true) m rfl
        · intro a b st; rw [wp_jump]; exact hJkbrk (false, a, b, st.2.2.1, true) m rfl
        · intro st; rw [wp_jump]; exact hJkbrk (false, st.1, st.2.1, st.2.2.1, false) m rfl
    · intro Jelse hJelse
      have he : wp Γ Q X (.jump Jelse ()) m := by rw [wp_jump]; exact hJelse () m rfl
      exact bv_jnz_any he (bv_jnz_any (by rw [wp_jump]; exact hJpw true m rfl) he)

/-! ## 3. Knuth Shell Sort Outer Loops (`redShellAst` + `sift_red_shell_wp`) -/

@[expose] public noncomputable def redShellAst
    (h : FullHdr) (bn nlits : BitVec 64) : Expr Val Cont [] :=
  qL (OpCode.udiv 64) (.var bn, .imm 3, ()) fun pbn3 =>
  Expr.group (sig := [[i64]]) (fun Jg => Blocks.cons (fun pg =>
    qC64 .ult (.var pg.1) (.var pbn3.1) fun pq => Expr.jnz (.var pq.1)
      (qM64 (.var pg.1) (.imm 3) fun pm => qA64 (.var pm.1) (.imm 1) fun pn =>
      Expr.jump Jg.1 (.var pn.1, ()))
      (Expr.group (sig := [[i64]]) (fun Jsh => Blocks.cons (fun pgap =>
        qC64 .ugt (.var pgap.1) (.imm 0) fun pg0 => Expr.jnz (.var pg0.1)
          (Expr.group (sig := [[i64]]) (fun Jsi => Blocks.cons (fun psi =>
            qC64 .ult (.var psi.1) (.var bn) fun pbi => Expr.jnz (.var pbi.1)
              (qM64 (.var psi.1) (.imm 4) fun pr0 => qA64 (.var h.red_refs) (.var pr0.1) fun pr1 =>
              Expr.load i32 (.var pr1.1) fun cr =>
              qZ32 (.var cr) fun ps0 => qA64 (.var ps0.1) (.imm 2) fun ps1 =>
              qM64 (.var ps1.1) (.imm 4) fun ps2 => qA64 (.var h.arena) (.var ps2.1) fun ps3 =>
              Expr.load i32 (.var ps3.1) fun sz =>
              qZ32 (.var cr) fun pv1 => qM64 (.var pv1.1) (.imm 4) fun pv2 =>
              qA64 (.var h.arena) (.var pv2.1) fun pv3 =>
              Expr.load i32 (.var pv3.1) fun hcr =>
              shAnd1048576 (.var hcr) fun v0 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pjfin =>
                qM64 (.var pjfin.1) (.imm 4) fun pf0 =>
                qA64 (.var h.red_refs) (.var pf0.1) fun pf1 =>
                Expr.store (t := i32) (.var cr) (.var pf1.1)
                  (qA64 (.var psi.1) (.imm 1) fun psi1 => Expr.jump Jsi.1 (.var psi1.1, ())))
                Blocks.nil) fun Jbrk =>
              Expr.group (sig := [[i64]]) (fun Jsj => Blocks.cons (fun psj =>
                qC64 .uge (.var psj.1) (.var pgap.1) fun psjg => Expr.jnz (.var psjg.1)
                  (qL (OpCode.sub i64) (.var psj.1, .var pgap.1, ()) fun ppj =>
                  qM64 (.var ppj.1) (.imm 4) fun pp0 =>
                  qA64 (.var h.red_refs) (.var pp0.1) fun pp1 =>
                  Expr.load i32 (.var pp1.1) fun pcr =>
                  qZ32 (.var pcr) fun pp2 => qA64 (.var pp2.1) (.imm 2) fun pp3 =>
                  qM64 (.var pp3.1) (.imm 4) fun pp4 => qA64 (.var h.arena) (.var pp4.1) fun pp5 =>
                  Expr.load i32 (.var pp5.1) fun psz =>
                  qZ32 (.var pcr) fun ppv1 => qM64 (.var ppv1.1) (.imm 4) fun ppv2 =>
                  qA64 (.var h.arena) (.var ppv2.1) fun ppv3 =>
                  Expr.load i32 (.var ppv3.1) fun hpcr =>
                  shAnd1048576 (.var hpcr) fun pv0 =>
                  redKCmpAst h nlits Jbrk.1 Jsj.1 pv0 v0 psz sz pcr cr psj.1 ppj.1)
                  (Expr.jump Jbrk.1 (.var psj.1, ()))) Blocks.nil) fun Jsj =>
              Expr.jump Jsj.1 (.var psi.1, ()))
              (qL (OpCode.udiv 64) (.var pgap.1, .imm 3, ()) fun ng =>
              Expr.jump Jsh.1 (.var ng.1, ()))) Blocks.nil) fun Jsi =>
          Expr.jump Jsi.1 (.var pgap.1, ()))
          (Expr.ret ())) Blocks.nil) fun Jsh =>
      Expr.jump Jsh.1 (.var pg.1, ()))) Blocks.nil) fun Jg =>
  Expr.jump Jg.1 (.imm 1, ())

public theorem sift_red_shell_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp bn nlits : BitVec 64}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h1) (hcb : VivCapBounds h1)
    (hnlits : nlits = BitVec.ofNat 64 h1.cur_vars.toNat <<< (1 : Nat))
    (hlen1 : ArrLensOk h1 vivSortSiftArrs vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hbn_le : bn.toNat ≤ h1.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (hmem1 : ∀ k < bn.toNat, (vs1.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ RedMem h1 vs1 ⋆ R) m1)
    (hQ : ∀ rr' m', rr'.length = vs1.red_refs.length →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (Eq (h1.At hp) ⋆ RedMem h1 { vs1 with red_refs := rr' } ⋆ R) m' → Q () m') :
    wp Γ Q X (redShellAst h1 bn nlits) m1 := by
  have hrc_bd : h1.red_cap.toNat < 2 * dimacsBound := hcb.red_cap_lt
  have hmv_bd := hdb.max_vars_lt; have hcv_le := hdb.cur_vars_le
  have har_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
  have htr_len : vs1.tarjan_reach.length = 2 * h1.max_vars.toNat :=
    hlen1 .tarjan_reach (by decide)
  have hrr_len : vs1.red_refs.length = h1.red_cap.toNat := hlen1 .red_refs (by decide)
  have hal_le : h1.arena_len.toNat ≤ vs1.arena.length := har_len ▸ hdb.arena_len_le
  have hal_bd : h1.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hdb.arena_len_le hdb.arena_cap_lt
  have hnl_le : nlits.toNat ≤ vs1.tarjan_reach.length :=
    sh_nlits_le hnlits (by unfold dimacsBound at hmv_bd; pruned_omega) (by pruned_omega)
  let ShInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (k, rr) m =>
    k.toNat ≤ bn.toNat ∧ rr.length = vs1.red_refs.length ∧
    (∀ j < bn.toNat, (rr[j]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
    (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rr vs1.scratch_buf ⋆ R) m
  dsimp only [redShellAst]
  rw [wp_let_udiv_eq]; dsimp only [Arg.val]; refine ⟨by decide, ?_⟩
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun g => g)
    (fun g => (bn / 3#64).toNat - g.toNat)
    (fun g mg => 0 < g.toNat ∧ g.toNat ≤ bn.toNat ∧ mg = m1)
    (fun _ hLg => by rw [wp_jump]; exact hLg 1#64 m1 ⟨by decide, by bv_arith, rfl⟩)
    fun _ g mg ⟨hg_pos, hg_le, hmg⟩ hLg => ?_
  subst mg; rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hglt => ?_) (fun _ => ?_)
  · have hglt' : g.toNat < (bn / 3#64).toNat := by rwa [bv_OfNat_eq] at hglt
    have hstep := sh_knuth_gap_step hglt'
    rw [wp_let_mul_eq, wp_let_add_eq, wp_jump]
    exact hLg (g * 3#64 + 1#64) m1 (by rw [hstep.1]; pruned_omega)
      ⟨by rw [hstep.1]; pruned_omega, hstep.2, rfl⟩
  · refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
      (fun s => s.1) (fun s => s.1.toNat) ShInv
      (fun _ hLgap => by rw [wp_jump]; exact hLgap (g, vs1.red_refs) m1 ⟨hg_le, rfl, hmem1, hm1⟩)
      fun _ ⟨gap, rrG⟩ mg' ⟨hgap_le, hrrG_len, hrrG_mem, hmG⟩ hLgap => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ugt0 (fun hgap_pos => ?_) (hQ rrG mg' hrrG_len hrrG_mem hmG)
    refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
      (fun s => s.1) (fun s => bn.toNat - s.1.toNat)
      (fun (si, rrS) ms => gap.toNat ≤ si.toNat ∧ ShInv (si, rrS) ms)
      (fun _ hLsi => by
        rw [wp_jump]; exact hLsi (gap, rrG) mg' ⟨Nat.le_refl _, hgap_le, hrrG_len, hrrG_mem, hmG⟩)
      fun _ ⟨si, rrS⟩ ms ⟨hgap_si, hsi_le, hrrS_len, hrrS_mem, hmS⟩ hLsi => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hsi_lt => ?_) (fun _ => ?_)
    · have hsi_rr : si.toNat < rrS.length := by pruned_omega
      have hcr_mem := viv_rr_get_mem hsi_lt hsi_rr hrrS_mem
      have hcr_bd := viv_sort_cref_bounds ha1 hal_le hal_bd hcr_mem
      have hsi1 : (si + 1#64).toNat = si.toNat + 1 :=
        bv64_add1_toNat (by unfold dimacsBound at hrc_bd; pruned_omega)
      refine bv_load_u32 (redMem2_rr hmS) hsi_rr ?_
      refine bv_load_ar_off (off := 2) (redMem2_ar hmS) (by decide) (by pruned_omega) ?_
      dsimp only [shAnd1048576]
      refine bv_load_viv (redMem2_ar hmS) hcr_bd.2.2.1 fun v0 => ?_
      let JInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (sj, rrJ) mj =>
        sj.toNat < bn.toNat ∧ rrJ.length = vs1.red_refs.length ∧
        (∀ j < bn.toNat, (rrJ[j]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
        (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrJ vs1.scratch_buf ⋆ R) mj
      refine wp_join_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
        (fun s => s.1) JInv ?_ ?_
      · rintro _ ⟨sjF, rrF⟩ mf ⟨hsjF_lt, hrrF_len, hrrF_mem, hmF⟩
        rw [Blocks.get_here]; dsimp only
        have hsjF_rr : sjF.toNat < rrF.length := by pruned_omega
        refine bv_store_u32 (redMem2_rr hmF) hsjF_rr fun m' hm' => ?_
        rw [wp_let_add_eq, wp_jump]
        exact hLsi (si + 1#64, rrF.set sjF.toNat (rrS[si.toNat]'hsi_rr)) m'
          (by dsimp only; rw [hsi1]; pruned_omega)
          ⟨by rw [hsi1]; pruned_omega, by rw [hsi1]; pruned_omega, by simp [hrrF_len],
           viv_rr_set_mem hrrF_mem hsjF_rr hcr_mem, redMem2_of_rr hm'⟩
      · intro Jbrk hJbrk
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
          (fun s => s.1) (fun s => s.1.toNat) JInv
          (fun _ hLsj => by rw [wp_jump]; exact hLsj (si, rrS) ms ⟨hsi_lt, hrrS_len, hrrS_mem, hmS⟩)
          fun _ ⟨sj, rrJ⟩ mj ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩ hLsj => ?_
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_uge (fun hgp_sj => ?_)
          (fun _ => by rw [wp_jump]; exact hJbrk (sj, rrJ) mj ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩)
        have hpj_sub : (sj - gap).toNat = sj.toNat - gap.toNat := bv64_sub_toNat hgp_sj
        refine bv_sub_u64 ?_
        have hpj_lt : (sj - gap).toNat < bn.toNat := by rw [hpj_sub]; pruned_omega
        have hpj_rr : (sj - gap).toNat < rrJ.length := by pruned_omega
        have hpcr_mem := viv_rr_get_mem hpj_lt hpj_rr hrrJ_mem
        have hpcr_bd := viv_sort_cref_bounds ha1 hal_le hal_bd hpcr_mem
        refine bv_load_u32 (redMem2_rr hmJ) hpj_rr ?_
        refine bv_load_ar_off (off := 2) (redMem2_ar hmJ) (by decide) hpcr_bd.2.2.2.1 ?_
        dsimp only [shAnd1048576]
        refine bv_load_viv (redMem2_ar hmJ) hpcr_bd.2.2.1 fun pv0 => ?_
        refine red_k_cmp_wp (vs := { vs1 with red_refs := rrJ }) hnl_le (hrrJ_len.trans hrr_len)
          hsj_lt hbn_le (Nat.le_trans hpcr_bd.2.1 hal_le) (Nat.le_trans hcr_bd.2.1 hal_le)
          hmJ (hJbrk (sj, rrJ) mj ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩) fun m' hm' => ?_
        exact hLsj (sj - gap, rrJ.set sj.toNat (rrJ[(sj - gap).toNat]'hpj_rr)) m'
          (by dsimp only; rw [hpj_sub]; pruned_omega)
          ⟨hpj_lt, by simp [hrrJ_len],
           viv_rr_set_mem hrrJ_mem (by pruned_omega) hpcr_mem, hm'⟩
    · have hdiv := viv_knuth_gap_div3 hgap_pos
      rw [wp_let_udiv_eq]; dsimp only [Arg.val]; refine ⟨by decide, ?_⟩
      rw [wp_jump]
      exact hLgap (gap / 3#64, rrS) ms (by dsimp only; exact hdiv)
        ⟨by pruned_omega, hrrS_len, hrrS_mem, hmS⟩

/-! ## 4. Bottom-Up O(N log N) Merge Sort (`redMergeSub` + `sift_red_merge_wp`) -/

private theorem red_join_dec {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {J : Cont [.bool, i32, i32, .bool]}
    {entry : Tup Cont [[.bool, i32, i32, .bool]] → Expr Val Cont []}
    (hJ : ∀ pw a b dec, J (pw, a, b, dec, ()) m)
    (he : ∀ J1 : Cont [.bool, i32, i32, .bool],
      (∀ pw a b dec, wp Γ Q X (.jump J1 (.var pw, .var a, .var b, .var dec, ())) m) →
      wp Γ Q X (entry (J1, ())) m) :
    wp Γ Q X (.group (sig := [[.bool, i32, i32, .bool]])
      (fun _ => Blocks.cons (fun st =>
        .jump J (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2.1, ()))
        Blocks.nil) entry) m :=
  wp_join_state (ts := [.bool, i32, i32, .bool]) (α := Bool × BitVec 32 × BitVec 32 × Bool)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) (fun _ mk => mk = m)
    (fun _ ⟨pw, a, b, dec⟩ mk hmk => by
      subst mk; rw [Blocks.get_here, wp_jump]; exact hJ pw a b dec)
    (fun J1 hJ1 => he J1 fun pw a b dec => by rw [wp_jump]; exact hJ1 (pw, a, b, dec) m rfl)

private theorem red_merge_eqviv_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h1 : FullHdr} {nlits : BitVec 64} {ar cnt : List (BitVec 32)}
    {Frame : Mem 64 → Prop} {mM : Mem 64}
    {pcr cr psz sz : BitVec 32} {pv0 v0 : Bool} {Jpw : Cont [.bool]}
    (hnl_le : nlits.toNat ≤ cnt.length)
    (hpcr_end : pcr.toNat + 3 + psz.toNat ≤ ar.length)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ ar.length)
    (hmM : (array (t := i32) h1.arena ar ⋆ (array (t := i32) h1.tarjan_reach cnt ⋆ Frame)) mM)
    (hJpw : ∀ b m', m' = mM → Jpw (b, ()) m') :
    wp Γ Q X (redMergeEqVivSub h1.arena h1.tarjan_reach nlits pcr cr psz sz pv0 v0 (Jpw, ()))
      mM := by
  dsimp only [redMergeEqVivSub]
  have hmCnt : (array (t := i32) h1.tarjan_reach cnt ⋆ (array (t := i32) h1.arena ar ⋆ Frame)) mM :=
    by framecalc using hmM
  refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ m2 => m2 = mM)
    (fun _ x m2 hm2 => by subst m2; rw [Blocks.get_here, wp_jump]; exact hJpw x mM rfl)
    fun Jpw2 hJpw2 => ?_
  rw [wp_let_ofBool_eq, wp_let_ofBool_eq]; dsimp only
  refine bv_cmp32_jnz ?_ (by rw [wp_jump]; exact hJpw2 false mM rfl)
  refine wp_join_state (ts := [.bool, i32, i32, .bool])
    (α := Bool × BitVec 32 × BitVec 32 × Bool)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) (fun _ mk => mk = mM)
    (fun _ ⟨pw, a, b, dec⟩ mk hmk => by
      subst mk; rw [Blocks.get_here]; dsimp only
      exact red_tie_wp fun x => hJpw2 x mM rfl)
    fun Jdec hJdec => ?_
  refine bv_jnz_ugt0 (fun hpsz_pos => ?_)
    (by rw [wp_jump]; exact hJdec (false, 0xFFFFFFFF#32, 0xFFFFFFFF#32, false) mM rfl)
  refine bv_jnz_ugt0 (fun hsz_pos => ?_)
    (by rw [wp_jump]; exact hJdec (false, 0xFFFFFFFF#32, 0xFFFFFFFF#32, false) mM rfl)
  refine bv_load_ar_off (off := 3) hmM (by decide) (by pruned_omega) ?_
  refine bv_load_ar_off (off := 3) hmM (by decide) (by pruned_omega) ?_
  refine bv_tarjan_join _ hmCnt hnl_le _ fun pu0 => ?_
  refine bv_tarjan_join _ hmCnt hnl_le _ fun cu0 => ?_
  refine red_join_dec (fun pw a b dec => hJdec (pw, a, b, dec) mM rfl) fun Jdec1 hJdec1 => ?_
  refine bv_cmp32_jnz (hJdec1 true _ _ true) ?_
  refine red_join_dec (fun pw a b dec => by
      have := hJdec1 pw a b dec; rwa [wp_jump] at this) fun Jdec2 hJdec2 => ?_
  refine bv_cmp32_jnz (hJdec2 false _ _ true) ?_
  refine wp_join_state (ts := [.bool, i32, i32, .bool, i32])
    (α := Bool × BitVec 32 × BitVec 32 × Bool × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ())) (fun _ mk => mk = mM)
    (fun _ ⟨pw, a, b, dec, _k⟩ mk hmk => by
      subst mk; rw [Blocks.get_here]; exact hJdec2 pw a b dec)
    fun Jkbrk hJkbrk => ?_
  refine red_k_scan_wp hmM hmCnt hnl_le hpcr_end hcr_end ?_ ?_ ?_ ?_
  · dsimp only [Arg.val]; bv_arith
  · intro a b st; rw [wp_jump]; exact hJkbrk (true, a, b, true, st.2.2.1) mM rfl
  · intro a b st; rw [wp_jump]; exact hJkbrk (false, a, b, true, st.2.2.1) mM rfl
  · intro st; rw [wp_jump]; exact hJkbrk (false, st.1, st.2.1, false, st.2.2.1) mM rfl

private theorem red_merge_cmp_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp bn nlits : BitVec 64}
    {vs1 : ArrVals} {rrL scrM : List (BitVec 32)} {R : Mem 64 → Prop} {mM : Mem 64}
    {Lm : Cont [i64, i64, i64]} {lo mid hi : Nat} {i0 i1 dst : BitVec 64}
    (hdb : DenseHdrBounds h1) (hcb : VivCapBounds h1)
    (hnl_le : nlits.toNat ≤ vs1.tarjan_reach.length)
    (hlen1 : ArrLensOk h1 vivSortSiftArrs vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hbn_le : bn.toNat ≤ h1.red_cap.toNat) (hbn_sc : bn.toNat ≤ h1.scratch_cap.toNat)
    (hrrL_len : rrL.length = vs1.red_refs.length)
    (hscrM_len : scrM.length = vs1.scratch_buf.length)
    (hi0_lo : lo ≤ i0.toNat) (hi0_lt : i0.toNat < mid)
    (hi1_mid : mid ≤ i1.toNat) (hi1_lt : i1.toNat < hi)
    (hhi_le : hi ≤ bn.toNat)
    (hdst_inv : dst.toNat + (mid - i0.toNat) + (hi - i1.toNat) = hi)
    (hrrL_mem : ∀ k < bn.toNat, (rrL[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hscrM_mem : RefsSliceOk vs1.arena h1.arena_len.toNat scrM lo dst.toNat)
    (hmM : (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scrM ⋆ R) mM)
    (hLm : ∀ i0' i1' dst' scrM' m',
      hi - dst'.toNat < hi - dst.toNat →
      lo ≤ i0'.toNat ∧ i0'.toNat ≤ mid ∧ mid ≤ i1'.toNat ∧ i1'.toNat ≤ hi ∧
      dst'.toNat + (mid - i0'.toNat) + (hi - i1'.toNat) = hi ∧
      scrM'.length = vs1.scratch_buf.length ∧
      RefsSliceOk vs1.arena h1.arena_len.toNat scrM' lo dst'.toNat ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scrM' ⋆ R) m' →
      Lm (i0', i1', dst', ()) m') :
    wp Γ Q X (redMergeCmpSub h1.red_refs h1.arena h1.tarjan_reach nlits h1.scratch_buf
      (Lm, ()) i0 i1 dst) mM := by
  dsimp only [redMergeCmpSub]
  have hrc_bd := hcb.red_cap_lt; have hsc_bd := hcb.scratch_cap_lt
  have har_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
  have hrr_cap : vs1.red_refs.length = h1.red_cap.toNat := hlen1 .red_refs (by decide)
  have hsc_cap : vs1.scratch_buf.length = h1.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  have hal_le : h1.arena_len.toNat ≤ vs1.arena.length := har_len ▸ hdb.arena_len_le
  have hal_bd : h1.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hdb.arena_len_le hdb.arena_cap_lt
  have hi0_rr : i0.toNat < rrL.length := by pruned_omega
  have hi1_rr : i1.toNat < rrL.length := by pruned_omega
  have hdst_lo : lo ≤ dst.toNat := by pruned_omega
  have hdst_sc : dst.toNat < scrM.length := by pruned_omega
  have hpcr_mem := viv_rr_get_mem (by pruned_omega : i0.toNat < bn.toNat) hi0_rr hrrL_mem
  have hcr_mem := viv_rr_get_mem (by pruned_omega : i1.toNat < bn.toNat) hi1_rr hrrL_mem
  have hpcr_bd := viv_sort_cref_bounds ha1 hal_le hal_bd hpcr_mem
  have hcr_bd := viv_sort_cref_bounds ha1 hal_le hal_bd hcr_mem
  have hi0_1 : (i0 + 1#64).toNat = i0.toNat + 1 :=
    bv64_add1_toNat (by unfold dimacsBound at hrc_bd; pruned_omega)
  have hi1_1 : (i1 + 1#64).toNat = i1.toNat + 1 :=
    bv64_add1_toNat (by unfold dimacsBound at hrc_bd; pruned_omega)
  have hdst_1 : (dst + 1#64).toNat = dst.toNat + 1 :=
    bv64_add1_toNat (by unfold dimacsBound at hsc_bd; pruned_omega)
  refine bv_load_u32 (redMem2_rr hmM) hi0_rr ?_
  refine bv_load_u32 (redMem2_rr hmM) hi1_rr ?_
  refine bv_load_ar_off (off := 2) (redMem2_ar hmM) (by decide) (by pruned_omega) ?_
  refine bv_load_ar_off (off := 2) (redMem2_ar hmM) (by decide) (by pruned_omega) ?_
  refine bv_load_viv (redMem2_ar hmM) hpcr_bd.2.2.1 fun pv0 => ?_
  refine bv_load_viv (redMem2_ar hmM) hcr_bd.2.2.1 fun v0 => ?_
  refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ mp => mp = mM) ?_ ?_
  · rintro _ pw mp hmp; subst mp; rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
      (fun st => (st.1, st.2.1, ()))
      (fun (i0', i1', scrM') m' =>
        lo ≤ i0'.toNat ∧ i0'.toNat ≤ mid ∧ mid ≤ i1'.toNat ∧ i1'.toNat ≤ hi ∧
        (dst.toNat + 1) + (mid - i0'.toNat) + (hi - i1'.toNat) = hi ∧
        scrM'.length = vs1.scratch_buf.length ∧
        RefsSliceOk vs1.arena h1.arena_len.toNat scrM' lo (dst.toNat + 1) ∧
        (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scrM' ⋆ R) m')
      (fun _ ⟨i0', i1', scrM'⟩ m' ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => by
        rw [Blocks.get_here]; dsimp only; rw [wp_let_add_eq, wp_jump]
        exact hLm i0' i1' (dst + 1#64) scrM' m' (by rw [hdst_1]; pruned_omega)
          ⟨h1a, h2a, h3a, h4a, by rw [hdst_1]; exact h5a, h6a, by rw [hdst_1]; exact h7a, hm'⟩)
      fun _ hJst => ?_
    refine bv_jnz_any ?_ ?_
    · refine bv_store_u32 (redMem2_scr hmM) hdst_sc fun m' hm' => ?_
      rw [wp_let_add_eq, wp_jump]
      exact hJst (i0 + 1#64, i1, scrM.set dst.toNat (rrL[i0.toNat]'hi0_rr)) m'
        ⟨by rw [hi0_1]; pruned_omega, by rw [hi0_1]; pruned_omega, hi1_mid, Nat.le_of_lt hi1_lt,
          by rw [hi0_1]; pruned_omega, by simp [hscrM_len],
          refsSliceOk_set hscrM_mem hdst_lo hdst_sc hpcr_mem, redMem2_of_scr hm'⟩
    · refine bv_store_u32 (redMem2_scr hmM) hdst_sc fun m' hm' => ?_
      rw [wp_let_add_eq, wp_jump]
      exact hJst (i0, i1 + 1#64, scrM.set dst.toNat (rrL[i1.toNat]'hi1_rr)) m'
        ⟨hi0_lo, Nat.le_of_lt hi0_lt, by rw [hi1_1]; pruned_omega, by rw [hi1_1]; pruned_omega,
          by rw [hi1_1]; pruned_omega, by simp [hscrM_len],
          refsSliceOk_set hscrM_mem hdst_lo hdst_sc hcr_mem, redMem2_of_scr hm'⟩
  · intro Jpw hJpw
    refine wp_join_group (fun _ m1 => m1 = mM) ?_ ?_
    · rintro _ _ m1 hm1; subst m1; rw [Blocks.get_here]
      exact red_merge_eqviv_wp hnl_le (Nat.le_trans hpcr_bd.2.1 hal_le)
        (Nat.le_trans hcr_bd.2.1 hal_le) (by dsimp only [RedMem2] at hmM; framecalc using hmM) hJpw
    · intro Jelse hJelse
      have he : wp Γ Q X (.jump Jelse ()) mM := by rw [wp_jump]; exact hJelse () mM rfl
      exact bv_jnz_any he (bv_jnz_any (by rw [wp_jump]; exact hJpw true mM rfl) he)

private theorem red_copy_rr_scr_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h1 : FullHdr} {hp bn : BitVec 64} {vs1 : ArrVals} {rrL scr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {lo hi rem : Nat} {idx0 dst0 lim : BitVec 64}
    {after : Tup Val [i64, i64] → Expr Val Cont []}
    (hlim_le : lim.toNat ≤ bn.toNat) (hhi_le : hi ≤ bn.toNat)
    (hbn_rr : bn.toNat ≤ rrL.length) (hbn_sc : bn.toNat ≤ scr0.length)
    (hlo_dst : lo ≤ dst0.toNat) (hidx0 : idx0.toNat ≤ lim.toNat)
    (hdst0 : dst0.toNat + (lim.toNat - idx0.toNat) + rem = hi)
    (hrrL_mem : ∀ k < bn.toNat, (rrL[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hscr0_mem : RefsSliceOk vs1.arena h1.arena_len.toNat scr0 lo dst0.toNat)
    (hm0 : (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scr0 ⋆ R) m0)
    (hAfter : ∀ idx dst scr' m',
      idx.toNat = lim.toNat → lo ≤ dst.toNat → dst.toNat + rem = hi →
      scr'.length = scr0.length → RefsSliceOk vs1.arena h1.arena_len.toNat scr' lo dst.toNat →
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scr' ⋆ R) m' → wp Γ Q X (after (idx, dst, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun L => Blocks.cons (fun st =>
        qC64 .ult (.var st.1) (.var lim) fun p => .jnz (.var p.1)
          (qM64 (.var st.2.1) (.imm 4) fun p3 => qA64 (.var h1.scratch_buf) (.var p3.1) fun p4 =>
           qM64 (.var st.1) (.imm 4) fun p5 => qA64 (.var h1.red_refs) (.var p5.1) fun p6 =>
           .load i32 (.var p6.1) fun ld => .store (t := i32) (.var ld) (.var p4.1)
             (qA64 (.var st.1) (.imm 1) fun p1 => qA64 (.var st.2.1) (.imm 1) fun p2 =>
              .jump L.1 (.var p1.1, .var p2.1, ())))
          (after st)) Blocks.nil) fun L => .jump L.1 (.var idx0, .var dst0, ())) m0 := by
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun st => (st.1, st.2.1, ())) (fun st => lim.toNat - st.1.toNat)
    (fun (idx, dst, scr) m =>
      idx.toNat ≤ lim.toNat ∧ lo ≤ dst.toNat ∧
      dst.toNat + (lim.toNat - idx.toNat) + rem = hi ∧ scr.length = scr0.length ∧
      RefsSliceOk vs1.arena h1.arena_len.toNat scr lo dst.toNat ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scr ⋆ R) m)
    (fun _ hL => by
      rw [wp_jump]; exact hL (idx0, dst0, scr0) m0 ⟨hidx0, hlo_dst, hdst0, rfl, hscr0_mem, hm0⟩)
    fun _ ⟨idx, dst, scr⟩ m ⟨hidx_le, hlo_d, hdst_inv, hscr_len, hscr_mem, hm⟩ hL => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hlt => ?_) (fun hge =>
    hAfter idx dst scr m (by pruned_omega) hlo_d (by pruned_omega) hscr_len hscr_mem hm)
  have hidx_rr : idx.toNat < rrL.length := by pruned_omega
  have hdst_sc : dst.toNat < scr.length := by pruned_omega
  have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_toNat (by pruned_omega)
  have hdst1 : (dst + 1#64).toNat = dst.toNat + 1 := bv64_add1_toNat (by pruned_omega)
  have hv_mem := viv_rr_get_mem (by pruned_omega) hidx_rr hrrL_mem
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  refine bv_load_u32 (redMem2_rr hm) hidx_rr ?_
  refine wp_store_array (i := dst.toNat) (by decide)
    (congrArg (h1.scratch_buf + ·) (bv64_mul4_eq dst).symm) hdst_sc (redMem2_scr hm)
    fun m' hm' => ?_
  rw [wp_let_add_eq, wp_let_add_eq, wp_jump]
  exact hL (idx + 1#64, dst + 1#64, scr.set dst.toNat (rrL[idx.toNat]'hidx_rr)) m'
    (by dsimp only; rw [hidx1]; pruned_omega)
    ⟨by rw [hidx1]; pruned_omega, by rw [hdst1]; pruned_omega,
      by rw [hidx1, hdst1]; pruned_omega, by simp [hscr_len],
      by rw [hdst1]; exact refsSliceOk_set hscr_mem hlo_d hdst_sc hv_mem, redMem2_of_scr hm'⟩

private theorem red_copy_scr_rr_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h1 : FullHdr} {hp bn : BitVec 64} {vs1 : ArrVals} {rr0 scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {lo hi : BitVec 64} {after : Expr Val Cont []}
    (hlo_hi : lo.toNat ≤ hi.toNat) (hhi_le : hi.toNat ≤ bn.toNat)
    (hbn_rr : bn.toNat ≤ rr0.length) (hbn_sc : bn.toNat ≤ scr.length)
    (hrr0_mem : ∀ k < bn.toNat, (rr0[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hscr_mem : RefsSliceOk vs1.arena h1.arena_len.toNat scr lo.toNat hi.toNat)
    (hm0 : (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rr0 scr ⋆ R) m0)
    (hAfter : ∀ rr' m', rr'.length = rr0.length →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rr' scr ⋆ R) m' → wp Γ Q X after m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun L => Blocks.cons (fun st =>
        qC64 .ult (.var st.1) (.var hi) fun p => .jnz (.var p.1)
          (qM64 (.var st.1) (.imm 4) fun p4 => qA64 (.var h1.red_refs) (.var p4.1) fun p5 =>
           qM64 (.var st.1) (.imm 4) fun p6 => qA64 (.var h1.scratch_buf) (.var p6.1) fun p7 =>
           .load i32 (.var p7.1) fun ld => .store (t := i32) (.var ld) (.var p5.1)
             (qA64 (.var st.1) (.imm 1) fun p1 => .jump L.1 (.var p1.1, ())))
          after) Blocks.nil) fun L => .jump L.1 (.var lo, ())) m0 := by
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (fun st => st.1) (fun st => hi.toNat - st.1.toNat)
    (fun (cp, rrc) mc => lo.toNat ≤ cp.toNat ∧ cp.toNat ≤ hi.toNat ∧ rrc.length = rr0.length ∧
      (∀ k < bn.toNat, (rrc[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrc scr ⋆ R) mc)
    (fun _ hLc => by
      rw [wp_jump]; exact hLc (lo, rr0) m0 ⟨Nat.le_refl _, hlo_hi, rfl, hrr0_mem, hm0⟩)
    fun _ ⟨cp, rrc⟩ mc ⟨hcp_lo, hcp_le, hrrc_len, hrrc_mem, hmc⟩ hLc => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hcp_lt => ?_) (fun _ => hAfter rrc mc hrrc_len hrrc_mem hmc)
  have hcp_sc : cp.toNat < scr.length := by pruned_omega
  have hcp_rr : cp.toNat < rrc.length := by pruned_omega
  have hcp1 : (cp + 1#64).toNat = cp.toNat + 1 := bv64_add1_toNat (by pruned_omega)
  have hsc_mem : (scr[cp.toNat]'hcp_sc).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat := by
    have h1 := hscr_mem cp.toNat hcp_lo hcp_lt
    rwa [List.getElem?_eq_getElem hcp_sc, Option.getD_some] at h1
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  refine bv_load_u32 (redMem2_scr hmc) hcp_sc ?_
  refine wp_store_array (i := cp.toNat) (by decide)
    (congrArg (h1.red_refs + ·) (bv64_mul4_eq cp).symm) hcp_rr (redMem2_rr hmc) fun m' hm' => ?_
  rw [wp_let_add_eq, wp_jump]
  exact hLc (cp + 1#64, rrc.set cp.toNat (scr[cp.toNat]'hcp_sc)) m'
    (by dsimp only; rw [hcp1]; pruned_omega)
    ⟨by rw [hcp1]; pruned_omega, by rw [hcp1]; pruned_omega, by simp [hrrc_len],
      viv_rr_set_mem hrrc_mem hcp_rr hsc_mem, redMem2_of_rr hm'⟩

private theorem red_merge_w_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp bn nlits : BitVec 64}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h1) (hcb : VivCapBounds h1)
    (hnl_le : nlits.toNat ≤ vs1.tarjan_reach.length)
    (hlen1 : ArrLensOk h1 vivSortSiftArrs vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hbn_le : bn.toNat ≤ h1.red_cap.toNat) (hbn_sc : bn.toNat ≤ h1.scratch_cap.toNat)
    (hmem1 : ∀ k < bn.toNat, (vs1.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 vs1.red_refs vs1.scratch_buf ⋆ R) m1)
    (hQ : ∀ rr' scr' m', rr'.length = vs1.red_refs.length →
      scr'.length = vs1.scratch_buf.length →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rr' scr' ⋆ R) m' → Q () m') :
    wp Γ Q X (redMergeWSub bn h1.red_refs h1.arena h1.tarjan_reach nlits h1.scratch_buf) m1 := by
  dsimp only [redMergeWSub]
  have hrc_bd := hcb.red_cap_lt
  have hbn_bd : bn.toNat < 2 * 2 ^ 28 := by unfold dimacsBound at hrc_bd; pruned_omega
  have hrr_cap : vs1.red_refs.length = h1.red_cap.toNat := hlen1 .red_refs (by decide)
  have hsc_cap : vs1.scratch_buf.length = h1.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => bn.toNat - s.1.toNat)
    (fun (w, rrW, scrW) mW => 1 ≤ w.toNat ∧ rrW.length = vs1.red_refs.length ∧
      scrW.length = vs1.scratch_buf.length ∧
      (∀ k < bn.toNat, (rrW[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrW scrW ⋆ R) mW)
    (fun _ hLw => by
      rw [wp_jump]
      exact hLw (1#64, vs1.red_refs, vs1.scratch_buf) m1 ⟨by decide, rfl, rfl, hmem1, hm1⟩)
    fun _ ⟨w, rrW, scrW⟩ mW ⟨hw_pos, hrrW_len, hscrW_len, hrrW_mem, hmW⟩ hLw => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hw_lt => ?_) (fun _ => hQ rrW scrW mW hrrW_len hscrW_len hrrW_mem hmW)
  have hbn_sub_w : (bn - w).toNat = bn.toNat - w.toNat := bv64_sub_toNat (Nat.le_of_lt hw_lt)
  have hw_shl : (w <<< (1 : Nat)).toNat = 2 * w.toNat := bv64_shl1_nat_toNat (by pruned_omega)
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => bn.toNat - s.1.toNat)
    (fun (lo, rrL, scrL) mL => lo.toNat ≤ bn.toNat ∧ rrL.length = vs1.red_refs.length ∧
      scrL.length = vs1.scratch_buf.length ∧
      (∀ k < bn.toNat, (rrL[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scrL ⋆ R) mL)
    (fun _ hLlo => by
      rw [wp_jump]
      exact hLlo (0#64, rrW, scrW) mW ⟨Nat.zero_le _, hrrW_len, hscrW_len, hrrW_mem, hmW⟩)
    fun _ ⟨lo, rrL, scrL⟩ mL ⟨hlo_le, hrrL_len, hscrL_len, hrrL_mem, hmL⟩ hLlo => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_sub_u64 ?_
  refine bv_jnz_ult (fun hlo_lt_sub => ?_) (fun _ => by
    rw [wp_let_sext_eq, wp_let_shl_eq, wp_jump]
    exact hLw (w <<< (1 : Nat), rrL, scrL) mL (by dsimp only; rw [hw_shl]; pruned_omega)
      ⟨by rw [hw_shl]; pruned_omega, hrrL_len, hscrL_len, hrrL_mem, hmL⟩)
  have hlo_lt : lo.toNat < bn.toNat - w.toNat := by rw [← hbn_sub_w]; exact hlo_lt_sub
  have hmid_nat : (lo + w).toNat = lo.toNat + w.toNat := bv64_add_toNat (by pruned_omega)
  refine bv_add_u64 ?_
  let mid := lo + w
  have hmid_lt : mid.toNat < bn.toNat := by dsimp only [mid]; pruned_omega
  have hbn_sub_mid : (bn - mid).toNat = bn.toNat - mid.toNat :=
    bv64_sub_toNat (Nat.le_of_lt hmid_lt)
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun hi => hi)
    (fun hi mH => mH = mL ∧ mid.toNat < hi.toNat ∧ hi.toNat ≤ bn.toNat) ?_
    fun _ hJhi => by
      refine bv_sub_u64 ?_
      refine bv_jnz_ugt (fun hgtw => ?_) (fun _ => by
        rw [wp_jump]; exact hJhi bn mL ⟨rfl, hmid_lt, Nat.le_refl _⟩)
      have hmw_nat : (mid + w).toNat = mid.toNat + w.toNat :=
        bv64_add_toNat (by dsimp only [mid]; pruned_omega)
      rw [wp_let_add_eq, wp_jump]
      exact hJhi (mid + w) mL ⟨rfl, by rw [hmw_nat]; pruned_omega,
        by rw [hmw_nat]; rw [hbn_sub_mid] at hgtw; pruned_omega⟩
  rintro _ hi mH ⟨hmH, hmid_hi, hhi_le⟩; subst mH; rw [Blocks.get_here]; dsimp only
  refine wp_while_state (ts := [i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => hi.toNat - st.2.2.1.toNat)
    (fun (i0, i1, dst, scrM) mM =>
      lo.toNat ≤ i0.toNat ∧ i0.toNat ≤ mid.toNat ∧ mid.toNat ≤ i1.toNat ∧ i1.toNat ≤ hi.toNat ∧
      dst.toNat + (mid.toNat - i0.toNat) + (hi.toNat - i1.toNat) = hi.toNat ∧
      scrM.length = vs1.scratch_buf.length ∧
      RefsSliceOk vs1.arena h1.arena_len.toNat scrM lo.toNat dst.toNat ∧
      (Eq (h1.At hp) ⋆ RedMem2 h1 vs1 rrL scrM ⋆ R) mM)
    (fun _ hLm => by
      rw [wp_jump]
      exact hLm (lo, mid, lo, scrL) mL
        ⟨Nat.le_refl _, by dsimp only [mid]; pruned_omega, Nat.le_refl _, Nat.le_of_lt hmid_hi,
          by dsimp only [mid] at hmid_hi ⊢; pruned_omega, hscrL_len,
          fun _ h1 h2 => by pruned_omega, hmL⟩)
    fun _ ⟨i0, i1, dst, scrM⟩ mM
      ⟨hi0_lo, hi0_le, hi1_mid, hi1_le, hdst_inv, hscrM_len, hscrM_mem, hmM⟩ hLm => ?_
  rw [Blocks.get_here]; dsimp only
  refine wp_join_state0 (fun _ : Unit => fun mEx => mEx = mM) ?_
    fun Jex hJex => by
      refine bv_jnz_ult (fun hi0_lt => ?_) (fun _ => by rw [wp_jump]; exact hJex () mM rfl)
      refine bv_jnz_ult (fun hi1_lt => ?_) (fun _ => by rw [wp_jump]; exact hJex () mM rfl)
      exact red_merge_cmp_wp hdb hcb hnl_le hlen1 ha1 hbn_le hbn_sc hrrL_len hscrM_len
        hi0_lo hi0_lt hi1_mid hi1_lt hhi_le hdst_inv hrrL_mem hscrM_mem hmM
        fun i0' i1' dst' scrM' m' hdec hinv' =>
          hLm (i0', i1', dst', scrM') m' (by dsimp only; exact hdec) hinv'
  rintro _ _ mEx hmEx; subst mEx; rw [Blocks.get_here]
  have hbn_rrL : bn.toNat ≤ rrL.length := by rw [hrrL_len, hrr_cap]; exact hbn_le
  have hbn_scrM : bn.toNat ≤ scrM.length := by rw [hscrM_len, hsc_cap]; exact hbn_sc
  refine red_copy_rr_scr_wp (lo := lo.toNat) (hi := hi.toNat) (rem := hi.toNat - i1.toNat)
    (Nat.le_of_lt hmid_lt) hhi_le hbn_rrL hbn_scrM
    (by dsimp only [mid] at *; pruned_omega) hi0_le hdst_inv hrrL_mem hscrM_mem hmM
    fun _ dsta scra ma _ hlo_da hda_inv hscra_l hscra_mem hma => ?_
  dsimp only
  refine red_copy_rr_scr_wp (lo := lo.toNat) (hi := hi.toNat) (rem := 0)
    hhi_le hhi_le hbn_rrL (hscra_l ▸ hbn_scrM)
    hlo_da hi1_le (by pruned_omega) hrrL_mem hscra_mem hma
    fun _ dstb scrb mb _ _ hdb_inv hscrb_l hscrb_mem hmb => ?_
  have hdb_eq : dstb.toNat = hi.toNat := by pruned_omega
  rw [hdb_eq] at hscrb_mem
  exact red_copy_scr_rr_wp (by dsimp only [mid] at *; pruned_omega) hhi_le
    hbn_rrL (hscrb_l ▸ hscra_l ▸ hbn_scrM) hrrL_mem hscrb_mem hmb
    fun rrc mc hrrc_l hrrc_mem hmc => by
      rw [wp_jump]
      exact hLlo (hi, rrc, scrb) mc (by dsimp only [mid] at *; pruned_omega)
        ⟨hhi_le, hrrc_l.trans hrrL_len, hscrb_l.trans (hscra_l.trans hscrM_len), hrrc_mem, hmc⟩

public theorem sift_red_merge_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp bn nlits : BitVec 64}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h1) (hcb : VivCapBounds h1)
    (hnlits : nlits = BitVec.ofNat 64 h1.cur_vars.toNat <<< (1 : Nat))
    (hlen1 : ArrLensOk h1 vivSortSiftArrs vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hbn_le : bn.toNat ≤ h1.red_cap.toNat) (hbn_sc : bn.toNat ≤ h1.scratch_cap.toNat)
    (hmem1 : ∀ k < bn.toNat, (vs1.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ RedMem h1 vs1 ⋆ R) m1)
    (hQ : ∀ rr' scr' m', rr'.length = vs1.red_refs.length →
      scr'.length = vs1.scratch_buf.length →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (Eq (h1.At hp) ⋆ RedMem h1 { vs1 with red_refs := rr', scratch_buf := scr' } ⋆ R) m' →
      Q () m') :
    wp Γ Q X (redMergeSub hp bn h1.red_refs h1.arena h1.tarjan_reach nlits) m1 := by
  have hmv_bd := hdb.max_vars_lt; have hcv_le := hdb.cur_vars_le
  have htr_len : vs1.tarjan_reach.length = 2 * h1.max_vars.toNat :=
    hlen1 .tarjan_reach (by decide)
  have hnl_le : nlits.toNat ≤ vs1.tarjan_reach.length :=
    sh_nlits_le hnlits (by unfold dimacsBound at hmv_bd; pruned_omega) (by pruned_omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      exact red_merge_w_wp hdb hcb hnl_le hlen1 ha1 hbn_le hbn_sc hmem1 hm1 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
