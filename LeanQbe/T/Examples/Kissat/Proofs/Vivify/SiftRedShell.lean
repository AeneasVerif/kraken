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

/-!
# `mode = 10#64` Knuth Shell Sort for `kissat_vivify_sort_sift`
(`Proofs.Vivify.SiftRedShell`)

Implements the AST abbreviations and WP soundness proofs (`red_k_cmp_wp`, `sift_red_shell_wp`)
for the `mode = 10#64` lexicographic `tarjan_reach` Knuth Shell sort over `h.red_refs` after Loop 1.

`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
zero `public section`, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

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

/-! ## 1. Pure Helpers -/

private theorem sh_knuth_gap_step {bn g : BitVec 64}
    (hlt : g.toNat < (bn / 3#64).toNat) :
    (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 ∧
    (g * 3#64 + 1#64).toNat ≤ bn.toNat := by
  have hdiv : (bn / 3#64).toNat = bn.toNat / 3 := by grind (instances := 0)
  have hmul : g.toNat * 3 + 1 ≤ bn.toNat := by omega
  have hbn_lt : bn.toNat < 2 ^ 64 := bn.isLt
  have hbv : (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 := by grind (instances := 0)
  exact ⟨hbv, by omega⟩

private theorem sh_knuth_gap_div3 {g : BitVec 64} (hg : 0 < g.toNat) :
    (g / 3#64).toNat < g.toNat := by
  have hdiv : (g / 3#64).toNat = g.toNat / 3 := by grind (instances := 0)
  omega

private theorem sh_arrLens_set_rr {h : FullHdr} {vs : ArrVals} {rr' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs) (hrr : rr'.length = vs.red_refs.length) :
    ArrLensOk h vivSortSiftArrs { vs with red_refs := rr' } := by
  intro a ha
  have h' := hlen a ha
  simp only [ArrVals.get, expectedArrLen] at h' ⊢
  cases a <;> first
    | exact absurd ha (by decide)
    | exact hrr.trans h'
    | exact h'

private theorem sh_arrset_redmem (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs = RedMem h vs := by
  simp only [vivSortSiftArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

/-! ## 2. Inner Lexicographic Guard Comparison (`redKCmpAst` + `red_k_cmp_wp`) -/

public abbrev shTarjan (h : FullHdr) (nlits : BitVec 64) (x : Arg Val i32)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => k p.1) Blocks.nil) fun J =>
  qZ32 x fun p1 =>
  qL (OpCode.cmp .ult i64 Ty.bool rfl) (.var p1.1, .var nlits, ()) fun p2 =>
  Expr.jnz (.var p2.1)
    (qZ32 x fun p3 => qM64 (.var p3.1) (.imm 4) fun p4 =>
    qA64 (.var h.tarjan_reach) (.var p4.1) fun p5 =>
    Expr.load i32 (.var p5.1) fun ld => Expr.jump J.1 (.var ld, ()))
    (Expr.jump J.1 (.imm 0, ()))

public abbrev shAnd1048576 (a : Arg Val i32)
    (k : Val .bool → Expr Val Cont []) : Expr Val Cont [] :=
  qL (OpCode.and i32) (a, .imm 1048576, ()) fun p =>
  qC32 .ne (.var p.1) (.imm 0) fun p1 => k p1.1

public abbrev redKCmpAst (h : FullHdr) (nlits : BitVec 64)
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
    (hnlits : nlits = BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat))
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hrc_bd : h.red_cap.toNat < 2 * dimacsBound)
    (hsj_lt : sj.toNat < bn.toNat) (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hpcr_end : pcr.toNat + 3 + psz.toNat ≤ vs.arena.length)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ vs.arena.length)
    (hpcr_lt : pcr.toNat < 0x80000000) (hcr_lt : cr.toNat < 0x80000000)
    (hm : (Eq (h.At hp) ⋆ RedMem h vs ⋆ R) m)
    (hB : B (sj, ()) m)
    (hL : ∀ m',
      (Eq (h.At hp) ⋆ RedMem h { vs with red_refs := vs.red_refs.set sj.toNat pcr } ⋆ R) m' →
      L (pj, ()) m') :
    wp Γ Q X (redKCmpAst h nlits B L pv0 v0 psz sz pcr cr sj pj) m := by
  dsimp only [redKCmpAst]
  dsimp only [RedMem] at hm
  refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ mp => mp = m) ?_ ?_
  · rintro _ pw mp hmp
    subst mp; rw [Blocks.get_here]; dsimp only
    have hsj_rr : sj.toNat < vs.red_refs.length := by omega
    have hsj_off : (sj * 4#64).toNat = 4 * sj.toNat := by
      unfold dimacsBound at hrc_bd; grind (instances := 0)
    sym =>
      fsteps_nogrp
      ftactic =>
        dsimp only [RedMem]
        framecalc
  · intro _ hJpw
    refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
    · rintro _ _ m1 hm1
      subst m1; rw [Blocks.get_here]
      refine wp_join_state1 (t := .bool) (α := Bool) (fun b => b) (fun _ m2 => m2 = m)
        (fun _ x m2 hm2 => by subst m2; rw [Blocks.get_here]; exact hJpw x m rfl)
        fun _ hJpw2 => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_state (ts := [.bool, i32, i32, i32, .bool])
              (α := Bool × BitVec 32 × BitVec 32 × BitVec 32 × Bool)
              (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
              (fun _ mk => mk = m) ?_ ?_
            · rintro _ ⟨pw, a, b, k, dec⟩ mk hmk
              subst mk; rw [Blocks.get_here]; dsimp only
              refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x)
                (fun _ m3 => m3 = m)
                (fun _ x m3 hm3 => by subst m3; rw [Blocks.get_here]; exact hJpw2 x m rfl)
                fun _ hJd => ?_
              sym =>
                fsteps_nogrp
                · ftactic => first | exact hJd pw m rfl | rfl
                · ftactic =>
                    refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x)
                      (fun _ m4 => m4 = m)
                      (fun _ x m4 hm4 => by subst m4; rw [Blocks.get_here]; exact hJd x m rfl)
                      fun _ hJd2 => ?_
                    sym =>
                      fsteps_nogrp
                      · ftactic => first | exact hJd2 true m rfl | rfl
                      · ftactic =>
                          refine wp_join_state1 (t := .bool) (α := Bool) (fun x => x)
                            (fun _ m5 => m5 = m)
                            (fun _ x m5 hm5 => by
                              subst m5; rw [Blocks.get_here]; exact hJd2 x m rfl)
                            fun _ hJd3 => ?_
                          sym =>
                            fsteps_nogrp <;> ftactic => first
                              | exact hJd3 true m rfl
                              | exact hJd3 pw m rfl
                              | rfl
            · intro _ hJkbrk
              refine wp_while_state (ts := [i32, i32, i32])
                (α := BitVec 32 × BitVec 32 × BitVec 32)
                (fun st => (st.1, st.2.1, st.2.2, ()))
                (fun st => psz.toNat - st.2.2.toNat)
                (fun (_, _, k) mk => mk = m ∧ k.toNat ≤ psz.toNat) ?_ ?_
              · intro _ hJk
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJk (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32) m ⟨rfl, Nat.zero_le _⟩
              · rintro _ ⟨a, b, k⟩ mk ⟨hmk, hk_le⟩ hLk
                subst mk; rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk_lt_p : k.toNat < psz.toNat := by grind (instances := 0)
                      have hk_lt_c : k.toNat < sz.toNat := by grind (instances := 0)
                      have hp_ar : pcr.toNat + 3 + k.toNat < vs.arena.length := by omega
                      have hc_ar : cr.toNat + 3 + k.toNat < vs.arena.length := by omega
                      have hp_idx : (BitVec.setWidth 64 pcr + 3#64 + BitVec.setWidth 64 k).toNat =
                          pcr.toNat + 3 + k.toNat := by
                        have := k.isLt; grind (instances := 0)
                      have hc_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat =
                          cr.toNat + 3 + k.toNat := by
                        have := k.isLt; grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state1 (t := i32) (α := BitVec 32) (fun v => v)
                            (fun _ mu => mu = m) ?_ ?_
                          · rintro _ pu mu hmu
                            subst mu; rw [Blocks.get_here]
                            refine wp_join_state1 (t := i32) (α := BitVec 32) (fun v => v)
                              (fun _ mu2 => mu2 = m) ?_ ?_
                            · rintro _ cu mu2 hmu2
                              subst mu2; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hJkbrk (true, _, _, k, true) m rfl
                                · ftactic => exact hJkbrk (false, _, _, k, true) m rfl
                                · ftactic =>
                                    have hk_lt64 : k.toNat + 1 ≤ psz.toNat := hk_lt_p
                                    have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
                                      have := psz.isLt; grind (instances := 0)
                                    exact hLk (_, _, k + 1#32) m
                                      (by dsimp only; omega) ⟨rfl, by rw [hk1]; exact hk_lt64⟩
                            · intro Jcu hJcu
                              dsimp only [shTarjan]
                              refine viv_tarjan_guard_wp (cnt := vs.tarjan_reach) _ hnlits
                                (by rw [htr_len]; omega) Jcu
                                (fun v => hJcu v m rfl) (by framecalc)
                          · intro Jpu hJpu
                            dsimp only [shTarjan]
                            refine viv_tarjan_guard_wp (cnt := vs.tarjan_reach) _ hnlits
                              (by rw [htr_len]; omega) Jpu
                              (fun v => hJpu v m rfl) (by framecalc)
                  · ftactic => exact hJkbrk (false, a, b, k, false) m rfl
                  · ftactic => exact hJkbrk (false, a, b, k, false) m rfl
        · ftactic => first | exact hJpw2 false m rfl | rfl
    · intro _ hJelse
      sym =>
        fsteps_nogrp <;> ftactic => first
          | exact hJelse () m rfl
          | exact hJpw true m rfl
          | rfl

/-! ## 3. Knuth Shell Sort Outer Loops (`redShellAst` + `sift_red_shell_wp`) -/

public abbrev redShellAst (h : FullHdr) (bn nlits : BitVec 64) : Expr Val Cont [] :=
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
    {F_cur : List (List Nat)} {h0 h1 : FullHdr} {hp bn nlits : BitVec 64}
    {vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h0) (hcb : VivCapBounds h0)
    (h1eq : h1 = ((h0.set_wlen h1.wlen).set_wusable h1.wusable).set_oom h1.oom)
    (hnlits : nlits = BitVec.ofNat 64 h1.cur_vars.toNat <<< (1 : Nat))
    (hlen1 : ArrLensOk h1 vivSortSiftArrs vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hbn_le : bn.toNat ≤ h0.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (hmem1 : ∀ k < bn.toNat, (vs1.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ RedMem h1 vs1 ⋆ R) m1)
    (hQ : ∀ vs' m', ArrLensOk h1 vivSortSiftArrs vs' →
      (∀ k < bn.toNat, (vs'.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs1.arena h1.arena_len.toNat) →
      (∀ a, a ≠ .red_refs → vs' a = vs1 a) →
      (Eq (h1.At hp) ⋆ RedMem h1 vs' ⋆ R) m' → Q () m') :
    wp Γ Q X (redShellAst h1 bn nlits) m1 := by
  have hrc_eq : h1.red_cap = h0.red_cap := by rw [h1eq]; cases h0; rfl
  have hmv_eq : h1.max_vars = h0.max_vars := by rw [h1eq]; cases h0; rfl
  have hcv_eq : h1.cur_vars = h0.cur_vars := by rw [h1eq]; cases h0; rfl
  have hac_eq : h1.arena_cap = h0.arena_cap := by rw [h1eq]; cases h0; rfl
  have hal_eq : h1.arena_len = h0.arena_len := by rw [h1eq]; cases h0; rfl
  have hrc_bd : h1.red_cap.toNat < 2 * dimacsBound := hrc_eq ▸ hcb.red_cap_lt
  have hac_bd : h1.arena_cap.toNat < 2 * dimacsBound := hac_eq ▸ hdb.arena_cap_lt
  have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := by
    rw [hcv_eq, hmv_eq]; exact hdb.cur_vars_le
  have har_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
  have htr_len : vs1.tarjan_reach.length = 2 * h1.max_vars.toNat :=
    hlen1 .tarjan_reach (by decide)
  have hrr_len : vs1.red_refs.length = h1.red_cap.toNat := hlen1 .red_refs (by decide)
  have hal_le : h1.arena_len.toNat ≤ vs1.arena.length := by
    rw [har_len, hal_eq, hac_eq]; exact hdb.arena_len_le
  have hal_bd : h1.arena_len.toNat < 2 * dimacsBound := by
    rw [hal_eq]; have := hdb.arena_len_le; have := hdb.arena_cap_lt; omega
  have hbn1 : bn.toNat ≤ h1.red_cap.toNat := hrc_eq ▸ hbn_le
  let ShInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (k, rr) m =>
    k.toNat ≤ bn.toNat ∧ rr.length = vs1.red_refs.length ∧
    (∀ j < bn.toNat, (rr[j]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
    (Eq (h1.At hp) ⋆ RedMem h1 { vs1 with red_refs := rr } ⋆ R) m
  dsimp only [redShellAst]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := BitVec 64)
        (fun (g : BitVec 64) => (g : Val i64))
        (fun g => (bn / 3#64).toNat - g.toNat)
        (fun g mg => 0 < g.toNat ∧ g.toNat ≤ bn.toNat ∧ mg = m1) ?_ ?_
      · intro _ hLg
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨by simp, by simp; omega, rfl⟩
      · rintro _ g mg ⟨hg_pos, hg_le, hmg⟩ hLg
        subst mg; rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hglt : g.toNat < (bn / 3#64).toNat := by grind (instances := 0)
              have hstep := sh_knuth_gap_step hglt
              have := hstep.1
              grind (instances := 0)
          · ftactic =>
              have hglt : g.toNat < (bn / 3#64).toNat := by grind (instances := 0)
              have hstep := sh_knuth_gap_step hglt
              exact ⟨by have := hstep.1; grind (instances := 0), hstep.2, rfl⟩
          · ftactic =>
              refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                (fun (s : BitVec 64 × List (BitVec 32)) => (s.1 : Val i64))
                (fun s => s.1.toNat) ShInv ?_ ?_
              · intro _ hLgap
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hLgap (g, vs1.red_refs) m1 ⟨hg_le, rfl, hmem1, by simpa using hm1⟩
              · rintro _ ⟨gap, rrG⟩ mg' ⟨hgap_le, hrrG_len, hrrG_mem, hmG⟩ hLgap
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgap_pos : 0 < gap.toNat := by grind (instances := 0)
                      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                        (fun (s : BitVec 64 × List (BitVec 32)) => (s.1 : Val i64))
                        (fun s => bn.toNat - s.1.toNat)
                        (fun (si, rrS) ms => gap.toNat ≤ si.toNat ∧ ShInv (si, rrS) ms) ?_ ?_
                      · intro _ hLsi
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hLsi (gap, rrG) mg'
                              ⟨Nat.le_refl _, hgap_le, hrrG_len, hrrG_mem, hmG⟩
                      · rintro _ ⟨si, rrS⟩ ms ⟨hgap_si, hsi_le, hrrS_len, hrrS_mem, hmS⟩ hLsi
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsi_lt : si.toNat < bn.toNat := by grind (instances := 0)
                              have hsi_rr : si.toNat < rrS.length := by omega
                              have hsi_off : (si * 4#64).toNat = 4 * si.toNat := by
                                unfold dimacsBound at hrc_bd; grind (instances := 0)
                              have hcr_mem := viv_rr_get_mem hsi_lt hsi_rr hrrS_mem
                              have hcr_bd := viv_sort_cref_bounds ha1 hal_le hal_bd hcr_mem
                              let cr := rrS[si.toNat]'hsi_rr
                              have hcr0 : (BitVec.setWidth 64 cr * 4#64).toNat = 4 * cr.toNat := by
                                unfold dimacsBound at hac_bd; grind (instances := 0)
                              have hcr2 : ((BitVec.setWidth 64 cr + 2#64) * 4#64).toNat =
                                  4 * (cr.toNat + 2) := by
                                unfold dimacsBound at hac_bd; grind (instances := 0)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_state1 (t := i64)
                                    (α := BitVec 64 × List (BitVec 32))
                                    (fun s => s.1)
                                    (fun (sjF, rrF) mf =>
                                      sjF.toNat < bn.toNat ∧ rrF.length = vs1.red_refs.length ∧
                                      (∀ j < bn.toNat, (rrF[j]?.getD 0#32).toNat ∈
                                        arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
                                      (Eq (h1.At hp) ⋆
                                        RedMem h1 { vs1 with red_refs := rrF } ⋆ R) mf)
                                    ?_ ?_
                                  · rintro _ ⟨sjF, rrF⟩ mf ⟨hsjF_lt, hrrF_len, hrrF_mem, hmF⟩
                                    rw [Blocks.get_here]; dsimp only
                                    have hsjF_rr : sjF.toNat < rrF.length := by omega
                                    have hsjF_off : (sjF * 4#64).toNat = 4 * sjF.toNat := by
                                      unfold dimacsBound at hrc_bd; grind (instances := 0)
                                    have hsi1 : (si + 1#64).toNat = si.toNat + 1 := by
                                      unfold dimacsBound at hrc_bd; grind (instances := 0)
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine hLsi (si + 1#64, rrF.set sjF.toNat cr) _
                                          (by dsimp only; omega)
                                          ⟨by omega, by omega, by simp [hrrF_len],
                                           viv_rr_set_mem hrrF_mem hsjF_rr hcr_mem,
                                           by
                                             dsimp only [RedMem] at hmF ⊢
                                             framecalc⟩
                                  · intro _ hJbrk
                                    refine wp_while_state1 (t := i64)
                                      (α := BitVec 64 × List (BitVec 32))
                                      (fun (s : BitVec 64 × List (BitVec 32)) => (s.1 : Val i64))
                                      (fun s => s.1.toNat)
                                      (fun (sj, rrJ) mj =>
                                        sj.toNat < bn.toNat ∧ rrJ.length = vs1.red_refs.length ∧
                                        (∀ j < bn.toNat, (rrJ[j]?.getD 0#32).toNat ∈
                                          arenaClauseRefs vs1.arena h1.arena_len.toNat) ∧
                                        (Eq (h1.At hp) ⋆
                                          RedMem h1 { vs1 with red_refs := rrJ } ⋆ R) mj)
                                      ?_ ?_
                                    · intro _ hLsj
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact hLsj (si, rrS) ms
                                            ⟨hsi_lt, hrrS_len, hrrS_mem, hmS⟩
                                    · rintro _ ⟨sj, rrJ⟩ mj ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩ hLsj
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hgp_sj : gap.toNat ≤ sj.toNat := by
                                              grind (instances := 0)
                                            have hpj_sub : (sj - gap).toNat =
                                                sj.toNat - gap.toNat :=
                                              by grind (instances := 0)
                                            let pj := sj - gap
                                            have hpj_lt : pj.toNat < bn.toNat := by
                                              dsimp only [pj]; omega
                                            have hpj_rr : pj.toNat < rrJ.length := by omega
                                            have hpj_off : (pj * 4#64).toNat = 4 * pj.toNat := by
                                              unfold dimacsBound at hrc_bd; grind (instances := 0)
                                            have hpcr_mem := viv_rr_get_mem hpj_lt hpj_rr hrrJ_mem
                                            have hpcr_bd :=
                                              viv_sort_cref_bounds ha1 hal_le hal_bd hpcr_mem
                                            let pcr := rrJ[pj.toNat]'hpj_rr
                                            have hpcr0 :
                                                (BitVec.setWidth 64 pcr * 4#64).toNat =
                                                4 * pcr.toNat := by
                                              unfold dimacsBound at hac_bd; grind (instances := 0)
                                            have hpcr2 :
                                                ((BitVec.setWidth 64 pcr + 2#64) * 4#64).toNat =
                                                4 * (pcr.toNat + 2) := by
                                              unfold dimacsBound at hac_bd; grind (instances := 0)
                                            have hpj_rr' : sj.toNat - gap.toNat < rrJ.length :=
                                              hpj_sub ▸ hpj_rr
                                            have hpcr_mem' := viv_rr_get_mem
                                              (hpj_sub ▸ hpj_lt) hpj_rr' hrrJ_mem
                                            have hpcr_bd' :=
                                              viv_sort_cref_bounds ha1 hal_le hal_bd hpcr_mem'
                                            have hpcr_end :
                                                (rrJ[sj.toNat - gap.toNat]'hpj_rr').toNat + 3 +
                                                  (vs1.arena[(rrJ[sj.toNat - gap.toNat]'
                                                    hpj_rr').toNat + 2]'hpcr_bd'.2.2.2.1).toNat ≤
                                                vs1.arena.length :=
                                              Nat.le_trans hpcr_bd'.2.1 hal_le
                                            have hcr_end :
                                                cr.toNat + 3 +
                                                  (vs1.arena[cr.toNat + 2]'hcr_bd.2.2.2.1).toNat ≤
                                                vs1.arena.length :=
                                              Nat.le_trans hcr_bd.2.1 hal_le
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine red_k_cmp_wp (hp := hp)
                                                  (vs := { vs1 with red_refs := rrJ })
                                                  hnlits hcv_le htr_len
                                                  (hrrJ_len.trans hrr_len) hrc_bd hsj_lt hbn1
                                                  hpcr_end hcr_end
                                                  hpcr_bd'.2.2.2.2.1 hcr_bd.2.2.2.2.1 hmJ
                                                  (hJbrk (sj, rrJ) mj
                                                    ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩)
                                                  fun m' hm' => hLsj (pj, rrJ.set sj.toNat pcr) m'
                                                    (by dsimp only [pj]; omega)
                                                    ⟨by dsimp only [pj]; omega,
                                                     by simp [hrrJ_len],
                                                     viv_rr_set_mem hrrJ_mem (by omega) hpcr_mem,
                                                     by
                                                       dsimp only [RedMem, pcr, pj] at hm' ⊢
                                                       simp only [hpj_sub] at hm' ⊢
                                                       framecalc⟩
                                        · ftactic =>
                                            exact hJbrk (sj, rrJ) mj
                                              ⟨hsj_lt, hrrJ_len, hrrJ_mem, hmJ⟩
                          · ftactic =>
                              have hdiv_le : (gap / 3#64).toNat ≤ bn.toNat := by
                                have := sh_knuth_gap_div3 hgap_pos; omega
                              exact hLgap (gap / 3#64, rrS) ms (sh_knuth_gap_div3 hgap_pos)
                                ⟨hdiv_le, hrrS_len, hrrS_mem, hmS⟩
                  · ftactic =>
                      exact hQ { vs1 with red_refs := rrG } mg'
                        (sh_arrLens_set_rr hlen1 hrrG_len) hrrG_mem
                        (fun a ha => by cases a <;> first | exact absurd rfl ha | rfl) hmG

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
