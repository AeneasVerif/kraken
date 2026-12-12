/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_bve_get_ternary_clause`
(`Proofs.Gates.kissat_bve_get_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Gates

/-! ## Pure Arithmetic & Abstract Frame Helpers -/

private theorem bv32_zext64_eq (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_trunc32_eq {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem bv32_add1_eq {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hx

private theorem mod64_not_add2_ge (cr : BitVec 32) {ac : Nat} (hac : ac < 2 ^ 32)
    (hc : ¬ ac % 2 ^ 64 ≤ (cr.toNat + (2#64).toNat) % 2 ^ 64) :
    cr.toNat + 2 < ac := by
  have hcr := cr.isLt
  change ¬ ac % 2 ^ 64 ≤ (cr.toNat + 2) % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact Nat.lt_of_not_le hc

private theorem mod64_not_add3_gt (cr sz : BitVec 32) {ac : Nat} (hac : ac < 2 ^ 32)
    (hc : ¬ ac % 2 ^ 64 < (cr.toNat + (3#64).toNat + sz.toNat) % 2 ^ 64) :
    cr.toNat + 3 + sz.toNat ≤ ac := by
  have hcr := cr.isLt; have hsz := sz.isLt
  change ¬ ac % 2 ^ 64 < (cr.toNat + 3 + sz.toNat) % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact Nat.not_lt.mp hc

private theorem mod64_not_mul2_le (cv ld : BitVec 32)
    (hc : ¬ ((2#64).toNat * (cv.toNat % 2 ^ 64)) % 2 ^ 64 ≤ ld.toNat % 2 ^ 64) :
    ld.toNat < 2 * cv.toNat := by
  have hcv := cv.isLt; have hld := ld.isLt
  change ¬ (2 * (cv.toNat % 2 ^ 64)) % 2 ^ 64 ≤ ld.toNat % 2 ^ 64 at hc
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hc
  exact Nat.lt_of_not_le hc

private theorem zext32_add3_add_toNat (w k : BitVec 32) :
    (BitVec.setWidth 64 w + 3#64 + BitVec.setWidth 64 k).toNat = w.toNat + 3 + k.toNat := by
  have hw := w.isLt; have hk := k.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, bv32_zext64_eq, bv32_zext64_eq]
  have h1 : (w.toNat + (3#64).toNat) % 2 ^ 64 = w.toNat + 3 := by
    change (w.toNat + 3) % 2 ^ 64 = w.toNat + 3; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

private theorem gtc_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem gtc_perm_entry {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m) :
    (Hd ⋆ (Ar ⋆ (Vl ⋆ Sc ⋆ Rest ⋆ R))) m := by framecalc

private theorem gtc_perm_scan {Hd Ar Vl Sc Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m) :
    (Ar ⋆ (Vl ⋆ (Sc ⋆ (Hd ⋆ Rest ⋆ R)))) m := by framecalc

private theorem gtc_perm_scr {Ar Vl Sc Box : Mem 64 → Prop} {m : Mem 64}
    (hm : (Ar ⋆ (Vl ⋆ (Sc ⋆ Box))) m) : (Sc ⋆ (Ar ⋆ (Vl ⋆ Box))) m := by framecalc

private theorem gtc_perm_out {Sc Ar Vl Hd Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sc ⋆ (Ar ⋆ (Vl ⋆ (Hd ⋆ Rest ⋆ R)))) m) :
    (Hd ⋆ (Ar ⋆ Vl ⋆ Sc ⋆ Rest) ⋆ R) m := by framecalc

private def ternRestArrs : List ArrayFieldTag :=
  [.flags, .watch_vec, .watch_stk, .q_stamp, .score, .work_stk1, .sim_sig]

private theorem arrSet_bveElim_tern_split (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveElimClauseArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h ternRestArrs vs) := by
  rw [bveElimClauseArrs, ternRestArrs]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m
  exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem ternRestArrs_congr_set_scr (h : FullHdr) (vs : ArrVals)
    (scr' : List (BitVec 32)) :
    ArrSet h ternRestArrs (vs.set .scratch_buf scr') = ArrSet h ternRestArrs vs := by
  refine ArrSet.congr_vals fun a ha => ?_
  have hne : a ≠ .scratch_buf := fun heq => by subst heq; simp [ternRestArrs] at ha
  exact ArrVals.get_set_ne vs hne scr'

/-! ## Subexpression Slices -/

private c0_subexpr_slice! gtcEntry from kissat_bve_get_ternary_clause_body at []
  cut [kLoop at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr gtcLoop from kissat_bve_get_ternary_clause_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]
private c0_subexpr gtcLoopBody from gtcLoop at [body 0]
private c0_subexpr_slice! gtcHead from gtcLoopBody at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr gtcIn from gtcLoopBody at [to_jnz, jnzT]
private c0_subexpr_slice! gtcLoadLit from gtcIn at []
  cut [kVal at [to_jnz, jnzF]]
private c0_subexpr gtcVal from gtcIn at [to_jnz, jnzF]
private c0_subexpr_slice! gtcLoadVal from gtcVal at []
  cut [kUpd at [to_group]]
private c0_subexpr gtcUpd from gtcVal at [to_group]
private c0_subexpr gtcOut from gtcLoopBody at [to_jnz, jnzF]
private c0_subexpr gtcWriteOut from gtcOut at [to_jnz, jnzF]

/-! ## Pure 0/2/3-Atom Building-Block Lemmas -/

private theorem gtcEntry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {cr : BitVec 32} {h : FullHdr}
    {ar : List (BitVec 32)} {R_ent : Mem 64 → Prop}
    {kLoop : BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 →
      Expr Val Cont [.bool]}
    (hac : h.arena_cap.toNat < 2 ^ 32)
    (har_len : ar.length = h.arena_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena ar ⋆ R_ent)) m)
    (hFail : Q (false, ()) m)
    (hk : ∀ (hcr2_lt : cr.toNat + 2 < ar.length),
      cr.toNat + 3 + (ar[cr.toNat + 2]'hcr2_lt).toNat ≤ ar.length →
      wp Γ Q X (kLoop (BitVec.setWidth 32 h.cur_vars) h.arena h.values h.scratch_buf
        (ar[cr.toNat + 2]'hcr2_lt)) m) :
    wp Γ Q X (gtcEntry hp cr kLoop) m := by
  have hac32 : (BitVec.setWidth 32 h.arena_cap).toNat = h.arena_cap.toNat :=
    bv64_trunc32_eq hac
  unfold gtcEntry
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    · ftactic => exact hFail
    · ftactic =>
        have hcr2_lt : cr.toNat + 2 < ar.length := by
          have hc : ¬ (BitVec.setWidth 32 h.arena_cap).toNat % 2 ^ 64 ≤
              (cr.toNat + (2#64).toNat) % 2 ^ 64 := by assumption
          rw [hac32, ← har_len] at hc
          exact mod64_not_add2_ge cr (har_len ▸ hac) hc
        have hcr_lt : cr.toNat < ar.length :=
          Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hcr2_lt
        have _ := hcr_lt; have _ := hcr2_lt
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcr_sz : cr.toNat + 3 + (ar[cr.toNat + 2]'hcr2_lt).toNat ≤ ar.length := by
                have hc : ¬ (BitVec.setWidth 32 h.arena_cap).toNat % 2 ^ 64 <
                    (cr.toNat + (3#64).toNat + (ar[cr.toNat + 2]'hcr2_lt).toNat) % 2 ^ 64 := by
                  assumption
                rw [hac32, ← har_len] at hc
                exact mod64_not_add3_gt cr (ar[cr.toNat + 2]'hcr2_lt) (har_len ▸ hac) hc
              exact hk hcr2_lt hcr_sz

private theorem gtcHead_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {sz ii : BitVec 32} {kIn kOut : Expr Val Cont [.bool]}
    (hIn : ii.toNat < sz.toNat → wp Γ Q X kIn m)
    (hOut : sz.toNat ≤ ii.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (gtcHead sz ii kIn kOut) m := by
  unfold gtcHead
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem gtcLoadLit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pAr : BitVec 64} {cr cv ii : BitVec 32}
    {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {kVal : BitVec 32 → Expr Val Cont [.bool]}
    (hcr3i : cr.toNat + 3 + ii.toNat < ar.length)
    (hm : (array (t := i32) pAr ar ⋆ R_ar) m)
    (hFail : Q (false, ()) m)
    (hkVal : (ar[cr.toNat + 3 + ii.toNat]'hcr3i).toNat < 2 * cv.toNat →
      wp Γ Q X (kVal (ar[cr.toNat + 3 + ii.toNat]'hcr3i)) m) :
    wp Γ Q X (gtcLoadLit cr cv pAr ii kVal) m := by
  have hz3i : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 ii).toNat =
      cr.toNat + 3 + ii.toNat := zext32_add3_add_toNat cr ii
  have hz_bd : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 ii).toNat < ar.length :=
    hz3i.symm ▸ hcr3i
  have hci3_eq : cr.toNat + ii.toNat + 3 = cr.toNat + 3 + ii.toNat :=
    Nat.add_right_comm cr.toNat ii.toNat 3
  have hci3_bd : cr.toNat + ii.toNat + 3 < ar.length := hci3_eq.symm ▸ hcr3i
  have _ := hz_bd; have _ := hci3_bd
  unfold gtcLoadLit
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hget : ar[cr.toNat + ii.toNat + 3]'hci3_bd = ar[cr.toNat + 3 + ii.toNat]'hcr3i :=
          getElem_congr hci3_eq hci3_bd hcr3i
        have hlt : (ar[cr.toNat + 3 + ii.toNat]'hcr3i).toNat < 2 * cv.toNat := by
          rw [← hget]
          exact mod64_not_mul2_le cv (ar[cr.toNat + ii.toNat + 3]'hci3_bd) (by assumption)
        rw [hget]
        exact hkVal hlt

private theorem gtcLoadVal_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pVals : BitVec 64} {ld : BitVec 32} {vals : List (BitVec 8)} {R_v : Mem 64 → Prop}
    {kUpd : BitVec 8 → Expr Val Cont [.bool]}
    (hld : ld.toNat < vals.length)
    (hm : (array (t := i8) pVals vals ⋆ R_v) m)
    (hkUpd : wp Γ Q X (kUpd (vals[ld.toNat]'hld)) m) :
    wp Γ Q X (gtcLoadVal pVals ld kUpd) m := by
  have hz : (BitVec.setWidth 64 ld).toNat < vals.length := by
    rw [bv32_zext64_eq]; exact hld
  have _ := hz; have _ := hld
  unfold gtcLoadVal
  sym =>
    fsteps_nogrp
    · ftactic => exact hkUpd

private theorem gtcUpd_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {l0 l1 l2 : BitVec 32} {sat tm : Bool} {ii ld : BitVec 32} {ld_1 : BitVec 8}
    {kLoop : Cont [i32, i32, i32, .bool, .bool, i32]}
    (hLoop : ∀ (l0' l1' l2' : BitVec 32) (sat' tm' : Bool),
      kLoop (l0', l1', l2', sat', tm', ii + 1#32, ()) m) :
    wp Γ Q X (gtcUpd (kLoop, ()) l0 l1 l2 sat tm ii ld ld_1) m := by
  unfold gtcUpd
  refine wp_join_state_pure (ts := [i32, i32, i32, .bool, .bool])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool × Bool)
    (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ())) (fun _ => True)
    (fun _ p _ => by rw [Blocks.get_here]; sym => fsteps_nogrp) ?_
  intro J0 hJ0
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ0 (_, _, _, _, _) trivial
    · ftactic =>
        refine wp_join_state_pure (ts := [i32, i32, i32, .bool])
          (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
          (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True)
          (fun _ p _ => by
            rw [Blocks.get_here, wp_jump]
            exact hJ0 (p.1, p.2.1, p.2.2.1, sat, p.2.2.2) trivial) ?_
        intro J0a hJ0a
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_state_pure (ts := [i32, i32, i32, .bool])
                (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
                (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ => True)
                (fun _ p _ => by
                  rw [Blocks.get_here, wp_jump]
                  exact hJ0a (p.1, p.2.1, p.2.2.1, p.2.2.2) trivial) ?_
              intro J0b hJ0b
              sym =>
                fsteps_nogrp
                · ftactic => exact hJ0b (_, _, _, _) trivial
                · ftactic =>
                    refine wp_join_state_pure (ts := [i32, i32, .bool])
                      (α := BitVec 32 × BitVec 32 × Bool)
                      (fun p => (p.1, p.2.1, p.2.2, ())) (fun _ => True)
                      (fun _ p _ => by
                        rw [Blocks.get_here, wp_jump]
                        exact hJ0b (l0, p.1, p.2.1, p.2.2) trivial) ?_
                    intro J0c hJ0c
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJ0c (_, _, _) trivial
                      · ftactic =>
                          refine wp_join_state_pure (ts := [i32, .bool])
                            (α := BitVec 32 × Bool)
                            (fun p => (p.1, p.2, ())) (fun _ => True)
                            (fun _ p _ => by
                              rw [Blocks.get_here, wp_jump]
                              exact hJ0c (l1, p.1, p.2) trivial) ?_
                          intro J0d hJ0d
                          sym => fsteps_nogrp <;> ftactic => exact hJ0d (_, _) trivial
          · ftactic => exact hJ0a (_, _, _, _) trivial

private theorem gtcWriteOut_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {v_lit out_off l0 l1 l2 : BitVec 32} {tm : Bool}
    {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    (ho1_32 : out_off.toNat + 1 < 2 ^ 32)
    (hout_bd : out_off.toNat + 2 ≤ scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hFail : Q (false, ()) m)
    (hOk : ∀ (l1a l2b : BitVec 32) (m' : Mem 64),
      (array (t := i32) pScr
        ((scr.set out_off.toNat l1a).set (out_off.toNat + 1) l2b) ⋆ R_scr) m' →
      Q (true, ()) m') :
    wp Γ Q X (gtcWriteOut v_lit out_off pScr l0 l1 l2 tm) m := by
  have ho1_eq : (out_off + 1#32).toNat = out_off.toNat + 1 := bv32_add1_eq ho1_32
  have ho0 : out_off.toNat < scr.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hout_bd
  have ho1 : out_off.toNat + 1 < scr.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hout_bd
  have hz0 : (BitVec.setWidth 64 out_off).toNat < scr.length := by
    rw [bv32_zext64_eq]; exact ho0
  have hz1 : (BitVec.setWidth 64 (out_off + 1#32)).toNat < scr.length := by
    rw [bv32_zext64_eq, ho1_eq]; exact ho1
  unfold gtcWriteOut
  rw [wp_jnz]
  refine ⟨fun _ => by rw [wp_ret]; exact hFail, fun _ => ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  rw [wp_jnz]
  refine ⟨fun _ => by rw [wp_ret]; exact hFail, fun _ => ?_⟩
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun p => (p.1, p.2, ())) (fun _ => True) ?_
    (fun _ hJ1 => by
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_jnz, wp_jump, wp_jump]
      exact ⟨fun _ => hJ1 (l1, l0) trivial, fun _ => hJ1 (l0, l1) trivial⟩)
  intro _ p1 _; rw [Blocks.get_here]
  refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun p => (p.1, p.2, ())) (fun _ => True) ?_
    (fun _ hJ2 => by
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
      rw [wp_jnz, wp_jump, wp_jump]
      exact ⟨fun _ => hJ2 (l2, p1.1) trivial, fun _ => hJ2 (p1.1, l2) trivial⟩)
  intro _ p2 _; rw [Blocks.get_here]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  rw [wp_jnz]
  refine ⟨fun _ => by rw [wp_ret]; exact hFail, fun _ => ?_⟩
  have _ := hz0; have _ := hz1
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m1 pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
        subst pk1; subst pk2
        exact hOk p1.2 p2.2 m2 hm2

/-! ## Main WP Soundness Theorem -/

private abbrev GtcScanSt : Type := BitVec 32 × BitVec 32 × BitVec 32 × Bool × Bool × BitVec 32

/-- Canonical FrameCalc WP proof for `kissat_bve_get_ternary_clause`. -/
public theorem kissat_bve_get_ternary_clause_wp (Γ : Env)
    (hElim : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec) :
    ∀ a m Q X, bveGetTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_bve_get_ternary_clause_body a m Q X := by
  rintro ⟨hp, v_lit, cr, out_off, ⟨⟩⟩ m0 Q X
    ⟨h, vs, R, hb, hlen, hlay, hout_bd, hout_32, hne0, hne1, hhidx, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  have hac := hb.arena_cap_lt
  unfold dimacsBound at hmx hac
  have hcv := hb.cur_vars_le
  have hcv32 : (BitVec.setWidth 32 h.cur_vars).toNat = h.cur_vars.toNat :=
    bv64_trunc32_eq (Nat.lt_of_le_of_lt hcv (Nat.lt_trans hmx (by decide)))
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hret_false : Q (false, ()) m0 :=
    hQ false h vs m0 (gatesBveHdrRel_refl h) hlen rfl rfl rfl rfl rfl
      (bveFlagsRel_refl vs.values vs.flags) (gateClausesMarkedGarb_refl _ vs.arena)
      rfl (fun _ _ _ _ => rfl) hhidx hm0
  have hm0_sp := hm0
  rw [arrSet_bveElim_tern_split] at hm0_sp
  refine wp_congr_expr (gtcEntry_eq hp v_lit cr out_off) ?_
  refine gtcEntry_wp
    (kLoop := gtcLoop hp v_lit cr out_off)
    (Nat.lt_trans hac (by decide)) har_len (gtc_perm_entry hm0_sp) hret_false ?_
  intro hcr2_lt hcr_sz
  let sz := vs.arena[cr.toNat + 2]'hcr2_lt
  let cv := BitVec.setWidth 32 h.cur_vars
  have hm_scan := gtc_perm_scan hm0_sp
  have hcv_vals : 2 * cv.toNat ≤ vs.values.length := by
    rw [hcv32, hvals_len]; exact Nat.mul_le_mul_left 2 hcv
  unfold gtcLoop
  refine wp_while_state_pure (ts := [i32, i32, i32, .bool, .bool, i32]) (α := GtcScanSt)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, ()))
    (fun st => sz.toNat - st.2.2.2.2.2.toNat)
    (fun st =>
      st.2.2.2.2.2.toNat ≤ sz.toNat ∧
      ∀ k < st.2.2.2.2.2.toNat,
        (vs.arena[cr.toNat + 3 + k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    ?_ ?_
  · intro L hL
    exact hL (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, false, false, 0#32)
      ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · intro L st ⟨hii_le, hok_k⟩ hRec
    let l0 := st.1; let l1 := st.2.1; let l2 := st.2.2.1
    let sat := st.2.2.2.1; let tm := st.2.2.2.2.1; let ii := st.2.2.2.2.2
    fsplit_wp (gtcHead_wp
      (kIn := gtcIn cr cv h.arena h.values (L, ()) l0 l1 l2 sat tm ii)
      (kOut := gtcOut hp v_lit cr out_off h.scratch_buf l0 l1 l2 sat tm) ?_ ?_)
    · intro hii_lt
      have hcr3i : cr.toNat + 3 + ii.toNat < vs.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hcr_sz
      have hii1 : (ii + 1#32).toNat = ii.toNat + 1 :=
        bv32_add1_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hii_lt) sz.isLt)
      refine gtcLoadLit_wp
        (kVal := gtcVal h.values (L, ()) l0 l1 l2 sat tm ii)
        hcr3i hm_scan hret_false ?_
      intro hld_cv
      have hld_vals : (vs.arena[cr.toNat + 3 + ii.toNat]'hcr3i).toNat < vs.values.length :=
        Nat.lt_of_lt_of_le hld_cv hcv_vals
      refine gtcLoadVal_wp
        (kUpd := gtcUpd (L, ()) l0 l1 l2 sat tm ii (vs.arena[cr.toNat + 3 + ii.toNat]'hcr3i))
        hld_vals (gtc_perm2 hm_scan) ?_
      exact gtcUpd_wp fun l0' l1' l2' sat' tm' =>
        hRec (l0', l1', l2', sat', tm', ii + 1#32)
          (by dsimp only; rw [hii1]; exact Nat.sub_lt_sub_left hii_lt (Nat.lt_succ_self _))
          ⟨by dsimp only; rw [hii1]; exact Nat.succ_le_of_lt hii_lt,
            fun k hk => by
              dsimp only at hk; rw [hii1] at hk
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
              · exact hok_k k hlt
              · rw [List.getElem?_eq_getElem hcr3i, Option.getD_some, ← hcv32]
                exact hld_cv⟩
    · intro hii_ge
      have hii_eq : ii.toNat = sz.toNat := Nat.le_antisymm hii_le hii_ge
      unfold gtcOut
      rw [wp_jnz]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · have hcr_ok : GateClauseOk vs.arena h.cur_vars.toNat cr.toNat := by
          refine ⟨?_, ?_⟩
          · rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]; exact hcr_sz
          · intro k hk
            rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some] at hk
            exact hok_k k (hii_eq.symm ▸ hk)
        refine wp_call_of_spec _ _ (hElim _ _ _ X ?_)
        dsimp only [bveElimClauseSpec, vals, Arg.val]
        refine ⟨h, vs, R, hb, hlen, hcr_ok, hlay, hhidx, hm0,
          fun h' vs' m' hrel hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb hfr hhidx' hm' => ?_⟩
        rw [wp_ret]
        exact hQ false h' vs' m' hrel hlen' hv' hwv' hws' hqs' hsc' hfl' hgarb
          ((hlen' .scratch_buf (by decide)).trans
            (by rcases hrel with ⟨_, _, _, rfl⟩; exact hscr_len.symm))
          (fun k hk _ hne => hfr.2 k hk (Nat.lt_or_gt_of_ne hne)) hhidx' hm'
      · have ho1_32 : out_off.toNat + 1 < 2 ^ 32 :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hout_32
        have hout_scr : out_off.toNat + 2 ≤ vs.scratch_buf.length :=
          hscr_len.symm ▸ hout_bd
        refine gtcWriteOut_wp ho1_32 hout_scr (gtc_perm_scr hm_scan) hret_false
          fun l1a l2b m' hm' => ?_
        let scr' := (vs.scratch_buf.set out_off.toNat l1a).set (out_off.toNat + 1) l2b
        let vs' := vs.set .scratch_buf scr'
        have hlen' : ArrLensOk h bveElimClauseArrs vs' :=
          arrLensOk_set hlen .scratch_buf scr'
            (List.length_set.trans (List.length_set.trans hscr_len))
        have hk_eq : ∀ k, k ≠ out_off.toNat → k ≠ out_off.toNat + 1 →
            vs'.scratch_buf[k]? = vs.scratch_buf[k]? := by
          intro k h0 h1
          simp only [vs', scr', arrset_simp]
          rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h0.symm]
        have hidx' : (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat := by
          rw [hk_eq (bveHeapIdx h) hne0 hne1]; exact hhidx
        have hm'_out : (Eq (h.At hp) ⋆ ArrSet h bveElimClauseArrs vs' ⋆ R) m' := by
          rw [arrSet_bveElim_tern_split, ternRestArrs_congr_set_scr]
          simp only [vs', arrset_simp]
          exact gtc_perm_out hm'
        exact hQ true h vs' m' (gatesBveHdrRel_refl h) hlen' rfl rfl rfl rfl rfl
          (bveFlagsRel_refl vs.values vs.flags) (gateClausesMarkedGarb_refl _ vs.arena)
          (List.length_set.trans List.length_set)
          (fun k _ hor _ =>
            hk_eq k
              (fun heq => by
                rcases hor with hlt | hge
                · exact Nat.lt_irrefl _ (heq ▸ hlt)
                · exact Nat.not_lt_of_ge hge (heq ▸ Nat.lt_add_of_pos_right (by decide)))
              (fun heq => by
                rcases hor with hlt | hge
                · exact Nat.not_lt_of_ge (Nat.le_add_right _ 1) (heq ▸ hlt)
                · exact Nat.not_lt_of_ge hge (heq ▸ Nat.lt_succ_self _)))
          hidx' hm'_out

end LeanQbe.T.Examples.Kissat.Proofs.Gates
