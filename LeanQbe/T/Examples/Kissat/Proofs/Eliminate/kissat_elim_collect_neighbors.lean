/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_collect_neighbors
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_elim_collect_neighbors`
(`Proofs.Eliminate.kissat_elim_collect_neighbors`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

private def NbrOk (hp : BitVec 64) (h : FullHdr) (vals : List (BitVec 8))
    (fl ar wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop)
    (nn : BitVec 64) (mclr' ws2' : List (BitVec 32)) (m' : Mem 64) : Prop :=
  mclr'.length = h.max_vars.toNat ∧ ws2'.length = 2 * h.max_vars.toNat ∧
  nn.toNat ≤ h.cur_vars.toNat ∧
  (∀ i < nn.toNat, (ws2'[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.min_clr mclr' ⋆
    array (t := i32) h.work_stk2 ws2' ⋆ R) m'

private theorem nbrs_lt_set {cv nn : Nat} {ws2 : List (BitVec 32)} {u : BitVec 32}
    (hnn : nn < ws2.length) (hu : u.toNat < cv)
    (hold : ∀ i < nn, (ws2[i]?.getD 0#32).toNat < cv) :
    ∀ i < nn + 1, ((ws2.set nn u)[i]?.getD 0#32).toNat < cv := by
  intro i hi
  by_cases hEq : i = nn
  · subst hEq; rw [List.getElem?_set_self hnn, Option.getD_some]; exact hu
  · rw [List.getElem?_set_ne (Ne.symm hEq)]; exact hold i (by omega)

private theorem bv32_setWidth64_shl1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  have hsh : (BitVec.setWidth 64 x <<< (1 : BitVec 64)) =
      (BitVec.setWidth 64 x <<< (1 : Nat)) := rfl
  have hx := x.isLt
  rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

private theorem u64_shl1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 31) :
    (x <<< (1 : BitVec 64)).toNat = 2 * x.toNat := by
  have hsh : (x <<< (1 : BitVec 64)) = (x <<< (1 : Nat)) := rfl
  rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem denseSlice_bin_tail {F_cur : List (List Nat)} {cv al p endN : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat}
    (hp : p < endN) (hplen : p < wstk.length)
    (hbin : (wstk[p] &&& 0x80000000#32) ≠ 0#32)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p (endN - p)) :
    DenseWatchSliceOk F_cur cv al ar wstk lit (p + 1) (endN - (p + 1)) := by
  generalize hrem : endN - p = rem0 at hslice
  cases hslice with
  | empty => omega
  | @bin _ rem w0 hw0 _ _ _ _ htail =>
    have : endN - (p + 1) = rem := by omega
    rwa [this]
  | @occ _ _ w0 _ hw0 _ hnb _ _ _ _ =>
    rw [List.getElem?_eq_getElem hplen] at hw0
    rw [← Option.some.inj hw0] at hnb
    exact absurd hnb hbin

private theorem denseSlice_occ_step {F_cur : List (List Nat)} {cv al p endN : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat}
    (hp : p < endN) (hp1 : p + 1 < wstk.length)
    (hnb : (wstk[p]'(by omega) &&& 0x80000000#32) = 0#32)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p (endN - p)) :
    (wstk[p + 1]).toNat ∈ arenaClauseRefs ar al ∧
    p + 2 ≤ endN ∧
    DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2) (endN - (p + 2)) := by
  generalize hrem : endN - p = rem0 at hslice
  cases hslice with
  | empty => omega
  | @bin _ _ w0 hw0 hbin _ _ _ _ =>
    rw [List.getElem?_eq_getElem (by omega)] at hw0
    rw [← Option.some.inj hw0] at hbin
    exact absurd hnb hbin
  | @occ _ rem w0 cr _ hcr _ _ _ hcr_ref htail =>
    rw [List.getElem?_eq_getElem hp1] at hcr
    rw [← Option.some.inj hcr] at hcr_ref
    refine ⟨hcr_ref, by omega, ?_⟩
    have : endN - (p + 2) = rem := by omega
    rwa [this]

/-- AST for the inline deduplicated neighbor-insertion guard:
`if (u != v && (u64)u < cv && (fl[u] & 1) != 0 && vals[(u64)u << 1] == 0 && mclr[u] == 0 && nn < cv)
 { mclr[u] = 1; nbrs[nn] = u; nn = nn + 1; }` followed by `cont(nn)`. -/
private def tryAddNbrAst (cv flPtr valsPtr mclrPtr ws2Ptr nn : BitVec 64) (v u : BitVec 32)
    (cont : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons cont Blocks.nil)
    fun Js =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                  args := (Arg.var u, Arg.var v, ()) } fun p1 =>
      Expr.jnz (Arg.var p1.1)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var u, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                     args := (Arg.var p2.1, Arg.var cv, ()) } fun p3 =>
         Expr.jnz (Arg.var p3.1)
           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var u, ()) } fun p4 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p4.1, Arg.imm 4, ()) } fun p5 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var flPtr, Arg.var p5.1, ()) } fun p6 =>
            Expr.load i32 (Arg.var p6.1) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld, Arg.imm 1, ()) } fun p7 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                        args := (Arg.var p7.1, Arg.imm 0, ()) } fun p8 =>
            Expr.jnz (Arg.var p8.1)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var u, ()) } fun p9 =>
               Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 1, ()) } fun p10 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                           args := (Arg.var p9.1, Arg.var p10.1, ()) } fun p11 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var valsPtr, Arg.var p11.1, ()) } fun p12 =>
               Expr.load i8 (Arg.var p12.1) fun ld =>
               Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 0, ()) } fun p13 =>
               Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                           args := (Arg.var ld, ()) } fun p14 =>
               Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                           args := (Arg.var p13.1, ()) } fun p15 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
                           args := (Arg.var p14.1, Arg.var p15.1, ()) } fun p16 =>
               Expr.jnz (Arg.var p16.1)
                 (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var u, ()) } fun p17 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p17.1, Arg.imm 4, ()) } fun p18 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var mclrPtr, Arg.var p18.1, ()) } fun p19 =>
                  Expr.load i32 (Arg.var p19.1) fun ld =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
                              args := (Arg.var ld, Arg.imm 0, ()) } fun p20 =>
                  Expr.jnz (Arg.var p20.1)
                    (Expr.let_ { sig := [i64, i64],
                                 code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                                 args := (Arg.var nn, Arg.var cv, ()) } fun p21 =>
                     Expr.jnz (Arg.var p21.1)
                       (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var u, ()) } fun p22 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p22.1, Arg.imm 4, ()) } fun p23 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var mclrPtr, Arg.var p23.1, ()) } fun p24 =>
                        Expr.store (t := i32) (Arg.imm 1) (Arg.var p24.1)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                       args := (Arg.var nn, Arg.imm 4, ()) } fun p25 =>
                           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var ws2Ptr, Arg.var p25.1, ()) } fun p26 =>
                           Expr.store (t := i32) (Arg.var u) (Arg.var p26.1)
                             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var nn, Arg.imm 1, ()) } fun p27 =>
                              Expr.jump Js.1 (Arg.var p27.1, ()))))
                       (Expr.jump Js.1 (Arg.var nn, ())))
                    (Expr.jump Js.1 (Arg.var nn, ())))
                 (Expr.jump Js.1 (Arg.var nn, ())))
              (Expr.jump Js.1 (Arg.var nn, ())))
           (Expr.jump Js.1 (Arg.var nn, ())))
        (Expr.jump Js.1 (Arg.var nn, ()))

private theorem tryAddNbr_wp {Γ : Env} {Q : Post [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {hp : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk mclr' ws2' : List (BitVec 32)} {R : Mem 64 → Prop}
    {nn : BitVec 64} {v u : BitVec 32} {m' : Mem 64}
    {cont : Tup Val [i64] → Expr Val Cont [i64]}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hfl_len : fl.length = h.max_vars.toNat)
    (hok : NbrOk hp h vals fl ar wvec wstk R nn mclr' ws2' m')
    (hcont : ∀ nn1 mclr1 ws21 m1,
      NbrOk hp h vals fl ar wvec wstk R nn1 mclr1 ws21 m1 →
      wp Γ Q X (cont (nn1, ())) m1) :
    wp Γ Q X (tryAddNbrAst h.cur_vars h.flags h.values h.min_clr h.work_stk2 nn v u cont) m' := by
  unfold dimacsBound at hmx
  obtain ⟨hmclr, hws2, hnn, hlt, hm'⟩ := hok
  unfold tryAddNbrAst
  let St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let Inv : St → Mem 64 → Prop :=
    fun (nn1, mclr1, ws21) m1 => NbrOk hp h vals fl ar wvec wstk R nn1 mclr1 ws21 m1
  refine wp_join_state (α := St) (fun st => (st.1, ())) Inv ?_ ?_
  · rintro _ ⟨nn1, mclr1, ws21⟩ m1 hok1
    rw [Blocks.get_here]; exact hcont nn1 mclr1 ws21 m1 hok1
  · intro _ hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i pk_mclr _ hpk_mclr _ _ pk_ws2 pk_ws2_h hpk_ws2 _
          have hnn_lt : nn.toNat < h.cur_vars.toNat := by assumption
          have hnn1_n : (nn + 1).toNat = nn.toNat + 1 := by
            have h1 : (1 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_add, h1]; omega
          have hu_lt : u.toNat < h.cur_vars.toNat := by
            have h1 : u.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
            have := u.isLt; omega
          refine hJ (nn + 1, pk_mclr, pk_ws2) _
            ⟨by omega, by omega, by rw [hnn1_n]; omega, ?_, by framecalc⟩
          rw [hnn1_n, pk_ws2_h]
          exact nbrs_lt_set (by omega) hu_lt hlt
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩
      · ftactic => exact hJ (nn, mclr', ws2') m' ⟨hmclr, hws2, hnn, hlt, hm'⟩

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_collect_neighbors`. -/
public theorem kissat_elim_collect_neighbors_wp (Γ : Env) :
    ∀ a m Q X, elimCollectNeighborsSpec a m Q X →
      Func.wp Γ kissat_elim_collect_neighbors_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, F_cur, vals, fl, ar, wvec, wstk, mclr, ws2, R, hok, ha, hw, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hok.wcap_lt
  unfold dimacsBound at hmx hac hwc
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hok.wlen_le
  have hvals_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
  have hfl_len : fl.length = h.max_vars.toNat := hok.fl_len
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hwv_len : wvec.length = 4 * h.max_vars.toNat := hok.wvec_len
  have hws_len : wstk.length = h.wcap.toNat := hok.wstk_len
  have hmclr_len : mclr.length = h.max_vars.toNat := hok.mclr_len
  have hws2_len : ws2.length = 2 * h.max_vars.toNat := hok.ws2_len
  unfold Func.wp kissat_elim_collect_neighbors_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let SideSt := BitVec 64 × BitVec 32 × List (BitVec 32) × List (BitVec 32)
      let SideInv : SideSt → Mem 64 → Prop := fun (nn, side, mclr', ws2') m' =>
        side.toNat ≤ 2 ∧ NbrOk hp h vals fl ar wvec wstk R nn mclr' ws2' m'
      refine wp_while_state (α := SideSt)
        (fun st => (st.1, st.2.1, ())) (fun st => 2 - st.2.1.toNat) SideInv ?_ ?_
      · intro _ hS
        rw [wp_jump]
        exact hS (0#64, 0#32, mclr, ws2) m
          ⟨by simp, hmclr_len, hws2_len, by simp, fun i hi => by simp at hi, hm⟩
      · rintro _ ⟨nn, side, mclr1, ws21⟩ m1 ⟨hside_le, hmclr1, hws21, hnn1, hlt1, hm1⟩ hS
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hside_lt : side.toNat < 2 := by assumption
              have hside1_n : (side + 1).toNat = side.toNat + 1 := by
                have h1 : (1 : BitVec 32).toNat = 1 := rfl
                rw [BitVec.toNat_add, h1]; omega
              let AfterLitSt := BitVec 64 × List (BitVec 32) × List (BitVec 32)
              let AfterLitInv : AfterLitSt → Mem 64 → Prop :=
                fun (nn', mclr', ws2') m' => NbrOk hp h vals fl ar wvec wstk R nn' mclr' ws2' m'
              refine wp_join_state (α := AfterLitSt)
                (fun st => (st.1, ())) AfterLitInv ?_ ?_
              · rintro _ ⟨nn2, mclr2, ws22⟩ m2 hok2
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hS (nn2, side + 1, mclr2, ws22) m2
                      (by dsimp only; rw [hside1_n]; omega)
                      ⟨by rw [hside1_n]; omega, hok2⟩
              · intro _ hAfterLit
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let lit : BitVec 32 := (v <<< 1#32) ||| side
                      have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                        have h1 : lit.toNat % 2 ^ 64 < (h.cur_vars <<< (1 : BitVec 64)).toNat := by
                          assumption
                        have hcv_shl : (h.cur_vars <<< (1 : BitVec 64)).toNat =
                            2 * h.cur_vars.toNat := u64_shl1_toNat (by omega)
                        have hlit32 := lit.isLt
                        rw [hcv_shl] at h1; omega
                      have hlit_shl : (BitVec.setWidth 64 lit <<< (1 : BitVec 64)).toNat =
                          2 * lit.toNat := bv32_setWidth64_shl1_toNat lit
                      have hlay_bd := hw.layout.bounds lit.toNat hlit_lt
                      have hoff_eq : (wvec[2 * lit.toNat]'(by omega)).toNat =
                          watchOff wvec lit.toNat := by
                        unfold watchOff
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hsz_eq : (wvec[2 * lit.toNat + 1]'(by omega)).toNat =
                          watchSize wvec lit.toNat := by
                        unfold watchSize
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      let off0 : BitVec 64 := BitVec.setWidth 64 (wvec[2 * lit.toNat]'(by omega))
                      let sz0 : BitVec 64 :=
                        BitVec.setWidth 64 (wvec[2 * lit.toNat + 1]'(by omega))
                      let end0 : BitVec 64 := off0 + sz0
                      have hoff0_n : off0.toNat = watchOff wvec lit.toNat := by
                        simp only [off0, BitVec.toNat_setWidth]
                        have := (wvec[2 * lit.toNat]'(by omega)).isLt; omega
                      have hend0_n : end0.toNat =
                          watchOff wvec lit.toNat + watchSize wvec lit.toNat := by
                        simp only [end0, off0, sz0, BitVec.toNat_add, BitVec.toNat_setWidth]
                        have := (wvec[2 * lit.toNat]'(by omega)).isLt
                        have := (wvec[2 * lit.toNat + 1]'(by omega)).isLt
                        omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let PSt := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)
                          let PBrkInv : PSt → Mem 64 → Prop := fun (nn', _p, mclr', ws2') m' =>
                            NbrOk hp h vals fl ar wvec wstk R nn' mclr' ws2' m'
                          let PInv : PSt → Mem 64 → Prop := fun (nn', p, mclr', ws2') m' =>
                            p.toNat ≤ end0.toNat ∧
                            DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk
                              lit.toNat p.toNat (end0.toNat - p.toNat) ∧
                            NbrOk hp h vals fl ar wvec wstk R nn' mclr' ws2' m'
                          refine wp_while_break_state (β := PSt) (α := PSt)
                            (fun st => (st.1, st.2.1, ())) PBrkInv
                            (fun st => (st.1, st.2.1, ())) (fun st => end0.toNat - st.2.1.toNat)
                            PInv ?_ ?_ ?_
                          · rintro _ ⟨nn2, _p2, mclr2, ws22⟩ m2 hok2
                            rw [Blocks.get_here]; rw [wp_jump]
                            exact hAfterLit (nn2, mclr2, ws22) m2 hok2
                          · rintro _ _ ⟨nnp, p, mclrp, ws2p⟩ mp hB hP
                              ⟨hp_le, hslice, hmclrp, hws2p, hnnp, hltp, hmp⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hp_lt : p.toNat < end0.toNat := by assumption
                                  have hp1_n : (p + 1).toNat = p.toNat + 1 := by
                                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                    rw [BitVec.toNat_add, h1]; omega
                                  have hbin : (wstk[p.toNat]'(by omega) &&& 0x80000000#32) ≠ 0#32 :=
                                    by assumption
                                  have htail' : DenseWatchSliceOk F_cur h.cur_vars.toNat
                                      h.arena_len.toNat ar wstk lit.toNat (p + 1).toNat
                                      (end0.toNat - (p + 1).toNat) := by
                                    rw [hp1_n]
                                    exact denseSlice_bin_tail hp_lt (by omega) hbin hslice
                                  refine tryAddNbr_wp hok.max_vars_lt hcv hvals_len hfl_len
                                    ⟨hmclrp, hws2p, hnnp, hltp, hmp⟩
                                    fun nnq mclrq ws2q mq hokq => ?_
                                  rw [wp_jump]
                                  exact hP (nnq, p + 1, mclrq, ws2q) mq
                                    (by dsimp only; rw [hp1_n]; omega)
                                    ⟨by rw [hp1_n]; omega, htail', hokq⟩
                              · ftactic =>
                                  exact hB (nnp, p + 1, mclrp, ws2p) mp
                                    ⟨hmclrp, hws2p, hnnp, hltp, hmp⟩
                              · ftactic =>
                                  have hp_lt : p.toNat < end0.toNat := by assumption
                                  have hp1_n : (p + 1).toNat = p.toNat + 1 := by
                                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                    rw [BitVec.toNat_add, h1]; omega
                                  have hp2_n : (p + 1 + 1).toNat = p.toNat + 2 := by
                                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                    rw [BitVec.toNat_add, hp1_n, h1]; omega
                                  have hnb : (wstk[p.toNat]'(by omega) &&& 0x80000000#32) = 0#32 :=
                                    by assumption
                                  have hp1_lt : p.toNat + 1 < end0.toNat := by
                                    have h1 : ¬end0.toNat ≤ (p.toNat + 1) % 2 ^ 64 := by assumption
                                    omega
                                  obtain ⟨hcr_ref, hp2_le, htail'⟩ :=
                                    denseSlice_occ_step hp_lt (by omega) hnb hslice
                                  have htail_bv : DenseWatchSliceOk F_cur h.cur_vars.toNat
                                      h.arena_len.toNat ar wstk lit.toNat (p + 1 + 1).toNat
                                      (end0.toNat - (p + 1 + 1).toNat) := by
                                    rwa [hp2_n]
                                  let cr : BitVec 32 := wstk[p.toNat + 1]'(by omega)
                                  have hwf := ha.refs_wf cr.toNat hcr_ref
                                  have hcr_lt : cr.toNat < ar.length := by omega
                                  have hcr2_lt : cr.toNat + 2 < ar.length := by omega
                                  have hsz_eq_ar : (ar[cr.toNat + 2]'hcr2_lt).toNat =
                                      arenaClauseSize ar cr.toNat := by
                                    unfold arenaClauseSize
                                    rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hP (nnp, p + 1 + 1, mclrp, ws2p) mp
                                          (by dsimp only; rw [hp2_n]; omega)
                                          ⟨by rw [hp2_n]; omega, htail_bv,
                                           hmclrp, hws2p, hnnp, hltp, hmp⟩
                                    · ftactic =>
                                        let KSt := BitVec 64 × BitVec 32 × List (BitVec 32) ×
                                          List (BitVec 32)
                                        let KInv : KSt → Mem 64 → Prop :=
                                          fun (nnk, k, mclrk, ws2k) mk =>
                                            k.toNat ≤ (ar[cr.toNat + 2]'hcr2_lt).toNat ∧
                                            NbrOk hp h vals fl ar wvec wstk R nnk mclrk ws2k mk
                                        refine wp_while_state (α := KSt)
                                          (fun st => (st.1, st.2.1, ()))
                                          (fun st => (ar[cr.toNat + 2]'hcr2_lt).toNat -
                                            st.2.1.toNat)
                                          KInv ?_ ?_
                                        · intro _ hK
                                          rw [wp_jump]
                                          exact hK (nnp, 0#32, mclrp, ws2p) mp
                                            ⟨by simp, hmclrp, hws2p, hnnp, hltp, hmp⟩
                                        · rintro _ ⟨nnk, k, mclrk, ws2k⟩ mk
                                            ⟨hk_le, hmclrk, hws2k, hnnk, hltk, hmk⟩ hK
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hk_lt :
                                                    k.toNat < (ar[cr.toNat + 2]'hcr2_lt).toNat := by
                                                  assumption
                                                have hk1_n : (k + 1).toNat = k.toNat + 1 := by
                                                  have h1 : (1 : BitVec 32).toNat = 1 := rfl
                                                  rw [BitVec.toNat_add, h1]; omega
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine tryAddNbr_wp hok.max_vars_lt hcv
                                                      hvals_len hfl_len
                                                      ⟨hmclrk, hws2k, hnnk, hltk, hmk⟩
                                                      fun nnq mclrq ws2q mq hokq => ?_
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        exact hK (nnq, k + 1, mclrq, ws2q) mq
                                                          (by dsimp only; rw [hk1_n]; omega)
                                                          ⟨by rw [hk1_n]; omega, hokq⟩
                                            · ftactic =>
                                                exact hP (nnk, p + 1 + 1, mclrk, ws2k) mk
                                                  (by dsimp only; rw [hp2_n]; omega)
                                                  ⟨by rw [hp2_n]; omega, htail_bv,
                                                   hmclrk, hws2k, hnnk, hltk, hmk⟩
                              · ftactic =>
                                  exact hB (nnp, p, mclrp, ws2p) mp ⟨hmclrp, hws2p, hnnp, hltp, hmp⟩
                          · intro _ _ _ hP
                            exact hP (nn, off0, mclr1, ws21) m1
                              ⟨by rw [hoff0_n, hend0_n]; omega,
                               by rw [hoff0_n, hend0_n,
                                    show watchOff wvec lit.toNat + watchSize wvec lit.toNat -
                                      watchOff wvec lit.toNat = watchSize wvec lit.toNat by omega]
                                  exact hw.slices lit.toNat hlit_lt,
                               hmclr1, hws21, hnn1, hlt1, hm1⟩
                  · ftactic =>
                      exact hAfterLit (nn, mclr1, ws21) m1 ⟨hmclr1, hws21, hnn1, hlt1, hm1⟩
          · ftactic =>
              let ClrSt := BitVec 64 × List (BitVec 32)
              let ClrInv : ClrSt → Mem 64 → Prop := fun (c, mclr') m' =>
                c.toNat ≤ nn.toNat ∧ mclr'.length = h.max_vars.toNat ∧
                (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                  array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
                  array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.min_clr mclr' ⋆
                  array (t := i32) h.work_stk2 ws21 ⋆ R) m'
              refine wp_while_state (α := ClrSt)
                (fun st => (st.1, ())) (fun st => nn.toNat - st.1.toNat) ClrInv ?_ ?_
              · intro _ hC
                rw [wp_jump]; exact hC (0#64, mclr1) m1 ⟨by simp, hmclr1, hm1⟩
              · rintro _ ⟨c, mclrc⟩ mc ⟨hc_le, hmclrc, hmc⟩ hC
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hc_lt : c.toNat < nn.toNat := by assumption
                      have hc1_n : (c + 1).toNat = c.toNat + 1 := by
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl
                        rw [BitVec.toNat_add, h1]; omega
                      have hwc_lt : (ws21[c.toNat]'(by omega)).toNat < h.cur_vars.toNat := by
                        have h0 := hlt1 c.toNat hc_lt
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
                        exact h0
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i pk _ hpk _
                          exact hC (c + 1, pk) _ (by dsimp only; rw [hc1_n]; omega)
                            ⟨by rw [hc1_n]; omega, by omega, by framecalc⟩
                  · ftactic => exact hQ nn mclrc ws21 mc hmclrc hws21 hnn1 hlt1 hmc

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
