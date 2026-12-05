/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Step Proofs for `kissat_congruence_extract_and_clause` (`Proofs.Congruence.ExtractAndSteps`)

Small-footprint FrameCalc proofs (`0` `FullMem`, `0` `Proof.*`) for:
1. `ae_emit_gate_wp`
2. `ae_shell_sort_wp`
3. `ae_ciz_scan_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Reusable IR Expression Builders & `ae_emit_gate_wp` -/

@[expose] public def aeL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

@[expose] public def aeL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public def aeCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public def aeCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

@[expose] public def aeLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

@[expose] public def aeLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a => aeLd32Idx arr a k

@[expose] public def aeSt32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.mul i64) (.var a) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

@[expose] public def aeSt32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (v : Arg V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  aeL2 (.add i64) (.var arr) (.var b) fun c => .store (t := i32) v (.var c) k

@[expose] public def aeLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var idx) fun a =>
  aeL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

@[expose] public def aeLdWvec {V : Ty → Type} {L : List Ty → Type}
    (wvec : V i64) (sl : V i32) (isLen : Bool) (k : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.zext 32 64) (.var sl) fun a =>
  aeL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
  aeL2 (.shl i64) (.var a) (.var b) fun c =>
  match isLen with
  | true => aeL2 (.add i64) (.var c) (.imm (1 : BitVec 64)) fun d =>
      aeLd32Idx wvec d fun ld => aeL1 (.zext 32 64) (.var ld) k
  | false => aeLd32Idx wvec c fun ld => aeL1 (.zext 32 64) (.var ld) k

@[expose] public def aeByteAndEq {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (b : V i8) (mask rhs : BitVec 32)
    (k : V .bool → Expr V L [i64]) : Expr V L [i64] :=
  aeL1 (.trunc 32 8) (.imm mask) fun m8 =>
  aeL1 (.zext 8 32) (.var b) fun b32 =>
  aeL1 (.zext 8 32) (.var m8) fun m32 =>
  aeL2 (.and i32) (.var b32) (.var m32) fun av =>
  aeL1 (.trunc 32 8) (.imm rhs) fun r8 =>
  aeL1 (.zext 8 32) (.var r8) fun r32 => aeCmp32 op (.var av) (.var r32) k

@[expose] public def aeEmitGateExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur : V i64) (lhs arity usz : V i32) (scr base : V i64) (J9 : L [i64]) :
    Expr V L [i64] :=
  aeSt32Idx scr g_cur (.var lhs) (
  aeL2 (.add i64) (.var g_cur) (.imm (1 : BitVec 64)) fun g1 =>
  aeL2 (.mul i64) (.var g1) (.imm (4 : BitVec 64)) fun off1 =>
  aeL2 (.add i64) (.var scr) (.var off1) fun p1 =>
  .group (sig := [[i32]]) (fun (_J10, ()) => .cons (fun (mw, ()) =>
    .store (t := i32) (.var mw) (.var p1) (
    .group (sig := [[i32, i32]]) (fun (J11, ()) =>
      .cons (fun (rk, (j, ())) => aeCmp32 .ult (.var j) (.var usz) fun hj => .jnz (.var hj) (
        aeLd32 base j fun bj =>
        .group (sig := [[i32]]) (fun (_J12, ()) => .cons (fun (rk', ()) =>
          aeL2 (.add i32) (.var j) (.imm (1 : BitVec 32)) fun j1 =>
            .jump J11 (.var rk', (.var j1, ())))
          .nil) fun (J12, ()) =>
        aeCmp32 .ne (.var bj) (.var lhs) fun hne => .jnz (.var hne) (
          aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
          aeL1 (.zext 32 64) (.var rk) fun rk64 =>
          aeL2 (.add i64) (.var g2) (.var rk64) fun g2r =>
          aeL2 (.xor i32) (.var bj) (.imm (1 : BitVec 32)) fun nbj =>
          aeSt32Idx scr g2r (.var nbj) (
            aeL2 (.add i32) (.var rk) (.imm (1 : BitVec 32)) fun rk1 => .jump J12 (.var rk1, ()))
        ) (.jump J12 (.var rk, ()))
      ) (aeL2 (.add i64) (.var g_cur) (.imm (2 : BitVec 64)) fun g2 =>
        aeL1 (.zext 32 64) (.var arity) fun ar64 =>
        aeL2 (.add i64) (.var g2) (.var ar64) fun gn => .jump J9 (.var gn, ())))
      .nil) fun (J11, ()) =>
        .jump J11 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))) .nil) fun (J10, ()) =>
  aeCmp32 .ule (.var arity) (.imm (64 : BitVec 32)) fun hle =>
    .jnz (.var hle) (.jump J10 (.var arity, ())) (
    aeL2 (.shl i32) (.imm (3 : BitVec 32)) (.imm (28 : BitVec 32)) fun hi =>
    aeL2 (.or i32) (.var hi) (.var arity) fun mw => .jump J10 (.var mw, ())))

private abbrev aeGateWriteInv (h : FullHdr) (vs : ArrVals) (usz isel : Nat)
    (g_cur g_cap : BitVec 64) (csel mword : BitVec 32) (scr2 tmp : List (BitVec 32))
    (lmw : List (BitVec 8)) (mclr wsort : List (BitVec 32)) (hp : BitVec 64) (R : Mem 64 → Prop)
    (oi k : BitVec 32) (mk : Mem 64) : Prop :=
  k.toNat ≤ usz ∧ oi.toNat = (if k.toNat ≤ isel then k.toNat else k.toNat - 1) ∧
  ∃ scrk : List (BitVec 32), scrk.length = h.scratch_cap.toNat ∧
    (∀ idx, idx < g_cur.toNat → scrk[idx]? = scr2[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scrk[idx]? = scr2[idx]?) ∧
    scrk[g_cur.toNat]? = some csel ∧ scrk[g_cur.toNat + 1]? = some mword ∧
    (∀ j, j < k.toNat → j ≠ isel → litNeg (vs.work_stk2[j]?.getD 0#32).toNat ∈
      List.map BitVec.toNat (List.take oi.toNat (List.drop (g_cur.toNat + 2) scrk))) ∧
    (∀ t, t < oi.toNat → ∃ j, j < k.toNat ∧ j ≠ isel ∧
      scrk[g_cur.toNat + 2 + t]? = some (vs.work_stk2[j]?.getD 0#32 ^^^ 1#32)) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scrk lmw ⋆ R) mk

public theorem ae_emit_gate_wp {Γ : Env} {maxA : Nat} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {usz : BitVec 32} {isel : Nat} {lhs : BitVec 32}
    {g_len g_cur g_cap : BitVec 64} {tmp mclr wsort scr2 : List (BitVec 32)}
    {lmw : List (BitVec 8)} {R : Mem 64 → Prop} {mg : Mem 64} {J9 : Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (husz3 : 3 ≤ usz.toNat) (hmaxA : maxA ≤ congAndArityMax) (husz_maxA : usz.toNat - 1 ≤ maxA)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (hg_c1 : g_len.toNat ≤ g_cur.toNat)
    (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ j, j < usz.toNat → (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hall_m2 : ∀ k, k < usz.toNat → k ≠ isel →
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        [litNeg (vs.work_stk2[isel]?.getD 0#32).toNat,
         litNeg (vs.work_stk2[k]?.getD 0#32).toNat]))
    (hscr2 : scr2.length = h.scratch_cap.toNat)
    (hpre2 : ∀ idx, idx < g_len.toNat → scr2[idx]? = vs.scratch_buf[idx]?)
    (hhi2 : ∀ idx, g_cap.toNat ≤ idx → scr2[idx]? = vs.scratch_buf[idx]?)
    (hseq2 : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g_cur.toNat 0)
    (hmg : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr2 lmw ⋆ R) mg)
    (hJ9 : ∀ g_nx mn, aeEmitPost maxA hp F_cur h vs g_len g_cap tmp lmw mclr wsort R g_nx mn →
      wp Γ Q X (.jump J9 (.var g_nx, ())) mn) :
    wp Γ Q X (aeEmitGateExpr (V := Val) (L := Cont) g_cur lhs (usz - 1#32) usz
      h.scratch_buf h.work_stk2 J9) mg := by
  have hmxs := hwb.max_vars_lt
  have hscr_lt := hcb.scratch_cap_lt
  unfold dimacsBound at hmxs hscr_lt
  have hcv_le := hwb.cur_vars_le
  have hws2_l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have husz_u31 : usz.toNat < 2 ^ 31 := by have : congAndArityMax = 1000000 := rfl; omega
  have hg_lt_scr : g_cur.toNat < scr2.length := by omega
  have hg1_n : (g_cur + 1#64).toNat = g_cur.toNat + 1 := by bv_omega
  have hg1_lt_scr : (g_cur + 1#64).toNat < scr2.length := by rw [hg1_n]; omega
  let rhs := usz - 1#32
  let mword := if rhs.ule 64#32 then rhs else (3#32 <<< 28) ||| rhs
  obtain ⟨hmok1, hmok2⟩ := ae_mword_ok husz3 (Nat.le_trans husz_maxA hmaxA)
  have hno_flag := ae_mword_no_flag husz3 (Nat.le_trans husz_maxA hmaxA)
  let scrm := scr2.set g_cur.toNat lhs
  have hm_pre : scrm.length = h.scratch_cap.toNat ∧
      (∀ idx, idx < g_cur.toNat → scrm[idx]? = scr2[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx → scrm[idx]? = scr2[idx]?) ∧
      scrm[g_cur.toNat]? = some lhs :=
    ⟨by simp [scrm, hscr2], fun idx hi => by rw [List.getElem?_set_ne (by omega)],
     fun idx hi => by rw [List.getElem?_set_ne (by omega)],
     by rw [List.getElem?_set_self hg_lt_scr]⟩
  dsimp only [aeEmitGateExpr, aeSt32Idx, aeL2, aeL1, aeCmp32, aeLd32, aeLd32Idx]
  rw [ae_carve_emit] at hmg
  unfold ae_emit_mem at hmg
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32]) (fun (mw, ()) mm =>
        mw = mword ∧ (Eq (h.At hp) ⋆ ae_emit_mem h vs tmp lmw mclr wsort scrm ⋆ R) mm) ?_ ?_
      · rintro _ ⟨mw, ⟨⟩⟩ mm ⟨rfl, hmm⟩
        rw [Blocks.get_here]
        unfold ae_emit_mem at hmm
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_pk pk pk_h hpk hm_pk
            have hg1_scrm : (g_cur + 1#64).toNat < scrm.length := by rw [hm_pre.1]; omega
            let scrm1 := scrm.set (g_cur + 1#64).toNat mword
            have hpk_eq : pk = scrm1 := by
              rw [pk_h, show (((g_cur + 1#64) * 4#64).toNat / 4) = (g_cur + 1#64).toNat from by
                bv_omega]
            rw [hpk_eq] at hm_pk
            have hscrm1_len : scrm1.length = h.scratch_cap.toNat := by simp [scrm1, hm_pre.1]
            have hscrm1_pre : ∀ idx, idx < g_cur.toNat → scrm1[idx]? = scr2[idx]? :=
              fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hm_pre.2.1 idx hi
            have hscrm1_hi : ∀ idx, g_cap.toNat ≤ idx → scrm1[idx]? = scr2[idx]? := fun idx hi => by
              rw [List.getElem?_set_ne (by omega)]; exact hm_pre.2.2.1 idx hi
            have hscrm1_g0 : scrm1[g_cur.toNat]? = some lhs := by
              rw [List.getElem?_set_ne (by omega)]; exact hm_pre.2.2.2
            have hscrm1_g1 : scrm1[g_cur.toNat + 1]? = some mword := by
              rw [← hg1_n, List.getElem?_set_self hg1_scrm]
            refine wp_loop_inv (ts := [i32, i32])
              (fun (rk, j, ()) mk =>
                aeGateWriteInv h vs usz.toNat isel g_cur g_cap lhs mword scr2 tmp lmw mclr wsort
                  hp R rk j mk)
              (fun (_, j, ()) _ => usz.toNat - j.toNat) ?_ ?_
            · intro Jk hJk
              sym =>
                fsteps
                ftactic =>
                  have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scrm1 lmw ⋆ R) m_pk := by
                    rw [ae_carve_emit]; unfold ae_emit_mem; simpa only [sep_assoc] using hm_pk
                  refine ⟨Nat.zero_le _, by simp, scrm1, hscrm1_len, hscrm1_pre, hscrm1_hi,
                    hscrm1_g0, hscrm1_g1, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun t ht => absurd ht (Nat.not_lt_zero _), hm_pk'⟩
            · rintro Jk ⟨oi, k5, ⟨⟩⟩ mk ⟨hk5_le, hoi, scrk, hscrk, hpk, hhi_k, hgk0, hgk1,
                hk_has, hk_mem, hmk⟩ ihk
              rw [Blocks.get_here]
              rw [ae_carve_emit] at hmk
              unfold ae_emit_mem at hmk
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk5_lt : k5.toNat < usz.toNat := by assumption
                    have hk5_ws2 : k5.toNat < vs.work_stk2.length := by omega
                    have hk51_n : (k5 + 1#32).toNat = k5.toNat + 1 := by bv_omega
                    refine wp_join_group (ts := [i32]) (fun (oi', ()) mk' =>
                      aeGateWriteInv h vs usz.toNat isel g_cur g_cap lhs mword scr2 tmp lmw mclr
                        wsort hp R oi' (k5 + 1#32) mk') ?_ ?_
                    · rintro _ ⟨oi', ⟨⟩⟩ mk' hnext
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic => bv_omega
                        · ftactic => exact hnext
                    · intro Jo hJo
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i m_pk pk pk_h hpk_l hm_pk
                            have hne : vs.work_stk2[k5.toNat]'hk5_ws2 ≠ lhs := by assumption
                            have hne_nat : k5.toNat ≠ isel := by
                              intro heq; subst heq; apply hne; rw [hlhs_ws]
                            have hoi_lt : oi.toNat < usz.toNat - 1 := by
                              rw [hoi]; split <;> omega
                            have hg2_bd : g_cur.toNat + 2 + oi.toNat < scrk.length := by
                              rw [hscrk]; omega
                            have hstep := ae_gateLoop_write_step hk5_lt hisel_lt (by omega)
                              hne_nat hoi hscrk hg_room hg_cap hk5_ws2 hpk hgk0 hgk1 hk_has hk_mem
                              hhi_k
                            let scrk' := scrk.set (g_cur.toNat + 2 + oi.toNat)
                              (vs.work_stk2[k5.toNat]'hk5_ws2 ^^^ 1#32)
                            have hpk_eq : pk = scrk' := by
                              rw [pk_h,
                                show (((g_cur + 2#64 + BitVec.setWidth 64 oi) * 4#64).toNat / 4) =
                                  g_cur.toNat + 2 + oi.toNat from by bv_omega]
                            rw [hpk_eq] at hm_pk
                            have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scrk' lmw ⋆ R)
                                m_pk := by
                              rw [ae_carve_emit]; unfold ae_emit_mem
                              simpa only [sep_assoc] using hm_pk
                            exact ⟨by omega, by rw [hk51_n]; exact hstep.1, scrk',
                              hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
                              hstep.2.2.2.2.2.1,
                              by rw [hk51_n]; exact hstep.2.2.2.2.2.2.1,
                              fun t ht => match hstep.2.2.2.2.2.2.2 t ht with
                                | ⟨j, hj1, hj2, hsq⟩ => ⟨j, by rw [hk51_n]; exact hj1, hj2, hsq⟩,
                              hm_pk'⟩
                        · ftactic =>
                            have heq_bj : vs.work_stk2[k5.toNat]'hk5_ws2 = lhs := by assumption
                            have hk5_eq : k5.toNat = isel := by
                              rw [hlhs_ws] at heq_bj
                              exact Classical.byContradiction fun hne =>
                                hws2_nd k5.toNat hk5_lt isel hisel_lt hne (by
                                  rw [List.getElem?_eq_getElem hk5_ws2,
                                    List.getElem?_eq_getElem hisel_cv, Option.getD_some,
                                    Option.getD_some, heq_bj])
                            have hmk' : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scrk lmw ⋆ R)
                                mk := by
                              rw [ae_carve_emit]; unfold ae_emit_mem
                              simpa only [sep_assoc] using hmk
                            exact ⟨by omega, by rw [hoi, hk5_eq]; split <;> split <;> omega,
                              scrk, hscrk, hpk, hhi_k, hgk0, hgk1,
                              fun j hj1 hj2 => hk_has j (by omega) hj2,
                              fun t ht => match hk_mem t ht with
                                | ⟨j, hj1, hj2, hsq⟩ => ⟨j, by omega, hj2, hsq⟩,
                              hmk'⟩
                · ftactic =>
                    have hk5_eq : k5.toNat = usz.toNat := by omega
                    have hgk0' : scrk[g_cur.toNat]? = some (vs.work_stk2[isel]'hisel_cv) := by
                      rwa [← hlhs_ws]
                    have hpost := ae_gateLoop_done hisel_lt husz_maxA husz_cv
                      (by omega) hg_c1 hg_room hg_cap
                      hscrk hws2_lt hisel_cv hent hall_m2 hmok1 hmok2 hno_flag hpre2 hhi2 hseq2
                      hpk hhi_k hgk0' hgk1 hk5_eq hoi hk_has hk_mem
                    have hmk' : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scrk lmw ⋆ R) mk := by
                      rw [ae_carve_emit]; unfold ae_emit_mem; simpa only [sep_assoc] using hmk
                    exact hJ9 (g_cur + 2#64 + BitVec.setWidth 64 (usz - 1#32)) mk
                      ⟨hpost.1, hpost.2.1, scrk, hscrk, hpost.2.2.1, hpost.2.2.2.1,
                        hpost.2.2.2.2, hmk'⟩
      · intro Jmw hJmw
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m_m pk pk_h _ hm_m
              have hle : (usz - 1#32).toNat ≤ 64 := by bv_omega
              have hpk_eq : pk = scrm := by
                rw [pk_h, show ((g_cur * 4#64).toNat / 4) = g_cur.toNat from by bv_omega]
              rw [hpk_eq] at hm_m
              have hmm' : (Eq (h.At hp) ⋆ ae_emit_mem h vs tmp lmw mclr wsort scrm ⋆ R) m_m := by
                unfold ae_emit_mem; simpa only [sep_assoc] using hm_m
              exact ⟨ae_mword_le usz hle, hmm'⟩
          · ftactic =>
              rename_i m_m pk pk_h _ hm_m
              have hgt : ¬ (usz - 1#32).toNat ≤ 64 := by bv_omega
              have hpk_eq : pk = scrm := by
                rw [pk_h, show ((g_cur * 4#64).toNat / 4) = g_cur.toNat from by bv_omega]
              rw [hpk_eq] at hm_m
              have hmm' : (Eq (h.At hp) ⋆ ae_emit_mem h vs tmp lmw mclr wsort scrm ⋆ R) m_m := by
                unfold ae_emit_mem; simpa only [sep_assoc] using hm_m
              exact ⟨ae_mword_gt usz hgt, hmm'⟩

/-! ## 2. Shell Sort Proof (`ae_shell_sort_wp`) -/

@[expose] public def aeShellSortExpr {V : Ty → Type} {L : List Ty → Type}
    (ncand : V i32) (tmp mclr : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  aeL2 (.udiv 32) (.var ncand) (.imm (3 : BitVec 32)) fun n3 =>
  .group (sig := [[i32]]) (fun (J2, ()) => .cons (fun (gap, ()) =>
    aeCmp32 .ult (.var gap) (.var n3) fun hlt => .jnz (.var hlt) (
      aeL2 (.mul i32) (.imm (3 : BitVec 32)) (.var gap) fun g3 =>
      aeL2 (.add i32) (.var g3) (.imm (1 : BitVec 32)) fun g31 => .jump J2 (.var g31, ())
    ) (.group (sig := [[i32]]) (fun (J3, ()) => .cons (fun (gap, ()) =>
      aeCmp32 .ugt (.var gap) (.imm (0 : BitVec 32)) fun hpos => .jnz (.var hpos) (
        .group (sig := [[i32]]) (fun (J4, ()) => .cons (fun (si, ()) =>
          aeCmp32 .ult (.var si) (.var ncand) fun hsi => .jnz (.var hsi) (
            aeLd32 tmp si fun vc => aeLd32 mclr si fun vd =>
            .group (sig := [[i32]]) (fun (_J5, ()) => .cons (fun (sj, ()) =>
              aeSt32 tmp sj (.var vc) (aeSt32 mclr sj (.var vd) (
              aeL2 (.add i32) (.var si) (.imm (1 : BitVec 32)) fun si1 => .jump J4 (.var si1, ()))))
              .nil) fun (J5, ()) =>
            .group (sig := [[i32]]) (fun (J6, ()) => .cons (fun (sj, ()) =>
              aeCmp32 .uge (.var sj) (.var gap) fun hsj => .jnz (.var hsj) (
                aeL2 (.sub i32) (.var sj) (.var gap) fun pj =>
                aeLd32 mclr pj fun pd => aeLd32 tmp pj fun pc =>
                aeCmp32 .ult (.var pd) (.var vd) fun hpd =>
                  .jnz (.var hpd) (.jump J5 (.var sj, ())) (
                .group (sig := [[]]) (fun (_J7, ()) => .cons (fun () =>
                  aeSt32 tmp sj (.var pc) (aeSt32 mclr sj (.var pd) (.jump J6 (.var pj, ()))))
                  .nil) fun (J7, ()) =>
                aeCmp32 .eq (.var pd) (.var vd) fun heq => .jnz (.var heq) (
                  aeCmp32 .ule (.var pc) (.var vc) fun hle => .jnz (.var hle)
                    (.jump J5 (.var sj, ())) (.jump J7 ())) (.jump J7 ()))
              ) (.jump J5 (.var sj, ()))) .nil) fun (J6, ()) => .jump J6 (.var si, ())
          ) (aeL2 (.udiv 32) (.var gap) (.imm (3 : BitVec 32)) fun g' => .jump J3 (.var g', ())))
          .nil) fun (J4, ()) => .jump J4 (.var gap, ())
      ) k) .nil) fun (J3, ()) => .jump J3 (.var gap, ()))) .nil) fun (J2, ()) =>
  .jump J2 (.imm (1 : BitVec 32), ())

private abbrev aeShellInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (usz ncand : Nat)
    (lm : List (BitVec 8)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ tmp mclr : List (BitVec 32), tmp.length = h.max_vars.toNat ∧
    mclr.length = h.max_vars.toNat ∧ aeCandsOk vs.work_stk2 tmp usz ncand ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr vs.wsort vs.scratch_buf lm ⋆ R) m

public theorem ae_shell_sort_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {usz ncand : BitVec 32} {tmp1 mclr1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (htl : tmp1.length = h.max_vars.toNat) (hmclrl : mclr1.length = h.max_vars.toNat)
    (hnc_pos : 0 < ncand.toNat) (hnc_le : ncand.toNat ≤ usz.toNat)
    (hca1 : aeCandsOk vs.work_stk2 tmp1 usz.toNat ncand.toNat)
    (hm1 : (Eq (h.At hp) ⋆ ae_mem h vs tmp1 mclr1 vs.wsort vs.scratch_buf lm1 ⋆ R) m1)
    (hk : ∀ tmp' mclr' m', tmp'.length = h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
      aeCandsOk vs.work_stk2 tmp' usz.toNat ncand.toNat →
      (Eq (h.At hp) ⋆ ae_mem h vs tmp' mclr' vs.wsort vs.scratch_buf lm1 ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (aeShellSortExpr (V := Val) (L := Cont) ncand h.tmp_lits h.min_clr k) m1 := by
  have hmxs := hwb.max_vars_lt
  have hcv_le := hwb.cur_vars_le
  unfold dimacsBound at hmxs
  have hnc_lt_mv : ncand.toNat ≤ h.max_vars.toNat := by omega
  have hnc_3 : (ncand / 3#32).toNat = ncand.toNat / 3 := by
    rw [BitVec.toNat_udiv]; rfl
  dsimp only [aeShellSortExpr, aeL2, aeL1, aeCmp32, aeLd32, aeSt32, aeLd32Idx]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32]) (fun (gap, _) m =>
          1 ≤ gap.toNat ∧ gap.toNat ≤ ncand.toNat ∧ m = m1)
        (fun (gap, _) _ => (ncand / 3#32).toNat - gap.toNat) ?_ ?_
      · intro Jg hJg
        sym =>
          fsteps
          ftactic => exact ⟨by bv_omega, rfl⟩
      · rintro Jg ⟨gap, ⟨⟩⟩ mg ⟨hgp1, hgp_le, rfl⟩ ihg
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : gap.toNat < ncand.toNat / 3 := by rw [← hnc_3]; assumption
              have hg31 : (3 * gap + 1).toNat = 3 * gap.toNat + 1 := by bv_omega
              rw [hg31, hnc_3]; omega
          · ftactic =>
              have hlt : gap.toNat < ncand.toNat / 3 := by rw [← hnc_3]; assumption
              have hg31 : (3 * gap + 1).toNat = 3 * gap.toNat + 1 := by bv_omega
              exact ⟨by rw [hg31]; omega, by rw [hg31]; omega, rfl⟩
          · ftactic =>
              refine wp_loop_inv (ts := [i32])
                (fun (gap', _) m => gap'.toNat ≤ ncand.toNat ∧
                  aeShellInv hp h vs usz.toNat ncand.toNat lm1 R m)
                (fun (gap', _) _ => gap'.toNat) ?_ ?_
              · intro J3 hJ3
                sym =>
                  fsteps
                  ftactic => exact ⟨hgp_le, tmp1, mclr1, htl, hmclrl, hca1, hm1⟩
              · rintro J3 ⟨gap', ⟨⟩⟩ m3 ⟨hgp'_le, tmps, mclrs, hts, hmcs, hcas, hm3⟩ ih3
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgp_pos : 0 < gap'.toNat := by bv_omega
                      refine wp_loop_inv (ts := [i32])
                        (fun (si, _) m => gap'.toNat ≤ si.toNat ∧ si.toNat ≤ ncand.toNat ∧
                          aeShellInv hp h vs usz.toNat ncand.toNat lm1 R m)
                        (fun (si, _) _ => ncand.toNat - si.toNat) ?_ ?_
                      · intro J4 hJ4
                        sym =>
                          fsteps
                          ftactic =>
                            exact ⟨Nat.le_refl _, by omega, tmps, mclrs, hts, hmcs, hcas, hm3⟩
                      · rintro J4 ⟨si, ⟨⟩⟩ m4
                          ⟨hsi_ge, hsi_le, tmpi, mclri, hti, hmci, hcai, hm4⟩ ih4
                        rw [Blocks.get_here]
                        rw [ae_carve_sort] at hm4
                        unfold ae_sort_mem at hm4
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsi_lt : si.toNat < ncand.toNat := by assumption
                              have hsi_ti : si.toNat < tmpi.length := by omega
                              have hsi_mc : si.toNat < mclri.length := by omega
                              let vc := tmpi[si.toNat]'hsi_ti
                              let vd := mclri[si.toNat]'hsi_mc
                              have hvc_ok : ∃ i, i < usz.toNat ∧
                                  vc = vs.work_stk2[i]?.getD 0#32 := by
                                obtain ⟨i, hi, heq⟩ := hcai si.toNat hsi_lt
                                refine ⟨i, hi, Option.some.inj ?_⟩
                                rw [← heq, List.getElem?_eq_getElem hsi_ti]
                              have hsi1 : (si + 1#32).toNat = si.toNat + 1 := by bv_omega
                              refine wp_join_group (ts := [i32]) (fun (sj, _) mj =>
                                  sj.toNat < ncand.toNat ∧
                                  aeShellInv hp h vs usz.toNat ncand.toNat lm1 R mj) ?_ ?_
                              · rintro _ ⟨sj, ⟨⟩⟩ mj
                                  ⟨hsj_lt, tmps', mclrs', hts', hmcs', hcas', hm5⟩
                                rw [Blocks.get_here]
                                have hsj_t' : sj.toNat < tmps'.length := by omega
                                have hsj_m' : sj.toNat < mclrs'.length := by omega
                                rw [ae_carve_sort] at hm5
                                unfold ae_sort_mem at hm5
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hsi1' : (si + 1).toNat = si.toNat + 1 := by bv_omega
                                      rw [hsi1']; omega
                                  · ftactic =>
                                      rename_i _ pk1_h _ _ m_pk _ pk2_h _ hm_pk
                                      rw [pk1_h, pk2_h] at hm_pk
                                      have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs
                                          (tmps'.set sj.toNat vc) (mclrs'.set sj.toNat vd) vs.wsort
                                          vs.scratch_buf lm1 ⋆ R) m_pk := by
                                        rw [ae_carve_sort]; unfold ae_sort_mem
                                        simpa only [sep_assoc] using hm_pk
                                      have hsi1' : (si + 1).toNat = si.toNat + 1 := by bv_omega
                                      exact ⟨by rw [hsi1']; omega, by rw [hsi1']; omega,
                                        tmps'.set sj.toNat vc, mclrs'.set sj.toNat vd,
                                        by simp [hts'], by simp [hmcs'],
                                        ae_cands_set hcas' hsj_t' hvc_ok, hm_pk'⟩
                              · intro J5 hJ5
                                refine wp_loop_inv (ts := [i32]) (fun (sj, _) mj =>
                                    sj.toNat < ncand.toNat ∧
                                    aeShellInv hp h vs usz.toNat ncand.toNat lm1 R mj)
                                  (fun (sj, _) _ => sj.toNat) ?_ ?_
                                · intro J6 hJ6
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      have hm4' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri vs.wsort
                                          vs.scratch_buf lm1 ⋆ R) m4 := by
                                        rw [ae_carve_sort]; unfold ae_sort_mem
                                        simpa only [sep_assoc] using hm4
                                      exact ⟨hsi_lt, tmpi, mclri, hti, hmci, hcai, hm4'⟩
                                · rintro J6 ⟨sj, ⟨⟩⟩ m6
                                    ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6⟩ ih6
                                  rw [Blocks.get_here]
                                  have hsj_tj : sj.toNat < tmpj.length := by omega
                                  have hsj_mj : sj.toNat < mclrj.length := by omega
                                  rw [ae_carve_sort] at hm6
                                  unfold ae_sort_mem at hm6
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hm6' : (Eq (h.At hp) ⋆ ae_mem h vs tmpj mclrj
                                            vs.wsort vs.scratch_buf lm1 ⋆ R) m6 := by
                                          rw [ae_carve_sort]; unfold ae_sort_mem
                                          simpa only [sep_assoc] using hm6
                                        exact ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6'⟩
                                    · ftactic =>
                                        have hsj_ge : gap'.toNat ≤ sj.toNat := by bv_omega
                                        have hpj_n : (sj - gap').toNat = sj.toNat - gap'.toNat := by
                                          bv_omega
                                        have hpj_mj : (sj - gap').toNat < mclrj.length := by
                                          rw [hpj_n]; omega
                                        have hpj_tj : (sj - gap').toNat < tmpj.length := by
                                          rw [hpj_n]; omega
                                        let pd := mclrj[(sj - gap').toNat]'hpj_mj
                                        let pc := tmpj[(sj - gap').toNat]'hpj_tj
                                        have hpc_ok : ∃ i, i < usz.toNat ∧
                                            pc = vs.work_stk2[i]?.getD 0#32 := by
                                          obtain ⟨i, hi, heq⟩ := hcaj (sj - gap').toNat (by omega)
                                          refine ⟨i, hi, Option.some.inj ?_⟩
                                          rw [← heq, List.getElem?_eq_getElem hpj_tj]
                                        refine wp_join_group (ts := []) (fun _ m7 =>
                                          m7 = m6) ?_ ?_
                                        · rintro _ ⟨⟩ m7 rfl
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => omega
                                            · ftactic =>
                                                rename_i _ pk1_h _ _ m_pk _ pk2_h _ hm_pk
                                                rw [pk1_h, pk2_h] at hm_pk
                                                have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs
                                                    (tmpj.set sj.toNat pc) (mclrj.set sj.toNat pd)
                                                    vs.wsort vs.scratch_buf lm1 ⋆ R) m_pk := by
                                                  rw [ae_carve_sort]; unfold ae_sort_mem
                                                  simpa only [sep_assoc] using hm_pk
                                                exact ⟨by omega, tmpj.set sj.toNat pc,
                                                  mclrj.set sj.toNat pd, by simp [htj],
                                                  by simp [hmcj],
                                                  ae_cands_set hcaj hsj_tj hpc_ok, hm_pk'⟩
                                        · intro J7 hJ7
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hm6' : (Eq (h.At hp) ⋆ ae_mem h vs tmpj mclrj
                                                    vs.wsort vs.scratch_buf lm1 ⋆ R) m6 := by
                                                  rw [ae_carve_sort]; unfold ae_sort_mem
                                                  simpa only [sep_assoc] using hm6
                                                exact ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6'⟩
                                            · ftactic => rfl
                                            · ftactic => rfl
                                    · ftactic =>
                                        have hm6' : (Eq (h.At hp) ⋆ ae_mem h vs tmpj mclrj
                                            vs.wsort vs.scratch_buf lm1 ⋆ R) m6 := by
                                          rw [ae_carve_sort]; unfold ae_sort_mem
                                          simpa only [sep_assoc] using hm6
                                        exact ⟨hsj_lt, tmpj, mclrj, htj, hmcj, hcaj, hm6'⟩
                          · ftactic =>
                              have hg'_div : (gap' / 3).toNat = gap'.toNat / 3 := by
                                rw [BitVec.toNat_udiv]; rfl
                              rw [hg'_div]; omega
                          · ftactic =>
                              have hg'_div : (gap' / 3).toNat = gap'.toNat / 3 := by
                                rw [BitVec.toNat_udiv]; rfl
                              have hm4' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri vs.wsort
                                  vs.scratch_buf lm1 ⋆ R) m4 := by
                                rw [ae_carve_sort]; unfold ae_sort_mem
                                simpa only [sep_assoc] using hm4
                              exact ⟨by rw [hg'_div]; omega, tmpi, mclri, hti, hmci, hcai, hm4'⟩
                  · ftactic => exact hk tmps mclrs m3 hts hmcs hcas hm3

/-! ## 3. First-Candidate Watch Scan Proof (`ae_ciz_scan_wp`) -/

public theorem aeListGetElemCongr {α : Type _} {l : List α} {i j : Nat}
    (hij : i = j) (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst hij; rfl

@[expose] public def aeCizScanExpr {V : Ty → Type} {L : List Ty → Type}
    (ticks tick_lim nlits off64 wend64 : V i64) (sn not_lhs : V i32)
    (wstk lm mclr : V i64) (Jw : L [i64, i32, i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i32, i64]]) (fun (J9, ()) =>
    .cons (fun (tki, (mc, (wi, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
      .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
        aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
        aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
        .group (sig := [[i32, i64]]) (fun (_J10, ()) => .cons (fun (sn', (wn, ())) =>
          .jump J9 (.var t1, (.var sn', (.var wn, ())))) .nil) fun (J10, ()) =>
        aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb => .jnz (.var hb) (
          aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sn', ()) =>
            .jump J10 (.var sn', (.var w1, ()))) .nil) fun (J11, ()) =>
          aeL1 (.zext 32 64) (.var ot) fun ot64 =>
          aeCmp64 .ult (.var ot64) (.var nlits) fun hol => .jnz (.var hol) (
          aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
            aeLd8 lm ot fun lmo => aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
            aeL1 (.zext 8 32) (.var lmo) fun b32 => aeL1 (.zext 8 32) (.var u1) fun u32 =>
            aeCmp32 .eq (.var b32) (.var u32) fun h1 => .jnz (.var h1) (
              aeL1 (.zext 32 64) (.var ot) fun o64 =>
              aeL2 (.add i64) (.var lm) (.var o64) fun p =>
              aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun v3 =>
              .store (t := i8) (.var v3) (.var p) (aeSt32 mclr mc (.var ot) (
                aeL2 (.add i32) (.var mc) (.imm (1 : BitVec 32)) fun mc1 =>
                .jump J11 (.var mc1, ())))
            ) (.jump J11 (.var mc, ()))
          ) (.jump J11 (.var mc, ()))) (.jump J11 (.var mc, ()))
        ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
          (.jump Jw (.var t1, (.var mc, (.var w1, ()))))
          (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
            .jump J10 (.var mc, (.var w2, ()))))
      ) (.jump Jw (.var tki, (.var mc, (.var wi, ())))))
      (.jump Jw (.var tki, (.var mc, (.var wi, ()))))) .nil) fun (J9, ()) =>
  .jump J9 (.var ticks, (.var sn, (.var off64, ())))

private abbrev aeScanOuterInv (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (usz isel : Nat)
    (lhs : BitVec 32) (tmp _mclr wsort scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (wend64 widx : BitVec 64) (sn : BitVec 32) (mw : Mem 64) : Prop :=
  widx.toNat ≤ wend64.toNat ∧
  aeSliceOk F_cur h alen ar vs.watch_stk lhs widx wend64 ∧
  ∃ lmw mclrw, aeScanInv hp F_cur h vs usz isel lhs tmp mclrw wsort scr R sn lmw mw

public theorem ae_ciz_scan_wp {Γ : Env} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {alen : Nat} {ar : List (BitVec 32)} {vs : ArrVals} {usz : BitVec 32}
    {tick_lim ticks : BitVec 64} {sn lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)}
    {R : Mem 64 → Prop} {mi : Mem 64} {Jw : Cont [i64, i32, i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (_hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz_u31 : usz.toNat < 2 ^ 31) (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i, i < usz.toNat → (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hlmi : lmi.length = 2 * h.max_vars.toNat) (hmci : mclri.length = h.max_vars.toNat)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi) (hsn_z : sn = 0#32)
    (hlm_all1 : ∀ k, k < usz.toNat →
      lmi[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hnl_w0 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat < vs.watch_vec.length)
    (hnl_w1 : ((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat < vs.watch_vec.length)
    (hJw : ∀ tkw snw wpb mw,
      (snw.toNat ≤ usz.toNat - 1 ∧ ∃ lmw mclrw,
        aeScanInv hp F_cur h vs usz.toNat isel (lhs ^^^ 1#32) tmpi mclrw wsorti scri R snw lmw
          mw) →
      wp Γ Q X (.jump Jw (.var tkw, (.var snw, (.var wpb, ())))) mw) :
    let off64 := BitVec.setWidth 64
      (vs.watch_vec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat]'hnl_w0)
    let wend64 := off64 + BitVec.setWidth 64
      (vs.watch_vec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64 + 1#64).toNat]'hnl_w1)
    wp Γ Q X (aeCizScanExpr (V := Val) (L := Cont) ticks tick_lim
      (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64) off64 wend64 sn (lhs ^^^ 1#32)
      h.watch_stk h.lit_mark h.min_clr Jw) mi := by
  have hmxs := hwb.max_vars_lt
  have hwc := hwb.wcap_lt
  unfold dimacsBound at hmxs hwc
  have hcv_le := hwb.cur_vars_le
  have hwsl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat := ae_not_lt hlhs_lt
  have hnl_i0 : ((not_lhs.setWidth 64) <<< 1#64).toNat = 2 * not_lhs.toNat := by
    change ((not_lhs.setWidth 64) <<< (1 : Nat)).toNat = 2 * not_lhs.toNat
    rw [ae_bv64_shl1_nat_eq (by rw [ae_bv32_zext64_toNat]; omega),
      ae_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnl_i1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * not_lhs.toNat + 1 := by
    rw [BitVec.toNat_add, hnl_i0, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hw_ub, hw_sl⟩ := ae_mode_slices hwb hwt hnl_lt
  let off64 := BitVec.setWidth 64
    (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0)
  let wend64 := off64 + BitVec.setWidth 64
    (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)
  have hoff_nat : off64.toNat = watchOff vs.watch_vec not_lhs.toNat :=
    ae_wvec_off hnl_i0 hnl_w0
  have hadd_nat : (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0).toNat +
      (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1).toNat =
      watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat :=
    ae_wvec_add_toNat hnl_i0 hnl_i1 hnl_w0 hnl_w1
  have hwend_nat : wend64.toNat = watchOff vs.watch_vec not_lhs.toNat +
      watchSize vs.watch_vec not_lhs.toNat := by
    have hlo : off64.toNat + (BitVec.setWidth 64
        (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)).toNat =
        watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat := by
      dsimp only [off64]; rw [ae_bv32_zext64_toNat, ae_bv32_zext64_toNat, hadd_nat]
    dsimp only [wend64]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact hlo
  have hwend_bd : wend64.toNat ≤ h.wcap.toNat := by rw [hwend_nat]; exact hw_ub
  have hslice_init : aeSliceOk F_cur h alen ar vs.watch_stk not_lhs off64 wend64 := by
    simpa only [aeSliceOk, hoff_nat, hwend_nat, Nat.add_sub_cancel_left] using hw_sl
  have hnlits_eq : (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
    have hc64 : (BitVec.ofNat 64 h.cur_vars.toNat).toNat = h.cur_vars.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [ae_bv64_shl1_nat_eq (by rw [hc64]; omega), hc64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [aeCizScanExpr, aeL1, aeL2, aeCmp32, aeCmp64, aeLd32Idx, aeLd8, aeSt32]
  refine wp_loop_inv (ts := [i64, i32, i64])
    (fun (tkw, mcnt, w_idx, ()) mw => off64.toNat ≤ w_idx.toNat ∧
      aeScanOuterInv hp F_cur h alen ar vs usz.toNat isel not_lhs tmpi mclri wsorti scri R
        wend64 w_idx mcnt mw)
    (fun (_, _, w_idx, ()) _ => wend64.toNat - w_idx.toNat) ?_ ?_
  · intro L0 hL0
    sym =>
      fsteps
      ftactic =>
        have hinit := ae_scan0_init_all (F_cur := F_cur) (isel := isel) hws2_lt hcv_le
          hlm_all1 hbi.1 not_lhs
        exact ⟨Nat.le_refl _, by rw [hoff_nat, hwend_nat]; omega, hslice_init, lmi, mclri, hlmi,
          hmci, hbi, fun _ hr => absurd (hsn_z ▸ hr) (Nat.not_lt_zero _),
          by rw [hsn_z]; exact hinit.1, hinit.2, hmi⟩
  · rintro _ ⟨tkw, mcnt, w_idx, ⟨⟩⟩ mw ⟨hw_ge, hw_le, hslice, lmw, mclrw, hlmw, hmcrw,
        hbw, hsvw, hcntw, hentw, hmw⟩ ihw
    rw [Blocks.get_here]
    have hsn_le_w : mcnt.toNat ≤ usz.toNat - 1 := by
      have hle := ae_countP_le_excl usz.toNat isel (aeMarkGood lmw vs.work_stk2)
      simp [hisel_lt] at hle; rw [hcntw]; exact hle
    have hw_exit : wp Γ Q X (.jump Jw (.var tkw, (.var mcnt, (.var w_idx, ())))) mw :=
      hJw tkw mcnt w_idx mw ⟨hsn_le_w, lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hmw⟩
    rw [ae_mem_eq_scan] at hmw
    unfold ae_scan_mem at hmw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw_lt : w_idx.toNat < wend64.toNat := by assumption
          have hrem_pos : 0 < wend64.toNat - w_idx.toNat := by omega
          obtain ⟨w0, hw0_some, hw0_cases⟩ := cg_slice_pop_step hslice hrem_pos
          have hw_wstk : w_idx.toNat < vs.watch_stk.length := by omega
          have hw0_eq : vs.watch_stk[w_idx.toNat]'hw_wstk = w0 :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hw0_some)
          have hidx_4 : (w_idx * 4#64).toNat / 4 = w_idx.toNat := by bv_omega
          have hidx_4' : w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = w_idx.toNat := by omega
          have hw_wstk4 : w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 < vs.watch_stk.length := by
            omega
          let ot_load := vs.watch_stk[w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hw_wstk4
          have hw0_4 : ot_load = w0 := by
            rw [← hw0_eq]; exact aeListGetElemCongr hidx_4' hw_wstk4 hw_wstk
          refine wp_join_group (ts := [i32, i64]) (fun (sn_nx, w_nx, ()) mv =>
              w_idx.toNat < w_nx.toNat ∧ aeScanOuterInv hp F_cur h alen ar vs usz.toNat isel
                not_lhs tmpi mclri wsorti scri R wend64 w_nx sn_nx mv) ?_ ?_
          · rintro _ ⟨sn_nx, w_nx, ⟨⟩⟩ mv ⟨hwn_gt, hwn_le, hsn, lmv, mclrv, hlmv, hmcv,
                hbv, hsvv, hcntv, hentv, hmv⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => omega
              · ftactic =>
                  exact ⟨Nat.le_trans hw_ge (Nat.le_of_lt hwn_gt), hwn_le, hsn, lmv, mclrv,
                    hlmv, hmcv, hbv, hsvv, hcntv, hentv, hmv⟩
          · intro Jv hJv
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                    rw [← hw0_4]; intro h0; exact absurd h0 (by assumption)
                  rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
                  · have hwi1 : (w_idx + 1#64).toNat = w_idx.toNat + 1 := by bv_omega
                    have hst := ae_watch_step Nat.zero_lt_one hwi1 (by omega) hslice_nx
                    refine wp_join_group (ts := [i32]) (fun (mc_nx, ()) mm => ∃ lmv mclrv,
                        aeScanInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclrv wsorti scri R
                          mc_nx lmv mm) ?_ ?_
                    · rintro _ ⟨mc_nx, ⟨⟩⟩ mm ⟨lmv, mclrv, h⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps
                        ftactic => exact ⟨hst.1, hst.2.1, hst.2.2, lmv, mclrv, h⟩
                    · intro Jm hJm
                      have hstay_m : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrw wsorti scri lmw ⋆ R)
                          mw := by
                        rw [ae_mem_eq_scan]; unfold ae_scan_mem; simpa only [sep_assoc] using hmw
                      have hstay : Jm (mcnt, ()) mw :=
                        hJm (mcnt, ()) mw
                          ⟨lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw, hentw, hstay_m⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ pk1_h _ _ m_pk _ pk2_h _ hm_pk
                            let other := ot_load &&& 2147483647#32
                            have hot_eq_w : other = w0 &&& 2147483647#32 := by
                              dsimp only [other]; rw [hw0_4]
                            have hot_lt_cv : other.toNat < 2 * h.cur_vars.toNat := by
                              have h1 : other.toNat % 2 ^ 64 <
                                  (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64).toNat := by
                                assumption
                              rw [Nat.mod_eq_of_lt (Nat.lt_trans other.isLt
                                (by decide : 2 ^ 32 < 2 ^ 64)), hnlits_eq] at h1
                              exact h1
                            have hot_lt : other.toNat < 2 * h.max_vars.toNat := by omega
                            have hot_ne : other ≠ not_lhs := by assumption
                            have hot_lm : other.toNat < lmw.length := by rw [hlmw]; exact hot_lt
                            have hmk1 : lmw[other.toNat]'hot_lm = 1#8 := by
                              apply BitVec.eq_of_toNat_eq
                              have h1 : BitVec.setWidth 32 (lmw[other.toNat]'hot_lm) =
                                  BitVec.setWidth 32 (1#8) := by assumption
                              have h2 := congrArg BitVec.toNat h1
                              simpa only [BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                                  (by decide : 2 ^ 8 < 2 ^ 32))] using h2
                            have hnl_eq : not_lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
                              dsimp only [not_lhs]
                              rw [hlhs_ws, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
                            have hsn_mc : mcnt.toNat < mclrw.length := by
                              have := hsn_le_w; rw [hmcrw]; omega
                            rw [pk1_h, pk2_h] at hm_pk
                            have hot_swap : vs.watch_stk[(w_idx * 4#64).toNat / 4]'
                                  (by rw [hidx_4]; exact hw_wstk) &&& 2147483647#32 = other := by
                              dsimp only [other, ot_load]
                              rw [aeListGetElemCongr (show (w_idx * 4#64).toNat / 4 =
                                  w_idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 by bv_omega)
                                (by rw [hidx_4]; exact hw_wstk) hw_wstk4]
                            have hm_pk' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi
                                (mclrw.set mcnt.toNat other) wsorti scri (lmw.set other.toNat 3#8) ⋆
                                R) m_pk := by
                              rw [ae_mem_eq_scan]; unfold ae_scan_mem
                              simpa only [sep_assoc, hot_swap, BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _)
                                  (by decide : 2 ^ 32 < 2 ^ 64))] using hm_pk
                            have hent_bin' : (cnfOfClauses F_cur).EntailsClause
                                (cnfClause [not_lhs.toNat, other.toNat]) := by
                              rwa [hot_eq_w]
                            have hst_m := ae_scan_step_ok hisel_lt hws2_nd hlmw hmcrw hbw hsvw
                              hcntw hnl_eq husz_u31 (by omega) hot_lt hot_ne hot_lm hmk1
                              hent_bin' hentw hm_pk'
                            exact hJm (mcnt + 1#32, ()) m_pk ⟨_, _, hst_m.2⟩
                        · ftactic => exact hstay
                        · ftactic => exact hstay
                        · ftactic => exact hstay
                  · exact absurd hzero hbin
              · ftactic =>
                  have hnb : (w0 &&& 0x80000000#32) = 0#32 := by
                    rw [← hw0_4]; exact by assumption
                  rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, _⟩
                  · exact absurd hnb hne0
                  · exfalso
                    have hadd' :
                        vs.watch_vec[((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat].toNat +
                        vs.watch_vec[(((lhs ^^^ 1#32).setWidth 64 <<< 1#64).toNat + 1) %
                          2 ^ 64].toNat = wend64.toNat := by
                      have hidx1 : (not_lhs.setWidth 64 <<< 1#64 + 1#64).toNat =
                          ((not_lhs.setWidth 64 <<< 1#64).toNat + 1) % 2 ^ 64 := by
                        rw [BitVec.toNat_add]; rfl
                      have hcon := congrArg BitVec.toNat
                        (aeListGetElemCongr hidx1 hnl_w1 (by rw [← hidx1]; exact hnl_w1))
                      change vs.watch_vec[(not_lhs.setWidth 64 <<< 1#64).toNat].toNat +
                        vs.watch_vec[((not_lhs.setWidth 64 <<< 1#64).toNat + 1) %
                          2 ^ 64].toNat = wend64.toNat
                      rw [← hcon, hadd_nat, ← hwend_nat]
                    have hge : wend64.toNat % 2 ^ 64 ≤ (w_idx.toNat + 1) % 2 ^ 64 := by
                      rw [← hadd']; exact hc
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hge
                    omega
              · ftactic =>
                  have hnb : (w0 &&& 0x80000000#32) = 0#32 := by
                    rw [← hw0_4]; exact by assumption
                  rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, hslice_nx⟩
                  · exact absurd hnb hne0
                  · have hw2 : (w_idx + 1#64 + 1#64).toNat = w_idx.toNat + 2 := by bv_omega
                    have hst := ae_watch_step (by decide) hw2 (by omega) hslice_nx
                    have hmw' : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclrw wsorti scri lmw ⋆ R) mw := by
                      rw [ae_mem_eq_scan]; unfold ae_scan_mem
                      simpa only [sep_assoc] using hmw
                    exact ⟨hst.1, hst.2.1, hst.2.2, lmw, mclrw, hlmw, hmcrw, hbw, hsvw, hcntw,
                      hentw, hmw'⟩
      · ftactic => exact hw_exit
      · ftactic => exact hw_exit

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
