/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPost
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPostCopy
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sparse_collect_impl`
(`Proofs.Collect.kissat_sparse_collect_impl`)

Verifies `Src.Collect.kissat_sparse_collect_impl_body` against
`Spec.Collect.sparseCollectImplSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pre-Sweep `PH_RSN` Clearing (`preSweep_wp`) -/

private abbrev preSweepClrAst (arPtr p_15 : Val i64) (Js_loop : Cont [i64]) :
    Expr Val Cont [i64] :=
  qIdx (Arg.var arPtr) (Arg.var p_15) fun p => Expr.load i32 (Arg.var p.fst) fun ld_10 =>
  qAdd (Arg.var p_15) (Arg.imm 2) fun p =>
  qIdx (Arg.var arPtr) (Arg.var p.fst) fun p => Expr.load i32 (Arg.var p.fst) fun ld_11 =>
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun _ => qAdd (Arg.var p_15) (Arg.imm 3) fun p => qZext ld_11 fun p_17 =>
          qAdd (Arg.var p.fst) (Arg.var p_17.fst) fun p => Expr.jump Js_loop (Arg.var p.fst, ()))
        Blocks.nil)
    fun Js =>
  qAnd32 (Arg.var ld_10) (Arg.imm 2097152) fun p =>
  qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun p =>
  Expr.jnz (Arg.var p.fst)
    (qIdx (Arg.var arPtr) (Arg.var p_15) fun p => qNot32 (Arg.imm 2097152) fun p_17 =>
      qAnd32 (Arg.var ld_10) (Arg.var p_17.fst) fun p_18 =>
      Expr.store (Arg.var p_18.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private abbrev preSweepScanAst (arPtr fpVal : Val i64)
    (Js_outer : Cont [i64, i64, Ty.bool]) (Js_loop : Cont [i64, i64]) (p : Tup Val [i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.var fpVal, ()) }
    fun p_14 =>
    Expr.jnz (Arg.var p_14.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 3, ()) }
        fun p_15 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
            args := (Arg.var p_15.fst, Arg.var fpVal, ()) }
          fun p_16 =>
          Expr.jnz (Arg.var p_16.fst)
            (Expr.jump Js_outer (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm false, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p_17 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arPtr, Arg.var p_17.fst, ()) }
                fun p_18 =>
                Expr.load i32 (Arg.var p_18.fst) fun ld_6 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm 2, ()) }
                    fun p_19 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_19.fst, Arg.imm 4, ()) }
                      fun p_20 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var arPtr, Arg.var p_20.fst, ()) }
                        fun p_21 =>
                        Expr.load i32 (Arg.var p_21.fst) fun ld =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.or i32,
                              args := (Arg.imm 524288, Arg.imm 8388608, ()) }
                            fun p_22 =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.or i32,
                                args := (Arg.var p_22.fst, Arg.imm 4194304, ()) }
                              fun p_23 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.and i32,
                                  args := (Arg.var ld_6, Arg.var p_23.fst, ()) }
                                fun p_24 =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                                    args := (Arg.var p_24.fst, Arg.imm 0, ()) }
                                  fun p_25 =>
                                  Expr.jnz (Arg.var p_25.fst)
                                    (Expr.jump Js_outer
                                      (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm false, ()))
                                    (Expr.let_
                                      { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                                        args := (Arg.var ld, Arg.imm 3, ()) }
                                      fun p_26 =>
                                      Expr.jnz (Arg.var p_26.fst)
                                        (Expr.jump Js_outer
                                          (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm false, ()))
                                        (Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p.fst, Arg.imm 3, ()) }
                                          fun p_27 =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var ld, ()) }
                                            fun p_28 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var p_27.fst, Arg.var p_28.fst, ()) }
                                              fun p_29 =>
                                              Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                  args := (Arg.var p_29.fst, Arg.var fpVal, ()) }
                                                fun p_30 =>
                                                Expr.jnz (Arg.var p_30.fst)
                                                  (Expr.jump Js_outer
                                                    (Arg.var p.fst, Arg.var p.snd.fst,
                                                      Arg.imm false, ()))
                                                  (Expr.let_
                                                    { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var p.fst, Arg.imm 3, ()) }
                                                    fun p_31 =>
                                                    Expr.let_
                                                      { sig := [i32], code := OpCode.zext 32 64,
                                                        args := (Arg.var ld, ()) }
                                                      fun p_32 =>
                                                      Expr.let_
                                                        { sig := [i64, i64], code := OpCode.add i64,
                                                          args := (Arg.var p_31.fst,
                                                            Arg.var p_32.fst, ()) }
                                                        fun p_33 =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args := (Arg.var p.snd.fst,
                                                              Arg.imm 1, ()) }
                                                          fun p =>
                                                          Expr.jump Js_loop
                                                            (Arg.var p_33.fst, Arg.var p.fst,
                                                              ()))))))
      (Expr.jump Js_outer (Arg.var p.fst, Arg.var p.snd.fst, Arg.imm true, ()))

private abbrev preSweepAst (arPtr fpVal : Val i64) (Js_post : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (_Js_1 : Tup Cont [[i64, i64, Ty.bool]]) =>
      Blocks.cons
        (fun p =>
          Expr.group
            (fun (_ : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun p => Expr.jump Js_post (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
            fun Js =>
            Expr.jnz (Arg.var p.snd.snd.fst)
              (qCmp .eq (Arg.var p.fst) (Arg.var fpVal) fun p_14 =>
               Expr.jnz (Arg.var p_14.fst)
                 (Expr.group
                   (fun (Js_2 : Tup Cont [[i64]]) =>
                     Blocks.cons
                       (fun p_15 => qCmp .ult (Arg.var p_15.fst) (Arg.var fpVal) fun p_16 =>
                         Expr.jnz (Arg.var p_16.fst) (preSweepClrAst arPtr p_15.fst Js_2.fst)
                           (Expr.jump Js.fst (Arg.var fpVal, Arg.var p.snd.fst, ())))
                       Blocks.nil)
                   fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
                 (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())))
              (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())))
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun (Js_1 : Tup Cont [[i64, i64]]) =>
        Blocks.cons (fun p => preSweepScanAst arPtr fpVal Js.fst Js_1.fst p) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

private theorem preSweep_wp (Γ : Env) (hp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hdwl0 : DenseWatchLargeOk h vs)
    (hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hcl_pos : 0 < h.cur_level.toNat) (hfp_pos : 0 < h.first_reducible.toNat)
    (hfp_lt : h.first_reducible.toNat < h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (Js_post : Cont [i64, i64])
    (hJp : ∀ p mP, PreSweepJoinInv hp F0 F_cur h vs R p mP → Js_post (p.1, p.2, ()) mP) :
    wp Γ Q X (preSweepAst h.arena h.first_reducible Js_post) m := by
  let fp := h.first_reducible.toNat
  have hfp_cap : h.first_reducible.toNat ≤ h.arena_cap.toNat :=
    Nat.le_trans (Nat.le_of_lt hfp_lt) hb.arena_len_le
  have hcap_lt : h.arena_cap.toNat < 2 ^ 29 := by
    have := hb.arena_cap_lt; have : dimacsBound = 2 ^ 28 := rfl; omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
  have hsub_ar : ([.arena] : List ArrayFieldTag) ⊆ sparseCollectArrs := by decide
  have hnd_col : sparseCollectArrs.Nodup := by decide
  have hnd_ar1 : ([.arena] : List ArrayFieldTag).Nodup := by decide
  have hm_ar :
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ ArrSet h arenaRest vs ⋆ R) m := by
    rw [ArrSet.carve [.arena] hsub_ar hnd_col hnd_ar1] at hm
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hm
    framecalc using hm
  have pack_ar : ∀ (arC : List (BitVec 32)) (mC : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ ArrSet h arenaRest vs ⋆ R) mC →
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arC) ⋆ R) mC := by
    intro arC mC hmC
    have hrest_eq : ArrSet h arenaRest vs = ArrSet h arenaRest (vs.set .arena arC) :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .arena := by
          have hmem := (List.mem_filter.mp ha).2
          exact fun e => by simp [e] at hmem
        exact (ArrVals.get_set_ne vs hne arC).symm
    rw [ArrSet.carve [.arena] hsub_ar hnd_col hnd_ar1, ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmC
  refine wp_while_break_state
    (fun ((p, cnt, ok) : Nat × Nat × Bool) =>
      (BitVec.ofNat 64 p, BitVec.ofNat 64 cnt, ok, PUnit.unit))
    (fun (p, _cnt, ok) mB =>
      mB = m ∧ p ≤ fp ∧ (ok = true → CleanIrredChain vs.arena 0 p))
    (fun ((p, cnt) : Nat × Nat) => (BitVec.ofNat 64 p, BitVec.ofNat 64 cnt, PUnit.unit))
    (fun (p, _) => fp - p)
    (fun (p, _cnt) mL => mL = m ∧ p ≤ fp ∧ CleanIrredChain vs.arena 0 p)
    ?_ ?_ ?_
  · rintro B ⟨p, cnt, ok⟩ mB ⟨hmB, hp_le, hok⟩
    subst mB
    refine wp_join_state
      (fun p : Nat × Nat => (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2, PUnit.unit))
      (PreSweepJoinInv hp F0 F_cur h vs R) ?_ ?_
    · rintro _ ⟨st, pi⟩ mP hP
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        ftactic => exact hJp (st, pi) mP hP
    · intro Js hJs
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hok_t : ok = true := by assumption
            have hp_eq : p = fp := by bv_omega
            have hcl_fp : CleanIrredChain vs.arena 0 fp := hp_eq ▸ hok hok_t
            have hfp64 : BitVec.ofNat 64 fp = h.first_reducible := by dsimp [fp]; bv_omega
            refine wp_while_state
              (fun cp0 : Nat => (BitVec.ofNat 64 cp0, PUnit.unit))
              (fun cp0 => fp - cp0)
              (fun cp0 mC => cp0 ≤ fp ∧ PreSweepClrInv hp h vs R fp (BitVec.ofNat 64 cp0) mC)
              ?_ ?_
            · intro JL hLoop
              have hcl0_in : 0 ∈ arenaClauseRefs vs.arena fp := by
                have hlen_fp : 3 ≤ fp := cleanIrredChain_three_le hcl_fp hfp_pos
                have hf_fp : fp = (fp - 1) + 1 := by omega
                unfold arenaClauseRefs; rw [hf_fp, arenaScanRefs.eq_2]
                rw [ite_eq_left (by omega)]
                exact List.mem_cons_self ..
              have hvs_id : vs.set .arena vs.arena = vs := by cases vs; rfl
              exact hLoop 0 m ⟨Nat.zero_le _, Nat.zero_le _, .empty, hcl_fp,
                fun _ => hcl0_in, vs.arena, har_len, fun _ _ _ => rfl,
                fun _ _ hr0 => absurd hr0 (Nat.not_lt_zero _), by rwa [hvs_id]⟩
            · intro JL cp0 mC ⟨hcp_le0, _, hc_done, hc_rem, hcp_in, arL, harL_l,
                htailL, hmatchL, hmL⟩ hLoop
              have hcp_lt_264 : cp0 < 2 ^ 64 := by omega
              have hcp_toNat : (BitVec.ofNat 64 cp0).toNat = cp0 := Nat.mod_eq_of_lt hcp_lt_264
              rw [hcp_toNat] at hc_done hc_rem hcp_in htailL hmatchL
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcp_lt : cp0 < fp := by bv_omega
                    have hcp_in' : cp0 ∈ arenaClauseRefs vs.arena fp := hcp_in hcp_lt
                    have hrem_hd : cp0 + 3 ≤ fp := by
                      cases hc_rem with
                      | empty => omega
                      | step h3 _ _ _ _ => exact h3
                    have hcp0_lt : cp0 < arL.length := by rw [harL_l]; omega
                    have hcp2_lt : cp0 + 2 < arL.length := by rw [harL_l]; omega
                    let hdr := arL[cp0]
                    let sz := arL[cp0 + 2]
                    have harL_0 :
                        arL[cp0 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          have : cp0 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cp0 := by omega
                          rw [harL_l]; omega) = hdr := by dsimp [hdr]; congr 1; omega
                    have harL_2 :
                        arL[((BitVec.ofNat 64 cp0 + 2#64) * 4#64).toNat / 4]'(by
                          have : ((BitVec.ofNat 64 cp0 + 2#64) * 4#64).toNat / 4 = cp0 + 2 := by
                            bv_omega
                          rw [harL_l]; omega) = sz := by dsimp [sz]; congr 1; bv_omega
                    have hrest_eq :
                        ArrSet h arenaRest vs = ArrSet h arenaRest (vs.set .arena arL) :=
                      ArrSet.congr_vals fun a ha => by
                        have hne : a ≠ .arena := fun e => by
                          have hmem := (List.mem_filter.mp ha).2
                          simp [e] at hmem
                        exact (ArrVals.get_set_ne vs hne arL).symm
                    have hmL_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆
                        ArrSet h arenaRest vs ⋆ R) mC := by
                      rw [ArrSet.carve [.arena] hsub_ar hnd_col hnd_ar1, ← hrest_eq] at hmL
                      simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
                        ArrayFieldTag.ptr, ArrVals.get, ArrVals.set] at hmL
                      framecalc using hmL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state (fun _ : List (BitVec 32) => PUnit.unit)
                          (fun ar' m' =>
                            ar' = (if (hdr &&& 0x00200000#32) ≠ 0#32 then
                              arL.set cp0 (hdr &&& ~~~0x00200000#32) else arL) ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
                              ArrSet h arenaRest vs ⋆ R) m') ?_ ?_
                        · rintro _ ar' m' ⟨har'_eq, hm'⟩
                          dsimp only [Blocks.get]
                          have harL_2b : arL[cp0 + 2] = sz := rfl
                          have hsz_lt_fp : cp0 + 3 + sz.toNat ≤ fp := by
                            cases hc_rem with
                            | empty => omega
                            | step _ _ _ hfit _ =>
                              have hsz_e : arL[cp0 + 2]? = vs.arena[cp0 + 2]? :=
                                htailL (cp0 + 2) (by omega) (by omega)
                              have hs : sz = vs.arena[cp0 + 2]?.getD 0#32 := by
                                rw [← hsz_e, List.getElem?_eq_getElem hcp2_lt, Option.getD_some]
                              rw [← hs] at hfit; exact hfit
                          have hstep := preSweep_clr_step hb hfp_lt (cp := BitVec.ofNat 64 cp0)
                            (by rw [hcp_toNat]; exact hcp_lt) (by rw [hcp_toNat]; exact hc_done)
                            (by rw [hcp_toNat]; exact hc_rem) (by rw [hcp_toNat]; exact hcp_in')
                            harL_l (fun i hi1 hi2 =>
                              htailL i (by rw [hcp_toNat] at hi1; exact hi1) hi2)
                            (fun r hr hrc =>
                              hmatchL r hr (by rw [hcp_toNat] at hrc; exact hrc))
                            (hdr := hdr) (sz := sz)
                            (by simp only [hcp_toNat]; rfl) (by simp only [hcp_toNat]; rfl)
                            ar' (by rw [har'_eq, hcp_toNat]) (pack_ar ar' m' hm')
                          have hcp'_64 : BitVec.ofNat 64 cp0 + 3#64 + sz.setWidth 64 =
                              BitVec.ofNat 64 (cp0 + 3 + sz.toNat) := by
                            have := sz.isLt; bv_omega
                          rw [hcp'_64] at hstep
                          have hcp'_toNat :
                              (BitVec.ofNat 64 cp0 + 3).toNat +
                                (BitVec.setWidth 64 arL[cp0 + 2]).toNat = cp0 + 3 + sz.toNat := by
                            rw [harL_2b]; have := sz.isLt; bv_omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [hcp'_toNat]
                                have hsz_pos : 0 < 3 + sz.toNat := by omega
                                omega
                            · ftactic =>
                                rw [hcp'_toNat]
                                exact ⟨hsz_lt_fp, hstep⟩
                        · intro Jc hJc
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                try simp only [harL_0] at hc
                                have hrsn_ne : (hdr &&& 0x00200000#32) ≠ 0#32 := by
                                  have : (2097152#32) = 0x00200000#32 := rfl
                                  bv_omega
                                have hnot : (hdr &&& ~~~0x00200000#32) =
                                    arL[cp0] &&& 4292870143#32 := rfl
                                refine hJc (arL.set cp0 (hdr &&& ~~~0x00200000#32))
                                  _ ⟨by simp [hrsn_ne], by simp only [hnot]; framecalc⟩
                            · ftactic =>
                                try simp only [harL_0] at hc
                                have hrsn_0 : (hdr &&& 0x00200000#32) = 0#32 := by
                                  have : (2097152#32) = 0x00200000#32 := rfl
                                  bv_omega
                                refine hJc arL mC ⟨by simp [hrsn_0], hmL_ar⟩
                · ftactic =>
                    have hcp_eq : cp0 = fp := by bv_omega
                    subst hcp_eq
                    have hfp_t : (BitVec.ofNat 64 fp).toNat = fp := Nat.mod_eq_of_lt (by omega)
                    try rw [hfp_t] at htailL hmatchL
                    obtain ⟨hfp_mem, hcmpP, hrmP, hwP, hndP, hrmkP, hdwlP⟩ :=
                      prefix_cleared_ok hb hlen hw hnd hfp_pos hfp_lt hcl_fp harL_l
                        htailL fun r hr => hmatchL r hr
                          ((cleanIrredChain_mem_next hw.arena hcl_fp hfp_lt
                            (arenaClauseRefs_zero_mem hw.arena (by omega))).2.1
                            fp (Nat.le_refl fp) r hr).2.1
                    dsimp only
                    rw [← hfp64]
                    exact hJs (fp, cnt) mC ⟨Nat.le_of_lt hfp_lt, fun _ => ⟨hcl_pos, hfp_lt⟩,
                      arL, harL_l, fun _ => hfp_mem, hcmpP, hrmP, hwP, hndP,
                      fun _ => hdwlP hdwl0, hrmkP, hmL⟩
        · ftactic => exact hJs (0, 0) m (preSweep_zero_ok hb hlen hw hnd (fun _ => hdwl0) hrmk0 hm)
        · ftactic =>
            exact hJs (0, 0) m (preSweep_zero_ok hb hlen hw hnd (fun _ => hdwl0) hrmk0 hm)
  · rintro B L ⟨p, cnt⟩ mL hB hL ⟨hmL, hp_le, hc_done⟩
    subst mL
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hB (p, cnt, false) m ⟨rfl, hp_le, fun h => False.elim (Bool.false_ne_true h)⟩
      · ftactic =>
          exact hB (p, cnt, false) m ⟨rfl, hp_le, fun h => False.elim (Bool.false_ne_true h)⟩
      · ftactic =>
          exact hB (p, cnt, false) m ⟨rfl, hp_le, fun h => False.elim (Bool.false_ne_true h)⟩
      · ftactic =>
          exact hB (p, cnt, false) m ⟨rfl, hp_le, fun h => False.elim (Bool.false_ne_true h)⟩
      · ftactic =>
          have hp_lt : p < fp := by bv_omega
          have hp3_le : p + 3 ≤ fp := by bv_omega
          have hp0_lt : p < vs.arena.length := by rw [har_len]; omega
          have hp2_lt : p + 2 < vs.arena.length := by rw [har_len]; omega
          let hdr := vs.arena[p]
          let sz := vs.arena[p + 2]
          have har_0 : vs.arena[p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
              have : p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p := by omega
              rw [har_len]; omega) = hdr := by dsimp [hdr]; congr 1; omega
          have har_2 : vs.arena[((BitVec.ofNat 64 p + 2#64) * 4#64).toNat / 4]'(by
              have : ((BitVec.ofNat 64 p + 2#64) * 4#64).toNat / 4 = p + 2 := by bv_omega
              rw [har_len]; omega) = sz := by dsimp [sz]; congr 1; bv_omega
          simp only [har_0, har_2] at *
          have hmask : (hdr &&& 0x00C80000#32) = 0#32 := by
            have : (524288#32 ||| 8388608#32 ||| 4194304#32) = 0x00C80000#32 := rfl
            bv_omega
          have hsz3 : 3 ≤ sz.toNat := by bv_omega
          have hfit : p + 3 + sz.toNat ≤ fp := by have := sz.isLt; bv_omega
          have hp_next : BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 vs.arena[p + 2] =
              BitVec.ofNat 64 (p + 3 + sz.toNat) := by
            have hsz_e : vs.arena[p + 2] = sz := rfl
            rw [hsz_e]; have := sz.isLt; bv_omega
          have hcnt_next : BitVec.ofNat 64 cnt + 1 = BitVec.ofNat 64 (cnt + 1) := by bv_omega
          rw [hp_next, hcnt_next]
          refine hL (p + 3 + sz.toNat, cnt + 1) m (by dsimp only; omega) ⟨rfl, hfit, ?_⟩
          have hsz_e : (vs.arena[p + 2]?.getD 0#32).toNat = sz.toNat := by
            rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
          exact hc_done.snoc (by omega) (by
            rw [List.getElem?_eq_getElem hp0_lt, Option.getD_some]
            exact hmask) (by
            rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
            exact hsz3) (by rw [hsz_e])
      · ftactic =>
          dsimp only
          exact hB (p, cnt, true) m ⟨rfl, hp_le, fun _ => hc_done⟩
  · intro B L hB hL
    exact hL (0, 0) m ⟨rfl, Nat.zero_le _, .empty⟩


/-! ## 2. Sweep Loop Pure Helpers & AST (`sweepLoopAst`) -/

private theorem arenaSkipShrk_eq_of_ge {ar₁ ar₂ : List (BitVec 32)} {alen lo q fuel : Nat}
    (hlo : lo ≤ q) (heq : ∀ i, lo ≤ i → i < alen → ar₁[i]? = ar₂[i]?) :
    arenaSkipShrk ar₁ alen q fuel = arenaSkipShrk ar₂ alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    unfold arenaSkipShrk; split
    · rename_i hlt; rw [heq q hlo hlt]; split
      · exact ih (by omega)
      · rfl
    · rfl

private def sweepLoopClauseAst (arPtr valsPtr rsnsPtr cv : Val i64)
    (src dst first_red irred redd nsrc : Val i64) (hdr0 : Val i32)
    (has_iar at_root new_unit : Val Ty.bool)
    (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (st : Val i64) : Expr Val Cont [i64] :=
  qCmp .eq (Arg.var st) (Arg.imm 4294967294) fun p_29 =>
  Expr.jnz (Arg.var p_29.fst)
    (Expr.jump Js (Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred, Arg.var redd,
      Arg.var has_iar, Arg.imm true, Arg.var new_unit, ()))
    (qCmp .eq (Arg.var st) (Arg.imm 4294967293) fun p_30 =>
     Expr.jnz (Arg.var p_30.fst)
       (Expr.jump Js (Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred, Arg.var redd,
         Arg.var has_iar, Arg.imm false, Arg.var new_unit, ()))
       (qCmp .eq (Arg.var st) (Arg.imm 1) fun p_31 =>
        Expr.jnz (Arg.var p_31.fst)
          (Expr.jump Js_1 (Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred,
            Arg.var redd, Arg.var has_iar, Arg.imm true, ()))
          (qCmp .eq (Arg.var st) (Arg.imm 4294967295) fun p_32 =>
           Expr.jnz (Arg.var p_32.fst)
             (Expr.jump Js_1 (Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred,
               Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
             (postCopyAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc hdr0
               has_iar at_root new_unit Js_1))))

private def sweepLoopPostNextAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64)
    (src dst first_red irred redd nsrc : Val i64) (hdr0 old_sz : Val i32)
    (has_iar at_root new_unit : Val Ty.bool)
    (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) : Expr Val Cont [i64] :=
  qAnd32 (Arg.var hdr0) (Arg.imm 524288) fun p_22 =>
  qCmp32 .ne (Arg.var p_22.fst) (Arg.imm 0) fun p_23 =>
  Expr.jnz (Arg.var p_23.fst)
    (Expr.jump Js_1 (Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred, Arg.var redd,
      Arg.var has_iar, Arg.var new_unit, ()))
    (qCmp32 .ult (Arg.var old_sz) (Arg.imm 3) fun p_24 =>
     Expr.jnz (Arg.var p_24.fst)
       (Expr.jump Js_1 (Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred, Arg.var redd,
         Arg.var has_iar, Arg.var new_unit, ()))
       (qAdd (Arg.var src) (Arg.imm 3) fun p_25 =>
        qZext old_sz fun p_26 =>
        qAdd (Arg.var p_25.fst) (Arg.var p_26.fst) fun p_27 =>
        qCmp .ugt (Arg.var p_27.fst) (Arg.var alen) fun p_28 =>
        Expr.jnz (Arg.var p_28.fst)
          (Expr.jump Js_1 (Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred,
            Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
          (Expr.call (as := [i64, i64, i64, i32, .bool]) (bs := [i64])
            "kissat_sparse_sweep_clause"
            (Arg.var hp, Arg.var src, Arg.var dst, Arg.var old_sz, Arg.var at_root, ()) fun p =>
            sweepLoopClauseAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd nsrc hdr0
              has_iar at_root new_unit Js Js_1 p.fst)))

private abbrev sweepLoopAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64) (at_root : Val Ty.bool)
    (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (srcInit dstInit frInit irredInit reddInit : Arg Val i64)
    (iarInit nuInit : Arg Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[i64, i64, i64, i64, i64, Ty.bool, Ty.bool]]) =>
      Blocks.cons
        (fun p_10 =>
          qCmp .ult (Arg.var p_10.fst) (Arg.var alen) fun p_11 =>
          Expr.jnz (Arg.var p_11.fst)
            (qAdd (Arg.var p_10.fst) (Arg.imm 3) fun p_12 =>
             qCmp .ugt (Arg.var p_12.fst) (Arg.var alen) fun p_13 =>
             Expr.jnz (Arg.var p_13.fst)
               (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.imm false,
                 Arg.var p_10.snd.snd.snd.snd.snd.snd.fst, ()))
               (qIdx (Arg.var arPtr) (Arg.var p_10.fst) fun p_15 =>
                Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
                qAdd (Arg.var p_10.fst) (Arg.imm 2) fun p_16 =>
                qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
                Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
                qTrunc p_10.fst fun p_19 =>
                Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                  (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
                qZext p_20.fst fun p_21 =>
                sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen p_10.fst p_10.snd.fst
                  p_10.snd.snd.fst p_10.snd.snd.snd.fst p_10.snd.snd.snd.snd.fst p_21.fst ld_6 ld_7
                  p_10.snd.snd.snd.snd.snd.fst at_root p_10.snd.snd.snd.snd.snd.snd.fst Js
                  Js_1.fst))
            (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.imm false,
              Arg.var p_10.snd.snd.snd.snd.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_1 =>
    Expr.jump Js_1.fst (srcInit, dstInit, frInit, irredInit, reddInit, iarInit, nuInit, ())

/-! ## 3. Sweep Loop Post-Clause WP (`sweepLoop_clause_wp`) -/

private theorem sweepLoop_clause_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL hC : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL : Nat) (src dst first_red irred redd nsrc st unass' unfl' te' wlen' wu' nb'
      oom' : BitVec 64) (hdr0 old_sz : BitVec 32) (has_iar new_unit : Bool)
    (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hb0 : DenseHdrBounds h0) (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hnsrc_le : nsrc.toNat ≤ h0.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hshL : hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen
      hL.wusable hL.num_binary hL.oom)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootL : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → h0.trail_end.toNat < hL.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena)
    (hC_def : hC = collectSweepClauseHdr hL unass' unfl' te' wlen' wu' nb' oom')
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hunwC : ∀ a, a ∉ collectSweepClauseArrs → vsC a = vsL a)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hnf : decide (h0.cur_level = 0#64) = false →
      st = old_sz.setWidth 64 ∧ hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      ∀ j < old_sz.toNat, vsC.arena[dst.toNat + 3 + j]? = vsL.arena[src.toNat + 3 + j]?)
    (htr : decide (h0.cur_level = 0#64) = true →
      Level0WitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      hL.trail_end.toNat ≤ hC.trail_end.toNat ∧
      (st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
        (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat)) ∧
      (st = 0xFFFFFFFE#64 → F0.Unsat) ∧ (st = 0xFFFFFFFD#64 → oom' = 1#64) ∧
      (st ≠ 0xFFFFFFFD#64 → oom' = hL.oom) ∧ (st = 1#64 → hL.trail_end.toNat < te'.toNat) ∧
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
        (∀ j < st.toNat,
          (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
        List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
          (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat))))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hJs : ∀ dst' first_red' irred' redd' (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' has_iar'
        unsat' new_unit' mE →
      Js (src, dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ dst' first_red' irred' redd' (has_iar' new_unit' : Bool) m',
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopClauseAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd nsrc hdr0 has_iar
        (decide (h0.cur_level = 0#64)) new_unit Js Js_1 st) mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hdst_al : dst.toNat ≤ h0.arena_len.toNat := Nat.le_trans hdst_src (by omega)
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := Nat.le_trans hdst_al hb0.arena_len_le
  have hst_al : start ≤ h0.arena_len.toNat := Nat.le_trans hst_dst hdst_al
  have hshC : hC = collectSweepClauseHdr h0 hC.unassigned hC.unflushed hC.trail_end hC.wlen
      hC.wusable hC.num_binary hC.oom := by
    rw [hC_def, hshL]; cases h0; rfl
  have harL_l : vsL.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cfg.symm
    rw [hc]; exact hlenL .arena (by decide)
  have hC_cfg : h0.CfgEq hC := by rw [hC_def]; exact hrelL.cfg
  have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hC.arena_cap := congrArg FullHdrCfg.arena_cap hC_cfg.symm
    rw [hc]; exact hlenC .arena (by decide)
  have hC_te_eq : hC.trail_end = te' := by rw [hC_def]; cases hL; rfl
  have hC_oom_eq : hC.oom = oom' := by rw [hC_def]; cases hL; rfl
  have hrelC_base : ∀ ho : oom' = hL.oom, SweepHdrRel h0 hC vs0 vsC := fun ho =>
    sweepHdrRel_of_sweep hrelL hC_def (fun a ha => hunwC a (fun hm =>
      ha (collectSweepClauseArrs_sub_sparse hm))) (hunwC .last_learned (by decide))
      (by
        by_cases hc : decide (h0.cur_level = 0#64) = true
        · have h1 := (htr hc).2.2.1; rw [hC_te_eq] at h1; exact h1
        · have hCL := (hnf (Bool.eq_false_iff.mpr hc)).2.1
          have hte_eq : te' = hL.trail_end := by rw [← hC_te_eq, hCL]
          rw [hte_eq]; exact Nat.le_refl _)
      ho
  have hcmpCD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsC.arena :=
    (compactPrefix_of_prefix_agree hcmpD (by rw [harL_l]; exact hdst_cap)
      (by rw [harC_l]; exact hdst_cap) (fun i hi => hpreC i (Or.inl (by omega)))).1
  have hst_inC : start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat := fun hlt =>
    (compactPrefix_of_prefix_agree hcmpD (by rw [harL_l]; exact hdst_cap)
      (by rw [harC_l]; exact hdst_cap) (fun i hi => hpreC i (Or.inl (by omega)))).2.1 ▸
      hst_inL hlt
  have hcmpCS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsC.arena :=
    (compactPrefix_of_prefix_agree hcmpS (by rw [harL_l]; exact Nat.le_trans hst_dst hdst_cap)
      (by rw [harC_l]; exact Nat.le_trans hst_dst hdst_cap)
      (fun i hi => hpreC i (Or.inl (by omega)))).1
  have hkeep_lt : 0 < h0.cur_level.toNat →
      ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat := fun _ r hr hrlt => by
    have hal_c : hC.arena_len = hL.arena_len := by rw [hC_def]; cases hL; rfl
    have hst_inS := compactPrefix_refs_lt hcmpS (by rw [hrelL.al]; exact hst_al) r hr hrlt
    have hrefs_eq := (compactPrefix_of_prefix_agree hcmpS
      (by rw [harL_l]; exact Nat.le_trans hst_dst hdst_cap)
      (by rw [harC_l]; exact Nat.le_trans hst_dst hdst_cap)
      (fun i hi => hpreC i (Or.inl (by omega)))).2.1
    rw [hal_c]
    exact (arenaClauseRefs_mono_prefix (by rw [hrelL.al]; exact hst_al) hcmpCS.arena r
      (hrefs_eq ▸ hst_inS)).1
  have hnot_at_root : ∀ (heq : st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨
      st = 0xFFFFFFFF#64), decide (h0.cur_level = 0#64) = true := fun heq => by
    by_cases hc : decide (h0.cur_level = 0#64) = true
    · exact hc
    · exfalso; obtain ⟨hst_eq, _⟩ := hnf (Bool.eq_false_iff.mpr hc)
      have hst_tn : st.toNat = old_sz.toNat := by rw [hst_eq, Dense.bv32_setWidth64_toNat]
      have hsz_lt : old_sz.toNat < 2 ^ 29 := by have := hb0.arena_len_le; omega
      have hst_lt32 : st.toNat < 2 ^ 29 := by omega
      have : (0xFFFFFFFE#64 : BitVec 64).toNat = 4294967294 := rfl
      have : (0xFFFFFFFD#64 : BitVec 64).toNat = 4294967293 := rfl
      have : (1#64 : BitVec 64).toNat = 1 := rfl
      have : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 := rfl
      rcases heq with rfl | rfl | rfl | rfl <;> omega
  have hroot_pack : decide (h0.cur_level = 0#64) = true →
      (h0.cur_level = 0#64 → start = 0 ∧
        CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
        (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat)) ∧
      WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk ∧
      (∀ l < 2 * hC.cur_vars.toNat,
        WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
          (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)) ∧
      SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
        vsPre.trail vsC.reason vsC.arena vsC.values h0.cur_level.toNat first_red := by
    intro hat
    have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
    obtain ⟨hw0, hbin0, hteC, _⟩ := htr hat
    have hftC : vsC.frame_trail = vsPre.frame_trail :=
      (hunwC .frame_trail (by decide)).trans
        (hrelL.ft.trans (hpre_vs .frame_trail (by decide)).symm)
    have hteC' : hL.trail_end.toNat ≤ te'.toNat := by rwa [← hC_te_eq]
    have hte_c : hPre.trail_end.toNat ≤
        (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)).trail_end.toNat := by
      change hPre.trail_end.toNat ≤ hC.trail_end.toNat
      rw [hpre_eq, hC_te_eq]; exact Nat.le_trans hrelL.te_le hteC'
    refine ⟨fun _ => ⟨(hrootL hcl0).1, level0WitnessInv_to_core hwPre hw0 hftC hte_c,
        fun hnu => Nat.lt_of_lt_of_le ((hrootL hcl0).2.2 hnu) hteC⟩,
      hbin0.layout, fun l hl => by
        rw [(hrootL hcl0).1]; exact watchSliceLtOk_of_binOnly (hbin0.slices l hl), ?_⟩
    exact sweepFirstRedOk_of_prefix_agree vsL.values vsC.values hcmpD
      (by rw [harL_l]; exact hdst_cap) (by rw [harC_l]; exact hdst_cap)
      (fun i hi => hpreC i (Or.inl (by omega))) (by rw [hcl0]; rfl) hfrL
  have hwokC_root : ∀ hat : decide (h0.cur_level = 0#64) = true,
      ∀ l < 2 * h0.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
          h0.cur_vars.toNat l
          (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
            (watchSize vsC.watch_vec l)) := fun hat => by
    have hs0 : start = 0 := ((hroot_pack hat).1 (decide_eq_true_eq.mp hat)).1
    have hcvC : hC.cur_vars = h0.cur_vars := by rw [hC_def]; cases hL; exact hrelL.cv
    exact sc_watchLargePairsOk_nil_of_lt0 fun l hl => by
      rw [← hcvC, ← hs0]; exact (hroot_pack hat).2.2.1 l (by rw [hcvC]; exact hl)
  dsimp only [sweepLoopClauseAst, qCmp]
  c0_hstep
  apply wp_jnz_decide (st = 0xFFFFFFFE#64) rfl
  · intro hst_e
    c0_hstep
    have hat := hnot_at_root (Or.inl hst_e)
    have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
    obtain ⟨_, _, _, _, hunsat, _, hnd, _⟩ := htr hat
    obtain ⟨hrc, hlayC, hltC, hfrC⟩ := hroot_pack hat
    have ho : oom' = hL.oom := hnd (by rw [hst_e]; decide)
    have hrel := hrelC_base ho
    have hrel_oom : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC :=
      { cfg := hrel.cfg, cv := hrel.cv, al := hrel.al, cl := hrel.cl, dm := hrel.dm,
        inc := hrel.inc, prop := hrel.prop, ft := hrel.ft, ll := hrel.ll, unw := hrel.unw,
        te_le := hrel.te_le, oom_eq := rfl }
    exact hJs dst first_red irred redd has_iar true new_unit mC
      ⟨hst_dst, hdst_al, hhas_iar, fun _ => ⟨hcl0, hunsat hst_e⟩, hC, vsC, rwL, hshC, hbC,
        hlenC, hrel_oom, fun hf => absurd hf (by decide), hcmpCD, hcmpCS, hlayC, hltC,
      hwokC_root hat, hst_inC,
        hfrC, hrc, fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
  · intro hne_e
    c0_hstep
    apply wp_jnz_decide (st = 0xFFFFFFFD#64) rfl
    · intro hst_d
      c0_hstep
      have hat := hnot_at_root (Or.inr (Or.inl hst_d))
      have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
      obtain ⟨_, _, hteC, _, _, hoom_1, _⟩ := htr hat
      obtain ⟨hrc, hlayC, hltC, hfrC⟩ := hroot_pack hat
      have hoomC : hC.oom = 1#64 := hC_oom_eq.trans (hoom_1 hst_d)
      have hteC' : hL.trail_end.toNat ≤ te'.toNat := by rwa [← hC_te_eq]
      have hte_c : h0.trail_end.toNat ≤ hC.trail_end.toNat := by
        rw [hC_te_eq]; exact Nat.le_trans hrelL.te_le hteC'
      have hrel_oom : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC :=
        { cfg := hC_cfg, cv := by rw [hC_def]; exact hrelL.cv
          al := by rw [hC_def]; exact hrelL.al
          cl := by rw [hC_def]; exact hrelL.cl
          dm := by rw [hC_def]; exact hrelL.dm
          inc := by rw [hC_def]; exact hrelL.inc
          prop := by rw [hC_def]; exact hrelL.prop
          ft := (hunwC .frame_trail (by decide)).trans hrelL.ft
          ll := (hunwC .last_learned (by decide)).trans hrelL.ll
          unw := fun a ha =>
            (hunwC a (fun hm => ha (collectSweepClauseArrs_sub_sparse hm))).trans (hrelL.unw a ha)
          te_le := hte_c, oom_eq := rfl }
      exact hJs dst first_red irred redd has_iar false new_unit mC
        ⟨hst_dst, hdst_al, hhas_iar, fun hf => absurd hf (by decide), hC, vsC, rwL, hshC, hbC,
          hlenC, hrel_oom, fun _ => Or.inr ⟨hcl0, hoomC⟩, hcmpCD, hcmpCS, hlayC, hltC,
          hwokC_root hat, hst_inC,
          hfrC, hrc, fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
    · intro hne_d
      c0_hstep
      apply wp_jnz_decide (st = 1#64) rfl
      · intro hst_1
        c0_hstep
        have hat := hnot_at_root (Or.inr (Or.inr (Or.inl hst_1)))
        have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
        obtain ⟨_, _, _, _, _, _, hnd, hte1, _⟩ := htr hat
        obtain ⟨hrc, hlayC, hltC, hfrC⟩ := hroot_pack hat
        have ho : oom' = hL.oom := hnd (by rw [hst_1]; decide)
        have hwf := hwPre.arena.refs_wf src.toNat (hpre_al ▸ hsrc_mem)
        have hnb_le : src.toNat + 3 + old_sz.toNat ≤ nsrc.toNat := by
          rw [hnsrc_eq, hsz_eq]; exact hpre_al ▸ hwf.2.2.1
        have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
        rw [hpre_al, ← hnsrc_eq] at hor
        exact hLoop dst first_red irred redd has_iar true mC
          ⟨hst_dst, by omega, hnsrc_le, hhas_iar, fun hf => absurd hf (by decide), fun _ => hor,
            hC, vsC, rwL, hbC, hlenC, hshC, hrelC_base ho, hcmpCD, hcmpCS, hlayC, hltC,
            hwokC_root hat, hst_inC,
            fun i hi1 hi2 => (hpreC i (Or.inr (by omega))).trans (htailL i (by omega) hi2), hfrC,
            fun hc0 => ⟨(hrc hc0).1, (hrc hc0).2.1, fun _ => by
              rw [hC_te_eq]; exact Nat.lt_of_le_of_lt hrelL.te_le (hte1 hst_1)⟩,
            fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
      · intro hne_1
        c0_hstep
        apply wp_jnz_decide (st = 0xFFFFFFFF#64) rfl
        · intro hst_f
          c0_hstep
          have hat := hnot_at_root (Or.inr (Or.inr (Or.inr hst_f)))
          have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
          obtain ⟨_, _, _, _, _, _, hnd, _⟩ := htr hat
          obtain ⟨hrc, hlayC, hltC, hfrC⟩ := hroot_pack hat
          have ho : oom' = hL.oom := hnd (by rw [hst_f]; decide)
          have hwf := hwPre.arena.refs_wf src.toNat (hpre_al ▸ hsrc_mem)
          have hnb_le : src.toNat + 3 + old_sz.toNat ≤ nsrc.toNat := by
            rw [hnsrc_eq, hsz_eq]; exact hpre_al ▸ hwf.2.2.1
          have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
          rw [hpre_al, ← hnsrc_eq] at hor
          exact hLoop dst first_red irred redd has_iar new_unit mC
            ⟨hst_dst, by omega, hnsrc_le, hhas_iar, fun hf => absurd hf (by decide), fun _ => hor,
              hC, vsC, rwL, hbC, hlenC, hshC, hrelC_base ho, hcmpCD, hcmpCS, hlayC, hltC,
              hwokC_root hat, hst_inC,
              fun i hi1 hi2 => (hpreC i (Or.inr (by omega))).trans (htailL i (by omega) hi2),
              hfrC, hrc, fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
        · intro hne_f
          have hrelC : SweepHdrRel h0 hC vs0 vsC := by
            by_cases hc : decide (h0.cur_level = 0#64) = true
            · exact hrelC_base ((htr hc).2.2.2.2.2.2.1 hne_d)
            · have hCL := (hnf (Bool.eq_false_iff.mpr hc)).2.1
              have ho : oom' = hL.oom := by rw [← hC_oom_eq, hCL]
              exact hrelC_base ho
          have hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec
              vsC.watch_stk := by
            by_cases hc : decide (h0.cur_level = 0#64) = true
            · exact (htr hc).2.1.layout
            · obtain ⟨_, hCL, hna, _⟩ := hnf (Bool.eq_false_iff.mpr hc)
              have hwv : vsC.watch_vec = vsL.watch_vec := hna .watch_vec (by decide)
              have hws : vsC.watch_stk = vsL.watch_stk := hna .watch_stk (by decide)
              rw [hCL, hwv, hws]; exact hlayL
          have hltC : ∀ l < 2 * hC.cur_vars.toNat,
              WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena
                vsC.watch_stk l (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l) := by
            intro l hl
            by_cases hc : decide (h0.cur_level = 0#64) = true
            · have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hc
              rw [(hrootL hcl0).1]; exact watchSliceLtOk_of_binOnly ((htr hc).2.1.slices l hl)
            · obtain ⟨_, hCL, hna, _⟩ := hnf (Bool.eq_false_iff.mpr hc)
              have hwv : vsC.watch_vec = vsL.watch_vec := hna .watch_vec (by decide)
              have hws : vsC.watch_stk = vsL.watch_stk := hna .watch_stk (by decide)
              rw [hCL, hwv, hws]
              exact watchSliceLtOk_relocate (fun r hr hrlt => hCL ▸ hkeep_lt (by
                have := h0.cur_level.isLt
                exact Nat.pos_of_ne_zero fun hz => hc (decide_eq_true (BitVec.eq_of_toNat_eq hz)))
                r hr hrlt) (fun _ _ => rfl) (hltL l (hCL ▸ hl))
          have hrootC : h0.cur_level = 0#64 → start = 0 ∧
              CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
              BinOnlyWatchesInv F_cur hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec
                vsC.watch_stk ∧
              (new_unit = true → h0.trail_end.toNat < hC.trail_end.toNat) := fun hcl0 => by
            have hat : decide (h0.cur_level = 0#64) = true := decide_eq_true hcl0
            have ⟨h1, h2, h3⟩ := (hroot_pack hat).1 hcl0
            exact ⟨h1, h2, (htr hat).2.1, h3⟩
          have hposC : 0 < h0.cur_level.toNat → new_unit = false ∧
              vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
              vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧
              hC.unflushed = h0.unflushed ∧ vsPre.values = vs0.values ∧
              SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat src.toNat dst.toNat
                vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena := fun hp0 => by
            have hnf0 : decide (h0.cur_level = 0#64) = false := by
              rw [decide_eq_false_iff_not]; intro hz; rw [hz] at hp0; exact Nat.lt_irrefl 0 hp0
            obtain ⟨_, hCL, hna, _⟩ := hnf hnf0
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hposL hp0
            have hte' : hC.trail_end = h0.trail_end := by rw [hCL]; exact h6
            have hu' : hC.unflushed = h0.unflushed := by rw [hCL]; exact h7
            have hv_eq : vsC.values = vsL.values := hna .values (by decide)
            have hl_eq : vsC.level = vsL.level := hna .level (by decide)
            have ht_eq : vsC.trail = vsL.trail := hna .trail (by decide)
            have htp_eq : vsC.trail_pos = vsL.trail_pos := hna .trail_pos (by decide)
            have hr_eq : vsC.reason = vsL.reason := hna .reason (by decide)
            exact ⟨h1, hv_eq.trans h2, hl_eq.trans h3, ht_eq.trans h4, htp_eq.trans h5, hte', hu',
              hpre_vs .values (by decide), by rw [hr_eq]; exact h8⟩
          rw [hcvPtr]
          exact postCopy_wp Γ hp arPtr valsPtr rsnsPtr mC Q X h0 hPre hL hC F0 F_cur vs0 vsPre vsL
            vsC R start rwL src dst first_red irred redd st nsrc hdr0 old_sz has_iar new_unit Js_1
            hb0 harPtr hvalsPtr hrsnsPtr hwPre hpre_eq hpre_nd hpre_vs hpre_rsn_mk hst_dst hdst_src
            hsrc_fit hsrc_mem hng_src hhdr_orig hnsrc_eq hsz3 hsz_eq hlits_lt hsrc_lits hhas_iar hbL
            hlenL hrelL hbC hlenC hshC hrelC hcmpD hcmpS hlayL hltL hlayC hltC hwokL hst_inL htailL
            hfrL hrootC hposC hkeep_lt
            (fun hp0 => by
              have hnf0 : decide (h0.cur_level = 0#64) = false := by
                rw [decide_eq_false_iff_not]; intro hz; rw [hz] at hp0; exact Nat.lt_irrefl 0 hp0
              exact (hnf hnf0).2.2.1 .reason (by decide))
            (fun hp0 => (hposL hp0).2.1) hpreC hnf
            (fun hat => by
              have ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := htr hat
              exact ⟨a1, a2, a3, a4, a5, by rwa [hC_oom_eq], by rwa [hC_oom_eq],
                by rwa [hC_te_eq], a9⟩)
            hne_e hne_d hne_1 hne_f hmC hLoop

/-! ## 4. Sweep Loop Continuation (`sweepLoop_wp`) -/

private theorem sweepLoop_postNext_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64)
    (mL : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL : ArrVals) (R : Mem 64 → Prop)
    (start rwL srcN : Nat) (dst first_red irred redd nsrc : BitVec 64) (hdr0 old_sz : BitVec 32)
    (has_iar new_unit : Bool) (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hb0 : DenseHdrBounds h0) (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_eq : hPre = h0) (hpre_ar : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ srcN)
    (hsrc_lt : srcN < h0.arena_len.toNat) (hsrc3 : srcN + 3 ≤ h0.arena_len.toNat)
    (hsrc_mem : srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena srcN)
    (hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena srcN)
    (hnsrc_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat srcN)
    (hnsrc_le : nsrc.toNat ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hshL : hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen
      hL.wusable hL.num_binary hL.oom) (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, srcN ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootL : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → h0.trail_end.toNat < hL.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat srcN dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (hJs : ∀ dst' first_red' irred' redd' (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' has_iar'
        unsat' new_unit' mE →
      Js (BitVec.ofNat 64 srcN, dst', first_red', irred', redd', has_iar', unsat', new_unit', ())
        mE)
    (hLoop : ∀ dst' first_red' irred' redd' (has_iar' new_unit' : Bool) m',
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen (BitVec.ofNat 64 srcN) dst first_red
        irred redd nsrc hdr0 old_sz has_iar (decide (h0.cur_level = 0#64)) new_unit Js Js_1)
      mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hal_lt0 : h0.arena_len.toNat < 2 ^ 29 := by have := hb0.arena_len_le; omega
  have hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN := Nat.mod_eq_of_lt (by omega)
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cfg.symm
    rw [hc]; exact hlenL .arena (by decide)
  have hpre_ar_le : h0.arena_len.toNat ≤ vsPre.arena.length := by
    rw [hpre_ar]; exact hb0.arena_len_le
  have hnsrc_L : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat srcN := by
    rw [hnsrc_pre, hrelL.al]
    have h0' := (htailL srcN (Nat.le_refl _) hsrc_lt).symm
    have h2' := (htailL (srcN + 2) (by omega) hsrc3).symm
    unfold arenaNextOff
    simp only [show ¬ (srcN + 3 > h0.arena_len.toNat) by omega, ↓reduceIte, h0', h2']
    split; · rfl
    · split
      · exact arenaSkipShrk_eq_of_ge (lo := srcN) (by omega)
          (fun i hi1 hi2 => (htailL i (by omega) hi2).symm)
      · rfl
  have skip_ok : ∀ hsk : arenaClauseGarb vsPre.arena srcN = true ∨
      arenaClauseSize vsPre.arena srcN < 3 ∨
      h0.arena_len.toNat < srcN + 3 + arenaClauseSize vsPre.arena srcN,
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar
        false new_unit mL := fun hsk =>
    sweep_skip_step (src := BitVec.ofNat 64 srcN) hwPre hpre_al hst_dst (by rwa [hsrc_tn])
      (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) hhas_iar (by rwa [hsrc_tn]) hbL hlenL hshL hrelL
      hcmpD hcmpS hlayL hltL hwokL hst_inL (fun i hi1 hi2 => htailL i (by rwa [hsrc_tn] at hi1) hi2)
      hfrL hrootL (fun hp0 => by rw [hsrc_tn]; exact hposL hp0) hmL
      (by rw [hsrc_tn]; exact hnsrc_L) (by rw [hsrc_tn]; exact hsk)
  have hsum_tn : (BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64).toNat =
      srcN + 3 + old_sz.toNat := by
    have hsz_lt32 : old_sz.toNat < 2 ^ 32 := old_sz.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, Dense.bv32_setWidth64_toNat, hsrc_tn,
      show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [halenPtr]
  dsimp only [sweepLoopPostNextAst, qAnd32, qCmp32, qAdd, qZext, qCmp]
  c0_hstep; c0_hstep; c0_hstep_np
  · c0_hstep
    have hgarb_t : (hdr0 &&& 0x00080000#32) ≠ 0#32 := by bv_omega
    exact hLoop _ _ _ _ _ _ mL (skip_ok (Or.inl (by
      unfold arenaClauseGarb; rw [← hhdr_orig]; simpa [bne_iff_ne] using hgarb_t)))
  · c0_hstep; c0_hstep_np
    · c0_hstep
      have hsz_lt3 : old_sz.toNat < 3 := by bv_omega
      exact hLoop _ _ _ _ _ _ mL (skip_ok (Or.inr (Or.inl (by omega))))
    · c0_hstep; c0_hstep; c0_hstep; c0_hstep; c0_hstep_np
      · c0_hstep
        have hgt_bv : h0.arena_len < BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64 := by bv_omega
        have hfit_not : h0.arena_len.toNat < srcN + 3 + old_sz.toNat := by
          rw [BitVec.lt_def, hsum_tn] at hgt_bv; exact hgt_bv
        exact hLoop _ _ _ _ _ _ mL (skip_ok (Or.inr (Or.inr (by omega))))
      · have hgarb_0 : (hdr0 &&& 0x00080000#32) = 0#32 := by bv_omega
        have hng : arenaClauseGarb vsPre.arena srcN = false := by
          unfold arenaClauseGarb; rw [← hhdr_orig]; simp [hgarb_0]
        have hsz3 : 3 ≤ old_sz.toNat := by bv_omega
        have hng_bv : ¬ (h0.arena_len < BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64) := by
          bv_omega
        have hfit : srcN + 3 + old_sz.toNat ≤ h0.arena_len.toNat := by
          rw [BitVec.lt_def, hsum_tn] at hng_bv; omega
        have hlits_lt : ∀ j < old_sz.toNat,
            (vsL.arena[srcN + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
          intro j hj
          have hmem_l : (vsPre.arena[srcN + 3 + j]?.getD 0#32).toNat ∈
              arenaClauseLits vsPre.arena srcN := by
            unfold arenaClauseLits; rw [← hsz_orig, List.mem_map]
            refine ⟨vsPre.arena[srcN + 3 + j]'(by omega), ?_, ?_⟩
            · rw [List.mem_take_iff_getElem]
              refine ⟨j, ?_, by simp [List.getElem_drop]⟩
              simp only [List.length_drop]; omega
            · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have h1 := hwPre.arena.lits_lt srcN (hpre_al ▸ hsrc_mem) hng _ hmem_l
          rw [hpre_eq] at h1; rw [htailL (srcN + 3 + j) (by omega) (by omega)]; exact h1
        have hsrc_lits : ((vsL.arena.drop (srcN + 3)).take old_sz.toNat).map BitVec.toNat =
            arenaClauseLits vsPre.arena srcN := by
          unfold arenaClauseLits; rw [← hsz_orig]
          exact arenaClauseLits_of_tail (by rw [harL_0]; exact hb0.arena_len_le)
            hpre_ar_le htailL hfit
        c0_hcall (sweepClauseWithUnwSpec_of_spec hSweep)
        refine ⟨hL, F0, F_cur, vsL, R, hbL, hlenL, by rwa [hsrc_tn], hsz3,
          by rw [hrelL.al, hsrc_tn]; exact hfit,
          fun ht => by rw [hrelL.cl]; exact decide_eq_true_eq.mp ht,
          fun j hj => by rw [hrelL.cv, hsrc_tn]; exact hlits_lt j hj,
          fun hat => ?_, hmL, fun r unass' unfl' te' wlen' wu' nb' oom' vsC mC hbC
            hlenC hunwC hpreC hnf htr hmC => ?_⟩
        · have hcl0 : h0.cur_level = 0#64 := decide_eq_true_eq.mp hat
          obtain ⟨hs0, hwL0, _⟩ := hrootL hcl0
          have hwL_0 := cwInv_to_level0 hwL0 (by change hL.cur_level = 0#64; rw [hrelL.cl, hcl0])
          have hbin : BinOnlyWatchesInv F_cur hL.cur_vars.toNat hL.wlen.toNat
              vsL.watch_vec vsL.watch_stk :=
            { layout := hlayL
              slices := fun l hl => binOnlyWatchSlice_of_lt0 (hs0 ▸ hltL l hl) }
          have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
              (((vsL.arena.drop (srcN + 3)).take old_sz.toNat).map BitVec.toNat)) := by
            rw [hsrc_lits]; exact hwPre.arena.entails srcN (hpre_al ▸ hsrc_mem) hng
          exact ⟨hwL_0, hbin, by simpa [hsrc_tn] using hent⟩
        · have hdst_le_s : dst.toNat ≤ (BitVec.ofNat 64 srcN).toNat := by rwa [hsrc_tn]
          exact sweepLoop_clause_wp Γ hp arPtr valsPtr rsnsPtr cv mC Q X h0 hPre hL
            (collectSweepClauseHdr hL unass' unfl' te' wlen' wu' nb' oom') F0 F_cur
            vs0 vsPre vsL vsC R start rwL (BitVec.ofNat 64 srcN) dst first_red irred
            redd nsrc r unass' unfl' te' wlen' wu' nb' oom' hdr0 old_sz has_iar
            new_unit Js Js_1 hb0 harPtr hvalsPtr hrsnsPtr hcvPtr hwPre hpre_al
            hpre_eq hpre_nd hpre_vs hpre_rsn_mk hst_dst hdst_le_s
            (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) (by rwa [hsrc_tn])
            (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) hnsrc_le hsz3 (by rwa [hsrc_tn])
            (by simpa [hsrc_tn] using hlits_lt) (by simpa [hsrc_tn] using hsrc_lits)
            hhas_iar hbL hlenL hshL hrelL hcmpD hcmpS hlayL hltL hwokL hst_inL
            (by simpa [hsrc_tn] using htailL) hfrL hrootL
            (by simpa [hsrc_tn] using hposL) rfl hbC hlenC hunwC hpreC hnf htr hmC hJs hLoop

private theorem sweepLoop_loads_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp arPtr : BitVec 64) (srcN : Nat) (hL : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop)
    (mL : Mem 64) (Q : Post [i64]) (X : XPost) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL sparseCollectArrs vsL) (hL_ar : hL.arena = arPtr)
    (hs0 : srcN < vsL.arena.length) (hs2 : srcN + 2 < vsL.arena.length)
    (hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN) (_hsrc3 : srcN + 3 ≤ hL.arena_len.toNat)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (K : Val i32 → Val i32 → Val i64 → Expr Val Cont [i64])
    (hK : ∀ hdr0 old_sz nsrc, hdr0 = vsL.arena[srcN] → old_sz = vsL.arena[srcN + 2] →
      nsrc = (BitVec.ofNat 32 (arenaNextOff vsL.arena hL.arena_len.toNat
        (BitVec.setWidth 32 (BitVec.ofNat 64 srcN)).toNat)).setWidth 64 →
      wp Γ Q X (K hdr0 old_sz nsrc) mL) :
    wp Γ Q X
      (qIdx (Arg.var arPtr) (Arg.var (BitVec.ofNat 64 srcN)) fun p_15 =>
       Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
       qAdd (Arg.var (BitVec.ofNat 64 srcN)) (Arg.imm 2) fun p_16 =>
       qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
       Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
       qTrunc (BitVec.ofNat 64 srcN) fun p_19 =>
       Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
         (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
       qZext p_20.fst fun p_21 => K ld_6 ld_7 p_21.fst) mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : hL.arena_cap.toNat < 2 ^ 62 := by have := hbL.arena_cap_lt; omega
  have harL_l : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have hal_lt : hL.arena_len.toNat < 2 ^ 29 := by
    have := hbL.arena_len_le; have := hbL.arena_cap_lt; omega
  have hmL_carve := hmL
  rw [ArrSet.carve [.arena] (by decide) sparseCollectArrs_nodup (by decide)] at hmL_carve
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr, ArrVals.get] at hmL_carve
  rw [← hL_ar]
  sym =>
    fsteps_nogrp
    fcall (arenaNextSparseSpec_of_spec hNext)
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hK _ _ _ rfl rfl rfl
    · ftactic => exact ⟨hbL.arena_len_le, harL_l, hcap_lt⟩

private theorem sweep_exit_inv {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {R : Mem 64 → Prop}
    {start rwL srcN : Nat} {dst first_red irred redd : BitVec 64} {has_iar new_unit : Bool}
    {mE : Mem 64} (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_al : hPre.arena_len = h0.arena_len) (hst_dst : start ≤ dst.toNat)
    (hdst_src : dst.toNat ≤ srcN) (hsrcN_le : srcN ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hsrc_ref : srcN = h0.arena_len.toNat ∨ srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hshL : hL = collectSweepClauseHdr h0 hL.unassigned hL.unflushed hL.trail_end hL.wlen
      hL.wusable hL.num_binary hL.oom) (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactPrefixOk F_cur h0.cur_vars.toNat dst.toNat vsL.arena)
    (hcmpS : CompactPrefixOk F_cur h0.cur_vars.toNat start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values h0.cur_level.toNat first_red)
    (hrootL : h0.cur_level = 0#64 → start = 0 ∧
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → h0.trail_end.toNat < hL.trail_end.toNat))
    (hposL : 0 < h0.cur_level.toNat → new_unit = false ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv hPre.trail_end.toNat hPre.arena_len.toNat srcN dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mE)
    (hsrc_end : h0.arena_len.toNat < srcN + 3) :
    SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd has_iar
      false new_unit mE :=
  ⟨hst_dst, Nat.le_trans hdst_src hsrcN_le, hhas_iar, fun hf => absurd hf (by decide),
    hL, vsL, rwL, hshL, hbL, hlenL, { hrelL with oom_eq := rfl }, fun _ => Or.inl hrelL.oom_eq,
    hcmpD, hcmpS, hlayL, hltL, hwokL, hst_inL, hfrL, hrootL,
    fun hp0 => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, hrm⟩ := hposL hp0
      refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
      rcases hsrc_ref with heq | hmem
      · rw [heq] at hrm; rwa [hpre_al]
      · have hb := hwPre.arena.refs_wf srcN (hpre_al ▸ hmem)
        rw [hpre_al] at hb; have := hb.1; omega, hmE⟩

private theorem sweepLoop_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64) (m0 : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start : Nat) (srcInit dstInit frInit irInit rdInit : BitVec 64)
    (iarInit nuInit : Bool) (hb0 : DenseHdrBounds h0) (harPtr : arPtr = h0.arena)
    (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars)
    (halenPtr : alen = h0.arena_len) (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_eq : hPre = h0)
    (hpre_ar : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < h0.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32)
    (hinit : SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start srcInit dstInit frInit
      iarInit false nuInit m0)
    (Js : Cont [i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (hJs : ∀ src' dst' first_red' irred' redd' (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' has_iar'
        unsat' new_unit' mE →
      Js (src', dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE) :
    wp Γ Q X
      (sweepLoopAst hp arPtr valsPtr rsnsPtr cv alen (decide (h0.cur_level = 0#64)) Js
        (Arg.var srcInit) (Arg.var dstInit) (Arg.var frInit) (Arg.var irInit) (Arg.var rdInit)
        (Arg.var iarInit) (Arg.var nuInit)) m0 := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hal_lt0 : h0.arena_len.toNat < 2 ^ 29 := by have := hb0.arena_len_le; omega
  refine wp_while_state
    (fun s : Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool × Bool =>
      (BitVec.ofNat 64 s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
        s.2.2.2.2.2.2, PUnit.unit))
    (fun s => h0.arena_len.toNat - s.1)
    (fun s mL => s.1 ≤ h0.arena_len.toNat ∧ SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start
      (BitVec.ofNat 64 s.1) s.2.1 s.2.2.1 s.2.2.2.2.2.1 false s.2.2.2.2.2.2 mL) ?_ ?_
  · intro J_loop hL_entry
    have hsrc0 : BitVec.ofNat 64 srcInit.toNat = srcInit := by simp
    exact hsrc0 ▸ hL_entry (srcInit.toNat, dstInit, frInit, irInit, rdInit, iarInit, nuInit) m0
      ⟨hinit.2.2.1, by simpa [hsrc0] using hinit⟩
  · rintro J_loop ⟨srcN, dst, first_red, irred, redd, has_iar, new_unit⟩ mL ⟨hsrcN_le, hinv⟩ hLoop
    obtain ⟨hst_dst, hdst_src, hsrc_le, hhas_iar, _, hsrc_ref, hL, vsL, rwL, hbL, hlenL, hshL,
      hrelL, hcmpD, hcmpS, hlayL, hltL, hwokL, hst_inL, htailL, hfrL, hrootL, hposL, hmL⟩ := hinv
    have hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN := Nat.mod_eq_of_lt (by omega)
    dsimp only at hst_dst hdst_src hhas_iar hsrc_ref hcmpD hst_inL htailL hfrL hrootL hposL
    rw [hsrc_tn] at hdst_src hsrc_ref htailL hposL
    have hL_ar : hL.arena = arPtr :=
      (cfgEq_fields hrelL.cfg).2.1.symm.trans harPtr.symm
    have harL_0 : vsL.arena.length = h0.arena_cap.toNat := by
      have hc := (cfgEq_fields hrelL.cfg).1.symm
      have hlen_eq : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
      rw [hlen_eq]; exact congrArg BitVec.toNat hc
    simp only [Blocks.get]; rw [halenPtr]
    dsimp only [qCmp, qAdd]; c0_hstep; c0_hstep_np
    · have hsrc_lt : srcN < h0.arena_len.toNat := by bv_omega
      c0_hstep; c0_hstep; c0_hstep_np
      · have hsrc3_not : h0.arena_len.toNat < srcN + 3 := by bv_omega
        c0_hstep
        exact hJs _ _ _ _ _ _ _ _ _ (sweep_exit_inv hwPre hpre_al hst_dst hdst_src hsrcN_le
          hhas_iar (hsrc_ref rfl) hbL hlenL hshL hrelL hcmpD hcmpS hlayL hltL hwokL hst_inL hfrL
          hrootL hposL hmL hsrc3_not)
      · have hsrc3 : srcN + 3 ≤ h0.arena_len.toNat := by bv_omega
        have hsrc_mem : srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat :=
          (hsrc_ref rfl).resolve_left (by omega)
        have hs0_lt : srcN < vsL.arena.length := by rw [harL_0]; have := hb0.arena_len_le; omega
        have hs2_lt : srcN + 2 < vsL.arena.length := by rw [harL_0]; have := hb0.arena_len_le; omega
        refine sweepLoop_loads_wp Γ hNext hp arPtr srcN hL vsL R mL Q X hbL hlenL hL_ar hs0_lt
          hs2_lt hsrc_tn (by rw [hrelL.al]; exact hsrc3) hmL
          (fun hdr0 old_sz nsrc => sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv h0.arena_len
            (BitVec.ofNat 64 srcN) dst first_red irred redd nsrc hdr0 old_sz has_iar
            (decide (h0.cur_level = 0#64)) new_unit Js J_loop)
          fun hdr0 old_sz nsrc hhdr_l hsz_l hnsrc_l => ?_
        have hs32 : (BitVec.setWidth 32 (BitVec.ofNat 64 srcN)).toNat = srcN := by
          rw [BitVec.toNat_setWidth, hsrc_tn, Nat.mod_eq_of_lt (by omega)]
        have hnx_b := arenaNextOff_bounds (ar := vsL.arena)
          (alen := hL.arena_len.toNat) (cref := srcN) (by rw [hrelL.al]; exact hsrc3)
        have hnx_lt : arenaNextOff vsL.arena hL.arena_len.toNat srcN < 2 ^ 32 := by
          rw [hrelL.al] at hnx_b ⊢; omega
        have hnsrc_eq : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat srcN := by
          rw [hnsrc_l, hs32, Dense.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hnx_lt]
        have hhdr_orig : hdr0 = arenaHdr vsPre.arena srcN := by
          rw [hhdr_l]; unfold arenaHdr; rw [← htailL srcN (Nat.le_refl _) hsrc_lt,
            List.getElem?_eq_getElem hs0_lt, Option.getD_some]
        have hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena srcN := by
          rw [hsz_l]; unfold arenaClauseSize; rw [← htailL (srcN + 2) (by omega) hsrc3,
            List.getElem?_eq_getElem hs2_lt, Option.getD_some]
        have hnx_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat srcN := by
          rw [hnsrc_eq, hrelL.al]
          have h0' := htailL srcN (Nat.le_refl _) hsrc_lt
          have h2' := htailL (srcN + 2) (by omega) hsrc3
          unfold arenaNextOff
          simp only [show ¬ (srcN + 3 > h0.arena_len.toNat) by omega, ↓reduceIte, h0', h2']
          split; · rfl
          · split
            · exact arenaSkipShrk_eq_of_ge (lo := srcN) (by omega)
                (fun i hi1 hi2 => htailL i (by omega) hi2)
            · rfl
        have hnx_b0 := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
          (cref := srcN) hsrc3
        have hnx_lt0 : nsrc.toNat ≤ h0.arena_len.toNat := by rw [hnx_pre]; exact hnx_b0.2
        have hnx_step : h0.arena_len.toNat - nsrc.toNat < h0.arena_len.toNat - srcN := by
          rw [hnx_pre]; omega
        have hnsrc_64 : BitVec.ofNat 64 nsrc.toNat = nsrc := by simp
        rw [← halenPtr]
        exact sweepLoop_postNext_wp Γ hp arPtr valsPtr rsnsPtr cv alen mL Q X h0 hPre hL
          F0 F_cur vs0 vsPre vsL R start rwL srcN dst first_red irred redd nsrc hdr0
          old_sz has_iar new_unit Js J_loop hSweep hb0 harPtr hvalsPtr hrsnsPtr hcvPtr
          halenPtr hwPre hpre_al hpre_eq hpre_ar hpre_nd hpre_vs hpre_rsn_mk hst_dst
          hdst_src hsrc_lt hsrc3 hsrc_mem hhdr_orig hsz_orig hnx_pre hnx_lt0 hhas_iar
          hbL hlenL hshL hrelL hcmpD hcmpS hlayL hltL hwokL hst_inL htailL hfrL hrootL hposL
          hmL (fun dst' fr' ir' rd' iar' uns' nu' mE he =>
            hJs (BitVec.ofNat 64 srcN) dst' fr' ir' rd' iar' uns' nu' mE he)
          (fun dst' fr' ir' rd' iar' nu' m' hinv' =>
            hnsrc_64 ▸ hLoop (nsrc.toNat, dst', fr', ir', rd', iar', nu') m'
              hnx_step ⟨hnx_lt0, by rw [hnsrc_64]; exact hinv'⟩)
    · have hsrc_ge : h0.arena_len.toNat ≤ srcN := by bv_omega
      c0_hstep
      exact hJs _ _ _ _ _ _ _ _ _ (sweep_exit_inv hwPre hpre_al hst_dst hdst_src hsrcN_le
        hhas_iar (hsrc_ref rfl) hbL hlenL hshL hrelL hcmpD hcmpS hlayL hltL hwokL hst_inL hfrL
        hrootL hposL hmL (by omega))

/-! ## 5. Top-Level Entry Proof (`kissat_sparse_collect_impl_wp`) -/

public theorem kissat_sparse_collect_impl_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec) :
    ∀ xs m Q X, sparseCollectImplSpec xs m Q X →
      Func.wp Γ kissat_sparse_collect_impl_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap_b, hlen, ⟨dm0, oom0, hdm0_pos, hw_dm⟩, hdwl0, hnd, hdm0, hrmk0,
      hm, hQ⟩
  have hw : CoreWitnessInv F0 F_cur h vs := sc_coreWitnessInv_of_dm_oom hdm0 hw_dm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (fun p : Nat × Nat => (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2, ()))
        (PreSweepJoinInv hp F0 F_cur h vs R) ?_ ?_
      · rintro _ ⟨st, pi⟩ mP
          ⟨hst_le, hst_pos, arPre, harPre, hst_mem, hcmpP, hrmP, hwP, hndP, hdwlP, hrmkP, hmP⟩
        dsimp only [Blocks.get]
        have hwatP := hwP.watches
        let vsPre := vs.set .arena arPre
        have hdm_imp : 0 < (BitVec.ofNat 64 st).toNat → h.dense_mode = 0#64 := fun _ => hdm0
        have hdwlF : 0 < (BitVec.ofNat 64 st).toNat → ∀ l < 2 * h.cur_vars.toNat,
            Arena.arenaWatchLargePairsOk (arenaClauseRefs vsPre.arena h.arena_len.toNat)
              vsPre.arena h.oom h.cur_vars.toNat l
              (Arena.arenaWatchLargePairs vsPre.watch_stk
                (watchOff vsPre.watch_vec l) (watchSize vsPre.watch_vec l)) := fun hpos => by
          have hst_tn : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt (by
            have := hb.arena_cap_lt; have := hb.arena_len_le; have : dimacsBound = 2 ^ 28 := rfl
            omega)
          change ∀ l < 2 * h.cur_vars.toNat,
            Arena.arenaWatchLargePairsOk (arenaClauseRefs arPre h.arena_len.toNat) arPre h.oom
              h.cur_vars.toNat l
              (Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))
          exact hdwlP (hst_pos (by rwa [hst_tn] at hpos)).1 hdm0
        sym =>
          fcall (flushBinRangeSparseSpec_of_spec hFlush)
          · ftactic =>
              rename_i wvec' wstk' wsort' wlen' wu' nb' mF hbF hlenF hlayF _ hltF hwokF
              have hst_init := flush_post_ok hb hlen hdm0 hst_le hst_pos harPre hst_mem hcmpP hrmP
                hwP hbF hlenF hlayF hltF hwokF (by simpa only [Std.ExtHashMap.sep_assoc] using hm)
              have hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs a := fun a ha =>
                ArrVals.get_set_ne vs ha arPre
              have hpre_nd : ArenaVarsNodup h.arena_len.toNat vsPre.arena := hndP
              have hpre_rsn : 0 < h.cur_level.toNat → ∀ idx < h.trail_end.toNat,
                  let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32
                  (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → st ≤ rsn.toNat →
                  (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 :=
                fun hp0 idx hidx hlg hne hge =>
                  hrmkP hp0 (hrmk0 hp0) idx hidx (Classical.byContradiction fun h0z => by
                    have hz : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                        0#32).toNat = 0 := by omega
                    have hff := hw.level0_rsn_none idx hidx hz
                    change vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
                      0xFFFFFFFF#32 = 0xFFFFFFFF#32 at hff
                    exact absurd hff hne)
                    hlg hge
              refine wp_join_state
                (fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool ×
                    Bool × Bool =>
                  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
                    s.2.2.2.2.2.2.2, ()))
                (fun s mE => SweepExitInv hp F0 F_cur h h vs vsPre R st s.2.1 s.2.2.1 s.2.2.2.1
                  s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 mE) ?_ ?_
              · rintro _ ⟨_, dst, fr, ir, rd, iar, uns, nu⟩ mE hexit
                dsimp only [Blocks.get]
                exact postSweep_wp Γ hMoveRed hRewatch hp h.arena mE Q X h h F0 F_cur vs vsPre R st
                  dst fr ir rd iar uns nu rfl hb hcap_b hwP rfl rfl rfl rfl rfl hdm0
                  (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hexit hQ
              · intro Js hJs
                exact sweepLoop_wp Γ hNext hSweep hp h.arena h.values h.reason h.cur_vars
                  h.arena_len mF Q X h h F0 F_cur vs vsPre R st (BitVec.ofNat 64 st)
                  (BitVec.ofNat 64 st) 0xFFFFFFFF#64 (BitVec.ofNat 64 pi) 0#64 false false hb rfl
                  rfl rfl rfl rfl hwP rfl rfl harPre hpre_nd hpre_vs hpre_rsn hst_init Js
                  (fun src' dst' fr' ir' rd' iar' uns' nu' mE he =>
                    hJs (src', dst', fr', ir', rd', iar', uns', nu') mE he)
          · ftactic => exact denseHdrBounds_to_watch hb
          · ftactic => exact col_arrLensOk_set hlen (a := .arena) harPre
      · intro Jp hJp
        sym =>
          fsteps_nogrp
          · ftactic => exact hJp (0, 0) m (preSweep_zero_ok hb hlen hw hnd hdwl0 hrmk0 hm)
          · ftactic =>
              have hcl_pos : 0 < h.cur_level.toNat := by
                have hne : h.cur_level ≠ 0#64 := by assumption
                have := h.cur_level.isLt
                exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
              have hfp_pos : 0 < h.first_reducible.toNat := by bv_omega
              have hfp_lt : h.first_reducible.toNat < h.arena_len.toNat := by bv_omega
              exact preSweep_wp Γ hp m Q X h F0 F_cur vs R hb hlen hw hnd (hdwl0 hcl_pos)
                hrmk0 hcl_pos hfp_pos hfp_lt hm Jp hJp
          · ftactic => exact hJp (0, 0) m (preSweep_zero_ok hb hlen hw hnd hdwl0 hrmk0 hm)
          · ftactic => exact hJp (0, 0) m (preSweep_zero_ok hb hlen hw hnd hdwl0 hrmk0 hm)
          · ftactic => exact hJp (0, 0) m (preSweep_zero_ok hb hlen hw hnd hdwl0 hrmk0 hm)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
