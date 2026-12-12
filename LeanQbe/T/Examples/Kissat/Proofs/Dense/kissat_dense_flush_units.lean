/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_flush_units
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.DenseUnitsHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_dense_flush_units` (`Proofs.Dense.kissat_dense_flush_units`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private noncomputable abbrev dfuCompactAst (hp wstkPtr arenaPtr flPtr valsPtr cvPtr : BitVec 64)
    (unit32 : BitVec 32) (off64 end64 : BitVec 64) (Jdone : Cont [i64, i64]) :
    Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[i64, i64]]) =>
      Blocks.cons
        (fun (p_37 : Tup Val [i64, i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_37.fst, Arg.var end64, ()) } fun p_38 =>
          Expr.jnz (Arg.var p_38.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_37.fst, Arg.imm 4, ()) } fun p_39 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var wstkPtr, Arg.var p_39.fst, ()) } fun p_40 =>
            Expr.load i32 (Arg.var p_40.fst) fun ld_12 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_37.fst, Arg.imm 1, ()) } fun p_41 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_12, Arg.imm 2147483648, ()) } fun p_42 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_42.fst, Arg.imm 0, ()) } fun p_43 =>
            Expr.jnz (Arg.var p_43.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_37.snd.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var wstkPtr, Arg.var p.fst, ()) } fun p =>
              Expr.store (Arg.var ld_12) (Arg.var p.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_37.snd.fst, Arg.imm 1, ()) } fun p =>
                Expr.jump Js_1.fst (Arg.var p_41.fst, Arg.var p.fst, ())))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                  args := (Arg.var p_41.fst, Arg.var end64, ()) } fun p_44 =>
              Expr.jnz (Arg.var p_44.fst)
                (Expr.jump Jdone (Arg.var p_41.fst, Arg.var p_37.snd.fst, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_41.fst, Arg.imm 4, ()) } fun p_45 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var wstkPtr, Arg.var p_45.fst, ()) } fun p_46 =>
                Expr.load i32 (Arg.var p_46.fst) fun ld_13 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_41.fst, Arg.imm 1, ()) } fun p_47 =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_13, ()) }
                  fun p_48 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_48.fst, Arg.imm 4, ()) } fun p_49 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arenaPtr, Arg.var p_49.fst, ()) } fun p_50 =>
                Expr.load i32 (Arg.var p_50.fst) fun ld_14 =>
                Expr.group
                  (fun (_Js : Tup Cont [[]]) =>
                    Blocks.cons
                      (fun (_ : Tup Val []) =>
                        Expr.jump Js_1.fst (Arg.var p_47.fst, Arg.var p_37.snd.fst, ()))
                      Blocks.nil)
                  fun (Js : Tup Cont [[]]) =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld_14, Arg.imm 524288, ()) } fun p_51 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                    args := (Arg.var p_51.fst, Arg.imm 0, ()) } fun p_52 =>
                Expr.jnz (Arg.var p_52.fst)
                  (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                    (Arg.var hp, Arg.var ld_14, ()) fun (_ : Tup Val []) =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_13, ()) }
                    fun p_54 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_54.fst, Arg.imm 2, ()) } fun p_55 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_55.fst, Arg.imm 4, ()) } fun p_56 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_56.fst, ()) } fun p_57 =>
                  Expr.load i32 (Arg.var p_57.fst) fun ld_15 =>
                  Expr.group
                    (fun (_Js2 : Tup Cont [[]]) =>
                      Blocks.cons
                        (fun (_ : Tup Val []) =>
                          dfuMarkGarbBodyAst hp arenaPtr ld_13 ld_14 ld_15 Js.fst)
                        Blocks.nil)
                    fun (Js : Tup Cont [[]]) =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld_14, Arg.imm 4194304, ()) } fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (dfuMarkElimAst hp flPtr arenaPtr valsPtr cvPtr unit32 ld_13 ld_15 Js.fst)
                    (Expr.jump Js.fst ()))
                  (Expr.jump Js.fst ()))))
            (Expr.jump Jdone (Arg.var p_37.fst, Arg.var p_37.snd.fst, ())))
        Blocks.nil)
    fun (Js_1 : Tup Cont [[i64, i64]]) => Expr.jump Js_1.fst (Arg.var off64, Arg.var off64, ())

private def DfuCompactTail (hp : BitVec 64) (h hL : FullHdr) (vsL : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
    array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.flags vsL.flags ⋆
    array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R

private theorem dfuCompact_of_mem {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m) :
    (array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.arena vsL.arena ⋆
      DfuCompactTail hp h hL vsL R) m := by
  unfold DfuCompactTail; exact by framecalc using hm

private theorem dfuCompact_to_mem {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.arena vsL.arena ⋆
      DfuCompactTail hp h hL vsL R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m := by
  unfold DfuCompactTail at hm; exact by framecalc using hm

private theorem dfu_compact_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp cvPtr : BitVec 64) (h h0 : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vs0 : ArrVals) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (off64 end64 : BitVec 64) (Jdone : Cont [i64, i64]) (m0 : Mem 64)
    (hfr0 : DenseFlushFrame h h0 vs vs0) (hcv_ptr : h0.cur_vars = cvPtr)
    (hb0 : DenseHdrBounds h0)
    (hlen0 : ArrLensOk h0 denseUnitArrs vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hl0 : h0.cur_level = 0#64)
    (hdm0 : h0.dense_mode ≠ 0#64)
    (hu_lt : unit32.toNat < 2 * h0.cur_vars.toNat)
    (hoff_eq : off64.toNat = watchOff vs0.watch_vec unit32.toNat)
    (hend_eq : end64.toNat = off64.toNat + watchSize vs0.watch_vec unit32.toNat)
    (hend_le : end64.toNat ≤ h0.wlen.toNat)
    (hm0 : (Eq (h0.At hp) ⋆ array (t := i32) h.trail vs0.trail ⋆
      array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.watch_stk vs0.watch_stk ⋆
      array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.flags vs0.flags ⋆
      array (t := i8) h.values vs0.values ⋆ ArrSet h DfuRest vs0 ⋆ R) m0)
    (hDone : ∀ (q : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      off64.toNat ≤ q.toNat → q.toNat ≤ end64.toNat →
      DenseFlushFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 { vs1 with watch_stk := vs0.watch_stk } →
      ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.trail_end = h0.trail_end → h1.cur_level = 0#64 → h1.wlen = h0.wlen →
      vs1.trail = vs0.trail → vs1.watch_vec = vs0.watch_vec →
      BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk unit32.toNat
        off64.toNat (q.toNat - off64.toNat) →
      (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → vs1.watch_stk[i]? = vs0.watch_stk[i]?) →
      arenaClauseRefs vs1.arena h1.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (Eq (h1.At hp) ⋆ array (t := i32) h.trail vs1.trail ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆
        array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ array (t := i32) h.flags vs1.flags ⋆
        array (t := i8) h.values vs1.values ⋆ ArrSet h DfuRest vs1 ⋆ R) m1 →
      Jdone (end64, q, ()) m1) :
    wp Γ Q X (dfuCompactAst hp h.watch_stk h.arena h.flags h.values cvPtr
      unit32 off64 end64 Jdone) m0 := by
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hdw0 : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
  let St := BitVec 64 × BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (p, q, hL, vsL) ml =>
    off64.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ end64.toNat ∧
    DenseFlushFrame h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL denseUnitArrs vsL ∧
    CoreWitnessInv F0 F_cur hL { vsL with watch_stk := vs0.watch_stk } ∧
    ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
    hL.trail_end = h0.trail_end ∧ hL.cur_level = 0#64 ∧ hL.wlen = h0.wlen ∧
    vsL.trail = vs0.trail ∧ vsL.watch_vec = vs0.watch_vec ∧
    BinOnlyWatchSliceOk F_cur hL.cur_vars.toNat vsL.watch_stk unit32.toNat
      off64.toNat (q.toNat - off64.toNat) ∧
    DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      unit32.toNat p.toNat (end64.toNat - p.toNat) ∧
    (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → vsL.watch_stk[i]? = vs0.watch_stk[i]?) ∧
    arenaClauseRefs vsL.arena hL.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    (array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.arena vsL.arena ⋆
      DfuCompactTail hp h hL vsL R) ml
  unfold dfuCompactAst
  refine wp_while_state (α := St) (fun st => (st.1, st.2.1, ()))
    (fun st => end64.toNat - st.1.toNat) Inv ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hLoop (off64, off64, h0, vs0) m0 ⟨Nat.le_refl _, Nat.le_refl _, by omega, hfr0, hb0,
          hlen0, hw0, hnd0, rfl, hl0, rfl, rfl, rfl, by rw [Nat.sub_self]; exact .empty, ?_,
          fun _ _ => rfl, rfl, dfuCompact_of_mem hm0⟩
        exact denseSlice_congr hoff_eq.symm (by omega) (hdw0.slices unit32.toNat hu_lt)
  · rintro _ ⟨p, q, hL, vsL⟩ ml ⟨hq_ge, hqp, hp_le, hfrL, hbL, hlenL, hwL, hndL, hteL, hl0L,
      hwlL_eq, htrL, hwvL, hbinL, hsliceL, houtL, hrefsL, hmL⟩ hLoop
    clear hm0
    have hcvL : hL.cur_vars = h0.cur_vars := hfrL.hdr.cur_vars.trans hfr0.hdr.cur_vars.symm
    have halL : hL.arena_len = h0.arena_len := hfrL.arena_len.trans hfr0.arena_len.symm
    have hmvL : hL.max_vars = h0.max_vars :=
      (congrArg FullHdrCfg.max_vars hfrL.hdr.cfg).trans
        (congrArg FullHdrCfg.max_vars hfr0.hdr.cfg).symm
    have hacL : hL.arena_cap = h0.arena_cap :=
      (congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg).trans
        (congrArg FullHdrCfg.arena_cap hfr0.hdr.cfg).symm
    have hwcL : hL.wcap = h0.wcap :=
      (congrArg FullHdrCfg.wcap hfrL.hdr.cfg).trans
        (congrArg FullHdrCfg.wcap hfr0.hdr.cfg).symm
    have hwsL_len : vsL.watch_stk.length = h0.wcap.toNat := by
      rw [← hwcL]; exact hlenL .watch_stk (by decide)
    have harL_len : vsL.arena.length = h0.arena_cap.toNat := by
      rw [← hacL]; exact hlenL .arena (by decide)
    have hidx_p := dfu_idx_mul4 p (by omega)
    have hidx_q := dfu_idx_mul4 q (by omega)
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by omega
          have hq_stk : q.toNat < vsL.watch_stk.length := by omega
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vsL.watch_stk[p.toNat]? = some w0 := by
            rw [List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨_, hot_lt, _, hslice1⟩ := denseSlice_step_bin hsliceL (by omega) hw0_at
            (by assumption)
          have hbin_w0 : (w0 &&& 0x80000000#32) ≠ 0#32 := by assumption
          have hw0_ne : w0 ≠ 0xFFFFFFFF#32 := by
            intro heq; rw [heq] at hot_lt
            have hff : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat = 0x7FFFFFFF := by decide
            have hmv_lt := hbL.max_vars_lt; unfold dimacsBound at hmv_lt
            have hcv_le := hbL.cur_vars_le
            omega
          have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hq1_eq : (q + 1#64).toNat = q.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rename_i pk1 hpk1 _ hm1 _ _
          let vs1 := { vsL with watch_stk := pk1 }
          have hws1_len : pk1.length = hL.wcap.toNat := by
            rw [hpk1, List.length_set, hwsL_len, hwcL]
          have hlen1 : ArrLensOk hL denseUnitArrs vs1 := fun a ha => by
            cases a with
            | watch_stk => exact hws1_len
            | _ => exact hlenL _ ha
          have hout1 : ∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) →
              pk1[i]? = vs0.watch_stk[i]? := fun i hi => by
            have hne : q.toNat ≠ i := by omega
            rw [hpk1, hidx_q, List.getElem?_set_ne hne]; exact houtL i hi
          have hbin_congr : BinOnlyWatchSliceOk F_cur hL.cur_vars.toNat pk1 unit32.toNat
              off64.toNat (q.toNat - off64.toNat) :=
            dfu_binOnly_congr (fun k hk => by
              have hne : q.toNat ≠ off64.toNat + k := by omega
              rw [hpk1, hidx_q, List.getElem?_set_ne hne]) hbinL
          have hbin_snoc := dfu_binOnly_snoc hbin_congr (by
            rw [hpk1, hidx_q, show off64.toNat + (q.toNat - off64.toNat) = q.toNat by omega,
              List.getElem?_set_self hq_stk])
            hbin_w0 hw0_ne hot_lt (by
              have hb := denseSlice_step_bin hsliceL (by omega) hw0_at hbin_w0
              exact hb.2.2.1)
          have hbin1 : BinOnlyWatchSliceOk F_cur hL.cur_vars.toNat pk1 unit32.toNat
              off64.toNat ((q + 1#64).toNat - off64.toNat) := by
            rw [hq1_eq, show q.toNat + 1 - off64.toNat = q.toNat - off64.toNat + 1 by omega]
            exact hbin_snoc
          have hslice1' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
              pk1 unit32.toNat (p + 1#64).toNat (end64.toNat - (p + 1#64).toNat) := by
            rw [hp1_eq]
            refine dfu_denseSlice_congr_wstk (fun k hk => ?_) hslice1
            have hne : q.toNat ≠ p.toNat + 1 + k := by omega
            rw [hpk1, hidx_q, List.getElem?_set_ne hne]
          have hfr1 : DenseFlushFrame h hL vs vs1 :=
            ⟨hfrL.hdr, hfrL.arena_len, hfrL.first_reducible, hfrL.wlen, hfrL.fuel,
              hfrL.dense_mode, hfrL.arena_refs⟩
          refine hLoop (p + 1#64, q + 1#64, hL, vs1) _ (by simp only [hp1_eq]; omega)
            ⟨by simp only [hq1_eq]; omega, by simp only [hq1_eq, hp1_eq]; omega,
              by simp only [hp1_eq]; omega,
              hfr1, hbL, hlen1, hwL, hndL, hteL, hl0L, hwlL_eq, htrL, hwvL, hbin1, hslice1',
              hout1, hrefsL, ?_⟩
          · have hrest1 : ArrSet h DfuRest vs1 = ArrSet h DfuRest vsL :=
              ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
            have htail1 : DfuCompactTail hp h hL vs1 R = DfuCompactTail hp h hL vsL R := by
              unfold DfuCompactTail; rw [hrest1]
            rw [htail1]; dsimp only [vs1]; exact by framecalc using hm1
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hge : end64.toNat ≤ (p + 1#64).toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by omega
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vsL.watch_stk[p.toNat]? = some w0 := by
            rw [List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨_, h2rem, _, _, _, _, _⟩ := denseSlice_step_occ hsliceL (by omega) hw0_at
            (by assumption)
          have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
      · ftactic =>
          have hp_lt : p.toNat < end64.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by omega
          have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hp1_lt : (p + 1#64).toNat < end64.toNat := by bv_omega
          have hp1_stk : p.toNat + 1 < vsL.watch_stk.length := by omega
          have hidx_p1 := dfu_idx_add_mul4 p 1 (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vsL.watch_stk[p.toNat]? = some w0 := by
            rw [List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨cr, h2rem, hp1_at, _, _, hcr_mem, hslice2⟩ :=
            denseSlice_step_occ hsliceL (by omega) hw0_at (by assumption)
          have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
            rw [BitVec.toNat_add, hp1_eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hcr_eq : vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'(by
              rw [hidx_p1]; exact hp1_stk) = cr := by
            rw [List.getElem?_eq_getElem hp1_stk] at hp1_at
            simp only [Option.some.injEq] at hp1_at; simpa only [hidx_p1] using hp1_at
          have hcr_wf := hwL.arena.refs_wf cr.toNat hcr_mem
          dsimp only at hcr_wf
          have halL_le := hbL.arena_len_le
          have hacL_lt := hbL.arena_cap_lt; unfold dimacsBound at hacL_lt
          have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
          have hidx_cr := dfu_idx_mul4 (cr.setWidth 64) (by omega)
          have hidx_cr2 := dfu_idx_add_mul4 (cr.setWidth 64) 2 (by omega)
          have hcr_ar : cr.toNat < vsL.arena.length := by rw [harL_len, ← hacL]; omega
          have hcr2_ar : cr.toNat + 2 < vsL.arena.length := by rw [harL_len, ← hacL]; omega
          have hslice2' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
              vsL.watch_stk unit32.toNat (p + 1#64 + 1#64).toNat
              (end64.toNat - (p + 1#64 + 1#64).toNat) :=
            denseSlice_congr hp2_eq.symm (by omega) hslice2
          rw [hcr_eq]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := []) (fun _ mJ => ∃ (hJ : FullHdr) (vsJ : ArrVals),
                DenseFlushFrame h hJ vs vsJ ∧ DenseHdrBounds hJ ∧ ArrLensOk hJ denseUnitArrs vsJ ∧
                CoreWitnessInv F0 F_cur hJ { vsJ with watch_stk := vs0.watch_stk } ∧
                ArenaVarsNodup hJ.arena_len.toNat vsJ.arena ∧
                hJ.trail_end = h0.trail_end ∧ hJ.cur_level = 0#64 ∧ hJ.wlen = h0.wlen ∧
                vsJ.trail = vs0.trail ∧ vsJ.watch_vec = vs0.watch_vec ∧
                vsJ.watch_stk = vsL.watch_stk ∧
                arenaClauseRefs vsJ.arena hJ.arena_len.toNat =
                  arenaClauseRefs vsL.arena hL.arena_len.toNat ∧
                (array (t := i32) h.watch_stk vsJ.watch_stk ⋆
                  array (t := i32) h.arena vsJ.arena ⋆
                  DfuCompactTail hp h hJ vsJ R) mJ) ?_ ?_
              · rintro _ ⟨⟩ mJ ⟨hJ, vsJ, hfrJ, hbJ, hlenJ, hwJ, hndJ, hteJ, hl0J, hwlJ, htrJ, hwvJ,
                  hwsJ, hrefsJ, hmJ⟩
                clear hmL
                rw [Blocks.get_here]
                have hcvJ : hJ.cur_vars = hL.cur_vars :=
                  hfrJ.hdr.cur_vars.trans hfrL.hdr.cur_vars.symm
                have hbinJ : BinOnlyWatchSliceOk F_cur hJ.cur_vars.toNat vsJ.watch_stk
                    unit32.toNat off64.toNat (q.toNat - off64.toNat) := by
                  rw [hwsJ, hcvJ]; exact hbinL
                have hsliceJ : DenseWatchSliceOk F_cur hJ.cur_vars.toNat hJ.arena_len.toNat
                    vsJ.arena vsJ.watch_stk unit32.toNat (p + 1#64 + 1#64).toNat
                    (end64.toNat - (p + 1#64 + 1#64).toNat) := by
                  rw [hwsJ]
                  exact dfu_denseSlice_mono_arena (by rw [hcvJ]) (fun _r hr => hrefsJ ▸ hr)
                    hslice2'
                refine hLoop (p + 1#64 + 1#64, q, hJ, vsJ) mJ (by simp only [hp2_eq]; omega)
                  ⟨hq_ge, by simp only [hp2_eq]; omega, by simp only [hp2_eq]; omega,
                    hfrJ, hbJ, hlenJ, hwJ, hndJ, hteJ, hl0J, hwlJ,
                    htrJ, hwvJ, hbinJ, hsliceJ, fun i hi => by rw [hwsJ]; exact houtL i hi,
                    hrefsJ.trans hrefsL, hmJ⟩
              · intro _ hCont
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hg0 : (vsL.arena[cr.toNat]'hcr_ar &&& 0x00080000#32) = 0#32 := by
                        assumption
                      have hng : arenaClauseGarb vsL.arena cr.toNat = false := by
                        unfold arenaClauseGarb arenaHdr
                        rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]
                        exact hg0
                      have hm_pre : (Eq (hL.At hp) ⋆ (array (t := i32) h.trail vsL.trail ⋆
                          array (t := i32) h.watch_vec vsL.watch_vec ⋆
                          array (t := i32) h.watch_stk vsL.watch_stk ⋆
                          array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
                          array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R)) ml := by
                        have hu := dfuCompact_to_mem hmL; exact by framecalc using hu
                      refine wp_call_of_spec _ _ (hDec _ ml _ X ?_)
                      dsimp only [decClauseCountSpec, vals, Arg.val]
                      refine ⟨hL, _, hm_pre, fun mD hmD => ?_⟩
                      let hD := decClauseCountHdr hL (vsL.arena[cr.toNat]'hcr_ar)
                      have hmD1 : (Eq (hD.At hp) ⋆
                          array (t := i32) h.trail vsL.trail ⋆
                          array (t := i32) h.watch_vec vsL.watch_vec ⋆
                          array (t := i32) h.watch_stk vsL.watch_stk ⋆
                          array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
                          array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) mD := by
                        framecalc
                      obtain ⟨hfrD, hbD, hlenD, hwD, halD, hteD, hl0D, hmD'⟩ :=
                        dfu_dec_clause_count_pres hfrL hbL hlenL hwL hmD1
                      clear hmD hmD1
                      let sz := vsL.arena[((cr.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
                        rw [hidx_cr2, hcr_n]; exact hcr2_ar)
                      have hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat := by
                        dsimp only [sz]; unfold arenaClauseSize
                        rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
                        simp only [hidx_cr2, hcr_n]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hflD_ptr : hD.flags = h.flags :=
                            congrArg FullHdrCfg.flags hfrD.hdr.cfg
                          have hcvD_eq : hD.cur_vars = cvPtr :=
                            hfrD.hdr.cur_vars.trans (hfr0.hdr.cur_vars.symm.trans hcv_ptr)
                          rw [← hflD_ptr, ← hcvD_eq]
                          exact dfu_mark_garb_sat_wp Γ Q X hp h hD F0 F_cur vs vsL R unit32 cr
                            (vsL.arena[cr.toNat]'hcr_ar) sz _ mD hfrD hbD hlenD hwD
                            (by rw [halD]; exact hndL) (hl0D.trans hl0L) hcr_ar
                            (by rw [halD]; exact hcr_mem) hng hsz_eq rfl hmD'
                            (fun h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hte1 hl01 htr1 hwv1 hws1
                                hrefs1 hm1 =>
                              hCont () m1 ⟨h1, vs1, hfr1, hb1, hlen1, hw1, hnd1,
                                hte1.trans (hteD.trans hteL), hl01.trans (hl0D.trans hl0L),
                                hfr1.wlen.trans hfr0.wlen.symm, htr1.trans htrL, hwv1.trans hwvL,
                                hws1, by rw [halD] at hrefs1; exact hrefs1,
                                dfuCompact_of_mem hm1⟩)
                  · ftactic =>
                      exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hteL, hl0L, hwlL_eq, htrL, hwvL,
                        rfl, rfl, hmL⟩
      · ftactic =>
          have hge : end64.toNat ≤ p.toNat := by omega
          have hpeq : p = end64 := BitVec.eq_of_toNat_eq (by omega)
          subst hpeq
          exact hDone q hL vsL ml hq_ge hqp hfrL hbL hlenL hwL hndL hteL hl0L hwlL_eq
            htrL hwvL hbinL houtL hrefsL (dfuCompact_to_mem hmL)

private noncomputable abbrev dfuZeroAst (wstkPtr : BitVec 64) (q64 end64 : BitVec 64)
    (kDone : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_2 : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p_39 : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_39.fst, Arg.var end64, ()) } fun p_40 =>
          Expr.jnz (Arg.var p_40.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_39.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var wstkPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_39.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js_2.fst (Arg.var p.fst, ())))
            kDone)
        Blocks.nil)
    fun (Js_2 : Tup Cont [[i64]]) => Expr.jump Js_2.fst (Arg.var q64, ())

private theorem dfu_zero_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (wstkPtr : BitVec 64) (wstk0 wstk : List (BitVec 32))
    (off64 q64 end64 : BitVec 64) (kDone : Expr Val Cont [.bool])
    (R_z : Mem 64 → Prop) (m0 : Mem 64)
    (hwstk_bd : wstk.length < 2 ^ 61) (hend_bd : end64.toNat ≤ wstk.length)
    (hq_ge : off64.toNat ≤ q64.toNat) (hq_le : q64.toNat ≤ end64.toNat)
    (hbin : ∀ idx < q64.toNat - off64.toNat, wstk[off64.toNat + idx]? ≠ some 0xFFFFFFFF#32)
    (hout : ∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → wstk[i]? = wstk0[i]?)
    (hm0 : (array (t := i32) wstkPtr wstk ⋆ R_z) m0)
    (hDone : ∀ wstkZ mZ, wstkZ.length = wstk.length →
      (∀ idx < q64.toNat - off64.toNat, wstkZ[off64.toNat + idx]? = wstk[off64.toNat + idx]?) →
      (∀ idx < q64.toNat - off64.toNat, wstkZ[off64.toNat + idx]? ≠ some 0xFFFFFFFF#32) →
      (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → wstkZ[i]? = wstk0[i]?) →
      (array (t := i32) wstkPtr wstkZ ⋆ R_z) mZ → wp Γ Q X kDone mZ) :
    wp Γ Q X (dfuZeroAst wstkPtr q64 end64 kDone) m0 := by
  let St := BitVec 64 × List (BitVec 32)
  let Inv : St → Mem 64 → Prop := fun (z, wstkZ) mz =>
    q64.toNat ≤ z.toNat ∧ z.toNat ≤ end64.toNat ∧ wstkZ.length = wstk.length ∧
    (∀ idx < q64.toNat - off64.toNat, wstkZ[off64.toNat + idx]? = wstk[off64.toNat + idx]?) ∧
    (∀ idx < q64.toNat - off64.toNat, wstkZ[off64.toNat + idx]? ≠ some 0xFFFFFFFF#32) ∧
    (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → wstkZ[i]? = wstk0[i]?) ∧
    (array (t := i32) wstkPtr wstkZ ⋆ R_z) mz
  unfold dfuZeroAst
  refine wp_while_state1 (α := St) (fun st => st.1) (fun st => end64.toNat - st.1.toNat)
    Inv ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLoop (q64, wstk) m0
          ⟨Nat.le_refl _, hq_le, rfl, fun _ _ => rfl, hbin, hout, hm0⟩
  · rintro _ ⟨z, wstkZ⟩ mz ⟨hz_ge, hz_le, hlenZ, hprefZ, hbinZ, houtZ, hmZ⟩ hLoop
    have hz_lt : z.toNat < end64.toNat → z.toNat < wstkZ.length := fun hlt => by omega
    have hidx_z := dfu_idx_mul4 z (by omega)
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : z.toNat < end64.toNat := by assumption
          have hz1_eq : (z + 1#64).toNat = z.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hpr1, hbn1, hou1⟩ :=
            dfu_zero_step_pres hq_ge hz_ge hlt (by omega) hbinZ houtZ
          refine hLoop (z + 1#64, wstkZ.set z.toNat 0xFFFFFFFF#32) _ (by simp only [hz1_eq]; omega)
            ⟨by simp only [hz1_eq]; omega, by simp only [hz1_eq]; omega,
              by rw [List.length_set, hlenZ],
              fun idx hidx => by rw [hpr1 idx hidx]; exact hprefZ idx hidx, hbn1, hou1, ?_⟩
          have hidx_z_raw : z.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = z.toNat :=
            idx_mul4_div4 (by omega)
          first
            | framecalc
            | (rw [← hidx_z]; framecalc)
            | (rw [← hidx_z_raw]; framecalc)
      · ftactic =>
          exact hDone wstkZ mz hlenZ hprefZ hbinZ houtZ hmZ

private noncomputable abbrev dfuPostZeroStoreAst (hp wvecPtr : BitVec 64) (unit32 : BitVec 32)
    (offBv qE endBv : BitVec 64) (Jnext : Cont []) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var unit32, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.shl i64, args := (Arg.var p.fst, Arg.var p_2.fst, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var wvecPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var qE, Arg.var offBv, ()) }
    fun p_3 =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_3.fst, ()) } fun p_4 =>
  Expr.store (t := i32) (Arg.var p_4.fst) (Arg.var p.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 464, ()) }
      fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var endBv, Arg.var qE, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p.fst, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 464, ()) }
      fun p_5 =>
    Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_5.fst) (Expr.jump Jnext ()))

private noncomputable abbrev dfuPostCompactAst (hp wvecPtr wstkPtr : BitVec 64) (unit32 : BitVec 32)
    (offBv qE endBv : BitVec 64) (Jnext : Cont []) : Expr Val Cont [.bool] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool rfl,
      args := (Arg.var qE, Arg.var endBv, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (dfuZeroAst wstkPtr qE endBv (dfuPostZeroStoreAst hp wvecPtr unit32 offBv qE endBv Jnext))
    (Expr.jump Jnext ())

private theorem dfu_post_compact_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (hp : BitVec 64) (h h1 hL hC : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (offBv pE qE endBv : BitVec 64) (Jnext : Cont []) (mC : Mem 64)
    (hfrL : DenseFlushFrame h hL vs vsL)
    (hfrC : DenseFlushFrame h hC vs vsC) (hbC : DenseHdrBounds hC)
    (hlenC : ArrLensOk hC denseUnitArrs vsC)
    (hwC : CoreWitnessInv F0 F_cur hC { vsC with watch_stk := vsL.watch_stk })
    (hndC : ArenaVarsNodup hC.arena_len.toNat vsC.arena)
    (hteC : hC.trail_end = h1.trail_end) (hl0C : hC.cur_level = 0#64)
    (hwlC : hC.wlen = h1.wlen) (hwlL : hL.wlen = h1.wlen) (hdmC : hC.dense_mode ≠ 0#64)
    (htrC : vsC.trail = vsL.trail) (tr0 : List (BitVec 32)) (htrL : vsL.trail = tr0)
    (hwvC : vsC.watch_vec = vsL.watch_vec)
    (hrefsC : arenaClauseRefs vsC.arena hC.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk)
    (hbd_u : watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat ≤
      hL.wlen.toNat)
    (hsz_u : watchSize vsL.watch_vec unit32.toNat > 0)
    (hu_lt : unit32.toNat < 2 * hL.cur_vars.toNat)
    (hoff_toNat : offBv.toNat = watchOff vsL.watch_vec unit32.toNat)
    (hpE : pE.toNat = watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat)
    (hend_toNat : endBv.toNat = pE.toNat)
    (hend_eq : pE = endBv)
    (hq_ge : watchOff vsL.watch_vec unit32.toNat ≤ qE.toNat)
    (hqp : qE.toNat ≤ pE.toNat)
    (hbinC : BinOnlyWatchSliceOk F_cur hC.cur_vars.toNat vsC.watch_stk unit32.toNat
      (watchOff vsL.watch_vec unit32.toNat) (qE.toNat - watchOff vsL.watch_vec unit32.toNat))
    (houtC : ∀ i, (i < watchOff vsL.watch_vec unit32.toNat ∨ pE.toNat ≤ i) →
      vsC.watch_stk[i]? = vsL.watch_stk[i]?)
    (hmC : (Eq (hC.At hp) ⋆ array (t := i32) h.trail vsC.trail ⋆
      array (t := i32) h.watch_vec vsC.watch_vec ⋆ array (t := i32) h.watch_stk vsC.watch_stk ⋆
      array (t := i32) h.arena vsC.arena ⋆ array (t := i32) h.flags vsC.flags ⋆
      array (t := i8) h.values vsC.values ⋆ ArrSet h DfuRest vsC ⋆ R) mC)
    (hNext : ∀ hN vsN mN,
      DenseFlushFrame h hN vs vsN → DenseHdrBounds hN → ArrLensOk hN denseUnitArrs vsN →
      CoreWitnessInv F0 F_cur hN vsN → ArenaVarsNodup hN.arena_len.toNat vsN.arena →
      hN.trail_end = h1.trail_end → hN.cur_level = 0#64 → hN.wlen = h1.wlen →
      hN.dense_mode ≠ 0#64 → vsN.trail = tr0 →
      (Eq (hN.At hp) ⋆ array (t := i32) h.trail vsN.trail ⋆
        array (t := i32) h.watch_vec vsN.watch_vec ⋆
        array (t := i32) h.watch_stk vsN.watch_stk ⋆
        array (t := i32) h.arena vsN.arena ⋆ array (t := i32) h.flags vsN.flags ⋆
        array (t := i8) h.values vsN.values ⋆ ArrSet h DfuRest vsN ⋆ R) mN →
      Jnext () mN) :
    wp Γ Q X (dfuPostCompactAst hp h.watch_vec h.watch_stk unit32 offBv qE endBv Jnext) mC := by
  have hdwC : DenseWatchesInv F_cur hC.cur_vars.toNat
      hC.arena_len.toNat hC.wlen.toNat vsC.arena vsC.watch_vec vsL.watch_stk := by
    rw [hwvC, hwlC.trans hwlL.symm, hfrC.hdr.cur_vars.trans hfrL.hdr.cur_vars.symm]
    exact dfu_denseWatches_mono_arena hrefsC hdwL
  have hcvC_eq : hC.cur_vars = hL.cur_vars := hfrC.hdr.cur_vars.trans hfrL.hdr.cur_vars.symm
  have hcvC_n : hC.cur_vars.toNat = hL.cur_vars.toNat := congrArg BitVec.toNat hcvC_eq
  have hwvC_len : vsC.watch_vec.length = 4 * hC.max_vars.toNat := hlenC .watch_vec (by decide)
  have hmvC := hbC.max_vars_lt; have hwcC := hbC.wcap_lt
  have hcvC_le := hbC.cur_vars_le; have hwlC_le := hbC.wlen_le
  unfold dimacsBound at hmvC hwcC
  have hu32_n : (unit32.setWidth 64).toNat = unit32.toNat := bv32_setWidth64_toNat unit32
  have hu2_n : ((unit32.setWidth 64) <<< 1#64).toNat = 2 * unit32.toNat := by
    rw [bv64_shl1_bv_toNat (by omega), hu32_n]
  have hu2_1_idx : ((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 / 4 =
      2 * unit32.toNat + 1 := by
    simp only [Nat.mod_eq_of_lt (by omega : unit32.toNat < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold dfuPostCompactAst
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hq_ne_bv : qE ≠ endBv := by assumption
        have hq_ne : qE.toNat ≠ endBv.toNat := fun h => hq_ne_bv (BitVec.eq_of_toNat_eq h)
        have hwsC_len : vsC.watch_stk.length = hC.wcap.toNat := hlenC .watch_stk (by decide)
        have hwlC_eq : hL.wlen.toNat = hC.wlen.toNat := congrArg BitVec.toNat (hwlL.trans hwlC.symm)
        have hbdC_stk : endBv.toNat ≤ vsC.watch_stk.length := by
          rw [hwsC_len, hend_toNat, hpE]; omega
        have hmC_stk : (array (t := i32) h.watch_stk vsC.watch_stk ⋆
            (Eq (hC.At hp) ⋆ array (t := i32) h.trail vsC.trail ⋆
            array (t := i32) h.watch_vec vsC.watch_vec ⋆
            array (t := i32) h.arena vsC.arena ⋆ array (t := i32) h.flags vsC.flags ⋆
            array (t := i8) h.values vsC.values ⋆ ArrSet h DfuRest vsC ⋆ R)) mC := by
          framecalc
        refine dfu_zero_wp Γ Q X h.watch_stk vsL.watch_stk
          vsC.watch_stk offBv qE endBv _ _ mC (by omega) hbdC_stk
          (by rw [hoff_toNat]; exact hq_ge) (by rw [hend_toNat]; exact hqp)
          (dfu_binOnly_no_sentinel (by simpa [hoff_toNat] using hbinC))
          (by
            intro i hi
            apply houtC
            rcases hi with hi | hi
            · left; rwa [hoff_toNat] at hi
            · right; rwa [← hend_toNat])
          hmC_stk ?_
        intro wstkZ mZ hwsZ hprefZ hbinZ_ne houtZ hmZ
        have hbinZ : BinOnlyWatchSliceOk F_cur hC.cur_vars.toNat wstkZ
            unit32.toNat (watchOff vsL.watch_vec unit32.toNat)
            (qE.toNat - watchOff vsL.watch_vec unit32.toNat) :=
          dfu_binOnly_congr (by simpa [hoff_toNat] using hprefZ) hbinC
        have hu21_lt : 2 * unit32.toNat + 1 < vsC.watch_vec.length := by omega
        have hidx_u21 :
            (((unit32.setWidth 64 <<< 1#64) + 1#64) * 4#64).toNat / 4 = 2 * unit32.toNat + 1 := by
          rw [dfu_idx_add_mul4 _ 1 (by omega), hu2_n]
        have hmZ' : (array (t := i32) h.watch_vec vsC.watch_vec ⋆ Eq (hC.At hp) ⋆
            array (t := i32) h.trail vsC.trail ⋆ array (t := i32) h.watch_stk wstkZ ⋆
            array (t := i32) h.arena vsC.arena ⋆ array (t := i32) h.flags vsC.flags ⋆
            array (t := i8) h.values vsC.values ⋆ ArrSet h DfuRest vsC ⋆ R) mZ := by
          framecalc
        clear hmZ
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i pkN hpkN _ _ _ hmN
            have hoff_lt_p : watchOff vsC.watch_vec unit32.toNat < pE.toNat := by
              rw [hwvC]; omega
            have hq_sub32 :
                (qE - offBv).setWidth 32 =
                BitVec.ofNat 32 (qE.toNat - watchOff vsC.watch_vec unit32.toNat) := by
              have hws_lt := BitVec.isLt (vsC.watch_vec[2 * unit32.toNat + 1]'(by omega))
              have hq_sub_n : (qE - offBv).toNat =
                  qE.toNat - watchOff vsC.watch_vec unit32.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  rw [hoff_toNat]; exact hq_ge)), hoff_toNat, hwvC]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, hq_sub_n, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            have hidx_u21_nat :
                (((unit32.setWidth 64 <<< 1) + 1#64) * 4#64).toNat / 4 =
                  2 * unit32.toNat + 1 := by
              have hu2_nat : ((unit32.setWidth 64) <<< 1).toNat = 2 * unit32.toNat := by
                rw [bv64_shl1_toNat (by omega), hu32_n]
              rw [dfu_idx_add_mul4 _ 1 (by rw [hu2_nat]; omega), hu2_nat]
            have hwvec_eq : pkN =
                vsC.watch_vec.set (2 * unit32.toNat + 1)
                  (BitVec.ofNat 32 (qE.toNat - watchOff vsC.watch_vec unit32.toNat)) := by
              first
                | rw [hpkN, hidx_u21_nat, hq_sub32]
                | rw [hpkN, hidx_u21, hq_sub32]
                | rw [hpkN, hu2_1_idx, hq_sub32]
            let hN := hC.set_wusable (hC.wusable + (pE - qE))
            let vsN := { vsC with watch_vec := pkN, watch_stk := wstkZ }
            have hcvN_eq : hN.cur_vars = hC.cur_vars := rfl
            have halN_eq : hN.arena_len = hC.arena_len := rfl
            have hwlN_eq : hN.wlen = hC.wlen := rfl
            have hdmN_eq : hN.dense_mode = hC.dense_mode := rfl
            have hmvN_eq : hN.max_vars = hC.max_vars := rfl
            have hdwN : DenseWatchesInv F_cur hN.cur_vars.toNat
                hN.arena_len.toNat hN.wlen.toNat vsN.arena vsN.watch_vec vsN.watch_stk := by
              rw [hcvN_eq, halN_eq, hwlN_eq]
              dsimp only [vsN]
              rw [hwvec_eq]
              exact dfu_post_zero_watches hwvC_len hcvC_le
                (show unit32.toNat < 2 * hC.cur_vars.toNat by rw [hcvC_eq]; exact hu_lt) rfl
                (by rw [hwvC]; exact hpE) hoff_lt_p (by rw [hwvC]; exact hq_ge)
                hqp hdwC (by rw [hwvC]; exact hbinZ) (by
                  intro i hi; apply houtZ
                  rcases hi with hi | hi
                  · left; rw [hoff_toNat, ← hwvC]; exact hi
                  · right; rw [hend_toNat]; exact hi)
            have hwN : CoreWitnessInv F0 F_cur hN vsN :=
              { hwC with watches := (by
                  change ModeWatchesInv F_cur hN.cur_vars.toNat hN.arena_len.toNat hN.wlen.toNat
                    hN.dense_mode vsN.arena vsN.watch_vec vsN.watch_stk
                  unfold ModeWatchesInv
                  rw [hdmN_eq]
                  simp only [hdmC, ↓reduceIte]
                  exact hdwN) }
            have hfrN : DenseFlushFrame h hN vs vsN :=
              ⟨{ hfrC.hdr with cfg := hfrC.hdr.cfg },
                hfrC.arena_len, hfrC.first_reducible, hfrC.wlen, hfrC.fuel, hfrC.dense_mode,
                hfrC.arena_refs⟩
            have hbN : DenseHdrBounds hN := { hbC with }
            have hlenN : ArrLensOk hN denseUnitArrs vsN := fun a ha => by
              cases a with
              | watch_vec =>
                exact (congrArg List.length hwvec_eq).trans
                  (List.length_set.trans (hwvC_len.trans
                    (congrArg (4 * BitVec.toNat ·) hmvN_eq.symm)))
              | watch_stk =>
                dsimp only [ArrLensOk, expectedArrLen, ArrVals.get, vsN, hN]
                exact hwsZ.trans hwsC_len
              | _ => exact hlenC _ ha
            have hrestN : ArrSet h DfuRest vsN = ArrSet h DfuRest vsC :=
              ArrSet.congr_vals fun a ha => by
                cases a <;> first | rfl | exact absurd ha (by decide)
            refine hNext hN vsN _ hfrN hbN hlenN hwN hndC hteC hl0C hwlC hdmC
              (htrC.trans htrL) ?_
            dsimp only [hN, vsN] at hmN ⊢
            rw [← hend_eq] at hmN
            rw [hrestN]
            framecalc
    · ftactic =>
        have hdwC' : DenseWatchesInv F_cur hC.cur_vars.toNat
            hC.arena_len.toNat hC.wlen.toNat vsC.arena vsC.watch_vec vsC.watch_stk := by
          have hq_eq_bv : qE = endBv := by assumption
          have hpeq : qE.toNat = pE.toNat := by rw [hq_eq_bv, hend_toNat]
          refine dfu_no_zero_watches (end64 := pE.toNat)
            (by rw [hcvC_eq]; exact hu_lt) rfl (by rw [hwvC]; exact hpE)
            (by rw [hwvC]; omega) hdwC (by rw [hwvC, ← hpeq]; exact hbinC)
            (by rw [hwvC]; exact houtC)
        have hwC' : CoreWitnessInv F0 F_cur hC vsC :=
          { hwC with watches := (by unfold ModeWatchesInv; simpa [hdmC] using hdwC') }
        exact hNext hC vsC mC hfrC hbC hlenC hwC' hndC hteC hl0C hwlC hdmC (htrC.trans htrL) hmC

private theorem dfu_exit {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h hE : FullHdr} {vs vsE : ArrVals} {R : Mem 64 → Prop} {mE : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    (hfrE : DenseFlushFrame h hE vs vsE) (hbE : DenseHdrBounds hE)
    (hlenE : ArrLensOk hE denseUnitArrs vsE) (hwE : CoreWitnessInv F0 F_cur hE vsE)
    (hndE : ArenaVarsNodup hE.arena_len.toNat vsE.arena) (hl0E : hE.cur_level = 0#64)
    (hm : (Eq (hE.At hp) ⋆ array (t := i32) h.trail vsE.trail ⋆
      array (t := i32) h.watch_vec vsE.watch_vec ⋆ array (t := i32) h.watch_stk vsE.watch_stk ⋆
      array (t := i32) h.arena vsE.arena ⋆ array (t := i32) h.flags vsE.flags ⋆
      array (t := i8) h.values vsE.values ⋆ ArrSet h DfuRest vsE ⋆ R) mE)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseFlushFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (hE.inconsistent == 0#64, ()) mE := by
  refine hQ (hE.inconsistent == 0#64) hE vsE mE hfrE hbE hlenE hwE hndE hl0E ?_ ?_
  · intro hbf
    have hne : hE.inconsistent ≠ 0#64 := by intro heq; rw [heq] at hbf; cases hbf
    exact hwE.ext_sound.2 (hwE.inconsistent_sound hne)
  · rw [← ArrSet.congr_hdr hfrE.hdr.cfg, arrSet_carve_denseUnit_dfu]
    simpa only [sep_assoc] using hm

private def DfuOuterTail (h : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.arena vsL.arena ⋆
    array (t := i32) h.flags vsL.flags ⋆ array (t := i8) h.values vsL.values ⋆
    ArrSet h DfuRest vsL ⋆ R

private theorem dfuOuter_of_mem {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ DfuOuterTail h vsL R) m := by
  unfold DfuOuterTail; exact by framecalc using hm

private theorem dfuOuter_to_mem {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ DfuOuterTail h vsL R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m := by
  unfold DfuOuterTail at hm; exact by framecalc using hm

/-- Small-footprint WP soundness proof for `kissat_dense_flush_units`. -/
public theorem kissat_dense_flush_units_wp (Γ : Env)
    (hProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, denseFlushUnitsSpec a m Q X →
      Func.wp Γ kissat_dense_flush_units_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb0, hlen0, hw0, hnd0, hl0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_dense_flush_units_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ (h.inconsistent == 0#64) h vs m
          ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hb0 hlen0 hw0 hnd0 hl0
          (fun hbf => hw0.ext_sound.2 (hw0.inconsistent_sound (fun heq => by
            rw [heq] at hbf; cases hbf)))
          hm0
    · ftactic =>
        rw [ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs) densePropArrs
          (by decide) denseUnitArrs_nodup densePropArrs_nodup] at hm0
        have hfilt_p : denseUnitArrs.filter (· ∉ densePropArrs) =
            [.frame_trail, .phases_target, .phases_best] := by
          decide
        rw [hfilt_p] at hm0
        refine wp_call_of_spec _ _ (hProp _ m _ X ?_)
        dsimp only [densePropagateSpec, vals, Arg.val]
        refine ⟨h, F0, F_cur, vs,
          ArrSet h [.frame_trail, .phases_target, .phases_best] vs ⋆ R,
          hb0, fun a ha => hlen0 a (by
            have hsub : densePropArrs ⊆ denseUnitArrs := by decide
            exact hsub ha), hw0.toLevel0 hl0, hnd0, hdm0,
          by simpa only [sep_assoc] using hm0, ?_⟩
        intro ok1 h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hte1 hok1 hnok1 hm1
        let vs1' : ArrVals :=
          { vs1 with
            frame_trail := vs.frame_trail, phases_target := vs.phases_target,
            phases_best := vs.phases_best }
        have hdp_eq : ArrSet h1 densePropArrs vs1' = ArrSet h1 densePropArrs vs1 :=
          ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
        have hrest1_eq :
            ArrSet h1 [.frame_trail, .phases_target, .phases_best] vs1' =
            ArrSet h [.frame_trail, .phases_target, .phases_best] vs := by
          rw [ArrSet.congr_hdr hfr1.hdr.cfg.symm]
          exact ArrSet.congr_vals fun a ha => by
            cases a <;> first | rfl | exact absurd ha (by decide)
        have hlen1' : ArrLensOk h1 denseUnitArrs vs1' := fun a ha => by
          by_cases hs : a ∈ densePropArrs
          · have he : vs1' a = vs1 a := by cases a <;> first | rfl | exact absurd hs (by decide)
            rw [he]; exact hlen1 a hs
          · have he : vs1' a = vs a := by
              cases a <;> first | rfl | exact absurd (by decide) hs | exact absurd ha (by decide)
            rw [he, expectedArrLen_congr_hdr hfr1.hdr.cfg]; exact hlen0 a ha
        have hw1' : CoreWitnessInv F0 F_cur h1 vs1' :=
          ({ hw1 with arena := hw1.arena } : Level0WitnessInv F0 F_cur h1 vs1').toCore0
        have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 denseUnitArrs vs1' ⋆ R) m1 := by
          rw [ArrSet.carve (h := h1) (as := denseUnitArrs) (vs := vs1') densePropArrs
            (by decide) denseUnitArrs_nodup densePropArrs_nodup,
            hfilt_p, hdp_eq, hrest1_eq]
          simpa only [sep_assoc] using hm1
        clear hm1
        have hfr01 : DenseFlushFrame h h1 vs vs1' :=
          ⟨hfr1.hdr, hfr1.arena_len, hfr1.first_reducible, hfr1.wlen, hfr1.fuel,
            hfr1.dense_mode, hfr1.arena_refs⟩
        have hl01 : h1.cur_level = 0#64 := hw1.cur_level_zero
        have hdm1 : h1.dense_mode ≠ 0#64 := by rw [hfr1.dense_mode]; exact hdm0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcv1 : h1.cur_vars = h.cur_vars := hfr1.hdr.cur_vars
              have hmv1_lt := hb1.max_vars_lt; have hwc1_lt := hb1.wcap_lt
              unfold dimacsBound at hmv1_lt hwc1_lt
              have hcv1_le := hb1.cur_vars_le; have hwl1_le := hb1.wlen_le
              have hte1_le := hb1.trail_end_le
              have hprop0_le : h.propagated.toNat ≤ h1.trail_end.toNat :=
                Nat.le_trans hb0.propagated_le hte1
              let St := BitVec 64 × FullHdr × ArrVals
              let Inv : St → Mem 64 → Prop := fun (ui, hL, vsL) ml =>
                ui.toNat ≤ h1.trail_end.toNat ∧
                DenseFlushFrame h hL vs vsL ∧ DenseHdrBounds hL ∧
                ArrLensOk hL denseUnitArrs vsL ∧ CoreWitnessInv F0 F_cur hL vsL ∧
                ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
                hL.trail_end = h1.trail_end ∧ hL.cur_level = 0#64 ∧ hL.wlen = h1.wlen ∧
                hL.dense_mode ≠ 0#64 ∧ vsL.trail = vs1'.trail ∧
                (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
                  array (t := i32) h.watch_vec vsL.watch_vec ⋆ DfuOuterTail h vsL R) ml
              have htr1_ptr : h1.trail = h.trail := congrArg FullHdrCfg.trail hfr01.hdr.cfg
              have hwv1_ptr : h1.watch_vec = h.watch_vec :=
                congrArg FullHdrCfg.watch_vec hfr01.hdr.cfg
              have hws1_ptr : h1.watch_stk = h.watch_stk :=
                congrArg FullHdrCfg.watch_stk hfr01.hdr.cfg
              have har1_ptr : h1.arena = h.arena := congrArg FullHdrCfg.arena hfr01.hdr.cfg
              have hfl1_ptr : h1.flags = h.flags := congrArg FullHdrCfg.flags hfr01.hdr.cfg
              have hval1_ptr : h1.values = h.values := congrArg FullHdrCfg.values hfr01.hdr.cfg
              rw [htr1_ptr, hwv1_ptr, hws1_ptr, har1_ptr, hfl1_ptr, hval1_ptr]
              refine wp_while_state1 (α := St) (t := i64) (fun st => st.1)
                (fun st => h1.trail_end.toNat - st.1.toNat) Inv ?_ ?_
              · intro _ hLoop
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [ArrSet.congr_hdr hfr01.hdr.cfg.symm, arrSet_carve_denseUnit_dfu] at hm1'
                    exact hLoop (h.propagated, h1, vs1') m1 ⟨hprop0_le, hfr01, hb1, hlen1', hw1',
                      hnd1, rfl, hl01, rfl, hdm1, rfl,
                      dfuOuter_of_mem (by simpa only [sep_assoc] using hm1')⟩
              · rintro _ ⟨ui, hL, vsL⟩ ml ⟨hui_le, hfrL, hbL, hlenL, hwL, hndL, hteL, hl0L,
                  hwlL, hdmL, htrL, hmL⟩ hLoop
                clear hm1'
                have hmvL := hbL.max_vars_lt; have hwcL := hbL.wcap_lt
                unfold dimacsBound at hmvL hwcL
                have hcvL_le := hbL.cur_vars_le; have hwlL_le := hbL.wlen_le
                have hteL_le := hbL.trail_end_le
                have htrL_len : vsL.trail.length = hL.max_vars.toNat := hlenL .trail (by decide)
                have hwvL_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat :=
                  hlenL .watch_vec (by decide)
                have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat :=
                  hlenL .watch_stk (by decide)
                have hcvL_eq : hL.cur_vars = h1.cur_vars :=
                  hfrL.hdr.cur_vars.trans hfr01.hdr.cur_vars.symm
                have hmvL_eq : hL.max_vars = h1.max_vars :=
                  (congrArg FullHdrCfg.max_vars hfrL.hdr.cfg).trans
                    (congrArg FullHdrCfg.max_vars hfr01.hdr.cfg).symm
                have hwcL_eq : hL.wcap = h1.wcap :=
                  (congrArg FullHdrCfg.wcap hfrL.hdr.cfg).trans
                    (congrArg FullHdrCfg.wcap hfr01.hdr.cfg).symm
                have hidx_ui := dfu_idx_mul4 ui (by omega)
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hui_lt : ui.toNat < h1.trail_end.toNat := by assumption
                      have hui1_eq : (ui + 1#64).toNat = ui.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      exact hLoop (ui + 1#64, hL, vsL) ml (by simp only [hui1_eq]; omega)
                        ⟨by simp only [hui1_eq]; omega, hfrL, hbL, hlenL, hwL, hndL, hteL,
                          hl0L, hwlL, hdmL, htrL, hmL⟩
                  · ftactic =>
                      have hui_lt : ui.toNat < h1.trail_end.toNat := by assumption
                      have hui1_eq : (ui + 1#64).toNat = ui.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      exact hLoop (ui + 1#64, hL, vsL) ml (by simp only [hui1_eq]; omega)
                        ⟨by simp only [hui1_eq]; omega, hfrL, hbL, hlenL, hwL, hndL, hteL,
                          hl0L, hwlL, hdmL, htrL, hmL⟩
                  · ftactic =>
                      have hui_lt : ui.toNat < h1.trail_end.toNat := by assumption
                      have hui_tr : ui.toNat < vsL.trail.length := by rw [htrL_len, hmvL_eq]; omega
                      have hui1_eq : (ui + 1#64).toNat = ui.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      let unit32 := vsL.trail[(ui * 4#64).toNat / 4]'(by
                        rw [hidx_ui]; exact hui_tr)
                      have hu32_n : (unit32.setWidth 64).toNat = unit32.toNat :=
                        bv32_setWidth64_toNat unit32
                      have hidx_ui_raw : ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ui.toNat := by
                        rw [show 4 % 2 ^ 64 = 4 from by decide, Nat.mod_eq_of_lt (by omega)]
                        omega
                      have htr_u : vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          rw [hidx_ui_raw]; exact hui_tr) = unit32 := by
                        simp only [unit32, hidx_ui, hidx_ui_raw]
                      have hu_lt : unit32.toNat < 2 * hL.cur_vars.toNat := by
                        have hlt_cv : ¬(h1.cur_vars <<< (1#64 : BitVec 64)).toNat ≤
                            vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := by
                          assumption
                        rw [htr_u, Nat.mod_eq_of_lt (by omega),
                          bv64_shl1_bv_toNat (by omega)] at hlt_cv
                        rw [hcvL_eq]; omega
                      have hu2_n : ((unit32.setWidth 64) <<< 1#64).toNat = 2 * unit32.toNat := by
                        rw [bv64_shl1_bv_toNat (by omega), hu32_n]
                      have hu2_idx : (unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4 =
                          2 * unit32.toNat := by
                        simp only [Nat.mod_eq_of_lt (by omega : unit32.toNat < 2 ^ 64),
                          Nat.shiftLeft_eq, Nat.pow_one]
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hu2_1_idx : ((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 / 4 =
                          2 * unit32.toNat + 1 := by
                        simp only [Nat.mod_eq_of_lt (by omega : unit32.toNat < 2 ^ 64),
                          Nat.shiftLeft_eq, Nat.pow_one]
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hwvL_lt1 : 2 * unit32.toNat < vsL.watch_vec.length := by
                        rw [hwvL_len]; omega
                      have hwvL_lt2 : 2 * unit32.toNat + 1 < vsL.watch_vec.length := by
                        rw [hwvL_len]; omega
                      have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat
                          hL.arena_len.toNat hL.wlen.toNat vsL.arena vsL.watch_vec
                          vsL.watch_stk := by
                        have hm := hwL.watches; unfold ModeWatchesInv at hm
                        simpa [hdmL] using hm
                      have hbd_u := hdwL.layout.bounds unit32.toNat hu_lt
                      have htr_bv_eq :
                          (BitVec.setWidth 64
                            (vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hidx_ui_raw]; exact hui_tr)) <<< 1).toNat *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                          (unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4 := by
                        rw [htr_u, hu2_idx, bv64_shl1_toNat (by omega), hu32_n,
                          show 4 % 2 ^ 64 = 4 from by decide, Nat.mod_eq_of_lt (by omega)]
                        omega
                      have htr_bv1_eq :
                          ((BitVec.setWidth 64
                            (vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hidx_ui_raw]; exact hui_tr)) <<< 1).toNat + 1) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                          ((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 / 4 := by
                        rw [htr_u, hu2_1_idx, bv64_shl1_toNat (by omega), hu32_n,
                          show 4 % 2 ^ 64 = 4 from by decide,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      have hne_end_raw :
                          (vsL.watch_vec[(BitVec.setWidth 64
                            (vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hidx_ui_raw]; exact hui_tr)) <<< 1).toNat *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [htr_bv_eq, hu2_idx]; exact hwvL_lt1)).setWidth 64 ≠
                          (vsL.watch_vec[(BitVec.setWidth 64
                            (vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hidx_ui_raw]; exact hui_tr)) <<< 1).toNat *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [htr_bv_eq, hu2_idx]; exact hwvL_lt1)).setWidth 64 +
                          (vsL.watch_vec[((BitVec.setWidth 64
                            (vsL.trail[ui.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [hidx_ui_raw]; exact hui_tr)) <<< 1).toNat + 1) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              rw [htr_bv1_eq, hu2_1_idx]; exact hwvL_lt2)).setWidth 64 :=
                        by assumption
                      have hne_end :
                          (vsL.watch_vec[(unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4]'(by
                            rw [hu2_idx]; exact hwvL_lt1)).setWidth 64 ≠
                          (vsL.watch_vec[(unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4]'(by
                            rw [hu2_idx]; exact hwvL_lt1)).setWidth 64 +
                          (vsL.watch_vec[((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 / 4]'(by
                            rw [hu2_1_idx]; exact hwvL_lt2)).setWidth 64 := by
                        simpa only [htr_bv_eq, htr_bv1_eq] using hne_end_raw
                      let offBv := (vsL.watch_vec[(unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4]'(
                        by rw [hu2_idx]; exact hwvL_lt1)).setWidth 64
                      let szBv := (vsL.watch_vec[((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 /
                        4]'(by rw [hu2_1_idx]; exact hwvL_lt2)).setWidth 64
                      have hoff_eq : offBv.toNat = watchOff vsL.watch_vec unit32.toNat := by
                        dsimp only [offBv]; unfold watchOff
                        simp only [hu2_idx, bv32_setWidth64_toNat,
                          List.getElem?_eq_getElem hwvL_lt1, Option.getD_some]
                      have hsz_bv_eq : szBv.toNat = watchSize vsL.watch_vec unit32.toNat := by
                        dsimp only [szBv]; unfold watchSize
                        simp only [hu2_1_idx, bv32_setWidth64_toNat,
                          List.getElem?_eq_getElem hwvL_lt2, Option.getD_some]
                      have hsz_u : watchSize vsL.watch_vec unit32.toNat > 0 := by
                        refine Nat.pos_of_ne_zero fun h0 => ?_
                        have : szBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsz_bv_eq, h0]; rfl)
                        dsimp only [szBv] at this
                        simp [this] at hne_end
                      have hu2_nat : ((unit32.setWidth 64) <<< 1).toNat = 2 * unit32.toNat := by
                        rw [bv64_shl1_toNat (by omega), hu32_n]
                      have hu_ast1 : ((unit32.setWidth 64 <<< 1) * 4#64).toNat / 4 =
                          2 * unit32.toNat := by
                        rw [dfu_idx_mul4 _ (by rw [hu2_nat]; omega), hu2_nat]
                      have hu_ast2 : (((unit32.setWidth 64 <<< 1) + 1#64) *
                          4#64).toNat / 4 = 2 * unit32.toNat + 1 := by
                        rw [dfu_idx_add_mul4 _ 1 (by rw [hu2_nat]; omega), hu2_nat]
                      let offBvZ :=
                        (vsL.watch_vec[((unit32.setWidth 64 <<< 1) * 4#64).toNat / 4]'(by
                          rw [hu_ast1]; exact hwvL_lt1)).setWidth 64
                      let szBvZ :=
                        (vsL.watch_vec[(((unit32.setWidth 64 <<< 1) + 1#64) *
                          4#64).toNat / 4]'(by rw [hu_ast2]; exact hwvL_lt2)).setWidth 64
                      have hoff_z_eq : offBvZ = offBv := by
                        dsimp only [offBvZ, offBv]
                        have hi : ((unit32.setWidth 64 <<< 1) * 4#64).toNat / 4 =
                            (unit32.toNat % 2 ^ 64) <<< 1 * 4 % 2 ^ 64 / 4 := by
                          rw [hu_ast1, hu2_idx]
                        simp only [hi]
                      have hsz_z_eq : szBvZ = szBv := by
                        dsimp only [szBvZ, szBv]
                        have hi : (((unit32.setWidth 64 <<< 1) + 1#64) * 4#64).toNat / 4 =
                            ((unit32.toNat % 2 ^ 64) <<< 1 + 1) * 4 % 2 ^ 64 / 4 := by
                          rw [hu_ast2, hu2_1_idx]
                        simp only [hi]
                      have hoff_z_toNat : offBvZ.toNat = watchOff vsL.watch_vec unit32.toNat := by
                        rw [hoff_z_eq, hoff_eq]
                      have hend_z_add : (offBvZ + szBvZ).toNat =
                          offBvZ.toNat + watchSize vsL.watch_vec unit32.toNat := by
                        rw [hoff_z_eq, hsz_z_eq, BitVec.toNat_add, hoff_eq, hsz_bv_eq]
                        exact Nat.mod_eq_of_lt (by omega)
                      have hend_z_le : (offBvZ + szBvZ).toNat ≤ hL.wlen.toNat := by
                        rw [hend_z_add, hoff_z_toNat]; exact hbd_u
                      refine wp_join_group (ts := [i64, i64])
                        (fun (pE, qE, ()) mC =>
                          ∃ (hC : FullHdr) (vsC : ArrVals),
                            pE.toNat = watchOff vsL.watch_vec unit32.toNat +
                              watchSize vsL.watch_vec unit32.toNat ∧
                            watchOff vsL.watch_vec unit32.toNat ≤ qE.toNat ∧
                            qE.toNat ≤ pE.toNat ∧
                            DenseFlushFrame h hC vs vsC ∧ DenseHdrBounds hC ∧
                            ArrLensOk hC denseUnitArrs vsC ∧
                            CoreWitnessInv F0 F_cur hC
                              { vsC with watch_stk := vsL.watch_stk } ∧
                            ArenaVarsNodup hC.arena_len.toNat vsC.arena ∧
                            hC.trail_end = h1.trail_end ∧ hC.cur_level = 0#64 ∧
                            hC.wlen = h1.wlen ∧ hC.dense_mode ≠ 0#64 ∧
                            vsC.trail = vsL.trail ∧ vsC.watch_vec = vsL.watch_vec ∧
                            BinOnlyWatchSliceOk F_cur hC.cur_vars.toNat vsC.watch_stk
                              unit32.toNat (watchOff vsL.watch_vec unit32.toNat)
                              (qE.toNat - watchOff vsL.watch_vec unit32.toNat) ∧
                            (∀ i, (i < watchOff vsL.watch_vec unit32.toNat ∨
                                pE.toNat ≤ i) → vsC.watch_stk[i]? = vsL.watch_stk[i]?) ∧
                            arenaClauseRefs vsC.arena hC.arena_len.toNat =
                              arenaClauseRefs vsL.arena hL.arena_len.toNat ∧
                            (Eq (hC.At hp) ⋆ array (t := i32) h.trail vsC.trail ⋆
                              array (t := i32) h.watch_vec vsC.watch_vec ⋆
                              array (t := i32) h.watch_stk vsC.watch_stk ⋆
                              array (t := i32) h.arena vsC.arena ⋆
                              array (t := i32) h.flags vsC.flags ⋆
                              array (t := i8) h.values vsC.values ⋆ ArrSet h DfuRest vsC ⋆
                              R) mC)
                        ?_ ?_
                      · rintro _ ⟨pE, qE, ⟨⟩⟩ mC ⟨hC, vsC, hpE, hq_ge, hqp, hfrC, hbC,
                          hlenC, hwC, hndC, hteC, hl0C, hwlC, hdmC, htrC, hwvC, hbinC,
                          houtC, hrefsC, hmC⟩
                        rw [Blocks.get_here]; dsimp only
                        have hend_z_toNat : (offBvZ + szBvZ).toNat = pE.toNat := by
                          rw [hoff_z_eq, hsz_z_eq, BitVec.toNat_add, hoff_eq, hsz_bv_eq,
                            Nat.mod_eq_of_lt (by omega), hpE]
                        have hend_z_eq : pE = offBvZ + szBvZ :=
                          BitVec.eq_of_toNat_eq hend_z_toNat.symm
                        refine wp_join_group (ts := []) (fun _ mN =>
                          ∃ (hN : FullHdr) (vsN : ArrVals),
                            Inv (ui + 1#64, hN, vsN) mN) ?_ ?_
                        · rintro _ ⟨⟩ mN ⟨hN, vsN, hinvN⟩
                          rw [Blocks.get_here]
                          exact hLoop (ui + 1#64, hN, vsN) mN
                            (by simp only [hui1_eq]; omega) hinvN
                        · intro Jnext hNext
                          exact dfu_post_compact_wp Γ Q X hp h h1 hL hC F0 F_cur vs vsL vsC R
                            unit32 offBvZ pE qE (offBvZ + szBvZ) Jnext mC hfrL hfrC hbC hlenC
                            hwC hndC hteC hl0C hwlC hwlL hdmC htrC vs1'.trail htrL hwvC hrefsC
                            hdwL hbd_u hsz_u hu_lt hoff_z_toNat hpE hend_z_toNat hend_z_eq hq_ge
                            hqp hbinC houtC hmC fun hN vsN mN hfrN hbN hlenN hwN hndN hteN hl0N
                              hwlN hdmN htrN hmN =>
                            hNext () mN ⟨hN, vsN, by simp only [hui1_eq]; omega, hfrN, hbN,
                              hlenN, hwN, hndN, hteN, hl0N, hwlN, hdmN, htrN,
                              dfuOuter_of_mem hmN⟩
                      · intro Jcompact hCompact
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact dfu_compact_wp Γ hDec Q X hp h1.cur_vars h hL F0 F_cur vs vsL R
                              unit32 offBvZ (offBvZ + szBvZ) Jcompact ml hfrL hcvL_eq hbL hlenL
                              hwL hndL hl0L hdmL hu_lt hoff_z_toNat hend_z_add hend_z_le
                              (dfuOuter_to_mem hmL)
                              (fun q hC vsC mC hq_ge hqp hfrC hbC hlenC hwC hndC hteC
                                  hl0C hwlC htrC hwvC hbinC houtC hrefsC hmC =>
                                hCompact _ mC ⟨hC, vsC, by
                                  rw [hend_z_add, hoff_z_toNat],
                                  by simpa [hoff_z_toNat] using hq_ge,
                                  hqp, hfrC, hbC, hlenC, hwC, hndC, hteC.trans hteL, hl0C,
                                  hwlC.trans hwlL,
                                  by rw [hfrC.dense_mode.trans hfrL.dense_mode.symm]; exact hdmL,
                                  htrC, hwvC, by simpa [hoff_z_toNat] using hbinC,
                                  by simpa [hoff_z_toNat] using houtC, hrefsC, hmC⟩)
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact dfu_exit hfrL hbL hlenL hwL hndL hl0L (dfuOuter_to_mem hmL) hQ
          · ftactic =>
              exact hQ false h1 vs1' m1 hfr01 hb1 hlen1' hw1' hnd1 hl01
                (fun _ => (hnok1 (by assumption)).1) hm1'

end LeanQbe.T.Examples.Kissat.Proofs.Dense
