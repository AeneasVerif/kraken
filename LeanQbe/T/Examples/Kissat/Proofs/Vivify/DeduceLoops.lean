/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DeduceTheory
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_recompute_and_promote
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_binary
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Loop & Branch WP Building Blocks for `kissat_vivify_deduce` (`Proofs.Vivify.DeduceLoops`)

Exact sub-expression abbreviations of `Src.Vivify.kissat_vivify_deduce_body` and their FrameCalc
WP lemmas over the explicit `13`-array deduce footprint `DedMem`:
- `dedPushExpr` / `ded_push_wp` (queue push of a positive-level unmarked variable),
- `dedClearExpr` / `ded_clear_wp` (mark / literal-mark clearing loops and return).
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

/-! ## 1. Expression Abbreviations & Deduce Memory Footprint -/

/-- Local `let`-operation shorthand matching the `kissat_c0!` elaboration. -/
public noncomputable abbrev dfv {as bs : List Ty} (c : OpCode as bs) (args : Tup (Arg Val) as)
    {ret : List Ty} (k : Tup Val bs → Expr Val Cont ret) : Expr Val Cont ret :=
  Expr.let_ ⟨c, args⟩ k

/-- Header after the `ant_sz` / `res_sz` scratch writes of `kissat_vivify_deduce`. -/
public noncomputable abbrev dedHdr (h : FullHdr) (a r : BitVec 64) : FullHdr :=
  (h.set_ant_sz a).set_res_sz r

public theorem dedHdr_cfg (h : FullHdr) (a r : BitVec 64) : h.CfgEq (dedHdr h a r) := by
  cases h; rfl

private theorem dedHdr_set_ant (h : FullHdr) (a r a' : BitVec 64) :
    (dedHdr h a r).set_ant_sz a' = dedHdr h a' r := by cases h; rfl

private theorem dedHdr_set_res (h : FullHdr) (a r r' : BitVec 64) :
    (dedHdr h a r).set_res_sz r' = dedHdr h a r' := by cases h; rfl

/-- Explicit `13`-array deduce footprint (array pointers from the entry header `h`). -/
public abbrev DedMem (hp : BitVec 64) (h : FullHdr) (a r : BitVec 64) (vs : ArrVals)
    (ar mclr ws1 ws2 : List (BitVec 32)) (mrk lm : List (BitVec 8)) : Mem 64 → Prop :=
  Eq ((dedHdr h a r).At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.mark mrk ⋆
  array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
  array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
  array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
  array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr ⋆
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.work_stk1 ws1 ⋆
  array (t := i32) h.work_stk2 ws2

/-- Queue push of variable `ov` when `ov < cur_vars`, `level[ov] > 0`, `mark[ov] = 0`, and
`qlen < cur_vars`. -/
@[expose] public noncomputable def dedPushExpr (pVars pMark pLevel pWs1 : Val i64)
    (ov : Val i32) (qlen : Val i64) (J : Cont [i64]) : Expr Val Cont [i32] :=
  dfv (OpCode.zext 32 64) (Arg.var ov, ()) fun p =>
  dfv (OpCode.cmp .ult i64 .bool (by decide)) (Arg.var p.fst, Arg.var pVars, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (dfv (OpCode.zext 32 64) (Arg.var ov, ()) fun p =>
     dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
     dfv (OpCode.add i64) (Arg.var pLevel, Arg.var p.fst, ()) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     dfv (OpCode.cmp .ugt i32 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (dfv (OpCode.zext 32 64) (Arg.var ov, ()) fun p =>
        dfv (OpCode.add i64) (Arg.var pMark, Arg.var p.fst, ()) fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld =>
        dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
        dfv (OpCode.zext 8 32) (Arg.var ld, ()) fun p1 =>
        dfv (OpCode.zext 8 32) (Arg.var p0.fst, ()) fun p2 =>
        dfv (OpCode.cmp .eq i32 .bool (by decide))
          (Arg.var p1.fst, Arg.var p2.fst, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (dfv (OpCode.cmp .ult i64 .bool (by decide))
             (Arg.var qlen, Arg.var pVars, ()) fun p =>
           Expr.jnz (Arg.var p.fst)
             (dfv (OpCode.zext 32 64) (Arg.var ov, ()) fun p =>
              dfv (OpCode.add i64) (Arg.var pMark, Arg.var p.fst, ()) fun p =>
              dfv (OpCode.trunc 32 8) (Arg.imm 1, ()) fun pm =>
              Expr.store (Arg.var pm.fst) (Arg.var p.fst)
                (dfv (OpCode.mul i64) (Arg.var qlen, Arg.imm 4, ()) fun p =>
                 dfv (OpCode.add i64) (Arg.var pWs1, Arg.var p.fst, ()) fun p =>
                 Expr.store (Arg.var ov) (Arg.var p.fst)
                   (dfv (OpCode.add i64) (Arg.var qlen, Arg.imm 1, ()) fun p =>
                    Expr.jump J (Arg.var p.fst, ()))))
             (Expr.jump J (Arg.var qlen, ())))
          (Expr.jump J (Arg.var qlen, ())))
       (Expr.jump J (Arg.var qlen, ())))
    (Expr.jump J (Arg.var qlen, ()))

/-! ## 2. `ded_push_wp` -/

public theorem ded_push_wp (Γ : Env) {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {a r : BitVec 64} {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)}
    {R : Mem 64 → Prop} {qlen : Val i64} {ov : Val i32} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {J : Cont [i64]}
    (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (hlvl_len : vs.level.length = h.max_vars.toNat)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat)
    (hov_lt : ov.toNat < h.cur_vars.toNat)
    (hov_trl : 0 < (vs.level[ov.toNat]?.getD 0#32).toNat →
      ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 = ov.toNat)
    (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJ : ∀ (qlen' : Val i64) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      qlen.toNat ≤ qlen'.toNat → qlen'.toNat ≤ h.cur_vars.toNat →
      (∀ j < qlen.toNat, ws1'[j]? = ws1[j]?) →
      VivQueueOk h vs mrk' ws1' qlen'.toNat →
      ((vs.level[ov.toNat]?.getD 0#32).toNat = 0 ∨
        ov.toNat ∈ (ws1'.take qlen'.toNat).map BitVec.toNat) →
      (DedMem hp h a r vs ar mclr ws1' ws2 mrk' lm ⋆ R) m' →
      J (qlen', ()) m') :
    wp Γ Q X (dedPushExpr h.cur_vars h.mark h.level h.work_stk1 ov qlen J) m := by
  have hcv_le := hq.cv_le
  unfold dimacsBound at hmx
  have hov_lvl : ov.toNat < vs.level.length := by rw [hlvl_len]; omega
  have hov_mrk : ov.toNat < mrk.length := by rw [hq.mrk_len]; omega
  have hql_le := hq.qlen_le
  simp only [DedMem, sep_assoc] at hm
  dsimp only [dedPushExpr, dfv]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlvl_pos : 0 < (vs.level[ov.toNat]?.getD 0#32).toNat := by
          have h1 : (0 : BitVec 32).toNat < vs.level[ov.toNat].toNat := by assumption
          rw [List.getElem?_eq_getElem hov_lvl, Option.getD_some]; simpa using h1
        have hm0 : mrk[ov.toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 mrk[ov.toNat] = BitVec.ofNat 32 0 := by assumption
          rw [List.getElem?_eq_getElem hov_mrk, Option.getD_some]
          exact (ded_bv8_zext32_eq0_iff _).mp h1
        have hql_lt : qlen.toNat < h.cur_vars.toNat := by assumption
        have hql_ws1 : qlen.toNat < ws1.length := by have := hq.ws1_len; omega
        obtain ⟨_, hq_next, hpre_next, _⟩ :=
          ded_push_queue_step hq hcv_le hov_lt hlvl_pos hm0 (hov_trl hlvl_pos)
        have hql1 : (qlen + 1#64).toNat = qlen.toNat + 1 := by
          rw [BitVec.toNat_add]; simp; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJ (qlen + 1#64) (mrk.set ov.toNat 1#8) (ws1.set qlen.toNat ov) _
              (by omega) (by omega) hpre_next (by rw [hql1]; exact hq_next) (Or.inr ?_) ?_
            · rw [hql1]
              exact (ded_mem_map_take_iff (by simp; omega)).mpr
                ⟨qlen.toNat, by omega, by rw [List.getElem?_set_self hql_ws1]; rfl⟩
            · simp only [sep_assoc]
              framecalc
    · ftactic =>
        have hm0 : mrk[ov.toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 mrk[ov.toNat] = BitVec.ofNat 32 0 := by assumption
          rw [List.getElem?_eq_getElem hov_mrk, Option.getD_some]
          exact (ded_bv8_zext32_eq0_iff _).mp h1
        have hql_lt := ded_push_queue_lt hq hcv_le hov_lt hm0
        have hc : ¬qlen.toNat < h.cur_vars.toNat := by assumption
        exact absurd hql_lt hc
    · ftactic =>
        have hm1 : mrk[ov.toNat]?.getD 0#8 = 1#8 := by
          have h1 : ¬BitVec.setWidth 32 mrk[ov.toNat] = BitVec.ofNat 32 0 := by assumption
          rcases hq.mrk_dom ov.toNat hov_lt with h0 | h1'
          · rw [List.getElem?_eq_getElem hov_mrk, Option.getD_some] at h0
            exact absurd ((ded_bv8_zext32_eq0_iff _).mpr h0) h1
          · exact h1'
        exact hJ qlen mrk ws1 m (Nat.le_refl _) hql_le (fun _ _ => rfl) hq
          (Or.inr ((hq.mrk_iff ov.toNat hov_lt).mp hm1))
          (by simpa only [DedMem, sep_assoc] using hm)
    · ftactic =>
        have hlvl0 : (vs.level[ov.toNat]?.getD 0#32).toNat = 0 := by
          have h1 : ¬(0 : BitVec 32).toNat < vs.level[ov.toNat].toNat := by assumption
          rw [List.getElem?_eq_getElem hov_lvl, Option.getD_some]; simp at h1; omega
        exact hJ qlen mrk ws1 m (Nat.le_refl _) hql_le (fun _ _ => rfl) hq (Or.inl hlvl0)
          (by simpa only [DedMem, sep_assoc] using hm)

/-! ## 3. `ded_clear_wp` (mark / literal-mark clearing and return) -/

private structure DedClrSt where
  qi : BitVec 64
  mrk : List (BitVec 8)

private structure DedLmSt where
  mi : BitVec 32
  lm : List (BitVec 8)

/-- Final clearing loops of `kissat_vivify_deduce`: `mark[ws1[qi]] = 0` for `qi < qlen`,
`lit_mark[tmp[mk]] = 0` for `mk < sz`, then return `olen` (or `-1` with `ant_sz = -1` on `taut`). -/
@[expose] public noncomputable def dedClearExpr (hp pMark pLitMark pTmp pWs1 : Val i64)
    (sz : Val i32) (qlen : Val i64) (olen : Val i32) (taut : Val .bool) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p19 =>
    dfv (OpCode.cmp .ult i64 .bool (by decide)) (Arg.var p19.fst, Arg.var qlen, ()) fun p =>
    Expr.jnz (Arg.var p.fst)
      (dfv (OpCode.mul i64) (Arg.var p19.fst, Arg.imm 4, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var pWs1, Arg.var p.fst, ()) fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       dfv (OpCode.zext 32 64) (Arg.var ld, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var pMark, Arg.var p.fst, ()) fun p =>
       dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
       Expr.store (Arg.var p0.fst) (Arg.var p.fst)
         (dfv (OpCode.add i64) (Arg.var p19.fst, Arg.imm 1, ()) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())))
      (Expr.group (sig := [[i32]]) (fun Js2 => Blocks.cons (fun p21 =>
        dfv (OpCode.cmp .ult i32 .bool (by decide)) (Arg.var p21.fst, Arg.var sz, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (dfv (OpCode.zext 32 64) (Arg.var p21.fst, ()) fun p =>
           dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
           dfv (OpCode.add i64) (Arg.var pTmp, Arg.var p.fst, ()) fun p =>
           Expr.load i32 (Arg.var p.fst) fun ld =>
           dfv (OpCode.zext 32 64) (Arg.var ld, ()) fun p =>
           dfv (OpCode.add i64) (Arg.var pLitMark, Arg.var p.fst, ()) fun p =>
           dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
           Expr.store (Arg.var p0.fst) (Arg.var p.fst)
             (dfv (OpCode.add i32) (Arg.var p21.fst, Arg.imm 1, ()) fun p =>
              Expr.jump Js2.fst (Arg.var p.fst, ())))
          (Expr.jnz (Arg.var taut)
            (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
             Expr.store (Arg.imm (t := i64) 18446744073709551615) (Arg.var p.fst)
               (Expr.ret (Arg.imm 4294967295, ())))
            (Expr.ret (Arg.var olen, ())))) Blocks.nil)
        fun Js2 => Expr.jump Js2.fst (Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem ded_clear_wp (Γ : Env) {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {a r : BitVec 64} {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)}
    {R : Mem 64 → Prop} {sz : Val i32} {qlen : Val i64} {olen : Val i32} {taut : Val .bool}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (htmp_len : vs.tmp_lits.length = h.max_vars.toNat)
    (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (htmp_lt : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hq : VivQueueOk h vs mrk ws1 qlen.toNat)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hQ : ∀ (ret : Val i32) (mrk' lm' : List (BitVec 8)) (a' : BitVec 64) (m' : Mem 64),
      mrk'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
      VivMrkZero h.max_vars.toNat mrk' → VivLitMarksClear h.max_vars.toNat lm' →
      (taut = true → ret = 0xFFFFFFFF#32 ∧ a' = 0xFFFFFFFFFFFFFFFF#64) →
      (taut = false → ret = olen ∧ a' = a) →
      (DedMem hp h a' r vs ar mclr ws1 ws2 mrk' lm' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (dedClearExpr hp h.mark h.lit_mark h.tmp_lits h.work_stk1 sz qlen olen taut) m := by
  have hcv_le := hq.cv_le
  unfold dimacsBound at hmx
  simp only [DedMem, sep_assoc] at hm
  dsimp only [dedClearExpr, dfv]
  have hmrk_len := hq.mrk_len
  have hws1_len := hq.ws1_len
  have hql_le := hq.qlen_le
  refine wp_while_state1 (t := i64) (α := DedClrSt)
    (fun st => st.qi)
    (fun st => qlen.toNat - st.qi.toNat)
    (fun st mc => st.qi.toNat ≤ qlen.toNat ∧ st.mrk.length = h.max_vars.toNat ∧
      (∀ v < h.max_vars.toNat, st.mrk[v]?.getD 0#8 = 0#8 ∨
        ∃ k, st.qi.toNat ≤ k ∧ k < qlen.toNat ∧ (ws1[k]?.getD 0#32).toNat = v) ∧
      (Eq (((h.set_ant_sz a).set_res_sz r).toBytes.At hp) ⋆ array (t := i32) h.arena ar ⋆
        array (t := i8) h.mark st.mrk ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
        array (t := i32) h.trail_pos vs.trail_pos ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.work_stk2 ws2 ⋆ R) mc)
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ ⟨0#64, mrk⟩ m ⟨Nat.zero_le _, hmrk_len,
          fun v hv => by
            rcases ded_clear_mrk_init hq v hv with h0 | ⟨k, hk0, hk1, hk2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨k, by simp, hk1, hk2⟩, by simpa only [sep_assoc] using hm⟩
  · intro J st mc ⟨hqi_le, hmc_len, hinv, hmc⟩ hih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqi_lt : st.qi.toNat < qlen.toNat := by assumption
          have hqi_ws1 : st.qi.toNat < ws1.length := by omega
          have hqi1 : (st.qi + 1#64).toNat = st.qi.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          obtain ⟨hv_mrk, hinv_next⟩ :=
            ded_clear_mrk_step hmc_len hq.lt hcv_le hqi_lt hinv
          have hidx_mrk : (ws1[st.qi.toNat]'hqi_ws1).toNat < st.mrk.length := by
            rwa [List.getElem?_eq_getElem hqi_ws1, Option.getD_some] at hv_mrk
          have hidx_mrk64 :
              (BitVec.setWidth 64 (ws1[st.qi.toNat]'hqi_ws1)).toNat < st.mrk.length := by
            rw [ded_bv32_setWidth64_toNat]; exact hidx_mrk
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hih ⟨st.qi + 1#64, st.mrk.set (ws1[st.qi.toNat]'hqi_ws1).toNat 0#8⟩ _
                (by dsimp only; omega) ⟨by dsimp only; omega, by simp [hmc_len], fun u hu => ?_, ?_⟩
              · have h1 := hinv_next u hu
                rwa [List.getElem?_eq_getElem hqi_ws1, Option.getD_some, ← hqi1] at h1
              · simp only [ded_bv32_setWidth64_toNat] at *
                framecalc
      · ftactic =>
          have hqi_eq : st.qi.toNat = qlen.toNat := by
            have : ¬st.qi.toNat < qlen.toNat := by assumption
            omega
          have hmc_clr : ∀ v < h.max_vars.toNat, st.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
            rcases hinv v hv with h0 | ⟨k, hk1, hk2, _⟩
            · exact h0
            · omega
          refine wp_while_state1 (t := i32) (α := DedLmSt)
            (fun ls => ls.mi)
            (fun ls => sz.toNat - ls.mi.toNat)
            (fun ls ml => ls.mi.toNat ≤ sz.toNat ∧ ls.lm.length = 2 * h.max_vars.toNat ∧
              (∀ l < 2 * h.max_vars.toNat, ls.lm[l]?.getD 0#8 ≠ 0#8 →
                ∃ t, ls.mi.toNat ≤ t ∧ t < sz.toNat ∧ (vs.tmp_lits[t]?.getD 0#32).toNat = l) ∧
              (Eq (((h.set_ant_sz a).set_res_sz r).toBytes.At hp) ⋆ array (t := i32) h.arena ar ⋆
                array (t := i8) h.mark st.mrk ⋆ array (t := i8) h.lit_mark ls.lm ⋆
                array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.level vs.level ⋆
                array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.trail vs.trail ⋆
                array (t := i32) h.trail_pos vs.trail_pos ⋆
                array (t := i32) h.frame_trail vs.frame_trail ⋆
                array (t := i32) h.min_clr mclr ⋆
                array (t := i8) h.values vs.values ⋆ array (t := i32) h.work_stk1 ws1 ⋆
                array (t := i32) h.work_stk2 ws2 ⋆ R) ml)
            ?_ ?_
          · intro J2 hJ2
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJ2 ⟨0#32, lm⟩ mc ⟨Nat.zero_le _, hlm_len, fun l hl hnz => by
                  obtain ⟨t, ht, hteq⟩ := hlm_dom l hl hnz
                  exact ⟨t, by simp, ht, hteq⟩, hmc⟩
          · intro J2 ls ml ⟨hmi_le, hlmc_len, hlm_inv, hml⟩ hih2
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hmi_lt : ls.mi.toNat < sz.toNat := by assumption
                  have hmi1 : (ls.mi + 1#32).toNat = ls.mi.toNat + 1 := by
                    rw [BitVec.toNat_add]; simp; omega
                  have hmi_tmp : ls.mi.toNat < vs.tmp_lits.length := by omega
                  have hlt_mi := htmp_lt ls.mi.toNat hmi_lt
                  rw [List.getElem?_eq_getElem hmi_tmp, Option.getD_some] at hlt_mi
                  let lt2 := vs.tmp_lits[ls.mi.toNat]'hmi_tmp
                  have hlt2_lm : lt2.toNat < ls.lm.length := by
                    rw [hlmc_len]; dsimp only [lt2]; omega
                  have hlt2_lm64 : (BitVec.setWidth 64 lt2).toNat < ls.lm.length := by
                    rw [ded_bv32_setWidth64_toNat]; exact hlt2_lm
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hih2 ⟨ls.mi + 1#32, ls.lm.set lt2.toNat 0#8⟩ _
                        (by dsimp only; omega)
                        ⟨by dsimp only; omega, by simp [hlmc_len], fun q hq hnz => ?_, ?_⟩
                      · by_cases hql : q = lt2.toNat
                        · subst hql
                          simp only [List.getElem?_set_self hlt2_lm, Option.getD_some] at hnz
                          exact absurd trivial hnz
                        · rw [List.getElem?_set_ne (Ne.symm hql)] at hnz
                          obtain ⟨t, ht1, ht2, hteq⟩ := hlm_inv q hq hnz
                          have hne_t : t ≠ ls.mi.toNat := fun he => by
                            subst he
                            rw [List.getElem?_eq_getElem hmi_tmp, Option.getD_some] at hteq
                            exact hql hteq.symm
                          exact ⟨t, by dsimp only; omega, ht2, hteq⟩
                      · simp only [ded_bv32_setWidth64_toNat] at *
                        framecalc
              · ftactic =>
                  have hmi_eq : ls.mi.toNat = sz.toNat := by
                    have : ¬ls.mi.toNat < sz.toNat := by assumption
                    omega
                  have hlm_clr : ∀ l < 2 * h.max_vars.toNat, ls.lm[l]?.getD 0#8 = 0#8 :=
                    fun l hl => Classical.byContradiction fun hnz => by
                      obtain ⟨t, ht1, ht2, _⟩ := hlm_inv l hl hnz; omega
                  have htaut : taut = true := by assumption
                  have hset : ∀ x : BitVec 64,
                      ((h.set_ant_sz a).set_res_sz r).set_ant_sz x =
                        (h.set_ant_sz x).set_res_sz r := fun x => by cases h; rfl
                  simp only [hset] at *
                  refine hQ 0xFFFFFFFF#32 st.mrk ls.lm 0xFFFFFFFFFFFFFFFF#64 _ hmc_len hlmc_len
                    hmc_clr hlm_clr (fun _ => ⟨rfl, rfl⟩) (fun hf => by simp [htaut] at hf) ?_
                  simp only [sep_assoc]
                  framecalc
              · ftactic =>
                  have hmi_eq : ls.mi.toNat = sz.toNat := by
                    have : ¬ls.mi.toNat < sz.toNat := by assumption
                    omega
                  have hlm_clr : ∀ l < 2 * h.max_vars.toNat, ls.lm[l]?.getD 0#8 = 0#8 :=
                    fun l hl => Classical.byContradiction fun hnz => by
                      obtain ⟨t, ht1, ht2, _⟩ := hlm_inv l hl hnz; omega
                  have htaut : taut = false := by assumption
                  refine hQ olen st.mrk ls.lm a ml hmc_len hlmc_len hmc_clr hlm_clr
                    (fun ht => by simp [htaut] at ht) (fun _ => ⟨rfl, rfl⟩) ?_
                  simp only [sep_assoc]
                  framecalc

/-! ## 4. `ded_bin_push_wp` (queue push of the variable of a binary-conflict literal) -/

/-- Queue push of `lit >> 1` when `level > 0`, `mark = 0`, and the queue has room. -/
@[expose] public noncomputable def dedBinPushExpr
    (pVars pMark pLevel pWs1 : Val i64) (lit : Val i32)
    (qArg : Arg Val i64) (J : Cont [i64]) : Expr Val Cont [i32] :=
  dfv (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, ()) fun p =>
  dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pLevel, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  dfv (OpCode.cmp .ugt i32 .bool (by decide)) (Arg.var ld, Arg.imm 0, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (dfv (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, ()) fun p =>
     dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
     dfv (OpCode.add i64) (Arg.var pMark, Arg.var p.fst, ()) fun p =>
     Expr.load i8 (Arg.var p.fst) fun ld =>
     dfv (OpCode.trunc 32 8) (Arg.imm 0, ()) fun p0 =>
     dfv (OpCode.zext 8 32) (Arg.var ld, ()) fun p1 =>
     dfv (OpCode.zext 8 32) (Arg.var p0.fst, ()) fun p2 =>
     dfv (OpCode.cmp .eq i32 .bool (by decide)) (Arg.var p1.fst, Arg.var p2.fst, ()) fun p =>
     Expr.jnz (Arg.var p.fst)
       (dfv (OpCode.cmp .ult i64 .bool (by decide)) (qArg, Arg.var pVars, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (dfv (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, ()) fun p =>
           dfv (OpCode.zext 32 64) (Arg.var p.fst, ()) fun p =>
           dfv (OpCode.add i64) (Arg.var pMark, Arg.var p.fst, ()) fun p =>
           dfv (OpCode.trunc 32 8) (Arg.imm 1, ()) fun p1 =>
           Expr.store (Arg.var p1.fst) (Arg.var p.fst)
             (dfv (OpCode.mul i64) (qArg, Arg.imm 4, ()) fun p =>
              dfv (OpCode.add i64) (Arg.var pWs1, Arg.var p.fst, ()) fun p =>
              dfv (OpCode.lshr i32) (Arg.var lit, Arg.imm 1, ()) fun p2 =>
              Expr.store (Arg.var p2.fst) (Arg.var p.fst)
                (dfv (OpCode.add i64) (qArg, Arg.imm 1, ()) fun p =>
                 Expr.jump J (Arg.var p.fst, ()))))
          (Expr.jump J (qArg, ())))
       (Expr.jump J (qArg, ())))
    (Expr.jump J (qArg, ()))

private theorem ded_bin_push_wp (Γ : Env) {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {a r : BitVec 64} {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)}
    {R : Mem 64 → Prop} {qArg : Arg Val i64} {lit : Val i32} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {J : Cont [i64]}
    (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (hlvl_len : vs.level.length = h.max_vars.toNat)
    (hq : VivQueueOk h vs mrk ws1 qArg.val.toNat)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_trl : 0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
      ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 = lit.toNat / 2)
    (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m)
    (hJ : ∀ (qlen' : Val i64) (mrk' : List (BitVec 8)) (ws1' : List (BitVec 32)) (m' : Mem 64),
      qArg.val.toNat ≤ qlen'.toNat → qlen'.toNat ≤ h.cur_vars.toNat →
      (∀ j < qArg.val.toNat, ws1'[j]? = ws1[j]?) →
      VivQueueOk h vs mrk' ws1' qlen'.toNat →
      ((vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∨
        lit.toNat / 2 ∈ (ws1'.take qlen'.toNat).map BitVec.toNat) →
      (DedMem hp h a r vs ar mclr ws1' ws2 mrk' lm ⋆ R) m' →
      J (qlen', ()) m') :
    wp Γ Q X (dedBinPushExpr h.cur_vars h.mark h.level h.work_stk1 lit qArg J) m := by
  have hcv_le := hq.cv_le
  unfold dimacsBound at hmx
  have hv_nat : (lit >>> 1#32).toNat = lit.toNat / 2 := ded_bv32_lshr1_toNat _
  have hv_cv : (lit >>> 1#32).toNat < h.cur_vars.toNat := by rw [hv_nat]; omega
  have hv_lvl : (lit >>> 1#32).toNat < vs.level.length := by rw [hlvl_len]; omega
  have hv_mrk : (lit >>> 1#32).toNat < mrk.length := by rw [hq.mrk_len]; omega
  have hql_le := hq.qlen_le
  simp only [sep_assoc] at hm
  dsimp only [dedBinPushExpr, dfv]
  have hlv_lt : lit.toNat / 2 < vs.level.length := by rw [← hv_nat]; exact hv_lvl
  have hmk_lt : lit.toNat / 2 < mrk.length := by rw [← hv_nat]; exact hv_mrk
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlp : 0 < (vs.level[(lit >>> 1#32).toNat]?.getD 0#32).toNat := by
          have h1 : (0 : BitVec 32).toNat < vs.level[lit.toNat / 2].toNat := by assumption
          rw [hv_nat, List.getElem?_eq_getElem hlv_lt, Option.getD_some]; simpa using h1
        have hm0 : mrk[(lit >>> 1#32).toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 mrk[lit.toNat / 2] = BitVec.ofNat 32 0 := by assumption
          rw [hv_nat, List.getElem?_eq_getElem hmk_lt, Option.getD_some]
          exact (ded_bv8_zext32_eq0_iff _).mp h1
        have hql_lt : qArg.val.toNat < h.cur_vars.toNat := by assumption
        have hql_ws1 : qArg.val.toNat < ws1.length := by have := hq.ws1_len; omega
        obtain ⟨_, hq_next, hpre_next, _⟩ := ded_push_queue_step hq hcv_le hv_cv hlp hm0
          (by simpa only [hv_nat] using hlit_trl (hv_nat ▸ hlp))
        have hql1 : (qArg.val + 1#64).toNat = qArg.val.toNat + 1 := by
          rw [BitVec.toNat_add]; simp; omega
        rw [hv_nat] at hq_next
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJ (qArg.val + 1#64) (mrk.set (lit.toNat / 2) 1#8)
              (ws1.set qArg.val.toNat (lit >>> 1#32)) _
              (by omega) (by omega) hpre_next (by rw [hql1]; exact hq_next) (Or.inr ?_) ?_
            · rw [hql1]
              exact (ded_mem_map_take_iff (by simp; omega)).mpr
                ⟨qArg.val.toNat, by omega, by
                  rw [List.getElem?_set_self hql_ws1, Option.getD_some, hv_nat]⟩
            · simp only [sep_assoc]
              framecalc
    · ftactic =>
        have hm0 : mrk[(lit >>> 1#32).toNat]?.getD 0#8 = 0#8 := by
          have h1 : BitVec.setWidth 32 mrk[lit.toNat / 2] = BitVec.ofNat 32 0 := by assumption
          rw [hv_nat, List.getElem?_eq_getElem hmk_lt, Option.getD_some]
          exact (ded_bv8_zext32_eq0_iff _).mp h1
        have hql_lt := ded_push_queue_lt hq hcv_le hv_cv hm0
        have hc : ¬qArg.val.toNat < h.cur_vars.toNat := by assumption
        exact absurd hql_lt hc
    · ftactic =>
        have hm1 : mrk[(lit >>> 1#32).toNat]?.getD 0#8 = 1#8 := by
          have h1 : ¬BitVec.setWidth 32 mrk[lit.toNat / 2] = BitVec.ofNat 32 0 := by assumption
          rcases hq.mrk_dom _ hv_cv with h0 | h1'
          · rw [hv_nat, List.getElem?_eq_getElem hmk_lt, Option.getD_some] at h0
            exact absurd ((ded_bv8_zext32_eq0_iff _).mpr h0) h1
          · exact h1'
        have hmem := (hq.mrk_iff _ hv_cv).mp hm1
        rw [hv_nat] at hmem
        exact hJ qArg.val mrk ws1 m (Nat.le_refl _) hql_le (fun _ _ => rfl) hq (Or.inr hmem)
          (by simpa only [sep_assoc] using hm)
    · ftactic =>
        have hlvl0 : (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 := by
          have h1 : ¬(0 : BitVec 32).toNat < vs.level[lit.toNat / 2].toNat := by assumption
          rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; simp at h1; omega
        exact hJ qArg.val mrk ws1 m (Nat.le_refl _) hql_le (fun _ _ => rfl) hq (Or.inl hlvl0)
          (by simpa only [sep_assoc] using hm)

/-! ## 5. Callee Footprint Carving from `DedMem` -/

/-- Carve the read-only `kissat_vivify_subsumes_binary` footprint out of `DedMem`. -/
private theorem ded_mem_subBin {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m) :
    (Eq ((dedHdr h a r).At hp) ⋆
      ArrSet (dedHdr h a r) vivSubsumesBinArrs { vs with lit_mark := lm } ⋆
      (array (t := i32) h.arena ar ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr ⋆
       array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R)) m := by
  rw [← ArrSet.congr_hdr (dedHdr_cfg h a r)]
  simp only [ArrSet, vivSubsumesBinArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]
    at hm ⊢
  framecalc

/-- Carve the read-only `kissat_vivify_subsumes_clause` footprint out of `DedMem`. -/
public theorem ded_mem_subCl {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m) :
    (Eq ((dedHdr h a r).At hp) ⋆
      ArrSet (dedHdr h a r) vivSubsumesClArrs { vs with arena := ar, lit_mark := lm } ⋆
      (array (t := i8) h.mark mrk ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.reason vs.reason ⋆
       array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
       array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr ⋆
       array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R)) m := by
  rw [← ArrSet.congr_hdr (dedHdr_cfg h a r)]
  simp only [ArrSet, vivSubsumesClArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]
    at hm ⊢
  framecalc

/-- Frame remainder of `DedMem` outside the `kissat_recompute_and_promote` footprint. -/
public abbrev DedRecRest (h : FullHdr) (vs : ArrVals) (ws1 ws2 : List (BitVec 32))
    (mrk lm : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) h.mark mrk ⋆ array (t := i8) h.lit_mark lm ⋆
  array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.reason vs.reason ⋆
  array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.trail_pos vs.trail_pos ⋆
  array (t := i8) h.values vs.values ⋆
  array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R

/-- Carve the `kissat_recompute_and_promote` footprint out of `DedMem`. -/
public theorem ded_mem_rec {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (DedMem hp h a r vs ar mclr ws1 ws2 mrk lm ⋆ R) m) :
    (Eq ((dedHdr h a r).At hp) ⋆
      ArrSet (dedHdr h a r) vivRecomputeArrs { vs with arena := ar, min_clr := mclr } ⋆
      DedRecRest h vs ws1 ws2 mrk lm R) m := by
  rw [← ArrSet.congr_hdr (dedHdr_cfg h a r)]
  simp only [ArrSet, vivRecomputeArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]
    at hm ⊢
  framecalc

/-- Merge the `kissat_recompute_and_promote` post-state back into `DedMem`. -/
public theorem ded_mem_rec_back {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ar' mclr' ws1 ws2 : List (BitVec 32)} {mrk lm : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((dedHdr h a r).At hp) ⋆
      ArrSet (dedHdr h a r) vivRecomputeArrs
        { ({ vs with arena := ar, min_clr := mclr } : ArrVals) with
          arena := ar', min_clr := mclr' } ⋆
      DedRecRest h vs ws1 ws2 mrk lm R) m) :
    (DedMem hp h a r vs ar' mclr' ws1 ws2 mrk lm ⋆ R) m := by
  rw [← ArrSet.congr_hdr (dedHdr_cfg h a r)] at hm
  simp only [ArrSet, vivRecomputeArrs, List.map, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc]
    at hm ⊢
  framecalc

/-! ## 6. `ded_p1b_bin_wp` (seed from a binary conflict) -/

/-- Seeding from a binary conflict `(confl_lit0, confl_lit1)`: binary subsumption check, else
queue both literal variables. -/
@[expose] public noncomputable def dedP1bBinExpr (hp pVars pMark pLevel pWs1 : Val i64)
    (Jexit : Cont [i64]) : Expr Val Cont [i32] :=
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 536, ()) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld =>
  dfv (OpCode.trunc 64 32) (Arg.var ld, ()) fun p_a =>
  dfv (OpCode.add i64) (Arg.var hp, Arg.imm 544, ()) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld =>
  dfv (OpCode.trunc 64 32) (Arg.var ld, ()) fun p_b =>
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Jexit (Arg.var p.fst, ())) Blocks.nil) fun J37 =>
  Expr.call "kissat_vivify_subsumes_binary" (as := [i64, i32, i32]) (bs := [.bool])
    (Arg.var hp, Arg.var p_a.fst, Arg.var p_b.fst, ()) fun ok =>
  Expr.jnz (Arg.var ok.fst)
    (dfv (OpCode.add i64) (Arg.var hp, Arg.imm 1136, ()) fun p =>
     Expr.store (Arg.imm (t := i64) 18446744073709551614) (Arg.var p.fst)
       (Expr.jump J37.fst (Arg.imm 0, ())))
    (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p40 =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p42 =>
         Expr.jump J37.fst (Arg.var p42.fst, ())) Blocks.nil) fun J41 =>
       dedBinPushExpr pVars pMark pLevel pWs1 p_b.fst (Arg.var p40.fst) J41.fst) Blocks.nil)
       fun J39 =>
     dedBinPushExpr pVars pMark pLevel pWs1 p_a.fst (Arg.imm 0) J39.fst)

public theorem ded_p1b_bin_wp (Γ : Env)
    (hSubBin : Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {sz cref implied : Val i32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {Jexit : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs)
    (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hlm_dom : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ t < sz.toNat, (vs.tmp_lits[t]?.getD 0#32).toNat = l)
    (himp : implied = 0xFFFFFFFF#32) (hct1 : h.confl_type = 1#64)
    (hconfl : VivConflictOk F_cur h vs)
    (hq0 : VivQueueOk h vs vs.mark vs.work_stk1 0)
    (hm : (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr vs.work_stk1
      vs.work_stk2 vs.mark lm ⋆ R) m)
    (hJ : ∀ (qlen : Val i64) (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32))
        (asz1 : BitVec 64) (m' : Mem 64),
      VivQueueOk h vs mrk1 ws1_1 qlen.toNat →
      (asz1 = 0xFFFFFFFFFFFFFFFF#64 →
        VivSeedOk h vs cref implied ws1_1 vs.work_stk2 qlen.toNat 0 false) →
      (asz1 = 0xFFFFFFFFFFFFFFFF#64 ∨ asz1 = 0xFFFFFFFFFFFFFFFE#64) →
      (asz1 ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) →
      (DedMem hp h asz1 0#64 vs vs.arena vs.min_clr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) m' →
      Jexit (qlen, ()) m') :
    wp Γ Q X (dedP1bBinExpr hp h.cur_vars h.mark h.level h.work_stk1 Jexit) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  obtain ⟨_, ha_lt, hb_lt, hent_ab, hva, hvb⟩ : h.confl_type = 1#64 ∧
      h.confl_lit0.toNat < 2 * h.cur_vars.toNat ∧ h.confl_lit1.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [h.confl_lit0.toNat, h.confl_lit1.toNat]) ∧
      vs.values[h.confl_lit0.toNat]?.getD 0#8 = 0xFF#8 ∧
      vs.values[h.confl_lit1.toNat]?.getD 0#8 = 0xFF#8 := by
    rcases hconfl with hb | ⟨hct2, _⟩
    · exact hb
    · exact absurd hct1 (by rw [hct2]; decide)
  have hmx' := hmx; unfold dimacsBound at hmx'
  have ha32 : h.confl_lit0.toNat < 2 ^ 32 := by omega
  have hb32 : h.confl_lit1.toNat < 2 ^ 32 := by omega
  dsimp only [dedP1bBinExpr, dfv]
  have ha_eq : (BitVec.setWidth 32 h.confl_lit0).toNat = h.confl_lit0.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha32]
  have hb_eq : (BitVec.setWidth 32 h.confl_lit1).toNat = h.confl_lit1.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb32]
  have ha_trl : 0 < (vs.level[(BitVec.setWidth 32 h.confl_lit0).toNat / 2]?.getD 0#32).toNat →
      ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 =
        (BitVec.setWidth 32 h.confl_lit0).toNat / 2 := fun hpos => by
    have h1 := (hw.vals_neg_iff _ ha_lt).mp hva
    obtain ⟨i, hi, heq⟩ := hw.vals_pos_on_trail _ (xor1_lt_two_mul ha_lt) h1
      (by rw [ded_xor1_div2, ← ha_eq]; exact hpos)
    exact ⟨i, hi, by rw [heq, ded_xor1_div2, ha_eq]⟩
  have hb_trl : 0 < (vs.level[(BitVec.setWidth 32 h.confl_lit1).toNat / 2]?.getD 0#32).toNat →
      ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 =
        (BitVec.setWidth 32 h.confl_lit1).toNat / 2 := fun hpos => by
    have h1 := (hw.vals_neg_iff _ hb_lt).mp hvb
    obtain ⟨i, hi, heq⟩ := hw.vals_pos_on_trail _ (xor1_lt_two_mul hb_lt) h1
      (by rw [ded_xor1_div2, ← hb_eq]; exact hpos)
    exact ⟨i, hi, by rw [heq, ded_xor1_div2, hb_eq]⟩
  have hlens_sb : ArrLensOk (dedHdr h 0xFFFFFFFFFFFFFFFF#64 0#64) vivSubsumesBinArrs
      { vs with lit_mark := lm } := by
    refine viv_arrLensOk_of_cfgEq (dedHdr_cfg h _ _) fun t ht => ?_
    simp only [vivSubsumesBinArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hlm_len
    · exact hvals_len
    · exact hlvl_len
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (ql, ()) mq => ∃ (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32))
            (asz1 : BitVec 64),
          VivQueueOk h vs mrk1 ws1_1 ql.toNat ∧
          (asz1 = 0xFFFFFFFFFFFFFFFF#64 →
            VivSeedOk h vs cref implied ws1_1 vs.work_stk2 ql.toNat 0 false) ∧
          (asz1 = 0xFFFFFFFFFFFFFFFF#64 ∨ asz1 = 0xFFFFFFFFFFFFFFFE#64) ∧
          (asz1 ≠ 0xFFFFFFFFFFFFFFFF#64 → VivDeduceSubWitness F_cur h vs sz.toNat) ∧
          (DedMem hp h asz1 0#64 vs vs.arena vs.min_clr ws1_1 vs.work_stk2 mrk1 lm ⋆ R) mq)
        (fun _ (ql, ()) mq ⟨mrk1, ws1_1, asz1, hq1, hsd1, hsr1, hsw1, hmq⟩ => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic => exact hJ ql mrk1 ws1_1 asz1 mq hq1 hsd1 hsr1 hsw1 hmq)
        (fun _ hJ37 => ?_)
      refine wp_call_of_spec _ _ (hSubBin _ m _ X ?_)
      refine ⟨dedHdr h 0xFFFFFFFFFFFFFFFF#64 0#64, { vs with lit_mark := lm }, _, hmx, hcv_le,
        by show (BitVec.setWidth 32 h.confl_lit0).toNat < 2 * h.cur_vars.toNat
           rw [ha_eq]; exact ha_lt,
        by show (BitVec.setWidth 32 h.confl_lit1).toNat < 2 * h.cur_vars.toNat
           rw [hb_eq]; exact hb_lt, hlens_sb, hw.vals_domain,
        ded_mem_subBin hm, fun ok hok => ?_⟩
      have hset : ∀ x : BitVec 64,
          ((h.set_ant_sz 0xFFFFFFFFFFFFFFFF#64).set_res_sz 0#64).set_ant_sz x =
            (h.set_ant_sz x).set_res_sz 0#64 := fun x => by cases h; rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hok' := hok (by assumption)
            have hsw : VivDeduceSubWitness F_cur h vs sz.toNat := by
              refine ded_subWitness_of_cover hcv_le hent_ab (fun l hl => ?_) (fun l hl => ?_)
                hlm_dom
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · exact ⟨ha_lt, by simpa only [Arg.val, ha_eq, ne_eq] using hok'.1⟩
                · exact ⟨hb_lt, by simpa only [Arg.val, hb_eq, ne_eq] using hok'.2⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                left
                rcases hl with rfl | rfl
                · rw [hva]; decide
                · rw [hvb]; decide
            simp only [hset] at *
            refine ⟨vs.mark, vs.work_stk1, 0xFFFFFFFFFFFFFFFE#64, hq0,
              fun hf => absurd hf (by decide), Or.inr rfl, fun _ => hsw, ?_⟩
            framecalc
        · ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (qa, ()) ma => ∃ (mrk_a : List (BitVec 8)) (ws1_a : List (BitVec 32)),
                VivQueueOk h vs mrk_a ws1_a qa.toNat ∧
                ((vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = 0 ∨
                  h.confl_lit0.toNat / 2 ∈ (ws1_a.take qa.toNat).map BitVec.toNat) ∧
                (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr ws1_a
                  vs.work_stk2 mrk_a lm ⋆ R) ma)
              (fun _ (qa, ()) ma ⟨mrk_a, ws1_a, hqa, hcov_a, hma⟩ => by
                rw [Blocks.get_here]; dsimp only
                refine wp_join_group (ts := [i64])
                  (fun (qb, ()) mb => ∃ (mrk_b : List (BitVec 8)) (ws1_b : List (BitVec 32)),
                    VivQueueOk h vs mrk_b ws1_b qb.toNat ∧
                    ((vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = 0 ∨
                      h.confl_lit0.toNat / 2 ∈ (ws1_b.take qb.toNat).map BitVec.toNat) ∧
                    ((vs.level[h.confl_lit1.toNat / 2]?.getD 0#32).toNat = 0 ∨
                      h.confl_lit1.toNat / 2 ∈ (ws1_b.take qb.toNat).map BitVec.toNat) ∧
                    (DedMem hp h 0xFFFFFFFFFFFFFFFF#64 0#64 vs vs.arena vs.min_clr ws1_b
                      vs.work_stk2 mrk_b lm ⋆ R) mb)
                  (fun _ (qb, ()) mb ⟨mrk_b, ws1_b, hqb, hcov_a', hcov_b, hmb⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨mrk_b, ws1_b, 0xFFFFFFFFFFFFFFFF#64, hqb,
                          fun _ _ => ?_, Or.inl rfl, fun hne => absurd rfl hne, hmb⟩
                        dsimp only [VivSeedOk]
                        rw [ite_eq_right (fun hh => hh himp), ite_eq_left hct1]
                        exact ⟨hcov_a', hcov_b⟩)
                  (fun _ hJ41 => by
                    refine ded_bin_push_wp Γ hmx hlvl_len hqa
                      (by rw [hb_eq]; exact hb_lt) hb_trl hma
                      fun qb mrk_b ws1_b mb hqab _ heq_ab hqb hcov_b hmb => ?_
                    simp only [Arg.val] at hqab heq_ab
                    have hcov_a' : (vs.level[h.confl_lit0.toNat / 2]?.getD 0#32).toNat = 0 ∨
                        h.confl_lit0.toNat / 2 ∈ (ws1_b.take qb.toNat).map BitVec.toNat :=
                      hcov_a.elim Or.inl fun hm' => Or.inr (by
                        obtain ⟨k, hk, hkeq⟩ :=
                          (ded_mem_map_take_iff (by
                            have := hqa.ws1_len; have := hqa.qlen_le; have := hqa.cv_le
                            omega)).mp hm'
                        exact (ded_mem_map_take_iff (by
                          have := hqb.ws1_len; have := hqb.qlen_le; have := hqb.cv_le
                          omega)).mpr
                          ⟨k, by omega, by rw [heq_ab k hk, hkeq]⟩)
                    rw [hb_eq] at hcov_b
                    exact hJ41 (qb, ()) mb ⟨mrk_b, ws1_b, hqb, hcov_a', hcov_b, hmb⟩))
              (fun _ hJ39 => by
                refine ded_bin_push_wp Γ hmx hlvl_len (qArg := Arg.imm 0) hq0
                  (by rw [ha_eq]; exact ha_lt) ha_trl hm
                  fun qa mrk_a ws1_a ma _ _ _ hqa hcov_a hma => ?_
                rw [ha_eq] at hcov_a
                exact hJ39 (qa, ()) ma ⟨mrk_a, ws1_a, hqa, hcov_a, hma⟩)

/-! ## 7. Current-Arena Invariant & Source-Clause Seeding Loop -/

/-- Current arena `ar` during `kissat_vivify_deduce`: well-formed, literal-variable-distinct, and
glue-promotion-equivalent to the entry arena `vs.arena`. -/
public structure DedArOk (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (ar : List (BitVec 32)) : Prop where
  len : ar.length = h.arena_cap.toNat
  inv : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar
  nodup : ArenaVarsNodup h.arena_len.toNat ar
  pres : VivArenaGluePres h.arena_len.toNat vs.arena ar

public theorem dedArOk_init {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hlen : ArrLensOk h vivDeduceArrs vs) (hw : VivDeduceCoreOk F0 F_cur h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena) : DedArOk F_cur h vs vs.arena :=
  ⟨hlen .arena (by decide), hw.arena, hnd, viv_arenaGluePres_refl _ _⟩

public theorem DedArOk.refs {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar) :
    arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat :=
  ha.pres.1

public theorem DedArOk.lits {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    arenaClauseLits ar r = arenaClauseLits vs.arena r :=
  (ha.pres.2 r hr).2.2.1

public theorem DedArOk.garb {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    arenaClauseGarb ar r = arenaClauseGarb vs.arena r :=
  (ha.pres.2 r hr).1

public theorem DedArOk.size {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar) {r : Nat}
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    arenaClauseSize ar r = arenaClauseSize vs.arena r :=
  (ha.pres.2 r hr).2.1

public theorem DedArOk.trans {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar ar' : List (BitVec 32)} (ha : DedArOk F_cur h vs ar)
    (hlen' : ar'.length = h.arena_cap.toNat)
    (hinv' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar')
    (hnd' : ArenaVarsNodup h.arena_len.toNat ar')
    (hp' : VivArenaGluePres h.arena_len.toNat ar ar') : DedArOk F_cur h vs ar' :=
  ⟨hlen', hinv', hnd', viv_arenaGluePres_trans ha.pres hp'⟩

/-- Element-wise bounds of a live clause in the current arena. -/
public theorem DedArOk.bd {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar)
    (hal : h.arena_len.toNat ≤ h.arena_cap.toNat) {r : Nat}
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    r + 3 ≤ h.arena_len.toNat ∧ r + 3 + arenaClauseSize ar r ≤ ar.length := by
  have hr' : r ∈ arenaClauseRefs ar h.arena_len.toNat := by rw [ha.refs]; exact hr
  have hwf := ha.inv.refs_wf r hr'
  have := ha.len
  exact ⟨hwf.1, by omega⟩

private theorem ha_wf_aux {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} (ha : DedArOk F_cur h vs ar)
    (hal : h.arena_len.toNat ≤ h.arena_cap.toNat) {r : Nat}
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    3 ≤ arenaClauseSize ar r ∧ r + 3 + arenaClauseSize ar r ≤ ar.length := by
  have hr' : r ∈ arenaClauseRefs ar h.arena_len.toNat := by rw [ha.refs]; exact hr
  have hwf := ha.inv.refs_wf r hr'
  have := ha.len
  exact ⟨hwf.2.1, by omega⟩

/-- Seeding loop over the literals of source clause `src_cr` (size `csz` already loaded):
queue each positive-level variable. -/
public noncomputable abbrev dedSrcLoopGrp
    (pVars pMark pLevel pArena pWs1 : Val i64) (src_cr csz_bv : Val i32)
    (Jexit : Cont [i64]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]]) (fun J47 => Blocks.cons (fun p_i =>
    dfv (OpCode.cmp .ult i32 .bool (by decide))
      (Arg.var p_i.snd.fst, Arg.var csz_bv, ()) fun p =>
    Expr.jnz (Arg.var p.fst)
      (dfv (OpCode.zext 32 64) (Arg.var src_cr, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 3, ()) fun p =>
       dfv (OpCode.zext 32 64) (Arg.var p_i.snd.fst, ()) fun pz =>
       dfv (OpCode.add i64) (Arg.var p.fst, Arg.var pz.fst, ()) fun p =>
       dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
       dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld =>
       dfv (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ()) fun p_lv =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
         dfv (OpCode.add i32) (Arg.var p_i.snd.fst, Arg.imm 1, ()) fun pi1 =>
         Expr.jump J47.fst (Arg.var p.fst, Arg.var pi1.fst, ())) Blocks.nil) fun J59 =>
       dedPushExpr pVars pMark pLevel pWs1 p_lv.fst p_i.fst J59.fst)
      (Expr.jump Jexit (Arg.var p_i.fst, ()))) Blocks.nil)
    fun J47 => Expr.jump J47.fst (Arg.imm 0, Arg.imm 0, ())

/-- Size load followed by `dedSrcLoopGrp`. -/
public noncomputable abbrev dedSrcLoopExpr
    (pVars pMark pLevel pArena pWs1 : Val i64) (src_cr : Val i32)
    (Jexit : Cont [i64]) : Expr Val Cont [i32] :=
  dfv (OpCode.zext 32 64) (Arg.var src_cr, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, ()) fun p =>
  dfv (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ()) fun p =>
  dfv (OpCode.add i64) (Arg.var pArena, Arg.var p.fst, ()) fun p =>
  Expr.load i32 (Arg.var p.fst) fun csz_bv =>
  dedSrcLoopGrp pVars pMark pLevel pArena pWs1 src_cr csz_bv Jexit

private structure DedSrcSt where
  qlen : BitVec 64
  i : BitVec 32
  mrk : List (BitVec 8)
  ws1 : List (BitVec 32)

public theorem ded_src_loop_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {a r : BitVec 64}
    {ar mclr ws2 : List (BitVec 32)} {lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {src_cr csz : Val i32} {m : Mem 64} {Q : Post [i32]} {X : XPost} {Jexit : Cont [i64]}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivDeduceArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (har : DedArOk F_cur h vs ar)
    (hcsz : csz.toNat = arenaClauseSize ar src_cr.toNat)
    (hsrc_ref : src_cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsrc_ng : arenaClauseGarb vs.arena src_cr.toNat = false)
    (hfal_src : ∀ l ∈ arenaClauseLits vs.arena src_cr.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hq0 : VivQueueOk h vs vs.mark vs.work_stk1 0)
    (hm : (DedMem hp h a r vs ar mclr vs.work_stk1 ws2 vs.mark lm ⋆ R) m)
    (hJ : ∀ (qlen : Val i64) (mrk1 : List (BitVec 8)) (ws1_1 : List (BitVec 32)) (m' : Mem 64),
      VivQueueOk h vs mrk1 ws1_1 qlen.toNat →
      (∀ l ∈ arenaClauseLits vs.arena src_cr.toNat,
        (vs.level[l / 2]?.getD 0#32).toNat = 0 ∨ l / 2 ∈ (ws1_1.take qlen.toNat).map BitVec.toNat) →
      (DedMem hp h a r vs ar mclr ws1_1 ws2 mrk1 lm ⋆ R) m' → Jexit (qlen, ()) m') :
    wp Γ Q X (dedSrcLoopGrp h.cur_vars h.mark h.level h.arena h.work_stk1 src_cr csz Jexit) m := by
  have hmx := hbd.max_vars_lt; have hcv_le := hbd.cur_vars_le; have hal := hbd.arena_len_le
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  obtain ⟨_, hbd_ar⟩ := har.bd hal hsrc_ref
  have hsz_eq := har.size hsrc_ref
  have hlits_eq := har.lits hsrc_ref
  have hng_ar : arenaClauseGarb ar src_cr.toNat = false := by rw [har.garb hsrc_ref]; exact hsrc_ng
  have href_ar : src_cr.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by
    rw [har.refs]; exact hsrc_ref
  have hmx' := hmx; unfold dimacsBound at hmx'
  dsimp only [dedSrcLoopGrp, dfv]
  refine wp_while_state (ts := [i64, i32]) (α := DedSrcSt)
    (fun st => (st.qlen, st.i, ()))
    (fun st => arenaClauseSize ar src_cr.toNat - st.i.toNat)
    (fun st mi => st.i.toNat ≤ arenaClauseSize ar src_cr.toNat ∧
      VivQueueOk h vs st.mrk st.ws1 st.qlen.toNat ∧
      (∀ t < st.i.toNat,
        (vs.level[(ar[src_cr.toNat + 3 + t]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 ∨
        (ar[src_cr.toNat + 3 + t]?.getD 0#32).toNat / 2 ∈
          (st.ws1.take st.qlen.toNat).map BitVec.toNat) ∧
      (DedMem hp h a r vs ar mclr st.ws1 ws2 st.mrk lm ⋆ R) mi)
    ?_ ?_
  · intro J hJ0
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ0 ⟨0#64, 0#32, vs.mark, vs.work_stk1⟩ m
          ⟨Nat.zero_le _, hq0, fun t ht => absurd ht (Nat.not_lt_zero _), hm⟩
  · intro J st mi ⟨hi_le, hqi, hcov, hmi⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : st.i.toNat < arenaClauseSize ar src_cr.toNat := by
            rw [← hcsz]; assumption
          have hidx : src_cr.toNat + st.i.toNat + 3 < ar.length := by omega
          have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp
            have := (ha_wf_aux har hal hsrc_ref).2; have := har.len
            unfold dimacsBound at *; omega
          have hl_mem : (ar[src_cr.toNat + st.i.toNat + 3]'hidx).toNat ∈
              arenaClauseLits vs.arena src_cr.toNat := by
            rw [← hlits_eq, Dense.arenaClauseLits_mem_iff hbd_ar]
            exact ⟨st.i.toNat, hi_lt, by
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
              simp only [Nat.add_right_comm]⟩
          have hl_lt : (ar[src_cr.toNat + st.i.toNat + 3]'hidx).toNat <
              2 * h.cur_vars.toNat := hw.arena.lits_lt _ hsrc_ref hsrc_ng _ hl_mem
          have hlv_val : ((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat =
              (ar[src_cr.toNat + st.i.toNat + 3]'hidx).toNat / 2 := ded_bv32_lshr1_toNat _
          have hlv_cv : ((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat <
              h.cur_vars.toNat := by rw [hlv_val]; omega
          have hlv_trl :
              0 < (vs.level[((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat]?.getD
                0#32).toNat →
              ∃ idx < h.trail_end.toNat, (vs.trail[idx]?.getD 0#32).toNat / 2 =
                ((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat := fun hpos => by
            have h1 := (hw.vals_neg_iff _ hl_lt).mp (hfal_src _ hl_mem)
            obtain ⟨i0, hi0, heq⟩ := hw.vals_pos_on_trail _ (xor1_lt_two_mul hl_lt) h1
              (by rw [ded_xor1_div2, ← hlv_val]; exact hpos)
            exact ⟨i0, hi0, by rw [heq, ded_xor1_div2, hlv_val]⟩
          refine wp_join_group (ts := [i64])
            (fun (q', ()) mo => ∃ (mrk_o : List (BitVec 8)) (ws1_o : List (BitVec 32)),
              st.qlen.toNat ≤ q'.toNat ∧ (∀ k < st.qlen.toNat, ws1_o[k]? = st.ws1[k]?) ∧
              VivQueueOk h vs mrk_o ws1_o q'.toNat ∧
              ((vs.level[((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat]?.getD
                0#32).toNat = 0 ∨
                ((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat ∈
                  (ws1_o.take q'.toNat).map BitVec.toNat) ∧
              (DedMem hp h a r vs ar mclr ws1_o ws2 mrk_o lm ⋆ R) mo)
            (fun _ (q', ()) mo ⟨mrk_o, ws1_o, hq_le, heq_o, hqo, hcov_lv, hmo⟩ => by
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ih ⟨q', st.i + 1#32, mrk_o, ws1_o⟩ mo (by dsimp only; omega)
                    ⟨by dsimp only; omega, hqo, fun t ht => ?_, hmo⟩
                  dsimp only at ht ⊢
                  rcases (by omega : t < st.i.toNat ∨ t = st.i.toNat) with ht' | rfl
                  · refine (hcov t ht').elim Or.inl fun hm' => Or.inr ?_
                    obtain ⟨k, hk, hkeq⟩ := (ded_mem_map_take_iff (by
                      have := hqi.ws1_len; have := hqi.qlen_le; have := hqi.cv_le
                      omega)).mp hm'
                    exact (ded_mem_map_take_iff (by
                      have := hqo.ws1_len; have := hqo.qlen_le; have := hqo.cv_le
                      omega)).mpr ⟨k, by omega, by rw [heq_o k hk, hkeq]⟩
                  · have hleq : (ar[src_cr.toNat + 3 + st.i.toNat]?.getD 0#32).toNat / 2 =
                        ((ar[src_cr.toNat + st.i.toNat + 3]'hidx) >>> 1#32).toNat := by
                      rw [hlv_val, List.getElem?_eq_getElem (by omega), Option.getD_some]
                      simp only [Nat.add_right_comm]
                    rw [hleq]; exact hcov_lv)
            (fun _ hJo => by
              exact ded_push_wp Γ hmx hlvl_len hqi hlv_cv hlv_trl hmi
                fun q' mrk_o ws1_o mo hq_le _ heq_o hqo hcov_lv hmo =>
                  hJo (q', ()) mo ⟨mrk_o, ws1_o, hq_le, heq_o, hqo, hcov_lv, hmo⟩)
      · ftactic =>
          have hi_ge : arenaClauseSize ar src_cr.toNat ≤ st.i.toNat := by
            have : ¬st.i.toNat < csz.toNat := by assumption
            omega
          refine hJ st.qlen st.mrk st.ws1 mi hqi (fun l hl => ?_) hmi
          rw [← hlits_eq, Dense.arenaClauseLits_mem_iff hbd_ar] at hl
          obtain ⟨k, hk, hkeq⟩ := hl
          have hc' := hcov k (by omega)
          rwa [hkeq] at hc'

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
