/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_determine_representatives
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanSteps
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanDfsLoop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_determine_representatives`
(`Proofs.Substitute.kissat_determine_representatives`)

Verifies `kissat_determine_representatives_body` against `tarjanSccSpecWith F` and
`Spec.Substitute.tarjanSccSpec` (`set_option framecalc.check true`, zero `Proof.*` imports,
zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4

private structure TarjanInitPure (h0 : FullHdr) (vs0 vs : ArrVals) (i : Nat) : Prop where
  len : ArrLensOk h0 tarjanSccArrs vs
  flags_eq : vs.flags = vs0.flags
  wvec_eq : vs.watch_vec = vs0.watch_vec
  wstk_eq : vs.watch_stk = vs0.watch_stk
  i_le : i ≤ 2 * h0.cur_vars.toNat
  init : ∀ l < i,
    vs.repr[l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
    (vs.tarjan_mark[l]?.getD 0#32).toNat = 0 ∧
    (vs.tarjan_reach[l]?.getD 0#32).toNat = 0

private structure TarjanOuterPure (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (reached root : Nat) : Prop where
  root_le : root ≤ 2 * h0.cur_vars.toNat
  base : TarjanLoopBase F_cur h0 h vs0 vs
  dfs : h.inconsistent = 0#64 →
    h.tmp_cnt.toNat = 0 ∧ TarjanDfsInv F_cur ar h0 h vs0 vs 0 1 reached 0

private structure TarjanFillPure (F_cur : List (List Nat)) (h0 hf h : FullHdr)
    (vs0 vsf vs : ArrVals) (idx : Nat) : Prop where
  hdr_eq : TarjanHdrEq h0 h
  len : ArrLensOk h tarjanSccArrs vs
  inc_eq : h.inconsistent = hf.inconsistent
  rsz_eq : h.res_sz = hf.res_sz
  sh_eq : vs.shrink_stk = vsf.shrink_stk
  fl_eq : vs.flags = vs0.flags
  wv_eq : vs.watch_vec = vs0.watch_vec
  ws_eq : vs.watch_stk = vs0.watch_stk
  idx_le : idx ≤ 2 * h0.cur_vars.toNat
  pr : PartialReprInv F_cur h0.cur_vars.toNat vs.repr
  fill : ∀ l < idx,
    vs.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
    vs.tarjan_mark[l]?.getD 0#32 = 0#32 ∧
    vs.tarjan_reach[l]?.getD 0#32 = 0#32

private structure TarjanFillSetPure (F_cur : List (List Nat)) (h0 h4 : FullHdr)
    (vs0 vsf vs4 vs5 : ArrVals) (idx : Nat) : Prop where
  len : ArrLensOk h4 tarjanSccArrs vs5
  sh_eq : vs5.shrink_stk = vsf.shrink_stk
  fl_eq : vs5.flags = vs0.flags
  wv_eq : vs5.watch_vec = vs0.watch_vec
  ws_eq : vs5.watch_stk = vs0.watch_stk
  tmk_eq : vs5.tarjan_mark = vs4.tarjan_mark
  trc_eq : vs5.tarjan_reach = vs4.tarjan_reach
  pr : PartialReprInv F_cur h0.cur_vars.toNat vs5.repr
  fill_i : vs5.repr[idx]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
  fill_prev : ∀ l < idx, vs5.repr[l]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32

private theorem tarjan_fill_finish {F_cur : List (List Nat)} {F : SubstExtraFrame}
    (hF : TarjanExtraFrameOk F) {hp : BitVec 64} {h0 hf h4 : FullHdr} {s_ticks : BitVec 64}
    {vs0 vsf vs4 : ArrVals} {R : Mem 64 → Prop} {mk : Mem 64} {Q : Post [i64]}
    (hb0 : DenseHdrBounds h0)
    (hbasef : TarjanLoopBase F_cur h0 hf vs0 vsf)
    (hpf : TarjanFillPure F_cur h0 hf h4 vs0 vsf vs4 (2 * h0.cur_vars.toNat))
    (hmk : TarjanSccOpen F hp h0 (h4.set_ant_sz s_ticks) vs4 R mk)
    (hQ : ∀ (r tc' inc' rsz' asz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
      let h' := (((h0.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
      let vs' :=
        { vs0 with
          repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
          work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
      ArrLensOk h' tarjanSccArrs vs' → r = rsz' → r.toNat ≤ h0.max_vars.toNat →
      (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
      UnitsSoundInv F_cur h0.cur_vars.toNat sstk' r.toNat →
      (inc' = 0#64 → ReprEquiv F_cur h0.cur_vars.toNat repr') →
      (∀ l < 2 * h0.cur_vars.toNat, tmk'[l]?.getD 0#32 = 0#32 ∧ trc'[l]?.getD 0#32 = 0#32) →
      (SubstMem hp h' tarjanSccArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    Q (h4.res_sz, ()) mk := by
  have hmv4 : h4.max_vars = h0.max_vars := tarjanHdrEq_max_vars hpf.hdr_eq
  have hrp4 : vs4.repr.length = 2 * h0.max_vars.toNat := by
    rw [← hmv4]; exact hpf.len .repr (by decide)
  let h4' := h4.set_ant_sz s_ticks
  have h4_eq : h4' =
      (((h0.set_tmp_cnt h4.tmp_cnt).set_inconsistent h4.inconsistent).set_res_sz
        h4.res_sz).set_ant_sz s_ticks :=
    congrArg (·.set_ant_sz s_ticks) hpf.hdr_eq
  let vs' : ArrVals :=
    { vs0 with
      repr := vs4.repr, tarjan_mark := vs4.tarjan_mark, tarjan_reach := vs4.tarjan_reach
      work_stk1 := vs4.work_stk1, work_stk2 := vs4.work_stk2, wsort := vs4.wsort
      shrink_stk := vs4.shrink_stk }
  have hlen' : ArrLensOk h4 tarjanSccArrs vs' :=
    tarjan_arrLensOk_upd hpf.hdr_eq hpf.hdr_eq hpf.len rfl rfl rfl rfl rfl rfl rfl
      hpf.fl_eq.symm hpf.wv_eq.symm hpf.ws_eq.symm
  have hlen4' : ArrLensOk h4' tarjanSccArrs vs' := fun a ha => by
    have hcfg4 : h4.CfgEq h4' := rfl
    rw [expectedArrLen_congr_hdr hcfg4]; exact hlen' a ha
  have hmk' : TarjanSccOpen F hp h0 h4' vs' R mk := by
    unfold TarjanSccOpen at hmk ⊢
    dsimp only [vs']; rw [← hpf.fl_eq, ← hpf.wv_eq, ← hpf.ws_eq]; exact hmk
  have hfr4 := tarjanHdrEq_denseFrame hpf.hdr_eq
  have hclose : (SubstMem hp h4' tarjanSccArrs vs' ⋆ F hp h4' ⋆ R) mk := by
    have htarj : h4' =
        (((h0.set_tmp_cnt h4'.tmp_cnt).set_inconsistent h4'.inconsistent).set_res_sz
          h4'.res_sz).set_ant_sz h4'.ant_sz := by
      dsimp only [h4']; rw [hpf.hdr_eq]; cases h0; rfl
    rw [← hF hp h0 h4' htarj]
    have h1 : h4'.flags = h0.flags := congrArg FullHdrCfg.flags hfr4.cfg
    have h2 : h4'.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfr4.cfg
    have h3 : h4'.repr = h0.repr := congrArg FullHdrCfg.repr hfr4.cfg
    have h4w : h4'.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfr4.cfg
    have h5 : h4'.shrink_stk = h0.shrink_stk := congrArg FullHdrCfg.shrink_stk hfr4.cfg
    have h6 : h4'.wsort = h0.wsort := congrArg FullHdrCfg.wsort hfr4.cfg
    have h7 : h4'.work_stk1 = h0.work_stk1 := congrArg FullHdrCfg.work_stk1 hfr4.cfg
    have h8 : h4'.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hfr4.cfg
    have h9 : h4'.tarjan_mark = h0.tarjan_mark := congrArg FullHdrCfg.tarjan_mark hfr4.cfg
    have h10 : h4'.tarjan_reach = h0.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hfr4.cfg
    simp only [SubstMem, tarjanSccArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc,
      h1, h2, h3, h4w, h5, h6, h7, h8, h9, h10]
    unfold TarjanSccOpen at hmk'; framecalc using hmk'
  refine hQ h4.res_sz h4.tmp_cnt h4.inconsistent h4.res_sz s_ticks vs4.repr vs4.tarjan_mark
    vs4.tarjan_reach vs4.work_stk1 vs4.work_stk2 vs4.wsort vs4.shrink_stk mk
    (h4_eq ▸ hlen4') rfl (by rw [hpf.rsz_eq]; exact hbasef.2.2.2.2.2.1)
    (fun hne => hbasef.2.2.2.2.2.2.2.2 (hpf.inc_eq ▸ hne))
    (by rw [hpf.sh_eq, hpf.rsz_eq]; exact hbasef.2.2.2.2.2.2.2.1)
    (fun _ => tarjan_fill_to_reprEquiv hb0 hrp4 hpf.pr fun l hl => (hpf.fill l hl).1)
    (fun l hl => (hpf.fill l hl).2) ?_
  exact h4_eq ▸ hclose

/-- Final fill loop + return AST of `kissat_determine_representatives`. -/
private abbrev tarjanFillAst (hp : BitVec 64) (h0 : FullHdr) (s_ticks : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (Js : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var (h0.cur_vars <<< (1 : BitVec 64)), ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_3 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h0.tarjan_mark, Arg.var p_3.fst, ()) } fun p_4 =>
                    Expr.store (t := i32) (Arg.imm 0) (Arg.var p_4.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_5 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h0.tarjan_reach, Arg.var p_5.fst, ()) } fun p_6 =>
                      Expr.store (t := i32) (Arg.imm 0) (Arg.var p_6.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, ()))))
                  Blocks.nil)
              fun Js1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h0.repr, Arg.var p_2.fst, ()) } fun p_3 =>
              Expr.load i32 (Arg.var p_3.fst) fun ld =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                  args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_4 =>
              Expr.jnz (Arg.var p_4.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_5 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h0.repr, Arg.var p_5.fst, ()) } fun p_6 =>
                Expr.let_
                  { sig := [i64], code := OpCode.trunc 64 32,
                    args := (Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var p.fst) (Arg.var p_6.fst) (Expr.jump Js1.fst ()))
                (Expr.jump Js1.fst ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1136, ()) } fun p_4 =>
            Expr.store (t := i64) (Arg.var s_ticks) (Arg.var p_4.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 1144, ()) } fun p =>
              Expr.load i64 (Arg.var p.fst) fun ld => Expr.ret (Arg.var ld, ()))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem tarjan_fill_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hf : FullHdr} {s_ticks : BitVec 64}
    {vs0 vsf : ArrVals} {R : Mem 64 → Prop} {mj : Mem 64}
    (hb0 : DenseHdrBounds h0) (hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat)
    (hbasef : TarjanLoopBase F_cur h0 hf vs0 vsf) (hmj : TarjanSccOpen F hp h0 hf vsf R mj)
    (hQ : ∀ (r tc' inc' rsz' asz' : BitVec 64)
        (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (m' : Mem 64),
      let h' := (((h0.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
      let vs' :=
        { vs0 with
          repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
          work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
      ArrLensOk h' tarjanSccArrs vs' → r = rsz' → r.toNat ≤ h0.max_vars.toNat →
      (inc' ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
      UnitsSoundInv F_cur h0.cur_vars.toNat sstk' r.toNat →
      (inc' = 0#64 → ReprEquiv F_cur h0.cur_vars.toNat repr') →
      (∀ l < 2 * h0.cur_vars.toNat, tmk'[l]?.getD 0#32 = 0#32 ∧ trc'[l]?.getD 0#32 = 0#32) →
      (SubstMem hp h' tarjanSccArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (tarjanFillAst hp h0 s_ticks) mj := by
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx; have hcv_le := hb0.cur_vars_le
  unfold tarjanFillAst
  refine wp_loop_inv (ts := [i64])
    (fun (idx, ()) mk => ∃ h4 vs4,
      TarjanFillPure F_cur h0 hf h4 vs0 vsf vs4 idx.toNat ∧
      TarjanSccOpen F hp h0 h4 vs4 R mk)
    (fun (idx, ()) _ => 2 * h0.cur_vars.toNat - idx.toNat) ?_ ?_
  · intro _ hJ4
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨hf, vsf, ⟨hbasef.1, hbasef.2.1, rfl, rfl, rfl, hbasef.2.2.1, hbasef.2.2.2.1,
          hbasef.2.2.2.2.1, Nat.zero_le _, hbasef.2.2.2.2.2.2.1, fun _ h => by simp at h⟩, hmj⟩
  rintro _ ⟨idx, ⟨⟩⟩ mk ⟨h4, vs4, hpf, hmk⟩ hJ4
  clear hmj
  have hmv4 : h4.max_vars = h0.max_vars := tarjanHdrEq_max_vars hpf.hdr_eq
  have hrp4 : vs4.repr.length = 2 * h0.max_vars.toNat := by
    rw [← hmv4]; exact hpf.len .repr (by decide)
  have htmk4 : vs4.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv4]; exact hpf.len .tarjan_mark (by decide)
  have htrc4 : vs4.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv4]; exact hpf.len .tarjan_reach (by decide)
  dsimp only [TarjanSccOpen] at hmk
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hidx_lt : idx.toNat < 2 * h0.cur_vars.toNat := by
          have hc : idx < h0.cur_vars <<< 1#64 := by assumption
          have hlt := BitVec.lt_def.mp hc; rwa [hnl_eq] at hlt
        have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := bv64_add1_toNat (by omega)
        have hidx_i : (idx * 4#64).toNat / 4 = idx.toNat := bv64_mul4_div4 idx (by omega)
        refine wp_join0
          (fun m4a => ∃ vs5, TarjanFillSetPure F_cur h0 h4 vs0 vsf vs4 vs5 idx.toNat ∧
            TarjanSccOpen F hp h0 h4 vs5 R m4a) ?_ ?_
        · rintro _ m4a ⟨vs5, hps, hm4a⟩
          clear hmk
          have htmk5 : vs5.tarjan_mark.length = 2 * h0.max_vars.toNat := by
            rw [hps.tmk_eq]; exact htmk4
          have htrc5 : vs5.tarjan_reach.length = 2 * h0.max_vars.toNat := by
            rw [hps.trc_eq]; exact htrc4
          dsimp only [TarjanSccOpen] at hm4a
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic => rw [show (idx + 1).toNat = idx.toNat + 1 from hidx1]; omega
            · ftactic =>
                rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ hm6
                clear hm4a
                have hpk1 : pk1 = vs5.tarjan_mark.set idx.toNat 0#32 := by rw [pk1_h, hidx_i]
                have hpk2 : pk2 = vs5.tarjan_reach.set idx.toNat 0#32 := by rw [pk2_h, hidx_i]
                subst hpk1; subst hpk2; clear pk1_h pk2_h
                obtain ⟨hlen6, hfill6⟩ :=
                  tarjan_fill_zero_step hb0 hpf.hdr_eq hps.len hps.fill_i
                    (fun l hl => ⟨hps.fill_prev l hl,
                      by rw [hps.tmk_eq]; exact (hpf.fill l hl).2.1,
                      by rw [hps.trc_eq]; exact (hpf.fill l hl).2.2⟩) hidx_lt
                refine ⟨h4, { vs5 with
                    tarjan_mark := vs5.tarjan_mark.set idx.toNat 0#32
                    tarjan_reach := vs5.tarjan_reach.set idx.toNat 0#32 },
                  ⟨hpf.hdr_eq, hlen6, hpf.inc_eq, hpf.rsz_eq, hps.sh_eq, hps.fl_eq, hps.wv_eq,
                    hps.ws_eq, (by change (idx + 1#64).toNat ≤ _; rw [hidx1]; omega), hps.pr,
                    (by change ∀ l < (idx + 1#64).toNat, _; rw [hidx1]; exact hfill6)⟩, ?_⟩
                framecalc using hm6
        · intro _ hRep
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ pk1 pk1_h _ hm5
                clear hmk
                have hbv : BitVec.setWidth 32 idx = BitVec.ofNat 32 idx.toNat :=
                  BitVec.eq_of_toNat_eq (by grind)
                have hpk1 : pk1 = vs4.repr.set idx.toNat (BitVec.ofNat 32 idx.toNat) := by
                  rw [pk1_h, hidx_i, hbv]
                subst hpk1; clear pk1_h
                obtain ⟨hlen5, hpr5, hfill_i, hfill_prev⟩ :=
                  tarjan_fill_set_repr hb0 hpf.hdr_eq hpf.len hpf.pr
                    (fun l hl => (hpf.fill l hl).1) hidx_lt
                refine ⟨{ vs4 with repr := vs4.repr.set idx.toNat (BitVec.ofNat 32 idx.toNat) },
                  ⟨hlen5, hpf.sh_eq, hpf.fl_eq, hpf.wv_eq, hpf.ws_eq, rfl, rfl, hpr5, hfill_i,
                    hfill_prev⟩, ?_⟩
                framecalc using hm5
            · ftactic =>
                have hne_i : vs4.repr[idx.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hne : vs4.repr[idx.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega) ≠
                      0xFFFFFFFF#32 := by assumption
                  grind
                exact ⟨vs4, ⟨hpf.len, hpf.sh_eq, hpf.fl_eq, hpf.wv_eq, hpf.ws_eq, rfl, rfl,
                  hpf.pr, hne_i, fun l hl => (hpf.fill l hl).1⟩, hmk⟩
    · ftactic =>
        have hidx_eq : idx.toNat = 2 * h0.cur_vars.toNat := by
          have hnl : ¬ idx < h0.cur_vars <<< 1#64 := by assumption
          have hge := Nat.le_of_not_lt fun hlt =>
            hnl (BitVec.lt_def.mpr (by rw [hnl_eq]; exact hlt))
          have := hpf.idx_le; omega
        exact tarjan_fill_finish hF hb0 hbasef (hidx_eq ▸ hpf) (by
          unfold TarjanSccOpen; dsimp only [FullHdr.set_ant_sz]; framecalc) hQ

/-- Framed WP soundness proof for `kissat_determine_representatives`. -/
public theorem kissat_determine_representatives_wp_framed (Γ : Env) (F : SubstExtraFrame)
    (P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop)
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w)) :
    ∀ args m Q X, tarjanSccSpecWith F P_w args m Q X →
      Func.wp Γ kissat_determine_representatives_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h0, ar, vs0, R, hb0, hlen0, hPw, hwat0, hinc0_u, hm0, hQ⟩
  have hmx := hb0.max_vars_lt; have hwc := hb0.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv_le := hb0.cur_vars_le; have hwle0 := hb0.wlen_le
  have hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    tarjan_u64_shl1_toNat h0.cur_vars (by omega)
  have hm := tarjanScc_mem_open hF (tarjanHdrEq_refl h0) hm0
  dsimp only [TarjanSccOpen] at hm
  clear hm0
  unfold Func.wp kissat_determine_representatives_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ vs, TarjanInitPure h0 vs0 vs i.toNat ∧
          TarjanSccOpen F hp h0 h0 vs R ml)
        (fun (i, ()) _ => 2 * h0.cur_vars.toNat - i.toNat) ?_ ?_
      · intro _ hJ
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨vs0, ⟨hlen0, rfl, rfl, rfl, Nat.zero_le _, fun _ h => by simp at h⟩, hm⟩
      rintro _ ⟨i, ⟨⟩⟩ ml ⟨vs, hpi, hml⟩ hJ
      clear hm
      have hrp_l : vs.repr.length = 2 * h0.max_vars.toNat := hpi.len .repr (by decide)
      have htmk_l : vs.tarjan_mark.length = 2 * h0.max_vars.toNat :=
        hpi.len .tarjan_mark (by decide)
      have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat :=
        hpi.len .tarjan_reach (by decide)
      dsimp only [TarjanSccOpen] at hml
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < 2 * h0.cur_vars.toNat := by
              have hc : i < h0.cur_vars <<< 1#64 := by assumption
              have hlt := BitVec.lt_def.mp hc; rwa [hnl_eq] at hlt
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
            rw [show (i + 1).toNat = i.toNat + 1 from hi1]; omega
        · ftactic =>
            have hi_lt : i.toNat < 2 * h0.cur_vars.toNat := by
              have hc : i < h0.cur_vars <<< 1#64 := by assumption
              have hlt := BitVec.lt_def.mp hc; rwa [hnl_eq] at hlt
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
            have hi_idx : (i * 4#64).toNat / 4 = i.toNat := bv64_mul4_div4 i (by omega)
            rename_i _ pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ hm3
            clear hml
            obtain ⟨hlen1, hinit1⟩ := tarjan_init_step hb0 hpi.len hi_lt hpi.init
            have hpk1 : pk1 = vs.repr.set i.toNat 0xFFFFFFFF#32 := by rw [pk1_h, hi_idx]
            have hpk2 : pk2 = vs.tarjan_mark.set i.toNat 0#32 := by rw [pk2_h, hi_idx]
            have hpk3 : pk3 = vs.tarjan_reach.set i.toNat 0#32 := by rw [pk3_h, hi_idx]
            subst hpk1; subst hpk2; subst hpk3; clear pk1_h pk2_h pk3_h
            refine ⟨{ vs with
                repr := vs.repr.set i.toNat 0xFFFFFFFF#32
                tarjan_mark := vs.tarjan_mark.set i.toNat 0#32
                tarjan_reach := vs.tarjan_reach.set i.toNat 0#32 },
              ⟨hlen1, hpi.flags_eq, hpi.wvec_eq, hpi.wstk_eq,
                (by change (i + 1#64).toNat ≤ _; rw [hi1]; omega),
                (by change ∀ l < (i + 1#64).toNat, _; rw [hi1]; exact hinit1)⟩, ?_⟩
            framecalc using hm3
        · ftactic =>
            have hi_eq : i.toNat = 2 * h0.cur_vars.toNat := by
              have hnl : ¬ i < h0.cur_vars <<< 1#64 := by assumption
              have hge := Nat.le_of_not_lt fun hlt =>
                hnl (BitVec.lt_def.mpr (by rw [hnl_eq]; exact hlt))
              have := hpi.i_le; omega
            refine wp_loop_inv (ts := [i32, i64, i64])
              (fun (reached, _st, root, ()) ml2 => ∃ h vs',
                TarjanOuterPure F_cur ar h0 h vs0 vs' reached.toNat root.toNat ∧
                TarjanSccOpen F hp h0 h vs' R ml2)
              (fun (_, _, root, ()) _ => 2 * h0.cur_vars.toNat - root.toNat) ?_ ?_
            · intro _ hJ2
              sym =>
                fsteps_nogrp
                ftactic =>
                  have he := tarjan_empty_dfs_inv (ar := ar) hpi.len hpi.flags_eq hpi.wvec_eq
                    hpi.wstk_eq hinc0_u (fun l hl => hpi.init l (by omega))
                  refine ⟨(h0.set_tmp_cnt 0#64).set_res_sz 0#64, vs,
                    ⟨Nat.zero_le _, he.1, he.2⟩, ?_⟩
                  framecalc
            rintro _ ⟨reached, s_ticks, root, ⟨⟩⟩ ml2 ⟨h, vs2, hpo, hml2⟩ hJ2
            clear hml hpi hJ
            have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hpo.base.1
            have hfl_l : vs2.flags.length = h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .flags (by decide)
            have htmk_l2 : vs2.tarjan_mark.length = 2 * h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .tarjan_mark (by decide)
            have htrc_l2 : vs2.tarjan_reach.length = 2 * h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .tarjan_reach (by decide)
            have hscc_l2 : vs2.work_stk1.length = 2 * h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .work_stk1 (by decide)
            have hdv_l2 : vs2.work_stk2.length = 2 * h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .work_stk2 (by decide)
            have hdp_l2 : vs2.wsort.length = 2 * h0.max_vars.toNat := by
              rw [← hmv_eq]; exact hpo.base.2.1 .wsort (by decide)
            dsimp only [TarjanSccOpen] at hml2
            rw [Blocks.get_here]; dsimp only
            refine wp_join0
              (fun mj => ∃ hf vsf, TarjanLoopBase F_cur h0 hf vs0 vsf ∧
                TarjanSccOpen F hp h0 hf vsf R mj) ?_ ?_
            · rintro _ mj ⟨hf, vsf, hbasef, hmj⟩
              clear hml2 hpo hJ2
              rw [Blocks.get_here]
              exact tarjan_fill_loop_wp hF (s_ticks := s_ticks) hb0 hnl_eq hbasef hmj hQ
            intro _ hExit
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrt_lt : root.toNat < 2 * h0.cur_vars.toNat := by
                    have hc : root < h0.cur_vars <<< 1#64 := by assumption
                    have hlt := BitVec.lt_def.mp hc; rwa [hnl_eq] at hlt
                  have hrt1 : (root + 1#64).toNat = root.toNat + 1 := bv64_add1_toNat (by omega)
                  have hinc_z : h.inconsistent = 0#64 := by assumption
                  obtain ⟨htop0, hdfs⟩ := hpo.dfs hinc_z
                  refine wp_join_group (ts := [i32, i64])
                    (fun (rch', _st', ()) mj => ∃ h' vs',
                      TarjanLoopBase F_cur h0 h' vs0 vs' ∧
                      (h'.inconsistent = 0#64 → h'.tmp_cnt.toNat = 0 ∧
                        TarjanDfsInv F_cur ar h0 h' vs0 vs' 0 1 rch'.toNat 0) ∧
                      TarjanSccOpen F hp h0 h' vs' R mj) ?_ ?_
                  · rintro _ ⟨rch', s_ticks', ⟨⟩⟩ mj ⟨h', vs', hbase', hdfs', hmj⟩
                    clear hml2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [show (root + 1).toNat = root.toNat + 1 from hrt1]; omega
                      · ftactic =>
                          exact ⟨h', vs',
                            ⟨(by change (root + 1#64).toNat ≤ _; rw [hrt1]; omega),
                             hbase', hdfs'⟩, hmj⟩
                  intro Jskip hSkip
                  have hrt_i : (root * 4#64).toNat / 4 = root.toNat :=
                    bv64_mul4_div4 root (by omega)
                  have hrt_i' : root.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = root.toNat := by omega
                  have hrt_d2 : (root >>> 1#64).toNat = root.toNat / 2 :=
                    tarjan_u64_ushr1_toNat root
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have htmk0 : (vs2.tarjan_mark[root.toNat]?.getD 0#32).toNat = 0 := by
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hz : vs2.tarjan_mark[root.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                              omega) = 0#32 := by assumption
                          grind
                        have hact_rt : activeLit h0 vs0 root.toNat := by
                          refine ⟨hrt_lt, ?_⟩
                          rw [← hpo.base.2.2.1, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]
                          have hfl_nz : (vs2.flags[(root >>> 1#64).toNat * (4 % 2 ^ 64) %
                              2 ^ 64 / 4]'(by rw [hrt_d2]; omega) &&& 1#32) ≠ 0#32 := by assumption
                          grind
                        have hr_lt := hdfs.reached_lt_of_unvisited hrt_lt htmk0
                        have hr1 : (reached + 1#32).toNat = reached.toNat + 1 :=
                          bv32_add1_bv_toNat (by omega)
                        have hrt32 : BitVec.setWidth 32 root = BitVec.ofNat 32 root.toNat :=
                          BitVec.eq_of_toNat_eq (by grind)
                        have hr32 : reached + 1#32 = BitVec.ofNat 32 (reached.toNat + 1) :=
                          BitVec.eq_of_toNat_eq (by grind)
                        have htc_z : h.tmp_cnt = 0#64 := BitVec.eq_of_toNat_eq htop0
                        rename_i _ pk_dv pk_dv_h _ _ _ pk_dp pk_dp_h _ _ _ pk_tmk pk_tmk_h _ _
                          _ pk_trc pk_trc_h _ _ _ pk_scc pk_scc_h _ _ _ hm_r
                        have hpk_dv : pk_dv = vs2.work_stk2.set 0 (BitVec.ofNat 32 root.toNat) := by
                          rw [pk_dv_h, hrt32]
                        have hpk_dp : pk_dp = vs2.wsort.set 0 0#32 := by rw [pk_dp_h]
                        have hpk_tmk : pk_tmk = vs2.tarjan_mark.set root.toNat
                            (BitVec.ofNat 32 (reached.toNat + 1)) := by
                          rw [pk_tmk_h, hrt_i, hr32]
                        have hpk_trc : pk_trc = vs2.tarjan_reach.set root.toNat
                            (BitVec.ofNat 32 (reached.toNat + 1)) := by
                          rw [pk_trc_h, hrt_i, hr32]
                        have hpk_scc : pk_scc = vs2.work_stk1.set 0
                            (BitVec.ofNat 32 root.toNat) := by
                          rw [pk_scc_h, htc_z, hrt32]; rfl
                        subst hpk_dv hpk_dp hpk_tmk hpk_trc hpk_scc
                        clear pk_dv_h pk_dp_h pk_tmk_h pk_trc_h pk_scc_h
                        have htc_p1 : h.tmp_cnt + 1#64 = 1#64 := by rw [htc_z]; rfl
                        rw [htc_p1] at hm_r
                        have hinit_r := tarjan_init_root hb0 hwat0 hdfs htop0 hact_rt htmk0
                        exact tarjan_dfs_loop hF hPop hb0 hPw hwat0 hnl_eq hrt_lt hr1 hinit_r.2
                          (by unfold TarjanSccOpen; framecalc using hm_r)
                          (fun rch' st' mj hpost => hSkip (rch', st', ()) mj hpost)
                    · ftactic => exact ⟨h, vs2, hpo.base, hpo.dfs, hml2⟩
                    · ftactic => exact ⟨h, vs2, hpo.base, hpo.dfs, hml2⟩
              · ftactic => exact ⟨h, vs2, hpo.base, hml2⟩
              · ftactic => exact ⟨h, vs2, hpo.base, hml2⟩

/-- Canonical FrameCalc WP soundness proof for `kissat_determine_representatives`. -/
public theorem kissat_determine_representatives_wp (Γ : Env)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" tarjanPopSccSpec) :
    ∀ args m Q X, tarjanSccSpec args m Q X →
      Func.wp Γ kissat_determine_representatives_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, ar, vs, R, hb, hlen, hwat, hinc, hm, hQ⟩
  refine kissat_determine_representatives_wp_framed Γ substEmpFrame (fun _ _ _ => True)
    substEmpFrame_tarjan_ok
    (fun a m' Q' X' hs => hPop a m' Q' X' (tarjanPopSccSpecWith_of_spec a m' Q' X' hs))
    (hp, ()) m Q X ⟨F_cur, h, ar, vs, R, hb, hlen, trivial, hwat, hinc,
      (by dsimp only [substEmpFrame]; framecalc using hm),
      fun r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep
          hclr hm' =>
        hQ r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' hl' hr hrl hiu hus hrep
          hclr (by dsimp only [substEmpFrame] at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
