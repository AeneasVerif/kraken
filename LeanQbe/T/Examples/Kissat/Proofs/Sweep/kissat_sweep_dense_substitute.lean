/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SubstHelpers
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof of `kissat_sweep_dense_substitute`
(`Proofs.Sweep.kissat_sweep_dense_substitute`)

Proves `kissat_sweep_dense_substitute_wp` against `sweepDenseElsSpec` (`22`-array `ArrSet`
footprint, direct carving of only `[.work_stk2, .values, .flags, .repr]`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Direct-Array Carving (`work_stk2`, `values`, `flags`, `repr`) & Helpers -/

private def denseElsDirect : List ArrayFieldTag := [.work_stk2, .values, .flags, .repr]

private def denseElsRest : List ArrayFieldTag := sweepDenseElsArrs.filter (· ∉ denseElsDirect)

private theorem denseElsDirect_sub : denseElsDirect ⊆ sweepDenseElsArrs := by decide

private theorem denseElsDirect_nodup : denseElsDirect.Nodup := by decide

private theorem assignUnitArrs_sub_sweepDenseEls : assignUnitArrs ⊆ sweepDenseElsArrs := by decide

private theorem addBinArrs_sub_sweepDenseEls : addBinArrs ⊆ sweepDenseElsArrs := by decide

private theorem denseEls_sep_unpack {P0 P1 P2 P3 P4 PR R : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ PR)))) ⋆ R) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ PR ⋆ R) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ PR)))) ⋆ R) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ PR ⋆ R) := by
    ac_rfl
  rw [heq]

private theorem denseEls_unpack_mem {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.work_stk2 vs.work_stk2 ⋆
      array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
      array (t := i32) h0.repr vs.repr ⋆ ArrSet h0 denseElsRest vs ⋆ R) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepDenseElsArrs) (vs := vs) denseElsDirect
    denseElsDirect_sub sweepDenseElsArrs_nodup denseElsDirect_nodup
  rw [show sweepDenseElsArrs.filter (· ∉ denseElsDirect) = denseElsRest from rfl] at hcarve
  simp only [denseElsDirect, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hm' := denseEls_sep_unpack.mp hm
  have h1 : h.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have h2 : h.values = h0.values := congrArg FullHdrCfg.values hcfg
  have h3 : h.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have h4 : h.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
  have hr : ArrSet h denseElsRest vs = ArrSet h0 denseElsRest vs := ArrSet.congr_hdr hcfg.symm
  rwa [h1, h2, h3, h4, hr] at hm'

private theorem denseEls_pack_mem {hp : BitVec 64} {h0 h : FullHdr} {vs vsR : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hrest : ∀ a ∈ denseElsRest, vs a = vsR a)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.work_stk2 vs.work_stk2 ⋆
      array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
      array (t := i32) h0.repr vs.repr ⋆ ArrSet h0 denseElsRest vsR ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepDenseElsArrs) (vs := vs) denseElsDirect
    denseElsDirect_sub sweepDenseElsArrs_nodup denseElsDirect_nodup
  rw [show sweepDenseElsArrs.filter (· ∉ denseElsDirect) = denseElsRest from rfl] at hcarve
  simp only [denseElsDirect, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve]
  have h1 : h.work_stk2 = h0.work_stk2 := congrArg FullHdrCfg.work_stk2 hcfg
  have h2 : h.values = h0.values := congrArg FullHdrCfg.values hcfg
  have h3 : h.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have h4 : h.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
  have hr : ArrSet h denseElsRest vs = ArrSet h0 denseElsRest vsR := by
    rw [ArrSet.congr_hdr hcfg.symm]; exact ArrSet.congr_vals hrest
  rw [h1, h2, h3, h4, hr]
  exact denseEls_sep_unpack.mpr hm

private theorem denseEls_rest_fl_repr (vs : ArrVals) (fl' repr' : List (BitVec 32)) :
    ∀ a ∈ denseElsRest, ({ vs with flags := fl', repr := repr' } : ArrVals) a = vs a := by
  intro a ha
  have hnot : a ∉ denseElsDirect := by
    simpa [denseElsRest, List.mem_filter] using (List.mem_filter.mp ha).2
  cases a <;> first | exact absurd (by decide) hnot | rfl

private theorem denseEls_rest_repr (vs : ArrVals) (repr' : List (BitVec 32)) :
    ∀ a ∈ denseElsRest, ({ vs with repr := repr' } : ArrVals) a = vs a := by
  intro a ha
  have hnot : a ∉ denseElsDirect := by
    simpa [denseElsRest, List.mem_filter] using (List.mem_filter.mp ha).2
  cases a <;> first | exact absurd (by decide) hnot | rfl

private theorem denseEls_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]}
    {ok : Bool} (st : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h vs)
    (hws2 : vs.work_stk2 = vs0.work_stk2)
    (hfail : ok = false → F0.Unsat ∧ h.inconsistent ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' →
      ArrLensOk h' sweepDenseElsArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepDenseElsArrs → vs' a = vs0 a) →
      vs'.work_stk2 = vs0.work_stk2 →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepDenseElsArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) m :=
  hQ ok h vs m st.frame st.cur_vars st.fuel st.bounds st.inv st.lens st.unowned hws2 st.refs
    st.repr hfail hm

private theorem denseEls_sext32_eq_iff (a b : BitVec 8) :
    BitVec.signExtend 32 a = BitVec.signExtend 32 b ↔ a = b := by
  have h8 : ∀ v : BitVec 8, BitVec.setWidth 8 (BitVec.signExtend 32 v) = v := by decide
  constructor
  · intro h; have h1 := congrArg (BitVec.setWidth 8) h; rwa [h8, h8] at h1
  · intro h; rw [h]

private theorem denseEls_xor1_nat (x : BitVec 32) : (x ^^^ 1).toNat = x.toNat ^^^ 1 :=
  bv32_xor1_toNat x

private theorem denseEls_shr1_nat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]

private theorem denseEls_call_cong_find {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {l : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (st : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h vs)
    (hl : l.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.work_stk2 vs.work_stk2 ⋆
      array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
      array (t := i32) h0.repr vs.repr ⋆ ArrSet h0 denseElsRest vs ⋆ R) m)
    (hk : ∀ (r : BitVec 32) (repr' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with repr := repr' }
      ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h vs' →
      r.toNat ≤ l.toNat → r.toNat < 2 * h.cur_vars.toNat →
      LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) h0.work_stk2 vs.work_stk2 ⋆
        array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
        array (t := i32) h0.repr repr' ⋆ ArrSet h0 denseElsRest vs ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_congruence_find"
        (Arg.var h0.repr, Arg.var l, ()) k) m := by
  have hcfg := st.frame.hdr.cfg
  have hrep : h.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
  have hm_p := denseEls_pack_mem hcfg (fun _ _ => rfl) hm
  rw [← hrep]
  refine els_call_cong_find hFind sweepDenseElsArrs_nodup (by decide) st hl hm_p
    fun r repr' m' st' hle hlt heqv hm' => ?_
  have hm'_u := denseEls_unpack_mem hcfg hm'
  have hrest : ArrSet h0 denseElsRest { vs with repr := repr' } =
      ArrSet h0 denseElsRest vs := ArrSet.congr_vals (denseEls_rest_repr vs repr')
  rw [hrest] at hm'_u
  exact hk r repr' m' st' hle hlt heqv hm'_u

/-! ## 2. Extracted Merge-Calls Tail (`substitute_literal` x2 + `new_binary_clause` x2) -/

private abbrev deA64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.add i64) (a, b, ())) k
private abbrev deO32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.or i32) (a, b, ())) k
private abbrev deX32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.xor i32) (a, b, ())) k
private abbrev deC64 (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 .bool (by decide), args := (a, b, ()) } k

private abbrev denseElsMergeAst (hp : BitVec 64) (ra rb : BitVec 32)
    (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_substitute_literal"
    (Arg.var hp, Arg.var rb, Arg.var ra, ()) fun p =>
  Expr.jnz (Arg.var p.1)
    (deX32 (Arg.var rb) (Arg.imm 1) fun p1 => deX32 (Arg.var ra) (Arg.imm 1) fun p2 =>
    Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_substitute_literal"
      (Arg.var hp, Arg.var p1.1, Arg.var p2.1, ()) fun p =>
    Expr.jnz (Arg.var p.1)
      (deO32 (Arg.var rb) (Arg.imm 0) fun p1 => deX32 (Arg.var ra) (Arg.imm 1) fun p2 =>
      Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
        (Arg.var hp, Arg.var p1.1, Arg.var p2.1, ()) fun p =>
      deC64 .eq (Arg.var p.1) (Arg.imm 20) fun p1 =>
      Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm false, ()))
        (deC64 .eq (Arg.var p.1) (Arg.imm 2) fun p1 =>
        Expr.jnz (Arg.var p1.1)
          (deA64 (Arg.var hp) (Arg.imm 760) fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm true, ())))
          (deX32 (Arg.var rb) (Arg.imm 1) fun p1 =>
          Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
            (Arg.var hp, Arg.var p1.1, Arg.var ra, ()) fun p =>
          deC64 .eq (Arg.var p.1) (Arg.imm 20) fun p1 =>
          Expr.jnz (Arg.var p1.1) (Expr.ret (Arg.imm false, ()))
            (deC64 .eq (Arg.var p.1) (Arg.imm 2) fun p1 =>
            Expr.jnz (Arg.var p1.1)
              (deA64 (Arg.var hp) (Arg.imm 760) fun p =>
              Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1) (Expr.ret (Arg.imm true, ())))
              cont))))
      (Expr.ret (Arg.imm false, ())))
    (Expr.ret (Arg.imm false, ()))

private theorem denseEls_merge_wp (Γ : Env)
    (hElsLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h4 : FullHdr}
    {vs0 vs4 : ArrVals} {ra rb : BitVec 32} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [.bool]} {X : XPost} {cont : Expr Val Cont [.bool]}
    (st4 : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h4 vs4)
    (hws2_4 : vs4.work_stk2 = vs0.work_stk2)
    (hra_lt : ra.toNat < 2 * h4.cur_vars.toNat) (hrb_lt : rb.toNat < 2 * h4.cur_vars.toNat)
    (hrb_ra : LitEquiv (cnfOfClauses F_cur) rb.toNat ra.toNat)
    (hm4 : (Eq (h4.At hp) ⋆ ArrSet h4 sweepDenseElsArrs vs4 ⋆ R) m4)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' →
      ArrLensOk h' sweepDenseElsArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepDenseElsArrs → vs' a = vs0 a) →
      vs'.work_stk2 = vs0.work_stk2 →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepDenseElsArrs vs' ⋆ R) m' → Q (ok, ()) m')
    (hK : ∀ (h8 : FullHdr) (vs8 : ArrVals) (m8 : Mem 64),
      ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h8 vs8 →
      vs8.work_stk2 = vs0.work_stk2 →
      (Eq (h8.At hp) ⋆ ArrSet h8 sweepDenseElsArrs vs8 ⋆ R) m8 →
      wp Γ Q X cont m8) :
    wp Γ Q X (denseElsMergeAst hp ra rb cont) m4 := by
  have hrb1_lt : (rb ^^^ 1#32).toNat < 2 * h4.cur_vars.toNat := by
    rw [bv32_xor1_toNat]; exact els_xor1_lt hrb_lt
  have hra1_lt : (ra ^^^ 1#32).toNat < 2 * h4.cur_vars.toNat := by
    rw [bv32_xor1_toNat]; exact els_xor1_lt hra_lt
  unfold denseElsMergeAst
  refine els_call_substitute_literal hElsLit st4 hrb_lt hra_lt hrb_ra hm4
    fun ok1 h5 vs5 m5 st5 hws2_5 hfail1 hm5 => ?_
  have hws2_5' : vs5.work_stk2 = vs0.work_stk2 := hws2_5.trans hws2_4
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcv5 := st5.cur_vars.trans st4.cur_vars.symm
        refine els_call_substitute_literal hElsLit st5 (by rw [hcv5]; exact hrb1_lt)
          (by rw [hcv5]; exact hra1_lt)
          (by dsimp only
              rw [show (rb ^^^ 1 : BitVec 32).toNat = rb.toNat ^^^ 1 by grind,
                show (ra ^^^ 1 : BitVec 32).toNat = ra.toNat ^^^ 1 by grind]
              exact litEquiv_neg hrb_ra) hm5
          fun ok2 h6 vs6 m6 st6 hws2_6 hfail2 hm6 => ?_
        have hws2_6' : vs6.work_stk2 = vs0.work_stk2 := hws2_6.trans hws2_5'
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨hent1, hent2⟩ := els_litEquiv_entails_bin hrb_ra
              refine els_call_add_bin hAddBin sweepDenseElsArrs_nodup addBinArrs_sub_sweepDenseEls
                st6 (by dsimp only
                        rw [show (rb ||| 0 : BitVec 32).toNat = rb.toNat by grind,
                          show (ra ^^^ 1 : BitVec 32).toNat = ra.toNat ^^^ 1 by grind]
                        exact hent1) hm6
                fun r1 h7 vs7 m7 st7 hws2_7 hr1 hm7 => ?_
              have hws2_7' : vs7.work_stk2 = vs0.work_stk2 := hws2_7.trans hws2_6'
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact denseEls_ret (ok := false) st7 hws2_7' (fun _ => hr1 (by grind)) hm7 hQ
                · ftactic =>
                    refine denseEls_ret (ok := true) (elsState_set_oom st7 1#64) hws2_7'
                      (by simp) ?_ hQ
                    rw [← ArrSet.congr_hdr (h := h7) (h' := h7.set_oom 1#64) rfl]
                    simpa only [sep_assoc] using (by assumption :
                      (Eq ((h7.set_oom 1#64).toBytes.At hp) ⋆
                        (ArrSet h7 sweepDenseElsArrs vs7 ⋆ R)) _)
                · ftactic =>
                    refine els_call_add_bin hAddBin sweepDenseElsArrs_nodup
                      addBinArrs_sub_sweepDenseEls st7
                      (by dsimp only
                          rw [show (rb ^^^ 1 : BitVec 32).toNat = rb.toNat ^^^ 1 by grind]
                          exact hent2) hm7
                      fun r2 h8 vs8 m8 st8 hws2_8 hr2 hm8 => ?_
                    have hws2_8' : vs8.work_stk2 = vs0.work_stk2 := hws2_8.trans hws2_7'
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact denseEls_ret (ok := false) st8 hws2_8' (fun _ => hr2 (by grind))
                            hm8 hQ
                      · ftactic =>
                          refine denseEls_ret (ok := true) (elsState_set_oom st8 1#64) hws2_8'
                            (by simp) ?_ hQ
                          rw [← ArrSet.congr_hdr (h := h8) (h' := h8.set_oom 1#64) rfl]
                          simpa only [sep_assoc] using (by assumption :
                            (Eq ((h8.set_oom 1#64).toBytes.At hp) ⋆
                              (ArrSet h8 sweepDenseElsArrs vs8 ⋆ R)) _)
                      · ftactic => exact hK h8 vs8 m8 st8 hws2_8' hm8
          · ftactic =>
              have hokf : ok2 = false := by cases ok2 <;> first | rfl | contradiction
              exact denseEls_ret (ok := false) st6 hws2_6' (fun _ => hfail2 hokf) hm6 hQ
    · ftactic =>
        have hokf : ok1 = false := by cases ok1 <;> first | rfl | contradiction
        exact denseEls_ret (ok := false) st5 hws2_5' (fun _ => hfail1 hokf) hm5 hQ

/-! ## 3. `kissat_sweep_dense_substitute_wp` -/

/-- FrameCalc WP soundness proof for `kissat_sweep_dense_substitute`. -/
public theorem kissat_sweep_dense_substitute_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hElsLit : Γ.Has "kissat_sweep_substitute_literal" sweepElsLitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, sweepDenseElsSpec args m Q X →
      Func.wp Γ kissat_sweep_dense_substitute_body args m Q X := by
  rintro ⟨hp, neq, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinv0, hlen0, heqbuf, hrepr0, hm0, hQ⟩
  unfold Func.wp kissat_sweep_dense_substitute_body
  have hmv_lt := hb0.dense.max_vars_lt; unfold dimacsBound at hmv_lt
  have hcv_le := hb0.dense.cur_vars_le
  have hws2_len : vs0.work_stk2.length = 2 * h0.max_vars.toNat := hlen0 .work_stk2 (by decide)
  have hnlits : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  have st0 : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 h0 vs0 :=
    elsState_refl hb0 hinv0 hlen0 hrepr0
  have hm0' := denseEls_unpack_mem rfl hm0
  clear hm0
  -- Early-exit join point (`if (neq == 0u || h->inconsistent != 0ULL)`)
  refine wp_join_state0 (α := Unit) (fun _ mE => mE = m) ?_ ?_
  · rintro _ ⟨⟩ mE hmE; subst hmE; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm0_p := denseEls_pack_mem rfl (fun _ _ => rfl) hm0'
        refine denseEls_ret (ok := decide (h0.inconsistent = 0#64)) st0 rfl ?_ hm0_p hQ
        intro hfalse
        have hinc : h0.inconsistent ≠ 0#64 := by simpa [decide_eq_false_iff_not] using hfalse
        exact ⟨sweepDenseInvW_unsat_of_inconsistent st0.inv hinc, hinc⟩
  · intro _ hEarly
    sym =>
      fsteps_nogrp
      · ftactic => exact hEarly () m rfl
      · ftactic => exact hEarly () m rfl
      · ftactic =>
          -- Main loop (`while (ei < neq && h->oom == 0 && h->inconsistent == 0)`)
          refine wp_while_state1 (t := i64) (α := BitVec 64 × FullHdr × ArrVals)
            (fun s => s.1) (fun s => neq.toNat - s.1.toNat)
            (fun (ei, hL, vsL) mL =>
              ei.toNat ≤ neq.toNat ∧ vsL.work_stk2 = vs0.work_stk2 ∧
              ElsState sweepDenseElsArrs F0 F_cur h0 vs0 hL vsL ∧
              (Eq (hL.At hp) ⋆ array (t := i32) h0.work_stk2 vsL.work_stk2 ⋆
                array (t := i8) h0.values vsL.values ⋆ array (t := i32) h0.flags vsL.flags ⋆
                array (t := i32) h0.repr vsL.repr ⋆ ArrSet h0 denseElsRest vsL ⋆ R) mL) ?_ ?_
          · intro _ hLp
            sym =>
              fsteps_nogrp
              ftactic => exact hLp (0#64, h0, vs0) m ⟨Nat.zero_le _, rfl, st0, hm0'⟩
          · rintro _ ⟨ei, hL, vsL⟩ mL ⟨hei_le, hws2L, stL, hmL⟩ hLp
            rw [Blocks.get_here]; dsimp only
            have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
            have hcvL : hL.cur_vars = h0.cur_vars := stL.cur_vars
            have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
            have hvals_lenL : vsL.values.length = 2 * h0.max_vars.toNat := by
              rw [← hmvL]; exact stL.lens .values (by decide)
            have hfl_lenL : vsL.flags.length = h0.max_vars.toNat := by
              rw [← hmvL]; exact stL.lens .flags (by decide)
            have hrp_lenL : vsL.repr.length = 2 * h0.max_vars.toNat := by
              rw [← hmvL]; exact stL.lens .repr (by decide)
            have hws2_lenL : vsL.work_stk2.length = 2 * h0.max_vars.toNat := by
              rw [hws2L]; exact hws2_len
            -- Exit join point of the 3-way `&&` loop condition
            refine wp_join_state0 (α := Unit) (fun _ mE => mE = mL) ?_ ?_
            · rintro _ ⟨⟩ mE hmE; subst hmE; rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hinc : hL.inconsistent ≠ 0#64 := by assumption
                    have hmL_p := denseEls_pack_mem hcfgL (fun _ _ => rfl) hmL
                    exact denseEls_ret (ok := false) stL hws2L
                      (fun _ => ⟨sweepDenseInvW_unsat_of_inconsistent stL.inv hinc, hinc⟩)
                      hmL_p hQ
                · ftactic =>
                    have hmL_p := denseEls_pack_mem hcfgL (fun _ _ => rfl) hmL
                    refine els_call_dense_propagate hProp stL hmL_p
                      fun okP hP vsP mP stP hws2P hfail hmP => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact denseEls_ret (ok := okP) stP (hws2P.trans hws2L) hfail hmP hQ
            · intro _ hExit
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hei_lt : ei.toNat < neq.toNat := by omega
                    have hei1 : (ei + 1#64).toNat = ei.toNat + 1 := by
                      rw [BitVec.toNat_add]; simp; omega
                    have hneq_le := heqbuf.1
                    have hei2 : (ei <<< 1#64).toNat = 2 * ei.toNat :=
                      bv64_shl1_bv_toNat (by omega)
                    have hei2_1 : ((ei <<< 1#64) + 1#64).toNat = 2 * ei.toNat + 1 := by
                      rw [BitVec.toNat_add, hei2]; simp; omega
                    obtain ⟨ha_lt, hb_lt, hab_eqv⟩ := heqbuf.2 ei.toNat hei_lt
                    rw [← hws2L] at ha_lt hb_lt hab_eqv
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at ha_lt
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hb_lt
                    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                      Option.getD_some, Option.getD_some] at hab_eqv
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hLp (ei + 1#64, hL, vsL) mL (by dsimp only; omega)
                            ⟨by omega, hws2L, stL, hmL⟩
                      · ftactic =>
                          exact hLp (ei + 1#64, hL, vsL) mL (by dsimp only; omega)
                            ⟨by omega, hws2L, stL, hmL⟩
                      · ftactic =>
                          -- `ra = find(a)`, `rb = find(b)`
                          refine denseEls_call_cong_find hFind stL (by rw [hcvL]; exact ha_lt) hmL
                            fun ra0 rp1 m1 st1 _ hra0_lt ha_ra0 hm1 => ?_
                          have hws2_1 : ({ vsL with repr := rp1 }).work_stk2 = vs0.work_stk2 :=
                            hws2L
                          refine denseEls_call_cong_find hFind st1 (by rw [hcvL]; exact hb_lt) hm1
                            fun rb0 rp2 m2 st2 _ hrb0_lt hb_rb0 hm2 => ?_
                          let vs2 := { vsL with repr := rp2 }
                          have hst2 : ElsState sweepDenseElsArrs F0 F_cur h0 vs0 hL vs2 := st2
                          have hws2_2 : vs2.work_stk2 = vs0.work_stk2 := hws2L
                          have hrp2_len : rp2.length = 2 * h0.max_vars.toNat := by
                            rw [← hmvL]; exact hst2.lens .repr (by decide)
                          have hra0_rb0 : LitEquiv (cnfOfClauses F_cur) ra0.toNat rb0.toNat :=
                            litEquiv_trans (litEquiv_symm ha_ra0) (litEquiv_trans hab_eqv hb_rb0)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hLp (ei + 1#64, hL, vs2) m2 (by dsimp only; omega)
                                  ⟨by omega, hws2_2, hst2, hm2⟩
                            · ftactic =>
                                -- `ra0 == rb0 ^ 1` -> inconsistent
                                have hcontra : ra0.toNat = rb0.toNat ^^^ 1 := by
                                  have h : ra0 = rb0 ^^^ 1#32 := by assumption
                                  rw [h, bv32_xor1_toNat]
                                have huns : (cnfOfClauses F_cur).Unsat :=
                                  litEquiv_contra_unsat
                                    (litEquiv_symm (by rwa [hcontra] at hra0_rb0))
                                have stInc := elsState_set_inconsistent hst2 huns
                                refine denseEls_ret (ok := false) stInc hws2_2
                                  (fun _ => ⟨hst2.inv.witness.ext_sound.2 huns, by
                                    show (1#64 : BitVec 64) ≠ 0#64; decide⟩) ?_ hQ
                                exact denseEls_pack_mem stInc.frame.hdr.cfg
                                  (denseEls_rest_repr vsL rp2)
                                  (by simpa only [sep_assoc] using (by assumption :
                                    (Eq ((hL.set_inconsistent 1#64).toBytes.At hp) ⋆ _) _))
                            · ftactic =>
                                -- `if (rb < ra) swap(ra, rb)`
                                have hne_ab : ra0 ≠ rb0 := by assumption
                                have hne_xor : ra0 ≠ rb0 ^^^ 1#32 := by assumption
                                refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                                  (fun s => (s.1, s.2, ()))
                                  (fun (ra, rb) mS =>
                                    mS = m2 ∧ ra.toNat < rb.toNat ∧
                                    ra.toNat < 2 * hL.cur_vars.toNat ∧
                                    rb.toNat < 2 * hL.cur_vars.toNat ∧
                                    ra.toNat ≠ rb.toNat ^^^ 1 ∧
                                    LitEquiv (cnfOfClauses F_cur) rb.toNat ra.toNat) ?_ ?_
                                · rintro _ ⟨ra, rb⟩ mS ⟨hmS, hlt_ab, hra_lt, hrb_lt, hne_x, hrb_ra⟩
                                  subst mS; rw [Blocks.get_here]; dsimp only
                                  have hra_bd : ra.toNat < vsL.values.length := by
                                    rw [hcvL] at hra_lt; omega
                                  have hrb_bd : rb.toNat < vsL.values.length := by
                                    rw [hcvL] at hrb_lt; omega
                                  -- Load `va`, `vb` before `if (va != 0 && vb != 0)`
                                  sym => fsteps_nogrp; ftactic => {
                                  refine wp_join_state0 (α := Unit) (fun _ mV => mV = m2) ?_ ?_
                                  · rintro _ ⟨⟩ mV hmV; subst mV; rw [Blocks.get_here]
                                    have hra_d2 : (ra >>> 1#32).toNat < vsL.flags.length := by
                                      rw [denseEls_shr1_nat]; rw [hcvL] at hra_lt; omega
                                    have hrb_d2 : (rb >>> 1#32).toNat < vsL.flags.length := by
                                      rw [denseEls_shr1_nat]; rw [hcvL] at hrb_lt; omega
                                    have hrb1_lt : (rb ^^^ 1#32).toNat < 2 * hL.cur_vars.toNat := by
                                      rw [bv32_xor1_toNat]; exact els_xor1_lt hrb_lt
                                    have hra1_lt : (ra ^^^ 1#32).toNat < 2 * hL.cur_vars.toNat := by
                                      rw [bv32_xor1_toNat]; exact els_xor1_lt hra_lt
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          -- `va != 0`: assign unit `u = va > 0 ? rb : rb ^ 1`
                                          have hva_nz : vsL.values[ra.toNat]?.getD 0#8 ≠ 0#8 := by
                                            rw [List.getElem?_eq_getElem hra_bd, Option.getD_some]
                                            intro he
                                            exact (by assumption : ¬BitVec.signExtend 32
                                              (vsL.values[ra.toNat]'hra_bd) = 0#32)
                                              ((els_bv8_sext32_eq0_iff _).mpr he)
                                          obtain ⟨hpos_u, hneg_u⟩ :=
                                            els_unit_of_val hst2.inv hra_lt
                                              (litEquiv_symm hrb_ra) hva_nz
                                          refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                            (fun u => (u, ()))
                                            (fun u mU => mU = m2 ∧ u.toNat < 2 * hL.cur_vars.toNat ∧
                                              (cnfOfClauses F_cur).EntailsClause
                                                (cnfClause [u.toNat])) ?_ ?_
                                          · rintro _ u mU ⟨hmU, hu_lt, hu_ent⟩
                                            subst mU; rw [Blocks.get_here]; dsimp only
                                            have hm2_p := denseEls_pack_mem hcfgL
                                              (denseEls_rest_repr vsL rp2) hm2
                                            refine els_call_assign_unit hUnit
                                              sweepDenseElsArrs_nodup
                                              assignUnitArrs_sub_sweepDenseEls hst2 hu_lt hu_ent
                                              hm2_p fun okU hU vsU mU' stU _ hws2U hfail hmU' => ?_
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact hLp (ei + 1#64, hU, vsU) mU'
                                                    (by dsimp only; omega)
                                                    ⟨by omega, hws2U.trans hws2_2, stU,
                                                     denseEls_unpack_mem stU.frame.hdr.cfg hmU'⟩
                                              · ftactic =>
                                                  have hokf : okU = false := by
                                                    cases okU <;> first | rfl | contradiction
                                                  exact denseEls_ret (ok := false) stU
                                                    (hws2U.trans hws2_2) (fun _ => hfail hokf)
                                                    hmU' hQ
                                          · intro _ hJu
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hslt : BitVec.slt 0#32
                                                      (BitVec.signExtend 32
                                                        (vsL.values[ra.toNat]?.getD 0#8)) =
                                                      true := by
                                                    rw [List.getElem?_eq_getElem hra_bd,
                                                      Option.getD_some]
                                                    exact (by assumption)
                                                  exact ⟨rfl, hrb_lt, hpos_u hslt⟩
                                              · ftactic =>
                                                  have hslt : BitVec.slt 0#32
                                                      (BitVec.signExtend 32
                                                        (vsL.values[ra.toNat]?.getD 0#8)) =
                                                      false := by
                                                    rw [List.getElem?_eq_getElem hra_bd,
                                                      Option.getD_some]
                                                    exact (by assumption)
                                                  exact ⟨rfl,
                                                    by rw [denseEls_xor1_nat]
                                                       exact els_xor1_lt hrb_lt,
                                                    by rw [denseEls_xor1_nat]; exact hneg_u hslt⟩
                                      · ftactic =>
                                          -- `vb != 0`: assign unit `u = vb > 0 ? ra : ra ^ 1`
                                          have hvb_nz : vsL.values[rb.toNat]?.getD 0#8 ≠ 0#8 := by
                                            rw [List.getElem?_eq_getElem hrb_bd, Option.getD_some]
                                            intro he
                                            exact (by assumption : ¬BitVec.signExtend 32
                                              (vsL.values[rb.toNat]'hrb_bd) = 0#32)
                                              ((els_bv8_sext32_eq0_iff _).mpr he)
                                          obtain ⟨hpos_u, hneg_u⟩ :=
                                            els_unit_of_val hst2.inv hrb_lt hrb_ra hvb_nz
                                          refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                            (fun u => (u, ()))
                                            (fun u mU => mU = m2 ∧ u.toNat < 2 * hL.cur_vars.toNat ∧
                                              (cnfOfClauses F_cur).EntailsClause
                                                (cnfClause [u.toNat])) ?_ ?_
                                          · rintro _ u mU ⟨hmU, hu_lt, hu_ent⟩
                                            subst mU; rw [Blocks.get_here]; dsimp only
                                            have hm2_p := denseEls_pack_mem hcfgL
                                              (denseEls_rest_repr vsL rp2) hm2
                                            refine els_call_assign_unit hUnit
                                              sweepDenseElsArrs_nodup
                                              assignUnitArrs_sub_sweepDenseEls hst2 hu_lt hu_ent
                                              hm2_p fun okU hU vsU mU' stU _ hws2U hfail hmU' => ?_
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact hLp (ei + 1#64, hU, vsU) mU'
                                                    (by dsimp only; omega)
                                                    ⟨by omega, hws2U.trans hws2_2, stU,
                                                     denseEls_unpack_mem stU.frame.hdr.cfg hmU'⟩
                                              · ftactic =>
                                                  have hokf : okU = false := by
                                                    cases okU <;> first | rfl | contradiction
                                                  exact denseEls_ret (ok := false) stU
                                                    (hws2U.trans hws2_2) (fun _ => hfail hokf)
                                                    hmU' hQ
                                          · intro _ hJu
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hslt : BitVec.slt 0#32
                                                      (BitVec.signExtend 32
                                                        (vsL.values[rb.toNat]?.getD 0#8)) =
                                                      true := by
                                                    rw [List.getElem?_eq_getElem hrb_bd,
                                                      Option.getD_some]
                                                    exact (by assumption)
                                                  exact ⟨rfl, hra_lt, hpos_u hslt⟩
                                              · ftactic =>
                                                  have hslt : BitVec.slt 0#32
                                                      (BitVec.signExtend 32
                                                        (vsL.values[rb.toNat]?.getD 0#8)) =
                                                      false := by
                                                    rw [List.getElem?_eq_getElem hrb_bd,
                                                      Option.getD_some]
                                                    exact (by assumption)
                                                  exact ⟨rfl,
                                                    by rw [denseEls_xor1_nat]
                                                       exact els_xor1_lt hra_lt,
                                                    by rw [denseEls_xor1_nat]; exact hneg_u hslt⟩
                                      · ftactic =>
                                          exact hLp (ei + 1#64, hL, vs2) m2 (by dsimp only; omega)
                                            ⟨by omega, hws2_2, hst2, hm2⟩
                                      · ftactic =>
                                          exact hLp (ei + 1#64, hL, vs2) m2 (by dsimp only; omega)
                                            ⟨by omega, hws2_2, hst2, hm2⟩
                                      · ftactic =>
                                          rename_i _ rp3 rp3_h _ _ _ rp4 rp4_h _ _ _ fl4 fl4_h
                                            _ _ m4 hm4
                                          have hrp4_eq : rp4 = (rp2.set rb.toNat ra).set
                                              (rb.toNat ^^^ 1) (ra ^^^ 1#32) := by
                                            rw [rp4_h, rp3_h, bv32_xor1_toNat]
                                          have hrepr4 : CongReprInv F_cur
                                              (2 * hL.cur_vars.toNat) rp4 := by
                                            rw [hrp4_eq]
                                            exact congReprInv_bind_pair hst2.repr (by omega)
                                              hra_lt hrb_lt hlt_ab hne_x hrb_ra
                                          have hfl4_len : fl4.length = hL.max_vars.toNat := by
                                            rw [fl4_h, List.length_set, hmvL]; exact hfl_lenL
                                          have hrp4_len : rp4.length =
                                              2 * hL.max_vars.toNat := by
                                            rw [hrp4_eq, List.length_set, List.length_set,
                                              hmvL]; exact hrp2_len
                                          let h4 := hL.set_sweep_cnt (hL.sweep_cnt + 1#64)
                                          let vs4 : ArrVals :=
                                            { vs2 with flags := fl4, repr := rp4 }
                                          have st4 : ElsState sweepDenseElsArrs F0 F_cur h0
                                              vs0 h4 vs4 :=
                                            elsState_set_sweep_flags_repr hst2 (by decide)
                                              (by decide) (hL.sweep_cnt + 1#64) hfl4_len
                                              hrp4_len hrepr4
                                          have hm4_p : (Eq (h4.At hp) ⋆
                                              ArrSet h4 sweepDenseElsArrs vs4 ⋆ R) m4 :=
                                            denseEls_pack_mem (vsR := { vsL with repr := rp1 })
                                              st4.frame.hdr.cfg
                                              (denseEls_rest_fl_repr { vsL with repr := rp1 } fl4
                                                rp4)
                                              (by dsimp only [vs4, vs2]
                                                  simpa only [h4, sep_assoc] using hm4)
                                          exact denseEls_merge_wp Γ hElsLit hAddBin st4 hws2_2
                                            hra_lt hrb_lt hrb_ra hm4_p hQ
                                            fun h8 vs8 m8 st8 hws2_8 hm8 => by
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact hLp (ei + 1#64, h8, vs8) m8
                                                    (by dsimp only; omega)
                                                    ⟨by omega, hws2_8, st8,
                                                     denseEls_unpack_mem st8.frame.hdr.cfg hm8⟩
                                  · intro _ hJv
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          -- `va != 0 && vb != 0 && va != vb`: inconsistent!
                                          have hva_nz : vsL.values[ra.toNat]?.getD 0#8 ≠ 0#8 := by
                                            rw [List.getElem?_eq_getElem hra_bd, Option.getD_some]
                                            intro he
                                            exact (by assumption : ¬BitVec.signExtend 32
                                              (vsL.values[ra.toNat]'hra_bd) = 0#32)
                                              ((els_bv8_sext32_eq0_iff _).mpr he)
                                          have hvb_nz : vsL.values[rb.toNat]?.getD 0#8 ≠ 0#8 := by
                                            rw [List.getElem?_eq_getElem hrb_bd, Option.getD_some]
                                            intro he
                                            exact (by assumption : ¬BitVec.signExtend 32
                                              (vsL.values[rb.toNat]'hrb_bd) = 0#32)
                                              ((els_bv8_sext32_eq0_iff _).mpr he)
                                          have hne_v : vsL.values[ra.toNat]?.getD 0#8 ≠
                                              vsL.values[rb.toNat]?.getD 0#8 := by
                                            rw [List.getElem?_eq_getElem hra_bd,
                                              List.getElem?_eq_getElem hrb_bd, Option.getD_some,
                                              Option.getD_some]
                                            intro he
                                            exact (by assumption : ¬BitVec.signExtend 32
                                              (vsL.values[ra.toNat]'hra_bd) = BitVec.signExtend 32
                                              (vsL.values[rb.toNat]'hrb_bd))
                                              ((denseEls_sext32_eq_iff _ _).mpr he)
                                          have huns := els_vals_contra hst2.inv hra_lt hrb_lt
                                            (litEquiv_symm hrb_ra) hva_nz hvb_nz hne_v
                                          have stInc := elsState_set_inconsistent hst2 huns
                                          refine denseEls_ret (ok := false) stInc hws2_2
                                            (fun _ => ⟨hst2.inv.witness.ext_sound.2 huns, by
                                              show (1#64 : BitVec 64) ≠ 0#64; decide⟩) ?_ hQ
                                          exact denseEls_pack_mem stInc.frame.hdr.cfg
                                            (denseEls_rest_repr vsL rp2)
                                            (by simpa only [sep_assoc] using (by assumption :
                                              (Eq ((hL.set_inconsistent 1#64).toBytes.At hp) ⋆ _)
                                                _))
                                      · ftactic =>
                                          exact hLp (ei + 1#64, hL, vs2) m2 (by dsimp only; omega)
                                            ⟨by omega, hws2_2, hst2, hm2⟩
                                      · ftactic => exact hJv () m2 rfl
                                      · ftactic => exact hJv () m2 rfl }
                                · intro _ hJsw
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hlt : rb0.toNat < ra0.toNat := by assumption
                                        have hne' : rb0.toNat ≠ ra0.toNat ^^^ 1 := by
                                          intro he
                                          have h1 : rb0 = ra0 ^^^ 1#32 :=
                                            BitVec.eq_of_toNat_eq (by
                                              rw [bv32_xor1_toNat]; exact he)
                                          exact hne_xor (by
                                            rw [h1, BitVec.xor_assoc, BitVec.xor_self,
                                              BitVec.xor_zero])
                                        exact hJsw (rb0, ra0) m2
                                          ⟨rfl, hlt, hrb0_lt, hra0_lt, hne', hra0_rb0⟩
                                    · ftactic =>
                                        have hlt : ra0.toNat < rb0.toNat := by
                                          have hle : ¬rb0.toNat < ra0.toNat := by assumption
                                          have hne : ra0.toNat ≠ rb0.toNat := fun h =>
                                            hne_ab (BitVec.eq_of_toNat_eq h)
                                          omega
                                        have hne' : ra0.toNat ≠ rb0.toNat ^^^ 1 := by
                                          intro he; apply hne_xor
                                          apply BitVec.eq_of_toNat_eq
                                          rw [bv32_xor1_toNat]; exact he
                                        exact hJsw (ra0, rb0) m2
                                          ⟨rfl, hlt, hra0_lt, hrb0_lt, hne',
                                           litEquiv_symm hra0_rb0⟩
                · ftactic => exact hExit () mL rfl
                · ftactic => exact hExit () mL rfl
                · ftactic => exact hExit () mL rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
