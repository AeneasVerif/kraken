/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Memory & Stepper Helpers for `kissat_walk_pick_literal`
(`Proofs.Walk.PickHelpers`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk

/-- Unfolded `7`-array memory predicate for `kissat_walk_pick_literal` with `work_stk2`
presented as `array64` (`max_vars` `u64` elements). -/
public abbrev PickMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wk1 : List (BitVec 32)) (wk2_64 : List (BitVec 64)) (scr : List (BitVec 32))
    (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.scratch_buf scr ⋆ R) m

/-- Variant of `PickMem` exposing `scratch_buf[0 ..< 2200)` as `array64` (`1100` `u64`s). -/
public abbrev PickTblMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wk1 : List (BitVec 32)) (wk2_64 tbl : List (BitVec 64)) (scr_tail : List (BitVec 32))
    (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
    array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array64 h.scratch_buf tbl ⋆ array (t := i32) (h.scratch_buf + 8800#64) scr_tail ⋆ R) m

public theorem pick_scr_pack {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)} {m : Mem 64}
    (hle : 2200 ≤ scr.length) (hm : PickMem h hp vs R wk1 wk2_64 scr m) :
    PickTblMem h hp vs R wk1 wk2_64 (packU32ToU64 (scr.take 2200)) (scr.drop 2200) m := by
  have hsp := array_i32_split_at h.scratch_buf scr 2200 hle
  have hpk := array_i32_eq_array64_pack h.scratch_buf (scr.take 2200)
    (by rw [List.length_take_of_le hle])
  have h4 : BitVec.ofNat 64 (4 * 2200) = 8800#64 := rfl
  rw [h4] at hsp
  unfold PickMem at hm
  rw [hsp, hpk] at hm
  unfold PickTblMem
  exact by framecalc using hm

public theorem pick_scr_unpack {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 tbl : List (BitVec 64)} {scr_tail : List (BitVec 32)}
    {m : Mem 64}
    (htbl : tbl.length = 1100) (hexp : (tbl[1080]?.getD 0#64).toNat ≤ 1080)
    (htail : scr_tail.length = vs.scratch_buf.length - 2200)
    (hcap : 2200 ≤ vs.scratch_buf.length)
    (hm : PickTblMem h hp vs R wk1 wk2_64 tbl scr_tail m) :
    ∃ scr', scr'.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr' ∧
      PickMem h hp vs R wk1 wk2_64 scr' m := by
  let scr' := unpackU64ToU32 tbl ++ scr_tail
  have hlen_un : (unpackU64ToU32 tbl).length = 2200 := by
    rw [unpackU64ToU32_length]; omega
  have hlen' : scr'.length = vs.scratch_buf.length := by
    simp only [scr', List.length_append, hlen_un, htail]; omega
  have hexp' : WalkTblExpsOk scr' := walkTblExpsOk_unpackU64ToU32 (by omega) hexp
  have h64 := array64_eq_array_i32_unpack h.scratch_buf tbl
  have hun := (array_isArray i32 4 rfl).append h.scratch_buf (unpackU64ToU32 tbl) scr_tail
  rw [hlen_un] at hun
  have h4 : BitVec.ofNat 64 (4 * 2200) = 8800#64 := rfl
  change array (t := i32) h.scratch_buf scr' =
    (array (t := i32) h.scratch_buf (unpackU64ToU32 tbl) ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 2200)) scr_tail) at hun
  rw [h4] at hun
  unfold PickTblMem at hm
  rw [h64] at hm
  have hm' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆
      array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf scr' ⋆ R) m := by
    rw [hun]
    exact by framecalc using hm
  exact ⟨scr', hlen', hexp', hm'⟩

public theorem pick_ret_apply {h : FullHdr} {hp r : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hwk2_cap : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hwk1 : wk1.length = vs.work_stk1.length)
    (hwk2 : wk2_64.length = h.max_vars.toNat)
    (hscr : scr.length = vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hQ : ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wk1'.length = vs.work_stk1.length → wk2'.length = vs.work_stk2.length →
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      (Eq (h.At hp) ⋆
        ArrSet h walkPickArrs
          (((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr') ⋆
        R) m' → Q (r, ()) m') :
    Q (r, ()) m := by
  have h64 := array64_eq_array_i32_unpack h.work_stk2 wk2_64
  unfold PickMem at hm
  rw [h64] at hm
  refine hQ wk1 (unpackU64ToU32 wk2_64) scr r m hwk1
    (by rw [unpackU64ToU32_length]; omega) hscr hexps ?_
  simp only [walkPickArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  exact by framecalc using hm

public theorem pick_call_break_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp ncl : BitVec 64} {not_lit : BitVec 32} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
    {scr : List (BitVec 32)} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont [i64]}
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec)
    (hmx : h.max_vars.toNat < 2 * dimacsBound)
    (hsc : h.scratch_cap.toNat < dimacsBound)
    (htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hscr_cap : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr_len : scr.length = vs.scratch_buf.length)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hcont : ∀ b m', PickMem h hp vs R wk1 wk2_64 scr m' → wp Γ Q X (cont (b, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "kissat_walk_break_value"
      (Arg.var hp, Arg.var not_lit, Arg.var ncl, ()) cont) m := by
  refine wp_call_of_spec _ _ (hBreak (hp, not_lit, ncl, ()) _ _ _ ?_)
  let vs_b := vs.set .scratch_buf scr
  let R_b : Mem 64 → Prop :=
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.work_stk1 wk1 ⋆ array64 h.work_stk2 wk2_64 ⋆ R
  refine ⟨h, vs_b, R_b, hmx, hsc, ?_, ?_, ?_⟩
  · intro a ha
    rcases (by simpa [walkBreakArrs] using ha :
        a = .tarjan_mark ∨ a = .tarjan_reach ∨ a = .scratch_buf) with rfl | rfl | rfl
    · dsimp only [vs_b, ArrVals.set, ArrVals.get, expectedArrLen]; exact htmk_len
    · dsimp only [vs_b, ArrVals.set, ArrVals.get, expectedArrLen]; exact htrc_len
    · dsimp only [vs_b, ArrVals.set, ArrVals.get, expectedArrLen]
      exact hscr_len.trans hscr_cap
  · simp only [walkBreakArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, vs_b, R_b]
    unfold PickMem at hm
    exact by framecalc using hm
  · intro b m' hm'
    simp only [walkBreakArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, vs_b, R_b]
      at hm'
    have hm_orig : PickMem h hp vs R wk1 wk2_64 scr m' := by
      unfold PickMem; exact by framecalc using hm'
    exact hcont b m' hm_orig

public theorem pick_tbl_load_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {b : BitVec 32} {cont : Val i64 → Expr Val Cont [i64]}
    (hscr_le : 2200 ≤ scr.length) (hb_lt : b.toNat < 1100)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hcont : ∀ ld, wp Γ Q X (cont ld) m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var b, ()) } fun p =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.fst, Arg.imm 8, ()) } fun p1 =>
       Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.scratch_buf, Arg.var p1.fst, ()) } fun p2 =>
       Expr.load i64 (Arg.var p2.fst) cont) m := by
  let tbl := packU32ToU64 (scr.take 2200)
  have hm_t : PickTblMem h hp vs R wk1 wk2_64 tbl (scr.drop 2200) m := pick_scr_pack hscr_le hm
  clear hm
  unfold PickTblMem at hm_t
  have hbw := b.isLt
  have htbl_len : tbl.length = 1100 := by
    dsimp only [tbl]; rw [packU32ToU64_length, List.length_take_of_le hscr_le]
  have hidx1 : (b.setWidth 64).toNat < tbl.length := by rw [htbl_len]; bv_omega
  have hidx2 : ((b.setWidth 64 * 8#64).toNat / 8) < tbl.length := by rw [htbl_len]; bv_omega
  have hidx3 : b.toNat < tbl.length := by rw [htbl_len]; omega
  sym =>
    fsteps_nogrp
    ftactic => exact hcont _

/-- C0 AST of RNG state step `r__ = tbl[1082] * ... + ...; tbl[1082] = r__`. -/
public noncomputable abbrev pickRngStepExpr (scr : Val i64) (cont : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.imm 1082, Arg.imm 8, ()) } fun p1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var scr, Arg.var p1.fst, ()) } fun p2 =>
  Expr.load i64 (Arg.var p2.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var ld, Arg.imm 6364136223846793005, ()) } fun p3 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var p3.fst, Arg.imm 1442695040888963407, ()) } fun p4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.imm 1082, Arg.imm 8, ()) } fun p5 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var scr, Arg.var p5.fst, ()) } fun p6 =>
  Expr.store (Arg.var p4.fst) (Arg.var p6.fst) (cont p4.fst)

public theorem pick_rng_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)} {scr : List (BitVec 32)}
    {m : Mem 64} {cont : Val i64 → Expr Val Cont [i64]}
    (hscr_len : scr.length = vs.scratch_buf.length)
    (hcap : 2200 ≤ vs.scratch_buf.length)
    (hexps : WalkTblExpsOk scr)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hcont : ∀ r__ scr' m', scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      PickMem h hp vs R wk1 wk2_64 scr' m' → wp Γ Q X (cont r__) m') :
    wp Γ Q X (pickRngStepExpr h.scratch_buf cont) m := by
  have hle : 2200 ≤ scr.length := by omega
  let tbl := packU32ToU64 (scr.take 2200)
  have hm_t : PickTblMem h hp vs R wk1 wk2_64 tbl (scr.drop 2200) m := pick_scr_pack hle hm
  clear hm
  unfold PickTblMem at hm_t
  have htbl_len : tbl.length = 1100 := by
    dsimp only [tbl]; rw [packU32ToU64_length, List.length_take_of_le hle]
  have h1082 : (1082#64 : BitVec 64).toNat < tbl.length := by
    simp only [BitVec.toNat_ofNat]; omega
  have h1082_b : (1082#64 * 8#64).toNat / 8 < tbl.length := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have h1080 : (tbl[1080]?.getD 0#64).toNat ≤ 1080 :=
    walkTblExpsOk_to_tbl1080 hexps hle
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk1 hpk_eq hpk_len hm'
      have hexp' : (pk1[1080]?.getD 0#64).toNat ≤ 1080 := by
        rw [hpk_eq, List.getElem?_set_ne (by decide)]; exact h1080
      obtain ⟨scr', hscr', hexps', hm''⟩ := pick_scr_unpack (m := m') (tbl := pk1)
        (scr_tail := scr.drop 2200) (htbl := by omega) hexp'
        (htail := by simp only [List.length_drop, hscr_len]) hcap
        (by unfold PickTblMem; exact by framecalc using hm')
      exact hcont (tbl[1082] * 6364136223846793005#64 + 1442695040888963407#64)
        scr' m' hscr' hexps' hm''

end LeanQbe.T.Examples.Kissat.Proofs.Walk
