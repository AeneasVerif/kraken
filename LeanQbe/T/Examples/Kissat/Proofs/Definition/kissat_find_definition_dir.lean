/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_extract_and_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_shrink_and_shuffle
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_dir
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcCallees
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kissat_find_definition_dir`
(`Proofs.Definition.kissat_find_definition_dir`)

Proves `kissat_find_definition_dir_wp`, certifying `Spec.Definition.findDefinitionDirSpec` with
full semantic soundness: unit literals committed directly via `kissat_assign_at_level` (or
`h->inconsistent = 1ULL` on falsified unit) are proved semantically entailed by the ghost formula
`F` from `DefK6CoreUnsat` + `DefK6MaskCoversCore` + `DefK6OrigMapped` (+ `DefK6OrigSubset` after
`shrink_and_shuffle`), or from `DefK6TrivOk` on trivial exit (`ext_st = 2`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 1. Semantic Unit-Entailment Lemmas (`FdCoreSound`) -/

/-- Semantic soundness of the core mask in `scr[m8PosMask .. 4130)`: an all-zero positive mask
entails unit `[2 * v + 1]`, and an all-zero negative mask entails unit `[2 * v]`. -/
private def FdCoreSound (Fg : List (List Nat)) (scr : List (BitVec 32)) (v : Nat) : Prop :=
  ((∀ mi < 64, scr[m8PosMask + mi]?.getD 0#32 = 0#32) →
    (cnfOfClauses Fg).EntailsClause (cnfClause [2 * v + 1])) ∧
  ((∀ mi < 64, scr[m8NegMask + mi]?.getD 0#32 = 0#32) →
    (cnfOfClauses Fg).EntailsClause (cnfClause [2 * v]))

private theorem fd_evalLitVal_eq_true_iff (α : Nat → Bool) (l : Nat) :
    evalLitVal α l = true ↔ α (litVar l) = !litSign l := by
  unfold evalLitVal; cases α (litVar l) <;> cases litSign l <;> decide

private theorem fd_evalLitVal_map (α : Nat → Bool) (exp : Nat → Nat) (kl l : Nat)
    (heq : 2 * exp (kl / 2) + kl % 2 = l) :
    evalLitVal (fun lv => α (exp lv)) kl = evalLitVal α l := by
  unfold evalLitVal litVar litSign
  have hd : l / 2 = exp (kl / 2) := by omega
  have hm : l % 2 = kl % 2 := by omega
  rw [hd, hm]

private theorem fd_coreSound_of_triv {Fg : List (List Nat)} {ar scr0 scr : List (BitVec 32)}
    {cv v np nn : Nat}
    (hpos : ∀ i < np, DefEntryOk Fg ar cv (2 * v) (scr0[i]?.getD 0#32))
    (hneg : ∀ j < nn, DefEntryOk Fg ar cv (2 * v + 1) (scr0[m8NegOff + j]?.getD 0#32))
    (htriv : DefK6TrivOk ar scr0 scr v np nn) :
    FdCoreSound Fg scr v := by
  refine ⟨fun hpos0 => ?_, fun hneg0 => ?_⟩
  · obtain ⟨j, hj, hnbin, hall⟩ := htriv.1 hpos0
    have hent := (hneg j hj).2
    rw [ite_eq_right (Classical.not_not.mpr hnbin)] at hent
    rw [CNF.entails_clause_def] at hent ⊢
    intro α hsat
    obtain ⟨l, hl_mem, hl_sat⟩ := (clause_sat_cnfClause_iff α _).mp (hent α hsat)
    rw [hall l hl_mem] at hl_sat
    exact (sat_cnfClause_singleton α _).mpr hl_sat
  · obtain ⟨i, hi, hnbin, hall⟩ := htriv.2 hneg0
    have hent := (hpos i hi).2
    rw [ite_eq_right (Classical.not_not.mpr hnbin)] at hent
    rw [CNF.entails_clause_def] at hent ⊢
    intro α hsat
    obtain ⟨l, hl_mem, hl_sat⟩ := (clause_sat_cnfClause_iff α _).mp (hent α hsat)
    rw [hall l hl_mem] at hl_sat
    exact (sat_cnfClause_singleton α _).mpr hl_sat

private theorem fd_coreSound_of_core {Fg : List (List Nat)} {ar scr0 scr : List (BitVec 32)}
    {cv v np nn : Nat} {exp : Nat → Nat}
    (hpos : ∀ i < np, DefEntryOk Fg ar cv (2 * v) (scr0[i]?.getD 0#32))
    (hneg : ∀ j < nn, DefEntryOk Fg ar cv (2 * v + 1) (scr0[m8NegOff + j]?.getD 0#32))
    (hcu : DefK6CoreUnsat scr) (hcov : DefK6MaskCoversCore scr)
    (hmap : DefK6OrigMapped ar scr0 v np nn exp scr) :
    FdCoreSound Fg scr v := by
  refine ⟨fun hpos0 => ?_, fun hneg0 => ?_⟩
  · rw [CNF.entails_clause_def]
    intro α hsat
    refine (sat_cnfClause_singleton α _).mpr ((fd_evalLitVal_eq_true_iff α _).mp ?_)
    cases hval : evalLitVal α (2 * v + 1)
    · exfalso
      refine hcu (fun lv => α (exp lv)) fun cid hcid hcore => ?_
      obtain ⟨hidx_lt, hnz⟩ := hcov cid hcid hcore
      obtain ⟨hside, _, hnn_idx, hcm⟩ := hmap cid hcid
      have hs1 : dk6Aux scr cid / 2048 = 1 := by
        rcases hside with h0 | h1
        · rw [ite_eq_left h0] at hnz
          exact absurd (hpos0 (dk6Aux scr cid % 2048 / 32) (by omega)) hnz
        · exact h1
      have hne0 : dk6Aux scr cid / 2048 ≠ 0 := by omega
      have hj : dk6Aux scr cid % 2048 < nn := hnn_idx hs1
      have hent := (hneg _ hj).2
      rw [ite_eq_right hne0] at hcm
      by_cases hbin : (scr0[m8NegOff + dk6Aux scr cid % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at hcm hent
        obtain ⟨hsz1, hl_eq⟩ := hcm
        have hc := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hsat)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        obtain ⟨l, rfl | rfl, hl_sat⟩ := hc
        · have ht := (fd_evalLitVal_eq_true_iff α _).mpr hl_sat; rw [hval] at ht; cases ht
        · exact ⟨0, by omega, by
            rw [fd_evalLitVal_map α exp _ _ hl_eq]
            exact (fd_evalLitVal_eq_true_iff α _).mpr hl_sat⟩
      · rw [ite_eq_right hbin] at hcm hent
        obtain ⟨l, hl_mem, hl_sat⟩ :=
          (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hsat)
        rcases hcm l hl_mem with rfl | ⟨k, hk, hl_eq⟩
        · rw [ite_eq_right hne0] at hl_sat
          have ht := (fd_evalLitVal_eq_true_iff α _).mpr hl_sat; rw [hval] at ht; cases ht
        · exact ⟨k, hk, by
            rw [fd_evalLitVal_map α exp _ _ hl_eq]
            exact (fd_evalLitVal_eq_true_iff α _).mpr hl_sat⟩
    · rfl
  · rw [CNF.entails_clause_def]
    intro α hsat
    refine (sat_cnfClause_singleton α _).mpr ((fd_evalLitVal_eq_true_iff α _).mp ?_)
    cases hval : evalLitVal α (2 * v)
    · exfalso
      refine hcu (fun lv => α (exp lv)) fun cid hcid hcore => ?_
      obtain ⟨hidx_lt, hnz⟩ := hcov cid hcid hcore
      obtain ⟨hside, hnp_idx, _, hcm⟩ := hmap cid hcid
      have hs0 : dk6Aux scr cid / 2048 = 0 := by
        rcases hside with h0 | h1
        · exact h0
        · have hne0 : dk6Aux scr cid / 2048 ≠ 0 := by omega
          rw [ite_eq_right hne0] at hnz
          exact absurd (hneg0 (dk6Aux scr cid % 2048 / 32) (by omega)) hnz
      have hi : dk6Aux scr cid % 2048 < np := hnp_idx hs0
      have hent := (hpos _ hi).2
      rw [ite_eq_left hs0] at hcm
      by_cases hbin : (scr0[dk6Aux scr cid % 2048]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hbin] at hcm hent
        obtain ⟨hsz1, hl_eq⟩ := hcm
        have hc := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hsat)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        obtain ⟨l, rfl | rfl, hl_sat⟩ := hc
        · have ht := (fd_evalLitVal_eq_true_iff α _).mpr hl_sat; rw [hval] at ht; cases ht
        · exact ⟨0, by omega, by
            rw [fd_evalLitVal_map α exp _ _ hl_eq]
            exact (fd_evalLitVal_eq_true_iff α _).mpr hl_sat⟩
      · rw [ite_eq_right hbin] at hcm hent
        obtain ⟨l, hl_mem, hl_sat⟩ :=
          (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hsat)
        rcases hcm l hl_mem with rfl | ⟨k, hk, hl_eq⟩
        · rw [ite_eq_left hs0] at hl_sat
          have ht := (fd_evalLitVal_eq_true_iff α _).mpr hl_sat; rw [hval] at ht; cases ht
        · exact ⟨k, hk, by
            rw [fd_evalLitVal_map α exp _ _ hl_eq]
            exact (fd_evalLitVal_eq_true_iff α _).mpr hl_sat⟩
    · rfl

/-! ## 2. Frame & Exit Helpers -/

private theorem fd_exit {Fg : List (List Nat)}
    {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hext : DefUnitExt Fg false (h, vs) (h', vs'))
    (htmk : TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat)
    (hpres : ∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hhi : ∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m')
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h, vs) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' → Q () m') :
    Q () m' :=
  hQ h' vs' m' hext htmk
    (fun i hi => hpres i (by unfold m8PosMask m8NegOff at *; omega))
    (fun j hj => hpres (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega))
    hhi hm'

private theorem fd_clear4130_exit {Fg : List (List Nat)}
    {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {np nn : BitVec 32}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post []}
    (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hlen1 : DefArrLensOk h1 defUnitArrs vs1)
    (hext1 : DefUnitExt Fg false (h0, vs0) (h1, vs1))
    (htmk1 : TmkZeroArr vs1.tarjan_mark h0.cur_vars.toNat)
    (hpres1 : ∀ i < m8PosMask, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hhi1 : ∀ i, 4132 ≤ i → i < fkhInitCnt → vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hm2 : (Eq (h1.At hp) ⋆
      array (t := i32) h1.scratch_buf ((vs1.scratch_buf.set 4130 0#32).set 4131 0#32) ⋆
      ArrSet h1 unitNonScrArrs vs1 ⋆ R) m2)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs0.scratch_buf[m8NegOff + j]?) →
      (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' → Q () m') :
    Q () m2 := by
  let scr2 := (vs1.scratch_buf.set 4130 0#32).set 4131 0#32
  let vs2 : ArrVals := { vs1 with scratch_buf := scr2 }
  have hscr1_len : vs1.scratch_buf.length = h1.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  have hscr2_len : scr2.length = h1.scratch_cap.toNat := by simp [scr2, hscr1_len]
  have hpres12 : ∀ i < m8PosMask, scr2[i]? = vs1.scratch_buf[i]? := fun i hi => by
    dsimp only [scr2]
    rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
      List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
  have hhi12 : ∀ i, 4132 ≤ i → i < fkhInitCnt → scr2[i]? = vs1.scratch_buf[i]? :=
    fun i hlo hup => by
      dsimp only [scr2]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hrest2 : ArrSet h1 unitNonScrArrs vs2 = ArrSet h1 unitNonScrArrs vs1 :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  refine fd_exit hnp hnn
    (DefUnitExt.tail hext1 (defUnitStep_scr_only hlen1 hscr2_len))
    htmk1 (fun i hi => (hpres12 i hi).trans (hpres1 i hi))
    (fun i hlo hup => (hhi12 i hlo hup).trans (hhi1 i hlo hup)) ?_ hQ
  rw [arrSet_carve_unit_scr, hrest2]; framecalc

/-! ## 3. Direct Unit Commit & Core Mask Scan Tail -/

private abbrev fdUnitCommitExpr (hp valsPtr : BitVec 64) (unit : BitVec 32) (Jout : Cont []) :
    Expr Val Cont [] :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var unit, ())) fun p_1 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var valsPtr, Arg.var p_1.fst, ())) fun p_2 =>
  Expr.load i8 (Arg.var p_2.fst) fun uv =>
  Expr.group (fun _ : Tup Cont [[]] =>
    Blocks.cons (fun _ : Tup Val [] => Expr.jump Jout ()) Blocks.nil)
  fun Js_in =>
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_3 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_4 =>
  Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_3.fst, ())) fun p_5 =>
  Expr.let_ (Op.mk (OpCode.cmp .slt i32 .bool rfl) (Arg.var p_4.fst, Arg.var p_5.fst, ()))
    fun p_6 =>
  Expr.jnz (Arg.var p_6.fst)
    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 1024, ())) fun p_7 =>
     Expr.store (t := i64) (Arg.imm 1) (Arg.var p_7.fst) (Expr.jump Js_in.fst ()))
    (Expr.group (fun _ : Tup Cont [[]] =>
       Blocks.cons (fun _ : Tup Val [] => Expr.jump Js_in.fst ()) Blocks.nil)
     fun Js_2 =>
     Expr.let_ (Op.mk (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, ())) fun p_7 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var uv, ())) fun p_8 =>
     Expr.let_ (Op.mk (OpCode.sext 8 32) (Arg.var p_7.fst, ())) fun p_9 =>
     Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool rfl) (Arg.var p_8.fst, Arg.var p_9.fst, ()))
       fun p_10 =>
     Expr.jnz (Arg.var p_10.fst)
       (Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
         (Arg.var hp, Arg.var unit, Arg.imm 4294967295, Arg.imm 0, ())
         (fun _ => Expr.jump Js_2.fst ()))
       (Expr.jump Js_2.fst ()))

private theorem fd_unit_commit_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)}
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith defUnitEmpFrame))
    {hp : BitVec 64} {h h2 : FullHdr} {vs vs2 : ArrVals}
    {unit : BitVec 32} {R : Mem 64 → Prop} {m2 : Mem 64} {Jout : Cont []}
    (hb2 : DefHdrBounds h2) (hlen2 : DefArrLensOk h2 defUnitArrs vs2)
    (hvals2 : DefValsOk Fg h2.cur_vars.toNat h2.trail_end.toNat vs2.values)
    (hext2 : DefUnitExt Fg false (h, vs) (h2, vs2))
    (htmk2 : TmkZeroArr vs2.tarjan_mark h.cur_vars.toNat)
    (hpres2 : ∀ i < m8PosMask, vs2.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hhi2 : ∀ i, 4132 ≤ i → i < fkhInitCnt → vs2.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hunit : unit.toNat < 2 * h2.cur_vars.toNat)
    (hent : (cnfOfClauses Fg).EntailsClause (cnfClause [unit.toNat]))
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ R) m2)
    (hJout : ∀ m_o, (∃ h_o vs_o,
      DefUnitExt Fg false (h, vs) (h_o, vs_o) ∧
      TmkZeroArr vs_o.tarjan_mark h.cur_vars.toNat ∧
      (∀ i < m8PosMask, vs_o.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (∀ i, 4132 ≤ i → i < fkhInitCnt → vs_o.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
      (Eq (h_o.At hp) ⋆ ArrSet h_o defUnitArrs vs_o ⋆ R) m_o) →
      Jout () m_o) :
    wp Γ Q X (fdUnitCommitExpr hp h2.values unit Jout) m2 := by
  have hvl_len : vs2.values.length = 2 * h2.max_vars.toNat := hlen2 .values (by decide)
  have hcv_le : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hb2.cur_vars_le
  have hu_lt : unit.toNat < vs2.values.length := by omega
  have hu_zext : (BitVec.setWidth 64 unit).toNat = unit.toNat := fc_zext32_toNat unit
  have huv_get : vs2.values[unit.toNat]'hu_lt = vs2.values[unit.toNat]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem hu_lt, Option.getD_some]
  have hdom : vs2.values[unit.toNat]'hu_lt = 0#8 ∨ vs2.values[unit.toNat]'hu_lt = 1#8 ∨
      vs2.values[unit.toNat]'hu_lt = 0xFF#8 := by
    rw [huv_get]; exact hvals2.1 unit.toNat hunit
  have hm_w : (Eq (h2.At hp) ⋆ array (t := i8) h2.values vs2.values ⋆
      (array (t := i32) h2.tmp_lits vs2.tmp_lits ⋆ array (t := i32) h2.arena vs2.arena ⋆
       array (t := i32) h2.wsort vs2.wsort ⋆ array (t := i32) h2.tarjan_mark vs2.tarjan_mark ⋆
       array (t := i32) h2.glue_used vs2.glue_used ⋆
       array (t := i32) h2.scratch_buf vs2.scratch_buf ⋆
       ArrSet h2 fbUnitNonWorkArrs vs2 ⋆ R)) m2 := by
    rw [arrSet_carve_unit_work, arrSet_fbWork_unfold] at hm2
    simpa only [sep_assoc] using hm2
  let PostInv : Mem 64 → Prop := fun m_o => ∃ h_o vs_o,
    DefUnitExt Fg false (h, vs) (h_o, vs_o) ∧
    TmkZeroArr vs_o.tarjan_mark h.cur_vars.toNat ∧
    (∀ i < m8PosMask, vs_o.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
    (∀ i, 4132 ≤ i → i < fkhInitCnt → vs_o.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
    (Eq (h_o.At hp) ⋆ ArrSet h_o defUnitArrs vs_o ⋆ R) m_o
  unfold fdUnitCommitExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ => PostInv)
        (fun _ _ m_o hpost => by
          rw [Blocks.get_here]
          exact hJout m_o hpost)
        ?_
      intro Js_in hJs_in
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hslt : BitVec.slt (BitVec.signExtend 32 (vs2.values[unit.toNat]'hu_lt))
                (BitVec.signExtend 32 (BitVec.truncate 8 0#32)) = true := by assumption
            have hv255 : vs2.values[unit.toNat]?.getD 0#8 = 0xFF#8 := by
              rw [← huv_get]; exact (fb_bv8_slt_iff hdom).mp hslt
            have hstep : DefUnitStep Fg false (h2, vs2) (h2.set_inconsistent 1#64, vs2) :=
              DefUnitStep.setInconsistent unit hunit hv255 hent
            refine ⟨h2.set_inconsistent 1#64, vs2, DefUnitExt.tail hext2 hstep,
              htmk2, hpres2, hhi2, ?_⟩
            rw [ArrSet.congr_hdr (h := h2.set_inconsistent 1#64) (h' := h2) rfl,
              arrSet_carve_unit_work, arrSet_fbWork_unfold]
            framecalc
        · ftactic =>
            refine wp_join_group (ts := []) (fun _ => PostInv)
              (fun _ _ m_o hinv => by
                rw [Blocks.get_here]
                sym => fsteps_nogrp)
              ?_
            intro Js_2 hJs_2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heq0 : BitVec.signExtend 32 (vs2.values[unit.toNat]'hu_lt) =
                      BitVec.signExtend 32 (BitVec.truncate 8 0#32) := by
                    simpa only [hu_zext] using (by assumption : BitVec.signExtend 32 _ = _)
                  have hv0 : vs2.values[unit.toNat]?.getD 0#8 = 0#8 := by
                    rw [← huv_get]; exact (fb_bv8_eq0_iff hdom).mp heq0
                  have hte_lt : h2.trail_end.toNat < h2.cur_vars.toNat :=
                    hvals2.2.2.2 unit.toNat hunit hv0
                  refine wp_call_of_spec _ _ (hAssign _ _ _ X ?_)
                  dsimp only [fbAssignUnitSpecWith, vals, Arg.val]
                  refine ⟨h2, vs2, R, hb2, hlen2, hunit, hte_lt, hv0, rfl, ?_, ?_⟩
                  · unfold defUnitEmpFrame; simpa only [emp_sep, sep_assoc] using hm2
                  · intro flags' qp' qn' hp' ps' phases' unass' qsi' qss' qf' ql' hl' m'
                      hfl hqp hqn hhp hps hph hm'
                    let h' :=
                      (((((((h2.set_trail_end (h2.trail_end + 1#64)).set_unassigned
                        unass').set_unflushed (h2.unflushed + 1#64)).set_q_search_idx
                        qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
                        ql').set_heap_len hl'
                    let vs' : ArrVals :=
                      { vs2 with
                        values := (vs2.values.set unit.toNat 1#8).set (unit.toNat ^^^ 1) 0xFF#8
                        flags := flags', level := vs2.level.set (unit.toNat / 2) 0#32
                        reason := vs2.reason.set (unit.toNat / 2) 0xFFFFFFFF#32
                        trail := vs2.trail.set h2.trail_end.toNat unit
                        trail_pos :=
                          vs2.trail_pos.set (unit.toNat / 2) (BitVec.ofNat 32 h2.trail_end.toNat)
                        phases := phases', q_prev := qp', q_next := qn', heap := hp', pos := ps' }
                    have hstep : DefUnitStep Fg false (h2, vs2) (h', vs') :=
                      DefUnitStep.assignL0 unit flags' qp' qn' vs2.q_stamp hp' ps' vs2.score phases'
                        unass' (h2.unflushed + 1#64) qsi' qss' qf' ql' hl' hunit hv0 hent hfl hqp
                        hqn (hlen2 .q_stamp (by decide)) hhp hps (hlen2 .score (by decide)) hph
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨h', vs', DefUnitExt.tail hext2 hstep, htmk2, hpres2, hhi2, ?_⟩
                        unfold defUnitEmpFrame at hm'
                        simpa only [emp_sep, sep_assoc] using hm'
              · ftactic => exact ⟨h2, vs2, hext2, htmk2, hpres2, hhi2, hm2⟩

/-- Core mask scan (`[0 .. 64)`) and single-side direct unit commit tail shared by both direct and
shrink-and-shuffle paths of `kissat_find_definition_dir`. -/
private theorem fd_core_scan_commit_wp {Γ : Env} {Q : Post []} {X : XPost}
    {Fg : List (List Nat)}
    (hAssign : Γ.Has "kissat_assign_at_level" (fbAssignUnitSpecWith defUnitEmpFrame))
    {hp scrPtr : BitVec 64} {h h2 : FullHdr} {vs vs2 : ArrVals}
    {v np nn : BitVec 32} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hv : v.toNat < h.cur_vars.toNat) (hnp : np.toNat ≤ m8NegOff) (hnn : nn.toNat ≤ m8NegOff)
    (hsh : (v <<< 1#32).toNat = 2 * v.toNat ∧ ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1)
    (hsp2 : h2.scratch_buf = scrPtr) (hcv2 : h2.cur_vars = h.cur_vars)
    (hb2 : DefHdrBounds h2) (hlen2 : DefArrLensOk h2 defUnitArrs vs2)
    (hvals2 : DefValsOk Fg h2.cur_vars.toNat h2.trail_end.toNat vs2.values)
    (htmk2_0 : TmkZeroArr vs2.tarjan_mark h.cur_vars.toNat)
    (hext2 : DefUnitExt Fg false (h, vs) (h2, vs2))
    (hpres2 : ∀ i < m8PosMask, vs2.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hhi2 : ∀ i, 4132 ≤ i → i < fkhInitCnt → vs2.scratch_buf[i]? = vs.scratch_buf[i]?)
    (h16k2 : m8MinCap ≤ h2.scratch_cap.toNat)
    (hSound : FdCoreSound Fg vs2.scratch_buf v.toNat)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ R) m2)
    (hQ : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DefUnitExt Fg false (h, vs) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
      (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.group (fun Js =>
         Blocks.cons (fun p_28 : Tup Val [Ty.bool, Ty.bool, i32] =>
           Expr.let_ (Op.mk (OpCode.ult i32) (Arg.var p_28.snd.snd.fst, Arg.imm 64, ())) fun p_29 =>
           Expr.jnz (Arg.var p_29.fst)
             (Expr.group (fun _Js_1 =>
                Blocks.cons (fun p : Tup Val [Ty.bool] =>
                  Expr.group (fun _Js_2 =>
                    Blocks.cons (fun p_30 : Tup Val [Ty.bool] =>
                      Expr.let_ (Op.mk (OpCode.add i32)
                        (Arg.var p_28.snd.snd.fst, Arg.imm 1, ())) fun p_31 =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p_30.fst, Arg.var p_31.fst, ()))
                    Blocks.nil)
                  fun Js =>
                  Expr.let_ (Op.mk (OpCode.add i32)
                    (Arg.imm (t := i32) 4066, Arg.var p_28.snd.snd.fst, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ())) fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld =>
                  Expr.let_ (Op.mk (OpCode.ne i32) (Arg.var ld, Arg.imm 0, ())) fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js.fst (Arg.imm (t := Ty.bool) true, ()))
                    (Expr.jump Js.fst (Arg.var p_28.snd.fst, ())))
                Blocks.nil)
              fun Js =>
              Expr.let_ (Op.mk (OpCode.add i32)
                (Arg.imm (t := i32) 4002, Arg.var p_28.snd.snd.fst, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.fst, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scrPtr, Arg.var p.fst, ())) fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld =>
              Expr.let_ (Op.mk (OpCode.ne i32) (Arg.var ld, Arg.imm 0, ())) fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.jump Js.fst (Arg.imm (t := Ty.bool) true, ()))
                (Expr.jump Js.fst (Arg.var p_28.fst, ())))
             (Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var v, Arg.imm 1, ())) fun p_30 =>
              Expr.let_ (Op.mk (OpCode.or i32) (Arg.var p_30.fst, Arg.imm 1, ())) fun p_31 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 64, ())) fun p_v =>
              Expr.load i64 (Arg.var p_v.fst) fun valsPtr =>
              Expr.group (fun _Js => Blocks.cons (fun _ : Tup Val [] => Expr.ret ()) Blocks.nil)
              fun Js =>
              Expr.group (fun _Js_1 =>
                Blocks.cons (fun _ : Tup Val [] =>
                  Expr.group (fun _Js_2 =>
                    Blocks.cons (fun _ : Tup Val [] => Expr.jump Js.fst ()) Blocks.nil)
                  fun Js =>
                  Expr.jnz (Arg.var p_28.fst)
                    (Expr.jnz (Arg.var p_28.snd.fst)
                      (Expr.jump Js.fst ())
                      (fdUnitCommitExpr hp valsPtr p_30.fst Js.fst))
                    (Expr.jump Js.fst ()))
                Blocks.nil)
              fun Js_1 =>
              Expr.jnz (Arg.var p_28.fst)
                (Expr.jump Js_1.fst ())
                (Expr.jnz (Arg.var p_28.snd.fst)
                  (fdUnitCommitExpr hp valsPtr p_31.fst Js.fst)
                  (Expr.jump Js_1.fst ()))))
         Blocks.nil)
       fun Js =>
       Expr.jump Js.fst
         (Arg.imm (t := Ty.bool) false, Arg.imm (t := Ty.bool) false,
          Arg.imm (t := i32) 0, ()))
      m2 := by
  have hscr2_len : vs2.scratch_buf.length = h2.scratch_cap.toNat := hlen2 .scratch_buf (by decide)
  rw [arrSet_carve_unit_scr, hsp2] at hm2
  refine wp_loop_inv (ts := [Ty.bool, Ty.bool, i32])
    (fun p m_l => p.2.2.1.toNat ≤ 64 ∧
      (p.1 = false → ∀ k < p.2.2.1.toNat, vs2.scratch_buf[m8PosMask + k]?.getD 0#32 = 0#32) ∧
      (p.2.1 = false → ∀ k < p.2.2.1.toNat, vs2.scratch_buf[m8NegMask + k]?.getD 0#32 = 0#32) ∧
      (Eq (h2.At hp) ⋆ array (t := i32) scrPtr vs2.scratch_buf ⋆
        ArrSet h2 unitNonScrArrs vs2 ⋆ R) m_l)
    (fun p _ => 64 - p.2.2.1.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ _ hk => absurd hk (Nat.not_lt_zero _), by framecalc⟩
  · rintro _ ⟨bpos, bneg, mi, ⟨⟩⟩ ml ⟨hmi_le, hbp0, hbn0, hml⟩ hrec
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmi_lt : mi.toNat < 64 := by assumption
          have hmi1 : (mi + 1#32).toNat = mi.toNat + 1 := fc_add1_toNat hmi_lt (by decide)
          have hp_bv : ((4002 : BitVec 32) + mi).toNat = 4002 + mi.toNat := by grind
          have hn_bv : ((4066 : BitVec 32) + mi).toNat = 4066 + mi.toNat := by grind
          have hidx_p :
              ((BitVec.setWidth 64 ((4002 : BitVec 32) + mi)) * 4#64).toNat / 4 =
              4002 + mi.toNat := by grind
          have hidx_n :
              ((BitVec.setWidth 64 ((4066 : BitVec 32) + mi)) * 4#64).toNat / 4 =
              4066 + mi.toNat := by grind
          have hlt_p : 4002 + mi.toNat < vs2.scratch_buf.length := by
            unfold m8MinCap at h16k2; omega
          have hlt_n : 4066 + mi.toNat < vs2.scratch_buf.length := by
            unfold m8MinCap at h16k2; omega
          let scM := Eq (h2.At hp) ⋆ array (t := i32) scrPtr vs2.scratch_buf ⋆
            ArrSet h2 unitNonScrArrs vs2 ⋆ R
          refine wp_join_group (ts := [Ty.bool])
            (fun bp m_p =>
              (bp.fst = false → ∀ k < mi.toNat + 1,
                vs2.scratch_buf[m8PosMask + k]?.getD 0#32 = 0#32) ∧ scM m_p)
            (fun _ bp' m_p ⟨hbp', hm_p⟩ => by
              rw [Blocks.get_here]
              refine wp_join_group (ts := [Ty.bool])
                (fun bn m_n =>
                  (bn.fst = false → ∀ k < mi.toNat + 1,
                    vs2.scratch_buf[m8NegMask + k]?.getD 0#32 = 0#32) ∧ scM m_n)
                (fun _ bn' m_n ⟨hbn', hm_n⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change 64 - (mi + 1#32).toNat < 64 - mi.toNat
                        rw [hmi1]; omega
                    · ftactic =>
                        refine ⟨by change (mi + 1#32).toNat ≤ 64; rw [hmi1]; omega,
                          fun hf k hk => by
                            change k < (mi + 1#32).toNat at hk; rw [hmi1] at hk
                            exact hbp' hf k hk,
                          fun hf k hk => by
                            change k < (mi + 1#32).toNat at hk; rw [hmi1] at hk
                            exact hbn' hf k hk, hm_n⟩)
                (fun _ hJn => by
                  dsimp only [scM] at hm_p
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨fun h => (by cases h), hm_p⟩
                    · ftactic =>
                        have h0 : vs2.scratch_buf[(4066 + mi.toNat) % 2 ^ 32]'(by
                            rw [Nat.mod_eq_of_lt (by omega)]; exact hlt_n) = 0#32 := by assumption
                        refine ⟨fun hf k hk => ?_, hm_p⟩
                        by_cases hkm : k < mi.toNat
                        · exact hbn0 hf k hkm
                        · have heq : k = mi.toNat := by omega
                          subst heq
                          rw [show m8NegMask = 4066 from rfl, List.getElem?_eq_getElem hlt_n,
                            Option.getD_some]
                          simpa [Nat.mod_eq_of_lt (by omega : 4066 + mi.toNat < 2 ^ 32)] using h0))
            (fun _ hJp => by
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨fun h => (by cases h), hml⟩
                · ftactic =>
                    have h0 : vs2.scratch_buf[(4002 + mi.toNat) % 2 ^ 32]'(by
                        rw [Nat.mod_eq_of_lt (by omega)]; exact hlt_p) = 0#32 := by assumption
                    refine ⟨fun hf k hk => ?_, hml⟩
                    by_cases hkm : k < mi.toNat
                    · exact hbp0 hf k hkm
                    · have heq : k = mi.toNat := by omega
                      subst heq
                      rw [show m8PosMask = 4002 from rfl, List.getElem?_eq_getElem hlt_p,
                        Option.getD_some]
                      simpa [Nat.mod_eq_of_lt (by omega : 4002 + mi.toNat < 2 ^ 32)] using h0)
      · ftactic =>
          dsimp only at hmi_le hbp0 hbn0
          have hmieq : mi.toNat = 64 := by
            have hge : ¬ mi.toNat < (64 : BitVec 32).toNat := by assumption
            rw [show (64 : BitVec 32).toNat = 64 from rfl] at hge; omega
          rw [hmieq] at hbp0 hbn0
          have hm2_u : (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ R) ml := by
            rw [arrSet_carve_unit_scr, hsp2]; simpa only [sep_assoc] using hml
          let RetInv : Mem 64 → Prop := fun m_r => ∃ h_r vs_r,
            DefUnitExt Fg false (h, vs) (h_r, vs_r) ∧
            TmkZeroArr vs_r.tarjan_mark h.cur_vars.toNat ∧
            (∀ i < m8PosMask, vs_r.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
            (∀ i, 4132 ≤ i → i < fkhInitCnt → vs_r.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
            (Eq (h_r.At hp) ⋆ ArrSet h_r defUnitArrs vs_r ⋆ R) m_r
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := []) (fun _ => RetInv)
                (fun _ _ m_r ⟨h_r, vs_r, hr, ht, hpr, hhir, hm_r⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => exact fd_exit hnp hnn hr ht hpr hhir hm_r hQ)
                (fun _ hRet => by
                  refine wp_join_group (ts := [])
                    (fun _ m_a =>
                      (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ R) m_a)
                    (fun _ _ m_a hm_a => by
                      rw [Blocks.get_here]
                      refine wp_join_group (ts := []) (fun _ => RetInv)
                        (fun _ _ m_o ho => by
                          rw [Blocks.get_here]
                          sym => fsteps_nogrp)
                        (fun _ hOut => by
                          sym =>
                            fstep
                            · ftactic =>
                                sym =>
                                  fstep
                                  · ftactic =>
                                      exact hOut () m_a
                                        ⟨h2, vs2, hext2, htmk2_0, hpres2, hhi2, hm_a⟩
                                  · ftactic =>
                                      have hbnf : bneg = false := by assumption
                                      exact fd_unit_commit_wp hAssign hb2 hlen2 hvals2 hext2
                                        htmk2_0 hpres2 hhi2
                                        (by change (v <<< 1#32).toNat < 2 * h2.cur_vars.toNat
                                            rw [hsh.1, hcv2]; omega)
                                        (by change (cnfOfClauses Fg).EntailsClause
                                              (cnfClause [(v <<< 1#32).toNat])
                                            rw [hsh.1]; exact hSound.2 (hbn0 hbnf))
                                        hm_a (fun m_o ho => hOut () m_o ho)
                            · ftactic =>
                                exact hOut () m_a ⟨h2, vs2, hext2, htmk2_0, hpres2, hhi2, hm_a⟩))
                    (fun _ hAfter => by
                      sym =>
                        fstep
                        · ftactic => exact hAfter () ml hm2_u
                        · ftactic =>
                            sym =>
                              fstep
                              · ftactic =>
                                  have hbpf : bpos = false := by assumption
                                  exact fd_unit_commit_wp hAssign hb2 hlen2 hvals2 hext2 htmk2_0
                                    hpres2 hhi2
                                    (by change ((v <<< 1#32) ||| 1#32).toNat < 2 * h2.cur_vars.toNat
                                        rw [hsh.2, hcv2]; omega)
                                    (by change (cnfOfClauses Fg).EntailsClause
                                          (cnfClause [((v <<< 1#32) ||| 1#32).toNat])
                                        rw [hsh.2]; exact hSound.1 (hbp0 hbpf))
                                    hm2_u (fun m_o ho => hRet () m_o ho)
                              · ftactic => exact hAfter () ml hm2_u))

/-! ## 4. Canonical WP Soundness Proof for `kissat_find_definition_dir` -/

/-- Canonical unframed WP soundness proof for `kissat_find_definition_dir`. -/
public theorem kissat_find_definition_dir_wp (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec)
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec)
    (hShrink : Γ.Has "kissat_def_kitten_shrink_and_shuffle" defKittenShrinkAndShuffleSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec) :
    ∀ a m Q X, findDefinitionDirSpec a m Q X →
      Func.wp Γ kissat_find_definition_dir_body a m Q X := by
  rintro ⟨hp, v, np, nn, swap, ⟨⟩⟩ m0 Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, htmk, h16k, hv, hnp, hnn, hpos, hneg, hm0, hQ⟩
  have hAssignU := adapt_assignAtLevel0_emp hAssign
  have hcv_lt : 2 * h.cur_vars.toNat + 1 < 2 ^ 30 := by
    have := hb.cur_vars_le; have := hb.max_vars_lt
    have hdb : dimacsBound = 2 ^ 28 := rfl; omega
  have hsh := fc_shl1_add1_lt hv hcv_lt
  have hscr_len0 : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have h4188_lt : 4188 < vs.scratch_buf.length := by unfold m8MinCap at h16k; omega
  have h4189_lt : 4189 < vs.scratch_buf.length := by unfold m8MinCap at h16k; omega
  have h4190_lt : 4190 < vs.scratch_buf.length := by unfold m8MinCap at h16k; omega
  have h4188 : (BitVec.setWidth 64 4188#32 * 4#64).toNat / 4 = 4188 := by decide
  have h4189 : (BitVec.setWidth 64 4189#32 * 4#64).toNat / 4 = 4189 := by decide
  have h4190 : (BitVec.setWidth 64 4190#32 * 4#64).toNat / 4 = 4190 := by decide
  have hmv_ge : 256 ≤ fidK6MaxV h.scratch_cap.toNat := fidK6MaxV_ge_256 h16k
  have hmv_le : fidK6MaxV h.scratch_cap.toNat ≤ 8192 := fidK6MaxV_le_8192 h.scratch_cap.toNat
  have hmv_trunc : (BitVec.setWidth 32 (BitVec.ofNat 64 (fidK6MaxV h.scratch_cap.toNat))) =
      BitVec.ofNat 32 (fidK6MaxV h.scratch_cap.toNat) := by grind
  have hmv_nz : BitVec.ofNat 32 (fidK6MaxV h.scratch_cap.toNat) ≠ 0#32 := by grind
  let ld1 := vs.scratch_buf[4188]?.getD 0#32
  let scr0 := ((vs.scratch_buf.set 4188 (ld1 + 1#32)).set 4189 ld1).set 4190 0#32
  let vs0 : ArrVals := { vs with scratch_buf := scr0 }
  have hscr0_len : scr0.length = h.scratch_cap.toNat := by simp [scr0, hscr_len0]
  have hpres0_lo : ∀ i < m8PosMask, scr0[i]? = vs.scratch_buf[i]? := fun i hi => by
    dsimp only [scr0]
    rw [List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
      List.getElem?_set_ne (by unfold m8PosMask at hi; omega),
      List.getElem?_set_ne (by unfold m8PosMask at hi; omega)]
  have hhi0 : ∀ i, 4132 ≤ i → i < fkhInitCnt → scr0[i]? = vs.scratch_buf[i]? := fun i _ hup => by
    dsimp only [scr0]
    have huf : fkhInitCnt = 4188 := rfl
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have hext0 : DefUnitExt Fg false (h, vs) (h, vs0) :=
    defUnitExt_single (defUnitStep_scr_only hlen hscr0_len)
  have hlen0 : DefArrLensOk h defUnitArrs vs0 := defArrLensOk_set_scr hlen hscr0_len
  have hpos0 : ∀ i < np.toNat,
      DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat) (scr0[i]?.getD 0#32) := fun i hi => by
    rw [hpres0_lo i (by unfold m8PosMask m8NegOff at *; omega)]; exact hpos i hi
  have hneg0 : ∀ j < nn.toNat,
      DefEntryOk Fg vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
        (scr0[m8NegOff + j]?.getD 0#32) := fun j hj => by
    rw [hpres0_lo (m8NegOff + j) (by unfold m8PosMask m8NegOff at *; omega)]; exact hneg j hj
  have hrest0 : ArrSet h unitNonScrArrs vs0 = ArrSet h unitNonScrArrs vs :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have h4188_get : vs.scratch_buf[4188]'h4188_lt = ld1 := by
    dsimp only [ld1]; rw [List.getElem?_eq_getElem h4188_lt, Option.getD_some]
  have hscr0_eq : scr0 = ((vs.scratch_buf.set (16752 / 4)
      (vs.scratch_buf[4188]'h4188_lt + 1#32)).set (16756 / 4)
      (vs.scratch_buf[4188]'h4188_lt)).set (16760 / 4) 0#32 := by
    simp only [scr0, h4188_get]
  let mkHm0u : ∀ m_s,
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆
        ArrSet h unitNonScrArrs vs ⋆ R) m_s →
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs0 ⋆ R) m_s := fun m_s hm_s => by
    rw [arrSet_carve_unit_scr, hrest0]; framecalc
  unfold Func.wp kissat_find_definition_dir_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMv _ _ _ X ?_)
      dsimp only [defKittenMaxVarsSpec, vals, Arg.val]
      rw [arrSet_carve_unit_scr] at hm0
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact fd_exit hnp hnn hext0 htmk hpres0_lo hhi0
              (mkHm0u _ (by rw [hscr0_eq]; framecalc)) hQ
        · ftactic =>
            exact fd_exit hnp hnn hext0 htmk hpres0_lo hhi0
              (mkHm0u _ (by rw [hscr0_eq]; framecalc)) hQ
        · ftactic =>
            exact fd_exit hnp hnn hext0 htmk hpres0_lo hhi0
              (mkHm0u _ (by rw [hscr0_eq]; framecalc)) hQ
        · ftactic =>
            refine wp_join_group (ts := [i32]) (fun _ =>
              (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs0 ⋆ R)) ?_ ?_
            · intro _ _ m_in hm_in
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_of_spec _ _ (hExtract _ _ _ X ?_)
                  dsimp only [defKittenExtractAndSolveSpec, vals, Arg.val]
                  refine ⟨h, vs0, ArrSet h unitNonExtractArrs vs0 ⋆ R, hb,
                    defArrLensOk_sub defExtractArrs_sub_unit hlen0, htmk, h16k, hv, hnp, hnn,
                    fun i hi => (hpos0 i hi).1, fun j hj => (hneg0 j hj).1, ?_, ?_⟩
                  · rw [arrSet_carve_unit_extract] at hm_in; simpa only [sep_assoc] using hm_in
                  · intro r1 fuel1 tmp1 wsort1 tmk1 scr1 m1
                    intro hlen1_e htmk1 hfuel1 hr1 hsem1 htriv1 hpres01_lo hpres01_hi hm1_e
                    let h1 := h.set_fuel fuel1
                    let vs1 : ArrVals :=
                      { vs0 with tmp_lits := tmp1, wsort := wsort1,
                                 tarjan_mark := tmk1, scratch_buf := scr1 }
                    have htmp1 : tmp1.length = h.max_vars.toNat := hlen1_e .tmp_lits (by decide)
                    have hws1 : wsort1.length = 2 * h.max_vars.toNat := hlen1_e .wsort (by decide)
                    have htmk1_l : tmk1.length = 2 * h.max_vars.toNat :=
                      hlen1_e .tarjan_mark (by decide)
                    have hscr1_l : scr1.length = h.scratch_cap.toNat :=
                      hlen1_e .scratch_buf (by decide)
                    have hlen1 : DefArrLensOk h1 defUnitArrs vs1 :=
                      defArrLensOk_set_extract_work hlen0 htmp1 hws1 htmk1_l hscr1_l
                    have hb1 : DefHdrBounds h1 := defHdrBounds_set_fuel hb fuel1
                    have hext1 : DefUnitExt Fg false (h, vs) (h1, vs1) :=
                      DefUnitExt.tail hext0
                        (defUnitStep_extract_work hlen0 hfuel1 htmp1 hws1 htmk1_l hscr1_l)
                    have hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 defUnitArrs vs1 ⋆ R) m1 := by
                      rw [arrSet_carve_unit_extract]
                      have hrest1 : ArrSet h1 unitNonExtractArrs vs1 =
                          ArrSet h unitNonExtractArrs vs0 := by
                        rw [← ArrSet.congr_hdr (h := h) (h' := h1) rfl]
                        exact
                          (ArrSet.set_of_not_mem (as := unitNonExtractArrs)
                            (a := .scratch_buf) (by decide) scr1).trans <|
                          (ArrSet.set_of_not_mem (as := unitNonExtractArrs)
                            (a := .tarjan_mark) (by decide) tmk1).trans <|
                          (ArrSet.set_of_not_mem (as := unitNonExtractArrs)
                            (a := .wsort) (by decide) wsort1).trans <|
                          ArrSet.set_of_not_mem (as := unitNonExtractArrs)
                            (a := .tmp_lits) (by decide) tmp1
                      rw [hrest1]; simpa only [sep_assoc] using hm1_e
                    have hpres1 : ∀ i < m8PosMask,
                        scr1[i]? = vs.scratch_buf[i]? := fun i hi =>
                      (hpres01_lo i hi).trans (hpres0_lo i hi)
                    have hhi1 : ∀ i, 4132 ≤ i → i < fkhInitCnt →
                        scr1[i]? = vs.scratch_buf[i]? := fun i hlo hup =>
                      (hpres01_hi i hlo (by unfold fkhInitCnt fidK6Base at *; omega)).trans
                        (hhi0 i hlo hup)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact fd_exit hnp hnn hext1 htmk1 hpres1 hhi1 hm1 hQ
                      · ftactic =>
                          refine wp_join_group (ts := [])
                            (fun _ m_k => ∃ h_k vs_k,
                              DefUnitExt Fg false (h, vs) (h_k, vs_k) ∧ DefHdrBounds h_k ∧
                              DefArrLensOk h_k defUnitArrs vs_k ∧
                              DefValsOk Fg h_k.cur_vars.toNat h_k.trail_end.toNat vs_k.values ∧
                              TmkZeroArr vs_k.tarjan_mark h.cur_vars.toNat ∧
                              h_k.scratch_buf = h.scratch_buf ∧ h_k.cur_vars = h.cur_vars ∧
                              m8MinCap ≤ h_k.scratch_cap.toNat ∧
                              (∀ i < m8PosMask, vs_k.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
                              (∀ i, 4132 ≤ i → i < fkhInitCnt →
                                vs_k.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
                              FdCoreSound Fg vs_k.scratch_buf v.toNat ∧
                              (Eq (h_k.At hp) ⋆ ArrSet h_k defUnitArrs vs_k ⋆ R) m_k)
                            (fun _ _ m_k ⟨h_k, vs_k, hext_k, hb_k, hlen_k, hvals_k, htmk_k0,
                                hsp_k, hcv_k, h16k_k, hpr_k, hhi_k, hS_k, hm_k⟩ => by
                              rw [Blocks.get_here]
                              exact fd_core_scan_commit_wp hAssignU hv hnp hnn hsh
                                hsp_k hcv_k hb_k hlen_k hvals_k htmk_k0 hext_k hpr_k hhi_k
                                h16k_k hS_k hm_k hQ)
                            (fun _ hJoin => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hr1_eq : r1 = 1#64 := by assumption
                                    obtain ⟨hfid, hnv0, hnvmv, honc, hnc,
                                        hinv1, _, _, ⟨exp, hmap1⟩⟩ := hsem1 hr1_eq
                                    refine wp_call_of_spec _ _ (hShrink _ _ _ X ?_)
                                    dsimp only [defKittenShrinkAndShuffleSpec, vals, Arg.val]
                                    refine ⟨h1, scr1, ArrSet h1 unitNonScrArrs vs1 ⋆ R,
                                      hfid, hnv0, hnvmv, honc, hnc, ?_, ?_⟩
                                    · rw [arrSet_carve_unit_scr] at hm1
                                      simpa only [sep_assoc] using hm1
                                    · intro ok2 fuel2 scr2 m2
                                      intro hlen2_s hfuel2 hpr12 hhi12 hsh_sem hm2_s
                                      rw [show h1.scratch_buf = h.scratch_buf from rfl] at hm2_s
                                      let h2 := h1.set_fuel fuel2
                                      let vs2 : ArrVals := { vs1 with scratch_buf := scr2 }
                                      have hscr2_l : scr2.length = h.scratch_cap.toNat :=
                                        hlen2_s.trans hscr1_l
                                      have hlen2 : DefArrLensOk h2 defUnitArrs vs2 :=
                                        defArrLensOk_set_scr
                                          (fun a ha => by
                                            rw [defArrLen_congr_hdr (h := h1) (h' := h2) rfl]
                                            exact hlen1 a ha) hscr2_l
                                      have hext2 : DefUnitExt Fg false (h, vs) (h2, vs2) :=
                                        DefUnitExt.tail hext1
                                          (DefUnitStep.workScr fuel2 tmp1 wsort1 tmk1 vs1.glue_used
                                            scr2 hfuel2 (hlen1 .tmp_lits (by decide))
                                            (hlen1 .wsort (by decide))
                                            (hlen1 .tarjan_mark (by decide))
                                            (hlen1 .glue_used (by decide)) hscr2_l rfl)
                                      have hrest2 : ArrSet h2 unitNonScrArrs vs2 =
                                          ArrSet h1 unitNonScrArrs vs1 := by
                                        rw [← ArrSet.congr_hdr (h := h1) (h' := h2) rfl]
                                        exact ArrSet.set_of_not_mem (as := unitNonScrArrs)
                                          (a := .scratch_buf) (by decide) scr2
                                      have hpres2 : ∀ i < m8PosMask,
                                          scr2[i]? = vs.scratch_buf[i]? := fun i hi =>
                                        (hpr12 i hi).trans (hpres1 i hi)
                                      have hhi2 : ∀ i, 4132 ≤ i → i < fkhInitCnt →
                                          scr2[i]? = vs.scratch_buf[i]? := fun i hlo hup =>
                                        (hhi12 i hlo
                                          (by unfold fkhInitCnt fkhGenLo at *; omega)).trans
                                          (hhi1 i hlo hup)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hok2_t : ok2 = true := by assumption
                                            obtain ⟨hcu2, hcov2, hsub2⟩ := hsh_sem hinv1 hok2_t
                                            have hmap2 := dk6_origMapped_of_origSubset hmap1 hsub2
                                            have hS2 : FdCoreSound Fg scr2 v.toNat :=
                                              fd_coreSound_of_core hpos0 hneg0 hcu2 hcov2 hmap2
                                            have hm2 :
                                                (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs2 ⋆ R)
                                                  m2 := by
                                              rw [arrSet_carve_unit_scr]
                                              have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
                                              have hsv2 : vs2.scratch_buf = scr2 := rfl
                                              rw [hsp2, hsv2, hrest2]; framecalc
                                            exact ⟨h2, vs2, hext2, defHdrBounds_set_fuel hb1 fuel2,
                                              hlen2, hvals, htmk1, rfl, rfl, h16k, hpres2, hhi2,
                                              hS2, hm2⟩
                                        · ftactic =>
                                            have hlt0 : 4130 < scr2.length := by
                                              unfold m8MinCap at h16k; omega
                                            have hlt1 : 4131 < scr2.length := by
                                              unfold m8MinCap at h16k; omega
                                            have h4130 : (BitVec.ofNat (OfNat.ofNat 64)
                                                (OfNat.ofNat 4130) * 4#64).toNat / 4 = 4130 := by
                                              decide
                                            have h4131 : (BitVec.ofNat (OfNat.ofNat 64)
                                                (OfNat.ofNat 4131) * 4#64).toNat / 4 = 4131 := by
                                              decide
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine fd_clear4130_exit hnp hnn hlen2 hext2
                                                  htmk1 hpres2 hhi2 ?_ hQ
                                                have hsp2 : h2.scratch_buf = h.scratch_buf := rfl
                                                rw [hsp2, hrest2, ← h4130, ← h4131]; framecalc
                                · ftactic =>
                                    have hr1_ne0 : r1 ≠ 0#64 := by assumption
                                    have hr1_ne1 : r1 ≠ 1#64 := by assumption
                                    have hr1_eq2 : r1 = 2#64 := by
                                      rcases hr1 with rfl | rfl | rfl
                                      · exact absurd rfl hr1_ne0
                                      · exact absurd rfl hr1_ne1
                                      · rfl
                                    have hS1 : FdCoreSound Fg scr1 v.toNat :=
                                      fd_coreSound_of_triv hpos0 hneg0 (htriv1 hr1_eq2)
                                    exact ⟨h1, vs1, hext1, hb1, hlen1, hvals, htmk1, rfl, rfl,
                                      h16k, hpres1, hhi1, hS1, hm1⟩)
            · intro _ hIn
              sym =>
                fsteps_nogrp
                · ftactic => exact mkHm0u _ (by rw [hscr0_eq]; framecalc)
                · ftactic => exact mkHm0u _ (by rw [hscr0_eq]; framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
