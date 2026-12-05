/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_activate_literal
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_tumble_finish
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_clause
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body_impl
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_inv_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Interfaces & `ParseExtraFrame` Bundles (`Proofs.Parse.Deps`)

Provides:
1. `ParseExtraFrame` / `ParseExtraFrameOk` / `parseEmpFrame`, plus `parseBodyToClauseFrame`.
2. Frame-parameterized specs `parseClauseSpecWith F` and `parseDimacsBodySpecWith F` plus
   specialization to `parseEmpFrame`.
3. Clean `FullMem`-free framed contracts for the `4` unported external callees
   (`assignAtLevelSpecWith`, `newClauseSpecWith`, `searchPropagateParseSpecWith`,
   `defragVectorsSpecWith`), bridging legacy `Backtrack`, `Clause`, `PropSearch`, `Watch`.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse

/-! ## 1. `ParseExtraFrame`, Frame-Combinator & Framed Parse Specs -/

/-- Caller-owned extra spatial frame carried outside `ParseClauseMem` / `ParseM6Mem`. -/
public abbrev ParseExtraFrame : Type := BitVec 64 → FullHdr → Mem 64 → Prop

/-- Framing invariance condition: `F hp h` depends only on `FullHdr.CfgEq` and `min_clr_len`. -/
@[expose] public def ParseExtraFrameOk (F : ParseExtraFrame) : Prop :=
  ∀ hp h h', h.CfgEq h' → h'.min_clr_len = h.min_clr_len → F hp h = F hp h'

/-- Empty frame predicate (`fun _ _ => emp`) for canonical unframed `Proofs.Parse.cert`. -/
@[expose] public def parseEmpFrame : ParseExtraFrame := fun _ _ => emp

public theorem parseEmpFrame_ok : ParseExtraFrameOk parseEmpFrame := fun _ _ _ _ _ => rfl

/-- Lift a `ParseM6Mem`-level extra frame to a `ParseClauseMem`-level extra frame by parking
`M6HdrExt`, `delayed`, and `extend_stk` outside `kissat_parse_clause`. -/
@[expose] public def parseBodyToClauseFrame (hp0 : BitVec 64) (ext : List (BitVec 64))
    (del extStk : List (BitVec 32)) (F : ParseExtraFrame) : ParseExtraFrame :=
  fun hp h =>
    array64 (hp0 - 2304#64) ext ⋆ array (t := i32) h.delayed del ⋆
      array (t := i32) h.extend_stk extStk ⋆ F hp h

public theorem parseBodyToClauseFrame_ok {hp0 : BitVec 64} {ext : List (BitVec 64)}
    {del extStk : List (BitVec 32)} {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) :
    ParseExtraFrameOk (parseBodyToClauseFrame hp0 ext del extStk F) := by
  intro hp h h' hc hmcl
  have hdl : h'.delayed = h.delayed := congrArg FullHdrCfg.delayed hc
  have hex : h'.extend_stk = h.extend_stk := congrArg FullHdrCfg.extend_stk hc
  unfold parseBodyToClauseFrame
  rw [hdl, hex, hF hp h h' hc hmcl]

/-- Frame- and preservation-parameterized `kissat_parse_clause` spec over `ParseClauseMem`. -/
@[expose] public def parseClauseGenSpecWith (F : ParseExtraFrame)
    (P : FullHdr → FullHdr → Prop) : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (accCnf : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
      let tum := decide (h.d.mv.toNat < h.extend_cap.toNat)
      ParseHdrBounds h ∧ ArrLensOk h parseClauseArrs vs ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ i0 ≤ cnfBytes.length ∧
      h.cur_vars.toNat =
        (if h.d.mv.toNat < h.extend_cap.toNat then h.extend_len.toNat else h.d.mv.toNat) ∧
      h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧
      TumbleInv tum h.d.mv.toNat h.extend_len.toNat vs.frame_dec ∧
      TumbleCovers tum vs.frame_dec (shiftDownCnf accCnf) ∧
      CnfVarsLt h.d.mv.toNat (shiftDownCnf accCnf) ∧
      ParseSparseInvW (CNF.relabel (tumblePi tum vs.frame_dec) (shiftDownCnf accCnf))
        F_cur h vs ∧
      (CNF.relabel (tumblePi tum vs.frame_dec) (shiftDownCnf accCnf)).Entails
        (cnfOfClauses F_cur) ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h vs ⋆ F hp h ⋆ R) m ∧
      match parseClause h.d.mv.toNat (cnfBytes.drop i0) with
      | none =>
        ∀ h' vs' m',
          P h h' → ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' →
          Q (0#64, ()) m'
      | some (cl, rest) =>
        ∀ r h' vs' j m',
          (∀ lit ∈ cl.literals, 1 ≤ lit.1) →
          i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          P h h' → ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
          h'.cur_vars.toNat =
            (if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat) →
          h'.d.cur = cnf_ptr + BitVec.ofNat 64 j →
          TumbleInv tum h.d.mv.toNat h'.extend_len.toNat vs'.frame_dec →
          TumbleCovers tum vs'.frame_dec (shiftDownCnf (accCnf.add cl)) →
          CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)) →
          (r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
          (r = 1#64 → ∃ F_cur',
            ParseSparseInvW
              (CNF.relabel (tumblePi tum vs'.frame_dec) (shiftDownCnf (accCnf.add cl)))
              F_cur' h' vs' ∧
            (CNF.relabel (tumblePi tum vs'.frame_dec)
              (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur')) →
          (r = 2#64 → (shiftDownCnf (accCnf.add cl)).Unsat) →
          (∀ vext l, 2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
            TumbleValsRel tum h.d.mv.toNat vs.frame_dec vext vs.values →
            TumbleUnusedZero tum h.d.mv.toNat h.extend_len.toNat vs.values →
            cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
            vext[l]?.getD 0#8 = 0#8 →
            r = 1#64 ∧
            TumbleValsRel tum h.d.mv.toNat vs'.frame_dec
              ((vext.set l 1#8).set (l ^^^ 1) 0xFF#8) vs'.values ∧
            TumbleUnusedZero tum h.d.mv.toNat h'.extend_len.toNat vs'.values ∧
            h'.trail_end.toNat = h.trail_end.toNat + 1) →
          (∀ vext l, 2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
            TumbleValsRel tum h.d.mv.toNat vs.frame_dec vext vs.values →
            cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
            vext[l]?.getD 0#8 = 0xFF#8 → r = 2#64) →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' →
          Q (r, ()) m'

/-- Frame-parameterized version of `parseClauseSpec`. -/
public abbrev parseClauseSpecWith (F : ParseExtraFrame) : Spec [i64, i64] [i64] :=
  parseClauseGenSpecWith F ParseClauseHdrPres

public theorem parseClauseSpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (parseClauseSpecWith F) := by
  intro xs m Q X X' h
  rcases xs with ⟨hp, cend, ⟨⟩⟩
  rcases h with ⟨accCnf, F_cur, hd, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, hm, hpost⟩
  refine ⟨accCnf, F_cur, hd, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, hm, ?_⟩
  cases hpc : parseClause hd.d.mv.toNat (cnfBytes.drop i0) with
  | none =>
    simp only [hpc] at hpost ⊢
    exact hpost
  | some p =>
    simp only [hpc] at hpost ⊢
    exact hpost

public theorem parseClauseSpec_to_emp :
    Spec.Le parseClauseSpec (parseClauseSpecWith parseEmpFrame) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, hm, hpost⟩
  refine ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, ?_, ?_⟩
  · unfold parseEmpFrame; framecalc using hm
  · cases hpc : parseClause h.d.mv.toNat (cnfBytes.drop i0) with
    | none =>
      simp only [hpc] at hpost ⊢
      intro h' vs' m' hpr hb' hl' hgu23 hm'
      unfold parseEmpFrame at hm'
      exact hpost h' vs' m' hpr hb' hl' hgu23 (by framecalc using hm')
    | some p =>
      simp only [hpc] at hpost ⊢
      intro r h' vs' j m' hpos hlt hj hdrop hpr hb' hl' hcv' hcur' hti' htc' hvl' hr
        hr1 hr2 hu1 hu2 hgu23 hm'
      unfold parseEmpFrame at hm'
      exact hpost r h' vs' j m' hpos hlt hj hdrop hpr hb' hl' hcv' hcur' hti' htc' hvl' hr
        hr1 hr2 hu1 hu2 hgu23 (by framecalc using hm')

public theorem parseClauseSpecWith_from_unframed {F : ParseExtraFrame}
    (hF : ParseExtraFrameOk F) :
    Spec.Le (parseClauseSpecWith F) parseClauseSpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, hm, hpost⟩
  refine ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, F hp h ⋆ R,
    hb, hl, hcend, hfit, hi0, hcv, hcur, hcl, hti, htc, hvl, hsp, hent, ?_, ?_⟩
  · framecalc using hm
  · cases hpc : parseClause h.d.mv.toNat (cnfBytes.drop i0) with
    | none =>
      simp only [hpc] at hpost ⊢
      intro h' vs' m' hpr hb' hl' hgu23 hm'
      have hFeq := hF hp h h' hpr.cfg hpr.min_clr_len
      exact hpost h' vs' m' hpr hb' hl' hgu23 (by rw [← hFeq]; framecalc using hm')
    | some p =>
      simp only [hpc] at hpost ⊢
      intro r h' vs' j m' hpos hlt hj hdrop hpr hb' hl' hcv' hcur' hti' htc' hvl' hr
        hr1 hr2 hu1 hu2 hgu23 hm'
      have hFeq := hF hp h h' hpr.cfg hpr.min_clr_len
      exact hpost r h' vs' j m' hpos hlt hj hdrop hpr hb' hl' hcv' hcur' hti' htc' hvl' hr
        hr1 hr2 hu1 hu2 hgu23 (by rw [← hFeq]; framecalc using hm')

/-- Frame-parameterized version of `parseDimacsBodySpec`. -/
@[expose] public def parseDimacsBodySpecWith (F : ParseExtraFrame) : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem parseDimacsBodySpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (parseDimacsBodySpecWith F) := by xfree

public theorem parseDimacsBodySpec_to_emp :
    Spec.Le parseDimacsBodySpec (parseDimacsBodySpecWith parseEmpFrame) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨cnf_ptr, cnfBytes, i0, h, ext, vs, R, hpre, hm, hQ⟩
  refine ⟨cnf_ptr, cnfBytes, i0, h, ext, vs, R, hpre, ?_, fun r h' ext' vs' m' hpost hm' =>
    hQ r h' ext' vs' m' hpost (by unfold parseEmpFrame at hm'; framecalc using hm')⟩
  unfold parseEmpFrame; framecalc using hm

/-! ## 2. Framed Contracts for Unported External Callees -/

/-- Framed small-footprint contract for `kissat_assign_at_level(h, lit, rsn, alvl)` over
`ParseClauseMem hp h vs ⋆ F hp h`. -/
@[expose] public def assignAtLevelSpecWith (F : ParseExtraFrame) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseHdrBounds h ∧ ArrLensOk h parseClauseArrs vs ∧
      (ParseClauseMem hp h vs ⋆ F hp h ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        let v := lit.toNat / 2
        let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else rsn
        let unfl' := if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed
        ∀ flags' unass' qsi' qss' qf' ql' hl' qp' qn' hp' ps' phases' m',
          flags'.length = h.max_vars.toNat → phases'.length = h.max_vars.toNat →
          qp'.length = h.max_vars.toNat → qn'.length = h.max_vars.toNat →
          hp'.length = h.max_vars.toNat → ps'.length = h.max_vars.toNat →
          (alvl ≠ 0#32 →
            qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp ∧ qf' = h.q_first ∧
            ql' = h.q_last ∧ hl' = h.heap_len ∧ qp' = vs.q_prev ∧ qn' = vs.q_next ∧
            hp' = vs.heap ∧ ps' = vs.pos) →
          let h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned
            unass').set_unflushed unfl').set_q_search_idx qsi').set_q_search_stamp
            qss').set_q_first qf').set_q_last ql').set_heap_len hl'
          let vs' : ArrVals :=
            { vs with
              values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
              flags := flags'
              level := vs.level.set v alvl
              reason := vs.reason.set v rsn'
              trail := vs.trail.set h.trail_end.toNat lit
              trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
              phases := phases'
              q_prev := qp'
              q_next := qn'
              heap := hp'
              pos := ps' }
          (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q () m'

public abbrev assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  assignAtLevelSpecWith parseEmpFrame

public theorem assignAtLevelSpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (assignAtLevelSpecWith F) := by xfree

/-- Framed small-footprint contract for `kissat_new_clause(h, len, glue, red)` over
`ParseClauseMem hp h vs ⋆ F hp h`. -/
@[expose] public def newClauseSpecWith (F : ParseExtraFrame) :
    Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, len, _glue, _red, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      ParseHdrBounds h ∧ ArrLensOk h parseClauseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      len.toNat ≤ h.max_vars.toNat ∧
      (2 ≤ len.toNat →
        (∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat) ∧
        ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat))) ∧
      (ParseClauseMem hp h vs ⋆ F hp h ⋆ R) m ∧
      if len.toNat < 2 then Q (0xFFFFFFFF#64, ()) m
      else if len.toNat = 2 then
        ∀ r flags' wvec' wstk' wlen' wusable' nb' wsort' gu' m',
          let h' := (((h.set_wlen wlen').set_wusable wusable').set_num_binary nb')
          let vs' : ArrVals :=
            { vs with
              flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
              glue_used := gu' }
          (r = 0xFFFFFFFF#64 ∨ r = 0xFFFFFFFE#64) →
          ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
          CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'
      else
        ∀ r flags' arena' alen' wvec' wstk' wlen' wusable' fred' ni' nr' wsort' gu' m',
          let h' := (((((((h.set_arena_len alen').set_wlen wlen').set_wusable
            wusable').set_first_reducible fred').set_num_irred ni').set_num_redundant nr'))
          let vs' : ArrVals :=
            { vs with
              flags := flags', arena := arena', watch_vec := wvec', watch_stk := wstk',
              wsort := wsort', glue_used := gu' }
          (r = 0xFFFFFFFF#64 ∨ r = h.arena_len) →
          ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
          CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
          (∀ ref ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
            ref ∈ arenaClauseRefs arena' alen'.toNat) →
          (ArenaVarsNodup h.arena_len.toNat vs.arena →
            ArenaVarsNodup alen'.toNat arena') →
          (r = h.arena_len →
            alen'.toNat = h.arena_len.toNat + 3 + len.toNat ∧
            h.arena_len.toNat ∈ arenaClauseRefs arena' alen'.toNat ∧
            arenaClauseGarb arena' h.arena_len.toNat = false ∧
            arenaClauseLits arena' h.arena_len.toNat =
              (vs.tmp_lits.take len.toNat).map BitVec.toNat) →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

public abbrev newClauseSpec : Spec [i64, i32, i32, .bool] [i64] :=
  newClauseSpecWith parseEmpFrame

public theorem newClauseSpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (newClauseSpecWith F) := by xfree

/-- Header + unchanged-array update produced by `kissat_search_propagate` at `probing = 0`. -/
@[expose] public noncomputable def propSearchHdr (h : FullHdr)
    (unass unfl wlen wu fuel ctype cref c0 c1 oom te prop st qsi qss qf ql hl : BitVec 64) :
    FullHdr :=
  (((((((((((((((((h.set_unassigned unass).set_unflushed unfl).set_wlen wlen).set_wusable
    wu).set_fuel fuel).set_confl_type ctype).set_confl_ref cref).set_confl_lit0
    c0).set_confl_lit1 c1).set_oom oom).set_trail_end te).set_propagated prop).set_search_ticks
    st).set_q_search_idx qsi).set_q_search_stamp qss).set_q_first qf).set_q_last ql).set_heap_len hl

/-- Framed small-footprint contract for `kissat_search_propagate(h)` during `parse_dimacs_body_impl`
(`h.probing = 0#64`, `h.cur_level = 0#64`, `h.dense_mode = 0#64`). -/
@[expose] public def searchPropagateParseSpecWith (F : ParseExtraFrame) :
    Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ParseHdrBounds h ∧ ArrLensOk h parseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      h.probing = 0#64 ∧
      (ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64))
        (unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
          qsi' qss' qf' ql' hl' : BitVec 64)
        (vals' phases' : List (BitVec 8))
        (flags' lvl' rsns' trl' tp' wvec' arena' wstk' wsort' delayed'
          qp' qn' qs' hp' ps' gu' : List (BitVec 32))
        (sc' : List (BitVec 64))
        (m' : Mem 64),
        let h' := propSearchHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1'
          oom' te' prop' st' qsi' qss' qf' ql' hl'
        let vs' : ArrVals :=
          { vs with
            values := vals', flags := flags', level := lvl', reason := rsns',
            trail := trl', trail_pos := tp', watch_vec := wvec', arena := arena',
            watch_stk := wstk', phases := phases', wsort := wsort', delayed := delayed',
            q_prev := qp', q_next := qn', q_stamp := qs', heap := hp', pos := ps',
            score := sc', glue_used := gu' }
        M6Geom hp ext' → ParseHdrBounds h' → ArrLensOk h' parseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' → DenseWatchLargeOk h' vs' →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 0#64 → h'.propagated = h'.trail_end ∧ (h.oom = 0#64 → h'.oom = 0#64)) →
        (r = 1#64 → h'.oom = 0#64 ∧ F0.Unsat) →
        (r = 2#64 → h'.oom ≠ 0#64 ∨ h'.fuel = 0#64) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ParseM6Mem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

public abbrev searchPropagateParseSpec : Spec [i64] [i64] :=
  searchPropagateParseSpecWith parseEmpFrame

public theorem searchPropagateParseSpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (searchPropagateParseSpecWith F) := by xfree

/-- Framed small-footprint contract for `kissat_defrag_vectors(h)` over
`ParseM6Mem hp h ext vs ⋆ F hp h`. -/
@[expose] public def defragVectorsSpecWith (F : ParseExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ ParseHdrBounds h ∧ ArrLensOk h parseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (wlen' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable 0#64
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        wlen'.toNat ≤ h.wcap.toNat →
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        wsort'.length = 2 * h.max_vars.toNat →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' → Q () m'

public abbrev defragVectorsSpec : Spec [i64] [] :=
  defragVectorsSpecWith parseEmpFrame

public theorem defragVectorsSpecWith_xfree (F : ParseExtraFrame) :
    Spec.XFree (defragVectorsSpecWith F) := by xfree

/-! ## 5. Strict/Soft Header Bounds & Legacy-Compatible Internal Call Wrappers -/

/-- Core header fields preserved across `kissat_activate_literal` and `kissat_parse_clause`. -/
public structure ParseClauseBodyHdrPres (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_level : h'.cur_level = h.cur_level
  propagated : h'.propagated = h.propagated
  fuel : h'.fuel = h.fuel
  oom : h'.oom = h.oom
  probing : h'.probing = h.probing
  inconsistent : h'.inconsistent = h.inconsistent
  dense_mode : h'.dense_mode = h.dense_mode
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len

public theorem parseClauseBodyHdrPres_refl (h : FullHdr) : ParseClauseBodyHdrPres h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem parseClauseBodyHdrPres_trans {h1 h2 h3 : FullHdr}
    (h12 : ParseClauseBodyHdrPres h1 h2) (h23 : ParseClauseBodyHdrPres h2 h3) :
    ParseClauseBodyHdrPres h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.cur_level.trans h12.cur_level,
   h23.propagated.trans h12.propagated, h23.fuel.trans h12.fuel, h23.oom.trans h12.oom,
   h23.probing.trans h12.probing, h23.inconsistent.trans h12.inconsistent,
   h23.dense_mode.trans h12.dense_mode, h23.tmp_len.trans h12.tmp_len,
   h23.min_clr_len.trans h12.min_clr_len⟩

public theorem parseClauseBodyHdrPres_of_pres {h h' : FullHdr} (hp : ParseClauseHdrPres h h') :
    ParseClauseBodyHdrPres h h' :=
  ⟨hp.cfg, hp.cur_level, hp.propagated, hp.fuel, hp.oom, hp.probing, hp.inconsistent,
   hp.dense_mode, hp.tmp_len, hp.min_clr_len⟩

public theorem parseClauseBodyHdrPres_set_d {h0 h : FullHdr} (hp : ParseClauseBodyHdrPres h0 h)
    (cur' val' : BitVec 64) :
    ParseClauseBodyHdrPres h0 (h.set_d { h.d with cur := cur', val := val' }) :=
  ⟨hp.cfg, hp.cur_level, hp.propagated, hp.fuel, hp.oom, hp.probing, hp.inconsistent,
   hp.dense_mode, hp.tmp_len, hp.min_clr_len⟩

public theorem parseClauseBodyHdrPres_set_ext_cv {h0 h : FullHdr}
    (hp : ParseClauseBodyHdrPres h0 h) (el' cv' : BitVec 64) :
    ParseClauseBodyHdrPres h0 ((h.set_extend_len el').set_cur_vars cv') :=
  ⟨hp.cfg, hp.cur_level, hp.propagated, hp.fuel, hp.oom, hp.probing, hp.inconsistent,
   hp.dense_mode, hp.tmp_len, hp.min_clr_len⟩

/-- Trailing scratch header counters preserved by canonical `kissat_activate_literal` /
`kissat_parse_clause`. -/
@[expose] public def ParseClauseTailPres (h h' : FullHdr) : Prop :=
  h'.delayed_len = h.delayed_len ∧ h'.search_ticks = h.search_ticks ∧ h'.stable = h.stable

public theorem parseClauseTailPres_refl (h : FullHdr) : ParseClauseTailPres h h :=
  ⟨rfl, rfl, rfl⟩

public theorem parseClauseTailPres_trans {h1 h2 h3 : FullHdr}
    (h12 : ParseClauseTailPres h1 h2) (h23 : ParseClauseTailPres h2 h3) :
    ParseClauseTailPres h1 h3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

public theorem parseClauseTailPres_of_pres {h h' : FullHdr} (hp : ParseClauseHdrPres h h') :
    ParseClauseTailPres h h' :=
  ⟨hp.delayed_len, hp.search_ticks, hp.stable⟩

public theorem parseClauseHdrPres_of_body_tail {h h' : FullHdr}
    (hb : ParseClauseBodyHdrPres h h') (ht : ParseClauseTailPres h h') :
    ParseClauseHdrPres h h' :=
  ⟨hb.cfg, hb.cur_level, hb.propagated, hb.fuel, hb.oom, hb.probing, hb.inconsistent,
   hb.dense_mode, hb.tmp_len, hb.min_clr_len, ht.1, ht.2.1, ht.2.2⟩

/-- Strictness- and frame-parameterized `kissat_parse_clause` spec over `ParseClauseMem`. -/
@[expose] public def parseClauseStrictSpecWith (F : ParseExtraFrame) (strict : Bool) :
    Spec [i64, i64] [i64] :=
  parseClauseGenSpecWith F
    (fun h h' => ParseClauseBodyHdrPres h h' ∧ (strict = true → ParseClauseTailPres h h'))

public theorem parseClauseSpecWith_to_strict {F : ParseExtraFrame} :
    Spec.Le (parseClauseSpecWith F) (parseClauseStrictSpecWith F true) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X
    ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R,
      hb, hl, hcend, hfit, hi0, hcv, hdcur, hcl0, hti, htc, hvb, hsp, hent, hm, hQ⟩
  refine ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0, R,
    hb, hl, hcend, hfit, hi0, hcv, hdcur, hcl0, hti, htc, hvb, hsp, hent, hm, ?_⟩
  cases hpc : parseClause h.d.mv.toNat (List.drop i0 cnfBytes)
  · rw [hpc] at hQ; dsimp only at hQ ⊢
    intro h' vs' m' ⟨hbh, hth⟩ hb' hl' hgu23 hm'
    exact hQ h' vs' m' (parseClauseHdrPres_of_body_tail hbh (hth rfl)) hb' hl' hgu23 hm'
  · rename_i p; rcases p with ⟨cl, rest⟩
    rw [hpc] at hQ; dsimp only at hQ ⊢
    intro r h' vs' j m' hpos hj hi' hdrop ⟨hbh, hth⟩ hb' hl' hcv' hdcur' hti' htc' hvb'
      hr hr1 hr2 hu0 huff hgu23 hm'
    exact hQ r h' vs' j m' hpos hj hi' hdrop (parseClauseHdrPres_of_body_tail hbh (hth rfl))
      hb' hl' hcv' hdcur' hti' htc' hvb' hr hr1 hr2 hu0 huff hgu23 hm'

/-- Minimal body-loop preservation across `kissat_parse_clause` (`none` arm has `cfg, fuel,
probing`; `some` arm adds `cur_level, oom`). -/
public structure ParseClauseMinPres (hasSome : Bool) (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  fuel : h'.fuel = h.fuel
  probing : h'.probing = h.probing
  cur_level : hasSome = true → h'.cur_level = h.cur_level
  oom : hasSome = true → h'.oom = h.oom

public theorem parseClauseMinPres_of_pres {hasSome : Bool} {h h' : FullHdr}
    (hp : ParseClauseHdrPres h h') : ParseClauseMinPres hasSome h h' :=
  ⟨hp.cfg, hp.fuel, hp.probing, fun _ => hp.cur_level, fun _ => hp.oom⟩

/-- `ParseHdrBounds` parameterized by `strict` (when `strict = false`, omits `extend_len ≤
extend_cap`, matching legacy `fullIngestClTumSpec` `none`/`r=2,3` and `fullParseBodyM6Spec`
`r=0,20`). -/
public structure ParseHdrSoftBounds (strict : Bool) (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  mv_lt : h.d.mv.toNat < dimacsBound
  mv_le_max : h.d.mv.toNat ≤ h.max_vars.toNat
  nc_lt : h.d.nc.toNat < dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  extend_len_le : strict = true → h.extend_len.toNat ≤ h.extend_cap.toNat

public theorem parseHdrBounds_to_soft (strict : Bool) {h : FullHdr} (hb : ParseHdrBounds h) :
    ParseHdrSoftBounds strict h :=
  ⟨hb.dense, hb.mv_lt, hb.mv_le_max, hb.nc_lt, hb.delayed_cap_lt, hb.extend_cap_lt,
   hb.tmp_len_le, fun _ => hb.extend_len_le⟩

public theorem parseHdrSoftBounds_to_bounds {h : FullHdr} (hb : ParseHdrSoftBounds true h) :
    ParseHdrBounds h :=
  ⟨hb.dense, hb.mv_lt, hb.mv_le_max, hb.nc_lt, hb.delayed_cap_lt, hb.extend_cap_lt,
   hb.extend_len_le rfl, hb.tmp_len_le⟩

public theorem parseHdrSoftBounds_weaken {s1 s2 : Bool} {h : FullHdr} (hle : s2 = true → s1 = true)
    (hb : ParseHdrSoftBounds s1 h) : ParseHdrSoftBounds s2 h :=
  ⟨hb.dense, hb.mv_lt, hb.mv_le_max, hb.nc_lt, hb.delayed_cap_lt, hb.extend_cap_lt,
   hb.tmp_len_le, fun h2 => hb.extend_len_le (hle h2)⟩

public theorem parseHdrSoftBounds_set_d_cur_val {strict : Bool} {h : FullHdr}
    (hb : ParseHdrSoftBounds strict h) (cur' val' : BitVec 64) :
    ParseHdrSoftBounds strict (h.set_d { h.d with cur := cur', val := val' }) :=
  ⟨denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl,
   by dsimp [FullHdr.set_d]; exact hb.mv_lt,
   by dsimp [FullHdr.set_d]; exact hb.mv_le_max,
   by dsimp [FullHdr.set_d]; exact hb.nc_lt,
   hb.delayed_cap_lt, hb.extend_cap_lt, hb.tmp_len_le, hb.extend_len_le⟩

public theorem parseHdrSoftBounds_set_oom {strict : Bool} {h : FullHdr}
    (hb : ParseHdrSoftBounds strict h) (o : BitVec 64) :
    ParseHdrSoftBounds strict (h.set_oom o) :=
  ⟨denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl,
   hb.mv_lt, hb.mv_le_max, hb.nc_lt, hb.delayed_cap_lt, hb.extend_cap_lt,
   hb.tmp_len_le, hb.extend_len_le⟩

public theorem parseHdrSoftBounds_set_extend_len {strict : Bool} {h : FullHdr}
    (hb : ParseHdrSoftBounds strict h) {elen' : BitVec 64}
    (he : strict = true → elen'.toNat ≤ h.extend_cap.toNat) :
    ParseHdrSoftBounds strict (h.set_extend_len elen') :=
  ⟨denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl,
   hb.mv_lt, hb.mv_le_max, hb.nc_lt, hb.delayed_cap_lt, hb.extend_cap_lt,
   hb.tmp_len_le, he⟩

/-- Parameterized body postcondition unifying canonical `ParseBodyPost` (`strict = true`) and
legacy `fullParseBodyM6Spec` (`strict = false`). -/
public structure ParseBodyRes (strict : Bool) (hp : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (h : FullHdr) (vs : ArrVals) (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
    (vs' : ArrVals) : Prop where
  m6 : M6Geom hp ext'
  cfg : h.CfgEq h'
  bounds : ParseHdrSoftBounds (decide (r = 1#64) || strict) h'
  lens : ArrLensOk h' parseArrs vs'
  fuel : h'.fuel = h.fuel
  probing : h'.probing = 0#64
  min_clr_len : strict = true → h'.min_clr_len = h.min_clr_len
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  oom_ok : r ≠ 0#64 → h'.oom = 0#64
  r20_unsat : r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat
  r1_inv : r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
    ParseSparseInv (shiftDownCnf cnf) h' vs' ∧ h'.cur_level = 0#64
  unit_trace : UnitUnsatTrace h.d.mv.toNat (List.take (2 * h.d.mv.toNat) vs.values)
    (List.drop i0 cnfBytes) h.d.nc.toNat → r = 20#64
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

public theorem parseBodyRes_of_post {strict : Bool} {hp : BitVec 64} {cnfBytes : List UInt8}
    {i0 : Nat} {h : FullHdr} {vs : ArrVals} {r : BitVec 64} {h' : FullHdr}
    {ext' : List (BitVec 64)} {vs' : ArrVals}
    (hpst : ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs') :
    ParseBodyRes strict hp cnfBytes i0 h vs r h' ext' vs' :=
  ⟨hpst.m6, hpst.cfg, parseHdrBounds_to_soft _ hpst.bounds, hpst.lens, hpst.fuel, hpst.probing,
   fun _ => hpst.min_clr_len, hpst.ret_cases, hpst.oom_ok, hpst.r20_unsat, hpst.r1_inv,
   hpst.unit_trace, hpst.glue_used23_eq⟩

public theorem parseBodyRes_to_post {hp : BitVec 64} {cnfBytes : List UInt8} {i0 : Nat}
    {h : FullHdr} {vs : ArrVals} {r : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)}
    {vs' : ArrVals} (hres : ParseBodyRes true hp cnfBytes i0 h vs r h' ext' vs') :
    ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' :=
  ⟨hres.m6, hres.cfg, parseHdrSoftBounds_to_bounds (by simpa using hres.bounds), hres.lens,
   hres.fuel, hres.probing, hres.min_clr_len rfl, hres.ret_cases, hres.oom_ok, hres.r20_unsat,
   hres.r1_inv, hres.unit_trace, hres.glue_used23_eq⟩

/-- Frame- and strictness-parameterized `kissat_parse_dimacs_body_impl` spec. -/
@[expose] public def parseDimacsBodyResSpecWith (F : ParseExtraFrame) (strict : Bool) :
    Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        ParseBodyRes strict hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public theorem parseDimacsBodySpecWith_of_res {F : ParseExtraFrame} :
    Spec.Le (parseDimacsBodySpecWith F) (parseDimacsBodyResSpecWith F true) := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X ⟨cnf_ptr, cnfBytes, i0, h, ext, vs, R, hpre, hm, hQ⟩
  refine ⟨cnf_ptr, cnfBytes, i0, h, ext, vs, R, hpre, hm, fun r h' ext' vs' m' hres hm' =>
    hQ r h' ext' vs' m' (parseBodyRes_to_post hres) hm'⟩

/-- Frame- and strictness-parameterized `kissat_activate_literal` call spec over
`ParseClauseMem` (allows `.phases`/`.wsort` updates as needed by legacy `Shim`). -/
@[expose] public def activateLiteralCallSpecWith (F : ParseExtraFrame) (strict : Bool) :
    Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseHdrBounds h ∧
      ArrLensOk h parseClauseArrs vs ∧
      (ParseClauseMem hp h vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ParseClauseBodyHdrPres h h' →
        (strict = true → ParseClauseTailPres h h') →
        h'.d = h.d →
        h'.cur_vars = h.cur_vars →
        h'.arena_len = h.arena_len →
        h'.wlen = h.wlen →
        h'.trail_end = h.trail_end →
        h'.extend_len = h.extend_len →
        ArrLensOk h' parseClauseArrs vs' →
        (∀ a, a ∈ parseClauseArrs → a ∉ activateArrs → a ≠ .phases → a ≠ .wsort →
          vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem activateLiteralCallSpec_of_unframed {F : ParseExtraFrame} (hF : ParseExtraFrameOk F)
    (strict : Bool) :
    Spec.Le (activateLiteralCallSpecWith F strict) activateLiteralSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hm, hQ⟩
  have hm_c := parseClauseMem_carve_sub activateArrs activateArrs_sub_parseClause activateArrs_nodup
    hp h vs (F hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  have hab : ActivateBounds h :=
    ⟨hb.dense.max_vars_lt, hb.dense.cur_vars_le⟩
  have hl_act : ArrLensOk h activateArrs vs := fun a ha =>
    hl a (activateArrs_sub_parseClause ha)
  have hm_act : (ActivateMem hp h vs ⋆
      (ArrSet h (parseClauseArrs.filter (· ∉ activateArrs)) vs ⋆ F hp h ⋆ R)) m := by
    dsimp only [ActivateMem]
    exact sep_cast hm_c (by ac_rfl)
  refine ⟨h, vs, ArrSet h (parseClauseArrs.filter (· ∉ activateArrs)) vs ⋆ F hp h ⋆ R,
    hab, hl_act, hm_act, ?_⟩
  intro unass' ql' qf' qcs' qsi' qss' hl' vs_act' m' h' hl_act' hgu23 hm'
  let vs' := mergeArrVals activateArrs vs_act' vs
  have hm'1 : (Eq (h'.At hp) ⋆ ArrSet h' activateArrs vs_act' ⋆
      (ArrSet h (parseClauseArrs.filter (· ∉ activateArrs)) vs ⋆ (F hp h ⋆ R))) m' := by
    dsimp only [ActivateMem] at hm'
    exact sep_cast hm' (by ac_rfl)
  have hm_mrg := parseClauseMem_merge_sub activateArrs activateArrs_sub_parseClause
    activateArrs_nodup hp (h' := h') rfl (vs := vs) (vs' := vs_act')
    (Rest := F hp h ⋆ R) hm'1
  have hm_out : (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← hF hp h h' rfl rfl]
    exact sep_cast hm_mrg (by ac_rfl)
  have hbh : ParseClauseBodyHdrPres h h' := by
    dsimp only [h', activateHdr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hth : ParseClauseTailPres h h' := by
    dsimp only [h', activateHdr]
    exact ⟨rfl, rfl, rfl⟩
  exact hQ h' vs' m' hbh (fun _ => hth)
    rfl rfl rfl rfl rfl rfl (arrLensOk_merge_sub rfl hl_act' hl)
    (fun a _ hna _ _ => mergeArrVals_not_mem hna)
    (by
      have hgu_eq : vs'.glue_used = vs_act'.glue_used := by
        change (mergeArrVals activateArrs vs_act' vs).get .glue_used = vs_act'.get .glue_used
        exact mergeArrVals_mem (by decide)
      rw [hgu_eq]; exact hgu23)
    hm_out

/-- Frame-parameterized `kissat_tumble_finish` spec over `ParseM6Mem`. -/
@[expose] public def tumbleFinishBodySpecWith (F : ParseExtraFrame) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseHdrSoftBounds false h ∧ h.cur_level = 0#64 ∧
      ArrLensOk h parseArrs vs ∧
      (ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (elen' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := h.set_extend_len elen'
        ArrLensOk h' parseArrs vs' →
        (∀ a, a ∈ parseArrs → a ∉ tumbleFinishArrs → vs' a = vs a) →
        (h.d.mv.toNat < h.extend_cap.toNat → elen' = h.d.mv + 1#64) →
        (¬ h.d.mv.toNat < h.extend_cap.toNat → elen' = h.extend_len ∧ vs' = vs) →
        (ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

public theorem tumbleFinishBodySpec_of_unframed {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) :
    Spec.Le (tumbleFinishBodySpecWith F) tumbleFinishSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hb, _, hl, hm, hQ⟩
  have hm_c := parseM6Mem_carve_sub tumbleFinishArrs tumbleFinishArrs_sub_parse
    tumbleFinishArrs_nodup hp h ext vs (F hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  have htb : TumbleFinishBounds h :=
    ⟨hb.dense.max_vars_lt, hb.mv_lt, hb.mv_le_max, hb.extend_cap_lt⟩
  have hl_tf : ArrLensOk h tumbleFinishArrs vs := fun a ha =>
    hl a (tumbleFinishArrs_sub_parse ha)
  have hm_c' : (TumbleFinishMem hp h vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (· ∉ tumbleFinishArrs)) vs ⋆ F hp h ⋆ R)) m := by
    dsimp only [TumbleFinishMem]
    exact sep_cast hm_c (by ac_rfl)
  refine ⟨h, vs, array64 (hp - 2304#64) ext ⋆
      ArrSet h (parseArrs.filter (· ∉ tumbleFinishArrs)) vs ⋆ F hp h ⋆ R,
    htb, hl_tf, hm_c', ?_⟩
  intro elen' vs_tf' m' h' hl_tf' hlt hge hm'
  let vs' := mergeArrVals tumbleFinishArrs vs_tf' vs
  have hm'1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' tumbleFinishArrs vs_tf' ⋆
      (ArrSet h (parseArrs.filter (· ∉ tumbleFinishArrs)) vs ⋆ (F hp h ⋆ R))) m' := by
    dsimp only [TumbleFinishMem] at hm'
    exact sep_cast hm' (by ac_rfl)
  have hm_mrg := parseM6Mem_merge_sub tumbleFinishArrs tumbleFinishArrs_sub_parse
    tumbleFinishArrs_nodup hp (h' := h') rfl (vs := vs) (vs' := vs_tf')
    (Rest := F hp h ⋆ R) hm'1
  have hm_out : (ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' := by
    rw [← hF hp h h' rfl rfl]
    exact sep_cast hm_mrg (by ac_rfl)
  have hge' : ¬ h.d.mv.toNat < h.extend_cap.toNat → elen' = h.extend_len ∧ vs' = vs := by
    intro hnot
    obtain ⟨he, hv⟩ := hge hnot
    refine ⟨he, ?_⟩
    dsimp only [vs']
    rw [hv]
    apply ArrVals.ext
    intro a
    by_cases ha : a ∈ tumbleFinishArrs
    · exact mergeArrVals_mem ha
    · exact mergeArrVals_not_mem ha
  exact hQ elen' vs' m' (arrLensOk_merge_sub rfl hl_tf' hl)
    (fun a _ hntf => mergeArrVals_not_mem hntf) hlt hge' hm_out

private theorem merge_clause_get (t : ArrayFieldTag) (ht : t ∈ parseClauseArrs)
    (vs vs' : ArrVals) :
    (mergeArrVals parseClauseArrs vs' vs).get t = vs'.get t :=
  mergeArrVals_mem ht

public theorem parseSparseInvW_merge_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs') :
    ParseSparseInvW F0 F_cur h (mergeArrVals parseClauseArrs vs' vs) := by
  have hw := coreWitnessInv_congr_vals (vs₁ := vs') (vs₂ := mergeArrVals parseClauseArrs vs' vs)
    (merge_clause_get .values (by decide) vs vs')
    (merge_clause_get .level (by decide) vs vs')
    (merge_clause_get .reason (by decide) vs vs')
    (merge_clause_get .trail (by decide) vs vs')
    (merge_clause_get .trail_pos (by decide) vs vs')
    (merge_clause_get .frame_trail (by decide) vs vs')
    (merge_clause_get .watch_vec (by decide) vs vs')
    (merge_clause_get .arena (by decide) vs vs')
    (merge_clause_get .watch_stk (by decide) vs vs')
    hsp.witness
  have hwat := Proofs.Dense.denseWatchLargeOk_congr hsp.watch_ok rfl rfl rfl rfl
    (merge_clause_get .arena (by decide) vs vs').symm
    (merge_clause_get .watch_vec (by decide) vs vs').symm
    (merge_clause_get .watch_stk (by decide) vs vs').symm
  have hm := hsp.marks_clear
  have han := hsp.arena_nodup
  have hll := hsp.last_learned
  refine ⟨hw, hwat, hsp.cur_level_zero, ?_, ?_, ?_, hsp.extend_len_le, hsp.dense_zero⟩
  · change ParseMarksZero h ((mergeArrVals parseClauseArrs vs' vs).get .mark)
      ((mergeArrVals parseClauseArrs vs' vs).get .lit_mark)
    rw [merge_clause_get .mark (by decide) vs vs', merge_clause_get .lit_mark (by decide) vs vs']
    exact hm
  · change ArenaVarsNodup h.arena_len.toNat ((mergeArrVals parseClauseArrs vs' vs).get .arena)
    rw [merge_clause_get .arena (by decide) vs vs']
    exact han
  · change LastLearnedWf h.arena_len.toNat ((mergeArrVals parseClauseArrs vs' vs).get .arena)
      ((mergeArrVals parseClauseArrs vs' vs).get .last_learned)
    rw [merge_clause_get .arena (by decide) vs vs',
      merge_clause_get .last_learned (by decide) vs vs']
    exact hll

/-- Frame- and strictness-parameterized `kissat_parse_clause` spec over `ParseM6Mem`
(compatible with both canonical `parseClauseSpec` and legacy `Shim` `fullIngestClTumSpec`). -/
@[expose] public def parseClauseBodySpecWith (F : ParseExtraFrame) (strict : Bool) :
    Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (accCnf : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (R : Mem 64 → Prop),
      ParseHdrBounds h ∧
      ArrLensOk h parseArrs vs ∧
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      i0 ≤ cnfBytes.length ∧
      (h.cur_vars.toNat =
        if h.d.mv.toNat < h.extend_cap.toNat then h.extend_len.toNat else h.d.mv.toNat) ∧
      h.d.cur = cnf_ptr + BitVec.ofNat 64 i0 ∧
      h.cur_level = 0#64 ∧
      TumbleInv (decide (h.d.mv.toNat < h.extend_cap.toNat))
        h.d.mv.toNat h.extend_len.toNat vs.frame_dec ∧
      TumbleCovers (decide (h.d.mv.toNat < h.extend_cap.toNat))
        vs.frame_dec (shiftDownCnf accCnf) ∧
      CnfVarsLt h.d.mv.toNat (shiftDownCnf accCnf) ∧
      ParseSparseInvW (CNF.relabel (tumblePi (decide (h.d.mv.toNat < h.extend_cap.toNat))
        vs.frame_dec) (shiftDownCnf accCnf)) F_cur h vs ∧
      (CNF.relabel (tumblePi (decide (h.d.mv.toNat < h.extend_cap.toNat)) vs.frame_dec)
        (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur) ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      match parseClause h.d.mv.toNat (List.drop i0 cnfBytes) with
      | none =>
        ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
          ParseClauseMinPres false h h' →
          (strict = true → ParseClauseHdrPres h h') →
          ParseHdrSoftBounds strict h' →
          ArrLensOk h' parseArrs vs' →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
          Q (0#64, ()) m'
      | some (cl, rest) =>
        ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (j : Nat) (m' : Mem 64),
          (∀ lit : Literal Nat, lit ∈ cl.literals → 1 ≤ lit.fst) →
          i0 < j → j ≤ cnfBytes.length → List.drop j cnfBytes = rest →
          ParseClauseMinPres true h h' →
          (strict = true → ParseClauseHdrPres h h') →
          ParseHdrSoftBounds (decide (r = 1#64) || strict) h' →
          ArrLensOk h' parseArrs vs' →
          (h'.cur_vars.toNat =
            if h.d.mv.toNat < h.extend_cap.toNat then h'.extend_len.toNat else h.d.mv.toNat) →
          h'.d.cur = cnf_ptr + BitVec.ofNat 64 j →
          TumbleInv (decide (h.d.mv.toNat < h.extend_cap.toNat))
            h.d.mv.toNat h'.extend_len.toNat vs'.frame_dec →
          TumbleCovers (decide (h.d.mv.toNat < h.extend_cap.toNat))
            vs'.frame_dec (shiftDownCnf (accCnf.add cl)) →
          CnfVarsLt h.d.mv.toNat (shiftDownCnf (accCnf.add cl)) →
          (r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
          (r = 1#64 → ∃ F_cur',
            ParseSparseInvW (CNF.relabel (tumblePi (decide (h.d.mv.toNat < h.extend_cap.toNat))
              vs'.frame_dec) (shiftDownCnf (accCnf.add cl))) F_cur' h' vs' ∧
            (CNF.relabel (tumblePi (decide (h.d.mv.toNat < h.extend_cap.toNat)) vs'.frame_dec)
              (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur')) →
          (r = 2#64 → (shiftDownCnf (accCnf.add cl)).Unsat) →
          (∀ (vext : List (BitVec 8)) (l : Nat),
            2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
            TumbleValsRel (decide (h.d.mv.toNat < h.extend_cap.toNat))
              h.d.mv.toNat vs.frame_dec vext vs.values →
            TumbleUnusedZero (decide (h.d.mv.toNat < h.extend_cap.toNat))
              h.d.mv.toNat h.extend_len.toNat vs.values →
            cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
            vext[l]?.getD 0#8 = 0#8 →
            r = 1#64 ∧
            TumbleValsRel (decide (h.d.mv.toNat < h.extend_cap.toNat))
              h.d.mv.toNat vs'.frame_dec ((vext.set l 1#8).set (l ^^^ 1) 255#8) vs'.values ∧
            TumbleUnusedZero (decide (h.d.mv.toNat < h.extend_cap.toNat))
              h.d.mv.toNat h'.extend_len.toNat vs'.values ∧
            h'.trail_end.toNat = h.trail_end.toNat + 1) →
          (∀ (vext : List (BitVec 8)) (l : Nat),
            2 * h.d.mv.toNat ≤ vext.length → l < 2 * h.d.mv.toNat →
            TumbleValsRel (decide (h.d.mv.toNat < h.extend_cap.toNat))
              h.d.mv.toNat vs.frame_dec vext vs.values →
            cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
            vext[l]?.getD 0#8 = 255#8 → r = 2#64) →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
          Q (r, ()) m'

public theorem parseClauseBodySpec_of_unframed {F : ParseExtraFrame} (hF : ParseExtraFrameOk F)
    (strict : Bool) :
    Spec.Le (parseClauseBodySpecWith F strict) parseClauseSpec := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X
    ⟨accCnf, F_cur, h, ext, vs, cnf_ptr, cnfBytes, i0, R,
      hb, hl, hcend, hfit, hi0, hcv, hdcur, hcl0, hti, htc, hvb, hsp, hent, hm, hQ⟩
  have hm_c := parseM6Mem_carve_sub parseClauseArrs parseClauseArrs_sub_parse parseClauseArrs_nodup
    hp h ext vs (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) m (sep_cast hm (by ac_rfl))
  have hl_cl : ArrLensOk h parseClauseArrs vs := fun a ha =>
    hl a (parseClauseArrs_sub_parse ha)
  have hm_cl : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h vs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (parseArrs.filter (· ∉ parseClauseArrs)) vs ⋆ F hp h ⋆ R)) m := by
    dsimp only [ParseClauseMem]
    exact sep_cast hm_c (by ac_rfl)
  refine ⟨accCnf, F_cur, h, vs, cnf_ptr, cnfBytes, i0,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (parseArrs.filter (· ∉ parseClauseArrs)) vs ⋆ F hp h ⋆ R,
    hb, hl_cl, hcend, hfit, hi0, hcv, hdcur, hcl0, hti, htc, hvb, hsp, hent, hm_cl, ?_⟩
  cases hpc : parseClause h.d.mv.toNat (List.drop i0 cnfBytes)
  · rw [hpc] at hQ; dsimp only at hQ ⊢
    intro h' vs_cl' m' hpres hb' hl_cl' hgu23 hm'
    let vs' := mergeArrVals parseClauseArrs vs_cl' vs
    have hm'1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' parseClauseArrs vs_cl' ⋆
        (ArrSet h (parseArrs.filter (· ∉ parseClauseArrs)) vs ⋆
          (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R))) m' := by
      dsimp only [ParseClauseMem] at hm'
      exact sep_cast hm' (by ac_rfl)
    have hm_mrg := parseM6Mem_merge_sub parseClauseArrs parseClauseArrs_sub_parse
      parseClauseArrs_nodup hp hpres.cfg (vs := vs) (vs' := vs_cl')
      (Rest := bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) hm'1
    have hm_out : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' := by
      rw [← hF hp h h' hpres.cfg hpres.min_clr_len]
      exact sep_cast hm_mrg (by ac_rfl)
    exact hQ h' vs' m' (parseClauseMinPres_of_pres hpres) (fun _ => hpres)
      (parseHdrBounds_to_soft strict hb') (arrLensOk_merge_sub hpres.cfg hl_cl' hl)
      (by
        have hgu_m : vs'.glue_used = vs_cl'.glue_used :=
          merge_clause_get .glue_used (by decide) vs vs_cl'
        rw [hgu_m]; exact hgu23)
      hm_out
  · rename_i p; rcases p with ⟨cl, rest⟩
    rw [hpc] at hQ; dsimp only at hQ ⊢
    intro r h' vs_cl' j m' hpos hj hi' hdrop hpres hb' hl_cl' hcv' hdcur' hti' htc' hvb' hr
      hr1 hr2 hu0 huff hgu23 hm'
    let vs' := mergeArrVals parseClauseArrs vs_cl' vs
    have hm'1 : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' parseClauseArrs vs_cl' ⋆
        (ArrSet h (parseArrs.filter (· ∉ parseClauseArrs)) vs ⋆
          (bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R))) m' := by
      dsimp only [ParseClauseMem] at hm'
      exact sep_cast hm' (by ac_rfl)
    have hm_mrg := parseM6Mem_merge_sub parseClauseArrs parseClauseArrs_sub_parse
      parseClauseArrs_nodup hp hpres.cfg (vs := vs) (vs' := vs_cl')
      (Rest := bytes cnf_ptr cnfBytes ⋆ F hp h ⋆ R) hm'1
    have hm_out : (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext vs' ⋆ F hp h' ⋆ R) m' := by
      rw [← hF hp h h' hpres.cfg hpres.min_clr_len]
      exact sep_cast hm_mrg (by ac_rfl)
    have hfd_eq : vs'.frame_dec = vs_cl'.frame_dec := by
      change (mergeArrVals parseClauseArrs vs_cl' vs).get .frame_dec = vs_cl'.get .frame_dec
      exact mergeArrVals_mem (by decide)
    have hvals_eq : vs'.values = vs_cl'.values := by
      change (mergeArrVals parseClauseArrs vs_cl' vs).get .values = vs_cl'.get .values
      exact mergeArrVals_mem (by decide)
    have hgu_eq : vs'.glue_used = vs_cl'.glue_used :=
      merge_clause_get .glue_used (by decide) vs vs_cl'
    refine hQ r h' vs' j m' hpos hj hi' hdrop (parseClauseMinPres_of_pres hpres) (fun _ => hpres)
      (parseHdrBounds_to_soft _ hb') (arrLensOk_merge_sub hpres.cfg hl_cl' hl) hcv' hdcur'
      (by rw [hfd_eq]; exact hti') (by rw [hfd_eq]; exact htc') hvb' hr ?_ hr2 ?_ huff
      (by rw [hgu_eq]; exact hgu23) hm_out
    · intro hr1_eq
      obtain ⟨F_cur', hsp', hent'⟩ := hr1 hr1_eq
      refine ⟨F_cur', ?_, ?_⟩
      · have hsp_m : ParseSparseInvW (CNF.relabel (tumblePi
            (decide (h.d.mv.toNat < h.extend_cap.toNat)) vs_cl'.frame_dec)
            (shiftDownCnf (accCnf.add cl))) F_cur' h' vs' := by
          dsimp only [vs']
          exact parseSparseInvW_merge_clause hsp'
        rw [hfd_eq]; exact hsp_m
      · rw [hfd_eq]; exact hent'
    · intro vext l hv_len hl_lt hrel hunz hcl hv0
      obtain ⟨hr_eq, hrel', hunz', hte'⟩ := hu0 vext l hv_len hl_lt hrel hunz hcl hv0
      rw [hfd_eq, hvals_eq]
      exact ⟨hr_eq, hrel', hunz', hte'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse
