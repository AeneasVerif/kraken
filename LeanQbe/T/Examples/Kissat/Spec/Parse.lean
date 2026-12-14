/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Parse` (`Spec.Parse`)

Coalesced specification module defining `Parse` contracts and `specs` matching
`Src.Parse.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint M6 contract for `kissat_parse_dimacs_body_impl(h, cnf_end)`. -/
@[expose] def parseDimacsBodyImplSpec : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint contract for `kissat_activate_literal(h, v)`: activates variable `v` in
`flags`, updates VMTF queue links, VSIDS `score`, and `heap`/`pos` when `stable ≠ 0`,
while preserving `h.CfgEq`, `ArrLensOk`, and all unrelated header fields. -/
@[expose] def activateLiteralSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ActivateBounds h ∧ ArrLensOk h activateArrs vs ∧ (ActivateMem hp h vs ⋆ R) m ∧
      ∀ (unass' ql' qf' qcs' qsi' qss' hl' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := activateHdr h unass' ql' qf' qcs' qsi' qss' hl'
        ArrLensOk h' activateArrs vs' →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ActivateMem hp h' vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint contract for `kissat_parse_clause(h, cnf_end)`: reads, tumbles, activates,
and ingests one DIMACS clause while maintaining `TumbleInv`, `TumbleCovers`, `ParseSparseInvW`,
formula entailment, and `UnitUnsatTrace` synchronization (`TumbleValsRel` / `TumbleUnusedZero`).
-/
@[expose] def parseClauseSpec : Spec [i64, i64] [i64] :=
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
      (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h vs ⋆ R) m ∧
      match parseClause h.d.mv.toNat (cnfBytes.drop i0) with
      | none =>
        ∀ h' vs' m',
          ParseClauseHdrPres h h' → ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
          vs'.glue_used[23]? = vs.glue_used[23]? →
          (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m' → Q (0#64, ()) m'
      | some (cl, rest) =>
        ∀ r h' vs' j m',
          (∀ lit ∈ cl.literals, 1 ≤ lit.1) →
          i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          ParseClauseHdrPres h h' → ParseHdrBounds h' → ArrLensOk h' parseClauseArrs vs' →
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
          (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint contract for `kissat_tumble_finish(h)`: when `d.mv < extend_cap`, records
the inverse tumble permutation block in `extend_stk`, resets `frame_dec[0 ..< mv)` to `0xFFFFFFFF`,
and sets `extend_len := d.mv + 1`; otherwise a no-op. -/
@[expose] def tumbleFinishSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      TumbleFinishBounds h ∧ ArrLensOk h tumbleFinishArrs vs ∧
      (TumbleFinishMem hp h vs ⋆ R) m ∧
      ∀ (elen' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := h.set_extend_len elen'
        ArrLensOk h' tumbleFinishArrs vs' →
        (h.d.mv.toNat < h.extend_cap.toNat → elen' = h.d.mv + 1#64) →
        (¬ h.d.mv.toNat < h.extend_cap.toNat → elen' = h.extend_len ∧ vs' = vs) →
        (TumbleFinishMem hp h' vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint M6 contract for `kissat_parse_dimacs_body(h, cnf_end)`. -/
@[expose] def parseDimacsBodySpec : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `5`-row `SpecEntry` table matching `Src.Parse.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_activate_literal", [i64, i32], [], activateLiteralSpec, true⟩
  , ⟨"kissat_parse_clause", [i64, i64], [i64], parseClauseSpec, true⟩
  , ⟨"kissat_tumble_finish", [i64], [], tumbleFinishSpec, true⟩
  , ⟨"kissat_parse_dimacs_body_impl", [i64, i64], [i64], parseDimacsBodyImplSpec, true⟩
  , ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], parseDimacsBodySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Parse
