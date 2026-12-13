/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base

/-!
# Specification of `kissat_parse_clause` (`Spec.Parse.kissat_parse_clause`)

Small-footprint `ParseClauseMem` contract (`24` arrays, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Parse
