/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs
import LeanQbe.T.Examples.Kissat.Spec.Dimacs
import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
import LeanQbe.T.Logic.MemLemmas

/-!
# Backward-Compatibility Segment Certificate for `Kissat.Proof.Dimacs`

Adapts legacy `Proof.Dimacs.Spec.specs` to the FrameCalc per-function `Proofs.Dimacs.cert`
without touching legacy `Proof/Dimacs/Spec.lean` or `Proof/Spec/Arena.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Dimacs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

private theorem dimacsState_eq_At (p mv nc cur val : BitVec 64) :
    Proof.Spec.dimacsState p mv nc cur val =
      Eq (({ mv := mv, nc := nc, cur := cur, val := val : Spec.KissatDimacs }).At p) := by
  have hbytes :
      bytes64 [mv, nc, cur, val] =
        ({ mv := mv, nc := nc, cur := cur, val := val : Spec.KissatDimacs }).toBytes := by
    simp [bytes64, Spec.KissatDimacs.toBytes]
  have hbytesOf :
      bytesOf (t := i64) [mv, nc, cur, val] = bytes64 [mv, nc, cur, val] := by
    simp [bytesOf, bytes64, Ty.bytes, Ty.size, i64, toBits]
  funext m
  apply propext
  constructor
  · intro hm
    rw [Proof.Spec.dimacsState, array64_eq_array] at hm
    have heq := array_eq_bytesOf (t := i64) p [mv, nc, cur, val]
      (by simp [Ty.bytes, Ty.size, i64]) hm
    rw [hbytesOf, hbytes] at heq
    exact heq.symm
  · intro hm
    change ({ mv := mv, nc := nc, cur := cur, val := val : Spec.KissatDimacs }).At p = m at hm
    subst hm
    change array64 p [mv, nc, cur, val] _
    dsimp only [Spec.KissatDimacs.At]
    rw [← hbytes]
    exact array64_bytes p [mv, nc, cur, val] (by simp)

private def toOldNextLit : Spec.Dimacs.NextLitRes → Proof.Spec.NextLitRes
  | .err => .err
  | .endClause rest => .endClause rest
  | .lit l rest => .lit l rest

private theorem toOldNextLit_eq (mv : Nat) (bs : List UInt8) :
    toOldNextLit (Spec.Dimacs.nextLitPure mv bs) = Proof.Spec.nextLitPure mv bs := by
  simp only [Spec.Dimacs.nextLitPure, Proof.Spec.nextLitPure]
  cases Ref.skipWsComments bs with
  | nil => rfl
  | cons b rest =>
    dsimp only
    by_cases hb : (b == 45) = true
    · simp only [hb, ↓reduceIte]
      cases Ref.parseNat rest with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hrng : (decide (1 ≤ p.1) && decide (p.1 ≤ mv)) = true <;>
          simp [hrng, toOldNextLit]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases Ref.parseNat (b :: rest) with
      | none => rfl
      | some p =>
        rcases p with ⟨v, r'⟩
        cases v with
        | zero => rfl
        | succ k => by_cases hle : k + 1 ≤ mv <;> simp [hle, toOldNextLit]

private theorem checkClauseValsAux_eq (fuel mv : Nat) (valsBytes : List UInt8)
    (sat : Bool) (bs : List UInt8) :
    Spec.Dimacs.checkClauseValsAux fuel mv valsBytes sat bs =
      Proof.Spec.checkClauseValsAux fuel mv valsBytes sat bs := by
  induction fuel generalizing sat bs with
  | zero => rfl
  | succ fuel ih =>
    rw [Spec.Dimacs.checkClauseValsAux.eq_2, Proof.Spec.checkClauseValsAux.eq_2]
    have hnl := toOldNextLit_eq mv bs
    cases h : Spec.Dimacs.nextLitPure mv bs with
    | err =>
      rw [h] at hnl
      simp only [toOldNextLit] at hnl
      rw [← hnl]
    | endClause rest =>
      rw [h] at hnl
      simp only [toOldNextLit] at hnl
      rw [← hnl]
    | lit l rest =>
      rw [h] at hnl
      simp only [toOldNextLit] at hnl
      rw [← hnl]
      exact ih (sat || Spec.Dimacs.evalLitVals valsBytes l) rest

private theorem checkClausesVals_eq (mv : Nat) (valsBytes : List UInt8)
    (nc : Nat) (bs : List UInt8) :
    Spec.Dimacs.checkClausesVals mv valsBytes nc bs =
      Proof.Spec.checkClausesVals mv valsBytes nc bs := by
  induction nc generalizing bs with
  | zero => rfl
  | succ nc ih =>
    rw [Spec.Dimacs.checkClausesVals.eq_2, Proof.Spec.checkClausesVals.eq_2, checkClauseValsAux_eq]
    cases Proof.Spec.checkClauseValsAux (bs.length + 1) mv valsBytes false bs with
    | none => rfl
    | some p =>
      rcases p with ⟨b, rest⟩
      cases b with
      | false => rfl
      | true => exact ih rest

private theorem runKissatCheckModel_eq (cnfBytes valsBytes : List UInt8) (mv_max : Nat) :
    Spec.Dimacs.runKissatCheckModel cnfBytes valsBytes mv_max =
      Proof.Spec.runKissatCheckModel cnfBytes valsBytes mv_max := by
  simp only [Spec.Dimacs.runKissatCheckModel, Proof.Spec.runKissatCheckModel]
  cases Ref.parseHeader cnfBytes with
  | none => rfl
  | some p =>
    rcases p with ⟨mv, nc, rest⟩
    dsimp only
    by_cases hgt : mv > mv_max
    · simp [hgt]
    · simp [hgt, checkClausesVals_eq]

private theorem kissatSkipWs1_old_to_new {xs m Q X1 X2}
    (h : Proof.Dimacs.Spec.kissatSkipWs1Spec xs m Q X1) :
    Spec.Dimacs.kissatSkipWs1Spec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨cnf_ptr, mv, nc, val, cnfBytes, i0, R, hcend, hfit, hi0, hm, hmatch⟩
  refine ⟨⟨mv, nc, cnf_ptr + BitVec.ofNat 64 i0, val⟩, cnf_ptr, cnfBytes, i0, R,
    rfl, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.skipWs1 (List.drop i0 cnfBytes) with
    | none => simpa [hres] using hmatch
    | some rest =>
      intro j m' hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hij hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatSkipWs1_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatSkipWs1Spec xs m Q X1) :
    Proof.Dimacs.Spec.kissatSkipWs1Spec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨⟨mv, nc, cur, val⟩, cnf_ptr, cnfBytes, i0, R,
    hcur, hcend, hfit, hi0, hm, hmatch⟩
  dsimp only at hcur hmatch
  subst hcur
  refine ⟨cnf_ptr, mv, nc, val, cnfBytes, i0, R, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.skipWs1 (List.drop i0 cnfBytes) with
    | none => simpa [hres] using hmatch
    | some rest =>
      intro j m' hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hij hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatReadNat_old_to_new {xs m Q X1 X2}
    (h : Proof.Dimacs.Spec.kissatReadNatSpec xs m Q X1) :
    Spec.Dimacs.kissatReadNatSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨cnf_ptr, mv, nc, val, cnfBytes, i0, R, hcend, hfit, hi0, hm, hmatch⟩
  refine ⟨⟨mv, nc, cnf_ptr + BitVec.ofNat 64 i0, val⟩, cnf_ptr, cnfBytes, i0, R,
    rfl, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.parseNat (List.drop i0 cnfBytes) with
    | none => simpa [hres] using hmatch
    | some p =>
      rcases p with ⟨v, rest⟩
      intro j m' hv hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hv hij hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatReadNat_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatReadNatSpec xs m Q X1) :
    Proof.Dimacs.Spec.kissatReadNatSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨⟨mv, nc, cur, val⟩, cnf_ptr, cnfBytes, i0, R,
    hcur, hcend, hfit, hi0, hm, hmatch⟩
  dsimp only at hcur hmatch
  subst hcur
  refine ⟨cnf_ptr, mv, nc, val, cnfBytes, i0, R, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.parseNat (List.drop i0 cnfBytes) with
    | none => simpa [hres] using hmatch
    | some p =>
      rcases p with ⟨v, rest⟩
      intro j m' hv hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hv hij hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatParseHeader_old_to_new {xs m Q X1 X2}
    (h : Proof.Dimacs.Spec.kissatParseHeaderSpec xs m Q X1) :
    Spec.Dimacs.kissatParseHeaderSpec xs m Q X2 := by
  rcases xs with ⟨cnf_ptr, cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨mv0, nc0, cur0, val0, cnfBytes, R, hcend, hfit, hm, hmatch⟩
  refine ⟨⟨mv0, nc0, cur0, val0⟩, cnfBytes, R, hcend, hfit, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.parseHeader cnfBytes with
    | none =>
      intro d' m' hm'
      simp only [hres] at hmatch
      rcases d' with ⟨mv', nc', cur', val'⟩
      exact hmatch mv' nc' cur' val' m' (by simpa [dimacsState_eq_At] using hm')
    | some p =>
      rcases p with ⟨mv, nc, rest⟩
      intro j m' hmv hnc hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hmv hnc hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatParseHeader_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatParseHeaderSpec xs m Q X1) :
    Proof.Dimacs.Spec.kissatParseHeaderSpec xs m Q X2 := by
  rcases xs with ⟨cnf_ptr, cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨⟨mv0, nc0, cur0, val0⟩, cnfBytes, R, hcend, hfit, hm, hmatch⟩
  refine ⟨mv0, nc0, cur0, val0, cnfBytes, R, hcend, hfit, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · cases hres : Ref.parseHeader cnfBytes with
    | none =>
      intro mv' nc' cur' val' m' hm'
      simp only [hres] at hmatch
      exact hmatch ⟨mv', nc', cur', val'⟩ m' (by simpa [dimacsState_eq_At] using hm')
    | some p =>
      rcases p with ⟨mv, nc, rest⟩
      intro j m' hmv hnc hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hmv hnc hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatNextLit_old_to_new {xs m Q X1 X2}
    (h : Proof.Dimacs.Spec.kissatNextLitSpec xs m Q X1) :
    Spec.Dimacs.kissatNextLitSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨cnf_ptr, nc, val0, mv, cnfBytes, i0, R, hcend, hfit, hmv, hi0, hm, hmatch⟩
  have hmvToNat : (BitVec.ofNat 64 mv).toNat = mv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv]
  refine ⟨⟨BitVec.ofNat 64 mv, nc, cnf_ptr + BitVec.ofNat 64 i0, val0⟩,
    cnf_ptr, cnfBytes, i0, R, rfl, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · have hnl := toOldNextLit_eq mv (List.drop i0 cnfBytes)
    dsimp only
    rw [hmvToNat]
    cases hres : Spec.Dimacs.nextLitPure mv (List.drop i0 cnfBytes) with
    | err =>
      rw [hres] at hnl
      simp only [toOldNextLit] at hnl
      intro cur' val' m' hm'
      simp only [← hnl] at hmatch
      exact hmatch cur' val' m' (by simpa [dimacsState_eq_At] using hm')
    | endClause rest =>
      rw [hres] at hnl
      simp only [toOldNextLit] at hnl
      intro j m' hij hj hdrop hm'
      simp only [← hnl] at hmatch
      exact hmatch j m' hij hj hdrop (by simpa [dimacsState_eq_At] using hm')
    | lit l rest =>
      rw [hres] at hnl
      simp only [toOldNextLit] at hnl
      intro j m' hlmv hlbd hij hj hdrop hm'
      simp only [← hnl] at hmatch
      exact hmatch j m' (hmvToNat ▸ hlmv) hlbd hij hj hdrop
        (by simpa [dimacsState_eq_At] using hm')

private theorem kissatNextLit_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatNextLitSpec xs m Q X1) :
    Proof.Dimacs.Spec.kissatNextLitSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨⟨mvb, nc, cur, val0⟩, cnf_ptr, cnfBytes, i0, R,
    hcur, hcend, hfit, hi0, hm, hmatch⟩
  dsimp only at hcur hmatch
  subst hcur
  refine ⟨cnf_ptr, nc, val0, mvb.toNat, cnfBytes, i0, R, hcend, hfit, mvb.isLt, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm
  · have hnl := toOldNextLit_eq mvb.toNat (List.drop i0 cnfBytes)
    rw [← hnl]
    cases hres : Spec.Dimacs.nextLitPure mvb.toNat (List.drop i0 cnfBytes) with
    | err =>
      intro cur' val' m' hm'
      simp only [hres] at hmatch
      exact hmatch cur' val' m' (by simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm')
    | endClause rest =>
      intro j m' hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hij hj hdrop (by simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm')
    | lit l rest =>
      intro j m' hlmv hlbd hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hlmv hlbd hij hj hdrop
        (by simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm')

private theorem kissatCheckModel_old_to_new {xs m Q X1 X2}
    (h : Proof.Spec.kissatCheckModelExactSpec xs m Q X1) :
    Spec.Dimacs.kissatCheckModelSpec xs m Q X2 := by
  rcases xs with ⟨cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ⟨⟩⟩
  rcases h with ⟨mv0, nc0, cur0, val0, cnfBytes, valsBytes, mv_max, R,
    hcend, hmveq, hfit, hmvlt, hvals, hvalsFit, hm, hpost⟩
  have hmvNat : mv_max_v.toNat = mv_max := by
    rw [hmveq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmvlt]
  refine ⟨⟨mv0, nc0, cur0, val0⟩, cnfBytes, valsBytes, R, hcend, hfit,
    hmvNat ▸ hvals, hvalsFit, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · intro r d' m' hr hm'
    rcases d' with ⟨mv', nc', cur', val'⟩
    rw [runKissatCheckModel_eq, hmvNat] at hr
    exact hpost r mv' nc' cur' val' m' hr (by simpa [dimacsState_eq_At] using hm')

private theorem kissatCheckModel_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatCheckModelSpec xs m Q X1) :
    Proof.Spec.kissatCheckModelExactSpec xs m Q X2 := by
  rcases xs with ⟨cnf_ptr, cend, d_ptr, vals_ptr, mv_max_v, ⟨⟩⟩
  rcases h with ⟨⟨mv0, nc0, cur0, val0⟩, cnfBytes, valsBytes, R,
    hcend, hfit, hvals, hvalsFit, hm, hpost⟩
  have hmveq' : mv_max_v = BitVec.ofNat 64 mv_max_v.toNat := by simp
  refine ⟨mv0, nc0, cur0, val0, cnfBytes, valsBytes, mv_max_v.toNat, R,
    hcend, hmveq', hfit, mv_max_v.isLt, hvals, hvalsFit, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · intro r mv' nc' cur' val' m' hr hm'
    rw [← runKissatCheckModel_eq] at hr
    exact hpost r ⟨mv', nc', cur', val'⟩ m' hr (by simpa [dimacsState_eq_At] using hm')

private theorem kissatSkipClause_old_to_new {xs m Q X1 X2}
    (h : Proof.Spec.fullSkipClSpec xs m Q X1) :
    Spec.Dimacs.kissatSkipClauseSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨cnf_ptr, nc, val0, mv, cnfBytes, i0, R, hcend, hfit, hmv, hi0, hm, hmatch⟩
  have hmvToNat : (BitVec.ofNat 64 mv).toNat = mv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmv]
  refine ⟨⟨BitVec.ofNat 64 mv, nc, cnf_ptr + BitVec.ofNat 64 i0, val0⟩,
    cnf_ptr, cnfBytes, i0, R, rfl, hcend, hfit, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At] using hm
  · dsimp only
    rw [hmvToNat]
    cases hres : Ref.parseClause mv (List.drop i0 cnfBytes) with
    | none =>
      intro cur' val' m' hm'
      simp only [hres] at hmatch
      exact hmatch cur' val' m' (by simpa [dimacsState_eq_At] using hm')
    | some p =>
      rcases p with ⟨cl, rest⟩
      intro j m' hpos hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hpos hij hj hdrop (by simpa [dimacsState_eq_At] using hm')

private theorem kissatSkipClause_new_to_old {xs m Q X1 X2}
    (h : Spec.Dimacs.kissatSkipClauseSpec xs m Q X1) :
    Proof.Spec.fullSkipClSpec xs m Q X2 := by
  rcases xs with ⟨cend, d_ptr, ⟨⟩⟩
  rcases h with ⟨⟨mvb, nc, cur, val0⟩, cnf_ptr, cnfBytes, i0, R,
    hcur, hcend, hfit, hi0, hm, hmatch⟩
  dsimp only at hcur hmatch
  subst hcur
  refine ⟨cnf_ptr, nc, val0, mvb.toNat, cnfBytes, i0, R, hcend, hfit, mvb.isLt, hi0, ?_, ?_⟩
  · simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm
  · cases hres : Ref.parseClause mvb.toNat (List.drop i0 cnfBytes) with
    | none =>
      intro cur' val' m' hm'
      simp only [hres] at hmatch
      exact hmatch cur' val' m' (by simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm')
    | some p =>
      rcases p with ⟨cl, rest⟩
      intro j m' hpos hij hj hdrop hm'
      simp only [hres] at hmatch
      exact hmatch j m' hpos hij hj hdrop
        (by simpa [dimacsState_eq_At, BitVec.ofNat_toNat] using hm')

private theorem sat_old_to_new {Γ : Env} (hSat : Γ.Sat Proof.Dimacs.Spec.specs) :
    Γ.Sat Spec.Dimacs.specs := by
  intro e he
  simp only [Spec.Dimacs.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun xs m Q X h => Proof.Dimacs.Spec.has_kissat_is_ws hSat xs m Q X h
  · exact fun xs m Q X h => Proof.Dimacs.Spec.has_kissat_is_digit hSat xs m Q X h
  · exact fun xs m Q X h => Proof.Dimacs.Spec.has_kissat_skip_ws_comments hSat xs m Q X h
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_skip_ws1 hSat xs m Q X
        (kissatSkipWs1_new_to_old (X2 := X) h)
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_read_nat hSat xs m Q X
        (kissatReadNat_new_to_old (X2 := X) h)
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_parse_header hSat xs m Q X
        (kissatParseHeader_new_to_old (X2 := X) h)
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_next_lit hSat xs m Q X
        (kissatNextLit_new_to_old (X2 := X) h)
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_check_model hSat xs m Q X
        (kissatCheckModel_new_to_old (X2 := X) h)
  · exact fun xs m Q X h => by
      dsimp only [SpecEntry.eff] at h
      exact Proof.Dimacs.Spec.has_kissat_skip_clause hSat xs m Q X
        (kissatSkipClause_new_to_old (X2 := X) h)

public section

/-- Legacy `Proof.Dimacs` segment certificate delegated to `Proofs.Dimacs.cert`. -/
theorem cert : SegCert ([] : List SpecEntry) Src.Dimacs.fns Spec.specs := fun Γ _ hSat => by
  obtain ⟨⟨_, hWs⟩, ⟨_, hDig⟩, ⟨_, hSkip⟩, ⟨_, hWs1⟩, ⟨_, hNat⟩,
    ⟨_, hHdr⟩, ⟨_, hLit⟩, ⟨_, hChk⟩, ⟨_, hSkCl⟩, _⟩ :=
    Proofs.Dimacs.cert Γ (fun _ h => nomatch h) (sat_old_to_new hSat)
  refine ⟨⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => hWs xs m Q X h⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => hDig xs m Q X h⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => hSkip xs m Q X h⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hWs1 xs m Q X (kissatSkipWs1_old_to_new (X2 := fun _ _ _ _ => False) h)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hNat xs m Q X (kissatReadNat_old_to_new (X2 := fun _ _ _ _ => False) h)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hHdr xs m Q X (kissatParseHeader_old_to_new (X2 := fun _ _ _ _ => False) h)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hLit xs m Q X (kissatNextLit_old_to_new (X2 := fun _ _ _ _ => False) h)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hChk xs m Q X (kissatCheckModel_old_to_new (X2 := fun _ _ _ _ => False) h)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => by
      dsimp only [SpecEntry.cast, SpecEntry.eff] at h ⊢
      exact hSkCl xs m Q X (kissatSkipClause_old_to_new (X2 := fun _ _ _ _ => False) h)⟩, trivial⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Dimacs
