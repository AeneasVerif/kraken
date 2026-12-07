/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
public import LeanQbe.T.Examples.Cec.IndInv.Proofs.Scan
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for the `CEC2` Gate & Output Emitters (`IndInv/Proofs/Emit.lean`)

Proves `ii_copy_ands_wp`, `ii_emit_cur_clause_wp`, `ii_emit_cur_inv_wp`, `ii_emit_cons_bad_wp`,
`ii_emit_nxt_clause_wp`, and `ii_emit_nxt_inv_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Pure Helpers -/

private theorem curClauseLit_bv {I : Nat} {sI : BitVec 32} (hI : sI.toNat = I) (lit : UInt32)
    (_hFit : 2 * (I + 1 + (lit >>> 1).toNat) < 2 ^ 32) :
    (IndInv.curClauseLit I lit).toBitVec =
      2#32 * (sI + 1#32 + (lit.toBitVec >>> 1)) ^^^ ((lit.toBitVec &&& 1#32) ^^^ 1#32) := by
  unfold IndInv.curClauseLit
  simp only [UInt32.toBitVec_xor]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hShr : (lit.toBitVec >>> 1).toNat = (lit >>> 1).toNat := rfl
  simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec, UInt32.toNat_ofNat',
    show (2#32 : BitVec 32).toNat = 2 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
    hShr, hI]
  omega

private theorem nxtClauseLit_bv (lnxt : Array UInt32) (lit : UInt32)
    (hLt : (lit >>> 1).toNat < lnxt.size) :
    (IndInv.nxtClauseLit lnxt lit).toBitVec =
      (wcU32List lnxt)[(lit.toBitVec >>> 1).toNat]'(by rw [wcU32List_length]; exact hLt) ^^^
        ((lit.toBitVec &&& 1#32) ^^^ 1#32) := by
  unfold IndInv.nxtClauseLit
  simp only [UInt32.toBitVec_xor]
  congr 1
  have hLt' : lit.toNat >>> 1 < lnxt.size := hLt
  have hEq : (lit.toBitVec >>> 1).toNat = lit.toNat >>> 1 := rfl
  simp [wcU32List, Array.getD, hLt', hEq, Array.getElem_toList]

private theorem iiGateAddr_step (ix : IndInvCtxState) {nd k : Nat}
    (hGe : ix.n_pi.toNat + 1 ≤ nd) :
    iiGateAddr ix nd + BitVec.ofNat 64 (4 * (2 * k)) = iiGateAddr ix (nd + k) := by
  unfold iiGateAddr
  rw [ptr_add_ofNat_assoc]
  congr 2; omega

private theorem iiGateAddr_c0 (ix : IndInvCtxState) {nd : BitVec 32}
    (hGe : ix.n_pi.toNat + 1 ≤ nd.toNat) :
    ix.gate0 + 8 * BitVec.setWidth 64 (nd - ix.n_pi - 1) = iiGateAddr ix nd.toNat := by
  unfold iiGateAddr
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hSub : (nd - ix.n_pi - 1).toNat = nd.toNat - ix.n_pi.toNat - 1 := by
    have := nd.isLt; c0_bv_omega [hGe]
  have hSubLt : (nd - ix.n_pi - 1).toNat < 2 ^ 32 := (nd - ix.n_pi - 1).isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hSub, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : nd.toNat - ix.n_pi.toNat - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (nd.toNat - ix.n_pi.toNat - 1) < 2 ^ 64)]

private theorem array_i32_split_join_aux (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * xs.length)) ys) =
      array (t := i32) a (xs ++ ys) := by
  funext m; apply propext
  have h := array_i32_split a (xs ++ ys) (by simp : xs.length ≤ (xs ++ ys).length)
  simp only [List.take_left, List.drop_left] at h
  rw [h]

private theorem array_i32_split3 {a : BitVec 64} {xs : List (BitVec 32)} {n1 n2 : Nat}
    (h : n1 + n2 ≤ xs.length) :
    array (t := i32) a xs =
      array (t := i32) a (xs.take n1) ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * n1)) ((xs.drop n1).take n2) ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * n1) + BitVec.ofNat 64 (4 * n2))
        (xs.drop (n1 + n2)) := by
  rw [array_i32_split (k := n1) a xs (by omega),
    array_i32_split (k := n2) (a + BitVec.ofNat 64 (4 * n1)) (xs.drop n1) (by simp; omega),
    List.drop_drop, sep_assoc]

private theorem curClauseGates_len (I nd : Nat) (cl : List UInt32) :
    (IndInv.curClauseGates I nd cl).length = cl.length := by
  simp [IndInv.curClauseGates]

private theorem curInvAux_meta_local (I : Nat) :
    ∀ cls nd inv,
      (IndInv.curInvAux I nd inv cls).1.length = cls.length + IndInv.totalLitsList cls ∧
      (IndInv.curInvAux I nd inv cls).2.2 = nd + cls.length + IndInv.totalLitsList cls := by
  intro cls
  induction cls with
  | nil => intro nd inv; simp [IndInv.curInvAux, IndInv.totalLitsList]
  | cons cl cls ih =>
    intro nd inv
    unfold IndInv.curInvAux IndInv.totalLitsList
    dsimp only
    obtain ⟨hl, hn⟩ := ih (nd + cl.length + 1) (UInt32.ofNat (2 * (nd + cl.length)))
    simp only [List.length_append, List.length_cons, curClauseGates_len, hl, hn]
    omega

private theorem nxtClauseGates_len (lnxt : Array UInt32) (nd : Nat) (guard : UInt32)
    (cl : List UInt32) :
    (IndInv.nxtClauseGates lnxt nd guard cl).length = cl.length := by
  simp [IndInv.nxtClauseGates]

private theorem nxtInvAux_meta_local (lnxt : Array UInt32) :
    ∀ cls nd guard,
      (IndInv.nxtInvAux lnxt nd guard cls).1.length = IndInv.totalLitsList cls ∧
      (IndInv.nxtInvAux lnxt nd guard cls).2.length = cls.length := by
  intro cls
  induction cls with
  | nil => intro nd guard; simp [IndInv.nxtInvAux, IndInv.totalLitsList]
  | cons cl cls ih =>
    intro nd guard
    unfold IndInv.nxtInvAux IndInv.totalLitsList
    dsimp only
    obtain ⟨hl, ho⟩ := ih (nd + cl.length) guard
    simp only [List.length_append, List.length_cons, nxtClauseGates_len, hl, ho, and_self]

/-! ## 2. `ii_copy_ands_wp` -/

/-- FrameCalc V2 WP soundness for `ii_copy_ands`. -/
public theorem ii_copy_ands_wp (Γ : Env) :
    ∀ xs m Q X, iiCopyAndsSpec xs m Q X → Func.wp Γ ii_copy_ands_body xs m Q X := by
  rintro ⟨cx, ixPtr, ⟨⟩⟩ m Q X ⟨s, ix, ands, dst0, R, hAnds, hA, hDst0, hm, hQ⟩
  have hm0 := hm
  simp only [wcCtxMem_eq_At, indInvCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.A.toNat)
        (hDstLen : curDst.length = 2 * s.A.toNat)
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (ands.getD k (0, 0)).1.toBitVec ∧
          curDst[2 * k + 1]? = some (ands.getD k (0, 0)).2.toBitVec)
      mem (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆
        array (t := i32) s.ands (wcAndsFlat ands) ⋆ array (t := i32) ix.gate0 curDst ⋆ R)
      decreasing (s.A.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, hDst0, fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjA : j.toNat < ands.size := by omega
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by c0_bv_omega [hc, hA]
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            c0_bv_omega [hc, hA, h2j]
          have hLt0 : (2#32 * j).toNat < (wcAndsFlat ands).length := by
            rw [wcAndsFlat_length, h2j]; omega
          have hLt1 : (2#32 * j + 1#32).toNat < (wcAndsFlat ands).length := by
            rw [wcAndsFlat_length, h2j1]; omega
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.A.isLt; c0_bv_omega [hc]
          sym =>
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
              have hev : (wcAndsFlat ands)[(2#32 * j).toNat]'hLt0 =
                  (ands.getD j.toNat (0, 0)).1.toBitVec := by
                have hE := wcAndsFlat_get_even hjA
                have hIdx : (wcAndsFlat ands)[(2#32 * j).toNat]'hLt0 =
                    (wcAndsFlat ands)[2 * j.toNat]'(by rw [wcAndsFlat_length]; omega) := by
                  congr 1
                rw [hIdx, hE]; simp [Array.getD, hjA]
              have hod : (wcAndsFlat ands)[(2#32 * j + 1#32).toNat]'hLt1 =
                  (ands.getD j.toNat (0, 0)).2.toBitVec := by
                have hO := wcAndsFlat_get_odd hjA
                have hIdx : (wcAndsFlat ands)[(2#32 * j + 1#32).toNat]'hLt1 =
                    (wcAndsFlat ands)[2 * j.toNat + 1]'(by rw [wcAndsFlat_length]; omega) := by
                  congr 1
                rw [hIdx, hO]; simp [Array.getD, hjA]
              rw [hev, h2j] at hpk1
              rw [hod, h2j1] at hpk
              refine ⟨pk, ⟨by rw [hJAdd]; omega, by simp [hpk, hpk1, hDstLen], ?_, by framecalc⟩,
                by rw [hJAdd]; omega⟩
              rw [hJAdd, hpk, hpk1]
              exact pair_pref_step (by omega) hPref
      · ftactic =>
          have hEq : curDst = iiPairsFlat ands.toList :=
            eq_iiPairsFlat (by simp [hAnds]; omega) (fun k hk => by
              have hkA : k < s.A.toNat := by simp [hAnds] at hk; omega
              have hP := hPref k (by omega)
              simpa [Array.getD, hAnds, hkA, Array.getElem_toList] using hP)
          rw [hEq, ← wcCtxMem_eq_At, ← indInvCtxMem_eq_At] at hm
          exact hm

/-! ## 3. `ii_emit_cur_clause_wp` -/

/-- FrameCalc V2 WP soundness for `ii_emit_cur_clause`. -/
public theorem ii_emit_cur_clause_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec) :
    ∀ xs m Q X, iiEmitCurClauseSpec xs m Q X → Func.wp Γ ii_emit_cur_clause_body xs m Q X := by
  rintro ⟨cx, dp, pos, len, nd, ⟨⟩⟩ m Q X
    ⟨s, invBs, cl, dst0, R, hInvLen, hInvFit, hParse, hILFit, hNdFit, hDst0, hm, hQ⟩
  obtain ⟨hClLen, _, hGet⟩ := parseInvLitsAux_getElem len.toNat pos.toNat cl _ hParse
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32) (acc : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ len.toNat)
        (hAcc : acc = (IndInv.curClauseEnd nd.toNat j.toNat).toBitVec)
        (hDstLen : curDst.length = 2 * len.toNat)
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (IndInv.curClauseEnd nd.toNat k).toBitVec ∧
          curDst[2 * k + 1]? = some (IndInv.curClauseLit s.I.toNat (cl.getD k 0)).toBitVec)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr invBs ⋆ array (t := i32) dp curDst ⋆ R)
      decreasing (len.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, by simp [IndInv.curClauseEnd], hDst0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < len.toNat := ‹_›
          obtain ⟨hPos4, hRdEq, hLitLt⟩ := hGet j.toNat hjLt
          have hOff : (pos + 4#64 * BitVec.setWidth 64 j).toNat = pos.toNat + 4 * j.toNat := by
            have := pos.isLt; have := j.isLt; c0_bv_omega [hPos4, hInvFit]
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by c0_bv_omega [hjLt, hNdFit]
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            c0_bv_omega [hjLt, hNdFit, h2j]
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := len.isLt; c0_bv_omega [hjLt]
          sym =>
            fsteps_nogrp
            fcall hRd
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
              have hLitEq : rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat =
                  cl.getD j.toNat 0 := by
                rw [hOff, hRdEq]
              have hCurLit : 2#32 * (s.I + 1#32 +
                  ((rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1)) ^^^
                  ((rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec &&& 1#32 ^^^
                    1#32) = (IndInv.curClauseLit s.I.toNat (cl.getD j.toNat 0)).toBitVec := by
                rw [hLitEq]
                exact (curClauseLit_bv rfl (cl.getD j.toNat 0) (by omega)).symm
              rw [h2j] at hpk1
              rw [h2j1, hCurLit] at hpk
              refine ⟨pk, ⟨by rw [hJAdd]; omega, ?_, by simp [hpk, hpk1, hDstLen], ?_,
                by framecalc⟩, by rw [hJAdd]; omega⟩
              · rw [hJAdd]
                simp only [IndInv.curClauseEnd, Nat.add_one_ne_zero, ↓reduceIte]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec,
                  UInt32.toNat_ofNat', show (2 : BitVec 32).toNat = 2 from rfl]
                omega
              · rw [hJAdd, hpk, hpk1, hAcc]
                exact pair_pref_step (by omega) hPref
      · ftactic =>
          have hJEq : j.toNat = len.toNat := by omega
          have hEq : curDst = iiPairsFlat (IndInv.curClauseGates s.I.toNat nd.toNat cl) :=
            eq_iiPairsFlat (by simp [IndInv.curClauseGates, hClLen]; omega) (fun k hk => by
              simp only [IndInv.curClauseGates, List.length_map, List.length_range, hClLen] at hk
              have hP := hPref k (by omega)
              simpa [IndInv.curClauseGates, hClLen, hk] using hP)
          rw [hAcc, hJEq, ← hClLen]
          rw [hEq, ← wcCtxMem_eq_At] at hm
          exact hQ _ hm

/-! ## 4. `ii_emit_cur_inv_wp` -/

/-- FrameCalc V2 WP soundness for `ii_emit_cur_inv`. -/
public theorem ii_emit_cur_inv_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec)
    (hClause : Γ.Has "ii_emit_cur_clause" iiEmitCurClauseSpec) :
    ∀ xs m Q X, iiEmitCurInvSpec xs m Q X → Func.wp Γ ii_emit_cur_inv_body xs m Q X := by
  rintro ⟨cx, ixPtr, nd0, ⟨⟩⟩ m Q X ⟨s, ix, invBs, cls, dst0, R, hAll⟩
  dsimp only at hAll
  obtain ⟨hInvLen, hInvFit, hParseAll, hNdGe, hILFit, hNdFit, hDst0, hm, hQ⟩ := hAll
  have hClsLen := parseInvClausesAux_length ix.n_clauses.toNat 16 cls invBs.length hParseAll
  have hm0 : (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆ bytesMem s.wit_ptr invBs ⋆
      array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat []) ⋆
      array (t := i32) (iiGateAddr ix nd0.toNat) dst0 ⋆ R) m := by
    rw [show iiPairsFlat [] = [] from rfl, array_nil (t := i32), wcCtxMem_eq_At,
      indInvCtxMem_eq_At] at *
    framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    floop (pos : BitVec 64) (r : BitVec 32) (inv : BitVec 32) (nd : BitVec 32)
      ghost (doneGs : List (UInt32 × UInt32)) (remCls : List (List UInt32))
        (remDst : List (BitVec 32))
      inv
        (hR : r.toNat ≤ ix.n_clauses.toNat)
        (hNdEq : nd.toNat = nd0.toNat + doneGs.length)
        (hParseRem : parseInvClausesAux invBs s.L.toNat
          (ix.n_clauses.toNat - r.toNat) pos.toNat [] = some (remCls, invBs.length))
        (hCurEq : IndInv.curInvAux s.I.toNat nd0.toNat 1 cls =
          (doneGs ++ (IndInv.curInvAux s.I.toNat nd.toNat ⟨inv⟩ remCls).1,
            (IndInv.curInvAux s.I.toNat nd.toNat ⟨inv⟩ remCls).2.1,
            (IndInv.curInvAux s.I.toNat nd.toNat ⟨inv⟩ remCls).2.2))
        (hRemLen : remDst.length = 2 * (remCls.length + IndInv.totalLitsList remCls))
      mem (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
        array (t := i32) (iiGateAddr ix nd.toNat) remDst ⋆ R)
      decreasing (ix.n_clauses.toNat - r.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨([], cls, dst0), Nat.zero_le _, by simp, by simpa using hParseAll,
          by simp, hDst0, hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hrLt : r.toNat < ix.n_clauses.toNat := ‹_›
          have hSubSucc : ix.n_clauses.toNat - r.toNat =
              (ix.n_clauses.toNat - (r.toNat + 1)) + 1 := by omega
          rw [hSubSucc] at hParseRem
          obtain ⟨len32, cl, rest, rfl, hBound, hRdLen, hClLen, hClParse, hRestParse⟩ :=
            parseInvClausesAux_cons_inv hParseRem
          have hCurM := curInvAux_meta_local s.I.toNat cls nd0.toNat 1
          have hStepM := curInvAux_meta_local s.I.toNat (cl :: rest) nd.toNat ⟨inv⟩
          have hTotLen : doneGs.length + (cl.length + 1 + rest.length +
              IndInv.totalLitsList rest) = cls.length + IndInv.totalLitsList cls := by
            have hL := congrArg (fun t => t.1.length) hCurEq
            rw [hCurM.1, List.length_append, hStepM.1] at hL
            simp only [List.length_cons, IndInv.totalLitsList] at hL; omega
          have hPos4 : pos.toNat + 4 ≤ invBs.length := by omega
          have hP4 : (pos + 4).toNat = pos.toNat + 4 := by
            have := pos.isLt; c0_bv_omega [hPos4, hInvFit]
          have hDp : ix.gate0 + 8 * BitVec.setWidth 64 (nd - ix.n_pi - 1) =
              iiGateAddr ix nd.toNat := iiGateAddr_c0 ix (by omega)
          have hRemGe : 2 * cl.length + 2 ≤ remDst.length := by
            rw [hRemLen]; simp [IndInv.totalLitsList]; omega
          rw [array_i32_split3 (n1 := 2 * cl.length) (n2 := 2) hRemGe] at hm
          obtain ⟨c0, c1, hSlice2⟩ : ∃ c0 c1, (remDst.drop (2 * cl.length)).take 2 = [c0, c1] := by
            have hLen2 : ((remDst.drop (2 * cl.length)).take 2).length = 2 := by simp; omega
            match (remDst.drop (2 * cl.length)).take 2, hLen2 with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          sym =>
            fcall hRd
            fsteps_nogrp
            tactic =>
              rw [hRdLen]
              apply wp_call_of_spec; apply hClause
              dsimp only [vals, Arg.val]
              rw [hDp]
              refine ⟨s, invBs, cl, remDst.take (2 * cl.length),
                Eq ((toIndInvCtx ix).At ixPtr) ⋆
                  array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
                  array (t := i32) (iiGateAddr ix nd.toNat + BitVec.ofNat 64 (4 * (2 * cl.length)))
                    ((remDst.drop (2 * cl.length)).take 2) ⋆
                  array (t := i32) (iiGateAddr ix nd.toNat + BitVec.ofNat 64 (4 * (2 * cl.length)) +
                    BitVec.ofNat 64 (4 * 2)) (remDst.drop (2 * cl.length + 2)) ⋆ R,
                hInvLen, hInvFit, by rw [UInt32.toNat_toBitVec, hP4]; exact hClParse,
                hILFit, by simp only [UInt32.toNat_toBitVec]; rw [← hClLen]; omega,
                by simp only [List.length_take, UInt32.toNat_toBitVec, ← hClLen]; omega,
                by rw [wcCtxMem_eq_At]; framecalc using hm, ?_⟩
              intro m1 hm1
              rw [wcCtxMem_eq_At] at hm1
              rw [hSlice2] at hm1
              have h8Len : 8 * BitVec.setWidth 64 len32.toBitVec =
                  BitVec.ofNat 64 (4 * (2 * cl.length)) := by
                apply BitVec.eq_of_toNat_eq
                have := len32.toBitVec.isLt
                rw [BitVec.toNat_mul, BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
                  BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
                omega
              rw [← h8Len] at hm1
              clear hm hRdLen
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  try simp only [Nat.reduceDiv, List.set_cons_zero, List.set_cons_succ] at *
                  have hRAdd : (r + 1).toNat = r.toNat + 1 := by
                    have := ix.n_clauses.isLt; c0_bv_omega [hrLt]
                  have hNd1 : (nd + len32.toBitVec).toNat = nd.toNat + cl.length := by
                    simp only [BitVec.toNat_add, UInt32.toNat_toBitVec]
                    rw [← hClLen, Nat.mod_eq_of_lt (by omega)]
                  have hNdNext : (nd + len32.toBitVec + 1).toNat = nd.toNat + cl.length + 1 := by
                    rw [BitVec.toNat_add, hNd1, show (1 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hPNext : (pos + 4 + 4 * BitVec.setWidth 64 len32.toBitVec).toNat =
                      pos.toNat + 4 + 4 * len32.toNat := by
                    have := len32.toBitVec.isLt
                    have h4L : (4 * BitVec.setWidth 64 len32.toBitVec).toNat = 4 * len32.toNat := by
                      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
                        show (4 : BitVec 64).toNat = 4 from rfl,
                        Nat.mod_eq_of_lt (by omega : len32.toNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : 4 * len32.toNat < 2 ^ 64)]
                    rw [BitVec.toNat_add, hP4, h4L, Nat.mod_eq_of_lt (by omega)]
                  have hInvNext : (2 * (nd + len32.toBitVec)) =
                      (UInt32.ofNat (2 * (nd.toNat + cl.length))).toBitVec := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_mul, hNd1, show (2 : BitVec 32).toNat = 2 from rfl,
                      UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
                  have hNegXor : (IndInv.curClauseEnd nd.toNat cl.length).toBitVec ^^^ 1#32 =
                      (IndInv.curClauseEnd nd.toNat cl.length ^^^ 1).toBitVec := rfl
                  let newDone := doneGs ++ IndInv.curClauseGates s.I.toNat nd.toNat cl ++
                    [(⟨inv⟩, IndInv.curClauseEnd nd.toNat cl.length ^^^ 1)]
                  have hJoinDone :
                      (array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
                      array (t := i32) (iiGateAddr ix nd.toNat)
                        (iiPairsFlat (IndInv.curClauseGates s.I.toNat nd.toNat cl)) ⋆
                      array (t := i32)
                        (iiGateAddr ix nd.toNat + 8 * BitVec.setWidth 64 len32.toBitVec)
                        [inv, (IndInv.curClauseEnd nd.toNat cl.length).toBitVec ^^^ 1#32]) =
                      array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat newDone) := by
                    rw [h8Len, hNegXor,
                      show [inv, (IndInv.curClauseEnd nd.toNat cl.length ^^^ 1).toBitVec] =
                        iiPairsFlat [(⟨inv⟩,
                          IndInv.curClauseEnd nd.toNat cl.length ^^^ 1)] from rfl,
                      show iiGateAddr ix nd.toNat =
                        iiGateAddr ix nd0.toNat +
                          BitVec.ofNat 64 (4 * (iiPairsFlat doneGs).length) by
                        rw [iiPairsFlat_length, iiGateAddr_step ix hNdGe, hNdEq],
                      array_i32_split_join_aux,
                      show iiGateAddr ix nd0.toNat +
                          BitVec.ofNat 64 (4 * (iiPairsFlat doneGs).length) +
                          BitVec.ofNat 64 (4 * (2 * cl.length)) =
                        iiGateAddr ix nd0.toNat + BitVec.ofNat 64
                          (4 * (iiPairsFlat doneGs ++
                            iiPairsFlat (IndInv.curClauseGates s.I.toNat nd.toNat cl)).length) by
                        rw [ptr_add_ofNat_assoc, List.length_append, iiPairsFlat_length,
                          iiPairsFlat_length, curClauseGates_len]; congr 2; omega,
                      array_i32_split_join_aux]
                    simp only [newDone, iiPairsFlat_append]
                  have hRemAddr :
                      iiGateAddr ix nd.toNat + 8 * BitVec.setWidth 64 len32.toBitVec +
                      BitVec.ofNat 64 (4 * 2) = iiGateAddr ix (nd + len32.toBitVec + 1).toNat := by
                    rw [h8Len, hNdNext, ptr_add_ofNat_assoc,
                      show 4 * (2 * cl.length) + 4 * 2 = 4 * (2 * (cl.length + 1)) by omega,
                      iiGateAddr_step ix (by omega),
                      show nd.toNat + (cl.length + 1) = nd.toNat + cl.length + 1 by omega]
                  refine ⟨(newDone, rest, remDst.drop (2 * cl.length + 2)),
                    ⟨by rw [hRAdd]; omega,
                     by rw [hNdNext]; simp [newDone, curClauseGates_len]; omega,
                     by rw [hRAdd, hPNext]; exact hRestParse,
                     ?_,
                     by simp [hRemLen, IndInv.totalLitsList]; omega,
                     ?_⟩,
                    by rw [hRAdd]; omega⟩
                  · rw [hCurEq, hNdNext, hInvNext]
                    simp only [IndInv.curInvAux, newDone, List.append_assoc, List.cons_append,
                      List.nil_append]
                  · rw [← hJoinDone, ← hRemAddr]
                    framecalc
      · ftactic =>
          have hREq : r.toNat = ix.n_clauses.toNat := by omega
          rw [hREq, Nat.sub_self] at hParseRem
          simp only [parseInvClausesAux, List.reverse_nil, Option.some.injEq,
            Prod.mk.injEq] at hParseRem
          obtain ⟨rfl, _⟩ := hParseRem
          have hRem0 : remDst = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [IndInv.totalLitsList] using hRemLen)
          subst hRem0
          rw [array_nil (t := i32)] at hm
          simp only [IndInv.curInvAux, List.append_nil] at hCurEq
          have hRes1 : (IndInv.curInvAux s.I.toNat nd0.toNat 1 cls).1 = doneGs :=
            congrArg Prod.fst hCurEq
          have hRes2 : (IndInv.curInvAux s.I.toNat nd0.toNat 1 cls).2.1 = ⟨inv⟩ :=
            congrArg (fun t => t.2.1) hCurEq
          have hRes3 : (IndInv.curInvAux s.I.toNat nd0.toNat 1 cls).2.2 = nd.toNat :=
            congrArg (fun t => t.2.2) hCurEq
          have hNdBv : BitVec.ofNat 32 (IndInv.curInvAux s.I.toNat nd0.toNat 1 cls).2.2 = nd := by
            rw [hRes3]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nd.isLt]
          have hInvBv : (IndInv.curInvAux s.I.toNat nd0.toNat 1 cls).2.1.toBitVec = inv := by
            rw [hRes2]
          rw [← hInvBv, ← hNdBv]
          apply hQ
          rw [hRes1, wcCtxMem_eq_At, indInvCtxMem_eq_At]
          framecalc using hm

/-! ## 5. `ii_emit_cons_bad_wp` -/

private theorem cons_final_eq {xs : List (BitVec 32)} {C : Nat} {f g : Nat → BitVec 32}
    {a c : BitVec 32} {ps : List (UInt32 × UInt32)}
    (hLen : xs.length = 2 * (C + 1)) (hps : ps.length = C + 1)
    (hPref : ∀ k < C, xs[2 * k]? = some (f k) ∧ xs[2 * k + 1]? = some (g k))
    (hEl : ∀ k (hk : k < ps.length), k < C → ps[k].1.toBitVec = f k ∧ ps[k].2.toBitVec = g k)
    (hLast : ∀ (hk : C < ps.length), ps[C].1.toBitVec = a ∧ ps[C].2.toBitVec = c) :
    (xs.set (2 * C) a).set (2 * C + 1) c = iiPairsFlat ps := by
  refine eq_iiPairsFlat (by simp [hLen, hps]) (fun k hk => ?_)
  by_cases hkC : k = C
  · subst hkC
    obtain ⟨e1, e2⟩ := hLast hk
    rw [e1, e2, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
      List.getElem?_set_self (by simp; omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := hEl k hk (by omega)
    obtain ⟨h1, h2⟩ := hPref k (by omega)
    rw [e1, e2, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact ⟨h1, h2⟩

/-- FrameCalc V2 WP soundness for `ii_emit_cons_bad`. -/
public theorem ii_emit_cons_bad_wp (Γ : Env) :
    ∀ xs m Q X, iiEmitConsBadSpec xs m Q X → Func.wp Γ ii_emit_cons_bad_body xs m Q X := by
  rintro ⟨cx, ixPtr, invCur, nd0, ⟨⟩⟩ m Q X ⟨s, ix, cons, bad, dst0, out0, R, hAll⟩
  dsimp only at hAll
  obtain ⟨hCons, hProp, hNdGe, hNdFit, hDst0, hOut0, hm, hQ⟩ := hAll
  have hAddr : ix.gate0 + 8 * BitVec.setWidth 64 (nd0 - ix.n_pi - 1) =
      iiGateAddr ix nd0.toNat := iiGateAddr_c0 ix hNdGe
  have hm0 := hm
  simp only [wcCtxMem_eq_At, indInvCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32) (cur : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ s.C.toNat)
        (hCur : cur = (IndInv.consChainEnd nd0.toNat ⟨invCur⟩ j.toNat).toBitVec)
        (hDstLen : curDst.length = 2 * (s.C.toNat + 1))
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (IndInv.consChainEnd nd0.toNat ⟨invCur⟩ k).toBitVec ∧
          curDst[2 * k + 1]? = some (cons.getD k 0).toBitVec)
      mem (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆
        array (t := i32) s.cons (wcU32List cons) ⋆ array (t := i32) s.bad (wcU32List bad) ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) curDst ⋆
        array (t := i32) ix.out0 out0 ⋆ R)
      decreasing (s.C.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, by simp [IndInv.consChainEnd], hDst0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjC : j.toNat < cons.size := by omega
          have hjLt : j.toNat < (wcU32List cons).length := by rw [wcU32List_length]; omega
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by c0_bv_omega [hc, hNdFit]
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            c0_bv_omega [hc, hNdFit, h2j]
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := s.C.isLt; c0_bv_omega [hc]
          sym =>
            fsteps
            ftactic =>
              rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
              have hX : (nd0 - ix.n_pi - 1#32).toNat = (nd0 - ix.n_pi - 1).toNat := rfl
              have hConsAt : (wcU32List cons)[j.toNat]'hjLt = (cons.getD j.toNat 0).toBitVec := by
                simp [wcU32List, Array.getD, hjC, Array.getElem_toList]
              rw [hX, h2j, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega]
                at hpk1
              rw [hX, h2j1, show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega,
                hConsAt] at hpk
              refine ⟨pk, ⟨by rw [hJAdd]; omega, ?_, by simp [hpk, hpk1, hDstLen], ?_,
                by framecalc⟩, by rw [hJAdd]; omega⟩
              · rw [hJAdd]
                simp only [IndInv.consChainEnd, Nat.add_one_ne_zero, ↓reduceIte]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec,
                  UInt32.toNat_ofNat', show (2 : BitVec 32).toNat = 2 from rfl]
                omega
              · rw [hJAdd, hpk, hpk1, hCur]
                exact pair_pref_step (by omega) hPref
      · tactic =>
          have hJC : j.toNat = s.C.toNat := by omega
          have hPb : ix.prop.toNat < (wcU32List bad).length := by rw [wcU32List_length]; omega
          have h2C : (2#32 * s.C).toNat = 2 * s.C.toNat := by c0_bv_omega [hNdFit]
          have h2C1 : (2#32 * s.C + 1#32).toNat = 2 * s.C.toNat + 1 := by
            c0_bv_omega [hNdFit, h2C]
          obtain ⟨o0, o1, rfl⟩ : ∃ o0 o1, out0 = [o0, o1] := by
            match out0, hOut0 with | [o0, o1], _ => exact ⟨o0, o1, rfl⟩
          sym =>
            fsteps
            ftactic =>
              subst_vars
              have hBadAt : (wcU32List bad)[ix.prop.toNat]'hPb =
                  (bad.getD ix.prop.toNat 0).toBitVec := by
                simp [wcU32List, Array.getD, hProp, Array.getElem_toList]
              have hX : (nd0 - ix.n_pi - 1#32).toNat = (nd0 - ix.n_pi - 1).toNat := rfl
              have hEqDst : (curDst.set (2 * s.C.toNat)
                    (IndInv.consChainEnd nd0.toNat ⟨invCur⟩ j.toNat).toBitVec).set
                  (2 * s.C.toNat + 1) (bad.getD ix.prop.toNat 0).toBitVec =
                  iiPairsFlat (IndInv.consGates nd0.toNat ⟨invCur⟩ cons ++
                    [IndInv.badGate nd0.toNat ⟨invCur⟩ cons (bad.getD ix.prop.toNat 0)]) := by
                rw [hJC]
                refine cons_final_eq (by omega)
                  (by simp [IndInv.consGates, hCons]) (hJC ▸ hPref) (fun k hk hkC => ?_)
                  (fun hk => ?_)
                · rw [List.getElem_append_left (by simp [IndInv.consGates, hCons]; omega)]
                  simp only [IndInv.consGates, List.getElem_map, List.getElem_range, and_self]
                · rw [List.getElem_append_right (by simp [IndInv.consGates, hCons])]
                  simp [IndInv.consGates, IndInv.badGate, hCons]
              have hOutEq : [2#32 * (nd0 + s.C), 0#32] =
                  iiPairsFlat [(UInt32.ofNat (2 * (nd0.toNat + s.C.toNat)), 0)] := by
                simp only [iiPairsFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.cons.injEq, and_true]
                refine ⟨?_, rfl⟩
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec,
                  UInt32.toNat_ofNat', show (2#32 : BitVec 32).toNat = 2 from rfl]
                omega
              have hNdRet : nd0 + s.C + 1 = BitVec.ofNat 32 (nd0.toNat + s.C.toNat + 1) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (1 : BitVec 32).toNat = 1 from rfl]
                omega
              rw [hJC, hNdRet]
              apply hQ
              rw [wcCtxMem_eq_At, indInvCtxMem_eq_At, ← hEqDst, ← hOutEq]
              simp only [hX, h2C, h2C1, hBadAt,
                show ∀ x y : Nat, (8 * x + 4 * y - 8 * x) / 4 = y by intros; omega] at *
              framecalc

/-! ## 6. `ii_emit_nxt_clause_wp` -/

/-- FrameCalc V2 WP soundness for `ii_emit_nxt_clause`. -/
public theorem ii_emit_nxt_clause_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec) :
    ∀ xs m Q X, iiEmitNxtClauseSpec xs m Q X → Func.wp Γ ii_emit_nxt_clause_body xs m Q X := by
  rintro ⟨cx, dp, pos, len, nd, guard, ⟨⟩⟩ m Q X
    ⟨s, invBs, lnxt, cl, dst0, R, hInvLen, hInvFit, hLnxt, hParse, hNdFit, hDst0, hm, hQ⟩
  obtain ⟨hClLen, _, hGet⟩ := parseInvLitsAux_getElem len.toNat pos.toNat cl _ hParse
  have hm0 := hm
  simp only [wcCtxMem_eq_At] at hm0
  clear hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32) (acc : BitVec 32)
      ghost (curDst : List (BitVec 32))
      inv
        (hJ : j.toNat ≤ len.toNat)
        (hAcc : acc = (IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ j.toNat).toBitVec)
        (hDstLen : curDst.length = 2 * len.toNat)
        (hPref : ∀ k < j.toNat,
          curDst[2 * k]? = some (IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ k).toBitVec ∧
          curDst[2 * k + 1]? = some (IndInv.nxtClauseLit lnxt (cl.getD k 0)).toBitVec)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) s.lnxt (wcU32List lnxt) ⋆ array (t := i32) dp curDst ⋆ R)
      decreasing (len.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨dst0, Nat.zero_le _, by simp [IndInv.nxtClauseEnd], hDst0,
          fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < len.toNat := ‹_›
          obtain ⟨hPos4, hRdEq, hLitLt⟩ := hGet j.toNat hjLt
          have hOff : (pos + 4#64 * BitVec.setWidth 64 j).toNat = pos.toNat + 4 * j.toNat := by
            have := pos.isLt; have := j.isLt; c0_bv_omega [hPos4, hInvFit]
          have h2j : (2#32 * j).toNat = 2 * j.toNat := by c0_bv_omega [hjLt, hNdFit]
          have h2j1 : (2#32 * j + 1#32).toNat = 2 * j.toNat + 1 := by
            c0_bv_omega [hjLt, hNdFit, h2j]
          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
            have := len.isLt; c0_bv_omega [hjLt]
          sym =>
            fsteps_nogrp
            fcall hRd
            tactic =>
              have hLitEq : rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat =
                  cl.getD j.toNat 0 := by rw [hOff, hRdEq]
              have hIdxLt : ((rd32Val invBs
                  (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat <
                  (wcU32List lnxt).length := by
                rw [wcU32List_length, hLnxt, hLitEq]; exact hLitLt
              sym =>
                fsteps
                ftactic =>
                  rename_i _ pk1 hpk1 _ _ _ pk hpk _ _
                  have hNxtLit : (wcU32List lnxt)[((rd32Val invBs
                      (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat]'hIdxLt ^^^
                      ((rd32Val invBs (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec &&&
                        1#32 ^^^ 1#32) =
                      (IndInv.nxtClauseLit lnxt (cl.getD j.toNat 0)).toBitVec := by
                    have hN := nxtClauseLit_bv lnxt (cl.getD j.toNat 0) (by omega)
                    have hLitBv : (rd32Val invBs
                        (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec =
                        (cl.getD j.toNat 0).toBitVec := congrArg UInt32.toBitVec hLitEq
                    have hArr : (wcU32List lnxt)[((rd32Val invBs
                        (pos + 4#64 * BitVec.setWidth 64 j).toNat).toBitVec >>> 1).toNat]'hIdxLt =
                        (wcU32List lnxt)[((cl.getD j.toNat 0).toBitVec >>> 1).toNat]'(by
                          rw [wcU32List_length, hLnxt]
                          exact hLitLt) := by
                      congr 1; rw [hLitBv]
                    rw [hArr, hLitBv]
                    exact hN.symm
                  rw [h2j] at hpk1
                  rw [h2j1, hNxtLit] at hpk
                  refine ⟨pk, ⟨by rw [hJAdd]; omega, ?_, by simp [hpk, hpk1, hDstLen], ?_,
                    by framecalc⟩, by rw [hJAdd]; omega⟩
                  · rw [hJAdd]
                    simp only [IndInv.nxtClauseEnd, Nat.add_one_ne_zero, ↓reduceIte]
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_mul, BitVec.toNat_add, UInt32.toNat_toBitVec,
                      UInt32.toNat_ofNat', show (2 : BitVec 32).toNat = 2 from rfl]
                    omega
                  · rw [hJAdd, hpk, hpk1, hAcc]
                    exact pair_pref_step (by omega) hPref
      · ftactic =>
          have hJEq : j.toNat = len.toNat := by omega
          have hEq : curDst =
              iiPairsFlat (IndInv.nxtClauseGates lnxt nd.toNat ⟨guard⟩ cl) :=
            eq_iiPairsFlat (by simp [IndInv.nxtClauseGates, hClLen]; omega) (fun k hk => by
              simp only [IndInv.nxtClauseGates, List.length_map, List.length_range, hClLen] at hk
              have hP := hPref k (by omega)
              simpa [IndInv.nxtClauseGates, hClLen, hk] using hP)
          rw [hAcc, hJEq, ← hClLen]
          rw [hEq, ← wcCtxMem_eq_At] at hm
          exact hQ _ hm

/-! ## 7. `ii_emit_nxt_inv_wp` -/

/-- FrameCalc V2 WP soundness for `ii_emit_nxt_inv`. -/
public theorem ii_emit_nxt_inv_wp (Γ : Env) (hRd : Γ.Has "ii_rd32" iiRd32Spec)
    (hClause : Γ.Has "ii_emit_nxt_clause" iiEmitNxtClauseSpec) :
    ∀ xs m Q X, iiEmitNxtInvSpec xs m Q X → Func.wp Γ ii_emit_nxt_inv_body xs m Q X := by
  rintro ⟨cx, ixPtr, guard, nd0, ⟨⟩⟩ m Q X ⟨s, ix, invBs, lnxt, cls, dst0, out0, R, hAll⟩
  dsimp only at hAll
  obtain ⟨hInvLen, hInvFit, hLnxt, hParseAll, hNdGe, hNdFit, hOutFit, hDst0, hOut0, hm, hQ⟩ := hAll
  have hClsLen := parseInvClausesAux_length ix.n_clauses.toNat 16 cls invBs.length hParseAll
  have hm0 : (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆ bytesMem s.wit_ptr invBs ⋆
      array (t := i32) s.lnxt (wcU32List lnxt) ⋆
      array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat []) ⋆
      array (t := i32) (iiGateAddr ix nd0.toNat) dst0 ⋆
      array (t := i32) (ix.out0 + 8#64) (iiPairsFlat []) ⋆
      array (t := i32) (ix.out0 + 8#64) out0 ⋆ R) m := by
    rw [show iiPairsFlat [] = [] from rfl, array_nil (t := i32), wcCtxMem_eq_At,
      indInvCtxMem_eq_At] at *
    framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    floop (pos : BitVec 64) (r : BitVec 32) (nd : BitVec 32)
      ghost (doneGs : List (UInt32 × UInt32)) (doneOuts : List (UInt32 × UInt32))
        (remCls : List (List UInt32)) (remDst : List (BitVec 32)) (remOut : List (BitVec 32))
      inv
        (hR : r.toNat ≤ ix.n_clauses.toNat)
        (hNdEq : nd.toNat = nd0.toNat + doneGs.length)
        (hOutDone : doneOuts.length = r.toNat)
        (hParseRem : parseInvClausesAux invBs s.L.toNat
          (ix.n_clauses.toNat - r.toNat) pos.toNat [] = some (remCls, invBs.length))
        (hNxtEq : IndInv.nxtInvAux lnxt nd0.toNat ⟨guard⟩ cls =
          (doneGs ++ (IndInv.nxtInvAux lnxt nd.toNat ⟨guard⟩ remCls).1,
            doneOuts ++ (IndInv.nxtInvAux lnxt nd.toNat ⟨guard⟩ remCls).2))
        (hRemLen : remDst.length = 2 * IndInv.totalLitsList remCls)
        (hRemOutLen : remOut.length = 2 * remCls.length)
      mem (Eq ((toWcCtx s).At cx) ⋆ Eq ((toIndInvCtx ix).At ixPtr) ⋆ bytesMem s.wit_ptr invBs ⋆
        array (t := i32) s.lnxt (wcU32List lnxt) ⋆
        array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
        array (t := i32) (iiGateAddr ix nd.toNat) remDst ⋆
        array (t := i32) (ix.out0 + 8#64) (iiPairsFlat doneOuts) ⋆
        array (t := i32) (ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat)) remOut ⋆ R)
      decreasing (ix.n_clauses.toNat - r.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨([], [], cls, dst0, out0), Nat.zero_le _, by simp, rfl,
          by simpa using hParseAll, by simp, hDst0, hOut0, by simpa using hm0⟩
    · fsteps_nogrp
      · tactic =>
          have hrLt : r.toNat < ix.n_clauses.toNat := ‹_›
          have hSubSucc : ix.n_clauses.toNat - r.toNat =
              (ix.n_clauses.toNat - (r.toNat + 1)) + 1 := by omega
          rw [hSubSucc] at hParseRem
          obtain ⟨len32, cl, rest, rfl, hBound, hRdLen, hClLen, hClParse, hRestParse⟩ :=
            parseInvClausesAux_cons_inv hParseRem
          have hNxtM := nxtInvAux_meta_local lnxt cls nd0.toNat ⟨guard⟩
          have hStepM := nxtInvAux_meta_local lnxt (cl :: rest) nd.toNat ⟨guard⟩
          have hTotLen : doneGs.length + (cl.length + IndInv.totalLitsList rest) =
              IndInv.totalLitsList cls := by
            have hL := congrArg (fun t => t.1.length) hNxtEq
            rw [hNxtM.1, List.length_append, hStepM.1] at hL
            simp only [IndInv.totalLitsList] at hL; omega
          have hPos4 : pos.toNat + 4 ≤ invBs.length := by omega
          have hP4 : (pos + 4).toNat = pos.toNat + 4 := by
            have := pos.isLt; c0_bv_omega [hPos4, hInvFit]
          have hDp : ix.gate0 + 8 * BitVec.setWidth 64 (nd - ix.n_pi - 1) =
              iiGateAddr ix nd.toNat := iiGateAddr_c0 ix (by omega)
          have hRemGe : 2 * cl.length ≤ remDst.length := by
            rw [hRemLen]; simp [IndInv.totalLitsList]; omega
          have hOutGe : 2 ≤ remOut.length := by rw [hRemOutLen]; simp; omega
          rw [array_i32_split (iiGateAddr ix nd.toNat) remDst hRemGe,
            array_i32_split (ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat)) remOut hOutGe] at hm
          obtain ⟨o0, o1, hTakeO⟩ : ∃ o0 o1, remOut.take 2 = [o0, o1] := by
            have hLen2 : (remOut.take 2).length = 2 := by simp; omega
            match remOut.take 2, hLen2 with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          sym =>
            fcall hRd
            fsteps_nogrp
            tactic =>
              rw [hRdLen]
              apply wp_call_of_spec; apply hClause
              dsimp only [vals, Arg.val]
              rw [hDp]
              refine ⟨s, invBs, lnxt, cl, remDst.take (2 * cl.length),
                Eq ((toIndInvCtx ix).At ixPtr) ⋆
                  array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
                  array (t := i32) (iiGateAddr ix nd.toNat + BitVec.ofNat 64 (4 * (2 * cl.length)))
                    (remDst.drop (2 * cl.length)) ⋆
                  array (t := i32) (ix.out0 + 8#64) (iiPairsFlat doneOuts) ⋆
                  array (t := i32) (ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat))
                    (remOut.take 2) ⋆
                  array (t := i32) (ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat) +
                    BitVec.ofNat 64 (4 * 2)) (remOut.drop 2) ⋆ R,
                hInvLen, hInvFit, hLnxt, by rw [UInt32.toNat_toBitVec, hP4]; exact hClParse,
                by simp only [UInt32.toNat_toBitVec]; rw [← hClLen]; omega,
                by simp only [List.length_take, UInt32.toNat_toBitVec, ← hClLen]; omega,
                by rw [wcCtxMem_eq_At]; framecalc using hm, ?_⟩
              intro m1 hm1
              rw [wcCtxMem_eq_At, hTakeO] at hm1
              have hOutBase : ix.out0 + 4 * BitVec.setWidth 64 (2 * (1 + r)) =
                  ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat) := by
                rw [ptr_add_ofNat_assoc]
                congr 1; apply BitVec.eq_of_toNat_eq
                have h2r : (2 * (1 + r) : BitVec 32).toNat = 2 * (1 + r.toNat) := by
                  c0_bv_omega [hrLt, hClsLen, hOutFit]
                rw [BitVec.toNat_mul, BitVec.toNat_setWidth, h2r, BitVec.toNat_ofNat,
                  show (4 : BitVec 64).toNat = 4 from rfl]
                omega
              rw [← hOutBase] at hm1
              clear hm hRdLen
              sym =>
                fsteps_nogrp
                ftactic =>
                  subst_vars
                  try simp only [Nat.reduceDiv, List.set_cons_zero, List.set_cons_succ] at *
                  have hRAdd : (r + 1).toNat = r.toNat + 1 := by
                    have := ix.n_clauses.isLt; c0_bv_omega [hrLt]
                  have hNdNext : (nd + len32.toBitVec).toNat = nd.toNat + cl.length := by
                    simp only [BitVec.toNat_add, UInt32.toNat_toBitVec]
                    rw [← hClLen, Nat.mod_eq_of_lt (by omega)]
                  have hPNext : (pos + 4 + 4 * BitVec.setWidth 64 len32.toBitVec).toNat =
                      pos.toNat + 4 + 4 * len32.toNat := by
                    have := len32.toBitVec.isLt
                    have h4L : (4 * BitVec.setWidth 64 len32.toBitVec).toNat = 4 * len32.toNat := by
                      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
                        show (4 : BitVec 64).toNat = 4 from rfl,
                        Nat.mod_eq_of_lt (by omega : len32.toNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : 4 * len32.toNat < 2 ^ 64)]
                    rw [BitVec.toNat_add, hP4, h4L, Nat.mod_eq_of_lt (by omega)]
                  let newDoneGs := doneGs ++ IndInv.nxtClauseGates lnxt nd.toNat ⟨guard⟩ cl
                  let newDoneOuts :=
                    doneOuts ++ [(IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ cl.length, 0)]
                  have hJoinGs : (array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat doneGs) ⋆
                      array (t := i32) (iiGateAddr ix nd.toNat)
                        (iiPairsFlat (IndInv.nxtClauseGates lnxt nd.toNat ⟨guard⟩ cl))) =
                      array (t := i32) (iiGateAddr ix nd0.toNat) (iiPairsFlat newDoneGs) := by
                    rw [show iiGateAddr ix nd.toNat =
                        iiGateAddr ix nd0.toNat +
                          BitVec.ofNat 64 (4 * (iiPairsFlat doneGs).length) by
                        rw [iiPairsFlat_length, iiGateAddr_step ix hNdGe, hNdEq],
                      array_i32_split_join_aux]
                    simp only [newDoneGs, iiPairsFlat_append]
                  have hJoinOuts : (array (t := i32) (ix.out0 + 8#64) (iiPairsFlat doneOuts) ⋆
                      array (t := i32) (ix.out0 + 4 * BitVec.setWidth 64 (2 * (1 + r)))
                        [(IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ cl.length).toBitVec, 0#32]) =
                      array (t := i32) (ix.out0 + 8#64) (iiPairsFlat newDoneOuts) := by
                    rw [hOutBase,
                      show [(IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ cl.length).toBitVec, 0#32] =
                        iiPairsFlat [(IndInv.nxtClauseEnd nd.toNat ⟨guard⟩ cl.length, 0)] from rfl,
                      show ix.out0 + 8#64 + BitVec.ofNat 64 (8 * r.toNat) =
                        ix.out0 + 8#64 + BitVec.ofNat 64 (4 * (iiPairsFlat doneOuts).length) by
                        rw [iiPairsFlat_length, hOutDone]; congr 2; omega,
                      array_i32_split_join_aux]
                    simp only [newDoneOuts, iiPairsFlat_append]
                  have hRemGAddr : iiGateAddr ix nd.toNat + BitVec.ofNat 64 (4 * (2 * cl.length)) =
                      iiGateAddr ix (nd + len32.toBitVec).toNat := by
                    rw [hNdNext, iiGateAddr_step ix (by omega)]
                  have hRemOAddr : ix.out0 + 4 * BitVec.setWidth 64 (2 * (1 + r)) +
                      BitVec.ofNat 64 (4 * 2) =
                      ix.out0 + 8#64 + BitVec.ofNat 64 (8 * (r + 1).toNat) := by
                    rw [hOutBase, ptr_add_ofNat_assoc, hRAdd]
                    rw [show 8 * r.toNat + 4 * 2 = 8 * (r.toNat + 1) by omega]
                  refine ⟨(newDoneGs, newDoneOuts, rest,
                      remDst.drop (2 * cl.length), remOut.drop 2),
                    ⟨by rw [hRAdd]; omega,
                     by rw [hNdNext]; simp [newDoneGs, nxtClauseGates_len]; omega,
                     by rw [hRAdd]; simp [newDoneOuts, hOutDone],
                     by rw [hRAdd, hPNext]; exact hRestParse,
                     ?_,
                     by simp [hRemLen, IndInv.totalLitsList]; omega,
                     by simp [hRemOutLen]; omega,
                     ?_⟩,
                    by rw [hRAdd]; omega⟩
                  · rw [hNxtEq, hNdNext]
                    simp only [IndInv.nxtInvAux, newDoneGs, newDoneOuts, List.append_assoc,
                      List.cons_append, List.nil_append]
                  · rw [← hJoinGs, ← hJoinOuts, ← hRemGAddr, ← hRemOAddr]
                    framecalc
      · ftactic =>
          have hREq : r.toNat = ix.n_clauses.toNat := by omega
          rw [hREq, Nat.sub_self] at hParseRem
          simp only [parseInvClausesAux, List.reverse_nil, Option.some.injEq,
            Prod.mk.injEq] at hParseRem
          obtain ⟨rfl, _⟩ := hParseRem
          have hRem0 : remDst = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [IndInv.totalLitsList] using hRemLen)
          have hOut0' : remOut = [] := List.eq_nil_of_length_eq_zero (by simpa using hRemOutLen)
          subst hRem0 hOut0'
          rw [array_nil (t := i32), array_nil (t := i32)] at hm
          simp only [IndInv.nxtInvAux, List.append_nil] at hNxtEq
          have hRes1 : (IndInv.nxtInvAux lnxt nd0.toNat ⟨guard⟩ cls).1 = doneGs :=
            congrArg Prod.fst hNxtEq
          have hRes2 : (IndInv.nxtInvAux lnxt nd0.toNat ⟨guard⟩ cls).2 = doneOuts :=
            congrArg Prod.snd hNxtEq
          rw [hRes1, hRes2, wcCtxMem_eq_At, indInvCtxMem_eq_At]
          framecalc using hm

end LeanQbe.T.Examples.Cec.IndInv.Proofs
