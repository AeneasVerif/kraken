/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.DotCol`: Verified WP Proof for `bwen_csc_dot_col` (`<= std3`)

Verifies `bwen_csc_dot_col` against `bwenCscDotColSpec`:
1. Handles empty columns (`m = 0`), Rump accumulation (`CscDotAccState`), exact-zero fast path
   (`abs_s == 0.0` with per-entry zero check), and tight per-column `m = c1 - c0 ≤ n` enclosure
   (`cscDotAccState_enclosure`).
2. Connects the slice sum `cscColDotSlice` directly to `P.xtVec v j` via
   `CscHelpers.xtVec_eq_cscColDotSlice` (`WireCsc.finSum_eq_csc_sum_slice`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.DotCol

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private theorem cscColDotSlice_eq_foldl {M : CscMat} (hV : CscMatValid M)
    (j : Fin M.p) (v : RVec M.n) :
    let c0 := M.colPtr j.castSucc
    let c1 := M.colPtr j.succ
    let m := c1 - c0
    cscColDotSlice M hV j v =
      (List.range m).foldl
        (fun acc t => acc +
          if h : c0 + t < M.nnz then
            let k : Fin M.nnz := ⟨c0 + t, h⟩
            f64ValRat (M.valsBits k) * v ⟨M.rowIdx k, hV.rowLt k⟩
          else 0) 0 := by
  unfold cscColDotSlice
  have hc1 := csc_colPtr_le_nnz hV j.succ
  refine finSum_eq_foldl_range _ _ fun t => ?_
  have hlt : M.colPtr j.castSucc + t.val < M.nnz := by omega
  simp [hlt]

private theorem foldl_range_step (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc t => acc + f t) 0 =
      (List.range k).foldl (fun acc t => acc + f t) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; simp

private theorem foldl_range_zero_of_all_zero (f : Nat → Rat) :
    ∀ m : Nat, (∀ t < m, f t = 0) →
      (List.range m).foldl (fun acc t => acc + f t) 0 = 0
  | 0, _ => rfl
  | m + 1, hz => by
    rw [foldl_range_step, foldl_range_zero_of_all_zero f m (fun t ht => hz t (by omega)),
      hz m (Nat.lt_succ_self m)]; grind

private theorem csc_rowIdx_slice_split {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} {c0 c1 : Nat}
    (hVal : ValidatedCscProb ps pb M P) (hc01 : c0 ≤ c1) (hc1N : c1 ≤ M.nnz) :
    array (t := i32) ps.pRowIdx pb.rowIdxWs =
      (array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c0)) ((pb.rowIdxWs.drop c0).take (c1 - c0)) ⋆
       (array (t := i32) ps.pRowIdx (pb.rowIdxWs.take c0) ⋆
        array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c1)) (pb.rowIdxWs.drop c1))) := by
  have hL := hVal.hrowL
  rw [array_i32_split_at ps.pRowIdx pb.rowIdxWs c0 (by omega)]
  rw [array_i32_split_at (ps.pRowIdx + BitVec.ofNat 64 (4 * c0)) (pb.rowIdxWs.drop c0) (c1 - c0)
    (by simp; omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 4 * c0 + 4 * (c1 - c0) = 4 * c1 by omega, show c0 + (c1 - c0) = c1 by omega]
  ac_rfl

private theorem csc_vals_slice_split {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {M : CscMat} {P : UnifiedProb} {c0 c1 : Nat}
    (hVal : ValidatedCscProb ps pb M P) (hc01 : c0 ≤ c1) (hc1N : c1 ≤ M.nnz) :
    array64 ps.pVals pb.valsWs =
      (array64 (ps.pVals + BitVec.ofNat 64 (8 * c0)) ((pb.valsWs.drop c0).take (c1 - c0)) ⋆
       (array64 ps.pVals (pb.valsWs.take c0) ⋆
        array64 (ps.pVals + BitVec.ofNat 64 (8 * c1)) (pb.valsWs.drop c1))) := by
  have hL := hVal.hvalL
  rw [array64_slice_out ps.pVals pb.valsWs c0 (c1 - c0) (by omega),
    show c0 + (c1 - c0) = c1 by omega]

set_option maxHeartbeats 400000 in
/-- `bwen_csc_dot_col` satisfies `bwenCscDotColSpec` with zero `sorry`. -/
public theorem bwen_csc_dot_col_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenCscDotColSpec xs m Q X →
      Func.wp Γ bwen_csc_dot_col_body xs m Q X := by
  rintro ⟨probPtr, j, vPtr, uOverDenHi, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, M, P, vWs, out0, R, hm, hVal, hvL, hj, hQ⟩
  unfold Func.wp bwen_csc_dot_col_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hMn := hVal.hMn; have hMp := hVal.hMp
  have hMnnz := hVal.hnnz; have hMv := hVal.hMval
  have hcolL := hVal.hcolL; have hrowL := hVal.hrowL; have hvalL := hVal.hvalL
  have hnM := P.hn.2; have hpM := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let jP : Fin P.p := ⟨j.toNat, hj⟩
  let jM : Fin M.p := ⟨j.toNat, by omega⟩
  let vVec : RVec P.n := fun i => f64ValRat (vWs.getD i.val 0#64)
  let c0 := M.colPtr jM.castSucc
  let c1 := M.colPtr jM.succ
  have hc01 : c0 ≤ c1 := hMv.ptrMono jM
  have hc1N : c1 ≤ M.nnz := csc_colPtr_le_nnz hMv jM.succ
  have hnp : P.n * P.p ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  have hnnzLt64 : M.nnz < 2 ^ 50 := by
    have := hVal.hnnzLe; unfold bwenMaxDim at hnp; omega
  have hmLeN : c1 - c0 ≤ P.n := by
    by_cases hne : c0 < c1
    · have hmono : ∀ t : Nat, (ht : t < c1 - c0) → t ≤ M.rowIdx ⟨c0 + t, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hst := hMv.rowStrict jM ⟨c0 + t, by omega⟩ ⟨c0 + (t + 1), by omega⟩
            (by dsimp only [c0]; omega) (by dsimp only; omega) (by dsimp only [c1]; omega)
          omega
      have hlast := hmono (c1 - c0 - 1) (by omega)
      have hlt := hMv.rowLt ⟨c0 + (c1 - c0 - 1), by omega⟩
      omega
    · omega
  have hRetOut : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        (CscDotDenomCtx P.n uOverDenHi →
          f64ValRat lo' ≤ P.xtVec vVec jP ∧ P.xtVec vVec jP ≤ f64ValRat hi')) →
      Q (ok, ()) m' :=
    fun ok lo' hi' m' hm' hok =>
      hQ ok { out0 with tmp_lo := lo', tmp_hi := hi' } m'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm'⟩ hok
  have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  have hc0Eq : (pb.colPtrWs[j.toNat]'(by omega)).toNat = c0 := by
    rw [getElem_eq_getD pb.colPtrWs 0#64 (by omega) rfl]; exact hVal.hColEq jM.castSucc
  have hc1Eq : (pb.colPtrWs[j.toNat + 1]'(by omega)).toNat = c1 := by
    rw [getElem_eq_getD pb.colPtrWs 0#64 (by omega) rfl]; exact hVal.hColEq jM.succ
  have hmSub : (pb.colPtrWs[j.toNat + 1]'(by omega) - pb.colPtrWs[j.toNat]'(by omega)).toNat =
      c1 - c0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hc1Eq, hc0Eq]
  let rSlice : List (BitVec 32) := (pb.rowIdxWs.drop c0).take (c1 - c0)
  let vSlice : List (BitVec 64) := (pb.valsWs.drop c0).take (c1 - c0)
  have hrSL : rSlice.length = c1 - c0 := by simp [rSlice, hrowL]; omega
  have hvSL : vSlice.length = c1 - c0 := by simp [vSlice, hvalL]; omega
  let rOff : BitVec 64 := ps.pRowIdx + (pb.colPtrWs[j.toNat]'(by omega)) * 4#64
  let vOff : BitVec 64 := ps.pVals + (pb.colPtrWs[j.toNat]'(by omega)) * 8#64
  have hrOffEq : ps.pRowIdx + BitVec.ofNat 64 (4 * c0) = rOff := by
    dsimp only [rOff]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hc0Eq]
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hvOffEq : ps.pVals + BitVec.ofNat 64 (8 * c0) = vOff := by
    dsimp only [vOff]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hc0Eq]
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop,
      Rsh = Shield (array (t := i32) ps.pRowIdx (pb.rowIdxWs.take c0) ⋆
              array (t := i32) (ps.pRowIdx + BitVec.ofNat 64 (4 * c1)) (pb.rowIdxWs.drop c1) ⋆
              array64 ps.pVals (pb.valsWs.take c0) ⋆
              array64 (ps.pVals + BitVec.ofNat 64 (8 * c1)) (pb.valsWs.drop c1) ⋆
              array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
              (if ps.nGroups = 0#64 then emp
               else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                    array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                    array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  have hmUnf : (array64 probPtr ps.toWords ⋆ array64 ps.pColPtr pb.colPtrWs ⋆
      array (t := i32) rOff rSlice ⋆ array64 vOff vSlice ⋆ array64 vPtr vWs ⋆
      array64 outPtr out0.toWords ⋆ Rsh) mem := by
    rw [hRshDef]; unfold CscProbMem BwenCscProbMem BwenCertOutMem at hm
    rw [csc_rowIdx_slice_split hVal hc01 hc1N, csc_vals_slice_split hVal hc01 hc1N,
      hrOffEq, hvOffEq] at hm
    unfold Shield; exact sep_cast hm (by ac_rfl)
  have hmBack : ∀ lo' hi' m',
      (array64 probPtr ps.toWords ⋆ array64 ps.pColPtr pb.colPtrWs ⋆
        array (t := i32) rOff rSlice ⋆ array64 vOff vSlice ⋆ array64 vPtr vWs ⋆
        array64 outPtr { out0 with tmp_lo := lo', tmp_hi := hi' }.toWords ⋆ Rsh) m' →
      (CscProbMem probPtr ps pb ⋆ array64 vPtr vWs ⋆
        BwenCertOutMem outPtr { out0 with tmp_lo := lo', tmp_hi := hi' } ⋆ R) m' := by
    intro lo' hi' m' hm'
    rw [hRshDef] at hm'
    unfold CscProbMem BwenCscProbMem BwenCertOutMem
    rw [csc_rowIdx_slice_split hVal hc01 hc1N, csc_vals_slice_split hVal hc01 hc1N,
      hrOffEq, hvOffEq]
    unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  clear hm hRshDef
  dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords] at hmUnf
  let termFn : Nat → Rat := fun t =>
    if h : c0 + t < M.nnz then
      let k : Fin M.nnz := ⟨c0 + t, h⟩
      f64ValRat (M.valsBits k) * vVec ⟨M.rowIdx k, by have := hMv.rowLt k; omega⟩
    else 0
  have hXtEq : P.xtVec vVec jP = (List.range (c1 - c0)).foldl (fun acc t => acc + termFn t) 0 := by
    rw [xtVec_eq_cscColDotSlice hVal jP vVec, cscColDotSlice_eq_foldl]
  have hRowSliceLt : ∀ (idx : Nat) (hidx : idx < c1 - c0),
      (rSlice[idx]'(by omega)).toNat < P.n := by
    intro idx hidx
    simp only [rSlice, List.getElem_take, List.getElem_drop]
    rw [getElem_eq_getD pb.rowIdxWs 0#32 (by omega) rfl,
      (hVal.hRowValEq ⟨c0 + idx, by omega⟩).1]
    have := hMv.rowLt ⟨c0 + idx, by omega⟩; omega
  sym =>
    fsteps_nogrp
    · -- `m == 0ULL`
      tactic =>
        have hm0 : c1 - c0 = 0 := by
          have h0 : pb.colPtrWs[j.toNat + 1]'(by omega) - pb.colPtrWs[j.toNat]'(by omega) = 0#64 :=
            by assumption
          have h0n := congrArg BitVec.toNat h0; rw [hmSub] at h0n; exact h0n
        refine hRetOut true 0#64 0#64 _ (hmBack 0#64 0#64 _ (by
          dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords]; framecalc)) ?_
        refine fun _ => ⟨f64IsFinite_zero, f64IsFinite_zero, fun _ => ?_⟩
        rw [hXtEq, hm0, f64ValRat_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · -- `m > 0`: Loop 1 over `k = 0 .. m - 1`
      ftactic =>
        have hmPos : 1 ≤ c1 - c0 := by
          have hne : pb.colPtrWs[j.toNat + 1]'(by omega) - pb.colPtrWs[j.toNat]'(by omega) ≠ 0#64 :=
            by assumption
          have : (c1 - c0) ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (hmSub.trans h))
          omega
        refine wp_loop_inv_same (ts := [f64, f64, i64])
          (fun (s, absS, k, ()) => k.toNat ≤ c1 - c0 ∧
            CscDotAccState s absS k.toNat
              ((List.range k.toNat).foldl (fun acc t => acc + termFn t) 0))
          (fun (_, _, k, ()) => (c1 - c0) - k.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic => exact ⟨Nat.zero_le _, cscDotAccState_init⟩)
          (fun J1 (s, absS, k, ()) ⟨hkLe, hAcc⟩ ih1 => ?_)
        sym =>
          fstep; fstep
          · ftactic =>
              have hkLt : k.toNat < c1 - c0 := by
                have hc' : k.toNat < (pb.colPtrWs[j.toNat + 1]'(by omega)).toNat -
                    (pb.colPtrWs[j.toNat]'(by omega)).toNat := by assumption
                rwa [hc1Eq, hc0Eq] at hc'
              have hrkN : (rSlice[k.toNat]'(by omega)).toNat < P.n := hRowSliceLt k.toNat hkLt
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hk1 := bv64_add1_toNat k (by omega)
                    rw [hk1]; omega
                · tactic =>
                    rename_i pk hpk sNew hsNew haNew
                    have hk1 := bv64_add1_toNat k (by omega)
                    have hkNNZ : c0 + k.toNat < M.nnz := by omega
                    let kf : Fin M.nnz := ⟨c0 + k.toNat, hkNNZ⟩
                    have hrGet : (rSlice[k.toNat]'(by omega)).toNat = M.rowIdx kf := by
                      simp only [rSlice, List.getElem_take, List.getElem_drop]
                      rw [getElem_eq_getD pb.rowIdxWs 0#32 (by omega) rfl]
                      exact (hVal.hRowValEq kf).1
                    have hvGet : vSlice[k.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                        (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                          rw [Nat.add_sub_cancel]; omega) = M.valsBits kf := by
                      have h := congrArg (fun x => vSlice.getD x 0#64)
                        (Nat.add_sub_cancel k.toNat (pb.colPtrWs[j.toNat]'(by omega)).toNat)
                      rw [getElem_eq_getD vSlice 0#64 (by rw [Nat.add_sub_cancel]; omega) rfl,
                        h, ← getElem_eq_getD vSlice 0#64 (by omega) rfl]
                      simp only [vSlice, List.getElem_take, List.getElem_drop]
                      rw [getElem_eq_getD pb.valsWs 0#64 (by omega) rfl]
                      exact (hVal.hRowValEq kf).2
                    let jM : Fin M.p := ⟨j.toNat, by omega⟩
                    have hidxE : ((List.take (M.colPtr jM.succ - M.colPtr jM.castSucc)
                        (List.drop (M.colPtr jM.castSucc) pb.rowIdxWs))[
                        k.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                        (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                          rw [Nat.add_sub_cancel]; change k.toNat < rSlice.length; omega)).toNat =
                        M.rowIdx kf := by
                      have h := congrArg (fun x => (rSlice.getD x 0#32).toNat)
                        (Nat.add_sub_cancel k.toNat (pb.colPtrWs[j.toNat]'(by omega)).toNat)
                      change (rSlice[k.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                        (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                          rw [Nat.add_sub_cancel]; omega)).toNat = M.rowIdx kf
                      rw [getElem_eq_getD rSlice 0#32 (by rw [Nat.add_sub_cancel]; omega) rfl,
                        h, ← getElem_eq_getD rSlice 0#32 (by omega) rfl, hrGet]
                    have hvElem : vWs[((List.take (M.colPtr jM.succ - M.colPtr jM.castSucc)
                        (List.drop (M.colPtr jM.castSucc) pb.rowIdxWs))[
                        k.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                        (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                          rw [Nat.add_sub_cancel]; change k.toNat < rSlice.length; omega)).toNat]'(by
                        rw [hidxE]; have := hMv.rowLt kf; omega) =
                        vWs.getD (M.rowIdx kf) 0#64 :=
                      getElem_eq_getD vWs 0#64 (by rw [hidxE]; have := hMv.rowLt kf; omega) hidxE
                    rw [hvGet, hvElem] at hpk
                    have hstep := cscDotAccState_step hAcc hpk hsNew haNew
                    refine ⟨by rw [hk1]; omega, ?_⟩
                    rw [hk1, foldl_range_step]
                    have htf : termFn k.toNat =
                        f64ValRat (M.valsBits kf) * vVec ⟨M.rowIdx kf, by have := hMv.rowLt kf; omega⟩ := by
                      dsimp only [termFn]; simp [hkNNZ, kf]
                    rw [htf]; exact hstep
          · -- Exit Loop 1 (`k = m`): finiteness check + exact-zero + Rump enclosure
            fstep
            ftactic =>
              have hkEq : k.toNat = c1 - c0 := by
                have hnot : (pb.colPtrWs[j.toNat + 1]'(by omega)).toNat -
                    (pb.colPtrWs[j.toNat]'(by omega)).toNat ≤ k.toNat := by assumption
                rw [hc1Eq, hc0Eq] at hnot; omega
              rw [hkEq, ← hXtEq] at hAcc
              have hJfail : J () mem := by
                apply hJ () mem
                sym =>
                  fsteps
                  tactic =>
                    exact hRetOut false ivNInfBits ivPInfBits _
                      (hmBack ivNInfBits ivPInfBits _ (by
                        dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords,
                          ivNInfBits, ivPInfBits]; framecalc)) (fun h => nomatch h)
              clear hJ
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hsF : f64IsFinite s = true := (f64IsFinite_iff_expMask s).mpr (by assumption)
                  have haF : f64IsFinite absS = true :=
                    (f64IsFinite_iff_expMask absS).mpr (by assumption)
                  have hJrump : J () mem := by
                    apply hJ () mem
                    sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i coeffHi hcoeffHi
                      fsteps_nogrp
                      fcall hMulHi; rename_i mEtaHi hmEtaHi
                      fcall hMulHi; rename_i ca hca
                      fcall hAddHi; rename_i errHi herrHi
                      fcall hSubLo; rename_i lo hlo
                      fcall hAddHi; rename_i hi hhi
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJfail2 : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps
                            tactic =>
                              exact hRetOut false ivNInfBits ivPInfBits _
                                (hmBack ivNInfBits ivPInfBits _ (by
                                  dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords,
                                    ivNInfBits, ivPInfBits]; framecalc)) (fun h => nomatch h)
                        clear hJ
                        sym =>
                          fsteps
                          tactic =>
                            have hloF : f64IsFinite lo = true :=
                              (f64IsFinite_iff_expMask lo).mpr (by assumption)
                            have hhiF : f64IsFinite hi = true :=
                              (f64IsFinite_iff_expMask hi).mpr (by assumption)
                            refine hRetOut true lo hi _ (hmBack lo hi _ (by
                              dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords]
                              framecalc)) fun _ => ⟨hloF, hhiF, fun hCtx => ?_⟩
                            have hm1Ex := uitofp64_exact_lt_2_53 (c1 - c0 + 1) (by omega)
                            have hmEx := uitofp64_exact_lt_2_53 (c1 - c0) (by omega)
                            have hcoeffBd : f64IsFinite coeffHi = true →
                                ((c1 - c0 + 1 : Nat) : Rat) * f64ValRat uOverDenHi ≤
                                  f64ValRat coeffHi := fun hf => by
                              have h1 := (hcoeffHi hf).2.2
                              rw [hc1Eq, hc0Eq] at h1
                              change f64ValRat (f64OfInt ((c1 - c0 + 1 : Nat) : Int)) *
                                f64ValRat uOverDenHi ≤ f64ValRat coeffHi at h1
                              rwa [hm1Ex.2] at h1
                            have hmetaBd : f64IsFinite mEtaHi = true →
                                ((c1 - c0 : Nat) : Rat) * (2 * eta64) ≤ f64ValRat mEtaHi :=
                              fun hf => by
                                have h1 := (hmEtaHi hf).2.2
                                rw [hc1Eq, hc0Eq] at h1
                                change f64ValRat (f64OfInt ((c1 - c0 : Nat) : Int)) *
                                  f64ValRat 1#64 ≤ f64ValRat mEtaHi at h1
                                rwa [hmEx.2, f64ValRat_ivEta] at h1
                            exact cscDotAccState_enclosure hmPos hmLeN (by omega) hAcc hCtx
                              hsF haF hloF hhiF hcoeffBd hmetaBd hca herrHi hlo hhi
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- Exact-zero branch (`abs_s == 0.0`)
                      ftactic =>
                        refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
                          (fun x => x)
                          (fun (ez, _, ()) mB => mB = mem ∧
                            (ez = true → ∀ t : Nat, t < c1 - c0 → termFn t = 0))
                          (fun x => x)
                          (fun (t, ()) => (c1 - c0) - t.toNat)
                          (fun (t, ()) mL => mL = mem ∧ t.toNat ≤ c1 - c0 ∧
                            ∀ q : Nat, q < t.toNat → termFn q = 0)
                          (fun _ _ _ ⟨hmB, hEz⟩ => by
                            subst hmB
                            sym =>
                              fsteps
                              tactic =>
                                refine hRetOut true 0#64 0#64 _ (hmBack 0#64 0#64 _ (by
                                  dsimp only [BwenCscProbStruct.toWords, BwenCertOutStruct.toWords]
                                  framecalc)) fun _ => ⟨f64IsFinite_zero, f64IsFinite_zero, fun _ => ?_⟩
                                rw [hXtEq, foldl_range_zero_of_all_zero termFn (c1 - c0)
                                  (hEz (by assumption)), f64ValRat_zero]
                                exact ⟨Rat.le_refl, Rat.le_refl⟩)
                          (fun _ _ (t, ()) mL _ iht ⟨hmL, htLe, htInv⟩ => ?_)
                          (fun _ _ _ _ => by
                            sym =>
                              fsteps
                              tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩)
                        subst hmL
                        sym =>
                          fstep; fstep
                          · ftactic =>
                              have htLt : t.toNat < c1 - c0 := by
                                have hc' : t.toNat < (pb.colPtrWs[j.toNat + 1]'(by omega)).toNat -
                                    (pb.colPtrWs[j.toNat]'(by omega)).toNat := by assumption
                                rwa [hc1Eq, hc0Eq] at hc'
                              have hrtN : (rSlice[t.toNat]'(by omega)).toNat < P.n :=
                                hRowSliceLt t.toNat htLt
                              sym =>
                                fsteps_nogrp
                                fstep
                                ftactic =>
                                  have hJnext : termFn t.toNat = 0 → J () mL := by
                                    intro htz
                                    apply hJ () mL
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          have ht1 := bv64_add1_toNat t (by omega)
                                          rw [ht1]; omega
                                      · tactic =>
                                          have ht1 := bv64_add1_toNat t (by omega)
                                          refine ⟨rfl, by rw [ht1]; omega, fun q hq => ?_⟩
                                          rw [ht1] at hq
                                          by_cases hqt : q = t.toNat
                                          · subst hqt; exact htz
                                          · exact htInv q (by omega)
                                  clear hJ
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact ⟨rfl, fun h => nomatch h⟩
                                    · tactic =>
                                        have htNNZ : c0 + t.toNat < M.nnz := by omega
                                        let tf : Fin M.nnz := ⟨c0 + t.toNat, htNNZ⟩
                                        have hrGet : (rSlice[t.toNat]'(by omega)).toNat = M.rowIdx tf := by
                                          simp only [rSlice, List.getElem_take, List.getElem_drop]
                                          rw [getElem_eq_getD pb.rowIdxWs 0#32 (by omega) rfl]
                                          exact (hVal.hRowValEq tf).1
                                        let jM : Fin M.p := ⟨j.toNat, by omega⟩
                                        have hidxE : ((List.take (M.colPtr jM.succ - M.colPtr jM.castSucc)
                                            (List.drop (M.colPtr jM.castSucc) pb.rowIdxWs))[
                                            t.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                                            (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                                              rw [Nat.add_sub_cancel]; change t.toNat < rSlice.length; omega)).toNat =
                                            M.rowIdx tf := by
                                          have h := congrArg (fun x => (rSlice.getD x 0#32).toNat)
                                            (Nat.add_sub_cancel t.toNat (pb.colPtrWs[j.toNat]'(by omega)).toNat)
                                          change (rSlice[t.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                                            (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                                              rw [Nat.add_sub_cancel]; omega)).toNat = M.rowIdx tf
                                          rw [getElem_eq_getD rSlice 0#32 (by rw [Nat.add_sub_cancel]; omega) rfl,
                                            h, ← getElem_eq_getD rSlice 0#32 (by omega) rfl, hrGet]
                                        have hcf0 : fcmpLeaf .ne .d
                                            (vWs[((List.take (M.colPtr jM.succ - M.colPtr jM.castSucc)
                                              (List.drop (M.colPtr jM.castSucc) pb.rowIdxWs))[
                                              t.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                                              (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                                                rw [Nat.add_sub_cancel]; change t.toNat < rSlice.length; omega)).toNat]'(by
                                              rw [hidxE]; have := hMv.rowLt tf; omega))
                                            0#64 = false := by assumption
                                        have hcf : fcmpLeaf .ne .d (vWs.getD (M.rowIdx tf) 0#64) 0#64 = false := by
                                          rwa [getElem_eq_getD vWs 0#64 (by rw [hidxE]; have := hMv.rowLt tf; omega) hidxE] at hcf0
                                        dsimp only [termFn]; simp only [htNNZ, ↓reduceDIte]
                                        have hv0 : vVec ⟨M.rowIdx tf, by have := hMv.rowLt tf; omega⟩ = 0 := by
                                          by_cases hfin : f64IsFinite (vWs.getD (M.rowIdx tf) 0#64) = true
                                          · by_cases h0 : f64ValRat (vWs.getD (M.rowIdx tf) 0#64) = 0
                                            · exact h0
                                            · exfalso
                                              have hne := (fcmpLeaf_ne_zero_iff hfin).mpr h0
                                              rw [hcf] at hne; cases hne
                                          · exfalso
                                            have hnot : f64IsFinite (vWs.getD (M.rowIdx tf) 0#64) = false :=
                                              Bool.eq_false_iff.mpr hfin
                                            have hne : fcmpLeaf .ne .d (vWs.getD (M.rowIdx tf) 0#64) 0#64 = true := by
                                              have hu := (f64IsFinite_iff_isFinite _).symm.trans hnot
                                              unfold fcmpLeaf
                                              cases hup : unpackFloat .d (vWs.getD (M.rowIdx tf) 0#64) with
                                              | notANumber => rfl
                                              | infinity sgn => cases sgn <;> rfl
                                              | zero _ | finite _ _ _ _ => rw [hup] at hu; cases hu
                                            rw [hcf] at hne; cases hne
                                        rw [hv0]; grind
                                    · tactic =>
                                        have htNNZ : c0 + t.toNat < M.nnz := by omega
                                        let tf : Fin M.nnz := ⟨c0 + t.toNat, htNNZ⟩
                                        have hcf0 : fcmpLeaf .ne .d
                                            (vSlice[t.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                                              (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                                                rw [Nat.add_sub_cancel]; omega))
                                            0#64 = false := by assumption
                                        have hvGet : vSlice[t.toNat + (pb.colPtrWs[j.toNat]'(by omega)).toNat -
                                            (pb.colPtrWs[j.toNat]'(by omega)).toNat]'(by
                                              rw [Nat.add_sub_cancel]; omega) = M.valsBits tf := by
                                          have h := congrArg (fun x => vSlice.getD x 0#64)
                                            (Nat.add_sub_cancel t.toNat (pb.colPtrWs[j.toNat]'(by omega)).toNat)
                                          rw [getElem_eq_getD vSlice 0#64 (by rw [Nat.add_sub_cancel]; omega) rfl,
                                            h, ← getElem_eq_getD vSlice 0#64 (by omega) rfl]
                                          simp only [vSlice, List.getElem_take, List.getElem_drop]
                                          rw [getElem_eq_getD pb.valsWs 0#64 (by omega) rfl]
                                          exact (hVal.hRowValEq tf).2
                                        have hcf : fcmpLeaf .ne .d (M.valsBits tf) 0#64 = false :=
                                          hvGet ▸ hcf0
                                        have hx0 : f64ValRat (M.valsBits tf) = 0 := by
                                          by_cases h0 : f64ValRat (M.valsBits tf) = 0
                                          · exact h0
                                          · exfalso
                                            have hne := (fcmpLeaf_ne_zero_iff (hMv.valsFinite tf)).mpr h0
                                            rw [hcf] at hne; cases hne
                                        dsimp only [termFn]; simp only [htNNZ, ↓reduceDIte]
                                        rw [hx0]; grind
                          · fsteps
                            tactic =>
                              have htEq : t.toNat = c1 - c0 := by
                                have hc' : (pb.colPtrWs[j.toNat + 1]'(by omega)).toNat -
                                    (pb.colPtrWs[j.toNat]'(by omega)).toNat ≤ t.toNat := by
                                  assumption
                                rw [hc1Eq, hc0Eq] at hc'; omega
                              exact ⟨rfl, fun _ q hq => htInv q (by omega)⟩

#assert_std3 bwen_csc_dot_col_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.DotCol
