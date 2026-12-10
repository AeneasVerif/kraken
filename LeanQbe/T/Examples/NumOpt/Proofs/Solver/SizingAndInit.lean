/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.SizingAndInit`: WP Proofs for `work_bytes` & `init_state` (`<= std3`)

Verifies the scratch-buffer sizing and state-initialization functions of `bwen_verified_solver.h`:
1. `bwen_vsolv_work_bytes_wp`: exact match with `bwenVsolvWorkBytes`.
2. `bwen_vsolv_init_state_wp`: proves BOTH completeness (`ok = true` on valid aligned work buffer)
   AND soundness (`VsolvInitLayout workPtr ps st'`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Sizing & Layout Offset Helpers -/

private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl

private theorem bwenVsolvWorkBytes_eq_zero_of_bad {n p ng : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p) :
    bwenVsolvWorkBytes n p ng = 0 := by
  unfold bwenVsolvWorkBytes
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte]

private theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem vsolv_work_bytes_bv_eq {n p ng effNg : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ bwenMaxDim)
    (hngP : ng.toNat ≤ p.toNat)
    (heff : effNg.toNat = if ng.toNat == 0 then 1 else ng.toNat) :
    ((64 : BitVec 64) + p * 8 + n * 8 + ((p + 7) &&& ~~~7) +
      ((104 + 7) &&& ~~~7) + ((32 + 7) &&& ~~~7) +
      ((168 + 7) &&& ~~~7) + p * 8 + p * 8 + effNg * 8 +
      n * 8 + 2 * n * 8 + p * 8 + p * 8 + n * 8) =
    BitVec.ofNat 64 (bwenVsolvWorkBytes n.toNat p.toNat ng.toNat) := by
  have hpMax : bwenMaxDim = 1048576 := rfl
  have hap : ((p + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 p.toNat) :=
    bwenAlign8_bv_eq_ofNat p (by omega)
  have h104 : ((104 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h32 : ((32 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 32) := rfl
  have h168 : ((168 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 168) := rfl
  rw [hap, h104, h32, h168, bwenVsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM hngP]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, heff,
    bwenOutHdrBytes, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  rfl

private theorem vsolv_init_ptrs_eq (workPtr nW pW ngW effNg : BitVec 64)
    (hpM : pW.toNat ≤ bwenMaxDim)
    (heff : effNg.toNat = if ngW.toNat == 0 then 1 else ngW.toNat) :
    let n := nW.toNat; let p := pW.toNat
    let ng := if ngW.toNat == 0 then 1 else ngW.toNat
    let oBeta := bwenOutHdrBytes
    let oTheta := oBeta + p * 8
    let oScreen := oTheta + n * 8
    let oProb := oScreen + bwenAlign8 p
    let oCfg := oProb + bwenAlign8 104
    let oSt := oCfg + bwenAlign8 32
    let oCn2 := oSt + bwenAlign8 168
    let oCnh := oCn2 + p * 8
    let oGfrob := oCnh + p * 8
    let oR := oGfrob + ng * 8
    let oW2n := oR + n * 8
    let oBPrev := oW2n + 2 * n * 8
    let oBTmp := oBPrev + p * 8
    let oRTmp := oBTmp + p * 8
    let bBeta := (64#64 : BitVec 64)
    let bTheta := bBeta + pW * 8#64
    let bScreen := bTheta + nW * 8#64
    let bProb := bScreen + ((pW + 7#64) &&& ~~~7#64)
    let bCfg := bProb + ((104#64 + 7#64) &&& ~~~7#64)
    let bSt := bCfg + ((32#64 + 7#64) &&& ~~~7#64)
    let bCn2 := bSt + ((168#64 + 7#64) &&& ~~~7#64)
    let bCnh := bCn2 + pW * 8#64
    let bGfrob := bCnh + pW * 8#64
    let bR := bGfrob + effNg * 8#64
    let bW2n := bR + nW * 8#64
    let bBPrev := bW2n + 2#64 * nW * 8#64
    let bBTmp := bBPrev + pW * 8#64
    let bRTmp := bBTmp + pW * 8#64
    workPtr + bBeta = workPtr + BitVec.ofNat 64 oBeta ∧
    workPtr + bTheta = workPtr + BitVec.ofNat 64 oTheta ∧
    workPtr + bScreen = workPtr + BitVec.ofNat 64 oScreen ∧
    workPtr + bCn2 = workPtr + BitVec.ofNat 64 oCn2 ∧
    workPtr + bCnh = workPtr + BitVec.ofNat 64 oCnh ∧
    workPtr + bGfrob = workPtr + BitVec.ofNat 64 oGfrob ∧
    workPtr + bR = workPtr + BitVec.ofNat 64 oR ∧
    workPtr + bW2n = workPtr + BitVec.ofNat 64 oW2n ∧
    workPtr + bBPrev = workPtr + BitVec.ofNat 64 oBPrev ∧
    workPtr + bBTmp = workPtr + BitVec.ofNat 64 oBTmp ∧
    workPtr + bRTmp = workPtr + BitVec.ofNat 64 oRTmp := by
  have hpMax : bwenMaxDim = 1048576 := rfl
  have hap := bwenAlign8_bv_eq_ofNat pW (by omega)
  have h104 : ((104#64 + 7#64) &&& ~~~7#64 : BitVec 64) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h32 : ((32#64 + 7#64) &&& ~~~7#64 : BitVec 64) = BitVec.ofNat 64 (bwenAlign8 32) := rfl
  have h168 : ((168#64 + 7#64) &&& ~~~7#64 : BitVec 64) = BitVec.ofNat 64 (bwenAlign8 168) := rfl
  dsimp only
  rw [hap, h104, h32, h168]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, heff,
      bwenOutHdrBytes, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod])

/-! ## 2. `bwen_vsolv_work_bytes_wp` -/

/-- `bwen_vsolv_work_bytes` computes `bwenVsolvWorkBytes` exactly. -/
public theorem bwen_vsolv_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_vsolv_work_bytes_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_vsolv_work_bytes_body
  dsimp only [bwenVsolvWorkBytesSpec] at hQ
  sym =>
    fsteps
    · -- `n == 0`
      tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenVsolvWorkBytes_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · -- `p == 0`
      tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenVsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · -- `n > bwenMaxDim`
      tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenVsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · -- `p > bwenMaxDim`
      tactic =>
        have hgt : p.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenVsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · -- `n_groups > p`
      tactic =>
        have hgt : ng.toNat > p.toNat := by assumption
        rw [bwenVsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr hgt))))] at hQ
        exact hQ
    · -- `n_groups == 0`
      tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hng0 : ng.toNat = 0 := by rw [show ng = 0#64 from by assumption]; rfl
        have heq := vsolv_work_bytes_bv_eq (effNg := (1 : BitVec 64)) hn1 hnM hp1 hpM hngP
          (by simp [hng0])
        rw [heq]; exact hQ
    · -- `n_groups != 0`
      tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hngNe : ng.toNat ≠ 0 := by
          have hne : ng ≠ 0#64 := by assumption
          exact fun h => hne (BitVec.eq_of_toNat_eq h)
        have heq := vsolv_work_bytes_bv_eq (effNg := ng) hn1 hnM hp1 hpM hngP
          (by simp [beq_false_of_ne hngNe])
        rw [heq]; exact hQ

/-! ## 3. `bwen_vsolv_init_state_wp` -/

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_init_state` satisfies `bwenVsolvInitStateSpec` with BOTH completeness
(`ok = true` on valid aligned work buffers) AND soundness (`VsolvInitLayout workPtr ps st'`). -/
public theorem bwen_vsolv_init_state_wp (Γ : Env)
    (hWorkBytes : Γ.Has "bwen_vsolv_work_bytes" bwenVsolvWorkBytesSpec) :
    ∀ xs m Q X, bwenVsolvInitStateSpec xs m Q X →
      Func.wp Γ bwen_vsolv_init_state_body xs m Q X := by
  rintro ⟨probPtr, workPtr, wlen, stPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  unfold Func.wp bwen_vsolv_init_state_body
  by_cases hprob0 : probPtr = 0#64
  · subst hprob0; sym => fsteps; tactic => exact Or.inl rfl
  by_cases hwork0 : workPtr = 0#64
  · subst hwork0; sym => fsteps; tactic => exact Or.inr (Or.inl rfl)
  by_cases hst0 : stPtr = 0#64
  · subst hst0; sym => fsteps; tactic => exact Or.inr (Or.inr rfl)
  obtain ⟨ps, st0, R, hm, hQ⟩ := hNonNull hprob0 hwork0 hst0
  have hRetFalse :
      (((workPtr ||| wlen) &&& 7#64) = 0#64 →
        1 ≤ ps.n.toNat → ps.n.toNat ≤ bwenMaxDim →
        1 ≤ ps.p.toNat → ps.p.toNat ≤ bwenMaxDim →
        ps.nGroups.toNat ≤ ps.p.toNat →
        bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat → False) →
      Q (false, ()) mem := fun hno =>
    hQ false st0 mem hm
      (fun h1 h2 h3 h4 h5 h6 h7 => False.elim (hno h1 h2 h3 h4 h5 h6 h7))
      (fun h => nomatch h)
  have hmU :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
          st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
          st0.cert.errCode, st0.pBeta, st0.pTheta, st0.pScreen, st0.pColNorm2, st0.pColNormHi,
          st0.pGrpFrob, st0.pR, st0.pWork2n, st0.pBetaPrev, st0.pBetaTmp, st0.pRTmp,
          st0.iters] ⋆ R) mem := hm
  have hFinish : ∀ (effNg : BitVec 64) (m' : Mem 64),
      ((workPtr ||| wlen) &&& 7#64) = 0#64 →
      effNg.toNat = (if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat) →
      bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≠ 0 →
      bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat ≤ wlen.toNat →
      (let bBeta := (64#64 : BitVec 64)
       let bTheta := bBeta + ps.p * 8#64
       let bScreen := bTheta + ps.n * 8#64
       let bProb := bScreen + ((ps.p + 7#64) &&& ~~~7#64)
       let bCfg := bProb + ((104#64 + 7#64) &&& ~~~7#64)
       let bSt := bCfg + ((32#64 + 7#64) &&& ~~~7#64)
       let bCn2 := bSt + ((168#64 + 7#64) &&& ~~~7#64)
       let bCnh := bCn2 + ps.p * 8#64
       let bGfrob := bCnh + ps.p * 8#64
       let bR := bGfrob + effNg * 8#64
       let bW2n := bR + ps.n * 8#64
       let bBPrev := bW2n + 2#64 * ps.n * 8#64
       let bBTmp := bBPrev + ps.p * 8#64
       let bRTmp := bBTmp + ps.p * 8#64
       (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
           ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
         array64 stPtr [ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
           0#64, 0#64, 0#64, 0#64, bwenErrOk,
           workPtr + bBeta, workPtr + bTheta, workPtr + bScreen,
           workPtr + bCn2, workPtr + bCnh, workPtr + bGfrob,
           workPtr + bR, workPtr + bW2n, workPtr + bBPrev,
           workPtr + bBTmp, workPtr + bRTmp, 0#64] ⋆ R) m') →
      Q (true, ()) m' := by
    intro effNg m' hal heff hneedNe hneedLe hm'
    obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ := valid_dims_of_bwenVsolvWorkBytes_ne_zero hneedNe
    let n := ps.n.toNat; let p := ps.p.toNat
    let ng := if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat
    let oBeta := bwenOutHdrBytes
    let oTheta := oBeta + p * 8
    let oScreen := oTheta + n * 8
    let oProb := oScreen + bwenAlign8 p
    let oCfg := oProb + bwenAlign8 104
    let oSt := oCfg + bwenAlign8 32
    let oCn2 := oSt + bwenAlign8 168
    let oCnh := oCn2 + p * 8
    let oGfrob := oCnh + p * 8
    let oR := oGfrob + ng * 8
    let oW2n := oR + n * 8
    let oBPrev := oW2n + 2 * n * 8
    let oBTmp := oBPrev + p * 8
    let oRTmp := oBTmp + p * 8
    let st' : BwenVsolvStateStruct :=
      ⟨⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, 0#64, 0#64, 0#64, 0#64, bwenErrOk⟩,
       workPtr + BitVec.ofNat 64 oBeta, workPtr + BitVec.ofNat 64 oTheta,
       workPtr + BitVec.ofNat 64 oScreen, workPtr + BitVec.ofNat 64 oCn2,
       workPtr + BitVec.ofNat 64 oCnh, workPtr + BitVec.ofNat 64 oGfrob,
       workPtr + BitVec.ofNat 64 oR, workPtr + BitVec.ofNat 64 oW2n,
       workPtr + BitVec.ofNat 64 oBPrev, workPtr + BitVec.ofNat 64 oBTmp,
       workPtr + BitVec.ofNat 64 oRTmp, 0#64⟩
    have hPtrs := vsolv_init_ptrs_eq workPtr ps.n ps.p ps.nGroups effNg hpM heff
    have hLay : VsolvInitLayout workPtr ps st' :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine hQ true st' m' ?_ (fun _ _ _ _ _ _ _ => rfl)
      (fun _ => ⟨hal, hn1, hnM, hp1, hpM, hngP, hneedLe, hLay⟩)
    unfold BwenProbMem BwenProbStruct.toWords BwenVsolvStateMem BwenVsolvStateStruct.toWords
      BwenCertOutStruct.toWords
    dsimp only [st', List.cons_append, List.nil_append, oBeta, oTheta, oScreen, oProb, oCfg, oSt,
      oCn2, oCnh, oGfrob, oR, oW2n, oBPrev, oBTmp, oRTmp, n, p, ng]
    rw [← hPtrs.1, ← hPtrs.2.1, ← hPtrs.2.2.1, ← hPtrs.2.2.2.1, ← hPtrs.2.2.2.2.1,
      ← hPtrs.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.1,
      ← hPtrs.2.2.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.2.2.1, ← hPtrs.2.2.2.2.2.2.2.2.2.2]
    exact hm'
  clear hm
  sym =>
    fsteps
    · -- alignment check failed
      tactic => exact hRetFalse fun hal _ _ _ _ _ _ => (by assumption : _ ≠ 0#64) hal
    · -- alignment OK, branch `ps.nGroups == 0`
      ftactic =>
        refine head_wp_call (vs := (ps.n, ps.p, ps.nGroups, ())) rfl
          (hWorkBytes (ps.n, ps.p, ps.nGroups, ()) mem _ X ?_)
        dsimp only [bwenVsolvWorkBytesSpec]
        let needNat := bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat
        let needBv := BitVec.ofNat 64 needNat
        have hneedLt : needNat < 2 ^ 60 :=
          bwenVsolvWorkBytes_lt_2_60 ps.n.toNat ps.p.toNat ps.nGroups.toNat
        have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
        have h0ng : ps.nGroups.toNat = 0 := by
          rw [show ps.nGroups = 0#64 from by assumption]; rfl
        sym =>
          fsteps
          · tactic =>
              refine hRetFalse fun _ hn1 hnM hp1 hpM hngP _ => ?_
              have h0 : needBv = 0#64 := by assumption
              have h0n : needNat = 0 := by rw [← hneedToNat, h0]; rfl
              exact bwenVsolvWorkBytes_ne_zero_of_valid hn1 hnM hp1 hpM hngP h0n
          · tactic =>
              refine hRetFalse fun _ _ _ _ _ _ hle => ?_
              have hlt : wlen.toNat < needBv.toNat := by assumption
              rw [hneedToNat] at hlt; omega
          · tactic =>
              have hne : needBv ≠ 0#64 := by assumption
              have hneN : needNat ≠ 0 := fun h0 =>
                hne (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
              have hge : ¬(wlen.toNat < needBv.toNat) := by assumption
              rw [hneedToNat] at hge
              refine hFinish 1#64 _ (by assumption) (by simp [h0ng]) hneN (by omega) ?_
              dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
              framecalc
    · -- alignment OK, branch `ps.nGroups != 0`
      ftactic =>
        refine head_wp_call (vs := (ps.n, ps.p, ps.nGroups, ())) rfl
          (hWorkBytes (ps.n, ps.p, ps.nGroups, ()) mem _ X ?_)
        dsimp only [bwenVsolvWorkBytesSpec]
        let needNat := bwenVsolvWorkBytes ps.n.toNat ps.p.toNat ps.nGroups.toNat
        let needBv := BitVec.ofNat 64 needNat
        have hneedLt : needNat < 2 ^ 60 :=
          bwenVsolvWorkBytes_lt_2_60 ps.n.toNat ps.p.toNat ps.nGroups.toNat
        have hneedToNat : needBv.toNat = needNat := toNat_ofNat_lt64 (by omega)
        have hneNg : ps.nGroups.toNat ≠ 0 := by
          have hne : ps.nGroups ≠ 0#64 := by assumption
          exact fun h => hne (BitVec.eq_of_toNat_eq h)
        sym =>
          fsteps
          · tactic =>
              refine hRetFalse fun _ hn1 hnM hp1 hpM hngP _ => ?_
              have h0 : needBv = 0#64 := by assumption
              have h0n : needNat = 0 := by rw [← hneedToNat, h0]; rfl
              exact bwenVsolvWorkBytes_ne_zero_of_valid hn1 hnM hp1 hpM hngP h0n
          · tactic =>
              refine hRetFalse fun _ _ _ _ _ _ hle => ?_
              have hlt : wlen.toNat < needBv.toNat := by assumption
              rw [hneedToNat] at hlt; omega
          · tactic =>
              have hne : needBv ≠ 0#64 := by assumption
              have hneN : needNat ≠ 0 := fun h0 =>
                hne (BitVec.eq_of_toNat_eq (by rw [hneedToNat, h0]; rfl))
              have hge : ¬(wlen.toNat < needBv.toNat) := by assumption
              rw [hneedToNat] at hge
              refine hFinish ps.nGroups _ (by assumption)
                (by simp [beq_false_of_ne hneNg]) hneN (by omega) ?_
              dsimp only [ivNInfBits, ivPInfBits, bwenErrOk]
              framecalc

#assert_std3 bwen_vsolv_work_bytes_wp
#assert_std3 bwen_vsolv_init_state_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.SizingAndInit
