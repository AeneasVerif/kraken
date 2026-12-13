/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.CoreHelpers`: WP Proofs for `work_bytes`, `validate_prob`, `primal_upper`

Verifies the first 3 `bwen_l0_verified_solver.h` functions (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_work_bytes_wp`: exact match with `bwenL0VsolvWorkBytes`.
2. `bwen_l0_vsolv_validate_prob_wp`: certifies `ValidatedProb ps pb P ∧ L0ValidProb P lam0`.
3. `bwen_l0_vsolv_primal_upper_wp`: certifies `unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `bwen_l0_vsolv_work_bytes_wp` -/

private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_maxP : ((4096 : BitVec 64)).toNat = 4096 := rfl

private theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem l0_work_bytes_bv_eq {n p : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ l0VsolvMaxP) :
    let stride := (p + 7#64) &&& ~~~7#64
    ((64 : BitVec 64) + p * 8 + ((104 + 7) &&& ~~~7) + ((160 + 7) &&& ~~~7) +
      2 * n * 8 + p * 8 + n * 8 + n * 8 + stride + (p + 2) * stride) =
    BitVec.ofNat 64 (bwenL0VsolvWorkBytes n.toNat p.toNat) := by
  dsimp only
  have hp4096 : p.toNat ≤ 4096 := hpM
  have hap : ((p + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 p.toNat) :=
    bwenAlign8_bv_eq_ofNat p (by omega)
  have h104 : ((104 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h160 : ((160 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 160) := rfl
  rw [hap, h104, h160, bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    bwenOutHdrBytes, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  have hmod : bwenAlign8 p.toNat % 2 ^ 64 = bwenAlign8 p.toNat :=
    Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)
  rw [hmod]
  rfl

public theorem bwen_l0_vsolv_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_work_bytes_body xs m Q X := by
  rintro ⟨n, p, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_l0_vsolv_work_bytes_body
  dsimp only [bwenL0VsolvWorkBytesSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · tactic =>
        have hgt : p.toNat > l0VsolvMaxP := by
          have : (4096 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxP] at this; unfold l0VsolvMaxP; omega
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr hgt)))] at hQ; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ l0VsolvMaxP := by
          have hle : ¬((4096 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxP] at hle; unfold l0VsolvMaxP; omega
        have heq := l0_work_bytes_bv_eq hn1 hnM hp1 hpM
        dsimp only at heq
        have hgoal :
            ((64 : BitVec 64) + p * 8 + ((104 + 7) &&& ~~~7) + ((160 + 7) &&& ~~~7) +
              2 * n * 8 + p * 8 + n * 8 + n * 8 + ((p + 7) &&& ~~~7) +
              (p + 2) * ((p + 7) &&& ~~~7)) =
            BitVec.ofNat 64 (bwenL0VsolvWorkBytes n.toNat p.toNat) := heq
        rw [hgoal]; exact hQ

/-! ## 2. `bwen_l0_vsolv_validate_prob_wp` -/

private theorem loSat_zero_of_fcmpLe {loBit : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hle : fcmpLeaf .le .d loBit 0#64 = true) :
    loSat loOpt 0 := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_le_zero_iff hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

private theorem hiSat_zero_of_fcmpLe {hiBit : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hle : fcmpLeaf .le .d 0#64 hiBit = true) :
    hiSat hiOpt 0 := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]
    have hge := (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mp hle
    rw [f64ValRat_zero] at hge; exact hge
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

private theorem fcmpLe_zero_of_loSat {loBit : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hsat : loSat loOpt 0) :
    fcmpLeaf .le .d loBit 0#64 = true := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec] at hsat
    exact (fcmpLeaf_le_zero_iff hf).mpr hsat
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · rename_i hni
      rw [beq_iff_eq.mp hni]; decide
    · cases hdec

private theorem fcmpLe_zero_of_hiSat {hiBit : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hsat : hiSat hiOpt 0) :
    fcmpLeaf .le .d 0#64 hiBit = true := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mpr (by rw [f64ValRat_zero]; exact hsat)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · rename_i hpi
      rw [beq_iff_eq.mp hpi]; decide
    · cases hdec

public theorem bwen_l0_vsolv_validate_prob_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec) :
    ∀ xs m Q X, bwenL0VsolvValidateProbSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, lam0Ws, R, hm, hLens, hQ⟩
  unfold Func.wp bwen_l0_vsolv_validate_prob_body
  have hRetFalseOf : (probPtr ≠ 0#64 → lam0Ptr ≠ 0#64 →
      ¬ ∃ (P : UnifiedProb) (lam0 : RVec P.p),
        ValidatedProb ps pb P ∧ L0ValidProb P lam0 ∧
        ∀ j : Fin P.p,
          f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
          f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
      Q (false, ()) mem := fun hno =>
    hQ false (fun hp hl hex => absurd hex (hno hp hl)) (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, ())) rfl
        (hValidate (probPtr, ()) mem _ X ⟨fun hp0 => by
          sym => fsteps_nogrp; tactic => exact hRetFalseOf (fun hp _ _ => hp hp0), fun hpNe =>
          ⟨ps, pb, array64 lam0Ptr lam0Ws ⋆ R, sep_cast hm (by ac_rfl),
            fun hn hp => by
              have hL := hLens hn hp
              exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
                hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2⟩,
            fun ok hok => ?_⟩⟩)
      cases ok
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hRetFalseOf (fun _ _ ⟨P', _, hVal', _, _⟩ => by
              have := hok.mpr ⟨P', hVal'⟩; cases this)
      obtain ⟨P, hVal⟩ := hok.mp rfl
      have hPn : ps.n.toNat = P.n := hVal.1
      have hPp : ps.p.toNat = P.p := hVal.2.1
      have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
      have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
      have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
      have hL := hLens (by omega) (by omega)
      have hlamLen : lam0Ws.length = ps.p.toNat := hL.2.2.2.2.2.2.2.1
      have hloLen : pb.loWs.length = ps.p.toNat := hL.2.2.2.2.2.1
      have hhiLen : pb.hiWs.length = ps.p.toNat := hL.2.2.2.2.2.2.1
      have hCoordVal : ∀ j : Fin P.p,
          decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j) ∧
          decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j) := by
        intro j
        have hc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
        exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
      have hNg0Kind : P.ng = 0 → ∀ g : Fin P.effNg, P.gKind g = .bwen := by
        intro h0 g
        exact (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0).2.2 g |>.1
      have hmExp :
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            array64 lam0Ptr lam0Ws ⋆
            (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
             array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
             array64 ps.pRho pb.rhoWs ⋆
             (if ps.nGroups = 0#64 then emp
              else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                   array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                   array64 ps.pGroupW pb.gWws) ⋆ R)) mem := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
        exact sep_cast hm (by ac_rfl)
      clear hm
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hRetFalseOf (fun _ _ ⟨P', _, hVal', hL0', _⟩ => by
              have hne : ps.nGroups ≠ 0#64 := by assumption
              have h0 : ps.nGroups.toNat = 0 := hVal'.2.2.1.trans hL0'.1
              exact hne (BitVec.eq_of_toNat_eq h0))
        · tactic =>
            exact hRetFalseOf (fun _ _ ⟨P', _, hVal', hL0', _⟩ => by
              have hgt : (4096 : BitVec 64).toNat < ps.p.toNat := by assumption
              rw [bv64_toNat_maxP, hVal'.2.1] at hgt
              have := hL0'.2.2.1; unfold l0VsolvMaxP at this; omega)
        · tactic =>
            exact hRetFalseOf (fun _ hl _ => hl (by assumption))
        · ftactic =>
            have hng0 : P.ng = 0 := by
              have h0 : ps.nGroups = 0#64 := by assumption
              rw [← hPng, h0]; rfl
            have hpLeMax : P.p ≤ l0VsolvMaxP := by
              have hle : ¬((4096 : BitVec 64).toNat < ps.p.toNat) := by assumption
              rw [bv64_toNat_maxP] at hle; unfold l0VsolvMaxP; omega
            have hKind0 : ∀ g : Fin P.effNg, P.gKind g = .bwen := hNg0Kind hng0
            refine wp_loop_inv_same (ts := [i64])
              (fun (j, ()) => j.toNat ≤ P.p ∧
                ∀ k : Fin P.p, k.val < j.toNat →
                  loSat (P.lo k) 0 ∧ hiSat (P.hi k) 0 ∧
                  f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧
                  0 ≤ f64ValRat (lam0Ws.getD k.val 0#64))
              (fun (j, ()) => P.p - j.toNat)
              (fun Jt hJt => ?_) (fun Jt (j, ()) hinvT ihT => ?_)
            · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
            · rcases hinvT with ⟨hjLe, hok⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hjLt : j.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpLeMax; omega)
                    rw [hj1]; omega
                · tactic =>
                    have hjLt : j.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hpLeMax; omega)
                    refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                    rw [hj1] at hk
                    by_cases hkj : k.val = j.toNat
                    · have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD k.val 0#64 :=
                        getElem_eq_getD pb.loWs 0#64 (by omega) hkj.symm
                      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD k.val 0#64 :=
                        getElem_eq_getD pb.hiWs 0#64 (by omega) hkj.symm
                      have hlamE : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD k.val 0#64 :=
                        getElem_eq_getD lam0Ws 0#64 (by omega) hkj.symm
                      have hlamFin : f64IsFinite (lam0Ws.getD k.val 0#64) = true := by
                        rw [← hlamE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hlamNN : 0 ≤ f64ValRat (lam0Ws.getD k.val 0#64) := by
                        have hge : fcmpLeaf .ge .d (lam0Ws[j.toNat]'(by omega)) 0#64 = true := by
                          assumption
                        rw [hlamE] at hge
                        exact (fcmpLeaf_ge_zero_iff hlamFin).mp hge
                      have hloS : loSat (P.lo k) 0 := by
                        have hle : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true := by
                          assumption
                        rw [hloE] at hle
                        exact loSat_zero_of_fcmpLe (hCoordVal k).1 hle
                      have hhiS : hiSat (P.hi k) 0 := by
                        have hle : fcmpLeaf .le .d 0#64 (pb.hiWs[j.toNat]'(by omega)) = true := by
                          assumption
                        rw [hhiE] at hle
                        exact hiSat_zero_of_fcmpLe (hCoordVal k).2 hle
                      exact ⟨hloS, hhiS, hlamFin, hlamNN⟩
                    · exact hok k (by omega)
                · tactic =>
                    exact hRetFalseOf (fun _ _ ⟨P', lam0', hVal', hL0', hlam'⟩ => by
                      have hjLt : j.toNat < P'.p := by rw [← hVal'.2.1]; omega
                      have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                      have hlamE : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
                        getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                      have hc' := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                      have hl0j := hL0'.2.2.2 ⟨j.toNat, hjLt⟩
                      have hlj := hlam' ⟨j.toNat, hjLt⟩
                      have hge := (fcmpLeaf_ge_zero_iff hlj.1).mpr (by rw [hlj.2]; exact hl0j.2.2)
                      rw [← hlamE] at hge
                      have hgeF : fcmpLeaf .ge .d (lam0Ws[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      rw [hge] at hgeF; cases hgeF)
                · tactic =>
                    exact hRetFalseOf (fun _ _ ⟨P', lam0', hVal', _, hlam'⟩ => by
                      have hjLt : j.toNat < P'.p := by rw [← hVal'.2.1]; omega
                      have hlamE : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
                        getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                      have hfin := (f64IsFinite_iff_expMask _).mp (hlam' ⟨j.toNat, hjLt⟩).1
                      rw [← hlamE] at hfin
                      exact hfin (by assumption))
                · tactic =>
                    exact hRetFalseOf (fun _ _ ⟨P', lam0', hVal', hL0', _⟩ => by
                      have hjLt : j.toNat < P'.p := by rw [← hVal'.2.1]; omega
                      have hhiE : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                      have hc' := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                      have hle := fcmpLe_zero_of_hiSat hc'.2.2.2.2.2.2.2
                        (hL0'.2.2.2 ⟨j.toNat, hjLt⟩).2.1
                      rw [← hhiE] at hle
                      have hleF : fcmpLeaf .le .d 0#64 (pb.hiWs[j.toNat]'(by omega)) = false :=
                        by assumption
                      rw [hle] at hleF; cases hleF)
                · tactic =>
                    exact hRetFalseOf (fun _ _ ⟨P', lam0', hVal', hL0', _⟩ => by
                      have hjLt : j.toNat < P'.p := by rw [← hVal'.2.1]; omega
                      have hloE : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                        getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                      have hc' := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hjLt⟩
                      have hle := fcmpLe_zero_of_loSat hc'.2.2.2.2.2.2.1
                        (hL0'.2.2.2 ⟨j.toNat, hjLt⟩).1
                      rw [← hloE] at hle
                      have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      rw [hle] at hleF; cases hleF)
                · tactic =>
                    let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
                    refine hQ true (fun _ _ _ => rfl)
                      (fun _ => ⟨P, lam0, hVal, ⟨hng0, hKind0, hpLeMax, fun k => ?_⟩,
                        fun k => ?_⟩)
                    · have hk := hok k (by omega)
                      exact ⟨hk.1, hk.2.1, hk.2.2.2⟩
                    · have hk := hok k (by omega)
                      exact ⟨hk.2.2.1, rfl⟩

/-! ## 3. `bwen_l0_vsolv_primal_upper_wp` -/

public theorem bwen_l0_vsolv_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec) :
    ∀ xs m Q X, bwenL0VsolvPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, w2nWs, out0, R, hm, hVal, hL0Val,
      hlamLen, hbetaLen, hw2nLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_vsolv_primal_upper_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hlamLenPs : lam0Ws.length = ps.p.toNat := by omega
  have hbetaLenPs : betaWs.length = ps.p.toNat := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
        (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) mem _ X
          ⟨ps, pb, P, betaWs, w2nWs, out0, array64 lam0Ptr lam0Ws ⋆ R,
            sep_cast hm (by ac_rfl), hVal, hbetaLen, hw2nLen,
            fun ok w2nWs' out1 m1 hw2nL1 hm1 hok1 => ?_⟩)
      cases ok
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hQ false w2nWs' out1 m1 hw2nL1 (sep_cast hm1 (by ac_rfl)) (fun h => nomatch h)
      obtain ⟨hP1F, hBetaFin, hBox, sβ, _, hUniObj⟩ := hok1 rfl
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      have hm1Exp :
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
            array64 outPtr [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi,
              out1.tmp_lo, out1.tmp_hi, out1.certified, out1.screenedCount, out1.errCode] ⋆
            (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
             array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
             array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
             (if ps.nGroups = 0#64 then emp
              else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                   array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                   array64 ps.pGroupW pb.gWws) ⋆
             array64 work2nPtr w2nWs' ⋆ R)) m1 := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
          BwenCertOutMem BwenCertOutStruct.toWords at hm1
        exact sep_cast hm1 (by ac_rfl)
      clear hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_same (ts := [f64, i64])
            (fun (l0Hi, j, ()) => j.toNat ≤ P.p ∧
              (f64IsFinite l0Hi = true →
                rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
                  f64ValRat l0Hi))
            (fun (_, j, ()) => P.p - j.toNat)
            (fun Jt hJt => ?_) (fun Jt (l0Hi, j, ()) hinvT ihT => ?_)
          · sym =>
              fsteps
              tactic =>
                refine ⟨Nat.zero_le _, fun _ => ?_⟩
                have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                rw [hz0]
                unfold rangeSum
                rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by simp), finSum_zero]
                exact Rat.le_refl
          · rcases hinvT with ⟨hjLe, hSum⟩
            sym =>
              fsteps_nogrp
              · -- `j < p`: step into `if (beta[j] != 0.0)` join block `J`
                fstep
                ftactic =>
                  have hjLt : j.toNat < P.p := by omega
                  have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hPpMax; omega)
                  have hJstep : ∀ l0Next : BitVec 64,
                      (f64IsFinite l0Next = true →
                        rangeSum 0 (j.toNat + 1)
                          (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
                        f64ValRat l0Next) →
                      J (l0Next, ()) m1 := by
                    intro l0Next hNext
                    apply hJ (l0Next, ()) m1
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; omega
                      · tactic => exact ⟨by rw [hj1]; omega, by rw [hj1]; exact hNext⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `beta[j] != 0.0`
                      fcall hAddHi; rename_i l0New hAdd
                      fsteps_nogrp
                      tactic =>
                        intro hNewF
                        obtain ⟨hOldF, _, hLe⟩ := hAdd hNewF
                        have hprev := hSum hOldF
                        have hlamE : lam0Ws[j.toNat]'(by omega) = lam0Ws.getD j.toNat 0#64 :=
                          getElem_eq_getD lam0Ws 0#64 (by omega) rfl
                        have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) =
                            lam0 ⟨j.toNat, hjLt⟩ := by
                          rw [hlamE]; exact (hlamVal ⟨j.toNat, hjLt⟩).2
                        rw [rangeSum_step (Nat.zero_le _) hjLt]
                        have hnn := (hL0Val.2.2.2 ⟨j.toNat, hjLt⟩).2.2
                        by_cases hb0 : β ⟨j.toNat, hjLt⟩ = 0 <;> simp [hb0] <;> grind
                    · -- `beta[j] == 0.0`
                      tactic =>
                        intro hOldF
                        have hprev := hSum hOldF
                        have hbetaE : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                          getElem_eq_getD betaWs 0#64 (by omega) rfl
                        have hbf : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := by
                          rw [hbetaE]; exact hBetaFin ⟨j.toNat, hjLt⟩
                        have hne0 : fcmpLeaf .ne .d (betaWs[j.toNat]'(by omega)) 0#64 = false := by
                          assumption
                        have hb0 : β ⟨j.toNat, hjLt⟩ = 0 := by
                          dsimp only [β]; rw [← hbetaE]
                          by_cases hnz : f64ValRat (betaWs[j.toNat]'(by omega)) = 0
                          · exact hnz
                          · exfalso
                            have := (fcmpLeaf_ne_zero_iff hbf).mpr hnz
                            rw [this] at hne0; cases hne0
                        rw [rangeSum_step (Nat.zero_le _) hjLt]
                        simp [hb0]; grind
              · -- Exit loop (`j = p`)
                fcall hAddHi; rename_i pHiNew hPAdd
                fsteps_nogrp
                · -- finite `p_hi` -> certified!
                  tactic =>
                    have hpHiF : f64IsFinite pHiNew = true :=
                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                    obtain ⟨_, hl0F, hAddLe⟩ := hPAdd hpHiF
                    have hl0Bound := hSum hl0F
                    have hjEq : j.toNat = P.p := by omega
                    rw [hjEq] at hl0Bound
                    have hFull : finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) =
                        rangeSum 0 P.p (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) := by
                      unfold rangeSum
                      exact finSum_congr fun k => by
                        have hk : 0 ≤ k.val ∧ k.val < P.p := ⟨Nat.zero_le _, k.isLt⟩
                        simp [hk]
                    have hObjEq := unifiedL0_obj_of_unifiedObj hL0Val β sβ
                    let outOk : BwenCertOutStruct := { out1 with P_hi := pHiNew }
                    refine hQ true w2nWs' outOk _ hw2nL1 ?_ (fun _ =>
                      ⟨hpHiF, hBetaFin, hBox, by grind⟩)
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords
                      BwenCertOutMem BwenCertOutStruct.toWords
                    dsimp only [outOk]
                    framecalc
                · -- non-finite `p_hi` -> fail closed
                  tactic =>
                    let outErr : BwenCertOutStruct :=
                      { out1 with P_hi := ivPInfBits, errCode := bwenErrPrimalNonfin }
                    refine hQ false w2nWs' outErr _ hw2nL1 ?_ (fun h => nomatch h)
                    unfold ProbMem BwenProbMem BwenProbStruct.toWords
                      BwenCertOutMem BwenCertOutStruct.toWords
                    dsimp only [outErr, ivPInfBits, bwenErrPrimalNonfin]
                    framecalc

#assert_std3 bwen_l0_vsolv_work_bytes_wp
#assert_std3 bwen_l0_vsolv_validate_prob_wp
#assert_std3 bwen_l0_vsolv_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers
