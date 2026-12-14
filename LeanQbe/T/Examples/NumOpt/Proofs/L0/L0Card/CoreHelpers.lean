/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.CoreHelpers`: WP Proofs for `work_bytes`, `validate_prob`, `primal_upper`

Verifies the first 3 `bwen_l0_card_solver.h` functions (`<= std3`, zero `sorry`):
1. `bwen_l0_card_work_bytes_wp`: exact match with `bwenL0CardWorkBytes`.
2. `bwen_l0_card_validate_prob_wp`: certifies `ValidatedProb ps pb P ∧ L0CardValidProb P lam0`.
3. `bwen_l0_card_primal_upper_wp`: certifies `unifiedL0Obj P lam0 β ≤ f64ValRat out'.P_hi`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CoreHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. `bwen_l0_card_work_bytes_wp` -/

private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_maxP : ((16384 : BitVec 64)).toNat = 16384 := rfl
private theorem bv64_toNat_maxM : ((64 : BitVec 64)).toNat = 64 := rfl

private theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)]

private theorem bv64_and8_toNat (flags : BitVec 64) :
    (flags &&& 8#64).toNat = flags.toNat &&& 8 := by
  simp [BitVec.toNat_and]

private theorem l0_card_work_bytes_bv_eq {n p slots flags : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ l0CardMaxP)
    (hs1 : 1 ≤ slots.toNat)
    (hsM : ((flags.toNat &&& 8) = 0 ∧ slots.toNat ≤ l0CardMaxM) ∨
           ((flags.toNat &&& 8) ≠ 0 ∧ slots.toNat ≤ p.toNat)) :
    ((64 : BitVec 64) + slots * 8 + slots * p * 8 +
      ((104 + 7) &&& ~~~7) + ((192 + 7) &&& ~~~7) +
      2 * n * 8 + p * 8 + n * 8 + n * 8 + p * 8 + p * 8 +
      ((p + 7) &&& ~~~7) + (p + 2) * ((p + 7) &&& ~~~7)) =
    BitVec.ofNat 64 (bwenL0CardWorkBytes n.toNat p.toNat slots.toNat flags.toNat) := by
  have hp16384 : p.toNat ≤ 16384 := hpM
  have hap : ((p + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 p.toNat) :=
    bwenAlign8_bv_eq_ofNat p (by omega)
  have h104 : ((104 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h192 : ((192 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 192) := rfl
  rw [hap, h104, h192, bwenL0CardWorkBytes_eq_of_valid hn1 hnM hp1 hpM hs1 hsM]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    bwenOutHdrBytes, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  have hmod : bwenAlign8 p.toNat % 2 ^ 64 = bwenAlign8 p.toNat :=
    Nat.mod_eq_of_lt (by unfold bwenAlign8; omega)
  rw [hmod]
  rfl

public theorem bwen_l0_card_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_work_bytes_body xs m Q X := by
  rintro ⟨n, p, slots, flags, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_l0_card_work_bytes_body
  dsimp only [bwenL0CardWorkBytesSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenL0CardWorkBytes_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        have h0 : slots.toNat = 0 := by rw [show slots = 0#64 from by assumption]; rfl
        rw [bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl h0)))] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · tactic =>
        have hgt : p.toNat > l0CardMaxP := by
          have : (16384 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxP] at this; unfold l0CardMaxP; omega
        rw [bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgt)))))]
          at hQ
        exact hQ
    · tactic =>
        have hf0 : (flags.toNat &&& 8) = 0 := by
          rw [← bv64_and8_toNat, show flags &&& 8#64 = 0#64 from by assumption]; rfl
        have hgt : slots.toNat > l0CardMaxM := by
          have : (64 : BitVec 64).toNat < slots.toNat := by assumption
          rw [bv64_toNat_maxM] at this; unfold l0CardMaxM; omega
        rw [bwenL0CardWorkBytes_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf0, hgt⟩))))))] at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hs1 : 1 ≤ slots.toNat := by
          have hne : slots ≠ 0#64 := by assumption
          have : slots.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ l0CardMaxP := by
          have hle : ¬((16384 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxP] at hle; unfold l0CardMaxP; omega
        have hf0 : (flags.toNat &&& 8) = 0 := by
          rw [← bv64_and8_toNat, show flags &&& 8#64 = 0#64 from by assumption]; rfl
        have hsM : slots.toNat ≤ l0CardMaxM := by
          have hle : ¬((64 : BitVec 64).toNat < slots.toNat) := by assumption
          rw [bv64_toNat_maxM] at hle; unfold l0CardMaxM; omega
        have heq := l0_card_work_bytes_bv_eq hn1 hnM hp1 hpM hs1 (Or.inl ⟨hf0, hsM⟩)
        rw [heq]; exact hQ
    · tactic =>
        have hf1 : (flags.toNat &&& 8) ≠ 0 := by
          have hne : (flags &&& 8#64) ≠ 0#64 := by assumption
          rw [← bv64_and8_toNat]
          exact fun h => hne (BitVec.eq_of_toNat_eq h)
        have hgt : slots.toNat > p.toNat := by assumption
        rw [bwenL0CardWorkBytes_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf1, hgt⟩))))))] at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hs1 : 1 ≤ slots.toNat := by
          have hne : slots ≠ 0#64 := by assumption
          have : slots.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ l0CardMaxP := by
          have hle : ¬((16384 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxP] at hle; unfold l0CardMaxP; omega
        have hf1 : (flags.toNat &&& 8) ≠ 0 := by
          have hne : (flags &&& 8#64) ≠ 0#64 := by assumption
          rw [← bv64_and8_toNat]
          exact fun h => hne (BitVec.eq_of_toNat_eq h)
        have hsM : slots.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < slots.toNat) := by assumption
          omega
        have heq := l0_card_work_bytes_bv_eq hn1 hnM hp1 hpM hs1 (Or.inr ⟨hf1, hsM⟩)
        rw [heq]; exact hQ

/-! ## 2. `bwen_l0_card_validate_prob_wp` -/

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

public theorem bwen_l0_card_validate_prob_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec) :
    ∀ xs m Q X, bwenL0CardValidateProbSpec xs m Q X →
      Func.wp Γ bwen_l0_card_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, lam0Ws, R, hm, hLens, hQ⟩
  unfold Func.wp bwen_l0_card_validate_prob_body
  have hRetFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, ())) rfl
        (hValidate (probPtr, ()) mem _ X ⟨fun _ => by
          sym => fsteps_nogrp; tactic => exact hRetFalse, fun _ =>
          ⟨ps, pb, array64 lam0Ptr lam0Ws ⋆ R, sep_cast hm (by ac_rfl),
            fun hn hp => by
              have hL := hLens hn hp
              exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
                hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2⟩,
            fun ok hok => ?_⟩⟩)
      cases ok
      · sym => fsteps_nogrp; tactic => exact hRetFalse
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
        · tactic => exact hRetFalse
        · tactic => exact hRetFalse
        · tactic => exact hRetFalse
        · ftactic =>
            have hng0 : P.ng = 0 := by
              have h0 : ps.nGroups = 0#64 := by assumption
              rw [← hPng, h0]; rfl
            have hpLeMax : P.p ≤ l0CardMaxP := by
              have hle : ¬((16384 : BitVec 64).toNat < ps.p.toNat) := by assumption
              rw [bv64_toNat_maxP] at hle; unfold l0CardMaxP; omega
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
                    have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpLeMax; omega)
                    rw [hj1]; omega
                · tactic =>
                    have hjLt : j.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpLeMax; omega)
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
                · tactic => exact hRetFalse
                · tactic => exact hRetFalse
                · tactic => exact hRetFalse
                · tactic => exact hRetFalse
                · tactic =>
                    let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
                    refine hQ true (fun _ => ⟨P, lam0, hVal, ⟨hng0, hKind0, hpLeMax, fun k => ?_⟩,
                      fun k => ?_⟩)
                    · have hk := hok k (by omega)
                      exact ⟨hk.1, hk.2.1, hk.2.2.2⟩
                    · have hk := hok k (by omega)
                      exact ⟨hk.2.2.1, rfl⟩

/-! ## 3. `bwen_l0_card_primal_upper_wp` (K-Sparse Column-Major Interval Soundness) -/

private theorem loSat_of_fcmpLe {loBit b : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hbF : f64IsFinite b = true)
    (hle : fcmpLeaf .le .d loBit b = true) : loSat loOpt (f64ValRat b) := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite loBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

private theorem hiSat_of_fcmpLe {hiBit b : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hbF : f64IsFinite b = true)
    (hle : fcmpLeaf .le .d b hiBit = true) : hiSat hiOpt (f64ValRat b) := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · cases hdec; trivial
    · cases hdec

private theorem pu_col_split {pX : BitVec 64} {xWs : List (BitVec 64)} {n p : Nat}
    {jBV nBV : BitVec 64} (hlen : xWs.length = n * p) (hj : jBV.toNat < p)
    (hnEq : nBV.toNat = n) (hn : n ≤ bwenMaxDim) (hp : p ≤ l0CardMaxP) :
    array64 pX xWs =
      (array64 (pX + jBV * nBV * 8#64) ((xWs.drop (jBV.toNat * n)).take n) ⋆
        (array64 pX (xWs.take (jBV.toNat * n)) ⋆
          array64 (pX + jBV * nBV * 8#64 + BitVec.ofNat 64 (8 * n))
            ((xWs.drop (jBV.toNat * n)).drop n))) := by
  have hjn_le : jBV.toNat * n ≤ xWs.length := by
    rw [hlen, Nat.mul_comm]; exact Nat.mul_le_mul_left n (Nat.le_of_lt hj)
  have hjn_n_le : jBV.toNat * n + n ≤ xWs.length := by
    rw [hlen, show jBV.toNat * n + n = (jBV.toNat + 1) * n from (Nat.succ_mul _ _).symm,
      Nat.mul_comm n p]
    exact Nat.mul_le_mul_right n hj
  have haddr : pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)) = pX + jBV * nBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold bwenMaxDim at hn; unfold l0CardMaxP at hp
    have hjn_lt : jBV.toNat * n < 2 ^ 35 := by
      have : jBV.toNat * n ≤ 16384 * 1048576 := Nat.mul_le_mul (by omega) hn; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at pX xWs (jBV.toNat * n) hjn_le,
    array64_split_at (pX + BitVec.ofNat 64 (8 * (jBV.toNat * n)))
      (xWs.drop (jBV.toNat * n)) n (by simp; omega), haddr]
  sep_perm

private theorem pu_col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n = (j + 1) * n := (Nat.succ_mul j n).symm
  have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n hj
  rw [Nat.mul_comm n p]; omega

private theorem pu_abs_sq_le {lo hi exact : Rat} (hlo : lo ≤ exact) (hhi : exact ≤ hi) :
    ratSq exact ≤ ratSq (if lo.abs > hi.abs then lo.abs else hi.abs) := by
  have hab : exact.abs ≤ if lo.abs > hi.abs then lo.abs else hi.abs := by
    have h1 := rat_le_abs lo; have h2 := rat_neg_le_abs lo
    have h3 := rat_le_abs hi; have h4 := rat_neg_le_abs hi
    rw [rat_abs_eq exact]
    split <;> split <;> grind
  have hmNN : 0 ≤ if lo.abs > hi.abs then lo.abs else hi.abs := by
    split; exact rat_abs_nonneg lo; exact rat_abs_nonneg hi
  have hmEq : (if lo.abs > hi.abs then lo.abs else hi.abs).abs =
      if lo.abs > hi.abs then lo.abs else hi.abs := by
    rw [rat_abs_eq, ite_eq_left hmNN]
  exact rat_sq_le_sq_of_abs_le (by rw [hmEq]; exact hab)

private theorem pu_pen_coord_le {lp ln rho bj l1 q : Rat}
    (_hlp : 0 ≤ lp) (_hln : 0 ≤ ln) (_hrho : 0 ≤ rho)
    (hl1 : (0 < bj → lp * bj ≤ l1) ∧ (¬(0 < bj) → ln * (-bj) ≤ l1))
    (hq : (rho / 2) * ratSq bj ≤ q) :
    lp * ratPosPart bj + ln * ratNegPart bj + (rho / 2) * ratSq bj ≤ l1 + q := by
  unfold ratPosPart ratNegPart
  by_cases hpos : 0 < bj
  · have hge : 0 ≤ bj := by grind
    have hnot : ¬(bj ≤ 0) := by grind
    simp only [hge, hnot, ↓reduceIte]
    have := hl1.1 hpos; grind
  · have hle : bj ≤ 0 := by grind
    by_cases hz : bj = 0
    · subst hz; simp only [Rat.le_refl, ↓reduceIte]
      have := hl1.2 hpos; grind
    · have hnot : ¬(0 ≤ bj) := by grind
      simp only [hnot, hle, ↓reduceIte]
      have := hl1.2 hpos; grind

private theorem pu_list_set_getD {α : Type} (l : List α) (d : α) (i j : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD j d = if j = i then v else l.getD j d := by
  by_cases hji : j = i
  · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [hji, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]

private def outWithPrimalErr (o : BwenCertOutStruct) (code : BitVec 64) : BwenCertOutStruct :=
  { o with P_hi := ivPInfBits, errCode := code }

private def CardPuMem (probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs rLoWs rHiWs : List (BitVec 64))
    (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
    array64 work2nPtr rLoWs ⋆ array64 (work2nPtr + ps.n * 8#64) rHiWs ⋆
    array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi, out.tmp_lo, out.tmp_hi,
      out.certified, out.screenedCount, out.errCode] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)

private theorem cardPuMem_rejoin {probPtr lam0Ptr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)}
    {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rLoWs.length = ps.n.toNat) (hnLt : ps.n.toNat ≤ bwenMaxDim)
    (hm : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out R m) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rLoWs ++ rHiWs) ⋆ BwenCertOutMem outPtr out ⋆ R) m := by
  have haddr : work2nPtr + BitVec.ofNat 64 (8 * rLoWs.length) = work2nPtr + ps.n * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hnLt
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrL]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold CardPuMem at hm
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_append, haddr]
  exact sep_cast hm (by sep_perm)

private c0_subexpr! cardPuMainSub from bwen_l0_card_primal_upper_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! cardPuColSub from cardPuMainSub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! cardPuPenSub from cardPuColSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! cardPuFitSub from cardPuMainSub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private theorem card_pu_fit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr : BitVec 64}
    {penHi l0Hi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs rLoWs rHiWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hrLoL : rLoWs.length = P.n) (hrHiL : rHiWs.length = P.n)
    (hResEnc : ∀ i : Fin P.n,
      f64IsFinite (rLoWs.getD i.val 0#64) = true ∧ f64IsFinite (rHiWs.getD i.val 0#64) = true ∧
      f64ValRat (rLoWs.getD i.val 0#64) ≤ P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i ∧
      P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i ≤ f64ValRat (rHiWs.getD i.val 0#64))
    (hPenF : f64IsFinite penHi = true) (hl0F : f64IsFinite l0Hi = true)
    (hPenGe : finSum (fun k : Fin P.p => P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤
      f64ValRat penHi)
    (hl0Ge : finSum (fun k : Fin P.p =>
      if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hm0 : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
      out0 R m0)
    (hQ : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true → f64IsFinite out'.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) ≤ f64ValRat out'.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (cardPuFitSub work2nPtr outPtr nBV rHiPtr penHi l0Hi) m0 := by
  subst hnBV hrHiDef
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hRetFalse : ∀ (outE : BwenCertOutStruct) (mE : Mem 64),
      CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoWs rHiWs
        outE R mE → Q (false, ()) mE := fun outE mE hmE =>
    hQ false (rLoWs ++ rHiWs) outE mE (by simp [hrLoL, hrHiL]; omega)
      (cardPuMem_rejoin (by omega) (by omega) hmE) (fun h => nomatch h)
  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  have hhalfV : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  unfold CardPuMem at hm0
  unfold cardPuFitSub
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (i, fitHi, ()) => i.toNat ≤ P.n ∧ f64IsFinite fitHi = true ∧
      rangeSum 0 i.toNat (fun k : Fin P.n => ratSq (P.res β k)) ≤ f64ValRat fitHi)
    (fun (i, _, ()) => P.n - i.toNat)
    (fun Jt hJt => by
      sym => fsteps; tactic =>
        refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_⟩
        rw [hz0]; unfold rangeSum
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
        exact Rat.le_refl)
    (fun Jt (i, fitHi, ()) ⟨hiLe, hfitF, hfitGe⟩ ihT => ?_)
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hiLt : i.toNat < P.n := by omega
        have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
        let iF : Fin P.n := ⟨i.toNat, hiLt⟩
        have hrloE := getElem_eq_getD rLoWs 0#64 (show i.toNat < rLoWs.length by omega) rfl
        have hrhiE := getElem_eq_getD rHiWs 0#64 (show i.toNat < rHiWs.length by omega) rfl
        obtain ⟨hloF, hhiF, hloLe, hhiGe⟩ := hResEnc iF
        have hJra : ∀ ra : BitVec 64,
            (f64IsFinite ra = true ∧ ratSq (P.res β iF) ≤ ratSq (f64ValRat ra)) →
            J (ra, ()) m0 := fun ra ⟨hraF, hraSq⟩ =>
          hJ (ra, ()) m0 (by
            sym =>
              fcall hMulHi; rename_i sqW hSq
              fcall hAddHi; rename_i fitN hAdd
              fsteps_nogrp
              · tactic => rw [hi1]; omega
              · tactic =>
                  have hfitNF : f64IsFinite fitN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  obtain ⟨_, hsqF, hAddLe⟩ := hAdd hfitNF
                  obtain ⟨_, _, hSqLe⟩ := hSq hsqF
                  refine ⟨by rw [hi1]; omega, hfitNF, ?_⟩
                  rw [hi1, rangeSum_step (Nat.zero_le _) hiLt]
                  change _ ≤ f64ValRat fitN
                  have : ratSq (f64ValRat ra) = f64ValRat ra * f64ValRat ra := rfl
                  grind
              · tactic =>
                  refine hRetFalse (outWithPrimalErr out0 bwenErrPrimalNonfin) _ ?_
                  unfold CardPuMem outWithPrimalErr; dsimp only [ivPInfBits, bwenErrPrimalNonfin]
                  framecalc)
        clear hJ
        have halF : f64IsFinite (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            true := by
          change f64IsFinite (rLoWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = true
          rw [f64IsFinite_fabs, hrloE]; exact hloF
        have hahF : f64IsFinite (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            true := by
          change f64IsFinite (rHiWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = true
          rw [f64IsFinite_fabs, hrhiE]; exact hhiF
        have halV : f64ValRat (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            (f64ValRat (rLoWs.getD i.toNat 0#64)).abs := by
          change f64ValRat (rLoWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = _
          rw [f64ValRat_fabs, hrloE]
        have hahV : f64ValRat (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
            (f64ValRat (rHiWs.getD i.toNat 0#64)).abs := by
          change f64ValRat (rHiWs[i.toNat]'(by omega) &&& 0x7FFFFFFFFFFFFFFF#64) = _
          rw [f64ValRat_fabs, hrhiE]
        sym =>
          fsteps_nogrp
          · tactic =>
              have hgt :
                  f64ValRat (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) <
                  f64ValRat (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) :=
                (fcmpLeaf_eq_rat_gt halF hahF).mp (by assumption)
              have hsq := pu_abs_sq_le hloLe hhiGe
              dsimp only [iF] at hsq; rw [halV, hahV] at hgt
              simp only [gt_iff_lt, hgt, ↓reduceIte] at hsq
              exact ⟨halF, by
                change ratSq (P.res β iF) ≤ ratSq (f64ValRat
                  (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)))
                rw [halV]; exact hsq⟩
          · tactic =>
              have hng : ¬(f64ValRat (rHiWs[i.toNat]'(by omega) &&&
                  (9223372036854775807 : BitVec 64)) <
                  f64ValRat (rLoWs[i.toNat]'(by omega) &&&
                    (9223372036854775807 : BitVec 64))) := fun h => by
                have h1 := (fcmpLeaf_eq_rat_gt halF hahF).mpr h
                have h2 : fcmpLeaf .gt .d
                    (rLoWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64))
                    (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)) =
                    false := by assumption
                rw [h1] at h2; cases h2
              have hsq := pu_abs_sq_le hloLe hhiGe
              dsimp only [iF] at hsq; rw [halV, hahV] at hng
              simp only [gt_iff_lt, hng, ↓reduceIte] at hsq
              exact ⟨hahF, by
                change ratSq (P.res β iF) ≤ ratSq (f64ValRat
                  (rHiWs[i.toNat]'(by omega) &&& (9223372036854775807 : BitVec 64)))
                rw [hahV]; exact hsq⟩
    · fcall hMulHi; rename_i halfFit hHalf
      fstep
      ftactic =>
        have hiEq : i.toNat = P.n := by omega
        rw [hiEq] at hfitGe
        have hNormLe : normSq (P.res β) ≤ f64ValRat fitHi := by
          have hfull : rangeSum 0 P.n (fun k : Fin P.n => ratSq (P.res β k)) =
              normSq (P.res β) := by
            unfold rangeSum normSq; exact finSum_congr fun k => by simp [k.isLt]
          rwa [hfull] at hfitGe
        have hJbwen : ∀ bwenHi : BitVec 64,
            (f64IsFinite bwenHi = true →
              (1 / 2) * normSq (P.res β) +
                finSum (fun k : Fin P.p => P.penCoord k (β k)) ≤ f64ValRat bwenHi) →
            J (bwenHi, ()) m0 := fun bwenHi hbwen =>
          hJ (bwenHi, ()) m0 (by
            sym =>
              fstep
              ftactic =>
                have hJphi : ∀ pHi : BitVec 64,
                    (f64IsFinite pHi = true → unifiedL0Obj P lam0 β ≤ f64ValRat pHi) →
                    J (pHi, ()) m0 := fun pHi hpHi =>
                  hJ (pHi, ()) m0 (by
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hpF : f64IsFinite pHi = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          refine hQ true (rLoWs ++ rHiWs) { out0 with P_hi := pHi } _
                            (by simp [hrLoL, hrHiL]; omega)
                            (cardPuMem_rejoin (by omega) (by omega) ?_)
                            (fun _ => ⟨hpF, hBetaFin, hBox, hpHi hpF⟩)
                          unfold CardPuMem; framecalc
                      · tactic =>
                          refine hRetFalse (outWithPrimalErr out0 bwenErrPrimalNonfin) _ ?_
                          unfold CardPuMem outWithPrimalErr
                          dsimp only [ivPInfBits, bwenErrPrimalNonfin]; framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fcall hAddHi; rename_i pHiN hPAdd
                    fsteps_nogrp
                    tactic =>
                      intro hNF
                      obtain ⟨hbF, _, hLe⟩ := hPAdd hNF
                      have h1 := hbwen hbF
                      unfold unifiedL0Obj; rw [finSum_add]; grind
                  · tactic =>
                      have hl0Z : f64ValRat l0Hi = 0 := by
                        by_cases h0 : f64ValRat l0Hi = 0
                        · exact h0
                        · exfalso
                          have h1 := (fcmpLeaf_ne_zero_iff hl0F).mpr h0
                          have h2 : fcmpLeaf .ne .d l0Hi 0#64 = false := by assumption
                          rw [h1] at h2; cases h2
                      intro hbF
                      have h1 := hbwen hbF
                      unfold unifiedL0Obj; rw [finSum_add]; grind)
        clear hJ
        sym =>
          fsteps_nogrp
          · fcall hAddHi; rename_i bwenN hBAdd
            fsteps_nogrp
            tactic =>
              intro hbF
              obtain ⟨hhF, _, hAddLe⟩ := hBAdd hbF
              obtain ⟨_, _, hHalfLe⟩ := hHalf hhF
              rw [hhalfV] at hHalfLe; grind
          · tactic =>
              have hpenZ : f64ValRat penHi = 0 := by
                by_cases h0 : f64ValRat penHi = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hPenF).mpr h0
                  have h2 : fcmpLeaf .ne .d penHi 0#64 = false := by assumption
                  rw [h1] at h2; cases h2
              intro hhF
              obtain ⟨_, _, hHalfLe⟩ := hHalf hhF
              rw [hhalfV] at hHalfLe; grind

private theorem card_pu_pen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr j penHi l0Hi bjW i : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs rL1 rH1 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mI : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (_hrL1 : rL1.length = P.n) (_hrH1 : rH1.length = P.n)
    (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hpenGe : rangeSum 0 j.toNat (fun k : Fin P.p =>
      P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hl0Ge : rangeSum 0 j.toNat (fun k : Fin P.p =>
      if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hmBack : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1
      out0 R mI)
    (hFail : ∀ (outE : BwenCertOutStruct) (mE : Mem 64),
      CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1
        outE R mE → Q (false, ()) mE)
    (hNext : ∀ (penN l0N : BitVec 64),
      (f64IsFinite penN = true ∧ f64IsFinite l0N = true ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN ∧
       rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
         if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N) →
      Jcol (i, penN, l0N, ()) mI) :
    wp Γ Q X (cardPuPenSub probPtr lam0Ptr outPtr j penHi l0Hi bjW (Jcol, ()) i) mI := by
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hLpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlpE := getElem_eq_getD pb.lpWs 0#64 (show j.toNat < pb.lpWs.length by omega) rfl
  have hlnE := getElem_eq_getD pb.lnWs 0#64 (show j.toNat < pb.lnWs.length by omega) rfl
  have hrhoE := getElem_eq_getD pb.rhoWs 0#64 (show j.toNat < pb.rhoWs.length by omega) rfl
  have hlamE := getElem_eq_getD lam0Ws 0#64 (show j.toNat < lam0Ws.length by omega) rfl
  have hlpV : f64ValRat (pb.lpWs[j.toNat]'(by omega)) = P.lamPos jF := by
    rw [hlpE]; exact (hCoord jF).2.1
  have hlnV : f64ValRat (pb.lnWs[j.toNat]'(by omega)) = P.lamNeg jF := by
    rw [hlnE]; exact (hCoord jF).2.2.2.1
  have hrhoF : f64IsFinite (pb.rhoWs[j.toNat]'(by omega)) = true := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.1
  have hrhoV : f64ValRat (pb.rhoWs[j.toNat]'(by omega)) = P.rho jF := by
    rw [hrhoE]; exact (hCoord jF).2.2.2.2.2.1
  have hlamV : f64ValRat (lam0Ws[j.toNat]'(by omega)) = lam0 jF := by
    rw [hlamE]; exact (hlamVal jF).2
  have hhalfV : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 := f64ValRat_half
  unfold CardPuMem at hmBack
  unfold cardPuPenSub
  sym =>
    fstep
    ftactic =>
      have hJl1 : ∀ l1W : BitVec 64,
          (f64IsFinite l1W = true →
            (0 < β jF → P.lamPos jF * β jF ≤ f64ValRat l1W) ∧
            (¬(0 < β jF) → P.lamNeg jF * (-β jF) ≤ f64ValRat l1W)) →
          J (l1W, ()) mI := fun l1W hl1Spec =>
        hJ (l1W, ()) mI (by
          sym =>
            fsteps_nogrp; fstep
            ftactic =>
              have hJpq : ∀ pqW : BitVec 64,
                  (f64IsFinite pqW = true → P.penCoord jF (β jF) ≤ f64ValRat pqW) →
                  J (pqW, ()) mI := fun pqW hpqSpec =>
                hJ (pqW, ()) mI (by
                  sym =>
                    fcall hAddHi; rename_i penN hPenAdd
                    fsteps_nogrp
                    fcall hAddHi; rename_i l0N hL0Add
                    fstep
                    ftactic =>
                      have hFailJ : J () mI :=
                        hJ () mI (by
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine hFail (outWithPrimalErr out0 bwenErrPrimalNonfin) _ ?_
                              unfold CardPuMem outWithPrimalErr
                              dsimp only [ivPInfBits, bwenErrPrimalNonfin]; framecalc)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          have hpenNF : f64IsFinite penN = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          have hl0NF : f64IsFinite l0N = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          obtain ⟨_, hpqF, hpenAL⟩ := hPenAdd hpenNF
                          obtain ⟨_, _, hl0AL⟩ := hL0Add hl0NF
                          have hpqGe := hpqSpec hpqF
                          have hnn := (hL0Val.2.2.2 jF).2.2
                          refine ⟨hpenNF, hl0NF, ?_, ?_⟩
                          · rw [rangeSum_step (Nat.zero_le _) hjLt]; grind
                          · rw [hlamV] at hl0AL; rw [rangeSum_step (Nat.zero_le _) hjLt]
                            have hite : (if f64ValRat (betaWs.getD j.toNat 0#64) = 0 then (0 : Rat)
                                else lam0 jF) ≤ lam0 jF := by
                              split; exact hnn; exact Rat.le_refl
                            grind only)
              clear hJ
              sym =>
                fsteps_nogrp
                · fcall hMulHi; rename_i b2W hB2
                  fsteps_nogrp
                  fcall hMulHi; rename_i rb2W hRB2
                  fcall hMulHi; rename_i qW hQMul
                  fcall hAddHi; rename_i pqW hPQAdd
                  fsteps_nogrp
                  tactic =>
                    intro hpqF
                    obtain ⟨hl1F, hqF, hpqLe⟩ := hPQAdd hpqF
                    obtain ⟨_, hrb2F, hqLe⟩ := hQMul hqF
                    obtain ⟨_, hb2F, hrb2Le⟩ := hRB2 hrb2F
                    obtain ⟨_, _, hb2Le⟩ := hB2 hb2F
                    rw [hhalfV] at hqLe
                    rw [hrhoV] at hrb2Le; rw [hbjV] at hb2Le
                    have hqBd : (P.rho jF / 2) * ratSq (β jF) ≤ f64ValRat qW := by
                      have h1 := Rat.mul_le_mul_of_nonneg_left hb2Le (P.hrho jF)
                      unfold ratSq; grind
                    unfold UnifiedProb.penCoord
                    have hpc := pu_pen_coord_le (P.hlamPos jF) (P.hlamNeg jF)
                      (P.hrho jF) (hl1Spec hl1F) hqBd
                    grind
                · tactic =>
                    have hrho0 : P.rho jF = 0 := by
                      have hnn := P.hrho jF
                      by_cases h0 : P.rho jF = 0
                      · exact h0
                      · exfalso
                        have h1 := (fcmpLeaf_gt_zero_iff hrhoF).mpr (by rw [hrhoV]; grind)
                        have h2 : fcmpLeaf .gt .d (pb.rhoWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [h1] at h2; cases h2
                    intro hl1F
                    unfold UnifiedProb.penCoord
                    have hpc := pu_pen_coord_le (P.hlamPos jF) (P.hlamNeg jF)
                      (P.hrho jF) (hl1Spec hl1F) (q := 0) (by rw [hrho0]; grind)
                    grind)
      clear hJ
      sym =>
        fsteps_nogrp
        · fcall hMulHi; rename_i l1W hL1
          fsteps_nogrp
          tactic =>
            have hpos : 0 < β jF := by
              dsimp only [β, jF]; rw [← hbjV]; exact (fcmpLeaf_gt_zero_iff hbjF).mp (by assumption)
            intro hl1F
            obtain ⟨_, _, hle⟩ := hL1 hl1F
            rw [hlpV, hbjV] at hle
            exact ⟨fun _ => hle, fun h => absurd hpos h⟩
        · fcall hMulHi; rename_i l1W hL1
          fsteps_nogrp
          tactic =>
            have hnpos : ¬(0 < β jF) := fun h => by
              have h1 := (fcmpLeaf_gt_zero_iff hbjF).mpr (by rwa [hbjV])
              have h2 : fcmpLeaf .gt .d bjW 0#64 = false := by assumption
              rw [h1] at h2; cases h2
            intro hl1F
            obtain ⟨_, _, hle⟩ := hL1 hl1F
            rw [hlnV, f64ValRat_neg, hbjV] at hle
            exact ⟨fun h => absurd h hnpos, fun _ => hle⟩

private theorem card_pu_col_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW xjPtr : BitVec 64}
    {Jcol : Cont [i64, f64, f64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs rLo rHi : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hnBV : nBV = ps.n) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hxjDef : xjPtr = ps.pX + j * ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hrLoL : rLo.length = P.n) (hrHiL : rHi.length = P.n)
    (hjLt : j.toNat < P.p)
    (hlamVal : ∀ k : Fin P.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0 k)
    (hbjF : f64IsFinite bjW = true)
    (hbjV : f64ValRat bjW = f64ValRat (betaWs.getD j.toNat 0#64))
    (hpenGe : rangeSum 0 j.toNat (fun k : Fin P.p =>
      P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penHi)
    (hl0Ge : rangeSum 0 j.toNat (fun k : Fin P.p =>
      if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi)
    (hRes : ∀ i : Fin P.n,
      f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
      f64ValRat (rLo.getD i.val 0#64) ≤
        P.y i - rangeSum 0 j.toNat (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64)) ∧
      P.y i - rangeSum 0 j.toNat (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64)) ≤
        f64ValRat (rHi.getD i.val 0#64))
    (hmL : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi
      out0 R mL)
    (hQ : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true → f64IsFinite out'.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) ≤ f64ValRat out'.P_hi) →
      Q (ok, ()) m')
    (hNext : ∀ (iN penN l0N : BitVec 64) (rLoN rHiN : List (BitVec 64)) (mN : Mem 64),
      f64IsFinite penN = true → f64IsFinite l0N = true →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat penN →
      rangeSum 0 (j.toNat + 1) (fun k : Fin P.p =>
        if f64ValRat (betaWs.getD k.val 0#64) = 0 then 0 else lam0 k) ≤ f64ValRat l0N →
      rLoN.length = P.n → rHiN.length = P.n →
      (∀ i : Fin P.n,
        f64IsFinite (rLoN.getD i.val 0#64) = true ∧ f64IsFinite (rHiN.getD i.val 0#64) = true ∧
        f64ValRat (rLoN.getD i.val 0#64) ≤
          P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64)) ∧
        P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * f64ValRat (betaWs.getD k.val 0#64)) ≤
          f64ValRat (rHiN.getD i.val 0#64)) →
      CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
        out0 R mN →
      Jcol (iN, penN, l0N, ()) mN) :
    wp Γ Q X (cardPuColSub probPtr lam0Ptr work2nPtr outPtr nBV rHiPtr j penHi l0Hi bjW
      (Jcol, ()) xjPtr) mL := by
  subst hnBV hrHiDef hxjDef
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hXLen : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hXVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColSp := pu_col_split (pX := ps.pX) hXLen hjLt hPn hPnMax hPpMax
  have hColLen : ((pb.xWs.drop (j.toNat * P.n)).take P.n).length = P.n :=
    pu_col_take_len hXLen hjLt
  let xjWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  let Rrest : Mem 64 → Prop :=
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + j * ps.n * 8#64 + BitVec.ofNat 64 (8 * P.n))
      ((pb.xWs.drop (j.toNat * P.n)).drop P.n) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    ((if ps.nGroups = 0#64 then emp
      else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
           array (t := i32) ps.pGroupKind pb.gKindWs ⋆
           array64 ps.pGroupW pb.gWws) ⋆ R)
  have hmCol : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
        ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rLo ⋆ array64 (work2nPtr + ps.n * 8#64) rHi ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
        out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
      array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ Rrest) mL := by
    unfold CardPuMem at hmL; rw [hColSp] at hmL; dsimp only [xjWs, Rrest]
    exact sep_cast hmL (by sep_perm)
  have hUncol : ∀ (rL1 rH1 : List (BitVec 64)) (outE : BwenCertOutStruct) (mE : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rL1 ⋆ array64 (work2nPtr + ps.n * 8#64) rH1 ⋆
        array64 outPtr [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi, outE.tmp_lo,
          outE.tmp_hi, outE.certified, outE.screenedCount, outE.errCode] ⋆
        array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ Rrest) mE →
      CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL1 rH1
        outE R mE := fun rL1 rH1 outE mE hmE => by
    unfold CardPuMem; rw [hColSp]; dsimp only [xjWs, Rrest] at hmE
    exact sep_cast hmE (by sep_perm)
  clear hmL; unfold cardPuColSub
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) mI =>
      i.toNat ≤ P.n ∧ ∃ rL1 rH1 : List (BitVec 64),
        rL1.length = P.n ∧ rH1.length = P.n ∧
        (∀ k : Fin P.n,
          f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
          let lim := if k.val < i.toNat then j.toNat + 1 else j.toNat
          f64ValRat (rL1.getD k.val 0#64) ≤ P.y k - rangeSum 0 lim (fun c => P.X k c * β c) ∧
          P.y k - rangeSum 0 lim (fun c => P.X k c * β c) ≤ f64ValRat (rH1.getD k.val 0#64)) ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
            ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rL1 ⋆ array64 (work2nPtr + ps.n * 8#64) rH1 ⋆
          array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
            out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆
          array64 (ps.pX + j * ps.n * 8#64) xjWs ⋆ Rrest) mI)
    (fun (i, ()) _ => P.n - i.toNat)
    (fun Ji hJi => by
      sym => fsteps; tactic =>
        have h0n : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨Nat.zero_le _, rLo, rHi, hrLoL, hrHiL, fun k => by
          have hk := hRes k
          have hnot : ¬(k.val < (0 : BitVec 64).toNat) := by omega
          simp only [hnot, ↓reduceIte]; exact hk, hmCol⟩)
    (fun Ji (i, ()) mI ⟨hiLe, rL1, rH1, hrL1, hrH1, hResI, hmI⟩ ihI => ?_)
  sym =>
    fsteps_nogrp
    · fcall hMulLo; rename_i pLo hMLo
      fcall hMulHi; rename_i pHi hMHi
      fsteps_nogrp
      fcall hSubLo; rename_i nL hSLo
      fsteps_nogrp
      fcall hSubHi; rename_i nH hSHi
      fstep
      ftactic =>
        have hFailI : J () mI :=
          hJ () mI (by
            sym =>
              fsteps_nogrp
              tactic =>
                refine hQ false (rL1 ++ rH1) (outWithPrimalErr out0 bwenErrPrimalNonfin) _
                  (by simp [hrL1, hrH1]; omega)
                  (cardPuMem_rejoin (by omega) (by omega) (hUncol rL1 rH1 _ _ ?_))
                  (fun h => nomatch h)
                unfold outWithPrimalErr; dsimp only [ivPInfBits, bwenErrPrimalNonfin]; framecalc)
        clear hJ
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              rw [hi1]; omega
          · tactic =>
              have hiLt : i.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
              have hnlF : f64IsFinite nL = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hnhF : f64IsFinite nH = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨_, hpHiF, hnlLe⟩ := hSLo hnlF
              obtain ⟨_, hpLoF, hnhGe⟩ := hSHi hnhF
              obtain ⟨_, _, hpLoLe⟩ := hMLo hpLoF
              obtain ⟨_, _, hpHiGe⟩ := hMHi hpHiF
              refine ⟨by rw [hi1]; omega, rL1.set i.toNat nL, rH1.set i.toNat nH,
                by simp [hrL1], by simp [hrH1], fun k => ?_, by framecalc⟩
              rw [pu_list_set_getD rL1 0#64 i.toNat k.val nL (by omega),
                pu_list_set_getD rH1 0#64 i.toNat k.val nH (by omega)]
              by_cases hki : k.val = i.toNat
              · have hlt1 : i.toNat < (i + 1).toNat := by rw [hi1]; omega
                have hnot : ¬(k.val < i.toNat) := by omega
                have hkOld := hResI k; simp only [hnot, ↓reduceIte] at hkOld
                have hrlLt : i.toNat < rL1.length := by rw [hrL1]; exact hiLt
                have hrhLt : i.toNat < rH1.length := by rw [hrH1]; exact hiLt
                have hxjLt : i.toNat < xjWs.length := by dsimp only [xjWs]; rw [hColLen]; exact hiLt
                have hrLE := getElem_eq_getD rL1 0#64 hrlLt hki.symm
                have hrHE := getElem_eq_getD rH1 0#64 hrhLt hki.symm
                have hxE : xjWs[i.toNat]'hxjLt = pb.xWs.getD (j.toNat * P.n + k.val) 0#64 := by
                  rw [getElem_eq_getD xjWs 0#64 hxjLt hki.symm]; dsimp only [xjWs]
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
                    k.isLt, ↓reduceIte]
                have hxV : f64ValRat (xjWs[i.toNat]'hxjLt) = P.X k jF := by
                  rw [hxE]; exact (hXVal k jF).2
                simp only [hki, ↓reduceIte, hlt1]
                rw [rangeSum_step (Nat.zero_le _) hjLt]
                rw [hrLE] at hnlLe; rw [hrHE] at hnhGe; rw [hxV, hbjV] at hpLoLe hpHiGe
                exact ⟨hnlF, hnhF, by grind, by grind⟩
              · have hiff : (k.val < (i + 1).toNat) ↔ (k.val < i.toNat) := by rw [hi1]; omega
                simp only [hki, ↓reduceIte, hiff]; exact hResI k
    · tactic =>
        have hiEq : i.toNat = P.n := by omega
        have hResDone : ∀ k : Fin P.n,
            f64IsFinite (rL1.getD k.val 0#64) = true ∧ f64IsFinite (rH1.getD k.val 0#64) = true ∧
            f64ValRat (rL1.getD k.val 0#64) ≤
              P.y k - rangeSum 0 (j.toNat + 1) (fun c => P.X k c * β c) ∧
            P.y k - rangeSum 0 (j.toNat + 1) (fun c => P.X k c * β c) ≤
              f64ValRat (rH1.getD k.val 0#64) := fun k => by
          have hk := hResI k
          have hlt : k.val < i.toNat := by omega
          simp only [hlt, ↓reduceIte] at hk; exact hk
        have hmBack := hUncol rL1 rH1 out0 mI hmI
        exact card_pu_pen_wp hAddHi hMulHi hVal hL0Val hlamLen hrL1 hrH1 hjLt hlamVal hbjF hbjV
          hpenGe hl0Ge hmBack
          (fun outE mE hmE => hQ false (rL1 ++ rH1) outE mE (by simp [hrL1, hrH1]; omega)
            (cardPuMem_rejoin (by omega) (by omega) hmE) (fun h => nomatch h))
          (fun penN l0N ⟨h1, h2, h3, h4⟩ => hNext i penN l0N rL1 rH1 mI h1 h2 h3 h4 hrL1 hrH1
            hResDone hmBack)

private theorem card_pu_main_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws betaWs rLo0 rHi0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hnBV : nBV = ps.n) (hpBV : pBV = ps.p) (hrHiDef : rHiPtr = work2nPtr + ps.n * 8#64)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0CardValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p) (hbetaLen : betaWs.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    (hrLoL : rLo0.length = P.n) (hrHiL : rHi0.length = P.n)
    (hResInit : ∀ i : Fin P.n,
      f64IsFinite (rLo0.getD i.val 0#64) = true ∧ f64IsFinite (rHi0.getD i.val 0#64) = true ∧
      f64ValRat (rLo0.getD i.val 0#64) ≤ P.y i ∧ P.y i ≤ f64ValRat (rHi0.getD i.val 0#64))
    (hm0 : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo0 rHi0
      out0 R m0)
    (hQ : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true → f64IsFinite out'.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
        unifiedL0Obj P lam0 (fun j => f64ValRat (betaWs.getD j.val 0#64)) ≤ f64ValRat out'.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (cardPuMainSub probPtr lam0Ptr betaPtr work2nPtr outPtr nBV pBV rHiPtr i0) m0 := by
  subst hnBV hpBV hrHiDef
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  unfold cardPuMainSub
  refine wp_loop_inv (ts := [i64, i64, f64, f64])
    (fun (j, _, penHi, l0Hi, ()) mL =>
      j.toNat ≤ P.p ∧ f64IsFinite penHi = true ∧ f64IsFinite l0Hi = true ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => P.penCoord k (β k)) ≤ f64ValRat penHi ∧
      rangeSum 0 j.toNat (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤ f64ValRat l0Hi ∧
      ∃ rLo rHi : List (BitVec 64), rLo.length = P.n ∧ rHi.length = P.n ∧
        (∀ i : Fin P.n,
          f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
          f64ValRat (rLo.getD i.val 0#64) ≤ P.y i - rangeSum 0 j.toNat (fun k => P.X i k * β k) ∧
          P.y i - rangeSum 0 j.toNat (fun k => P.X i k * β k) ≤ f64ValRat (rHi.getD i.val 0#64)) ∧
        CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLo rHi out0 R mL)
    (fun (j, _, _, _, ()) _ => P.p - j.toNat)
    (fun Jl hJl => by
      sym => fsteps; tactic =>
        have h0toNat : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, ?_, ?_, rLo0, rHi0, hrLoL,
          hrHiL, fun i => ?_, hm0⟩
        · rw [hz0, h0toNat]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
        · rw [hz0, h0toNat]; unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          exact Rat.le_refl
        · have hz : rangeSum 0 0 (fun k : Fin P.p => P.X i k * β k) = 0 := by
            unfold rangeSum
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
          have ⟨h1, h2, h3, h4⟩ := hResInit i
          rw [h0toNat, hz]; exact ⟨h1, h2, by grind, by grind⟩)
    (fun Jl (j, iCur, penHi, l0Hi, ()) mL
        ⟨hjLe, hpenF, hl0F, hpenGe, hl0Ge, rLo, rHi, hrLoL', hrHiL', hRes, hmL⟩ ihL => ?_)
  unfold CardPuMem at hmL
  sym =>
    fsteps_nogrp
    · fstep
      ftactic =>
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
        let jF : Fin P.p := ⟨j.toNat, hjLt⟩
        have hbE := getElem_eq_getD betaWs 0#64 (show j.toNat < betaWs.length by omega) rfl
        have hbjF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hbE ▸ hBetaFin jF
        have hbjV : f64ValRat (betaWs[j.toNat]'(by omega)) = β jF := by rw [hbE]
        have hJnext : ∀ (iN penN l0N : BitVec 64) (rLoN rHiN : List (BitVec 64)) (mN : Mem 64),
            f64IsFinite penN = true → f64IsFinite l0N = true →
            rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => P.penCoord k (β k)) ≤ f64ValRat penN →
            rangeSum 0 (j.toNat + 1) (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
              f64ValRat l0N →
            rLoN.length = P.n → rHiN.length = P.n →
            (∀ i : Fin P.n,
              f64IsFinite (rLoN.getD i.val 0#64) = true ∧
              f64IsFinite (rHiN.getD i.val 0#64) = true ∧
              f64ValRat (rLoN.getD i.val 0#64) ≤
                P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * β k) ∧
              P.y i - rangeSum 0 (j.toNat + 1) (fun k => P.X i k * β k) ≤
                f64ValRat (rHiN.getD i.val 0#64)) →
            CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoN rHiN
              out0 R mN →
            J (iN, penN, l0N, ()) mN := by
          intro iN penN l0N rLoN rHiN mN h1 h2 h3 h4 h5 h6 h7 hmN
          refine hJ (iN, penN, l0N, ()) mN (by
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic => exact ⟨by rw [hj1]; omega, h1, h2, by rw [hj1]; exact h3,
                  by rw [hj1]; exact h4, rLoN, rHiN, h5, h6, by rw [hj1]; exact h7, hmN⟩)
        clear hJ
        sym =>
          fsteps_nogrp
          · tactic =>
              exact card_pu_col_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl hVal hL0Val
                hlamLen hrLoL' hrHiL' hjLt hlamVal hbjF hbjV hpenGe hl0Ge hRes hmL hQ hJnext
          · tactic =>
              have hb0 : β jF = 0 := by
                by_cases h0 : β jF = 0
                · exact h0
                · exfalso
                  have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr (by rwa [hbjV])
                  have h2 : fcmpLeaf .ne .d (betaWs[j.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  rw [h1] at h2; cases h2
              have hpen0 : P.penCoord jF (β jF) = 0 := by
                rw [hb0]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq; simp; grind
              refine hJnext iCur penHi l0Hi rLo rHi mL hpenF hl0F ?_ ?_ hrLoL' hrHiL'
                (fun i => ?_) hmL
              · rw [rangeSum_step (Nat.zero_le _) hjLt, hpen0]; grind
              · rw [rangeSum_step (Nat.zero_le _) hjLt]; change _ + (if β jF = 0 then 0 else _) ≤ _
                simp only [hb0, ↓reduceIte]; grind
              · have ⟨h1, h2, h3, h4⟩ := hRes i
                rw [rangeSum_step (Nat.zero_le _) hjLt, hb0, Rat.mul_zero]
                exact ⟨h1, h2, by grind, by grind⟩
    · tactic =>
        have hjEq : j.toNat = P.p := by omega
        rw [hjEq] at hpenGe hl0Ge
        have hPenFull : finSum (fun k : Fin P.p => P.penCoord k (β k)) ≤ f64ValRat penHi := by
          have hf : rangeSum 0 P.p (fun k : Fin P.p => P.penCoord k (β k)) =
              finSum (fun k : Fin P.p => P.penCoord k (β k)) := by
            unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
          rwa [hf] at hpenGe
        have hl0Full : finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
            f64ValRat l0Hi := by
          have hf : rangeSum 0 P.p (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) =
              finSum (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) := by
            unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
          rwa [hf] at hl0Ge
        have hResFull : ∀ i : Fin P.n,
            f64IsFinite (rLo.getD i.val 0#64) = true ∧ f64IsFinite (rHi.getD i.val 0#64) = true ∧
            f64ValRat (rLo.getD i.val 0#64) ≤ P.res β i ∧
            P.res β i ≤ f64ValRat (rHi.getD i.val 0#64) := fun i => by
          have ⟨h1, h2, h3, h4⟩ := hRes i
          rw [hjEq] at h3 h4
          have hf : rangeSum 0 P.p (fun k : Fin P.p => P.X i k * β k) = P.matVec β i := by
            unfold rangeSum UnifiedProb.matVec; exact finSum_congr fun k => by simp [k.isLt]
          rw [hf] at h3 h4; exact ⟨h1, h2, h3, h4⟩
        exact card_pu_fit_wp hAddHi hMulHi rfl rfl hVal hBetaFin hBox hrLoL' hrHiL' hResFull
          hpenF hl0F hPenFull hl0Full hmL hQ

public theorem bwen_l0_card_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenL0CardPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_l0_card_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, w2nWs, out0, R, hm, hVal, hL0Val,
      hlamLen, hbetaLen, hw2nLen, hlamVal, hQ⟩
  unfold Func.wp bwen_l0_card_primal_upper_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ l0CardMaxP := hL0Val.2.2.1
  have hYLen : pb.yWs.length = P.n := hVal.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYVal := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rLoInit := w2nWs.take P.n
  let rHiInit := w2nWs.drop P.n
  have hrLo0L : rLoInit.length = P.n := List.length_take_of_le (by omega)
  have hrHi0L : rHiInit.length = P.n := by simp [rHiInit, hw2nLen]; omega
  have hm0 : CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rLoInit
      rHiInit out0 R mem := by
    have haddr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = work2nPtr + ps.n * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; unfold bwenMaxDim at hPnMax
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega), haddr] at hm
    unfold CardPuMem; dsimp only [rLoInit, rHiInit]; exact sep_cast hm (by sep_perm)
  clear hm; unfold CardPuMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ P.p ∧
          ∀ k : Fin P.p, k.val < j.toNat →
            f64IsFinite (betaWs.getD k.val 0#64) = true ∧
            loSat (P.lo k) (f64ValRat (betaWs.getD k.val 0#64)) ∧
            hiSat (P.hi k) (f64ValRat (betaWs.getD k.val 0#64)))
        (fun (j, ()) => P.p - j.toNat)
        (fun Jb hJb => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
        (fun Jb (j, ()) ⟨hjLe, hok⟩ ihB => ?_)
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hPpMax; omega)
            have hFail : J () mem :=
              hJ () mem (by
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hQ false (rLoInit ++ rHiInit)
                      (outWithPrimalErr out0 bwenErrPrimalInfeas) _
                      (by simp [hrLo0L, hrHi0L]; omega)
                      (cardPuMem_rejoin (by omega) (by omega) ?_) (fun h => nomatch h)
                    unfold CardPuMem outWithPrimalErr
                    dsimp only [ivPInfBits, bwenErrPrimalInfeas]; framecalc)
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1]; omega
              · tactic =>
                  have hbF : f64IsFinite (betaWs[j.toNat]'(by omega)) = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hloE := getElem_eq_getD pb.loWs 0#64
                    (show j.toNat < pb.loWs.length by omega) rfl
                  have hhiE := getElem_eq_getD pb.hiWs 0#64
                    (show j.toNat < pb.hiWs.length by omega) rfl
                  have hloS := loSat_of_fcmpLe (hCoord ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.1 hbF
                    (by rw [← hloE]; assumption)
                  have hhiS := hiSat_of_fcmpLe (hCoord ⟨j.toNat, hjLt⟩).2.2.2.2.2.2.2 hbF
                    (by rw [← hhiE]; assumption)
                  refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                  rw [hj1] at hk
                  by_cases hkj : k.val = j.toNat
                  · have hbE := getElem_eq_getD betaWs 0#64
                      (show j.toNat < betaWs.length by omega) hkj.symm
                    have hkEq : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                    subst hkEq; rw [← hbE]; exact ⟨hbF, hloS, hhiS⟩
                  · exact hok k (by omega)
        · ftactic =>
            have hjEq : j.toNat = P.p := by omega
            have hBetaFin : ∀ k : Fin P.p, f64IsFinite (betaWs.getD k.val 0#64) = true :=
              fun k => (hok k (by omega)).1
            have hBox : P.BoxFeas (fun k => f64ValRat (betaWs.getD k.val 0#64)) :=
              fun k => ⟨(hok k (by omega)).2.1, (hok k (by omega)).2.2⟩
            refine wp_loop_inv (ts := [i64])
              (fun (i, ()) m1 =>
                i.toNat ≤ P.n ∧ ∃ rL rH : List (BitVec 64), rL.length = P.n ∧ rH.length = P.n ∧
                  (∀ k : Fin P.n, k.val < i.toNat →
                    f64IsFinite (rL.getD k.val 0#64) = true ∧
                    f64IsFinite (rH.getD k.val 0#64) = true ∧
                    f64ValRat (rL.getD k.val 0#64) ≤ P.y k ∧
                    P.y k ≤ f64ValRat (rH.getD k.val 0#64)) ∧
                  CardPuMem probPtr lam0Ptr betaPtr work2nPtr outPtr ps pb lam0Ws betaWs rL rH
                    out0 R m1)
              (fun (i, ()) _ => P.n - i.toNat)
              (fun Ji hJi => by
                sym => fsteps; tactic =>
                  exact ⟨Nat.zero_le _, rLoInit, rHiInit, hrLo0L, hrHi0L,
                    fun _ h => by simp at h, hm0⟩)
              (fun Ji (i, ()) m1 ⟨hiLe, rL, rH, hrL, hrH, hInit, hm1⟩ ihI => ?_)
            unfold CardPuMem at hm1
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < P.n := by omega
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hPnMax; omega)
                  let yi := pb.yWs[i.toNat]'(by omega)
                  refine ⟨by rw [hi1]; omega, rL.set i.toNat yi, rH.set i.toNat yi,
                    by simp [hrL], by simp [hrH], fun k hk => ?_,
                    by unfold CardPuMem; dsimp only [yi]; framecalc⟩
                  rw [pu_list_set_getD rL 0#64 i.toNat k.val yi (by omega),
                    pu_list_set_getD rH 0#64 i.toNat k.val yi (by omega)]
                  rw [hi1] at hk
                  by_cases hki : k.val = i.toNat
                  · have hyE := getElem_eq_getD pb.yWs 0#64 (show i.toNat < pb.yWs.length by omega)
                      hki.symm
                    simp only [hki, ↓reduceIte]; dsimp only [yi]; rw [hyE]
                    exact ⟨(hYVal k).1, (hYVal k).1, by rw [(hYVal k).2]; exact Rat.le_refl,
                      by rw [(hYVal k).2]; exact Rat.le_refl⟩
                  · simp only [hki, ↓reduceIte]; exact hInit k (by omega)
              · tactic =>
                  have hiEq : i.toNat = P.n := by omega
                  exact card_pu_main_wp hAddHi hSubLo hSubHi hMulLo hMulHi rfl rfl rfl hVal hL0Val
                    hlamLen hbetaLen hlamVal hBetaFin hBox hrL hrH
                    (fun k => hInit k (by omega)) hm1 hQ

#assert_std3 bwen_l0_card_work_bytes_wp
#assert_std3 bwen_l0_card_validate_prob_wp
#assert_std3 bwen_l0_card_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CoreHelpers
