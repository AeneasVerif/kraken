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
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. `bwen_l0_vsolv_work_bytes_wp` -/

private theorem bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem bwenAlign8_lt_of_add7_lt {n : Nat} (h : n + 7 < 2 ^ 64) : bwenAlign8 n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self (n + 7) 8) h

private theorem bwenAlign8_bv_eq_ofNat (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [show ((x + 7) &&& ~~~7) = ((x + 7#64) &&& ~~~7#64) from rfl,
    bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bwenAlign8_lt_of_add7_lt hx)]

private theorem l0_work_bytes_bv_eq {n p : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ l0VsolvMaxP) :
    ((64 : BitVec 64) + p * 8 + ((104 + 7) &&& ~~~7) + ((160 + 7) &&& ~~~7) +
      2 * n * 8 + p * 8 + n * 8 + n * 8 + ((p + 7) &&& ~~~7) + (p + 2) * ((p + 7) &&& ~~~7)) =
    BitVec.ofNat 64 (bwenL0VsolvWorkBytes n.toNat p.toNat) := by
  have hp7 : p.toNat + 7 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide)
  have hap : ((p + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 p.toNat) :=
    bwenAlign8_bv_eq_ofNat p hp7
  have h104 : ((104 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 104) := rfl
  have h160 : ((160 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 160) := rfl
  rw [hap, h104, h160, bwenL0VsolvWorkBytes_eq_of_valid hn1 hnM hp1 hpM]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    bwenOutHdrBytes, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  rw [Nat.mod_eq_of_lt (bwenAlign8_lt_of_add7_lt hp7)]
  rfl

public theorem bwen_l0_vsolv_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0VsolvWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_work_bytes_body xs m Q X := by
  rintro ⟨n, p, ⟨⟩⟩ mem Q X hQ
  dsimp only [bwenL0VsolvWorkBytesSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inl (by rw [‹n = 0#64›]; rfl))] at hQ; exact hQ
    · tactic =>
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad (Or.inr (Or.inl (by rw [‹p = 0#64›]; rfl)))] at hQ
        exact hQ
    · tactic =>
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inl ‹(1048576 : BitVec 64).toNat < n.toNat›)))] at hQ
        exact hQ
    · tactic =>
        rw [bwenL0VsolvWorkBytes_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr ‹(4096 : BitVec 64).toNat < p.toNat›)))] at hQ
        exact hQ
    · tactic =>
        rw [l0_work_bytes_bv_eq
          (bv64_pos_of_ne_zero ‹n ≠ 0#64›)
          (Nat.not_lt.mp ‹¬((1048576 : BitVec 64).toNat < n.toNat)›)
          (bv64_pos_of_ne_zero ‹p ≠ 0#64›)
          (Nat.not_lt.mp ‹¬((4096 : BitVec 64).toNat < p.toNat)›)]
        exact hQ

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
    rwa [f64ValRat_zero] at hge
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
    · rename_i hni; rw [beq_iff_eq.mp hni]; decide
    · cases hdec

private theorem fcmpLe_zero_of_hiSat {hiBit : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hsat : hiSat hiOpt 0) :
    fcmpLeaf .le .d 0#64 hiBit = true := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiBit = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec] at hsat
    exact (fcmpLeaf_eq_rat_le f64IsFinite_zero hf).mpr (by rwa [f64ValRat_zero])
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · rename_i hpi; rw [beq_iff_eq.mp hpi]; decide
    · cases hdec

private theorem validate_coord_checks {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws : List (BitVec 64)} {P' : UnifiedProb} {lam0' : RVec P'.p} {j : Nat}
    (hjPs : j < ps.p.toNat)
    (hloLen : pb.loWs.length = ps.p.toNat) (hhiLen : pb.hiWs.length = ps.p.toNat)
    (hlamLen : lam0Ws.length = ps.p.toNat)
    (hVal' : ValidatedProb ps pb P') (hL0' : L0ValidProb P' lam0')
    (hlam' : ∀ k : Fin P'.p,
      f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧ f64ValRat (lam0Ws.getD k.val 0#64) = lam0' k) :
    fcmpLeaf .le .d (pb.loWs[j]'(list_lt _ hloLen hjPs)) 0#64 = true ∧
    fcmpLeaf .le .d 0#64 (pb.hiWs[j]'(list_lt _ hhiLen hjPs)) = true ∧
    (lam0Ws[j]'(list_lt _ hlamLen hjPs)) &&& ivExpMask ≠ ivExpMask ∧
    fcmpLeaf .ge .d (lam0Ws[j]'(list_lt _ hlamLen hjPs)) 0#64 = true := by
  let jFin : Fin P'.p := ⟨j, hVal'.2.1 ▸ hjPs⟩
  have hc' := hVal'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jFin
  have hl0j := hL0'.2.2.2 jFin
  have hlj := hlam' jFin
  rw [getElem_eq_getD pb.loWs 0#64 (list_lt _ hloLen hjPs) rfl,
      getElem_eq_getD pb.hiWs 0#64 (list_lt _ hhiLen hjPs) rfl,
      getElem_eq_getD lam0Ws 0#64 (list_lt _ hlamLen hjPs) rfl]
  exact ⟨fcmpLe_zero_of_loSat hc'.2.2.2.2.2.2.1 hl0j.1,
    fcmpLe_zero_of_hiSat hc'.2.2.2.2.2.2.2 hl0j.2.1,
    (f64IsFinite_iff_expMask _).mp hlj.1,
    (fcmpLeaf_ge_zero_iff hlj.1).mpr (hlj.2.symm ▸ hl0j.2.2)⟩

public theorem bwen_l0_vsolv_validate_prob_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec) :
    ∀ xs m Q X, bwenL0VsolvValidateProbSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, ⟨⟩⟩ mem Q X ⟨ps, pb, lam0Ws, R, hm, hLens, hQ⟩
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
          sym => fsteps_nogrp; tactic => exact hRetFalseOf (fun hp _ _ => hp hp0), fun _ =>
          ⟨ps, pb, array64 lam0Ptr lam0Ws ⋆ R, sep_cast hm (by fperm),
            fun hn hp => by
              have hL := hLens hn hp
              exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
                hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2⟩,
            fun ok hok => ?_⟩⟩)
      cases ok
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hRetFalseOf (fun _ _ ⟨P', _, hVal', _, _⟩ =>
              Bool.noConfusion (hok.mpr ⟨P', hVal'⟩))
      obtain ⟨P, hVal⟩ := hok.mp rfl
      have hPn : ps.n.toNat = P.n := hVal.1
      have hPp : ps.p.toNat = P.p := hVal.2.1
      have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
      have hL := hLens (hPn.symm ▸ P.hn.2) (hPp.symm ▸ P.hp.2)
      have hlamLen : lam0Ws.length = ps.p.toNat := hL.2.2.2.2.2.2.2.1
      have hloLen : pb.loWs.length = ps.p.toNat := hL.2.2.2.2.2.1
      have hhiLen : pb.hiWs.length = ps.p.toNat := hL.2.2.2.2.2.2.1
      have hCoordVal : ∀ j : Fin P.p,
          decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j) ∧
          decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j) := fun j => by
        have hc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
        exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
      have hNg0Kind : P.ng = 0 → ∀ g : Fin P.effNg, P.gKind g = .bwen := fun h0 g =>
        (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h0).2.2 g |>.1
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
        exact sep_cast hm (by fperm)
      clear hm
      sym =>
        fsteps_nogrp
        · tactic =>
            exact hRetFalseOf (fun _ _ ⟨_, _, hVal', hL0', _⟩ =>
              ‹ps.nGroups ≠ 0#64› (BitVec.eq_of_toNat_eq (hVal'.2.2.1.trans hL0'.1)))
        · tactic =>
            exact hRetFalseOf (fun _ _ ⟨_, _, hVal', hL0', _⟩ =>
              Nat.not_le_of_gt (hVal'.2.1 ▸ ‹(4096 : BitVec 64).toNat < ps.p.toNat›) hL0'.2.2.1)
        · tactic =>
            exact hRetFalseOf (fun _ hl _ => hl (by assumption))
        · ftactic =>
            have hng0 : P.ng = 0 := by rw [← hPng, ‹ps.nGroups = 0#64›]; rfl
            have hpLeMax : P.p ≤ l0VsolvMaxP :=
              hPp ▸ Nat.not_lt.mp ‹¬((4096 : BitVec 64).toNat < ps.p.toNat)›
            have hKind0 : ∀ g : Fin P.effNg, P.gKind g = .bwen := hNg0Kind hng0
            refine wp_loop_inv_same (ts := [i64])
              (fun (j, ()) => j.toNat ≤ P.p ∧
                ∀ k : Fin P.p, k.val < j.toNat →
                  loSat (P.lo k) 0 ∧ hiSat (P.hi k) 0 ∧
                  f64IsFinite (lam0Ws.getD k.val 0#64) = true ∧
                  0 ≤ f64ValRat (lam0Ws.getD k.val 0#64))
              (fun (j, ()) => P.p - j.toNat)
              (fun Jt hJt => by
                sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
              (fun Jt (j, ()) ⟨hjLe, hok⟩ ihT => ?_)
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hjLt : j.toNat < P.p := hPp ▸ ‹j.toNat < ps.p.toNat›
                  have hj1 : (j + 1).toNat = j.toNat + 1 :=
                    bv64_add1_of_lt hjLt hpLeMax (by decide)
                  rw [hj1]; exact nat_sub_succ_lt hjLt
              · tactic =>
                  have hjPs : j.toNat < ps.p.toNat := by assumption
                  have hjLt : j.toNat < P.p := hPp ▸ hjPs
                  have hj1 : (j + 1).toNat = j.toNat + 1 :=
                    bv64_add1_of_lt hjLt hpLeMax (by decide)
                  refine ⟨hj1 ▸ Nat.succ_le_of_lt hjLt, fun k hk => ?_⟩
                  rw [hj1] at hk
                  by_cases hkj : k.val = j.toNat
                  · have hloE := getElem_eq_getD pb.loWs 0#64 (list_lt _ hloLen hjPs) hkj.symm
                    have hhiE := getElem_eq_getD pb.hiWs 0#64 (list_lt _ hhiLen hjPs) hkj.symm
                    have hlamE := getElem_eq_getD lam0Ws 0#64 (list_lt _ hlamLen hjPs) hkj.symm
                    have hlamFin : f64IsFinite (lam0Ws.getD k.val 0#64) = true := by
                      rw [← hlamE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hge : fcmpLeaf .ge .d (lam0Ws[j.toNat]'(list_lt _ hlamLen hjPs)) 0#64 =
                      true := by assumption
                    have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'(list_lt _ hloLen hjPs)) 0#64 =
                      true := by assumption
                    have hleHi : fcmpLeaf .le .d 0#64 (pb.hiWs[j.toNat]'(list_lt _ hhiLen hjPs)) =
                      true := by assumption
                    exact ⟨loSat_zero_of_fcmpLe (hCoordVal k).1 (hloE ▸ hleLo),
                      hiSat_zero_of_fcmpLe (hCoordVal k).2 (hhiE ▸ hleHi),
                      hlamFin, (fcmpLeaf_ge_zero_iff hlamFin).mp (hlamE ▸ hge)⟩
                  · exact hok k (nat_lt_of_lt_succ_ne hk hkj)
              · tactic =>
                  exact hRetFalseOf (fun _ _ ⟨_, _, hV', hL0', hl'⟩ => Bool.noConfusion <|
                    (validate_coord_checks ‹_› hloLen hhiLen hlamLen hV' hL0' hl').2.2.2.symm.trans
                      (by assumption))
              · tactic =>
                  exact hRetFalseOf (fun _ _ ⟨_, _, hV', hL0', hl'⟩ =>
                    (validate_coord_checks ‹_› hloLen hhiLen hlamLen hV' hL0' hl').2.2.1
                      (by assumption))
              · tactic =>
                  exact hRetFalseOf (fun _ _ ⟨_, _, hV', hL0', hl'⟩ => Bool.noConfusion <|
                    (validate_coord_checks ‹_› hloLen hhiLen hlamLen hV' hL0' hl').2.1.symm.trans
                      (by assumption))
              · tactic =>
                  exact hRetFalseOf (fun _ _ ⟨_, _, hV', hL0', hl'⟩ => Bool.noConfusion <|
                    (validate_coord_checks ‹_› hloLen hhiLen hlamLen hV' hL0' hl').1.symm.trans
                      (by assumption))
              · tactic =>
                  have hjEq : j.toNat = P.p :=
                    Nat.le_antisymm hjLe (hPp ▸ Nat.not_lt.mp ‹¬(j.toNat < ps.p.toNat)›)
                  refine hQ true (fun _ _ _ => rfl) (fun _ =>
                    ⟨P, fun k => f64ValRat (lam0Ws.getD k.val 0#64), hVal,
                      ⟨hng0, hKind0, hpLeMax, fun k => ?_⟩, fun k => ?_⟩)
                  · have hk := hok k (hjEq.symm ▸ k.isLt)
                    exact ⟨hk.1, hk.2.1, hk.2.2.2⟩
                  · exact ⟨(hok k (hjEq.symm ▸ k.isLt)).2.2.1, rfl⟩

/-! ## 3. `bwen_l0_vsolv_primal_upper_wp` -/

public theorem bwen_l0_vsolv_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec) :
    ∀ xs m Q X, bwenL0VsolvPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, betaWs, w2nWs, out0, R, hm, hVal, hL0Val,
      hlamLen, hbetaLen, hw2nLen, hlamVal, hQ⟩
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hlamLenPs : lam0Ws.length = ps.p.toNat := hlamLen.trans hPp.symm
  have hbetaLenPs : betaWs.length = ps.p.toNat := hbetaLen.trans hPp.symm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
        (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) mem _ X
          ⟨ps, pb, P, betaWs, w2nWs, out0, array64 lam0Ptr lam0Ws ⋆ R,
            sep_cast hm (by fperm), hVal, hbetaLen, hw2nLen,
            fun ok w2nWs' out1 m1 hw2nL1 hm1 hok1 => ?_⟩)
      cases ok
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hQ false w2nWs' out1 m1 hw2nL1 (sep_cast hm1 (by fperm)) (fun h => nomatch h)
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
        exact sep_cast hm1 (by fperm)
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
            (fun Jt hJt => by
              sym => fsteps; tactic =>
                exact ⟨Nat.zero_le _, fun _ => by
                  rw [show (0 : BitVec 64).toNat = 0 from rfl,
                    show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero, Kit.rangeSum_zero]
                  exact Rat.le_refl⟩)
            (fun Jt (l0Hi, j, ()) ⟨hjLe, hSum⟩ ihT => ?_)
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hjPs : j.toNat < ps.p.toNat := by assumption
                have hjLt : j.toNat < P.p := hPp ▸ hjPs
                have hj1 : (j + 1).toNat = j.toNat + 1 :=
                  bv64_add1_of_lt hjLt hPpMax (by decide)
                have hJstep : ∀ l0Next : BitVec 64,
                    (f64IsFinite l0Next = true →
                      rangeSum 0 (j.toNat + 1)
                        (fun k : Fin P.p => if β k = 0 then 0 else lam0 k) ≤
                      f64ValRat l0Next) →
                    J (l0Next, ()) m1 := fun l0Next hNext =>
                  hJ (l0Next, ()) m1 <| by
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hj1]; exact nat_sub_succ_lt hjLt
                      · tactic => exact ⟨hj1 ▸ Nat.succ_le_of_lt hjLt, hj1 ▸ hNext⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fcall hAddHi; rename_i l0New hAdd
                    fsteps_nogrp
                    tactic =>
                      intro hNewF
                      obtain ⟨hOldF, _, hLe⟩ := hAdd hNewF
                      have hlamE := getElem_eq_getD lam0Ws 0#64 (list_lt _ hlamLenPs hjPs) rfl
                      have hlamV : f64ValRat (lam0Ws[j.toNat]'(list_lt _ hlamLenPs hjPs)) =
                          lam0 ⟨j.toNat, hjLt⟩ := hlamE ▸ (hlamVal ⟨j.toNat, hjLt⟩).2
                      have hTermLe :
                          (if β ⟨j.toNat, hjLt⟩ = 0 then 0 else lam0 ⟨j.toNat, hjLt⟩) ≤
                            f64ValRat (lam0Ws[j.toNat]'(list_lt _ hlamLenPs hjPs)) := by
                        rw [hlamV]; split
                        · exact (hL0Val.2.2.2 ⟨j.toNat, hjLt⟩).2.2
                        · exact Rat.le_refl
                      rw [rangeSum_step (Nat.zero_le _) hjLt]
                      exact r_tr (r_add_le (hSum hOldF) hTermLe) hLe
                  · tactic =>
                      intro hOldF
                      have hbetaE := getElem_eq_getD betaWs 0#64 (list_lt _ hbetaLenPs hjPs) rfl
                      have hbf : f64IsFinite (betaWs[j.toNat]'(list_lt _ hbetaLenPs hjPs)) =
                          true := hbetaE ▸ hBetaFin ⟨j.toNat, hjLt⟩
                      have hne0 : fcmpLeaf .ne .d (betaWs[j.toNat]'(list_lt _ hbetaLenPs hjPs))
                          0#64 = false := by assumption
                      have hb0 : β ⟨j.toNat, hjLt⟩ = 0 := by
                        dsimp only [β]; rw [← hbetaE]
                        exact Classical.byContradiction fun hnz =>
                          Bool.noConfusion (((fcmpLeaf_ne_zero_iff hbf).mpr hnz).symm.trans hne0)
                      rw [rangeSum_step (Nat.zero_le _) hjLt]
                      simp only [hb0, ↓reduceIte, Rat.add_zero]
                      exact hSum hOldF
            · fcall hAddHi; rename_i pHiNew hPAdd
              fsteps_nogrp
              · tactic =>
                  have hpHiF : f64IsFinite pHiNew = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  obtain ⟨_, hl0F, hAddLe⟩ := hPAdd hpHiF
                  have hjEq : j.toNat = P.p :=
                    Nat.le_antisymm hjLe (hPp ▸ Nat.not_lt.mp ‹¬(j.toNat < ps.p.toNat)›)
                  have hl0Bound := hjEq ▸ hSum hl0F
                  rw [Spec.rangeSum_full] at hl0Bound
                  let outOk : BwenCertOutStruct := { out1 with P_hi := pHiNew }
                  refine hQ true w2nWs' outOk _ hw2nL1 ?_ (fun _ => ⟨hpHiF, hBetaFin, hBox, by
                    rw [unifiedL0_obj_of_unifiedObj hL0Val β sβ]
                    exact r_tr (r_add_le hUniObj hl0Bound) hAddLe⟩)
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords
                    BwenCertOutMem BwenCertOutStruct.toWords
                  dsimp only [outOk]; framecalc
              · tactic =>
                  let outErr : BwenCertOutStruct :=
                    { out1 with P_hi := ivPInfBits, errCode := bwenErrPrimalNonfin }
                  refine hQ false w2nWs' outErr _ hw2nL1 ?_ (fun h => nomatch h)
                  unfold ProbMem BwenProbMem BwenProbStruct.toWords
                    BwenCertOutMem BwenCertOutStruct.toWords
                  dsimp only [outErr, ivPInfBits, bwenErrPrimalNonfin]; framecalc

#assert_std3 bwen_l0_vsolv_work_bytes_wp
#assert_std3 bwen_l0_vsolv_validate_prob_wp
#assert_std3 bwen_l0_vsolv_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.CoreHelpers
