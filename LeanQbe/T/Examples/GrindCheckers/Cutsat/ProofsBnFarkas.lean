/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 (`LcnfC0BigNum`) WP Proofs for `lia_farkas_bn` & Shared Acc Helpers
(`GrindCheckers.Cutsat.ProofsBnFarkas`)

Complete FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`)
for `lia_farkas_bn` and `lia_dvdcomb_bn`, both satisfying `liaStepBnAccSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem fk_sep_tmp_split {T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ R) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_slice_af {F1 Fpre Fpost A1 Apre Apost R : Mem 64 → Prop} {m : Mem 64}
    (h : ((F1 ⋆ (Fpre ⋆ Fpost)) ⋆ (A1 ⋆ (Apre ⋆ Apost)) ⋆ R) m) :
    (A1 ⋆ F1 ⋆ (Apre ⋆ Apost ⋆ Fpre ⋆ Fpost ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_rejoin_f {A1 F1 Apre Apost Fpre Fpost R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ F1 ⋆ (Apre ⋆ Apost ⋆ Fpre ⋆ Fpost ⋆ R)) m) :
    ((F1 ⋆ (Fpre ⋆ Fpost)) ⋆ (A1 ⋆ (Apre ⋆ Apost)) ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ma_in {F A W T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ R) m) : (F ⋆ A ⋆ (W ⋆ T0 ⋆ T1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem fk_sep_ma_c {A1 F1 Arest W T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ F1 ⋆ (Arest ⋆ (W ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A1 ⋆ W ⋆ F1 ⋆ T0 ⋆ T1 ⋆ (Arest ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ma_back {A1 W F1 T0 T1 Arest R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ W ⋆ F1 ⋆ T0 ⋆ T1 ⋆ (Arest ⋆ R)) m) :
    (A1 ⋆ F1 ⋆ (Arest ⋆ (W ⋆ T0 ⋆ T1 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ma_out {F A W T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (W ⋆ T0 ⋆ T1 ⋆ R)) m) : (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem fk_sep_fin_in {F A T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ T0 ⋆ R) m) : (F ⋆ A ⋆ (T0 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_fin_c {A1 F1 Arest T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ F1 ⋆ (Arest ⋆ (T0 ⋆ R))) m) : (A1 ⋆ F1 ⋆ T0 ⋆ (Arest ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem fk_sep_fin_back {A1 F1 T0 Arest R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ F1 ⋆ T0 ⋆ (Arest ⋆ R)) m) : (A1 ⋆ F1 ⋆ (Arest ⋆ (T0 ⋆ R))) m :=
  sep_cast h (by ac_rfl)
private theorem fk_sep_fin_out {F A T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (T0 ⋆ R)) m) : (F ⋆ A ⋆ T0 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_oj_f1 {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (W ⋆ (Q ⋆ R)))))))) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_oj_rd {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (W ⋆ (Q ⋆ R)))))))) m) :
    (C ⋆ M ⋆ W ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_oj_out {C M W F A T0 T1 Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ W ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_fs_out {C M F A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ R)))))) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ft_3 {C M F A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ R)))))) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ft_in {C M F A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m) :
    (F ⋆ A ⋆ T0 ⋆ (C ⋆ M ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_ft_out {F A T0 C M T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ T0 ⋆ (C ⋆ M ⋆ T1 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_lf_ma_in {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m) :
    (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ (C ⋆ M ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_lf_ma_out {F A W T0 T1 C M Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ (C ⋆ M ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_lf_kc {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m) :
    (W ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_lf_ft_in {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (W ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_lf_ft_out {C M F A T0 T1 W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (W ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_wp_zero {C M F A T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T ⋆ R))))) m) :
    (A ⋆ (C ⋆ M ⋆ F ⋆ T ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_wp_sp {A C M F T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (C ⋆ M ⋆ F ⋆ T ⋆ R)) m) :
    (T ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_wp_rj {C M F A T0 T1 W Q T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (T4 ⋆ T5 ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ W ⋆ Q ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem fk_sep_wp_rj_out {T C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem fk_sep_wp_lf {T0 T1 W Q T4 T5 C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ W ⋆ Q ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (T4 ⋆ T5 ⋆ R)) m := sep_cast h (by ac_rfl)

/-! ## 1. Pure Semantic, Meta, Address & Slot-Splice Helpers -/

/-- Semantic integer value of an `nVars + 1`-slot Mode 1 BigNum accumulator array under `ctx`. -/
@[expose] public def accBnEval (ctx : Context) (as : List (BitVec 64))
    (nVars cap astr : Nat) : Int :=
  (GrindScalarCoeff.bigNum nVars 0 0 0 0 0 cap astr).accEval ctx as

private theorem accBnWf_zero_slot (as : List (BitVec 64)) (off cap : Nat)
    (hlen : off + 2 * (cap + 1) ≤ as.length)
    (h0 : as.getD off 0#64 = 0#64) (h1 : as.getD (off + cap + 1) 0#64 = 0#64) :
    accBnWf as off cap ∧ accBnVal as off cap = 0 := by
  refine ⟨⟨hlen, by rw [h0, BitVec.toNat_ofNat]; exact Nat.zero_le _,
    by rw [h1, BitVec.toNat_ofNat]; exact Nat.zero_le _⟩, ?_⟩
  unfold accBnVal; rw [h0, h1]; rfl

public theorem accBnEval_zero (ctx : Context) (as : List (BitVec 64)) (nVars cap astr : Nat)
    (hz : ∀ u, u < nVars + 1 → accBnVal as (u * astr) cap = 0) :
    accBnEval ctx as nVars cap astr = 0 :=
  (GrindScalarCoeff.bigNum nVars 0 0 0 0 0 cap astr).accEval_zero ctx as hz

public theorem accBnEval_add_mul_fact (ctx : Context) (as as' fs : List (BitVec 64))
    (w : Int) (nVars ss fstr cap astr fid : Nat)
    (hSdone : ∀ u, u < nVars + 1 →
      accBnVal as' (u * astr) cap = accBnVal as (u * astr) cap +
        w * decodeSbnAt fs (fid * fstr + 1 + (1 + u) * ss)) :
    accBnEval ctx as' nVars cap astr =
      accBnEval ctx as nVars cap astr + w * (decodeBnFact fs nVars ss fstr fid).eval ctx :=
  (GrindScalarCoeff.bigNum nVars 0 0 0 ss fstr cap astr).accEval_add_mul ctx as as'
    (decodeBnFact fs nVars ss fstr fid) w (by simp [GrindScalarCoeff.bigNum, decodeBnFact])
    (by
      unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
      simpa only [Nat.add_zero, Nat.one_mul] using hSdone 0 (Nat.zero_lt_succ _))
    (fun v hv => by
      have hv' : v < nVars := hv
      unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
        Option.map_some, Option.getD_some]
      have h1 := hSdone (v + 1) (Nat.succ_lt_succ hv')
      rwa [show 1 + (v + 1) = 2 + v by omega] at h1)

public theorem sbnSlotWf_pos_of_neg0_lenPos (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs)
    (hneg : xs.getD 0 0#64 = 0#64) (hlen : xs.getD 1 0#64 ≠ 0#64) :
    let dn := (xs.getD 1 0#64).toNat; let mag := limbsVal ((xs.drop 2).take dn)
    0 < dn ∧ 0 < mag ∧ limbLenNat mag = dn ∧
      decodeSbnAt xs 0 = Int.ofNat mag ∧ 0 < decodeSbnAt xs 0 := by
  have hdnPos : 0 < (xs.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hlen
  have ⟨_, hmagPos, hll⟩ := sbnSlot_msb_nz xs maxLimbs hwf hdnPos
  have hdecEq : decodeSbnAt xs 0 =
      Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat)) := by
    unfold decodeSbnAt; simp only [Nat.zero_add, hneg, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  exact ⟨hdnPos, hmagPos, hll, hdecEq, by rw [hdecEq]; exact Int.ofNat_lt.mpr hmagPos⟩

private theorem decodeSbnAt_nonneg_of_neg0 (xs : List (BitVec 64))
    (hneg : xs.getD 0 0#64 = 0#64) : 0 ≤ decodeSbnAt xs 0 := by
  unfold decodeSbnAt
  simp only [Nat.zero_add, hneg, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  exact Int.natCast_nonneg _

private theorem farkas_bn_step_holds (ctx : Context) (f : Fact) (w : Int)
    (outKind : Nat) (accOld : Int) (hfHolds : f.holds ctx)
    (hok : (outKind = 0 ∧ ((f.kind = 0 ∧ 0 ≤ w) ∨ f.kind = 1)) ∨ (outKind = 1 ∧ f.kind = 1))
    (hInv : (outKind = 0 → accOld ≤ 0) ∧ (outKind = 1 → accOld = 0)) :
    (outKind = 0 → accOld + w * f.eval ctx ≤ 0) ∧ (outKind = 1 → accOld + w * f.eval ctx = 0) :=
  GrindScalarCoeff.farkas_weight_step_holds ctx f w outKind accOld hfHolds hok hInv

public theorem dvdcomb_bn_step_holds (ctx : Context) (f : Fact) (w dVal accOld : Int)
    (hfHolds : f.holds ctx)
    (hok : (f.kind = 2 ∧ dVal ∣ w * f.div) ∨ f.kind = 1) (hInv : dVal ∣ accOld) :
    dVal ∣ accOld + w * f.eval ctx :=
  GrindScalarCoeff.dvdcomb_weight_step_holds ctx f w dVal accOld hfHolds hok hInv

public theorem cmpResult64_eq0 (x y : Nat) (h : cmpResult64 x y = 0#64) : x = y := by
  dsimp only [cmpResult64] at h
  by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp only [h1, h2, ↓reduceIte] at h <;>
    first | omega | exact absurd h (by decide)

public theorem dvd_of_mul_mag_eq (wXs qXs dXs fdXs : List (BitVec 64))
    (hd0 : dXs.getD 0 0#64 = 0#64) (hfd0 : fdXs.getD 0 0#64 = 0#64)
    (hmul : limbsVal ((wXs.drop 2).take (wXs.getD 1 0#64).toNat) *
        limbsVal ((fdXs.drop 2).take (fdXs.getD 1 0#64).toNat) =
      limbsVal ((qXs.drop 2).take (qXs.getD 1 0#64).toNat) *
        limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)) :
    decodeSbnAt dXs 0 ∣ decodeSbnAt wXs 0 * decodeSbnAt fdXs 0 := by
  rw [decodeSbnAt_eq_signedInt dXs 0, decodeSbnAt_eq_signedInt wXs 0,
    decodeSbnAt_eq_signedInt fdXs 0]
  simp only [Nat.zero_add, hd0, hfd0, BitVec.toNat_ofNat, Nat.zero_mod, ne_eq, not_true_eq_false,
    decide_false, signedInt, Bool.false_eq_true, ↓reduceIte]
  exact signedInt_dvd_mul_of_mag_eq _ hmul

/-- Bundled Mode 1 step dimensions & `BitVec 64` register bindings from `BnMetaCfg`. -/
public structure BnStepCfg where
  nVars : Nat
  nFacts : Nat
  maxFacts : Nat
  maxLimbs : Nat
  ss : Nat
  fstr : Nat
  cap : Nat
  astr : Nat
  nfBv : BitVec 64
  mlBv : BitVec 64
  ssBv : BitVec 64
  fstrBv : BitVec 64
  capBv : BitVec 64
  astrBv : BitVec 64
  nslotsBv : BitVec 64
  mlPos : 1 ≤ maxLimbs
  mlLe : maxLimbs ≤ 64
  nvLe : nVars ≤ 4096
  mfLe : maxFacts ≤ 4096
  nfLt : nFacts < maxFacts
  ssEq : ss = maxLimbs + 2
  ssLe : ss ≤ 66
  fstrEq : fstr = 1 + (nVars + 2) * ss
  fstrLe : fstr ≤ 270469
  capEq : cap = 2 * maxLimbs + 2
  capLe : cap ≤ 130
  astrEq : astr = 2 * (cap + 1)
  astrLe : astr ≤ 262
  mfFstrLt : maxFacts * fstr < 2 ^ 31
  nvAstrLt : (nVars + 1) * astr < 2 ^ 21
  nfBvEq : nfBv.toNat = nFacts
  mlBvEq : mlBv.toNat = maxLimbs
  ssBvEq : ssBv.toNat = ss
  fstrBvEq : fstrBv.toNat = fstr
  capBvEq : capBv.toNat = cap
  astrBvEq : astrBv.toNat = astr
  nslotsEq : nslotsBv.toNat = nVars + 1

@[expose] public def BnStepCfg.ofMeta (ms : List (BitVec 64)) (hcfg : BnMetaCfg ms)
    (hnfLt : (ms.getD 1 0#64).toNat < (ms.getD 2 0#64).toNat) : BnStepCfg := by
  rcases hcfg with ⟨hmsLen, hmlPos, hmlLe, hnvLe, hmfLe, _, _, _, hssEq, hfstrEq, hcapEq, hastrEq⟩
  have hms : ∀ k (hk : k < 16), ms[k]'(by omega) = ms.getD k 0#64 := fun k hk =>
    (getD0_eq_getElem ms k (hmsLen ▸ hk)).symm
  have hssLe : (ms.getD 6 0#64).toNat ≤ 66 := by omega
  have hfstrLe : (ms.getD 7 0#64).toNat ≤ 270469 := by
    have := Nat.mul_le_mul (show (ms.getD 0 0#64).toNat + 2 ≤ 4098 by omega) hssLe; omega
  have hcapLe : (ms.getD 8 0#64).toNat ≤ 130 := by omega
  have hastrLe : (ms.getD 9 0#64).toNat ≤ 262 := by omega
  have hmfFstr : (ms.getD 2 0#64).toNat * (ms.getD 7 0#64).toNat < 2 ^ 31 := by
    have := Nat.mul_le_mul hmfLe hfstrLe; omega
  have hnvAstr : ((ms.getD 0 0#64).toNat + 1) * (ms.getD 9 0#64).toNat < 2 ^ 21 := by
    have := Nat.mul_le_mul (show (ms.getD 0 0#64).toNat + 1 ≤ 4097 by omega) hastrLe; omega
  exact {
    nVars := (ms.getD 0 0#64).toNat, nFacts := (ms.getD 1 0#64).toNat
    maxFacts := (ms.getD 2 0#64).toNat, maxLimbs := (ms.getD 5 0#64).toNat
    ss := (ms.getD 6 0#64).toNat, fstr := (ms.getD 7 0#64).toNat
    cap := (ms.getD 8 0#64).toNat, astr := (ms.getD 9 0#64).toNat
    nfBv := ms[8 / 8]'(by omega), mlBv := ms[40 / 8]'(by omega)
    ssBv := ms[48 / 8]'(by omega), fstrBv := ms[56 / 8]'(by omega)
    capBv := ms[64 / 8]'(by omega), astrBv := ms[72 / 8]'(by omega)
    nslotsBv := ms[0]'(by omega) + 1#64
    mlPos := hmlPos, mlLe := hmlLe, nvLe := hnvLe, mfLe := hmfLe, nfLt := hnfLt
    ssEq := hssEq, ssLe := hssLe, fstrEq := hfstrEq, fstrLe := hfstrLe
    capEq := hcapEq, capLe := hcapLe, astrEq := hastrEq, astrLe := hastrLe
    mfFstrLt := hmfFstr, nvAstrLt := hnvAstr
    nfBvEq := by rw [hms 1 (by omega)], mlBvEq := by rw [hms 5 (by omega)]
    ssBvEq := by rw [hms 6 (by omega)], fstrBvEq := by rw [hms 7 (by omega)]
    capBvEq := by rw [hms 8 (by omega)], astrBvEq := by rw [hms 9 (by omega)]
    nslotsEq := by
      rw [hms 0 (by omega)]
      exact bv64_add1_toNat (ms.getD 0 0#64) (by omega) }

public theorem BnStepCfg.exists_ofMeta (ms : List (BitVec 64)) (hcfg : BnMetaCfg ms)
    (hnfLt : (ms.getD 1 0#64).toNat < (ms.getD 2 0#64).toNat) :
    have hmsLen : ms.length = 16 := hcfg.1
    ∃ cfg : BnStepCfg,
      cfg.nVars = (ms.getD 0 0#64).toNat ∧ cfg.nFacts = (ms.getD 1 0#64).toNat ∧
      cfg.maxFacts = (ms.getD 2 0#64).toNat ∧ cfg.maxLimbs = (ms.getD 5 0#64).toNat ∧
      cfg.ss = (ms.getD 6 0#64).toNat ∧ cfg.fstr = (ms.getD 7 0#64).toNat ∧
      cfg.cap = (ms.getD 8 0#64).toNat ∧ cfg.astr = (ms.getD 9 0#64).toNat ∧
      ms[8 / 8]'(by omega) = cfg.nfBv ∧ ms[40 / 8]'(by omega) = cfg.mlBv ∧
      ms[48 / 8]'(by omega) = cfg.ssBv ∧ ms[56 / 8]'(by omega) = cfg.fstrBv ∧
      ms[64 / 8]'(by omega) = cfg.capBv ∧ ms[72 / 8]'(by omega) = cfg.astrBv ∧
      ms[0 / 8]'(by omega) + (1 : BitVec 64) = cfg.nslotsBv :=
  ⟨BnStepCfg.ofMeta ms hcfg hnfLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem meta_pres_set10 (ms : List (BitVec 64)) (v : BitVec 64) (hlen : ms.length = 16) :
    (ms.set 10 v).length = 16 ∧
    (∀ k, k < 16 → k ≠ 10 → (ms.set 10 v).getD k 0#64 = ms.getD k 0#64) ∧
    (ms.set 10 v).getD 10 0#64 = v :=
  ⟨by simp only [List.length_set, hlen], fun k hk hne => by
    simp only [List.getD_eq_getElem?_getD, List.length_set, hlen, hk, List.getElem?_eq_getElem,
      Option.getD_some, List.getElem_set_ne (Ne.symm hne)],
   by simp only [List.getD_eq_getElem?_getD, List.length_set, hlen, show (10 : Nat) < 16 by decide,
     List.getElem?_eq_getElem, Option.getD_some, List.getElem_set_self]⟩

public theorem meta_sameCfg_of_set1 (ms msJ : List (BitVec 64))
    (hlen : ms.length = 16) (hlenJ : msJ.length = 16)
    (hpres : ∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms.getD k 0#64)
    (hnfLt : (ms.getD 1 0#64).toNat + 1 < 2 ^ 64) :
    let ms' := msJ.set 1 (ms.getD 1 0#64 + 1#64)
    BnMetaSameCfg ms ms' ∧ ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
    (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 ∧
    ms'.getD 10 0#64 = msJ.getD 10 0#64 := by
  have hg : ∀ k, k < 16 → k ≠ 1 → k ≠ 10 →
      (msJ.set 1 (ms.getD 1 0#64 + 1#64)).getD k 0#64 = ms.getD k 0#64 := fun k hk h1 h10 => by
    have he : (msJ.set 1 (ms.getD 1 0#64 + 1#64)).getD k 0#64 = msJ.getD k 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.length_set, hlenJ, hk, List.getElem?_eq_getElem,
        Option.getD_some, List.getElem_set_ne (Ne.symm h1)]
    rw [he, hpres k hk h10]
  refine ⟨⟨by simp only [List.length_set, hlenJ], hg 0 (by omega) (by omega) (by omega),
    hg 2 (by omega) (by omega) (by omega), hg 4 (by omega) (by omega) (by omega),
    hg 5 (by omega) (by omega) (by omega), hg 6 (by omega) (by omega) (by omega),
    hg 7 (by omega) (by omega) (by omega), hg 8 (by omega) (by omega) (by omega),
    hg 9 (by omega) (by omega) (by omega)⟩, hg 3 (by omega) (by omega) (by omega), ?_,
    by simp only [List.getD_eq_getElem?_getD, List.length_set, hlenJ,
      show (10 : Nat) < 16 by decide,
      List.getElem?_eq_getElem, Option.getD_some, List.getElem_set_ne (show 1 ≠ 10 by decide)]⟩
  simp only [List.getD_eq_getElem?_getD, List.length_set, hlenJ, show 1 < 16 by decide,
    List.getElem?_eq_getElem, Option.getD_some, List.getElem_set_self]
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by
      simpa only [List.getD_eq_getElem?_getD, hlen, show 1 < 16 by decide,
        List.getElem?_eq_getElem, Option.getD_some] using hnfLt)]

private theorem bn_tmp_ptrs_eq (tmp capBv : BitVec 64) (cap : Nat)
    (hcap : capBv.toNat = cap) :
    tmp + (capBv + 2#64) * 8#64 = tmp + BitVec.ofNat 64 (8 * (cap + 2)) ∧
    tmp + (2#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (2 * (cap + 2))) ∧
    tmp + (3#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (3 * (cap + 2))) ∧
    tmp + (4#64 * (capBv + 2#64)) * 8#64 = tmp + BitVec.ofNat 64 (8 * (4 * (cap + 2))) := by
  have hc : capBv = BitVec.ofNat 64 cap :=
    BitVec.eq_of_toNat_eq (by rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hcap ▸ capBv.isLt)])
  rw [hc]
  have h2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
  have h3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [h2, h8]; try rw [h3]; try rw [h4]
     simp only [← BitVec.ofNat_add, ← BitVec.ofNat_mul]; congr 2; omega)

public theorem bn_acc_ptr_eq (acc s astrBv : BitVec 64) (nVars astr : Nat)
    (_hnvLe : nVars ≤ 4096) (_hastrLe : astr ≤ 262) (hastrBv : astrBv.toNat = astr)
    (_hsLt : s.toNat < nVars + 1) :
    acc + (s * astrBv) * 8#64 = acc + BitVec.ofNat 64 (8 * (s.toNat * astr)) := by
  have hs : s = BitVec.ofNat 64 s.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.isLt])
  have ha : astrBv = BitVec.ofNat 64 astr :=
    BitVec.eq_of_toNat_eq (by
      rw [hastrBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hastrBv ▸ astrBv.isLt)])
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [hs, ha, h8, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]; congr 2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.isLt]; omega

public theorem bn_fact_slot_ptr_eq (facts baseBv s ssBv : BitVec 64)
    (nVars ss baseNat : Nat) (_hnvLe : nVars ≤ 4096) (_hssLe : ss ≤ 66)
    (hssBv : ssBv.toNat = ss) (hbaseEq : baseBv.toNat = baseNat)
    (_hsLt : s.toNat < nVars + 1) :
    facts + baseBv * 8#64 + 1#64 * 8#64 + ((1#64 + s) * ssBv) * 8#64 =
      facts + BitVec.ofNat 64 (8 * (baseNat + 1 + (1 + s.toNat) * ss)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  have hb : baseBv = BitVec.ofNat 64 baseNat :=
    BitVec.eq_of_toNat_eq (by
      rw [hbaseEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbaseEq ▸ baseBv.isLt)])
  have hs : s = BitVec.ofNat 64 s.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.isLt])
  have hss : ssBv = BitVec.ofNat 64 ss :=
    BitVec.eq_of_toNat_eq (by
      rw [hssBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hssBv ▸ ssBv.isLt)])
  have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [hb, hs, hss, h1, h8]
  simp only [← BitVec.ofNat_add, ← BitVec.ofNat_mul]; congr 2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.isLt]; omega

public theorem bnFact_splice_preserves_lt (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ fs.length) (hy : ys.length = len) (hoffGe : nFacts * fstr ≤ off)
    (hwfAll : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + len)
    ∀ i, i < nFacts →
      decodeBnFact fs' nVars ss fstr i = decodeBnFact fs nVars ss fstr i ∧
      bnFactSlotsWf fs' nVars maxLimbs ss fstr i := by
  intro fs' i hi
  have hlen' : fs'.length = fs.length := list_splice_length fs ys off len hb hy
  have hiBnd : (i + 1) * fstr ≤ nFacts * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hiSucc : (i + 1) * fstr = i * fstr + fstr := Nat.succ_mul i fstr
  have heq : ∀ k, k < fstr → fs'.getD (i * fstr + k) 0#64 = fs.getD (i * fstr + k) 0#64 :=
    fun k hk => list_splice_getD_lt fs ys off len (i * fstr + k) hb (by omega)
  exact ⟨decodeBnFact_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr (by omega) heq
      (hwfAll i hi),
    bnFactSlotsWf_of_eq_region fs fs' nVars maxLimbs ss fstr i hss hfstr (by omega) heq
      (hwfAll i hi)⟩

private theorem bnFact_set_ge_preserves_lt (fs : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts idx : Nat) (v : BitVec 64)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hidxLt : idx < fs.length) (hidxGe : nFacts * fstr ≤ idx)
    (hwfAll : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) :
    ∀ i, i < nFacts →
      decodeBnFact (fs.set idx v) nVars ss fstr i = decodeBnFact fs nVars ss fstr i ∧
      bnFactSlotsWf (fs.set idx v) nVars maxLimbs ss fstr i := by
  intro i hi
  have hiBnd : (i + 1) * fstr ≤ nFacts * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hiSucc : (i + 1) * fstr = i * fstr + fstr := Nat.succ_mul i fstr
  have heq : ∀ k, k < fstr → (fs.set idx v).getD (i * fstr + k) 0#64 =
      fs.getD (i * fstr + k) 0#64 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, List.length_set, show i * fstr + k < fs.length by omega,
      List.getElem?_eq_getElem, Option.getD_some,
      List.getElem_set_ne (show idx ≠ i * fstr + k by omega)]
  exact ⟨decodeBnFact_of_eq_region fs (fs.set idx v) nVars maxLimbs ss fstr i hss hfstr
      (by simp only [List.length_set]; omega) heq (hwfAll i hi),
    bnFactSlotsWf_of_eq_region fs (fs.set idx v) nVars maxLimbs ss fstr i hss hfstr
      (by simp only [List.length_set]; omega) heq (hwfAll i hi)⟩

public theorem sbnSlotWf_splice_cons (fs odiv : List (BitVec 64)) (kW : BitVec 64)
    (off maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hb : off + (1 + ss) ≤ fs.length)
    (ho : odiv.length = ss) (hwf : sbnSlotWf odiv 0 maxLimbs) :
    let fs' := fs.take off ++ (kW :: odiv) ++ fs.drop (off + (1 + ss))
    fs'.length = fs.length ∧ fs'.getD off 0#64 = kW ∧
    sbnSlotWf fs' (off + 1) maxLimbs ∧ decodeSbnAt fs' (off + 1) = decodeSbnAt odiv 0 := by
  intro fs'; have hy : (kW :: odiv).length = 1 + ss := by simp only [List.length_cons, ho]; omega
  let ws := fs.set off kW; have hwsLen : ws.length = fs.length := by simp only [ws, List.length_set]
  have heq : fs' = ws.take (off + 1) ++ odiv ++ ws.drop (off + 1 + ss) := by
    have htake : ws.take (off + 1) = fs.take off ++ [kW] := by
      apply List.ext_getElem
      · rw [List.length_take_of_le (by simp only [ws, List.length_set]; omega), List.length_append,
          List.length_take_of_le (by omega), List.length_singleton]
      · intro k hk1 _
        have hkl : k < off + 1 := by
          simp only [ws, List.length_take, List.length_set] at hk1; omega
        rw [List.getElem_take]; by_cases hlt : k < off
        · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
            List.getElem_set_ne (by omega)]
        · have heqK : k = off := by omega
          subst heqK; rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
          simp only [ws, List.length_take_of_le (show k ≤ fs.length by omega), Nat.sub_self,
            List.getElem_cons_zero, List.getElem_set_self]
    have hdrop : ws.drop (off + 1 + ss) = fs.drop (off + (1 + ss)) := by
      apply List.ext_getElem; · simp only [ws, List.length_drop, List.length_set]; omega
      · intro k _ _; simp only [ws, List.getElem_drop,
          List.getElem_set_ne (show off ≠ off + 1 + ss + k by omega)]; congr 1; omega
    dsimp only [fs']; rw [htake, hdrop]; simp only [List.append_assoc, List.cons_append,
      List.nil_append]
  exact ⟨list_splice_length fs (kW :: odiv) off (1 + ss) hb hy,
    by have h0 := list_splice_getD_mid fs (kW :: odiv) off (1 + ss) 0 hb hy (by omega)
       simpa only [fs', Nat.add_zero, List.getD_cons_zero] using h0,
    by rw [heq]; exact sbnSlotWf_splice_self ws odiv (off + 1) maxLimbs ss hss (by omega) ho hwf,
    by rw [heq]; exact decodeSbnAt_splice_self ws odiv (off + 1) maxLimbs ss hss (by omega) ho hwf⟩

private theorem bn_finish_slot_upd (fs0 fsF oSl' : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts s : Nat) (kW : BitVec 64) (valFn : Nat → Int)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hfoBnd : nFacts * fstr + 1 + (1 + s) * ss + ss ≤ fsF.length) (ho'Len : oSl'.length = ss)
    (hFPres : ∀ i, i < nFacts →
      decodeBnFact fsF nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i ∧
      bnFactSlotsWf fsF nVars maxLimbs ss fstr i)
    (hFk : fsF.getD (nFacts * fstr) 0#64 = kW)
    (hFslot0 : sbnSlotWf fsF (nFacts * fstr + 1) maxLimbs)
    (hFvals : ∀ u, u < s →
      sbnSlotWf fsF (nFacts * fstr + 1 + (1 + u) * ss) maxLimbs ∧
      decodeSbnAt fsF (nFacts * fstr + 1 + (1 + u) * ss) = valFn u)
    (hwf' : sbnSlotWf oSl' 0 maxLimbs) (hval' : decodeSbnAt oSl' 0 = valFn s) :
    let oOff := nFacts * fstr + 1 + (1 + s) * ss
    let fs' := fsF.take oOff ++ oSl' ++ fsF.drop (oOff + ss)
    (∀ i, i < nFacts →
      decodeBnFact fs' nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i ∧
      bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
    fs'.getD (nFacts * fstr) 0#64 = kW ∧
    sbnSlotWf fs' (nFacts * fstr + 1) maxLimbs ∧
    decodeSbnAt fs' (nFacts * fstr + 1) = decodeSbnAt fsF (nFacts * fstr + 1) ∧
    ∀ u, u < s + 1 →
      sbnSlotWf fs' (nFacts * fstr + 1 + (1 + u) * ss) maxLimbs ∧
      decodeSbnAt fs' (nFacts * fstr + 1 + (1 + u) * ss) = valFn u := by
  intro oOff fs'
  have hPres' := bnFact_splice_preserves_lt fsF oSl' nVars maxLimbs ss fstr
    nFacts oOff ss hssEq hfstrEq hfoBnd ho'Len (by omega) (fun i hi => (hFPres i hi).2)
  have h1ss : 1 * ss ≤ (1 + s) * ss := Nat.mul_le_mul_right ss (by omega)
  refine ⟨fun i hi => ⟨(hPres' i hi).1.trans (hFPres i hi).1, (hPres' i hi).2⟩,
    by rw [list_splice_getD_lt fsF oSl' oOff ss (nFacts * fstr) hfoBnd (by omega)]; exact hFk,
    sbnSlotWf_splice_disjoint fsF oSl' oOff ss (nFacts * fstr + 1) maxLimbs hfoBnd ho'Len
      (Or.inl (by omega)) hFslot0,
    decodeSbnAt_splice_disjoint fsF oSl' oOff ss (nFacts * fstr + 1) maxLimbs hfoBnd ho'Len
      (Or.inl (by omega)) hFslot0,
    fun u hu => ?_⟩
  by_cases heq : u = s
  · rw [heq]
    exact ⟨sbnSlotWf_splice_self fsF oSl' oOff maxLimbs ss hssEq hfoBnd ho'Len hwf',
      by rw [decodeSbnAt_splice_self fsF oSl' oOff maxLimbs ss hssEq hfoBnd ho'Len hwf', hval']⟩
  · have hlt : (1 + u) * ss + ss ≤ (1 + s) * ss := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ss (by omega)
    have hdisj : nFacts * fstr + 1 + (1 + u) * ss + maxLimbs + 2 ≤ oOff ∨
        oOff + ss ≤ nFacts * fstr + 1 + (1 + u) * ss := Or.inl (by omega)
    have ⟨hwfU, hvalU⟩ := hFvals u (by omega)
    exact ⟨sbnSlotWf_splice_disjoint fsF oSl' oOff ss _ maxLimbs hfoBnd ho'Len hdisj hwfU,
      by rw [decodeSbnAt_splice_disjoint fsF oSl' oOff ss _ maxLimbs hfoBnd ho'Len hdisj hwfU,
        hvalU]⟩

private theorem bnFactSlotsWf_of_parts (fs : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat)
    (h0 : sbnSlotWf fs (idx * fstr + 1) maxLimbs)
    (hs : ∀ u, u < nVars + 1 → sbnSlotWf fs (idx * fstr + 1 + (1 + u) * ss) maxLimbs) :
    bnFactSlotsWf fs nVars maxLimbs ss fstr idx := by
  intro k hk
  cases k with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero] using h0
  | succ u => rw [show (u + 1) * ss = (1 + u) * ss by rw [Nat.add_comm u 1]]; exact hs u (by omega)

private theorem bv64_eq1_of_or01 {r : BitVec 64} (h : r = 0#64 ∨ r = 1#64)
    (hne : liftCmp (fun {_} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 r 0#64 = false) :
    r = 1#64 := by
  rcases h with rfl | rfl
  · exact absurd hne (by decide)
  · rfl

public theorem bn_fbase_facts (cfg : BnStepCfg) (fs : List (BitVec 64)) (fid : BitVec 64)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) (hidLt : fid.toNat < cfg.nFacts) :
    fid.toNat * cfg.fstr + cfg.fstr ≤ fs.length ∧
    fid.toNat * cfg.fstr + cfg.fstr < 2 ^ 32 ∧
    (fid * cfg.fstrBv).toNat = fid.toNat * cfg.fstr ∧
    (fid * cfg.fstrBv * (8 : BitVec 64)).toNat = 8 * (fid.toNat * cfg.fstr) ∧
    fid.toNat * cfg.fstrBv.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = fid.toNat * cfg.fstr ∧
    ∀ h : fid.toNat * cfg.fstr < fs.length,
      (fs[fid.toNat * cfg.fstr]'h).toNat =
        (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind := by
  have hmfFstr := cfg.mfFstrLt; have hnfLt := cfg.nfLt; have hfstrBv := cfg.fstrBvEq
  have hb : fid.toNat * cfg.fstr + cfg.fstr ≤ fs.length := by
    rw [hfsLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.fstr (by omega)
  have hlt : fid.toNat * cfg.fstr + cfg.fstr < 2 ^ 32 := by omega
  have heq : (fid * cfg.fstrBv).toNat = fid.toNat * cfg.fstr := by
    rw [BitVec.toNat_mul, hfstrBv, Nat.mod_eq_of_lt (by omega)]
  have hm8 : (fid * cfg.fstrBv * (8 : BitVec 64)).toNat = 8 * (fid.toNat * cfg.fstr) := by
    rw [BitVec.toNat_mul, heq, show ((8 : BitVec 64)).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hdiv : fid.toNat * cfg.fstrBv.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
      fid.toNat * cfg.fstr := by
    rw [hfstrBv, Nat.mod_eq_of_lt (by omega), show 8 % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hb, hlt, heq, hm8, hdiv, fun h => by
    simp only [decodeBnFact, List.getD_eq_getElem?_getD, h, List.getElem?_eq_getElem,
      Option.getD_some]⟩

public theorem bn_dst_facts (cfg : BnStepCfg) (facts : BitVec 64) (fs : List (BitVec 64))
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) :
    cfg.nFacts * cfg.fstr + cfg.fstr ≤ fs.length ∧ cfg.nFacts * cfg.fstr + cfg.fstr < 2 ^ 32 ∧
    1 + cfg.ss ≤ cfg.fstr ∧ (cfg.nfBv * cfg.fstrBv).toNat = cfg.nFacts * cfg.fstr ∧
    (cfg.nfBv * cfg.fstrBv * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr) ∧
    ((cfg.nfBv * cfg.fstrBv + 1#64) * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr + 1) ∧
    ((cfg.nfBv * cfg.fstrBv + 2#64) * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr + 2) ∧
    facts + (cfg.nfBv * cfg.fstrBv) * 8#64 =
      facts + BitVec.ofNat 64 (8 * (cfg.nFacts * cfg.fstr)) := by
  have hmfFstr := cfg.mfFstrLt; have hnfLt := cfg.nfLt; have hfstrEq := cfg.fstrEq
  have hb : cfg.nFacts * cfg.fstr + cfg.fstr ≤ fs.length := by
    rw [hfsLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.fstr (by omega)
  have h1ss : 1 + cfg.ss ≤ cfg.fstr := by
    have : 1 * cfg.ss ≤ (cfg.nVars + 2) * cfg.ss := Nat.mul_le_mul_right cfg.ss (by omega); omega
  have hdstEq : (cfg.nfBv * cfg.fstrBv).toNat = cfg.nFacts * cfg.fstr := by
    rw [BitVec.toNat_mul, cfg.nfBvEq, cfg.fstrBvEq, Nat.mod_eq_of_lt (by omega)]
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hm0 : (cfg.nfBv * cfg.fstrBv * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr) := by
    rw [BitVec.toNat_mul, hdstEq, h8, Nat.mod_eq_of_lt (by omega)]; omega
  have hm1 : ((cfg.nfBv * cfg.fstrBv + 1#64) * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr + 1) := by
    rw [BitVec.toNat_mul, bv64_add_k_toNat _ 1 (by omega), hdstEq, h8, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm2 : ((cfg.nfBv * cfg.fstrBv + 2#64) * 8#64).toNat = 8 * (cfg.nFacts * cfg.fstr + 2) := by
    rw [BitVec.toNat_mul, bv64_add_k_toNat _ 2 (by omega), hdstEq, h8, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hb, by omega, h1ss, hdstEq, hm0, hm1, hm2, addr_mul8 facts _ _ hdstEq⟩

public theorem bn_tmp_split6_ex {tmp : BitVec 64} (cfg : BnStepCfg)
    {ts : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (htsLen : ts.length = 6 * (cfg.cap + 2)) (hm : (array64 tmp ts ⋆ R) m) :
    let t := cfg.cap + 2
    ∃ t0 t1 t2 t3 t4 t5 : List (BitVec 64),
      t0.length = t ∧ t1.length = t ∧ t2.length = t ∧
      t3.length = t ∧ t4.length = t ∧ t5.length = t ∧
      (array64 tmp t0 ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1 ⋆
       array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) t2 ⋆
       array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) t3 ⋆
       array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) t4 ⋆
       array64 (tmp + BitVec.ofNat 64 (8 * (5 * t))) t5 ⋆ R) m := by
  let t := cfg.cap + 2
  have ⟨p1, p2, p3, p4⟩ := bn_tmp_ptrs_eq tmp cfg.capBv cfg.cap cfg.capBvEq
  refine ⟨ts.take t, (ts.drop t).take t, (ts.drop (2 * t)).take t, (ts.drop (3 * t)).take t,
    (ts.drop (4 * t)).take t, ts.drop (5 * t), by simp only [t, List.length_take, htsLen]; omega,
    by simp only [t, List.length_take, List.length_drop, htsLen]; omega,
    by simp only [t, List.length_take, List.length_drop, htsLen]; omega,
    by simp only [t, List.length_take, List.length_drop, htsLen]; omega,
    by simp only [t, List.length_take, List.length_drop, htsLen]; omega,
    by simp only [t, List.length_drop, htsLen]; omega, ?_⟩
  rw [bn_tmp_split6 tmp ts t htsLen] at hm; rw [p1, p2, p3, p4]; exact fk_sep_tmp_split hm

public theorem bn_slice_acc_fact {facts acc pAcc pFact : BitVec 64} {fs as : List (BitVec 64)}
    {accOff astr fOff ss : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (haBnd : accOff + astr ≤ as.length) (hfBnd : fOff + ss ≤ fs.length)
    (haEq : pAcc = acc + BitVec.ofNat 64 (8 * accOff))
    (hfEq : pFact = facts + BitVec.ofNat 64 (8 * fOff))
    (hm : (array64 facts fs ⋆ array64 acc as ⋆ R) m) :
    (array64 pAcc ((as.drop accOff).take astr) ⋆ array64 pFact ((fs.drop fOff).take ss) ⋆
      (array64 acc (as.take accOff) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (accOff + astr))) (as.drop (accOff + astr)) ⋆
        array64 facts (fs.take fOff) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (fOff + ss))) (fs.drop (fOff + ss)) ⋆ R)) m := by
  rw [haEq, hfEq]; rw [array64_slice_out acc as accOff astr haBnd,
    array64_slice_out facts fs fOff ss hfBnd] at hm; exact fk_sep_slice_af hm

public theorem bn_splice_fact_rejoin_acc {facts acc pAcc pFact : BitVec 64}
    {fs as fSl' : List (BitVec 64)} {accOff astr fOff ss : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (haBnd : accOff + astr ≤ as.length) (hfBnd : fOff + ss ≤ fs.length) (hfLen : fSl'.length = ss)
    (haEq : pAcc = acc + BitVec.ofNat 64 (8 * accOff))
    (hfEq : pFact = facts + BitVec.ofNat 64 (8 * fOff))
    (hm : (array64 pAcc ((as.drop accOff).take astr) ⋆ array64 pFact fSl' ⋆
      (array64 acc (as.take accOff) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (accOff + astr))) (as.drop (accOff + astr)) ⋆
        array64 facts (fs.take fOff) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (fOff + ss))) (fs.drop (fOff + ss)) ⋆ R)) m) :
    (array64 facts (fs.take fOff ++ fSl' ++ fs.drop (fOff + ss)) ⋆ array64 acc as ⋆ R) m := by
  rw [haEq, hfEq] at hm
  rw [← array64_slice_in facts fs fSl' fOff ss hfBnd hfLen,
    array64_slice_out acc as accOff astr haBnd]; exact fk_sep_rejoin_f hm

private theorem bn_splice_acc_rejoin_fact {facts acc pAcc pFact : BitVec 64}
    {fs as accSl' : List (BitVec 64)} {accOff astr fOff ss : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (haBnd : accOff + astr ≤ as.length) (hfBnd : fOff + ss ≤ fs.length)
    (haLen : accSl'.length = astr) (haEq : pAcc = acc + BitVec.ofNat 64 (8 * accOff))
    (hfEq : pFact = facts + BitVec.ofNat 64 (8 * fOff))
    (hm : (array64 pAcc accSl' ⋆ array64 pFact ((fs.drop fOff).take ss) ⋆
      (array64 acc (as.take accOff) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (accOff + astr))) (as.drop (accOff + astr)) ⋆
        array64 facts (fs.take fOff) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (fOff + ss))) (fs.drop (fOff + ss)) ⋆ R)) m) :
    (array64 facts fs ⋆
      array64 acc (as.take accOff ++ accSl' ++ as.drop (accOff + astr)) ⋆ R) m := by
  rw [haEq, hfEq] at hm
  rw [← array64_slice_in acc as accSl' accOff astr haBnd haLen,
    array64_slice_out facts fs fOff ss hfBnd]; exact fk_sep_rejoin_f hm

public theorem bn_cert_hdr2 (cs ms1 : List (BitVec 64)) (cwords : BitVec 64)
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hms1Len : ms1.length = 16) (hoff1Le : (ms1.getD 10 0#64).toNat ≤ cs.length)
    (hnot : ¬ cwords.toNat < ((ms1[80 / 8]'(by omega)).toNat +
      BitVec.toNat (OfNat.ofNat 2 : BitVec 64)) % 2 ^ 64) :
    let off := (ms1.getD 10 0#64).toNat
    off + 2 ≤ cs.length ∧
    (ms1[80 / 8]'(by omega) * 8#64).toNat / 8 = off ∧
    ((ms1[80 / 8]'(by omega) + 1#64) * 8#64).toNat / 8 = off + 1 ∧
    (ms1[80 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off ∧
    ((ms1[80 / 8]'(by omega)).toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off + 1 := by
  have h10 : ms1[80 / 8]'(by omega) = ms1.getD 10 0#64 :=
    (getD0_eq_getElem ms1 10 (by omega)).symm
  have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
  rw [h2, h10] at hnot
  have hlt : (ms1.getD 10 0#64).toNat < 2 ^ 58 := by omega
  have hmv := bv_mul8_div8 (x := ms1.getD 10 0#64) rfl hlt
  exact ⟨by omega, by rw [h10]; exact hmv.1, by rw [h10]; exact hmv.2.2.1,
    by rw [h10]; exact hmv.2.1, by rw [h10]; exact nat_add_k_mul8_div8 _ 1 (by omega)⟩

public theorem bn_tmp_rejoin_of_split6 {tmp : BitVec 64} (cfg : BnStepCfg)
    {t0 t1 t2 t3 t4 t5 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : t0.length = cfg.cap + 2) (h1 : t1.length = cfg.cap + 2) (h2 : t2.length = cfg.cap + 2)
    (h3 : t3.length = cfg.cap + 2) (h4 : t4.length = cfg.cap + 2) (h5 : t5.length = cfg.cap + 2)
    (hm : ((array64 tmp t0 ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1 ⋆
      array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) t2 ⋆
      array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) t3 ⋆
      array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) t4 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (5 * (cfg.cap + 2)))) t5) ⋆ R) m) :
    ∃ ts' : List (BitVec 64), ts'.length = 6 * (cfg.cap + 2) ∧ (array64 tmp ts' ⋆ R) m := by
  have ⟨p1, p2, p3, p4⟩ := bn_tmp_ptrs_eq tmp cfg.capBv cfg.cap cfg.capBvEq
  rw [p1, p2, p3, p4, bn_tmp_join6 tmp t0 t1 t2 t3 t4 t5 (cfg.cap + 2) h0 h1 h2 h3 h4 h5] at hm
  exact ⟨t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5,
    by simp only [List.length_append, h0, h1, h2, h3, h4, h5]; omega, hm⟩

/-! ## 2. Shared C0 `Expr` Abbreviations & Loop / Call Helpers -/

public abbrev eOp (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun p => k p.fst

public abbrev eCmp (o : CmpOp) (a b : Arg Val i64)
    (k : Bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 Ty.bool rfl, args := (a, b, ()) }
    fun p => k p.fst

public abbrev ePtrAdd (base : BitVec 64) (idx : Arg Val i64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  eOp (.mul i64) idx (Arg.imm 8) fun off => eOp (.add i64) (Arg.var base) (Arg.var off) k

public abbrev eLoad (base : BitVec 64) (idx : Arg Val i64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  ePtrAdd base idx fun p => Expr.load i64 (Arg.var p) k

public abbrev eStore (base : BitVec 64) (idx val : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  ePtrAdd base idx fun p => Expr.store (t := i64) val (Arg.var p) k

public abbrev eRet0 : Expr Val Cont [i64] := Expr.ret (Arg.imm (t := i64) 0, ())

public theorem wp_eq0_jnz {Γ : Env} {Q : Post [i64]} {X : XPost}
    {a : BitVec 64} {t e : Expr Val Cont [i64]} {m : Mem 64} (h01 : a = 0#64 ∨ a = 1#64)
    (ht : a = 0#64 → wp Γ Q X t m) (hf : a = 1#64 → wp Γ Q X e m) :
    wp Γ Q X (eCmp .eq (Arg.var a) (Arg.imm 0) fun c => Expr.jnz (Arg.var c) t e) m := by
  refine ⟨fun h => ht ?_, fun h => hf (bv64_eq1_of_or01 h01 h)⟩
  rcases h01 with rfl | rfl
  · rfl
  · simp only [liftCmp, CmpOp.evalBits] at h; exact absurd h (by decide)

public abbrev factSlotAddrE (facts baseBv s ssBv : BitVec 64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  ePtrAdd facts (Arg.var baseBv) fun p1 => ePtrAdd p1 (Arg.imm 1) fun p2 =>
  eOp (.add i64) (Arg.imm 1) (Arg.var s) fun p3 =>
  eOp (.mul i64) (Arg.var p3) (Arg.var ssBv) fun p4 => ePtrAdd p2 (Arg.var p4) k

public abbrev accSlotAddrE (acc s astrBv : BitVec 64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  eOp (.mul i64) (Arg.var s) (Arg.var astrBv) fun p1 => ePtrAdd acc (Arg.var p1) k

public abbrev sbnMulAccLoopE (facts acc wSlot tmp0 tmp1 fbaseBv : BitVec 64) (cfg : BnStepCfg)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun ps =>
      eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
      Expr.jnz (Arg.var c)
        (factSlotAddrE facts fbaseBv ps.fst cfg.ssBv fun aslot =>
          accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_mul_acc"
              (Arg.var pAcc, Arg.var wSlot, Arg.var aslot, Arg.var tmp0, Arg.var tmp1,
               Arg.var cfg.capBv, ()) fun pOk =>
            eCmp .eq (Arg.var pOk.fst) (Arg.imm 0) fun ok0 =>
            Expr.jnz (Arg.var ok0) eRet0
              (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                Expr.jump Js.fst (Arg.var s1, ()))) exitExpr) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public abbrev readIdAndWE (cert cwords mPtr wSlot : BitVec 64) (cfg : BnStepCfg)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  eLoad mPtr (Arg.imm 10) fun curOff =>
  eCmp .uge (Arg.var curOff) (Arg.var cwords) fun ge =>
  Expr.jnz (Arg.var ge) eRet0
    (eLoad cert (Arg.var curOff) fun fid =>
      ePtrAdd mPtr (Arg.imm 10) fun pm =>
      eOp (.add i64) (Arg.var curOff) (Arg.imm 1) fun off1 =>
      Expr.store (t := i64) (Arg.var off1) (Arg.var pm)
      (eCmp .uge (Arg.var fid) (Arg.var cfg.nfBv) fun badId =>
      Expr.jnz (Arg.var badId) eRet0
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
          (Arg.var cert, Arg.var cwords, Arg.var mPtr, Arg.var wSlot, Arg.var cfg.mlBv, ())
          fun pRd =>
        eCmp .eq (Arg.var pRd.fst) (Arg.imm 0) fun rd0 =>
        Expr.jnz (Arg.var rd0) eRet0 (k fid))))

public abbrev metaWriteNf1Ret1E (mPtr nfBv : BitVec 64) : Expr Val Cont [i64] :=
  ePtrAdd mPtr (Arg.imm 1) fun pm =>
  eOp (.add i64) (Arg.var nfBv) (Arg.imm 1) fun nf1 =>
  Expr.store (t := i64) (Arg.var nf1) (Arg.var pm) (Expr.ret (Arg.imm (t := i64) 1, ()))

@[expose] public def dvdCheckInnerE (pFd tmp0 tmp1 dSlot wSlot qSlot dnBv : BitVec 64)
    (Jchk : Cont []) : Expr Val Cont [i64] :=
  eLoad pFd (Arg.imm 0) fun fd0 => eCmp .ne (Arg.var fd0) (Arg.imm 0) fun c0 =>
  Expr.jnz (Arg.var c0) eRet0
    (eLoad pFd (Arg.imm 1) fun fd1 => eCmp .eq (Arg.var fd1) (Arg.imm 0) fun c1 =>
    Expr.jnz (Arg.var c1) eRet0
      (eLoad qSlot (Arg.imm 0) fun q0 => eCmp .ne (Arg.var q0) (Arg.imm 0) fun c2 =>
      Expr.jnz (Arg.var c2) eRet0
        (ePtrAdd wSlot (Arg.imm 2) fun w2 => eLoad wSlot (Arg.imm 1) fun wn =>
        ePtrAdd pFd (Arg.imm 2) fun fd2 => eLoad pFd (Arg.imm 1) fun fdn =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
          (Arg.var w2, Arg.var wn, Arg.var fd2, Arg.var fdn, Arg.var tmp0, ()) fun pLn =>
        ePtrAdd qSlot (Arg.imm 2) fun q2 => eLoad qSlot (Arg.imm 1) fun qn =>
        ePtrAdd dSlot (Arg.imm 2) fun d2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
          (Arg.var q2, Arg.var qn, Arg.var d2, Arg.var dnBv, Arg.var tmp1, ()) fun pRn =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
          (Arg.var tmp0, Arg.var pLn.fst, Arg.var tmp1, Arg.var pRn.fst, ()) fun pCmp =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm (t := i32) 0, ()) }
          fun pZ =>
        eCmp .ne (Arg.var pCmp.fst) (Arg.var pZ.fst) fun pNe =>
        Expr.jnz (Arg.var pNe) eRet0 (Expr.jump Jchk ()))))

public abbrev dvdCheckE (facts tmp0 tmp1 dSlot wSlot qSlot fbaseBv dnBv : BitVec 64)
    (Jchk : Cont []) : Expr Val Cont [i64] :=
  ePtrAdd facts (Arg.var fbaseBv) fun pf => ePtrAdd pf (Arg.imm 1) fun pFd =>
  dvdCheckInnerE pFd tmp0 tmp1 dSlot wSlot qSlot dnBv Jchk

public theorem accBn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (cfg : BnStepCfg) {exitExpr : Expr Val Cont [i64]}
    (hasLen : as.length = (cfg.nVars + 1) * cfg.astr) (hm : (array64 acc as ⋆ R) m)
    (hExit : ∀ (asZ : List (BitVec 64)) (mZ : Mem 64),
      asZ.length = as.length → (array64 acc asZ ⋆ R) mZ →
      (∀ u, u < cfg.nVars + 1 →
        accBnWf asZ (u * cfg.astr) cfg.cap ∧ accBnVal asZ (u * cfg.astr) cfg.cap = 0) →
      wp Γ Q X exitExpr mZ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js0 => Blocks.cons (fun ps0 =>
          eCmp .ult (Arg.var ps0.fst) (Arg.var cfg.nslotsBv) fun c =>
          Expr.jnz (Arg.var c)
            (eOp (.mul i64) (Arg.var ps0.fst) (Arg.var cfg.astrBv) fun p1 =>
              eStore acc (Arg.var p1) (Arg.imm 0)
                (eOp (.mul i64) (Arg.var ps0.fst) (Arg.var cfg.astrBv) fun p4 =>
                  eOp (.add i64) (Arg.var p4) (Arg.var cfg.capBv) fun p5 =>
                  eOp (.add i64) (Arg.var p5) (Arg.imm 1) fun p6 =>
                  eStore acc (Arg.var p6) (Arg.imm 0)
                    (eOp (.add i64) (Arg.var ps0.fst) (Arg.imm 1) fun p9 =>
                      Expr.jump Js0.fst (Arg.var p9, ())))) exitExpr) Blocks.nil)
        fun Js0 => Expr.jump Js0.fst (Arg.imm 0, ())) m := by
  have hastrEq := cfg.astrEq; have htotLt := cfg.nvAstrLt
  let I_z : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s0, ()⟩ mZ =>
    ∃ asZ : List (BitVec 64), asZ.length = as.length ∧ (array64 acc asZ ⋆ R) mZ ∧
      s0.toNat ≤ cfg.nVars + 1 ∧
      ∀ u, u < s0.toNat →
        asZ.getD (u * cfg.astr) 0#64 = 0#64 ∧ asZ.getD (u * cfg.astr + cfg.cap + 1) 0#64 = 0#64
  dsimp only [eOp, eCmp, ePtrAdd, eStore]
  refine wp_while_record_mem id (fun p => (cfg.nVars + 1) - p.1.toNat) I_z
    (fun Js0 hJs0 => hJs0 (0#64, ()) m ⟨as, rfl, hm, Nat.zero_le _,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Js0 ⟨s0, ⟨⟩⟩ mZ ⟨asZ, hasZLen, hmZ, hs0Le, hzDone⟩ hZRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := s0) (fun hs0Cond => ?_) (fun hs0NotCond => ?_)
  · have hnvLe := cfg.nvLe
    have hs0Lt : s0.toNat < cfg.nVars + 1 := by have := cfg.nslotsEq; omega
    have hsaBnd : s0.toNat * cfg.astr + cfg.astr ≤ asZ.length := by
      rw [hasZLen, hasLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.astr (by omega)
    have hsaLt : s0.toNat * cfg.astr < 2 ^ 21 := by omega
    have hsaEq : (s0 * cfg.astrBv).toNat = s0.toNat * cfg.astr := by
      rw [BitVec.toNat_mul, cfg.astrBvEq, Nat.mod_eq_of_lt (by omega)]
    have hcl := cfg.capLe; have hcb := cfg.capBvEq
    have hs01 : (s0 + 1#64).toNat = s0.toNat + 1 := bv64_add1_toNat s0 (by omega)
    have hidx0 : s0.toNat * cfg.astrBv.toNat = s0.toNat * cfg.astr := by rw [cfg.astrBvEq]
    have hidx1 : cfg.capBv.toNat + s0.toNat * cfg.astr + 1 =
        s0.toNat * cfg.astr + cfg.cap + 1 := by rw [hcb]; omega
    sym =>
      fsteps
      · tactic =>
          rw [show (s0 + 1).toNat = s0.toNat + 1 from hs01]
          exact Nat.sub_lt_sub_left hs0Lt (Nat.lt_succ_self _)
      · tactic =>
          rename_i m1 a1 a1Eq ha1 hm1 m2 a2 a2Eq ha2 hm2
          have ha2Eq : a2 = (asZ.set (s0.toNat * cfg.astr) 0#64).set
              (s0.toNat * cfg.astr + cfg.cap + 1) 0#64 := by rw [a2Eq, a1Eq, hidx0, hidx1]
          refine ⟨a2, by wnf_omega, hm2, hs01 ▸ hs0Lt, fun u hu => ?_⟩
          have hu' : u < s0.toNat + 1 := hs01 ▸ hu
          by_cases heq : u = s0.toNat
          · rw [heq, ha2Eq]
            have hlt0 : s0.toNat * cfg.astr < asZ.length := by wnf_omega
            have hlt1 : s0.toNat * cfg.astr + cfg.cap + 1 < asZ.length := by wnf_omega
            exact ⟨by rw [getD0_set_ne _ _ _ _ (by wnf_omega), getD0_set_self _ _ _ hlt0],
              by rw [getD0_set_self _ _ _ (by simp only [List.length_set]; exact hlt1)]⟩
          · have huBnd : (u + 1) * cfg.astr ≤ s0.toNat * cfg.astr :=
              Nat.mul_le_mul_right cfg.astr (by wnf_omega)
            have huSucc : (u + 1) * cfg.astr = u * cfg.astr + cfg.astr := Nat.succ_mul u cfg.astr
            have ⟨h0u, h1u⟩ := hzDone u (by wnf_omega); rw [ha2Eq]
            have hneA : s0.toNat * cfg.astr + cfg.cap + 1 ≠ u * cfg.astr := by wnf_omega
            have hneB : s0.toNat * cfg.astr ≠ u * cfg.astr := by wnf_omega
            have hneC : s0.toNat * cfg.astr + cfg.cap + 1 ≠ u * cfg.astr + cfg.cap + 1 := by
              wnf_omega
            have hneD : s0.toNat * cfg.astr ≠ u * cfg.astr + cfg.cap + 1 := by wnf_omega
            exact ⟨by
                rw [getD0_set_ne _ _ _ _ hneA.symm, getD0_set_ne _ _ _ _ hneB.symm]; exact h0u,
              by rw [getD0_set_ne _ _ _ _ hneC.symm, getD0_set_ne _ _ _ _ hneD.symm]; exact h1u⟩
  · have hs0Eq : s0.toNat = cfg.nVars + 1 := by have := cfg.nslotsEq; wnf_omega
    refine hExit asZ mZ hasZLen hmZ fun u hu => ?_
    have huBnd : u * cfg.astr + 2 * (cfg.cap + 1) ≤ asZ.length := by
      rw [hasZLen, hasLen, ← hastrEq, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right cfg.astr (by omega)
    have ⟨h0u, h1u⟩ := hzDone u (by omega)
    exact accBnWf_zero_slot asZ (u * cfg.astr) cfg.cap huBnd h0u h1u

public theorem sbn_mul_acc_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    {facts acc wSlot tmp0 tmp1 : BitVec 64} {fs as wXs t0 t1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (cfg : BnStepCfg) {fid : Nat}
    {fbaseBv : BitVec 64} {exitExpr : Expr Val Cont [i64]}
    (hasLen : as.length = (cfg.nVars + 1) * cfg.astr)
    (hfbaseEq : fbaseBv.toNat = fid * cfg.fstr)
    (hfbaseBnd : fid * cfg.fstr + cfg.fstr ≤ fs.length)
    (_hfbaseLt : fid * cfg.fstr + cfg.fstr < 2 ^ 32)
    (hwLen : wXs.length = cfg.cap + 2) (ht0Len : t0.length = cfg.cap + 2)
    (ht1Len : t1.length = cfg.cap + 2)
    (hwWf : sbnSlotWf wXs 0 cfg.maxLimbs)
    (hfWf : bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr fid)
    (hAccWf : ∀ u, u < cfg.nVars + 1 → accBnWf as (u * cfg.astr) cfg.cap)
    (hm : (array64 facts fs ⋆ array64 acc as ⋆ array64 wSlot wXs ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ R) m)
    (hFail : ∀ (as' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      as'.length = as.length → t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 acc as' ⋆ array64 wSlot wXs ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ (asS t0S t1S : List (BitVec 64)) (mS : Mem 64),
      asS.length = as.length → t0S.length = cfg.cap + 2 → t1S.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 acc asS ⋆ array64 wSlot wXs ⋆
        array64 tmp0 t0S ⋆ array64 tmp1 t1S ⋆ R) mS →
      (∀ u, u < cfg.nVars + 1 → accBnWf asS (u * cfg.astr) cfg.cap) →
      (∀ u, u < cfg.nVars + 1 →
        accBnVal asS (u * cfg.astr) cfg.cap = accBnVal as (u * cfg.astr) cfg.cap +
          decodeSbnAt wXs 0 * decodeSbnAt fs (fid * cfg.fstr + 1 + (1 + u) * cfg.ss)) →
      wp Γ Q X exitExpr mS) :
    wp Γ Q X (sbnMulAccLoopE facts acc wSlot tmp0 tmp1 fbaseBv cfg exitExpr) m := by
  have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hssEq := cfg.ssEq
  have hfstrEq := cfg.fstrEq; have hcapEq := cfg.capEq; have hastrEq := cfg.astrEq
  let I_s : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s, ()⟩ mS =>
    ∃ (asS t0S t1S : List (BitVec 64)),
      asS.length = as.length ∧ t0S.length = cfg.cap + 2 ∧ t1S.length = cfg.cap + 2 ∧
      (array64 facts fs ⋆ array64 acc asS ⋆ array64 wSlot wXs ⋆
        array64 tmp0 t0S ⋆ array64 tmp1 t1S ⋆ R) mS ∧ s.toNat ≤ cfg.nVars + 1 ∧
      (∀ u, u < cfg.nVars + 1 → accBnWf asS (u * cfg.astr) cfg.cap) ∧
      (∀ u, u < s.toNat → accBnVal asS (u * cfg.astr) cfg.cap = accBnVal as (u * cfg.astr) cfg.cap +
        decodeSbnAt wXs 0 * decodeSbnAt fs (fid * cfg.fstr + 1 + (1 + u) * cfg.ss)) ∧
      (∀ u, s.toNat ≤ u → u < cfg.nVars + 1 →
        accBnVal asS (u * cfg.astr) cfg.cap = accBnVal as (u * cfg.astr) cfg.cap)
  dsimp only [sbnMulAccLoopE, eOp, eCmp, eRet0]
  refine wp_while_record_mem id (fun p => (cfg.nVars + 1) - p.1.toNat) I_s
    (fun Js hJs => hJs (0#64, ()) m ⟨as, t0, t1, rfl, ht0Len, ht1Len, hm, Nat.zero_le _, hAccWf,
      fun _ hu => absurd hu (Nat.not_lt_zero _), fun _ _ _ => rfl⟩) ?_
  rintro Js ⟨s, ⟨⟩⟩ mS ⟨asS, t0S, t1S, hasSLen, ht0S, ht1S, hmS, hsLe, hSWf, hSdone, hSrest⟩ hSRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := s) (fun hsCond => ?_) (fun hsNotCond => ?_)
  · have hnvLe := cfg.nvLe
    have hsLt : s.toNat < cfg.nVars + 1 := by have := cfg.nslotsEq; omega
    have hsaBnd : s.toNat * cfg.astr + cfg.astr ≤ asS.length := by
      rw [hasSLen, hasLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.astr (by omega)
    have h1sMul : (1 + s.toNat) * cfg.ss + cfg.ss ≤ (cfg.nVars + 2) * cfg.ss := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.ss (by omega)
    have hfaBnd : fid * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss + cfg.ss ≤ fs.length := by omega
    have haccAddr := bn_acc_ptr_eq acc s cfg.astrBv cfg.nVars cfg.astr cfg.nvLe cfg.astrLe
      cfg.astrBvEq hsLt
    have haAddr := bn_fact_slot_ptr_eq facts fbaseBv s cfg.ssBv cfg.nVars cfg.ss (fid * cfg.fstr)
      cfg.nvLe cfg.ssLe cfg.ssBvEq hfbaseEq hsLt
    dsimp only [factSlotAddrE, accSlotAddrE, eOp, ePtrAdd]
    sym =>
      fsteps
      · tactic =>
          apply wp_call_of_spec; apply hMulAcc
          dsimp only [sbnMulAccSpec, vals, Tup.map]; simp only [arg_val_var]
          let accOff := s.toNat * cfg.astr; let aOff := fid * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
          let accSl := (asS.drop accOff).take cfg.astr; let aSl := (fs.drop aOff).take cfg.ss
          have haccSlLen : accSl.length = cfg.astr := by
            simp only [accSl, List.length_take, List.length_drop]; wnf_omega
          have haSlLen : aSl.length = cfg.ss := by
            simp only [aSl, List.length_take, List.length_drop]; wnf_omega
          have hmSplit := bn_slice_acc_fact (m := mS)
            (R := array64 wSlot wXs ⋆ array64 tmp0 t0S ⋆ array64 tmp1 t1S ⋆ R)
            hsaBnd hfaBnd haccAddr haAddr (fk_sep_ma_in hmS)
          clear hmS
          have hcapBv := cfg.capBvEq
          have hAccSlWf : accBnWf accSl 0 cfg.capBv.toNat := by
            rw [hcapBv]
            exact accBnWf_slice_of asS accOff cfg.cap cfg.astr hastrEq hsaBnd (hSWf s.toNat hsLt)
          refine ⟨accSl, wXs, aSl, t0S, t1S, cfg.maxLimbs, _, hmlPos, hmlLe, by wnf_omega,
            hAccSlWf, hwWf, sbnSlotWf_slice_of fs aOff cfg.maxLimbs cfg.ss hssEq hfaBnd
              (hfWf (1 + s.toNat) (by wnf_omega)),
            by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega,
            by wnf_omega, fk_sep_ma_c hmSplit, ?_⟩
          intro ret accSl' t0' t1' m' hret haccSl'Len ht0' ht1' hm' hok
          let as' := asS.take accOff ++ accSl' ++ asS.drop (accOff + cfg.astr)
          have has'Len : as'.length = asS.length :=
            list_splice_length asS accSl' accOff cfg.astr hsaBnd (by wnf_omega)
          have hmRe := bn_splice_acc_rejoin_fact (m := m') (accSl' := accSl')
            (R := array64 wSlot wXs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R)
            hsaBnd hfaBnd (by wnf_omega) haccAddr haAddr (fk_sep_ma_back hm')
          clear hm'
          refine wp_eq0_jnz hret
            (fun _ => hFail as' t0' t1' m' (by wnf_omega) (by wnf_omega)
              (by wnf_omega) (fk_sep_ma_out hmRe))
            fun hret1 => ?_
          have ⟨hwf', hval'⟩ := hok hret1; rw [hcapBv] at hwf' hval'
          have hvalSelf : accBnVal as' accOff cfg.cap = accBnVal asS accOff cfg.cap +
              decodeSbnAt wXs 0 * decodeSbnAt fs aOff := by
            rw [accBnVal_splice_self asS accSl' accOff cfg.cap cfg.astr hastrEq hsaBnd
                (by wnf_omega) hwf', hval',
              accBnVal_slice asS accOff cfg.cap cfg.astr hastrEq hsaBnd
                (hSWf s.toNat hsLt),
              decodeSbnAt_slice fs aOff cfg.maxLimbs cfg.ss hssEq hfaBnd
                (hfWf (1 + s.toNat) (by wnf_omega)).2.2.1]
          have hdisj : ∀ u, u ≠ s.toNat → u * cfg.astr + 2 * (cfg.cap + 1) ≤ accOff ∨
              accOff + cfg.astr ≤ u * cfg.astr := fun u hneU => by
            by_cases hlt : u < s.toNat
            · left; rw [← hastrEq, ← Nat.succ_mul]
              exact Nat.mul_le_mul_right cfg.astr (by wnf_omega)
            · right; dsimp only [accOff]; rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right cfg.astr (by wnf_omega)
          have hs1 : (s + 1#64).toNat = s.toNat + 1 := bv64_add1_toNat s (by wnf_omega)
          change Js (s + 1#64, ()) m'
          refine hSRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
            ⟨as', t0', t1', by wnf_omega, by wnf_omega, by wnf_omega,
              fk_sep_ma_out hmRe, hs1 ▸ hsLt, ?_, ?_, ?_⟩
          · intro u hu; by_cases heq : u = s.toNat
            · rw [heq]; exact accBnWf_splice_self asS accSl' accOff cfg.cap cfg.astr hastrEq
                hsaBnd (by wnf_omega) hwf'
            · exact accBnWf_splice_disjoint asS accSl' accOff cfg.astr (u * cfg.astr) cfg.cap
                hsaBnd (by wnf_omega) (hdisj u heq) (hSWf u hu)
          · intro u hu; have hu' : u < s.toNat + 1 := hs1 ▸ hu
            by_cases heq : u = s.toNat
            · rw [heq, hvalSelf, hSrest s.toNat (le_refl _) hsLt]
            · rw [accBnVal_splice_disjoint asS accSl' accOff cfg.astr (u * cfg.astr) cfg.cap
                  hsaBnd (by wnf_omega) (hdisj u heq) (hSWf u (by wnf_omega))]
              exact hSdone u (by wnf_omega)
          · intro u hge hu; have hge' : s.toNat + 1 ≤ u := hs1 ▸ hge
            rw [accBnVal_splice_disjoint asS accSl' accOff cfg.astr (u * cfg.astr) cfg.cap
                hsaBnd (by wnf_omega) (hdisj u (by wnf_omega)) (hSWf u hu)]
            exact hSrest u (by wnf_omega) hu
  · have hsEq : s.toNat = cfg.nVars + 1 := by have := cfg.nslotsEq; wnf_omega
    exact hExit asS t0S t1S mS hasSLen ht0S ht1S hmS hSWf (fun u hu => hSdone u (by omega))

public theorem sbn_finish_slot_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    {facts acc tmp0 : BitVec 64} {fsF asJ t0F : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64}
    (cfg : BnStepCfg) {oOff : Nat} {s pOslot : BitVec 64}
    {k : BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hasJLen : asJ.length = (cfg.nVars + 1) * cfg.astr) (ht0FLen : t0F.length = cfg.cap + 2)
    (hfoBnd : oOff + cfg.ss ≤ fsF.length) (hsLt : s.toNat < cfg.nVars + 1)
    (hoAddr : pOslot = facts + BitVec.ofNat 64 (8 * oOff))
    (hAccWf : accBnWf asJ (s.toNat * cfg.astr) cfg.cap)
    (hmF : (array64 facts fsF ⋆ array64 acc asJ ⋆ array64 tmp0 t0F ⋆ R) mF)
    (hCont : ∀ (ret : BitVec 64) (oSl' t0' : List (BitVec 64)) (m' : Mem 64),
      (ret = 0#64 ∨ ret = 1#64) → oSl'.length = cfg.ss → t0'.length = cfg.cap + 2 →
      (array64 facts (fsF.take oOff ++ oSl' ++ fsF.drop (oOff + cfg.ss)) ⋆
        array64 acc asJ ⋆ array64 tmp0 t0' ⋆ R) m' →
      (ret = 1#64 → sbnSlotWf oSl' 0 cfg.maxLimbs ∧
        decodeSbnAt oSl' 0 = accBnVal asJ (s.toNat * cfg.astr) cfg.cap) →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (accSlotAddrE acc s cfg.astrBv fun pAcc =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish"
        (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0, Arg.var cfg.capBv, Arg.var cfg.mlBv, ()) k)
      mF := by
  have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hssEq := cfg.ssEq
  have hcapEq := cfg.capEq; have hastrEq := cfg.astrEq
  have hcapBv := cfg.capBvEq; have hmlBv := cfg.mlBvEq
  have hsaBnd : s.toNat * cfg.astr + cfg.astr ≤ asJ.length := by
    rw [hasJLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.astr (by omega)
  have haccAddr := bn_acc_ptr_eq acc s cfg.astrBv cfg.nVars cfg.astr cfg.nvLe cfg.astrLe
    cfg.astrBvEq hsLt
  let accOff := s.toNat * cfg.astr; let accSl := (asJ.drop accOff).take cfg.astr
  let oSl := (fsF.drop oOff).take cfg.ss
  have haccSlLen : accSl.length = cfg.astr := by
    simp only [accSl, List.length_take, List.length_drop]; omega
  have hoSlLen : oSl.length = cfg.ss := by
    simp only [oSl, List.length_take, List.length_drop]; omega
  dsimp only [accSlotAddrE, eOp, ePtrAdd]
  sym =>
    fsteps
    · tactic =>
        apply wp_call_of_spec; apply hFin
        dsimp only [sbnFinishSpec, vals, Tup.map]; simp only [arg_val_var]
        have hmSplit := bn_slice_acc_fact (m := mF) (R := array64 tmp0 t0F ⋆ R)
          hsaBnd hfoBnd haccAddr hoAddr (fk_sep_fin_in hmF)
        clear hmF
        have hAccSlWf : accBnWf accSl 0 cfg.capBv.toNat := by
          rw [hcapBv]; exact accBnWf_slice_of asJ accOff cfg.cap cfg.astr hastrEq hsaBnd hAccWf
        refine ⟨accSl, oSl, t0F, _, by wnf_omega, by wnf_omega, by wnf_omega, hAccSlWf,
          by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega,
          fk_sep_fin_c hmSplit, ?_⟩
        intro ret oSl' t0' m' hret hoSl'Len ht0' hm' hok
        have hmRe := bn_splice_fact_rejoin_acc (m := m') (fSl' := oSl') (R := array64 tmp0 t0' ⋆ R)
          hsaBnd hfoBnd (by wnf_omega) haccAddr hoAddr (fk_sep_fin_back hm')
        refine hCont ret oSl' t0' m' hret (by wnf_omega) (by wnf_omega)
          (fk_sep_fin_out hmRe) fun h1 => ?_
        have ⟨hwf', hval'⟩ := hok h1
        rw [hmlBv] at hwf'
        rw [hcapBv, accBnVal_slice asJ accOff cfg.cap cfg.astr hastrEq hsaBnd hAccWf] at hval'
        exact ⟨hwf', hval'⟩

public theorem bn_outer_j_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRead : Γ.Has "sbn_read" sbnReadSpec)
    {cert cwords mPtr facts acc tmp0 tmp1 wSlot qSlot : BitVec 64}
    {cs ms ms0 fs as t0 t1 w0 q0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (cfg : BnStepCfg) {off0 : Nat} {kBv : BitVec 64}
    (SemInv : List (BitVec 64) → Prop)
    {bodyE : Tup Cont [[i64]] → Tup Val [i64] → BitVec 64 → Expr Val Cont [i64]}
    {exitExpr : Expr Val Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (_hasLen : as.length = (cfg.nVars + 1) * cfg.astr) (hms0Len : ms0.length = 16)
    (hms0Pres : ∀ idx, idx < 16 → idx ≠ 10 → ms0.getD idx 0#64 = ms.getD idx 0#64)
    (hoff0Ge : off0 ≤ (ms0.getD 10 0#64).toNat) (hoff0Le : (ms0.getD 10 0#64).toNat ≤ cs.length)
    (ht0Len : t0.length = cfg.cap + 2) (ht1Len : t1.length = cfg.cap + 2)
    (hw0Len : w0.length = cfg.cap + 2) (hq0Len : q0.length = cfg.cap + 2)
    (hAccWf0 : ∀ u, u < cfg.nVars + 1 → accBnWf as (u * cfg.astr) cfg.cap) (hInv0 : SemInv as)
    (hm : (array64 cert cs ⋆ array64 mPtr ms0 ⋆ array64 facts fs ⋆ array64 acc as ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 wSlot w0 ⋆ array64 qSlot q0 ⋆ R) m)
    (hFail : ∀ (ms' as' t0' t1' w' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → as'.length = as.length → t0'.length = cfg.cap + 2 →
      t1'.length = cfg.cap + 2 → w'.length = cfg.cap + 2 → q'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs ⋆ array64 acc as' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 wSlot w' ⋆ array64 qSlot q' ⋆ R) m' →
      Q (0#64, ()) m')
    (hStep : ∀ (Jj : Cont [i64]) (j fid : BitVec 64)
      (ms2 asJ t0J t1J wXs' qJ : List (BitVec 64)) (m2 : Mem 64),
      j.toNat < kBv.toNat → fid.toNat < cfg.nFacts → ms2.length = 16 → asJ.length = as.length →
      t0J.length = cfg.cap + 2 → t1J.length = cfg.cap + 2 → wXs'.length = cfg.cap + 2 →
      qJ.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
        array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 wSlot wXs' ⋆ array64 qSlot qJ ⋆ R) m2 →
      (∀ idx, idx < 16 → idx ≠ 10 → ms2.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (ms2.getD 10 0#64).toNat → (ms2.getD 10 0#64).toNat ≤ cs.length →
      sbnSlotWf wXs' 0 cfg.maxLimbs →
      (∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap) → SemInv asJ →
      (∀ (msN asN t0N t1N wN qN : List (BitVec 64)) (mN : Mem 64),
        msN.length = 16 → asN.length = as.length → t0N.length = cfg.cap + 2 →
        t1N.length = cfg.cap + 2 → wN.length = cfg.cap + 2 → qN.length = cfg.cap + 2 →
        (array64 cert cs ⋆ array64 mPtr msN ⋆ array64 facts fs ⋆ array64 acc asN ⋆
          array64 tmp0 t0N ⋆ array64 tmp1 t1N ⋆ array64 wSlot wN ⋆ array64 qSlot qN ⋆ R) mN →
        (∀ idx, idx < 16 → idx ≠ 10 → msN.getD idx 0#64 = ms.getD idx 0#64) →
        off0 ≤ (msN.getD 10 0#64).toNat → (msN.getD 10 0#64).toNat ≤ cs.length →
        (∀ u, u < cfg.nVars + 1 → accBnWf asN (u * cfg.astr) cfg.cap) → SemInv asN →
        Jj (j + 1#64, ()) mN) →
      wp Γ Q X (bodyE (Jj, ()) (j, ()) fid) m2)
    (hExit : ∀ (msJ asJ t0J t1J wJ qJ : List (BitVec 64)) (mJ : Mem 64),
      msJ.length = 16 → asJ.length = as.length → t0J.length = cfg.cap + 2 →
      t1J.length = cfg.cap + 2 → wJ.length = cfg.cap + 2 → qJ.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
        array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 wSlot wJ ⋆ array64 qSlot qJ ⋆ R) mJ →
      (∀ idx, idx < 16 → idx ≠ 10 → msJ.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (msJ.getD 10 0#64).toNat → (msJ.getD 10 0#64).toNat ≤ cs.length →
      (∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap) → SemInv asJ →
      wp Γ Q X exitExpr mJ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jj => Blocks.cons (fun pj =>
          eCmp .ult (Arg.var pj.fst) (Arg.var kBv) fun c =>
          Expr.jnz (Arg.var c)
            (readIdAndWE cert cwords mPtr wSlot cfg fun fid => bodyE Jj pj fid)
            exitExpr) Blocks.nil)
        fun Jj => Expr.jump Jj.fst (Arg.imm 0, ())) m := by
  let I_j : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨j, ()⟩ mJ =>
    ∃ (msJ asJ t0J t1J wJ qJ : List (BitVec 64)),
      msJ.length = 16 ∧ asJ.length = as.length ∧ t0J.length = cfg.cap + 2 ∧
      t1J.length = cfg.cap + 2 ∧ wJ.length = cfg.cap + 2 ∧ qJ.length = cfg.cap + 2 ∧
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
        array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 wSlot wJ ⋆ array64 qSlot qJ ⋆ R) mJ ∧
      j.toNat ≤ kBv.toNat ∧
      (∀ idx, idx < 16 → idx ≠ 10 → msJ.getD idx 0#64 = ms.getD idx 0#64) ∧
      off0 ≤ (msJ.getD 10 0#64).toNat ∧ (msJ.getD 10 0#64).toNat ≤ cs.length ∧
      (∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap) ∧ SemInv asJ
  dsimp only [eCmp]
  refine wp_while_record_mem id (fun p => kBv.toNat - p.1.toNat) I_j
    (fun Jj hJj => hJj (0#64, ()) m ⟨ms0, as, t0, t1, w0, q0, hms0Len, rfl, ht0Len, ht1Len,
      hw0Len, hq0Len, hm, Nat.zero_le _, hms0Pres, hoff0Ge, hoff0Le, hAccWf0, hInv0⟩) ?_
  rintro Jj ⟨j, ⟨⟩⟩ mJ ⟨msJ, asJ, t0J, t1J, wJ, qJ, hmsJLen, hasJLen, ht0J, ht1J, hwJ, hqJ, hmJ,
      hjLe, hmsJPres, hoffJGe, hoffJLe, hAccWfJ, hInvJ⟩ hJRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := j) (fun hjLt => ?_) (fun _ =>
    hExit msJ asJ t0J t1J wJ qJ mJ hmsJLen hasJLen ht0J ht1J hwJ hqJ hmJ
      hmsJPres hoffJGe hoffJLe hAccWfJ hInvJ)
  have hmsJ10 : msJ[80 / 8]'(by omega) = msJ.getD 10 0#64 :=
    (getD0_eq_getElem msJ 10 (by omega)).symm
  have hoffJLt58 : (msJ[80 / 8]'(by omega)).toNat < 2 ^ 58 := by rw [hmsJ10]; omega
  dsimp only [readIdAndWE, eOp, eCmp, ePtrAdd, eLoad, eRet0]
  sym =>
    fsteps
    · tactic => exact hFail msJ asJ t0J t1J wJ qJ mJ hmsJLen hasJLen ht0J ht1J hwJ hqJ hmJ
    · tactic =>
        rename_i m1 ms1 ms1Eq hms1 hm1
        exact hFail ms1 asJ t0J t1J wJ qJ m1 (by wnf_omega) hasJLen ht0J ht1J hwJ hqJ
          (fk_sep_oj_f1 hm1)
    · tactic =>
        rename_i m1 ms1 ms1Eq hms1 hm1
        have hcurLt : (msJ.getD 10 0#64).toNat < cs.length := by
          have h1 : ¬ cwords.toNat ≤ (msJ[80 / 8]'(by wnf_omega)).toNat := by assumption
          rw [hmsJ10, hcw] at h1; wnf_omega
        have hms1Eq : ms1 = msJ.set 10 (msJ.getD 10 0#64 + 1#64) := by rw [ms1Eq, hmsJ10]
        have ⟨hms1Len, hms1Pres, hms1_10⟩ := meta_pres_set10 msJ (msJ.getD 10 0#64 + 1#64) hmsJLen
        rw [← hms1Eq] at hms1Len hms1Pres hms1_10
        have hoff1Eq : (ms1.getD 10 0#64).toNat = (msJ.getD 10 0#64).toNat + 1 := by
          rw [hms1_10]; exact bv64_add1_toNat _ (by wnf_omega)
        have hoff1Le : (ms1.getD 10 0#64).toNat ≤ cs.length := by wnf_omega
        have hoff1Ge : off0 ≤ (ms1.getD 10 0#64).toNat := by wnf_omega
        let fid := cs[(msJ.getD 10 0#64).toNat]'(by wnf_omega)
        have hmsJ10Lt : 10 < msJ.length := by wnf_omega
        have hfidEq : ∀ h : (msJ[10]'hmsJ10Lt).toNat < cs.length,
            cs[(msJ[10]'hmsJ10Lt).toNat]'h = fid := fun _ => by
          congr 1; exact congrArg BitVec.toNat hmsJ10
        have hidLt : fid.toNat < cfg.nFacts := by
          have h1 : ¬ cfg.nfBv.toNat ≤
              (cs[(msJ[10]'hmsJ10Lt).toNat]'(by
                rw [congrArg BitVec.toNat hmsJ10]; exact hcurLt)).toNat := by
            assumption
          rw [hfidEq] at h1
          have hnfBv := cfg.nfBvEq; wnf_omega
        simp only [hfidEq]
        apply wp_call_of_spec; apply hRead
        dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
        have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hmlBv := cfg.mlBvEq
        have hcapEq := cfg.capEq
        refine ⟨cs, ms1, wJ, array64 facts fs ⋆ array64 acc asJ ⋆ array64 tmp0 t0J ⋆
            array64 tmp1 t1J ⋆ array64 qSlot qJ ⋆ R,
          hcw, hcsLt, hms1Len, hoff1Le, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega,
          fk_sep_oj_rd hm1, ?_⟩
        intro ret ms2 wXs' m2 hret hms2Len hw'Len hm2 hReadOk
        refine wp_eq0_jnz hret
          (fun _ => hFail ms2 asJ t0J t1J wXs' qJ m2 hms2Len hasJLen ht0J ht1J (by wnf_omega) hqJ
            (fk_sep_oj_out hm2)) fun hret1 => ?_
        have ⟨hms2Pres, hoff2Gt, hoff2Le, hwWf'⟩ := hReadOk hret1; rw [hmlBv] at hwWf'
        exact hStep Jj j fid ms2 asJ t0J t1J wXs' qJ m2 hjLt hidLt hms2Len hasJLen ht0J ht1J
          (by wnf_omega) hqJ (by clear hm1; exact fk_sep_oj_out hm2)
          (fun idx hi h10 => by
            rw [hms2Pres idx hi h10, hms1Pres idx hi h10, hmsJPres idx hi h10])
          (by wnf_omega) hoff2Le hwWf' hAccWfJ hInvJ
          (fun msN asN t0N t1N wN qN mN hmlN halN ht0N ht1N hwN hqN hmN hP hGe hLe hWfN hInvN =>
            have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
              bv64_add1_toNat j (by have := kBv.isLt; wnf_omega)
            hJRec (j + 1#64, ()) mN (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
              ⟨msN, asN, t0N, t1N, wN, qN, hmlN, halN, ht0N, ht1N, hwN, hqN, hmN,
                hj1 ▸ hjLt, hP, hGe, hLe, hWfN, hInvN⟩)

public theorem bn_finish_s_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert mPtr facts acc tmp0 tmp1 : BitVec 64}
    {cs msJ fs fs0 asJ t0J t1J : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    (cfg : BnStepCfg) {kW : BitVec 64} (valFn : Nat → Int)
    {stepE : Tup Cont [[i64]] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hmsJLen : msJ.length = 16)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) (hfs0Len : fs0.length = cfg.maxFacts * cfg.fstr)
    (ht0JLen : t0J.length = cfg.cap + 2) (ht1JLen : t1J.length = cfg.cap + 2)
    (hPres0 : ∀ i, i < cfg.nFacts →
      decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i =
        decodeBnFact fs0 cfg.nVars cfg.ss cfg.fstr i ∧
      bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hKind0 : fs.getD (cfg.nFacts * cfg.fstr) 0#64 = kW)
    (hSlot0 : sbnSlotWf fs (cfg.nFacts * cfg.fstr + 1) cfg.maxLimbs)
    (hm4 : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ R) m4)
    (hStep : ∀ (Js : Cont [i64]) (s : BitVec 64) (fsF t0F t1F : List (BitVec 64)) (mF : Mem 64),
      s.toNat < cfg.nVars + 1 → fsF.length = fs0.length →
      t0F.length = cfg.cap + 2 → t1F.length = cfg.cap + 2 →
      cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss + cfg.ss ≤ fsF.length →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆
        array64 tmp0 t0F ⋆ array64 tmp1 t1F ⋆ R) mF →
      (∀ (oSl' t0' t1' : List (BitVec 64)) (m' : Mem 64),
        oSl'.length = cfg.ss → t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
        (array64 cert cs ⋆ array64 mPtr msJ ⋆
          array64 facts (fsF.take (cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss) ++ oSl' ++
            fsF.drop (cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss + cfg.ss)) ⋆
          array64 acc asJ ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' →
        sbnSlotWf oSl' 0 cfg.maxLimbs → decodeSbnAt oSl' 0 = valFn s.toNat →
        Js (s + 1#64, ()) m') →
      wp Γ Q X (stepE (Js, ()) (s, ()) (facts + (cfg.nfBv * cfg.fstrBv) * 8#64 + 1#64 * 8#64 +
        ((1#64 + s) * cfg.ssBv) * 8#64, ())) mF)
    (hOk : ∀ (ms' fsF t0F t1F : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fsF.length = fs0.length →
      t0F.length = cfg.cap + 2 → t1F.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆
        array64 tmp0 t0F ⋆ array64 tmp1 t1F ⋆ R) m' →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fsF cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs0 cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fsF cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      fsF.getD (cfg.nFacts * cfg.fstr) 0#64 = kW →
      decodeSbnAt fsF (cfg.nFacts * cfg.fstr + 1) = decodeSbnAt fs (cfg.nFacts * cfg.fstr + 1) →
      (∀ u, u < cfg.nVars + 1 →
        decodeSbnAt fsF (cfg.nFacts * cfg.fstr + 1 + (1 + u) * cfg.ss) = valFn u) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun ps =>
          eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
          Expr.jnz (Arg.var c)
            (ePtrAdd facts (Arg.var (cfg.nfBv * cfg.fstrBv)) fun p0 =>
              ePtrAdd p0 (Arg.imm 1) fun p1 =>
              eOp (.add i64) (Arg.imm 1) (Arg.var ps.fst) fun s1 =>
              eOp (.mul i64) (Arg.var s1) (Arg.var cfg.ssBv) fun off2 =>
              eOp (.mul i64) (Arg.var off2) (Arg.imm 8) fun off8 =>
              Expr.let_
                { sig := [i64, i64], code := .add i64, args := (Arg.var p1, Arg.var off8, ()) }
                fun pOslot => stepE Js ps pOslot)
            (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m4 := by
  have hssEq := cfg.ssEq; have hfstrEq := cfg.fstrEq
  have ⟨hdstBnd, _, _, _, _, _, _, _⟩ := bn_dst_facts cfg facts fs0 hfs0Len
  let I_fin : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨s, ()⟩ mF =>
    ∃ (fsF t0F t1F : List (BitVec 64)),
      fsF.length = fs0.length ∧ t0F.length = cfg.cap + 2 ∧ t1F.length = cfg.cap + 2 ∧
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆
        array64 tmp0 t0F ⋆ array64 tmp1 t1F ⋆ R) mF ∧ s.toNat ≤ cfg.nVars + 1 ∧
      (∀ i, i < cfg.nFacts →
        decodeBnFact fsF cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs0 cfg.nVars cfg.ss cfg.fstr i ∧
        bnFactSlotsWf fsF cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) ∧
      fsF.getD (cfg.nFacts * cfg.fstr) 0#64 = kW ∧
      sbnSlotWf fsF (cfg.nFacts * cfg.fstr + 1) cfg.maxLimbs ∧
      decodeSbnAt fsF (cfg.nFacts * cfg.fstr + 1) = decodeSbnAt fs (cfg.nFacts * cfg.fstr + 1) ∧
      ∀ u, u < s.toNat →
        sbnSlotWf fsF (cfg.nFacts * cfg.fstr + 1 + (1 + u) * cfg.ss) cfg.maxLimbs ∧
        decodeSbnAt fsF (cfg.nFacts * cfg.fstr + 1 + (1 + u) * cfg.ss) = valFn u
  dsimp only [eCmp]
  refine wp_while_record_mem id (fun p => (cfg.nVars + 1) - p.1.toNat) I_fin
    (fun Js hJs => hJs (0#64, ()) m4 ⟨fs, t0J, t1J, by omega, ht0JLen, ht1JLen, hm4, Nat.zero_le _,
      hPres0, hKind0, hSlot0, rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Js ⟨s, ⟨⟩⟩ mF
    ⟨fsF, t0F, t1F, hfsFLen, ht0FLen, ht1FLen, hmF, hsLe, hFPres, hFk, hFslot0, hFdiv, hFvals⟩ hFRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := s) (fun hsCond => ?_) (fun hsNotCond => ?_)
  · have hnvLe := cfg.nvLe
    have hsLt : s.toNat < cfg.nVars + 1 := by have := cfg.nslotsEq; omega
    have h1sMul : (1 + s.toNat) * cfg.ss + cfg.ss ≤ (cfg.nVars + 2) * cfg.ss := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.ss (by omega)
    have hfoBnd : cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss + cfg.ss ≤ fsF.length := by
      omega
    dsimp only [eOp, ePtrAdd]
    sym =>
      fsteps
      · tactic =>
          refine hStep Js s fsF t0F t1F mF hsLt hfsFLen ht0FLen ht1FLen hfoBnd hmF ?_
          intro oSl' t0' t1' m' ho'Len ht0' ht1' hm' hwf' hval'
          let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
          have ⟨hP, hK, hS0, hD, hV⟩ := bn_finish_slot_upd fs0 fsF oSl' cfg.nVars cfg.maxLimbs
            cfg.ss cfg.fstr cfg.nFacts s.toNat kW valFn hssEq hfstrEq hfoBnd ho'Len hFPres hFk
            hFslot0 hFvals hwf' hval'
          have hs1 : (s + 1#64).toNat = s.toNat + 1 := bv64_add1_toNat s (by wnf_omega)
          exact hFRec (s + 1#64, ()) m' (Nat.sub_lt_sub_left hsLt (hs1 ▸ Nat.lt_succ_self _))
            ⟨fsF.take oOff ++ oSl' ++ fsF.drop (oOff + cfg.ss), t0', t1',
              by rw [list_splice_length fsF oSl' oOff cfg.ss hfoBnd ho'Len, hfsFLen],
              ht0', ht1', hm', hs1 ▸ hsLt, hP, hK, hS0, by rw [hD, hFdiv],
              fun u hu => hV u (hs1 ▸ hu)⟩
  · have hsEq : s.toNat = cfg.nVars + 1 := by have := cfg.nslotsEq; wnf_omega
    dsimp only [metaWriteNf1Ret1E, eOp, ePtrAdd]
    sym =>
      fsteps
      · tactic =>
          rename_i mm1 pkm1 pkm1Eq hpkm1 hmm1
          refine hOk pkm1 fsF t0F t1F mm1 (by wnf_omega) hfsFLen ht0FLen ht1FLen
            (fk_sep_fs_out hmm1) pkm1Eq
            (fun i hi => (hFPres i hi).1) ?_ hFk hFdiv (fun u hu => (hFvals u (by wnf_omega)).2)
          intro i hi; by_cases hlt : i < cfg.nFacts
          · exact (hFPres i hlt).2
          · rw [show i = cfg.nFacts by wnf_omega]
            exact bnFactSlotsWf_of_parts fsF cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr cfg.nFacts
              hFslot0 (fun u hu => (hFvals u (by wnf_omega)).1)

/-! ## 3. `lia_farkas_bn` WP Soundness -/

private theorem lia_farkas_bn_finish_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    {cert mPtr facts acc tmp0 tmp1 : BitVec 64}
    {cs msJ fs asJ t0J t1J : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (cfg : BnStepCfg) {outKind : BitVec 64}
    (hokLe : outKind.toNat ≤ 1) (hmsJLen : msJ.length = 16)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr)
    (hasJLen : asJ.length = (cfg.nVars + 1) * cfg.astr)
    (ht0JLen : t0J.length = cfg.cap + 2) (ht1JLen : t1J.length = cfg.cap + 2)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hAccWfJ : ∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap)
    (hInvJ : ∀ ctx,
      (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      (outKind.toNat = 0 → accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr ≤ 0) ∧
      (outKind.toNat = 1 → accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr = 0))
    (hmJ : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ R) mJ)
    (hFail : ∀ (fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fs' cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      (∀ ctx,
        (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
        (decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr cfg.nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (eOp (.mul i64) (Arg.var cfg.nfBv) (Arg.var cfg.fstrBv) fun dst =>
        eStore facts (Arg.var dst) (Arg.var outKind)
          (eOp (.add i64) (Arg.var dst) (Arg.imm 1) fun dst1 =>
            eStore facts (Arg.var dst1) (Arg.imm 0)
              (eOp (.add i64) (Arg.var dst) (Arg.imm 2) fun dst2 =>
                eStore facts (Arg.var dst2) (Arg.imm 0)
                  (Expr.group (sig := [[i64]])
                    (fun Js => Blocks.cons (fun ps =>
                      eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
                      Expr.jnz (Arg.var c)
                        (factSlotAddrE facts dst ps.fst cfg.ssBv fun pOslot =>
                          accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish"
                            (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0, Arg.var cfg.capBv,
                             Arg.var cfg.mlBv, ()) fun r =>
                          eCmp .eq (Arg.var r.fst) (Arg.imm 0) fun r0 =>
                          Expr.jnz (Arg.var r0) eRet0
                            (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                              Expr.jump Js.fst (Arg.var s1, ())))
                        (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
                    fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))) mJ := by
  have hssEq := cfg.ssEq; have hfstrEq := cfg.fstrEq
  have ⟨hdstBnd, hdstLt, h1ss, hdstEq, _hmul0, _hmul1, _hmul2, _⟩ :=
    bn_dst_facts cfg facts fs hfsLen
  have hnfBv : cfg.nfBv.toNat = cfg.nFacts := cfg.nfBvEq
  have hfstrBv : cfg.fstrBv.toNat = cfg.fstr := cfg.fstrBvEq
  have hdstCanonBnd : cfg.nfBv.toNat * cfg.fstrBv.toNat + cfg.fstr ≤ fs.length :=
    hnfBv ▸ hfstrBv ▸ hdstBnd
  dsimp only [eOp, eStore, ePtrAdd]
  sym =>
    fsteps
    · tactic =>
        rename_i mf1 pk1 pk1Eq hpk1 hmf1 mf2 pk2 pk2Eq hpk2 hmf2 mf3 pk3 pk3Eq hpk3 hmf3
        let d0 := cfg.nFacts * cfg.fstr
        have hpk3Eq : pk3 = ((fs.set d0 outKind).set (d0 + 1) 0#64).set (d0 + 2) 0#64 := by
          rw [pk3Eq, pk2Eq, pk1Eq, hfstrBv, hnfBv, Nat.mul_comm cfg.fstr cfg.nFacts]
        have hpk3Pres : ∀ i, i < cfg.nFacts →
            decodeBnFact pk3 cfg.nVars cfg.ss cfg.fstr i =
              decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i ∧
            bnFactSlotsWf pk3 cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i := by
          have h1 := bnFact_set_ge_preserves_lt fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr
            cfg.nFacts d0 outKind hssEq hfstrEq (by wnf_omega) (le_refl _) hfWfAll
          have h2 := bnFact_set_ge_preserves_lt _ cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr
            cfg.nFacts (d0 + 1) 0#64 hssEq hfstrEq (by simp only [List.length_set]; wnf_omega)
            (by wnf_omega) (fun i hi => (h1 i hi).2)
          have h3 := bnFact_set_ge_preserves_lt _ cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr
            cfg.nFacts (d0 + 2) 0#64 hssEq hfstrEq (by simp only [List.length_set]; wnf_omega)
            (by wnf_omega) (fun i hi => (h2 i hi).2)
          intro i hi; rw [hpk3Eq, (h3 i hi).1, (h2 i hi).1, (h1 i hi).1]; exact ⟨rfl, (h3 i hi).2⟩
        have hpk3Kind : pk3.getD d0 0#64 = outKind := by
          rw [hpk3Eq, getD0_set_ne _ _ _ _ (by wnf_omega), getD0_set_ne _ _ _ _ (by wnf_omega),
            getD0_set_self _ _ _ (by wnf_omega)]
        have hpk3Slot0 : sbnSlotWf pk3 (d0 + 1) cfg.maxLimbs :=
          sbnSlotWf_of_zero_hdr pk3 (d0 + 1) cfg.maxLimbs (by wnf_omega)
            (by rw [hpk3Eq, getD0_set_ne _ _ _ _ (by wnf_omega),
                getD0_set_self _ _ _ (by simp only [List.length_set]; wnf_omega)])
            (by rw [hpk3Eq, getD0_set_self _ _ _ (by simp only [List.length_set]; wnf_omega)])
        clear hmf1 hmf2 hmJ
        have hpk3LenF : pk3.length = cfg.maxFacts * cfg.fstr := by
          rw [hpk3, hpk2, hpk1, hfsLen]
        refine bn_finish_s_loop (fs0 := fs) (m4 := mf3) cfg (kW := outKind)
          (fun u => accBnVal asJ (u * cfg.astr) cfg.cap) (R := R)
          hmsJLen hpk3LenF hfsLen ht0JLen ht1JLen hpk3Pres hpk3Kind hpk3Slot0
          (fk_sep_ft_3 hmf3) ?_ ?_
        · intro Js s fsF t0F t1F mF hsLt hfsFLen ht0FLen ht1FLen hfoBnd hmF hStepNext
          have hoAddr := bn_fact_slot_ptr_eq facts (cfg.nfBv * cfg.fstrBv) s cfg.ssBv cfg.nVars
            cfg.ss (cfg.nFacts * cfg.fstr) cfg.nvLe cfg.ssLe cfg.ssBvEq hdstEq hsLt
          refine sbn_finish_slot_call hFin cfg (mF := mF)
            (oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss)
            (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 tmp1 t1F ⋆ R)
            hasJLen ht0FLen hfoBnd hsLt hoAddr (hAccWfJ s.toNat hsLt)
            (fk_sep_ft_in hmF) ?_
          intro ret oSl' t0' m' hret hoSl'Len ht0' hm' hok
          let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
          refine wp_eq0_jnz hret (fun _ => hFail _ t0' t1F m'
            (by rw [list_splice_length fsF oSl' oOff cfg.ss hfoBnd hoSl'Len, hfsFLen])
            ht0' ht1FLen (fk_sep_ft_out hm')) fun hret1 => ?_
          have ⟨hwf', hval'⟩ := hok hret1; change Js (s + 1#64, ()) m'
          exact hStepNext oSl' t0' t1F m' hoSl'Len ht0' ht1FLen (fk_sep_ft_out hm') hwf' hval'
        · intro ms' fsF t0F t1F m' hms'Len hfsFLen ht0F ht1F hm' hms'Eq hFPres hFWf hFk _ hFvals
          refine hOk ms' fsF t0F t1F m' hms'Len hfsFLen ht0F ht1F hm' hms'Eq hFPres hFWf
            fun ctx hAll =>
              (GrindScalarCoeff.bigNum cfg.nVars cfg.maxFacts 0 cfg.maxLimbs cfg.ss cfg.fstr
                cfg.cap cfg.astr).farkas_rule_holds ctx asJ fsF cfg.nFacts outKind.toNat hokLe
                (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hFk])
                (by
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  have h0 := hFvals 0 (by wnf_omega)
                  rwa [Nat.add_zero 1, Nat.one_mul] at h0)
                (fun v hv => by
                  have hv' : v < cfg.nVars := hv
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_range hv', Option.map_some, Option.getD_some]
                  have h1 := hFvals (v + 1) (by wnf_omega)
                  rwa [show 1 + (v + 1) = 2 + v by wnf_omega] at h1)
                (hInvJ ctx hAll)

private theorem lia_farkas_bn_kind_check {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wSlot outKind fkind : BitVec 64} {wXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jchk : Cont []} (hwLen : 1 ≤ wXs.length) (hokLe : outKind.toNat ≤ 1)
    (hm : (array64 wSlot wXs ⋆ R) m) (hFail : Q (0#64, ()) m)
    (hOk : ((outKind.toNat = 0 ∧ ((fkind.toNat = 0 ∧ 0 ≤ decodeSbnAt wXs 0) ∨ fkind.toNat = 1)) ∨
        (outKind.toNat = 1 ∧ fkind.toNat = 1)) → Jchk () m) :
    wp Γ Q X
      (eCmp .eq (Arg.var outKind) (Arg.imm 0) fun c0 =>
        Expr.jnz (Arg.var c0)
          (eCmp .ugt (Arg.var fkind) (Arg.imm 1) fun c1 =>
            Expr.jnz (Arg.var c1) eRet0
              (eCmp .eq (Arg.var fkind) (Arg.imm 0) fun c2 =>
                Expr.jnz (Arg.var c2)
                  (eLoad wSlot (Arg.imm 0) fun wn =>
                    eCmp .ne (Arg.var wn) (Arg.imm 0) fun c3 =>
                    Expr.jnz (Arg.var c3) eRet0 (Expr.jump Jchk ()))
                  (Expr.jump Jchk ())))
          (eCmp .ne (Arg.var fkind) (Arg.imm 1) fun c4 =>
            Expr.jnz (Arg.var c4) eRet0 (Expr.jump Jchk ()))) m := by
  dsimp only [eCmp, eLoad, ePtrAdd, eOp, eRet0]
  sym =>
    fsteps
    · tactic =>
        have hok0 : outKind = 0#64 := by assumption
        have hfk0 : fkind = 0#64 := by assumption
        have hw0 : wXs[0 / 8]'(by wnf_omega) = 0#64 := by assumption
        have hw0g : wXs.getD 0 0#64 = 0#64 := by
          rw [getD0_eq_getElem wXs 0 (by wnf_omega)]; exact hw0
        exact Or.inl ⟨by rw [hok0]; rfl, Or.inl ⟨by rw [hfk0]; rfl,
          decodeSbnAt_nonneg_of_neg0 wXs hw0g⟩⟩
    · tactic =>
        have hok0 : outKind = 0#64 := by assumption
        have h1v : BitVec.toNat (OfNat.ofNat 1 : BitVec 64) = 1 := rfl
        have hfkLe : ¬ BitVec.toNat (OfNat.ofNat 1 : BitVec 64) < fkind.toNat := by assumption
        have hfkNe : fkind ≠ 0#64 := by assumption
        have hle1 : fkind.toNat ≤ 1 := by wnf_omega
        have hfkPos : 0 < fkind.toNat :=
          Nat.pos_of_ne_zero fun h0 => hfkNe (BitVec.eq_of_toNat_eq h0)
        exact Or.inl ⟨by rw [hok0]; rfl, Or.inr (by wnf_omega)⟩
    · tactic =>
        have hokNe : outKind ≠ 0#64 := by assumption
        have hfk1 : fkind = 1#64 := by assumption
        have hokPos : 0 < outKind.toNat :=
          Nat.pos_of_ne_zero fun h0 => hokNe (BitVec.eq_of_toNat_eq h0)
        exact Or.inr ⟨by wnf_omega, by rw [hfk1]; rfl⟩

private theorem lia_farkas_bn_loop_and_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    {cert cwords mPtr facts acc tmp0 tmp1 wSlot qSlot : BitVec 64}
    {cs ms ms1 fs asZ t0 t1 w0 t3 : List (BitVec 64)} {R : Mem 64 → Prop} {mZ : Mem 64}
    (cfg : BnStepCfg) {off0 : Nat} {outKind kBv : BitVec 64}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hokLe : outKind.toNat ≤ 1) (hms1Len : ms1.length = 16)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) (hasZLen : asZ.length = (cfg.nVars + 1) *
      cfg.astr)
    (ht0L : t0.length = cfg.cap + 2) (ht1L : t1.length = cfg.cap + 2)
    (hw0L : w0.length = cfg.cap + 2) (ht3L : t3.length = cfg.cap + 2)
    (hms1Pres : ∀ idx, idx < 16 → idx ≠ 10 → ms1.getD idx 0#64 = ms.getD idx 0#64)
    (hoff1Ge : off0 ≤ (ms1.getD 10 0#64).toNat) (hoff1Le : (ms1.getD 10 0#64).toNat ≤ cs.length)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hZAll : ∀ u, u < cfg.nVars + 1 →
      accBnWf asZ (u * cfg.astr) cfg.cap ∧ accBnVal asZ (u * cfg.astr) cfg.cap = 0)
    (hmZ : (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 acc asZ ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 wSlot w0 ⋆ array64 qSlot t3 ⋆ R) mZ)
    (hFail : ∀ (ms' fs' as' t0' t1' w' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = asZ.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 → w'.length = cfg.cap + 2 →
      q'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 wSlot w' ⋆ array64 qSlot q' ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (msJ ms' fsF asJ t0F t1F wJ qJ : List (BitVec 64)) (m' : Mem 64),
      msJ.length = 16 → ms'.length = 16 → fsF.length = fs.length → asJ.length = asZ.length →
      t0F.length = cfg.cap + 2 → t1F.length = cfg.cap + 2 → wJ.length = cfg.cap + 2 →
      qJ.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fsF ⋆ array64 acc asJ ⋆
        array64 tmp0 t0F ⋆ array64 tmp1 t1F ⋆ array64 wSlot wJ ⋆ array64 qSlot qJ ⋆ R) m' →
      (∀ idx, idx < 16 → idx ≠ 10 → msJ.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (msJ.getD 10 0#64).toNat → (msJ.getD 10 0#64).toNat ≤ cs.length →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fsF cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fsF cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      (∀ ctx,
        (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
        (decodeBnFact fsF cfg.nVars cfg.ss cfg.fstr cfg.nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jj => Blocks.cons (fun pj =>
          eCmp .ult (Arg.var pj.fst) (Arg.var kBv) fun c =>
          Expr.jnz (Arg.var c)
            (readIdAndWE cert cwords mPtr wSlot cfg fun fid =>
              eOp (.mul i64) (Arg.var fid) (Arg.var cfg.fstrBv) fun fbase =>
              eLoad facts (Arg.var fbase) fun fkind =>
              Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  sbnMulAccLoopE facts acc wSlot tmp0 tmp1 fbase cfg
                    (eOp (.add i64) (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                      Expr.jump Jj.fst (Arg.var j1, ()))) Blocks.nil)
                fun Jchk =>
                  eCmp .eq (Arg.var outKind) (Arg.imm 0) fun c0 =>
                  Expr.jnz (Arg.var c0)
                    (eCmp .ugt (Arg.var fkind) (Arg.imm 1) fun c1 =>
                      Expr.jnz (Arg.var c1) eRet0
                        (eCmp .eq (Arg.var fkind) (Arg.imm 0) fun c2 =>
                          Expr.jnz (Arg.var c2)
                            (eLoad wSlot (Arg.imm 0) fun wn =>
                              eCmp .ne (Arg.var wn) (Arg.imm 0) fun c3 =>
                              Expr.jnz (Arg.var c3) eRet0 (Expr.jump Jchk.fst ()))
                            (Expr.jump Jchk.fst ())))
                    (eCmp .ne (Arg.var fkind) (Arg.imm 1) fun c4 =>
                      Expr.jnz (Arg.var c4) eRet0 (Expr.jump Jchk.fst ())))
            (eOp (.mul i64) (Arg.var cfg.nfBv) (Arg.var cfg.fstrBv) fun dst =>
              eStore facts (Arg.var dst) (Arg.var outKind)
                (eOp (.add i64) (Arg.var dst) (Arg.imm 1) fun dst1 =>
                  eStore facts (Arg.var dst1) (Arg.imm 0)
                    (eOp (.add i64) (Arg.var dst) (Arg.imm 2) fun dst2 =>
                      eStore facts (Arg.var dst2) (Arg.imm 0)
                        (Expr.group (sig := [[i64]])
                          (fun Js => Blocks.cons (fun ps =>
                            eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
                            Expr.jnz (Arg.var c)
                              (factSlotAddrE facts dst ps.fst cfg.ssBv fun pOslot =>
                                accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                  "sbn_finish"
                                  (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0, Arg.var cfg.capBv,
                                   Arg.var cfg.mlBv, ()) fun r =>
                                eCmp .eq (Arg.var r.fst) (Arg.imm 0) fun r0 =>
                                Expr.jnz (Arg.var r0) eRet0
                                  (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                                    Expr.jump Js.fst (Arg.var s1, ())))
                              (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
                          fun Js => Expr.jump Js.fst (Arg.imm 0, ())))))) Blocks.nil)
        fun Jj => Expr.jump Jj.fst (Arg.imm 0, ())) mZ := by
  have hEval0 : ∀ ctx, accBnEval ctx asZ cfg.nVars cfg.cap cfg.astr = 0 :=
    fun ctx => accBnEval_zero ctx asZ cfg.nVars cfg.cap cfg.astr (fun u hu => (hZAll u hu).2)
  refine bn_outer_j_loop hRead (ms := ms) (ms0 := ms1) (q0 := t3) (m := mZ) cfg (off0 := off0)
    (fun asX => ∀ ctx, (∀ idx, idx < cfg.nFacts →
      (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      (outKind.toNat = 0 → accBnEval ctx asX cfg.nVars cfg.cap cfg.astr ≤ 0) ∧
      (outKind.toNat = 1 → accBnEval ctx asX cfg.nVars cfg.cap cfg.astr = 0))
    (R := R) hcw hcsLt hasZLen hms1Len hms1Pres hoff1Ge hoff1Le ht0L ht1L hw0L ht3L
    (fun u hu => (hZAll u hu).1)
    (fun ctx _ => by rw [hEval0 ctx]; exact ⟨fun _ => le_refl _, fun _ => rfl⟩)
    hmZ (fun ms' as' t0' t1' w' q' m' hml' hal' ht0' ht1' hw' hq' hm' =>
      hFail ms' fs as' t0' t1' w' q' m' hml' rfl hal' ht0' ht1' hw' hq' hm') ?_ ?_
  · intro Jj j fid ms2 asJ t0J t1J wXs' qJ m2 _ hidLt hms2L hasJL ht0JL ht1JL hw'L hqJL
      hm2 hms2P hoff2G hoff2L hwWf' hAccWfJ hInvJ hRec
    have ⟨hfbaseBnd, hfbaseLt, hfbaseEq, _hfbMul8, _, hfkindEq⟩ :=
      bn_fbase_facts cfg fs fid hfsLen hidLt
    have hfstrPos : 1 ≤ cfg.fstr := by have := cfg.fstrEq; omega
    have hfstrBv : cfg.fstrBv.toNat = cfg.fstr := cfg.fstrBvEq
    have hfbaseCanonBnd : fid.toNat * cfg.fstrBv.toNat + cfg.fstr ≤ fs.length := hfstrBv ▸ hfbaseBnd
    have hfkindEq' := hfkindEq (by omega)
    dsimp only [eOp, eLoad, ePtrAdd]
    sym =>
      fsteps_nogrp
      · tactic =>
          refine wp_join_tup _ _ (fun _ mChk => m2 = mChk ∧
            ((outKind.toNat = 0 ∧
                (((decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 0 ∧
                    0 ≤ decodeSbnAt wXs' 0) ∨
                  (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 1)) ∨
             (outKind.toNat = 1 ∧
                (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 1)))
            ?_ ?_
          · rintro ⟨⟩ mChk ⟨hmChk, hWOk⟩; rcases hmChk with rfl
            refine sbn_mul_acc_loop hMulAcc cfg (fbaseBv := fid * cfg.fstrBv) (m := m2)
              (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 qSlot qJ ⋆ R)
              (by rw [hasJL, hasZLen]) hfbaseEq hfbaseBnd hfbaseLt hw'L
              ht0JL ht1JL hwWf' (hfWfAll fid.toNat hidLt) hAccWfJ (fk_sep_lf_ma_in hm2)
              (fun as' t0' t1' m' hal' ht0' ht1' hm' =>
                hFail ms2 fs as' t0' t1' wXs' qJ m' hms2L rfl (hal'.trans hasJL) ht0' ht1' hw'L
                  hqJL (fk_sep_lf_ma_out hm')) ?_
            intro asS t0S t1S mS hasSL ht0SL ht1SL hmS hAccWfS hSdone
            change Jj (j + 1#64, ()) mS
            refine hRec ms2 asS t0S t1S wXs' qJ mS hms2L (hasSL.trans hasJL) ht0SL ht1SL hw'L
              hqJL (fk_sep_lf_ma_out hmS) hms2P hoff2G hoff2L hAccWfS fun ctx hAll => ?_
            rw [accBnEval_add_mul_fact ctx asJ asS fs (decodeSbnAt wXs' 0) cfg.nVars
              cfg.ss cfg.fstr cfg.cap cfg.astr fid.toNat hSdone]
            exact farkas_bn_step_holds ctx _ (decodeSbnAt wXs' 0) outKind.toNat
              (accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr) (hAll fid.toNat hidLt)
              hWOk (hInvJ ctx hAll)
          · intro Jchk hJchk
            refine lia_farkas_bn_kind_check (m := m2) (wSlot := wSlot)
              (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆
                array64 acc asJ ⋆ array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 qSlot qJ ⋆ R)
              (by rw [hw'L]; wnf_omega) hokLe (fk_sep_lf_kc hm2)
              (hFail ms2 fs asJ t0J t1J wXs' qJ m2 hms2L rfl hasJL ht0JL ht1JL hw'L hqJL hm2)
              fun h => ?_
            have hfkEq : (fs[fid.toNat * cfg.fstrBv.toNat]'(by wnf_omega)).toNat =
                (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind := by
              have hget : fs[fid.toNat * cfg.fstrBv.toNat]'(by wnf_omega) =
                  fs[fid.toNat * cfg.fstr]'(by wnf_omega) := by
                congr 1; exact congrArg (fid.toNat * ·) hfstrBv
              rw [hget, hfkindEq']
            rw [hfkEq] at h
            exact hJchk () m2 ⟨rfl, h⟩
  · intro msJ asJ t0J t1J wJ qJ mJ hmsJLen hasJLen ht0J ht1J hwJ hqJ hmJ
      hmsJPres hoffJGe hoffJLe hAccWfJ hInvJ
    refine lia_farkas_bn_finish_tail hFin cfg (mJ := mJ)
      (R := array64 wSlot wJ ⋆ array64 qSlot qJ ⋆ R)
      hokLe hmsJLen hfsLen (by rw [hasJLen, hasZLen]) ht0J ht1J hfWfAll hAccWfJ hInvJ
      (fk_sep_lf_ft_in hmJ)
      (fun fs' t0' t1' m' hfl' ht0' ht1' hm' =>
        hFail msJ fs' asJ t0' t1' wJ qJ m' hmsJLen hfl' hasJLen ht0' ht1' hwJ hqJ
          (fk_sep_lf_ft_out hm')) ?_
    intro ms' fsF t0F t1F m' hms'Len hfsFLen ht0F ht1F hm' hms'Eq hFPres hFWf hFholds
    exact hOk msJ ms' fsF asJ t0F t1F wJ qJ m' hmsJLen hms'Len hfsFLen hasJLen ht0F ht1F hwJ hqJ
      (fk_sep_lf_ft_out hm') hmsJPres hoffJGe hoffJLe hms'Eq hFPres hFWf hFholds

/-- WP soundness of `lia_farkas_bn(cert, cwords, meta, facts, acc, tmp)`. -/
public theorem lia_farkas_bn_wp (Γ : Env)
    (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFin : Γ.Has "sbn_finish" sbnFinishSpec) :
    ∀ xs m Q X, liaStepBnAccSpec xs m Q X → Func.wp Γ lia_farkas_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, ts, R, hcw, hcsLt, hcfg, hnfLe, hoffLe, hfsLen, hasLen, htsLen,
      hfWfAll, hm, hQ⟩
  have hmsLen : ms.length = 16 := hcfg.1
  have hms : ∀ k (hk : k < 16), ms[k]'(by omega) = ms.getD k 0#64 := fun k hk =>
    (getD0_eq_getElem ms k (hmsLen ▸ hk)).symm
  let off0 := (ms.getD 10 0#64).toNat
  have hoffLt58 : (ms[80 / 8]'(by omega)).toNat < 2 ^ 58 := by rw [hms 10 (by omega)]; omega
  have hFail0 : ∀ (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
        array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ms' fs' as' ts' m' hml hfl hal htl hm' =>
      hQ 0#64 ms' fs' as' ts' m' (Or.inl rfl) hml hfl hal htl hm' (fun h => absurd h (by decide))
  change BitVec 64 at cert cwords mPtr facts acc tmp
  unfold Func.wp lia_farkas_bn_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic =>
        rename_i _hcNf _hcOff hcOk _hcKNe0 m1 ms1 ms1Eq hms1Len hm1
        have hnfLt : (ms.getD 1 0#64).toNat < (ms.getD 2 0#64).toNat := by
          have h1 : ¬ (ms[2]'(by wnf_omega)).toNat ≤ (ms[1]'(by wnf_omega)).toNat := by assumption
          rw [hms 1 (by wnf_omega), hms 2 (by wnf_omega)] at h1; wnf_omega
        obtain ⟨cfg, hnvC, hnfC, hmfC, hmlC, hssC, hfstrC, hcapC, hastrC,
            hnfBvC, hmlBvC, hssBvC, hfstrBvC, hcapBvC, hastrBvC, hnslotsBvC⟩ :=
          BnStepCfg.exists_ofMeta ms hcfg hnfLt
        rw [← hmfC, ← hfstrC] at hfsLen; rw [← hnvC, ← hastrC] at hasLen
        rw [← hcapC] at htsLen
        rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC] at hfWfAll
        simp only [hnfBvC, hmlBvC, hssBvC, hfstrBvC, hcapBvC, hastrBvC, hnslotsBvC]
        have hm10Lt : 10 < ms.length := by wnf_omega
        have hms10Nat : (ms[10]'hm10Lt).toNat = off0 :=
          congrArg BitVec.toNat (hms 10 (by wnf_omega))
        have hoff2 : off0 + 2 ≤ cs.length := by wnf_omega
        let outKind := cs[off0]'(by wnf_omega); let kBv := cs[off0 + 1]'(by wnf_omega)
        have hokIdx : ∀ h, cs[(ms[10]'hm10Lt).toNat]'h = outKind := fun _ => by congr 1
        have hkIdx : ∀ h, cs[(ms[10]'hm10Lt).toNat + 1]'h = kBv := fun _ => by congr 1; wnf_omega
        have hokLe : outKind.toNat ≤ 1 := by
          have h := hcOk
          rw [hokIdx (by rw [hms10Nat]; wnf_omega)] at h
          wnf_omega
        have hkLe : kBv.toNat ≤ 0x0fffffff := by
          have h := hc
          rw [hkIdx (by rw [hms10Nat]; wnf_omega)] at h
          wnf_omega
        simp only [hokIdx, hkIdx]
        clear _hcNf hcOk _hcKNe0 hc hokIdx hkIdx
        have hms1Eq' : ms1 = ms.set 10 (ms.getD 10 0#64 + 2#64) := by
          rw [ms1Eq, hms 10 (by wnf_omega)]
        have ⟨hms1Len', hms1Pres, hms1_10⟩ := meta_pres_set10 ms (ms.getD 10 0#64 + 2#64) hmsLen
        rw [← hms1Eq'] at hms1Len' hms1Pres hms1_10
        have hoff1Eq : (ms1.getD 10 0#64).toNat = off0 + 2 := by
          rw [hms1_10]; exact bv64_add_k_toNat _ 2 (by wnf_omega)
        have hoff1Ge : off0 ≤ (ms1.getD 10 0#64).toNat := by wnf_omega
        have hoff1Le : (ms1.getD 10 0#64).toNat ≤ cs.length := by wnf_omega
        refine accBn_zero_loop (acc := acc) (m := m1) cfg
          (R := array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 tmp ts ⋆ R)
          hasLen (fk_sep_wp_zero hm1) ?_
        intro asZ mZ hasZLen hmZ hZAll
        have hEval0 : ∀ ctx, accBnEval ctx asZ cfg.nVars cfg.cap cfg.astr = 0 :=
          fun ctx => accBnEval_zero ctx asZ cfg.nVars cfg.cap cfg.astr (fun u hu => (hZAll u hu).2)
        sym =>
          fsteps
          · tactic =>
              obtain ⟨t0, t1, w0, t3, t4, t5, ht0L, ht1L, hw0L, ht3L, ht4L, ht5L, hmZSplit⟩ :=
                bn_tmp_split6_ex cfg htsLen (fk_sep_wp_sp hmZ)
              clear hmZ; let tstr := cfg.cap + 2
              let T45 : Mem 64 → Prop := array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) t4 ⋆
                array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R
              have hJoin : ∀ (ms' fs' as' t0' t1' w' q' : List (BitVec 64)) (m' : Mem 64),
                  t0'.length = tstr → t1'.length = tstr → w'.length = tstr → q'.length = tstr →
                  (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
                    array64 tmp t0' ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1' ⋆
                    array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) w' ⋆
                    array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) q' ⋆ T45) m' →
                  ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
                    (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
                      array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' :=
                fun ms' fs' as' t0' t1' w' q' m' ht0' ht1' hw' hq' hm' => by
                  obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin_of_split6 (tmp := tmp) (m := m') cfg
                    ht0' ht1' hw' hq' ht4L ht5L
                    (R := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
                      array64 acc as' ⋆ R) (by dsimp only [T45] at hm'; exact fk_sep_wp_rj hm')
                  exact ⟨ts', by rw [hts', htsLen], by clear hm'; exact fk_sep_wp_rj_out hm''⟩
              refine lia_farkas_bn_loop_and_finish hRead hMulAcc hFin cfg (off0 := off0)
                (ms := ms) (mZ := mZ) (R := T45)
                hcw hcsLt hokLe hms1Len' hfsLen (by rw [hasZLen, hasLen]) ht0L ht1L hw0L ht3L
                hms1Pres hoff1Ge hoff1Le hfWfAll hZAll
                  (by dsimp only [T45]; exact fk_sep_wp_lf hmZSplit)
                (fun ms' fs' as' t0' t1' w' q' m' hml' hfl' hal' ht0' ht1' hw' hq' hm' => by
                  obtain ⟨ts', hts', hm''⟩ := hJoin ms' fs' as' t0' t1' w' q' m' ht0' ht1' hw' hq'
                    hm'
                  exact hFail0 ms' fs' as' ts' m' hml' hfl' (hal'.trans hasZLen) hts' hm'') ?_
              intro msJ ms' fsF asJ t0F t1F wJ qJ m' hmsJLen hms'Len hfsFLen hasJLen ht0F ht1F
                hwJ hqJ hm' hmsJPres hoffJGe hoffJLe hms'Eq hFPres hFWf hFholds
              obtain ⟨ts', hts', hm''⟩ := hJoin ms' fsF asJ t0F t1F wJ qJ m' ht0F ht1F hwJ hqJ
                hm'
              have hms'Eq' : ms' = msJ.set 1 (ms.getD 1 0#64 + 1#64) := by
                rw [hms'Eq, ← hnfBvC]
                exact congrArg (fun x => msJ.set 1 (x + 1#64)) (hms 1 (by wnf_omega))
              have hmfLe : (ms.getD 2 0#64).toNat ≤ 4096 := by rw [← hmfC]; exact cfg.mfLe
              have ⟨hsame, hsp, hnf', h10'⟩ :=
                meta_sameCfg_of_set1 ms msJ hmsLen hmsJLen hmsJPres (by wnf_omega)
              rw [← hms'Eq'] at hsame hsp hnf' h10'
              refine hQ 1#64 ms' fsF asJ ts' m' (Or.inr rfl) hms'Len hfsFLen
                (hasJLen.trans hasZLen) hts' hm'' fun _ => ⟨hsame, hsp, hnf', by wnf_omega,
                  by rw [h10']; exact hoffJGe, by rw [h10']; exact hoffJLe,
                  by rw [← hnvC, ← hnfC, ← hssC, ← hfstrC]; exact hFPres,
                  by rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC]; exact hFWf,
                  fun ctx hAll => by
                    rw [← hnvC, ← hnfC, ← hssC, ← hfstrC] at hAll ⊢
                    exact hFholds ctx hAll⟩


end LeanQbe.T.Examples.GrindCheckers.Cutsat
