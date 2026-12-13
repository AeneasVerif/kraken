/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Src.Arb
public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeAcbCore
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeAcbArith
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.Mag
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Track C Bridge: Discharging All 19 `acb_*` Entries of `CaDeps.caDepsSpecs`

Discharges all `19` `acb_*` rows of `CaDeps.caDepsSpecs`:
1. `7` direct `Spec.Le` bridges from `flintAcbFullSpecs`:
   `acbZero_le_ca`, `acbOne_le_ca`, `acbOnei_le_ca`, `acbIndet_le_ca`,
   `acbContainsZero_le_ca`, `acbIsReal_le_ca`, `acbNeg_le_ca`.
2. `12` `Reads`-mode WP theorems on `Src/Acb.lean` bodies via `CaDepsBridgeAcbCore`:
   `acb_set_ca_wp`, `acb_set_fmpq_ca_wp`, `acb_overlaps_ca_wp`, `acb_add_ca_wp`, `acb_sub_ca_wp`,
   `acb_mul_ca_wp`, `acb_mul_arb_ca_wp`, `acb_div_ca_wp`, `acb_pow_ui_ca_wp`, `acb_sqrt_ca_wp`,
   `acb_exp_ca_wp`, `acb_log_ca_wp`.
3. Closed `Spec.or`-extended tables & segment certificates (`flintArfCaAcbSpecs`,
   `flintArbCaAcbSpecs`, `flintAcbCaSpecs`, `flintArfCaAcbSegCert`, `flintArbCaAcbSegCert`,
   `flintAcbCaSegCert`, `flintAcbCaMod_ok`, and `has_caDeps_acb_of_acbCa`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Seven Direct `Spec.Le` Bridges from `flintAcbFullSpecs` to `CaDeps` -/

public section

theorem acbZero_le_ca : Spec.Le CaDeps.acbZeroSpec acbZeroFullSpec := fun _ _ _ _ h => h
theorem acbOne_le_ca : Spec.Le CaDeps.acbOneSpec acbOneFullSpec := fun _ _ _ _ h => h
theorem acbOnei_le_ca : Spec.Le CaDeps.acbOneiSpec acbOneiFullSpec := fun _ _ _ _ h => h
theorem acbIndet_le_ca : Spec.Le CaDeps.acbIndetSpec acbIndeterminateFullSpec := fun _ _ _ _ h => h
theorem acbContainsZero_le_ca : Spec.Le CaDeps.acbContainsZeroSpec acbContainsZeroFullSpec :=
  fun _ _ _ _ h => h

private theorem caAcbIsReal_eq (v : AcbVal) : caAcbIsReal v = v.isReal := by
  cases v.2 <;> rfl

theorem acbIsReal_le_ca : Spec.Le CaDeps.acbIsRealSpec acbIsRealFullSpec := by
  rintro ⟨z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  exact ⟨st, vz, R, hwf, hm, by rwa [← caAcbIsReal_eq vz]⟩

private theorem caAcbNeg_eq (v : AcbVal) : caAcbNeg v = (v.1.neg, v.2.neg) := by
  cases v with | mk a b => cases a <;> cases b <;> rfl

theorem acbNeg_le_ca : Spec.Le CaDeps.acbNegExactSpec acbNegFullSpec := by
  rintro ⟨pool, res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  refine Or.inl ⟨st, vz, R, hwf, hm, fun rc st' vr m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hvr _ hm' => by
      rw [hvr, ← caAcbNeg_eq vz] at hm'
      exact (hQ rc st' m' h01 ⟨hwf', hExt⟩).1 h1 hm',
    fun h0 hm' => (hQ rc st' m' h01 ⟨hwf', hExt⟩).2 h0 hm'⟩

end


/-! ## 4. Extended `Spec.or` Tables (`flint{Arf,Arb,Acb}Ca*Specs`) & `Env.ofTable` Lifting -/

@[expose] public section

/-- Totalized `acb_log` spec removing `w ≠ (0, 0)` (returning `indet` when `0 ∈ z`). -/
def acbLogTotalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 25 ∧
    acbUnaryFullSpec (fun _ => True) cComplexLog (ctxPtr, resPtr, zPtr, prec, ()) m Q X

/-- Append `Spec.roLiftMask` via `Spec.or` to a `SpecEntry`. -/
def addRoEntry (e : SpecEntry) : SpecEntry :=
  ⟨e.name, e.as, e.rs, e.spec.or (Spec.roLiftMask e.spec (caAcbCalleeMask e.name)), e.noExit⟩

/-- Extend every row of `tbl` whose name lies in `names` with `Spec.roLiftMask`. -/
def liftRoList (names : List Sym) (tbl : List SpecEntry) : List SpecEntry :=
  tbl.map fun e => if e.name ∈ names then addRoEntry e else e

def arfRoNames : List Sym :=
  ["arf_one", "arf_set", "arf_neg", "arf_set_fmpz", "arf_get_si_floor",
   "arf_add_err", "arf_sub_err", "arf_mul_err", "arf_div_err",
   "arf_set_fmpq_err", "arf_sqrt_err"]

def arbRoNames : List Sym :=
  ["arb_one", "arb_indeterminate", "arb_set", "arb_set_fmpq", "arb_neg",
   "arb_mul_2exp_si", "arb_add", "arb_sub", "arb_overlaps", "arb_mul", "arb_sqr",
   "arb_div", "arb_sqrt", "arb_hypot", "arb_exp", "arb_log", "arb_sin_cos"]

/-- `32`-row `arf` table extending `flintArfOomSpecs` via `Spec.or` with `Spec.roLiftMask`. -/
def flintArfCaAcbSpecs : List SpecEntry := liftRoList arfRoNames flintArfOomSpecs

/-- `44`-row `arb` table extending `flintArbFullSpecs` via `Spec.or` with `Spec.roLiftMask`. -/
def flintArbCaAcbSpecs : List SpecEntry := liftRoList arbRoNames flintArbFullSpecs

/-- `32`-row `acb` table extending `flintAcbFullSpecs` via `Spec.or` with `Spec.roLiftMask`. -/
def flintAcbCaSpecs : List SpecEntry :=
  [ ⟨"acb_is_finite", [i64], [i64], acbIsFiniteFullSpec, false⟩
  , ⟨"acb_zero", [i64], [], acbZeroFullSpec, false⟩
  , ⟨"acb_one", [i64], [],
      acbOneFullSpec.or (Spec.roLiftMask acbOneFullSpec (caAcbCalleeMask "acb_one")), false⟩
  , ⟨"acb_onei", [i64], [],
      acbOneiFullSpec.or (Spec.roLiftMask acbOneiFullSpec (caAcbCalleeMask "acb_onei")), false⟩
  , ⟨"acb_indeterminate", [i64], [],
      acbIndeterminateFullSpec.or
        (Spec.roLiftMask acbIndeterminateFullSpec (caAcbCalleeMask "acb_indeterminate")), false⟩
  , ⟨"acb_set", [i64, i64], [],
      acbSetFullSpec.or (Spec.roLiftMask acbSetFullSpec (caAcbCalleeMask "acb_set")), false⟩
  , ⟨"acb_set_arb", [i64, i64], [], acbSetArbFullSpec, false⟩
  , ⟨"acb_set_si", [i64, i64, i64], [i64], acbSetSiFullSpec, false⟩
  , ⟨"acb_set_fmpq", [i64, i64, i64, i64], [i64],
      acbSetFmpqFullSpec.or
        (Spec.roLiftMask acbSetFmpqFullSpec (caAcbCalleeMask "acb_set_fmpq")), false⟩
  , ⟨"acb_set_round", [i64, i64, i64, i64], [i64], acbSetRoundFullSpec, false⟩
  , ⟨"acb_neg", [i64, i64, i64], [i64], acbNegFullSpec, false⟩
  , ⟨"acb_conj", [i64, i64, i64], [i64], acbConjFullSpec, false⟩
  , ⟨"acb_contains_zero", [i64, i64], [i64], acbContainsZeroFullSpec, false⟩
  , ⟨"acb_is_zero", [i64], [i64], acbIsZeroFullSpec, false⟩
  , ⟨"acb_overlaps", [i64, i64, i64], [i64],
      acbOverlapsFullSpec.or
        (Spec.roLiftMask acbOverlapsFullSpec (caAcbCalleeMask "acb_overlaps")), false⟩
  , ⟨"acb_is_real", [i64], [i64], acbIsRealFullSpec, false⟩
  , ⟨"acb_add", [i64, i64, i64, i64, i64], [i64],
      acbAddFullSpec.or (Spec.roLiftMask acbAddFullSpec (caAcbCalleeMask "acb_add")), false⟩
  , ⟨"acb_sub", [i64, i64, i64, i64, i64], [i64],
      acbSubFullSpec.or (Spec.roLiftMask acbSubFullSpec (caAcbCalleeMask "acb_sub")), false⟩
  , ⟨"acb_mul", [i64, i64, i64, i64, i64], [i64],
      acbMulFullSpec.or (Spec.roLiftMask acbMulFullSpec (caAcbCalleeMask "acb_mul")), false⟩
  , ⟨"acb_mul_arb", [i64, i64, i64, i64, i64], [i64],
      acbMulArbFullSpec.or
        (Spec.roLiftMask acbMulArbFullSpec (caAcbCalleeMask "acb_mul_arb")), false⟩
  , ⟨"acb_inv", [i64, i64, i64, i64], [i64], acbInvFullSpec, false⟩
  , ⟨"acb_div", [i64, i64, i64, i64, i64], [i64],
      acbDivFullSpec.or (Spec.roLiftMask acbDivFullSpec (caAcbCalleeMask "acb_div")), false⟩
  , ⟨"acb_pow_ui", [i64, i64, i64, i64, i64], [i64],
      acbPowUiFullSpec.or
        (Spec.roLiftMask acbPowUiFullSpec (caAcbCalleeMask "acb_pow_ui")), false⟩
  , ⟨"acb_abs", [i64, i64, i64, i64], [i64],
      acbAbsFullSpec.or (Spec.roLiftMask acbAbsFullSpec (caAcbCalleeMask "acb_abs")), false⟩
  , ⟨"acb_arg", [i64, i64, i64, i64], [i64],
      acbArgFullSpec.or (Spec.roLiftMask acbArgFullSpec (caAcbCalleeMask "acb_arg")), false⟩
  , ⟨"acb_sqrt", [i64, i64, i64, i64], [i64],
      acbSqrtFullSpec.or (Spec.roLiftMask acbSqrtFullSpec (caAcbCalleeMask "acb_sqrt")), false⟩
  , ⟨"acb_exp", [i64, i64, i64, i64], [i64],
      acbExpFullSpec.or (Spec.roLiftMask acbExpFullSpec (caAcbCalleeMask "acb_exp")), false⟩
  , ⟨"acb_log", [i64, i64, i64, i64], [i64],
      acbLogFullSpec.or (Spec.roLiftMask acbLogTotalSpec (caAcbCalleeMask "acb_log")), false⟩
  , ⟨"acb_sin", [i64, i64, i64, i64], [i64], acbSinFullSpec, false⟩
  , ⟨"acb_cos", [i64, i64, i64, i64], [i64], acbCosFullSpec, false⟩
  , ⟨"acb_atan", [i64, i64, i64, i64], [i64], acbAtanFullSpec, false⟩
  , ⟨"acb_atanh", [i64, i64, i64, i64], [i64], acbAtanhFullSpec, false⟩ ]

/-- Closed 182-function specification environment extending `flintAcbFullEnv` with `RoRemap`. -/
abbrev flintAcbCaEnv : Env :=
  Env.ofTable
    (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++ flintAcbCaSpecs)

end

public section

theorem flintArfCaAcbSpecs_sigs :
    flintArfCaAcbSpecs.map SpecEntry.sig = flintArf_fns.map Fn.sig := rfl
theorem flintArbCaAcbSpecs_sigs :
    flintArbCaAcbSpecs.map SpecEntry.sig = flintArb_fns.map Fn.sig := rfl
theorem flintAcbCaSpecs_sigs : flintAcbCaSpecs.map SpecEntry.sig = flintAcb_fns.map Fn.sig := rfl

private theorem sat_of_liftRoList {names : List Sym} {tbl : List SpecEntry} {Γ : Env}
    (h : Γ.Sat (liftRoList names tbl)) : Γ.Sat tbl := by
  intro e he
  by_cases hin : e.name ∈ names
  · have hmem : addRoEntry e ∈ liftRoList names tbl := by
      simpa only [liftRoList, hin, ↓reduceIte] using
        List.mem_map_of_mem (f := fun e => if e.name ∈ names then addRoEntry e else e) he
    have hh := h (addRoEntry e) hmem
    intro xs m Q X hs; exact hh xs m Q X (Or.inl hs)
  · have hmem : e ∈ liftRoList names tbl := by
      simpa only [liftRoList, hin, ↓reduceIte] using
        List.mem_map_of_mem (f := fun e => if e.name ∈ names then addRoEntry e else e) he
    exact h e hmem

private def EntryLe : List SpecEntry → List SpecEntry → Prop
  | [], [] => True
  | e1 :: es1, e2 :: es2 =>
    (∃ h : e1.name = e2.name ∧ e1.as = e2.as ∧ e1.rs = e2.rs,
      Spec.Le (h.2.1 ▸ h.2.2 ▸ e1.eff) e2.eff) ∧ EntryLe es1 es2
  | _, _ => False

private theorem sat_of_entryLe {Γ : Env} :
    ∀ {l1 l2 : List SpecEntry}, Γ.Sat l2 → EntryLe l1 l2 → Γ.Sat l1
  | [], [], _, _ => Env.Sat.nil Γ
  | _ :: _, [], _, h => False.elim h
  | [], _ :: _, _, h => False.elim h
  | e1 :: es1, e2 :: es2, hSat, ⟨⟨⟨hn, ha, hr⟩, hle⟩, hRest⟩ => fun e he => by
      rcases List.mem_cons.mp he with rfl | hmem
      · cases e; cases e2; dsimp only at hn ha hr hle; subst hn; subst ha; subst hr
        exact (hSat _ List.mem_cons_self).of_le hle
      · exact sat_of_entryLe (fun x hx => hSat x (List.mem_cons_of_mem _ hx)) hRest e hmem

private theorem sat_at {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat) {e : SpecEntry}
    (hi : tbl[i]? = some e) (hn : e.noExit = false) : Γ.Has e.name e.spec :=
  h.has_of_noExit_false (List.mem_of_getElem? hi) hn

theorem sat_flintArfOomSpecs_of_caAcb {Γ : Env} (h : Γ.Sat flintArfCaAcbSpecs) :
    Γ.Sat flintArfOomSpecs := sat_of_liftRoList h

theorem sat_flintArbFullSpecs_of_caAcb {Γ : Env} (h : Γ.Sat flintArbCaAcbSpecs) :
    Γ.Sat flintArbFullSpecs := sat_of_liftRoList h

theorem sat_flintAcbFullSpecs_of_ca {Γ : Env} (h : Γ.Sat flintAcbCaSpecs) :
    Γ.Sat flintAcbFullSpecs := by
  refine sat_of_entryLe h ?_
  dsimp only [EntryLe, flintAcbFullSpecs, flintAcbCaSpecs, SpecEntry.eff]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.le_or_left⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, ⟨⟨rfl, rfl, rfl⟩, Spec.Le.refl _⟩, trivial⟩

end

private def RoHonors (ΓR : Env) (e : SpecEntry) : Prop :=
  ∀ xs1 xs2 xsR (cfg : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
    cfg.Wf → mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
    ArgsRelMask cfg (caAcbCalleeMask e.name) xs1 xs2 xsR →
    e.eff xs1 (mW.union cfg.mC1) P1 E1 → e.eff xs2 (mW.union cfg.mC2) P2 E2 →
    ΓR e.name e.as e.rs xsR (mW.union cfg.mR)
      (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg.mR ∧
        mW'.inter cfg.mR = ∅ ∧ mW'.inter cfg.mC1 = ∅ ∧ mW'.inter cfg.mC2 = ∅ ∧
        P1 r (mW'.union cfg.mC1) ∧ P2 r (mW'.union cfg.mC2))
      (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg.mR ∧
        mW'.inter cfg.mR = ∅ ∧ mW'.inter cfg.mC1 = ∅ ∧ mW'.inter cfg.mC2 = ∅ ∧
        E1 g cs ys (mW'.union cfg.mC1) ∧ E2 g cs ys (mW'.union cfg.mC2))

private theorem env_ofTable_ro_lift {tbl : List SpecEntry} {ΓR : Env}
    (hAll : ∀ e ∈ tbl, RoHonors ΓR e) :
    ∀ f as bs args1 args2 argsR (cfg : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg.Wf → mW.inter cfg.mR = ∅ → mW.inter cfg.mC1 = ∅ → mW.inter cfg.mC2 = ∅ →
      ArgsRelMask cfg (caAcbCalleeMask f) args1 args2 argsR →
      Env.ofTable tbl f as bs args1 (mW.union cfg.mC1) P1 E1 →
      Env.ofTable tbl f as bs args2 (mW.union cfg.mC2) P2 E2 →
      ΓR f as bs argsR (mW.union cfg.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg.mR ∧
          mW'.inter cfg.mR = ∅ ∧ mW'.inter cfg.mC1 = ∅ ∧ mW'.inter cfg.mC2 = ∅ ∧
          P1 r (mW'.union cfg.mC1) ∧ P2 r (mW'.union cfg.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg.mR ∧
          mW'.inter cfg.mR = ∅ ∧ mW'.inter cfg.mC1 = ∅ ∧ mW'.inter cfg.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg.mC1) ∧ E2 g cs ys (mW'.union cfg.mC2)) := by
  induction tbl with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 _; exact False.elim h1
  | cons e es ih =>
    intro f as bs a1 a2 aR cfg mW P1 E1 P2 E2 hwf hdR hd1 hd2 hrel h1 h2
    rcases h1 with ⟨⟨rfl, rfl, rfl⟩, he1⟩ | ⟨hne, ht1⟩
    · rcases h2 with ⟨_, he2⟩ | ⟨hbad, _⟩
      · exact hAll e List.mem_cons_self a1 a2 aR cfg mW P1 E1 P2 E2 hwf hdR hd1 hd2 hrel he1 he2
      · exact False.elim (hbad ⟨rfl, rfl, rfl⟩)
    · rcases h2 with ⟨hbad, _⟩ | ⟨_, ht2⟩
      · exact False.elim (hne hbad)
      · exact ih (fun e' he' => hAll e' (List.mem_cons_of_mem _ he'))
          f as bs a1 a2 aR cfg mW P1 E1 P2 E2 hwf hdR hd1 hd2 hrel ht1 ht2

private theorem roHonors_of_has {ΓR : Env} {e : SpecEntry} (hn : e.noExit = false)
    (h : ΓR.Has e.name (Spec.roLiftMask e.spec (caAcbCalleeMask e.name))) : RoHonors ΓR e := by
  intro xs1 xs2 xsR cfg mW P1 E1 P2 E2 hwf hdR hd1 hd2 hrel h1 h2
  simp only [SpecEntry.eff, hn, Bool.false_eq_true, ↓reduceIte] at h1 h2
  exact h xsR (mW.union cfg.mR) _ _
    ⟨cfg, mW, xs1, xs2, P1, P2, E1, E2, hwf, rfl, hdR, hd1, hd2, hrel, h1, h2,
      fun r mW' hdR' hd1' hd2' hp1 hp2 => ⟨mW', rfl, hdR', hd1', hd2', hp1, hp2⟩,
      fun g cs ys mW' hdR' hd1' hd2' he1 he2 => ⟨mW', rfl, hdR', hd1', hd2', he1, he2⟩⟩

private theorem roHonors_of_xfree_le {ΓR : Env} {e : SpecEntry} (hX : e.spec.XFree)
    (hHas : ΓR.Has e.name e.spec)
    (hle : Spec.Le (Spec.roLiftMask e.spec (caAcbCalleeMask e.name)) e.spec) : RoHonors ΓR e := by
  intro xs1 xs2 xsR cfg mW P1 E1 P2 E2 hwf hdR hd1 hd2 hrel h1 h2
  have h1' : e.spec xs1 (mW.union cfg.mC1) P1 E1 := by
    unfold SpecEntry.eff at h1; split at h1; exact hX _ _ _ _ _ h1; exact h1
  have h2' : e.spec xs2 (mW.union cfg.mC2) P2 E2 := by
    unfold SpecEntry.eff at h2; split at h2; exact hX _ _ _ _ _ h2; exact h2
  exact hHas.of_le hle xsR (mW.union cfg.mR) _ _
    ⟨cfg, mW, xs1, xs2, P1, P2, E1, E2, hwf, rfl, hdR, hd1, hd2, hrel, h1', h2',
      fun r mW' hdR' hd1' hd2' hp1 hp2 => ⟨mW', rfl, hdR', hd1', hd2', hp1, hp2⟩,
      fun g cs ys mW' hdR' hd1' hd2' he1 he2 => ⟨mW', rfl, hdR', hd1', hd2', he1, he2⟩⟩

private theorem roHonors_unlisted {ΓR : Env} {e : SpecEntry}
    (hmask : caAcbCalleeMask e.name = []) (hne : e.as ≠ []) : RoHonors ΓR e := by
  cases e with
  | mk n as rs sp ne =>
    cases as with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      intro xs1 xs2 xsR cfg mW P1 E1 P2 E2 _ _ _ _ hrel _ _
      dsimp only at hmask hrel; rw [hmask] at hrel; exact False.elim hrel

private theorem roHonors_of_liftRoList {ΓR : Env} {names : List Sym} {tbl : List SpecEntry}
    (h : ΓR.Sat (liftRoList names tbl)) {e : SpecEntry} (he : e ∈ tbl)
    (hin : e.name ∈ names) (hno : e.noExit = false) : RoHonors ΓR e := by
  have hmem : addRoEntry e ∈ liftRoList names tbl := by
    simpa only [liftRoList, hin, ↓reduceIte] using
      List.mem_map_of_mem (f := fun e => if e.name ∈ names then addRoEntry e else e) he
  have hh := h (addRoEntry e) hmem
  refine roHonors_of_has hno fun xs m Q X hs => hh xs m Q X ?_
  simp only [SpecEntry.eff, addRoEntry, hno, Bool.false_eq_true, ↓reduceIte]
  exact Or.inr hs

private theorem roHonors_bigNumOom {ΓR : Env} (hBn : ΓR.Sat bigNumOomSpecs) :
    ∀ e ∈ bigNumOomSpecs, RoHonors ΓR e := by
  intro e he; simp only [bigNumOomSpecs, List.mem_append] at he
  rcases he with (hl | hb) | hr
  · simp only [limbPrimSpecs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact roHonors_unlisted rfl (by decide)
  · simp only [biCoreOomSpecs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (by xfree)
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl) roLift_bi_is_neg
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl) roLift_bi_from_i64
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (by xfree)
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl) roLift_bi_cmp
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl) roLift_bi_neg
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl)
        (roLift_bi_bin (f := (· + ·)) (cost := fun na nb => max na nb + 2)
          (scrReq := fun na nb => na + nb + max na nb + 1) rfl rfl)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl)
        (roLift_bi_bin (f := (· - ·)) (cost := fun na nb => max na nb + 2)
          (scrReq := fun na nb => na + nb + max na nb + 1) rfl rfl)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl)
        (roLift_bi_bin (f := (· * ·)) (cost := fun na nb => na + nb + 1)
          (scrReq := fun na nb => 2 * (na + nb)) (by
            funext ⟨pool, a, b, ⟨⟩⟩ m Q X
            simp only [biMulSpec, Nat.add_assoc]) rfl)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hBn.has_of_noExit_false (by simp [bigNumOomSpecs, biCoreOomSpecs]) rfl) roLift_bi_divmod
    · exact roHonors_unlisted rfl (by decide)
  · simp only [brCoreOomSpecs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact roHonors_unlisted rfl (by decide)

private theorem roHonors_flintMag {ΓR : Env} (hMag : ΓR.Sat flintMagSpecs) :
    ∀ e ∈ flintMagSpecs, RoHonors ΓR e := by
  intro e he; simp only [flintMagSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_const (v := some 0) rfl)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_const (v := some 1) rfl)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_const (v := none) rfl)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_pred (f := fun v => if v = some 0 then 1#64 else 0#64) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_pred (f := fun v => if v ≠ none then 1#64 else 0#64) rfl)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      roLift_mag_set
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      roLift_mag_set_ui
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      roLift_mag_set_ui_2exp_si
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_ui (P := fun x v => magLe v (some (x.toNat : Rat))) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_un_param (P := fun x e vz => magLe (magMul2ExpOpt x e.toInt) vz) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_bin_param (P := fun x y vz => magLe (magAddOpt x y) vz) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_bin_param (P := fun x y vz => magLe vz (magSubLowerOpt x y)) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_bin_param (P := fun x y vz => magLe (magMulOpt x y) vz) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_bin_param (P := fun x y vz => magLe (magDivOpt x y) vz) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_un2 (P := magSqrtUpper) rfl)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_un_param (P := fun x e vz => magLe (magPowOpt x e.toNat) vz) rfl)
  · exact roHonors_of_xfree_le (by xfree) (hMag.has (by simp [flintMagSpecs]) (by xfree))
      (roLift_mag_un_param (P := fun x n vz => magLe (magGeomOpt x n.toNat) vz) rfl)

private theorem roHonors_flintArf {ΓR : Env} (hArf : ΓR.Sat flintArfCaAcbSpecs) :
    ∀ e ∈ flintArfOomSpecs, RoHonors ΓR e := by
  have hArf0 := sat_flintArfOomSpecs_of_caAcb hArf
  intro e he
  by_cases hin : e.name ∈ arfRoNames
  · have hno : e.noExit = false := by
      simp only [flintArfOomSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> rfl
    exact roHonors_of_liftRoList hArf he hin hno
  · simp only [flintArfOomSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact roHonors_of_xfree_le (by xfree) (has_arb_ctx_alloc hArf0) roLift_arb_ctx_alloc
    · exact roHonors_of_xfree_le (by xfree) (has_arf_bi_bitlen hArf0) roLift_arf_bi_bitlen
    · exact roHonors_of_xfree_le (by xfree) (has_arf_bi_top64 hArf0) roLift_arf_bi_top64
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_bi_shl
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_bi_shr_rnd
    · exact roHonors_of_xfree_le (by xfree) (has_arf_zero hArf0)
        (roLift_arf_const_special (Or.inl rfl))
    · exact absurd (by simp [arfRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arf_pos_inf hArf0)
        (roLift_arf_const_special (Or.inr (Or.inl rfl)))
    · exact roHonors_of_xfree_le (by xfree) (has_arf_neg_inf hArf0)
        (roLift_arf_const_special (Or.inr (Or.inr (Or.inl rfl))))
    · exact roHonors_of_xfree_le (by xfree) (has_arf_nan hArf0)
        (roLift_arf_const_special (Or.inr (Or.inr (Or.inr rfl))))
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_is_zero
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_is_finite
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_is_nan
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_sgn
    · exact absurd (by simp [arfRoNames]) hin
    · exact absurd (by simp [arfRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_set_si
    · exact absurd (by simp [arfRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_set_round_fmpz_err
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_get_mag
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_get_mag_lower
    · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
        (hArf0.has_of_noExit_false (by simp [flintArfOomSpecs]) rfl) roLift_arf_cmp_abs_mag
    all_goals exact absurd (by simp [arfRoNames]) hin

private theorem roHonors_flintArb {ΓR : Env} (hArb : ΓR.Sat flintArbCaAcbSpecs) :
    ∀ e ∈ flintArbFullSpecs, RoHonors ΓR e := by
  have hArb0 := sat_flintArbFullSpecs_of_caAcb hArb
  intro e he
  by_cases hin : e.name ∈ arbRoNames
  · have hno : e.noExit = false := by
      simp only [flintArbFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> rfl
    exact roHonors_of_liftRoList hArb he hin hno
  · simp only [flintArbFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact roHonors_of_xfree_le (by xfree) (has_arb_is_finite hArb0) roLift_arb_is_finite
    · exact roHonors_of_xfree_le (by xfree) (has_arb_zero hArb0) roLift_arb_zero
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_set_si hArb0) roLift_arb_set_si
    · exact roHonors_unlisted rfl (by decide)
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_set_round hArb0) roLift_arb_set_round
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_contains_zero hArb0) roLift_arb_contains_zero
    · exact roHonors_of_xfree_le (by xfree) (has_arb_is_zero hArb0) roLift_arb_is_zero
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_is_positive hArb0) roLift_arb_is_positive
    · exact roHonors_of_xfree_le (by xfree) (has_arb_is_negative hArb0) roLift_arb_is_negative
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_cmp_prec hArb0) roLift_arb_cmp_prec
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact roHonors_unlisted rfl (by decide)
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_mul_si hArb0)
        (roLift_arb_scalar_si (P := fun vx c vr =>
          ∀ r, vx.contains r → vr.contains (r * CReal.ofRat (c.toInt : Rat))) rfl)
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_div_si hArb0)
        (roLift_arb_scalar_si (P := fun vx c vr =>
          ∀ r, vx.contains r → c.toInt ≠ 0 → vr.contains (r / CReal.ofRat (c.toInt : Rat))) rfl)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_inv hArb0)
        (roLift_arb_unary_full none (fun rx => rx ≠ 0) (·⁻¹) true)
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_of_xfree_le (by xfree) (has_arb_atan_small hArb0)
        (roLift_arb_unary_full (some (2 ^ 28)) (fun _ => True) cAtan false)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_atan hArb0)
        (roLift_arb_unary_full (some (2 ^ 27)) (fun _ => True) cAtan false)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_const_pi hArb0)
        (roLift_arb_const_full (2 ^ 27) cPi)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_atanh_small hArb0)
        (roLift_arb_unary_full (some (2 ^ 28)) (fun rx => -(1 : CReal) < rx ∧ rx < 1) cAtanh true)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_const_log2 hArb0)
        (roLift_arb_const_full (2 ^ 27) cLog2)
    · exact roHonors_of_xfree_le (by xfree) (has_arb_mag_expm1_upper hArb0)
        roLift_arb_mag_expm1_upper
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact absurd (by simp [arbRoNames]) hin
    · exact roHonors_unlisted rfl (by decide)

private theorem spec_roLiftMask_mono {as bs : List Ty} {S T : Spec as bs} {mask : List (Option Nat)}
    (hle : S.Le T) : (Spec.roLiftMask S mask).Le (Spec.roLiftMask T mask) := by
  rintro xsR m Q X ⟨cfg, mW, xs1, xs2, P1, P2, E1, E2, hwf, hm, hdR, hd1, hd2,
    hrel, hs1, hs2, hQ, hX⟩
  exact ⟨cfg, mW, xs1, xs2, P1, P2, E1, E2, hwf, hm, hdR, hd1, hd2, hrel,
    hle _ _ _ _ hs1, hle _ _ _ _ hs2, hQ, hX⟩

private theorem acbLogFullSpec_le_total : Spec.Le acbLogFullSpec acbLogTotalSpec := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨hprec, h⟩
  refine ⟨hprec, ?_⟩
  rcases h with ⟨pool, scr, cap, st, vz, R, hwf, hc, hp, hf, hm, hQ⟩ |
    ⟨pool, scr, cap, st, vz, R, heq, hwf, hc, hp, hf, hm, hQ⟩
  · exact Or.inl ⟨pool, scr, cap, st, vz, R, hwf, hc, hp, hf, hm,
      fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' => (hQ rc st' vr m' h01 hw he).1 h1
        (fun w hw _ => hinc w hw trivial) hm', (hQ rc st' vr m' h01 hw he).2⟩⟩
  · exact Or.inr ⟨pool, scr, cap, st, vz, R, heq, hwf, hc, hp, hf, hm,
      fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' => (hQ rc st' vr m' h01 hw he).1 h1
        (fun w hw _ => hinc w hw trivial) hm', (hQ rc st' vr m' h01 hw he).2⟩⟩

private theorem roHonors_flintAcb {ΓR : Env} (hAcb : ΓR.Sat flintAcbCaSpecs) :
    ∀ e ∈ flintAcbFullSpecs, RoHonors ΓR e := by
  have hAcb0 := sat_flintAcbFullSpecs_of_ca hAcb
  intro e he; simp only [flintAcbFullSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact roHonors_of_xfree_le (by xfree) (has_acb_is_finite hAcb0) roLift_acb_is_finite
  · exact roHonors_of_xfree_le (by xfree) (has_acb_zero hAcb0) roLift_acb_zero
  · exact roHonors_of_has rfl ((sat_at hAcb 2 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 3 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 4 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 5 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_has rfl ((sat_at hAcb 8 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_xfree_le (Spec.XFree.or (by xfree) (by xfree))
      (has_acb_set_round hAcb0) roLift_acb_set_round
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_xfree_le (by xfree) (has_acb_contains_zero hAcb0) roLift_acb_contains_zero
  · exact roHonors_of_xfree_le (by xfree) (has_acb_is_zero hAcb0) roLift_acb_is_zero
  · exact roHonors_of_has rfl ((sat_at hAcb 14 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_xfree_le (by xfree) (has_acb_is_real hAcb0) roLift_acb_is_real
  · exact roHonors_of_has rfl ((sat_at hAcb 16 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 17 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 18 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 19 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_of_has rfl ((sat_at hAcb 21 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 22 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 23 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 24 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 25 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl ((sat_at hAcb 26 rfl rfl).of_le Spec.le_or_right)
  · exact roHonors_of_has rfl
      (((sat_at hAcb 27 rfl rfl).of_le Spec.le_or_right).of_le
        (spec_roLiftMask_mono acbLogFullSpec_le_total))
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)
  · exact roHonors_unlisted rfl (by decide)

/-! ## 5. `acb_log_total_wp` & Closed Segment Certificates (`flint{Arf,Arb,Acb}Ca*SegCert`) -/

private def RoLiftPlan (names : List Sym) : List Fn → List SpecEntry → Prop
  | [], _ => True
  | _ :: _, [] => False
  | f :: fs, e :: es =>
    (e.name ∈ names → e.noExit = false ∧ (caAcbCalleeMask e.name).length = e.as.length ∧
      f.Wf ∧ RoChecked (caAcbCalleeMask f.name) f.body) ∧ RoLiftPlan names fs es

private theorem tableImpl_liftRoList {Γ1 ΓR : Env} {names : List Sym}
    (hΓ : ∀ f as' bs' args1 args2 argsR (cfg' : RoCfg) (mW : Mem 64) P1 E1 P2 E2,
      cfg'.Wf → mW.inter cfg'.mR = ∅ → mW.inter cfg'.mC1 = ∅ → mW.inter cfg'.mC2 = ∅ →
      ArgsRelMask cfg' (caAcbCalleeMask f) args1 args2 argsR →
      Γ1 f as' bs' args1 (mW.union cfg'.mC1) P1 E1 →
      Γ1 f as' bs' args2 (mW.union cfg'.mC2) P2 E2 →
      ΓR f as' bs' argsR (mW.union cfg'.mR)
        (fun r m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          P1 r (mW'.union cfg'.mC1) ∧ P2 r (mW'.union cfg'.mC2))
        (fun g cs ys m' => ∃ mW' : Mem 64, m' = mW'.union cfg'.mR ∧
          mW'.inter cfg'.mR = ∅ ∧ mW'.inter cfg'.mC1 = ∅ ∧ mW'.inter cfg'.mC2 = ∅ ∧
          E1 g cs ys (mW'.union cfg'.mC1) ∧ E2 g cs ys (mW'.union cfg'.mC2))) :
    ∀ {fns : List Fn} {specs : List SpecEntry},
      TableImpl Γ1 fns specs → TableImpl ΓR fns specs → RoLiftPlan names fns specs →
      TableImpl ΓR fns (liftRoList names specs)
  | [], _, _, _, _ => trivial
  | _ :: _, [], h1, _, _ => False.elim h1
  | f :: fs, e :: es, ⟨⟨⟨hn, ha, hr⟩, hImpl1⟩, hRest1⟩,
      ⟨⟨_, hImplR⟩, hRestR⟩, ⟨hHead, hTail⟩ => by
    refine ⟨?_, tableImpl_liftRoList hΓ hRest1 hRestR hTail⟩
    dsimp only [liftRoList, List.map]
    by_cases hin : e.name ∈ names
    · simp only [hin, ↓reduceIte, addRoEntry]
      obtain ⟨hnoE, hmlen, hwfF, hChk⟩ := hHead hin
      cases f with | mk fnName as' rs' body =>
      cases e with | mk eName eas ers espec eno =>
      dsimp only at hn ha hr hnoE hmlen hwfF hChk hImpl1 hImplR
      subst hn; subst ha; subst hr; subst hnoE
      exact ⟨⟨rfl, rfl, rfl⟩,
        Spec.impl_or hImplR (wp_roLiftMask_of_checked hmlen hwfF hImpl1 hChk hΓ)⟩
    · simp only [hin, ↓reduceIte]
      exact ⟨⟨hn, ha, hr⟩, hImplR⟩

private theorem sat_flintArfOomEnv :
    flintArfOomEnv.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie (by decide : flintArfMod.checkAcyclicTrie = true)
    (rfl : (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.name =
      flintArfMod.fns.map Fn.name))

private theorem sat_flintArbFullEnv :
    flintArbFullEnv.Sat
      (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs) :=
  Env.Sat.ofTable_self
    (nodup_of_checkAcyclicTrie flintArbMod_checkAcyclicTrie (names_eq_of_sigs_eq flintArbMod_sigs))

private theorem sat_flintAcbFullEnv :
    flintAcbFullEnv.Sat
      (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs) :=
  Env.Sat.ofTable_self
    (nodup_of_checkAcyclicTrie flintAcbMod_checkAcyclicTrie (names_eq_of_sigs_eq flintAcbMod_sigs))

private theorem acb_log_zero_wp (Γ : Env)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbCz : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    {ctx pool scr res z prec : BitVec 64} {cap : Nat} {st : PoolState} {vz : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hvz0 : vz.contains (0, 0))
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆
      (if res = z then AcbAt st res vz else AcbSlot res ⋆ AcbAt st z vz) ⋆ R) m)
    (hQ : ∀ m1, (AcbCtxPtrs ctx pool st scr cap ⋆
      AcbAt st res (.indet, .indet) ⋆ (if res = z then emp else AcbAt st z vz) ⋆ R) m1 →
      Q (1#64, ()) m1) :
    Func.wp Γ acb_log.body (ctx, res, z, prec, ()) m Q X := by
  dsimp only [Func.wp, acb_log, acb_log_body]
  have hToFail : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbSlot res ⋆
      (if res = z then emp else AcbAt st z vz) ⋆ R) m := by
    by_cases h : res = z
    · simp only [h, ↓reduceIte] at hm ⊢
      have hs := acbAt_to_slot_sep (by framecalc using hm : (AcbAt st z vz ⋆ _) m)
      framecalc using hs
    · simp only [h, ↓reduceIte] at hm ⊢; framecalc using hm
  have hHasZ : ∃ Rz : Mem 64 → Prop, (AcbCtxPtrs ctx pool st scr cap ⋆ AcbAt st z vz ⋆ Rz) m := by
    by_cases h : res = z
    · simp only [h, ↓reduceIte] at hm; exact ⟨R, by framecalc using hm⟩
    · simp only [h, ↓reduceIte] at hm; exact ⟨AcbSlot res ⋆ R, by framecalc using hm⟩
  refine wp_join_state_pure (α := Unit) (fun _ => ()) (fun _ => True) ?_ ?_
  · intro _ _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ (if res = z then emp else AcbAt st z vz) ⋆ R,
      hwf, by framecalc using hToFail, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold; exact hQ m1 (by framecalc using hm1)
  intro Jind hJind; obtain ⟨Rz, hmz⟩ := hHasZ
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, AcbCtxPtrs ctx pool st scr cap ⋆ Rz, hwf, by framecalc using hmz, ?_⟩
  dsimp only; fbranch _hf0 _hfNz; · wp_unfold; exact hJind () trivial
  wp_unfold
  refine ⟨pool, loadVal_cell64 (by unfold AcbCtxPtrs at hmz; framecalc using hmz), ?_⟩
  refine wp_call_spec hAcbCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆ region scr cap ⋆ Rz, hwf,
    by unfold AcbCtxPtrs at hmz; framecalc using hmz, fun rc _ hcz => ?_⟩
  dsimp only; fbranch _hczNz hczZ
  · wp_unfold; exact hJind () trivial
  · exact False.elim (hcz hczZ hvz0)

private theorem acb_log_total_wp (hLaws : RealTransLaws) :
    ∀ xs m Q X, acbLogTotalSpec xs m Q X → Func.wp flintAcbFullEnv acb_log.body xs m Q X := by
  have hSat := sat_flintAcbFullEnv
  have hAcbSat : flintAcbFullEnv.Sat flintAcbFullSpecs := hSat.right
  have hAcbImpl := flintAcbSegCert hLaws flintAcbFullEnv hSat.left hAcbSat
  have hLogFull : ∀ xs m Q X, acbLogFullSpec xs m Q X →
      Func.wp flintAcbFullEnv acb_log.body xs m Q X := by
    have hnd := nodup_of_checkAcyclicTrie flintAcbMod_checkAcyclicTrie
      (names_eq_of_sigs_eq flintAcbMod_sigs)
    have hndA : (flintAcbFullSpecs.map SpecEntry.name).Nodup := by
      simp only [List.map_append] at hnd; exact (List.nodup_append.mp hnd).2.1
    have hAll := Env.ofTable_sound (names_eq_of_sigs_eq flintAcbFullSpecs_sigs ▸ hndA) hAcbImpl
    intro xs m Q X hs
    exact hAll acb_log (by simp [flintAcb_fns]) xs m Q X
      (Env.ofTable_of_mem (e := ⟨"acb_log", [i64, i64, i64, i64], [i64], acbLogFullSpec, false⟩)
        (by simp [flintAcbFullSpecs]) hndA hs)
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨hprec, hun⟩
  rcases hun with ⟨pool, scr, cap, st, vz, R, hwf, hc, hp, hf, hm, hQ⟩ |
    ⟨pool, scr, cap, st, vz, R, heq, hwf, hc, hp, hf, hm, hQ⟩
  · by_cases h0 : vz.contains (0, 0)
    · have hne : res ≠ z :=
        acbSlot_ne_acbAt (by framecalc using hm : (AcbSlot res ⋆ AcbAt st z vz ⋆ _) m)
      refine acb_log_zero_wp flintAcbFullEnv (has_acb_is_finite hAcbSat)
        (has_acb_contains_zero hAcbSat) (has_acb_indeterminate hAcbSat) hwf h0
        (by simp only [hne, ↓reduceIte]; framecalc using hm) fun m1 hm1 => ?_
      simp only [hne, ↓reduceIte] at hm1
      exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) (by framecalc using hm1)
    · exact hLogFull _ m Q X ⟨hprec, Or.inl ⟨pool, scr, cap, st, vz, R, hwf, hc, hp, hf, hm,
        fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' => (hQ rc st' vr m' h01 hw he).1 h1
          (fun w hw _ => hinc w hw (fun hw0 => h0 (hw0 ▸ hw))) hm',
          (hQ rc st' vr m' h01 hw he).2⟩⟩⟩
  · subst heq; by_cases h0 : vz.contains (0, 0)
    · refine acb_log_zero_wp flintAcbFullEnv (has_acb_is_finite hAcbSat)
        (has_acb_contains_zero hAcbSat) (has_acb_indeterminate hAcbSat) hwf h0
        (by simp only [↓reduceIte]; framecalc using hm) fun m1 hm1 => ?_
      simp only [↓reduceIte] at hm1
      exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) (by framecalc using hm1)
    · exact hLogFull _ m Q X ⟨hprec, Or.inr ⟨pool, scr, cap, st, vz, R, rfl, hwf, hc, hp, hf, hm,
        fun rc st' vr m' h01 hw he => ⟨fun h1 hinc hm' => (hQ rc st' vr m' h01 hw he).1 h1
          (fun w hw _ => hinc w hw (fun hw0 => h0 (hw0 ▸ hw))) hm',
          (hQ rc st' vr m' h01 hw he).2⟩⟩⟩

public section

/-- Closed `Γ`-parametric segment certificate for all `32` `arf_*` functions under
`flintArfCaAcbSpecs`. -/
theorem flintArfCaAcbSegCert :
    SegCert (bigNumOomSpecs ++ flintMagSpecs) flintArf_fns flintArfCaAcbSpecs := by
  intro Γ hDeps hOwn
  have hBase1 := flintArfOomSegCert flintArfOomEnv sat_flintArfOomEnv.left sat_flintArfOomEnv.right
  have hBaseR := flintArfOomSegCert Γ hDeps (sat_flintArfOomSpecs_of_caAcb hOwn)
  have hΓ := env_ofTable_ro_lift (ΓR := Γ)
    (tbl := bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs)
    fun e he => by
      simp only [List.mem_append] at he
      rcases he with (hbn | hmag) | harf
      · exact roHonors_bigNumOom hDeps.left e hbn
      · exact roHonors_flintMag hDeps.right e hmag
      · exact roHonors_flintArf hOwn e harf
  refine tableImpl_liftRoList hΓ hBase1 hBaseR ?_
  dsimp only [RoLiftPlan, flintArf_fns, flintArfOomSpecs]
  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arf_one_wf, checkRo_arf_one⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arf_set_wf, checkRo_arf_set⟩,
    fun _ => ⟨rfl, rfl, arf_neg_wf, checkRo_arf_neg⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arf_set_fmpz_wf, checkRo_arf_set_fmpz⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arf_get_si_floor_wf, checkRo_arf_get_si_floor⟩,
    fun _ => ⟨rfl, rfl, arf_add_err_wf, checkRo_arf_add_err⟩,
    fun _ => ⟨rfl, rfl, arf_sub_err_wf, checkRo_arf_sub_err⟩,
    fun _ => ⟨rfl, rfl, arf_mul_err_wf, checkRo_arf_mul_err⟩,
    fun _ => ⟨rfl, rfl, arf_div_err_wf, checkRo_arf_div_err⟩,
    fun _ => ⟨rfl, rfl, arf_set_fmpq_err_wf, checkRo_arf_set_fmpq_err⟩,
    fun _ => ⟨rfl, rfl, arf_sqrt_err_wf, checkRo_arf_sqrt_err⟩, trivial⟩

/-- Closed `Γ`-parametric segment certificate for all `44` `arb_*` functions under
`flintArbCaAcbSpecs`. -/
theorem flintArbCaAcbSegCert :
    SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs)
      flintArb_fns flintArbCaAcbSpecs := by
  intro Γ hDeps hOwn
  have hBase1 := flintArbSegCert flintArbFullEnv sat_flintArbFullEnv.left sat_flintArbFullEnv.right
  have hBaseR := flintArbSegCert Γ
    (Env.Sat.append hDeps.left (sat_flintArfOomSpecs_of_caAcb hDeps.right))
    (sat_flintArbFullSpecs_of_caAcb hOwn)
  have hΓ := env_ofTable_ro_lift (ΓR := Γ)
    (tbl := bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs)
    fun e he => by
      simp only [List.mem_append] at he
      rcases he with ((hbn | hmag) | harf) | harb
      · exact roHonors_bigNumOom hDeps.left.left e hbn
      · exact roHonors_flintMag hDeps.left.right e hmag
      · exact roHonors_flintArf hDeps.right e harf
      · exact roHonors_flintArb hOwn e harb
  refine tableImpl_liftRoList hΓ hBase1 hBaseR ?_
  dsimp only [RoLiftPlan, flintArb_fns, flintArbFullSpecs]
  exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_one_wf, checkRo_arb_one⟩,
    fun _ => ⟨rfl, rfl, arb_indeterminate_wf, checkRo_arb_indeterminate⟩,
    fun _ => ⟨rfl, rfl, arb_set_wf, checkRo_arb_set⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_set_fmpq_wf, checkRo_arb_set_fmpq⟩,
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_neg_wf, checkRo_arb_neg⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_mul_2exp_si_wf, checkRo_arb_mul_2exp_si⟩,
    fun _ => ⟨rfl, rfl, arb_add_wf, checkRo_arb_add⟩,
    fun _ => ⟨rfl, rfl, arb_sub_wf, checkRo_arb_sub⟩,
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_overlaps_wf, checkRo_arb_overlaps⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_mul_wf, checkRo_arb_mul⟩,
    fun _ => ⟨rfl, rfl, arb_sqr_wf, checkRo_arb_sqr⟩,
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_div_wf, checkRo_arb_div⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_sqrt_wf, checkRo_arb_sqrt⟩,
    fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_hypot_wf, checkRo_arb_hypot⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => ⟨rfl, rfl, arb_exp_wf, checkRo_arb_exp⟩,
    fun _ => ⟨rfl, rfl, arb_log_wf, checkRo_arb_log⟩,
    fun _ => ⟨rfl, rfl, arb_sin_cos_wf, checkRo_arb_sin_cos⟩,
    fun h => absurd h (by decide), trivial⟩

/-- Closed `Γ`-parametric segment certificate for all `32` `acb_*` functions under
`flintAcbCaSpecs`. -/
theorem flintAcbCaSegCert (hLaws : RealTransLaws) :
    SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs)
      flintAcb_fns flintAcbCaSpecs := by
  intro Γ hDeps hOwn
  have hBase1 := flintAcbSegCert hLaws flintAcbFullEnv sat_flintAcbFullEnv.left
    sat_flintAcbFullEnv.right
  have hBaseR := flintAcbSegCert hLaws Γ
    (Env.Sat.append
      (Env.Sat.append hDeps.left.left (sat_flintArfOomSpecs_of_caAcb hDeps.left.right))
      (sat_flintArbFullSpecs_of_caAcb hDeps.right)) (sat_flintAcbFullSpecs_of_ca hOwn)
  have hΓ := env_ofTable_ro_lift (ΓR := Γ)
    (tbl := bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
      flintAcbFullSpecs)
    fun e he => by
      simp only [List.mem_append] at he
      rcases he with (((hbn | hmag) | harf) | harb) | hacb
      · exact roHonors_bigNumOom hDeps.left.left.left e hbn
      · exact roHonors_flintMag hDeps.left.left.right e hmag
      · exact roHonors_flintArf hDeps.left.right e harf
      · exact roHonors_flintArb hDeps.right e harb
      · exact roHonors_flintAcb hOwn e hacb
  simp only [TableImpl, flintAcb_fns, flintAcbFullSpecs, flintAcbCaSpecs] at hBase1 hBaseR ⊢
  rcases hBase1 with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16,
    i17, i18, i19, i20, i21, i22, i23, i24, i25, i26, i27, i28, i29, i30, i31, i32, _⟩
  rcases hBaseR with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
    r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, _⟩
  exact ⟨r1, r2,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r3.2
      (wp_roLiftMask_of_checked rfl acb_one_wf i3.2 checkRo_acb_one hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r4.2
      (wp_roLiftMask_of_checked rfl acb_onei_wf i4.2 checkRo_acb_onei hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r5.2
      (wp_roLiftMask_of_checked rfl acb_indeterminate_wf i5.2 checkRo_acb_indeterminate hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r6.2
      (wp_roLiftMask_of_checked rfl acb_set_wf i6.2 checkRo_acb_set hΓ)⟩,
    r7, r8,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r9.2
      (wp_roLiftMask_of_checked rfl acb_set_fmpq_wf i9.2 checkRo_acb_set_fmpq hΓ)⟩,
    r10, r11, r12, r13, r14,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r15.2
      (wp_roLiftMask_of_checked rfl acb_overlaps_wf i15.2 checkRo_acb_overlaps hΓ)⟩,
    r16,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r17.2
      (wp_roLiftMask_of_checked rfl acb_add_wf i17.2 checkRo_acb_add hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r18.2
      (wp_roLiftMask_of_checked rfl acb_sub_wf i18.2 checkRo_acb_sub hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r19.2
      (wp_roLiftMask_of_checked rfl acb_mul_wf i19.2 checkRo_acb_mul hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r20.2
      (wp_roLiftMask_of_checked rfl acb_mul_arb_wf i20.2 checkRo_acb_mul_arb hΓ)⟩,
    r21,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r22.2
      (wp_roLiftMask_of_checked rfl acb_div_wf i22.2 checkRo_acb_div hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r23.2
      (wp_roLiftMask_of_checked rfl acb_pow_ui_wf i23.2 checkRo_acb_pow_ui hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r24.2
      (wp_roLiftMask_of_checked rfl acb_abs_wf i24.2 checkRo_acb_abs hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r25.2
      (wp_roLiftMask_of_checked rfl acb_arg_wf i25.2 checkRo_acb_arg hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r26.2
      (wp_roLiftMask_of_checked rfl acb_sqrt_wf i26.2 checkRo_acb_sqrt hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r27.2
      (wp_roLiftMask_of_checked rfl acb_exp_wf i27.2 checkRo_acb_exp hΓ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or r28.2
      (wp_roLiftMask_of_checked rfl acb_log_wf (acb_log_total_wp hLaws) checkRo_acb_log hΓ)⟩,
    r29, r30, r31, r32, trivial⟩

/-- Closed whole-module soundness for all `182` functions in `flintAcbMod` under `flintAcbCaEnv`. -/
theorem flintAcbCaMod_ok (hLaws : RealTransLaws) : ModuleOk flintAcbCaEnv flintAcbMod := by
  have hMagSigs : flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl
  have hSigs : (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
      flintAcbCaSpecs).map SpecEntry.sig = flintAcbMod.fns.map Fn.sig := by
    simp only [flintAcbMod, List.map_append, bigNumOomSpecs_sigs, hMagSigs,
      flintArfCaAcbSpecs_sigs, flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs]
  refine ModuleOk.ofCanonicalTrie flintAcbMod_checkAcyclicTrie flintAcbMod_allFns_wf
    (names_eq_of_sigs_eq hSigs) (fun Γ hSat => ?_)
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (bigNumOomSegCert Γ (Env.Sat.nil Γ) hSat.left.left.left.left)
          bigNumOomSpecs_sigs
          (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hSat.left.left.left.right))
        (by simp only [List.map_append, bigNumOomSpecs_sigs, hMagSigs])
        (flintArfCaAcbSegCert Γ hSat.left.left.left hSat.left.left.right))
      (by simp only [List.map_append, bigNumOomSpecs_sigs, hMagSigs, flintArfCaAcbSpecs_sigs])
      (flintArbCaAcbSegCert Γ hSat.left.left hSat.left.right))
    (by simp only [List.map_append, bigNumOomSpecs_sigs, hMagSigs, flintArfCaAcbSpecs_sigs,
          flintArbCaAcbSpecs_sigs])
    (flintAcbCaSegCert hLaws Γ hSat.left hSat.right)

end

/-! ## 6. Twelve `Reads`-Mode `CaDeps` Bridges & `acb_*_ca_wp` Theorems -/

private theorem pow_128_le {k : Nat} (hk : 7 ≤ k) : 128 ≤ 2 ^ k := by
  have h1 : (2 ^ 7 : Nat) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h2 : (2 ^ 7 : Nat) = 128 := by decide
  omega

private theorem ca_ro1_cfg {mW mR : Mem 64} {pR p1 p2 : BitVec 64} {sz : Nat} (hsz : sz ≤ 80)
    (h1W : ∀ r < 256, p1 + BitVec.ofNat 64 r ∉ mW)
    (h2W : ∀ r < 256, p2 + BitVec.ofNat 64 r ∉ mW)
    (h12 : ∀ r1 < 256, ∀ r2 < 256, p1 + BitVec.ofNat 64 r1 ≠ p2 + BitVec.ofNat 64 r2)
    (hdom1 : ∀ k, k ∈ copyBytesAt mR pR p1 sz ↔ inByteIv p1 sz k)
    (hdom2 : ∀ k, k ∈ copyBytesAt mR pR p2 sz ↔ inByteIv p2 sz k)
    (hget1 : ∀ j < sz, (copyBytesAt mR pR p1 sz)[p1 + BitVec.ofNat 64 j]? =
      mR[pR + BitVec.ofNat 64 j]? ∧ (mR[pR + BitVec.ofNat 64 j]?).isSome)
    (hget2 : ∀ j < sz, (copyBytesAt mR pR p2 sz)[p2 + BitVec.ofNat 64 j]? =
      mR[pR + BitVec.ofNat 64 j]? ∧ (mR[pR + BitVec.ofNat 64 j]?).isSome) :
    let mC1 := copyBytesAt mR pR p1 sz
    let mC2 := copyBytesAt mR pR p2 sz
    (⟨mC1, mC2, mR, [⟨p1, p2, pR, sz⟩]⟩ : RoCfg).Wf ∧ mW.inter mC1 = ∅ ∧ mW.inter mC2 = ∅ := by
  intro mC1 mC2
  have hd1 : mW.inter mC1 = ∅ := disjoint_of_inByteIv_not_mem hdom1 (fun j hj => h1W j (by omega))
  have hd2 : mW.inter mC2 = ∅ := disjoint_of_inByteIv_not_mem hdom2 (fun j hj => h2W j (by omega))
  have hd12 : mC1.inter mC2 = ∅ := eq_empty_iff_forall_not_mem.mpr fun k hk => by
    rw [inter_eq, mem_inter_iff, hdom1 k, hdom2 k] at hk
    obtain ⟨⟨j1, hj1, he1⟩, ⟨j2, hj2, he2⟩⟩ := hk
    exact h12 j1 (by omega) j2 (by omega) (he1.symm.trans he2)
  exact ⟨⟨hd12, fun e he j hj => by
    simp only [List.mem_singleton] at he; subst he
    exact ⟨(hget1 j hj).1, (hget2 j hj).1, (hget1 j hj).2⟩⟩, hd1, hd2⟩

private theorem ca_ctx_res_free_blocks {ctx pool scr res : BitVec 64} {cap : Nat} {st : PoolState}
    {mW : Mem 64} {PRes : Mem 64 → Prop} (hwf : st.Wf)
    (hdom : ∀ m0, PRes m0 → ∀ k, k ∈ m0 ↔ inByteIv res 80 k)
    (hW : (CaArbCtxPtrs ctx pool scr cap st ⋆ PRes) mW) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (AcbCtxPtrs ctx pool st scr cap ⋆ PRes) mW ∧
    ∃ p1 p2 : BitVec 64,
      (∀ r < 256, p1 + BitVec.ofNat 64 r ∉ mW) ∧ (∀ r < 256, p2 + BitVec.ofNat 64 r ∉ mW) ∧
      (∀ r1 < 256, ∀ r2 < 256, p1 + BitVec.ofNat 64 r1 ≠ p2 + BitVec.ofNat 64 r2) := by
  obtain ⟨mCtx, mRes, huW, hdCR, ⟨hcap, hpos, hfit, hAcbCtx⟩, hRes⟩ := sep_iff.mp hW
  have h50 := pow_128_le (k := 50) (by decide); have h58 := pow_128_le (k := 58) (by decide)
  have hcov : ∀ k ∈ mW,
      arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length st.scratch.length k ∨
      ∃ iv ∈ [(res, 80)], inByteIv iv.1 iv.2 k := fun k hk => by
    rw [← huW, union_eq, mem_union_iff] at hk
    rcases hk with h1 | h2
    · exact Or.inl ((acbCtxPtrs_dom hAcbCtx k).mp h1)
    · exact Or.inr ⟨(res, 80), List.mem_cons_self, (hdom mRes hRes k).mp h2⟩
  exact ⟨hcap, hpos, hfit, sep_iff.mpr ⟨mCtx, mRes, huW, hdCR, hAcbCtx, hRes⟩,
    caArbCtx_free_blocks hwf hcap hcov
      (fun iv hiv => by simp only [List.mem_singleton] at hiv; subst hiv; omega)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)⟩

private theorem sep_pack_w_c {A B C : Mem 64 → Prop} {mW mC : Mem 64}
    (hd : mW.inter mC = ∅) (hW : (A ⋆ B) mW) (hC : C mC) :
    (A ⋆ B ⋆ C ⋆ emp) (mW.union mC) := by
  have h1 : ((A ⋆ B) ⋆ C) (mW.union mC) := sep_iff.mpr ⟨mW, mC, rfl, hd, hW, hC⟩
  framecalc using h1

private theorem sep_unpack_w_c {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ emp) m) : ((A ⋆ B) ⋆ C) m := by framecalc using h

private theorem sep_pack_w_c2 {A B C D : Mem 64 → Prop} {mW mC : Mem 64}
    (hd : mW.inter mC = ∅) (hW : (A ⋆ B) mW) (hC : (C ⋆ D) mC) :
    (A ⋆ B ⋆ C ⋆ D ⋆ emp) (mW.union mC) := by
  have h1 : ((A ⋆ B) ⋆ (C ⋆ D)) (mW.union mC) := sep_iff.mpr ⟨mW, mC, rfl, hd, hW, hC⟩
  framecalc using h1

private theorem sep_unpack_w_c2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ emp) m) : ((A ⋆ B) ⋆ (C ⋆ D)) m := by framecalc using h

private theorem sep_pack_w1_c2 {A C D : Mem 64 → Prop} {mW mC : Mem 64}
    (hd : mW.inter mC = ∅) (hW : A mW) (hC : (C ⋆ D) mC) :
    (A ⋆ C ⋆ D ⋆ emp) (mW.union mC) := by
  have h1 : (A ⋆ (C ⋆ D)) (mW.union mC) := sep_iff.mpr ⟨mW, mC, rfl, hd, hW, hC⟩
  framecalc using h1

private theorem sep_unpack_w1_c2 {A C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ D ⋆ emp) m) : (A ⋆ (C ⋆ D)) m := by framecalc using h

private theorem sep_split_abc {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : ((A ⋆ B) ⋆ C) m := by framecalc using h

private theorem sep_split_abcd {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (((A ⋆ B) ⋆ C) ⋆ D) m := by framecalc using h

private theorem sep_pack_mul {A B C D : Mem 64 → Prop} {mW mC : Mem 64}
    (hd : mW.inter mC = ∅) (hW : ((A ⋆ B) ⋆ C) mW) (hC : D mC) :
    (A ⋆ B ⋆ D ⋆ C ⋆ emp) (mW.union mC) := by
  have h1 : (((A ⋆ B) ⋆ C) ⋆ D) (mW.union mC) := sep_iff.mpr ⟨mW, mC, rfl, hd, hW, hC⟩
  framecalc using h1

private theorem sep_unpack_mul {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ D ⋆ C ⋆ emp) m) : ((A ⋆ (B ⋆ C)) ⋆ D) m := by framecalc using h

private theorem sep_unassoc_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C) ⋆ D) m) : (A ⋆ B ⋆ C ⋆ D) m := by framecalc using h

private theorem sep_unsplit_abc {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ B ⋆ C) m := by framecalc using h

private theorem ca_repack_ctx {ctx pool scr : BitVec 64} {cap : Nat} {st' : PoolState}
    {P R : Mem 64 → Prop} {mW' mR : Mem 64} (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat)
    (hfit : scr.toNat + cap < 2 ^ 64) (hdR' : mW'.inter mR = ∅)
    (hW' : (AcbCtxPtrs ctx pool st' scr cap ⋆ P) mW') (hR : R mR) :
    (CaArbCtxPtrs ctx pool scr cap st' ⋆ P ⋆ R) (mW'.union mR) := by
  obtain ⟨mA, mB, hu, hd, hCtx, hP⟩ := sep_iff.mp hW'
  exact sep_unsplit_abc (sep_iff.mpr ⟨mW', mR, rfl, hdR',
    sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hcap, hpos, hfit, hCtx⟩, hP⟩, hR⟩)

private theorem ca_ro_un_spec_le {precBound : Option Nat} {P : CComplex → Prop}
    {f : CComplex → CComplex} :
    Spec.Le (CaDeps.acbUnaryCtxSpec precBound P f)
      (Spec.roLiftMask (fun (ctx, res, z, prec, ()) m Q X =>
        (∀ pb, precBound = some pb → prec.toNat ≤ pb) ∧
        acbUnaryFullSpec P f (ctx, res, z, prec, ()) m Q X) [none, none, some 80, none]) := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vz, R, hwf, hprec, hm, hQ⟩
  obtain ⟨mW, mR, rfl, hdR, hW, hzReads, hR⟩ := sep_iff.mp (sep_split_abc hm)
  obtain ⟨hcap, hpos, hfit, hWAcb, p1, p2, h1W, h2W, h12⟩ :=
    ca_ctx_res_free_blocks hwf (fun _ => acbSlot_dom) hW
  obtain ⟨hAt1, hdom1, hget1⟩ := acbReads_copy_at (pC := p1) hzReads
  obtain ⟨hAt2, hdom2, hget2⟩ := acbReads_copy_at (pC := p2) hzReads
  obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
  let mC1 := copyBytesAt mR z p1 80; let mC2 := copyBytesAt mR z p2 80
  let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, z, 80⟩]⟩
  refine ⟨cfg, mW, (ctx, res, p1, prec, ()), (ctx, res, p2, prec, ()),
    fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
      (rc = 1#64 → (∀ w, vz.contains w → P w → vr.contains (f w)) ∧
        ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbAt st' res vr) ⋆ AcbAt st' p1 vz) m1') ∧
      (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbSlot res) ⋆ AcbAt st' p1 vz) m1'),
    fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨80, ⟨p1, p2, z, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl⟩, trivial⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
  · refine ⟨hprec, Or.inl ⟨pool, scr, cap, st, vz, emp, hwf, hcap, hpos, hfit,
      sep_pack_w_c hd1 hWAcb hAt1,
      fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc hm1' => by
          subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_w_c hm1'⟩,
            fun h0 => absurd h0 (by decide)⟩,
        fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
          fun _ => sep_unpack_w_c hm1'⟩⟩⟩⟩
  · exact ⟨hprec, Or.inl ⟨pool, scr, cap, st, vz, emp, hwf, hcap, hpos, hfit,
      sep_pack_w_c hd2 hWAcb hAt2,
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
    have hD1 : ∀ m0, AcbAt st' p1 vz m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 := fun _ h k => by
      rw [acbAt_dom h k, hdom1 k]
    rcases h01 with rfl | rfl
    · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 (hFail rfl)) hR)
    · obtain ⟨hinc, hm1'⟩ := hOk rfl
      exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl hinc
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR)

private theorem ca_ro_bin_spec_le {P : CComplex → CComplex → Prop}
    {f : CComplex → CComplex → CComplex} :
    Spec.Le (CaDeps.acbBinCtxSpec P f)
      (Spec.roLiftMask (acbBinaryFullSpec P f) [none, none, some 80, some 80, none]) := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, vy, R, hwf, hm, hQ⟩
  by_cases heq : res = x
  · subst heq; simp only [↓reduceIte] at hm
    obtain ⟨mW, mR, rfl, hdR, hW, _, hyReads, hR⟩ := sep_iff.mp (sep_split_abc hm)
    obtain ⟨hcap, hpos, hfit, hWAcb, p1, p2, h1W, h2W, h12⟩ :=
      ca_ctx_res_free_blocks hwf (fun _ => acbAt_dom) hW
    obtain ⟨hAt1, hdom1, hget1⟩ := acbReads_copy_at (pC := p1) hyReads
    obtain ⟨hAt2, hdom2, hget2⟩ := acbReads_copy_at (pC := p2) hyReads
    obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
    let mC1 := copyBytesAt mR y p1 80; let mC2 := copyBytesAt mR y p2 80
    let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, y, 80⟩]⟩
    refine ⟨cfg, mW, (ctx, res, res, p1, prec, ()), (ctx, res, res, p2, prec, ()),
      fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
        (rc = 1#64 → (∀ ux uy, vx.contains ux → vy.contains uy → P ux uy → vr.contains (f ux uy)) ∧
          ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbAt st' res vr) ⋆ AcbAt st' p1 vy) m1') ∧
        (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbSlot res) ⋆ AcbAt st' p1 vy) m1'),
      fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨80, ⟨p1, p2, y, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, rfl⟩, trivial⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
    · refine Or.inr (Or.inl ⟨pool, scr, cap, st, vx, vy, emp, rfl, hwf, hcap, hpos, hfit,
        sep_pack_w_c hd1 hWAcb hAt1,
        fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc hm1' => by
            subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_w_c hm1'⟩,
              fun h0 => absurd h0 (by decide)⟩,
          fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
            fun _ => sep_unpack_w_c hm1'⟩⟩⟩)
    · exact Or.inr (Or.inl ⟨pool, scr, cap, st, vx, vy, emp, rfl, hwf, hcap, hpos, hfit,
        sep_pack_w_c hd2 hWAcb hAt2,
        fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩⟩)
    · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
      have hD1 : ∀ m0, AcbAt st' p1 vy m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 := fun _ h k => by
        rw [acbAt_dom h k, hdom1 k]
      rcases h01 with rfl | rfl
      · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
          (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 (hFail rfl)) hR)
      · obtain ⟨hinc, hm1'⟩ := hOk rfl
        exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl hinc
          (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR)
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨mW, mR, rfl, hdR, hW, hxR, hyReads, hR⟩ := sep_iff.mp (sep_split_abc hm)
    obtain ⟨hcap, hpos, hfit, hWAcb, p1, p2, h1W, h2W, h12⟩ :=
      ca_ctx_res_free_blocks hwf (fun _ => acbSlot_dom) hW
    obtain ⟨hcfgWf, hd1, hd2, hPair1, hPair2, hdom1⟩ :=
      acbReads_pair_copy (hxR heq) hyReads h1W h2W h12
    let mC1 := (copyBytesAt mR x p1 80).union (copyBytesAt mR y (p1 + 80#64) 80)
    let mC2 := (copyBytesAt mR x p2 80).union (copyBytesAt mR y (p2 + 80#64) 80)
    let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, x, 80⟩, ⟨p1 + 80#64, p2 + 80#64, y, 80⟩]⟩
    refine ⟨cfg, mW, (ctx, res, p1, p1 + 80#64, prec, ()), (ctx, res, p2, p2 + 80#64, prec, ()),
      fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
        (rc = 1#64 → (∀ ux uy, vx.contains ux → vy.contains uy → P ux uy → vr.contains (f ux uy)) ∧
          ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbAt st' res vr) ⋆
            (AcbAt st' p1 vx ⋆ AcbAt st' (p1 + 80#64) vy)) m1') ∧
        (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbSlot res) ⋆
          (AcbAt st' p1 vx ⋆ AcbAt st' (p1 + 80#64) vy)) m1'),
      fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨80, ⟨p1, p2, x, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
        Or.inr ⟨80, ⟨p1 + 80#64, p2 + 80#64, y, 80⟩, rfl,
          List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, rfl⟩, trivial⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
    · refine Or.inl ⟨pool, scr, cap, st, vx, vy, emp, hwf, hcap, hpos, hfit,
        sep_pack_w_c2 hd1 hWAcb hPair1,
        fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc hm1' => by
            subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_w_c2 hm1'⟩,
              fun h0 => absurd h0 (by decide)⟩,
          fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
            fun _ => sep_unpack_w_c2 hm1'⟩⟩⟩
    · exact Or.inl ⟨pool, scr, cap, st, vx, vy, emp, hwf, hcap, hpos, hfit,
        sep_pack_w_c2 hd2 hWAcb hPair2,
        fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
      have hD1 : ∀ m0, (AcbAt st' p1 vx ⋆ AcbAt st' (p1 + 80#64) vy) m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 :=
        fun _ h k => by rw [sep_dom (fun _ => acbAt_dom) (fun _ => acbAt_dom) h k, hdom1 k]
      rcases h01 with rfl | rfl
      · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
          (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 (hFail rfl)) hR)
      · obtain ⟨hinc, hm1'⟩ := hOk rfl
        exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl hinc
          (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR)

private theorem ca_ro_set_le :
    Spec.Le CaDeps.acbSetReadsSpec
      (acbSetFullSpec.or (Spec.roLiftMask acbSetFullSpec (caAcbCalleeMask "acb_set"))) := by
  rintro ⟨res, z, ⟨⟩⟩ m Q X ⟨st, vz, R, hwf, hm, hQ⟩
  by_cases heq : res = z
  · subst heq; simp only [↓reduceIte] at hm
    obtain ⟨mW, mR, rfl, hdR, hAt, _, hR⟩ := sep_iff.mp hm
    exact Or.inl (Or.inr ⟨st, vz, R, rfl, hwf, sep_iff.mpr ⟨mW, mR, rfl, hdR, hAt, hR⟩, hQ⟩)
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨mW, mR, rfl, hdR, hSlot, hzR, hR⟩ := sep_iff.mp hm
    have h63 := pow_128_le (k := 63) (by decide); have h55 := pow_128_le (k := 55) (by decide)
    obtain ⟨p1, p2, h1W, h2W, h12⟩ := free_blocks_of_cover (mW := mW) (ivs := [(res, 80)])
      (fun k hk => ⟨(res, 80), List.mem_cons_self, (acbSlot_dom hSlot k).mp hk⟩)
      (fun iv hiv => by simp only [List.mem_singleton] at hiv; subst hiv; omega)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    obtain ⟨hAt1, hdom1, hget1⟩ := acbReads_copy_at (pC := p1) (hzR heq)
    obtain ⟨hAt2, hdom2, hget2⟩ := acbReads_copy_at (pC := p2) (hzR heq)
    obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
    let mC1 := copyBytesAt mR z p1 80; let mC2 := copyBytesAt mR z p2 80
    let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, z, 80⟩]⟩
    refine Or.inr ⟨cfg, mW, (res, p1, ()), (res, p2, ()),
      fun _ m1' => (AcbAt st res vz ⋆ AcbAt st p1 vz) m1', fun _ _ => True,
      fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
      ⟨Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨80, ⟨p1, p2, z, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
        trivial⟩,
      Or.inl ⟨st, vz, emp, hwf,
        by have h : (AcbSlot res ⋆ AcbAt st p1 vz) (mW.union mC1) :=
            sep_iff.mpr ⟨mW, mC1, rfl, hd1, hSlot, hAt1⟩; rwa [sep_emp],
        fun m1' hm1' => by rwa [sep_emp] at hm1'⟩,
      Or.inl ⟨st, vz, emp, hwf,
        by have h : (AcbSlot res ⋆ AcbAt st p2 vz) (mW.union mC2) :=
            sep_iff.mpr ⟨mW, mC2, rfl, hd2, hSlot, hAt2⟩; rwa [sep_emp],
        fun _ _ => trivial⟩,
      fun _ mW' hdR' hd1' _ hp1 _ => hQ _ (sep_iff.mpr ⟨mW', mR, rfl, hdR',
        exact_dom_cancel hd1' (fun _ h k => by rw [acbAt_dom h k, hdom1 k]) hp1, hR⟩),
      fun _ _ _ _ _ _ _ h _ => False.elim h⟩

private theorem ca_ro_set_fmpq_le :
    Spec.Le CaDeps.acbSetFmpqCtxSpec
      (Spec.roLiftMask acbSetFmpqFullSpec (caAcbCalleeMask "acb_set_fmpq")) := by
  rintro ⟨ctx, res, qPtr, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, q, R, hwf, hm, hQ⟩
  obtain ⟨mW, mR, rfl, hdR, hW, hqReads, hR⟩ := sep_iff.mp (sep_split_abc hm)
  obtain ⟨hcap, hpos, hfit, hWAcb, p1, p2, h1W, h2W, h12⟩ :=
    ca_ctx_res_free_blocks hwf (fun _ => acbSlot_dom) hW
  obtain ⟨hAt1, hdom1, hget1⟩ := bigRatReads_copy_at (pC := p1) hqReads
  obtain ⟨hAt2, hdom2, hget2⟩ := bigRatReads_copy_at (pC := p2) hqReads
  obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
  let mC1 := copyBytesAt mR qPtr p1 16; let mC2 := copyBytesAt mR qPtr p2 16
  let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, qPtr, 16⟩]⟩
  refine ⟨cfg, mW, (ctx, res, p1, prec, ()), (ctx, res, p2, prec, ()),
    fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
      (rc = 1#64 → vr.contains (CReal.ofRat q, 0) ∧
        ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbAt st' res vr) ⋆ BigRat.AtRat st' p1 q) m1') ∧
      (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbSlot res) ⋆ BigRat.AtRat st' p1 q) m1'),
    fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨16, ⟨p1, p2, qPtr, 16⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl⟩, trivial⟩, ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
  · refine ⟨pool, scr, cap, st, q, emp, hwf, hcap, hpos, hfit, sep_pack_w_c hd1 hWAcb hAt1,
      fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc _ hm1' => by
          subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_w_c hm1'⟩,
            fun h0 => absurd h0 (by decide)⟩,
        fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
          fun _ => sep_unpack_w_c hm1'⟩⟩⟩
  · exact ⟨pool, scr, cap, st, q, emp, hwf, hcap, hpos, hfit, sep_pack_w_c hd2 hWAcb hAt2,
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
    have hD1 : ∀ m0, BigRat.AtRat st' p1 q m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 := fun _ h k => by
      rw [bigRatAtRat_dom h k, hdom1 k]
    rcases h01 with rfl | rfl
    · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 (hFail rfl)) hR)
    · obtain ⟨hinc, hm1'⟩ := hOk rfl
      exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl hinc
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR)

private theorem ca_ro_overlaps_le :
    Spec.Le CaDeps.acbOverlapsReadsSpec
      (Spec.roLiftMask acbOverlapsFullSpec (caAcbCalleeMask "acb_overlaps")) := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, vy, R, hwf, hm, hQ⟩
  obtain ⟨mW, mR, rfl, hdR, ⟨hcap, hpos, hfit, hAcbCtx⟩, hxReads, hyReads, hR⟩ := sep_iff.mp hm
  obtain ⟨p1, p2, h1W, h2W, h12⟩ := caArbCtx_free_blocks (extraIvs := []) hwf hcap
    (fun k hk => Or.inl ((acbCtxPtrs_dom hAcbCtx k).mp hk))
    (fun _ h => nomatch h)
    (by simp only [List.map_nil, List.sum_nil]; exact Nat.pow_pos (by decide))
  obtain ⟨hcfgWf, hd1, hd2, hPair1, hPair2, hdom1⟩ := acbReads_pair_copy hxReads hyReads h1W h2W h12
  let mC1 := (copyBytesAt mR x p1 80).union (copyBytesAt mR y (p1 + 80#64) 80)
  let mC2 := (copyBytesAt mR x p2 80).union (copyBytesAt mR y (p2 + 80#64) 80)
  let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, x, 80⟩, ⟨p1 + 80#64, p2 + 80#64, y, 80⟩]⟩
  refine ⟨cfg, mW, (ctx, p1, p1 + 80#64, ()), (ctx, p2, p2 + 80#64, ()),
    fun (rc, ()) m1' => ∃ st', (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
      (rc = 0#64 → ¬ caAcbOverlaps vx vy) ∧
      (AcbCtxPtrs ctx pool st' scr cap ⋆ (AcbAt st' p1 vx ⋆ AcbAt st' (p1 + 80#64) vy)) m1',
    fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
    ⟨Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨80, ⟨p1, p2, x, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
      Or.inr ⟨80, ⟨p1 + 80#64, p2 + 80#64, y, 80⟩, rfl,
        List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩, trivial⟩,
    Or.inl ⟨pool, scr, cap, st, vx, vy, emp, hwf, hcap, hpos, hfit,
      sep_pack_w1_c2 hd1 hAcbCtx hPair1,
      fun rc st' m1' h01 hw he hdisj hm1' => ⟨st', h01, hw, he,
        fun h0 ⟨w, hw1, hw2⟩ => hdisj h0 w ⟨hw1, hw2⟩, sep_unpack_w1_c2 hm1'⟩⟩,
    Or.inl ⟨pool, scr, cap, st, vx, vy, emp, hwf, hcap, hpos, hfit,
      sep_pack_w1_c2 hd2 hAcbCtx hPair2, fun _ _ _ _ _ _ _ _ => trivial⟩,
    ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
  rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', h01, hw, he, hdisj, hm1'⟩ _
  have hD1 : ∀ m0, (AcbAt st' p1 vx ⋆ AcbAt st' (p1 + 80#64) vy) m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 :=
    fun _ h k => by rw [sep_dom (fun _ => acbAt_dom) (fun _ => acbAt_dom) h k, hdom1 k]
  exact hQ rc st' _ h01 ⟨hw, he⟩ hdisj (sep_iff.mpr ⟨mW', mR, rfl, hdR',
    ⟨hcap, hpos, hfit, exact_dom_cancel hd1' hD1 hm1'⟩, hR⟩)

private theorem cMul_real_left (r : CReal) (u : CComplex) :
    CComplex.cMul (r, 0) u = (u.1 * r, u.2 * r) := by
  unfold CComplex.cMul
  refine Prod.ext ?_ ?_
  · dsimp only; rw [CReal.zero_mul, CReal.sub_zero, CReal.mul_comm]
  · dsimp only; rw [CReal.zero_mul, CReal.add_zero, CReal.mul_comm]

private theorem caComplexPow_eq (w : CComplex) : ∀ n, caComplexPow w n = cComplexPow w n
  | 0 => rfl
  | n + 1 => by simp only [caComplexPow, cComplexPow, caComplexPow_eq w n]

private theorem ca_ro_mul_arb_le :
    Spec.Le CaDeps.acbMulArbCtxSpec
      (Spec.roLiftMask acbMulArbFullSpec (caAcbCalleeMask "acb_mul_arb")) := by
  rintro ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, vc, R, hwf, hm, hQ⟩
  obtain ⟨mW, mR, rfl, hdR, hW, hxReads, hR⟩ := sep_iff.mp (sep_split_abcd hm)
  obtain ⟨mCR, mC, huW, hdCRC, hCR, hAtC⟩ := sep_iff.mp hW
  obtain ⟨mCtx, mRes, huCR, hdCR, ⟨hcap, hpos, hfit, hAcbCtx⟩, hRes⟩ := sep_iff.mp hCR
  have h50 := pow_128_le (k := 50) (by decide); have h58 := pow_128_le (k := 58) (by decide)
  have hcov : ∀ k ∈ mW,
      arbCtxDom ctx pool scr st.limbsPtr st.scratchPtr cap st.limbs.length st.scratch.length k ∨
      ∃ iv ∈ [(res, 80), (c, 40)], inByteIv iv.1 iv.2 k := fun k hk => by
    rw [← huW, union_eq, mem_union_iff] at hk
    rcases hk with h1 | h2
    · rw [← huCR, union_eq, mem_union_iff] at h1
      rcases h1 with h1a | h1b
      · exact Or.inl ((acbCtxPtrs_dom hAcbCtx k).mp h1a)
      · exact Or.inr ⟨(res, 80), List.mem_cons_self, (acbSlot_dom hRes k).mp h1b⟩
    · exact Or.inr ⟨(c, 40), List.mem_cons_of_mem _ List.mem_cons_self, (arbAt_dom hAtC k).mp h2⟩
  obtain ⟨p1, p2, h1W, h2W, h12⟩ := caArbCtx_free_blocks hwf hcap hcov
    (fun iv hiv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl <;> omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  obtain ⟨hAt1, hdom1, hget1⟩ := acbReads_copy_at (pC := p1) hxReads
  obtain ⟨hAt2, hdom2, hget2⟩ := acbReads_copy_at (pC := p2) hxReads
  obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
  let mC1 := copyBytesAt mR x p1 80; let mC2 := copyBytesAt mR x p2 80
  let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, x, 80⟩]⟩
  have hWAcb : ((AcbCtxPtrs ctx pool st scr cap ⋆ AcbSlot res) ⋆ ArbAt st c vc) mW :=
    sep_iff.mpr ⟨mCR, mC, huW, hdCRC, sep_iff.mpr ⟨mCtx, mRes, huCR, hdCR, hAcbCtx, hRes⟩, hAtC⟩
  refine ⟨cfg, mW, (ctx, res, p1, c, prec, ()), (ctx, res, p2, c, prec, ()),
    fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
      (rc = 1#64 → (∀ u r, vx.contains u → vc.contains r → vr.contains (u.1 * r, u.2 * r)) ∧
        ((AcbCtxPtrs ctx pool st' scr cap ⋆ (AcbAt st' res vr ⋆ ArbAt st' c vc)) ⋆
          AcbAt st' p1 vx) m1') ∧
      (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ (AcbSlot res ⋆ ArbAt st' c vc)) ⋆
        AcbAt st' p1 vx) m1'),
    fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨80, ⟨p1, p2, x, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩,
    ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
  · refine Or.inl ⟨pool, scr, cap, st, vx, vc, emp, hwf, hcap, hpos, hfit,
      sep_pack_mul hd1 hWAcb hAt1,
      fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc hm1' => by
          subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_mul hm1'⟩,
            fun h0 => absurd h0 (by decide)⟩,
        fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
          fun _ => sep_unpack_mul hm1'⟩⟩⟩
  · exact Or.inl ⟨pool, scr, cap, st, vx, vc, emp, hwf, hcap, hpos, hfit,
      sep_pack_mul hd2 hWAcb hAt2,
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
    have hD1 : ∀ m0, AcbAt st' p1 vx m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 := fun _ h k => by
      rw [acbAt_dom h k, hdom1 k]
    rcases h01 with rfl | rfl
    · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
        (sep_unassoc_4 (ca_repack_ctx hcap hpos hfit hdR'
          (exact_dom_cancel hd1' hD1 (hFail rfl)) hR))
    · obtain ⟨hinc, hm1'⟩ := hOk rfl
      exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl
        (fun u r hu hr => cMul_real_left r u ▸ hinc u r hu hr)
        (sep_unassoc_4 (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR))

private theorem ca_ro_pow_ui_le :
    Spec.Le CaDeps.acbPowUiCtxSpec
      (Spec.roLiftMask acbPowUiFullSpec (caAcbCalleeMask "acb_pow_ui")) := by
  rintro ⟨ctx, res, z, e, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vz, R, hwf, hm, hQ⟩
  obtain ⟨mW, mR, rfl, hdR, hW, hzReads, hR⟩ := sep_iff.mp (sep_split_abc hm)
  obtain ⟨hcap, hpos, hfit, hWAcb, p1, p2, h1W, h2W, h12⟩ :=
    ca_ctx_res_free_blocks hwf (fun _ => acbSlot_dom) hW
  obtain ⟨hAt1, hdom1, hget1⟩ := acbReads_copy_at (pC := p1) hzReads
  obtain ⟨hAt2, hdom2, hget2⟩ := acbReads_copy_at (pC := p2) hzReads
  obtain ⟨hcfgWf, hd1, hd2⟩ := ca_ro1_cfg (by decide) h1W h2W h12 hdom1 hdom2 hget1 hget2
  let mC1 := copyBytesAt mR z p1 80; let mC2 := copyBytesAt mR z p2 80
  let cfg : RoCfg := ⟨mC1, mC2, mR, [⟨p1, p2, z, 80⟩]⟩
  refine ⟨cfg, mW, (ctx, res, p1, e, prec, ()), (ctx, res, p2, e, prec, ()),
    fun (rc, ()) m1' => ∃ st' vr, (rc = 0#64 ∨ rc = 1#64) ∧ st'.Wf ∧ st.Extends st' ∧
      (rc = 1#64 → (∀ w, vz.contains w → vr.contains (cComplexPow w e.toNat)) ∧
        ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbAt st' res vr) ⋆ AcbAt st' p1 vz) m1') ∧
      (rc = 0#64 → ((AcbCtxPtrs ctx pool st' scr cap ⋆ AcbSlot res) ⋆ AcbAt st' p1 vz) m1'),
    fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False, hcfgWf, rfl, hdR, hd1, hd2,
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨80, ⟨p1, p2, z, 80⟩, rfl, List.mem_cons_self, Nat.le_refl _, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, trivial⟩,
    ?_, ?_, ?_, fun _ _ _ _ _ _ _ h _ => False.elim h⟩
  · refine Or.inl ⟨pool, scr, cap, st, vz, emp, hwf, hcap, hpos, hfit, sep_pack_w_c hd1 hWAcb hAt1,
      fun rc st' vr m1' h01 hw he => ⟨fun h1 hinc hm1' => by
          subst h1; exact ⟨st', vr, h01, hw, he, fun _ => ⟨hinc, sep_unpack_w_c hm1'⟩,
            fun h0 => absurd h0 (by decide)⟩,
        fun h0 hm1' => by subst h0; exact ⟨st', vr, h01, hw, he, fun h1 => absurd h1 (by decide),
          fun _ => sep_unpack_w_c hm1'⟩⟩⟩
  · exact Or.inl ⟨pool, scr, cap, st, vz, emp, hwf, hcap, hpos, hfit, sep_pack_w_c hd2 hWAcb hAt2,
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ mW' hdR' hd1' _ ⟨st', vr, h01, hw, he, hOk, hFail⟩ _
    have hD1 : ∀ m0, AcbAt st' p1 vz m0 → ∀ k, k ∈ m0 ↔ k ∈ mC1 := fun _ h k => by
      rw [acbAt_dom h k, hdom1 k]
    rcases h01 with rfl | rfl
    · exact (hQ 0#64 st' vr _ (Or.inl rfl) ⟨hw, he⟩).2 rfl
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 (hFail rfl)) hR)
    · obtain ⟨hinc, hm1'⟩ := hOk rfl
      exact (hQ 1#64 st' vr _ (Or.inr rfl) ⟨hw, he⟩).1 rfl
        (fun w hw => caComplexPow_eq w e.toNat ▸ hinc w hw)
        (ca_repack_ctx hcap hpos hfit hdR' (exact_dom_cancel hd1' hD1 hm1') hR)

private theorem ca_ro_sqrt_le :
    Spec.Le CaDeps.acbSqrtSpec (Spec.roLiftMask acbSqrtFullSpec (caAcbCalleeMask "acb_sqrt")) :=
  fun xs m Q X hs =>
    spec_roLiftMask_mono (fun _ _ _ _ h => h.2) xs m Q X (ca_ro_un_spec_le xs m Q X hs)

private theorem ca_ro_exp_le :
    Spec.Le CaDeps.acbExpSpec (Spec.roLiftMask acbExpFullSpec (caAcbCalleeMask "acb_exp")) :=
  fun xs m Q X hs =>
    spec_roLiftMask_mono (fun _ _ _ _ ⟨hb, h⟩ => ⟨hb _ rfl, h⟩) xs m Q X
      (ca_ro_un_spec_le xs m Q X hs)

private theorem ca_ro_log_le :
    Spec.Le CaDeps.acbLogSpec (Spec.roLiftMask acbLogTotalSpec (caAcbCalleeMask "acb_log")) :=
  fun xs m Q X hs =>
    spec_roLiftMask_mono (fun _ _ _ _ ⟨hb, h⟩ => ⟨hb _ rfl, h⟩) xs m Q X
      (ca_ro_un_spec_le xs m Q X hs)

public section

theorem acb_set_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbSetReadsSpec xs m Q X → Func.wp Γ acb_set.body xs m Q X :=
  fun xs m Q X h =>
  (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.1.2 xs m Q X (ca_ro_set_le xs m Q X h)

theorem acb_set_fmpq_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbSetFmpqCtxSpec xs m Q X → Func.wp Γ acb_set_fmpq.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_set_fmpq_le xs m Q X h))

theorem acb_overlaps_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbOverlapsReadsSpec xs m Q X → Func.wp Γ acb_overlaps.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_overlaps_le xs m Q X h))

theorem acb_add_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbAddSpec xs m Q X → Func.wp Γ acb_add.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_bin_spec_le xs m Q X h))

theorem acb_sub_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbSubSpec xs m Q X → Func.wp Γ acb_sub.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_bin_spec_le xs m Q X h))

theorem acb_mul_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbMulSpec xs m Q X → Func.wp Γ acb_mul.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_bin_spec_le xs m Q X h))

theorem acb_mul_arb_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbMulArbCtxSpec xs m Q X → Func.wp Γ acb_mul_arb.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_mul_arb_le xs m Q X h))

theorem acb_div_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbDivSpec xs m Q X → Func.wp Γ acb_div.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_bin_spec_le xs m Q X h))

theorem acb_pow_ui_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbPowUiCtxSpec xs m Q X → Func.wp Γ acb_pow_ui.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 xs m Q X
      (Or.inr (ca_ro_pow_ui_le xs m Q X h))

theorem acb_sqrt_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbSqrtSpec xs m Q X → Func.wp Γ acb_sqrt.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      xs m Q X (Or.inr (ca_ro_sqrt_le xs m Q X h))

theorem acb_exp_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbExpSpec xs m Q X → Func.wp Γ acb_exp.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      xs m Q X (Or.inr (ca_ro_exp_le xs m Q X h))

theorem acb_log_ca_wp (Γ : Env) (hLaws : RealTransLaws)
    (hDeps : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs))
    (hAcb : Γ.Sat flintAcbCaSpecs) :
    ∀ xs m Q X, CaDeps.acbLogSpec xs m Q X → Func.wp Γ acb_log.body xs m Q X :=
  fun xs m Q X h =>
    (flintAcbCaSegCert hLaws Γ hDeps hAcb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      xs m Q X (Or.inr (ca_ro_log_le xs m Q X h))

/-- All `19` `acb_*` entries of `CaDeps.caDepsSpecs` discharged from `Γ.Sat flintAcbCaSpecs`. -/
theorem has_caDeps_acb_of_acbCa {Γ : Env} (hAcb : Γ.Sat flintAcbCaSpecs) :
    Γ.Has "acb_zero" CaDeps.acbZeroSpec ∧
    Γ.Has "acb_one" CaDeps.acbOneSpec ∧
    Γ.Has "acb_onei" CaDeps.acbOneiSpec ∧
    Γ.Has "acb_indeterminate" CaDeps.acbIndetSpec ∧
    Γ.Has "acb_set" CaDeps.acbSetReadsSpec ∧
    Γ.Has "acb_set_fmpq" CaDeps.acbSetFmpqCtxSpec ∧
    Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec ∧
    Γ.Has "acb_overlaps" CaDeps.acbOverlapsReadsSpec ∧
    Γ.Has "acb_is_real" CaDeps.acbIsRealSpec ∧
    Γ.Has "acb_neg" CaDeps.acbNegExactSpec ∧
    Γ.Has "acb_add" CaDeps.acbAddSpec ∧
    Γ.Has "acb_sub" CaDeps.acbSubSpec ∧
    Γ.Has "acb_mul" CaDeps.acbMulSpec ∧
    Γ.Has "acb_mul_arb" CaDeps.acbMulArbCtxSpec ∧
    Γ.Has "acb_div" CaDeps.acbDivSpec ∧
    Γ.Has "acb_pow_ui" CaDeps.acbPowUiCtxSpec ∧
    Γ.Has "acb_sqrt" CaDeps.acbSqrtSpec ∧
    Γ.Has "acb_exp" CaDeps.acbExpSpec ∧
    Γ.Has "acb_log" CaDeps.acbLogSpec := by
  have h0 := sat_flintAcbFullSpecs_of_ca hAcb
  refine ⟨(has_acb_zero h0).of_le acbZero_le_ca,
    (has_acb_one h0).of_le acbOne_le_ca,
    (has_acb_onei h0).of_le acbOnei_le_ca,
    (has_acb_indeterminate h0).of_le acbIndet_le_ca,
    (sat_at hAcb 5 rfl rfl).of_le ca_ro_set_le,
    ((sat_at hAcb 8 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_set_fmpq_le,
    (has_acb_contains_zero h0).of_le acbContainsZero_le_ca,
    ((sat_at hAcb 14 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_overlaps_le,
    (has_acb_is_real h0).of_le acbIsReal_le_ca,
    (has_acb_neg h0).of_le acbNeg_le_ca,
    ((sat_at hAcb 16 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_bin_spec_le,
    ((sat_at hAcb 17 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_bin_spec_le,
    ((sat_at hAcb 18 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_bin_spec_le,
    ((sat_at hAcb 19 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_mul_arb_le,
    ((sat_at hAcb 21 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_bin_spec_le,
    ((sat_at hAcb 22 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_pow_ui_le,
    ((sat_at hAcb 25 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_sqrt_le,
    ((sat_at hAcb 26 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_exp_le,
    ((sat_at hAcb 27 rfl rfl).of_le Spec.le_or_right).of_le ca_ro_log_le⟩

#assert_std3 acbZero_le_ca
#assert_std3 acbOne_le_ca
#assert_std3 acbOnei_le_ca
#assert_std3 acbIndet_le_ca
#assert_std3 acbContainsZero_le_ca
#assert_std3 acbIsReal_le_ca
#assert_std3 acbNeg_le_ca
#assert_std3 acb_set_ca_wp
#assert_std3 acb_set_fmpq_ca_wp
#assert_std3 acb_overlaps_ca_wp
#assert_std3 acb_add_ca_wp
#assert_std3 acb_sub_ca_wp
#assert_std3 acb_mul_ca_wp
#assert_std3 acb_mul_arb_ca_wp
#assert_std3 acb_div_ca_wp
#assert_std3 acb_pow_ui_ca_wp
#assert_std3 acb_sqrt_ca_wp
#assert_std3 acb_exp_ca_wp
#assert_std3 acb_log_ca_wp
#assert_std3 flintArfCaAcbSegCert
#assert_std3 flintArbCaAcbSegCert
#assert_std3 flintAcbCaSegCert
#assert_std3 flintAcbCaMod_ok
#assert_std3 has_caDeps_acb_of_acbCa

end

end LeanQbe.T.Examples.Flint.Proofs
