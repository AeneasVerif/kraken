/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_rdn_eq_canon`

Proves `asym_rdn_eq_canon_wp` against `asymRdnEqCanonSpec ro` (RFC 5280 §7.1 multi-valued RDN
bijection matching `rdnListBijects` with 64-bit `used_b` bitmask).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-! ## 1. Pure RDN Counting, Prefix-Parsing, & Bitmask-Bijection Lemmas -/

private def countTlv30Aux : Nat → List UInt8 → Option Nat
  | 0, [] => some 0
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some 0
    else match derGetTlv24 bs 0x30 with
    | none => none
    | some (_, rest) => (countTlv30Aux fuel rest).map (· + 1)

private theorem countTlv30Aux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      countTlv30Aux f1 bs = countTlv30Aux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold countTlv30Aux
    cases bs with
    | nil => rfl
    | cons b0 tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
      | none => rfl
      | some p =>
        rcases p with ⟨val, rest⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h30
        have hbl : (b0 :: tl).length = tl.length + 1 := rfl
        dsimp only; rw [countTlv30Aux_fuel_indep f1 f2 rest (by omega) (by omega)]

private theorem countTlv30Aux_unfold_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    countTlv30Aux bs.length bs =
      match derGetTlv24 bs 0x30 with
      | none => none
      | some (_, rest) => (countTlv30Aux rest.length rest).map (· + 1) := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, countTlv30Aux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
    | none => rfl
    | some p =>
      rcases p with ⟨val, rest⟩
      obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h30
      have hbl : (b0 :: tl).length = tl.length + 1 := rfl
      dsimp only
      rw [countTlv30Aux_fuel_indep tl.length rest.length rest (by omega) (Nat.le_refl _)]

private theorem parseOneAtv_der30 {bs : List UInt8} {atv : NameAtv} {rest : List UInt8}
    (h : parseOneAtv bs = some (atv, rest)) :
    ∃ val30, derGetTlv24 bs 0x30 = some (val30, rest) ∧ rest.length + 2 ≤ bs.length ∧
      atv.oid.length ≤ bs.length ∧ atv.val.length ≤ bs.length := by
  unfold parseOneAtv at h
  cases h30 : derGetTlv24 bs 0x30 with
  | none => rw [h30] at h; cases h
  | some p =>
    rcases p with ⟨val30, rem⟩; rw [h30] at h; dsimp only at h
    obtain ⟨hhdr30, hsum30, _, _⟩ := derGetTlv24_some_slice h30
    cases h06 : derGetTlv24 val30 0x06 with
    | none => rw [h06] at h; cases h
    | some p2 =>
      rcases p2 with ⟨oid, atv1⟩; rw [h06] at h; dsimp only at h
      obtain ⟨_, hsum06, _, _⟩ := derGetTlv24_some_slice h06
      split at h; · cases h
      split at h; · cases h
      cases hvt : derGetTlv24 atv1 (atv1.getD 0 0) with
      | none => rw [hvt] at h; cases h
      | some p3 =>
        rcases p3 with ⟨v, r3⟩; rw [hvt] at h
        obtain ⟨_, hsumVt, _, _⟩ := derGetTlv24_some_slice hvt
        cases r3 with
        | cons _ _ => cases h
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨val30, rfl, by omega, by dsimp only; omega, by dsimp only; omega⟩

private theorem parseRdnAtvsAux_fuel_indep_local :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      parseRdnAtvsAux f1 bs = parseRdnAtvsAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold parseRdnAtvsAux
    cases bs with
    | nil => rfl
    | cons b0 tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨atv, rest⟩
        obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h30
        dsimp only
        cases derGetTlv24 atv 0x06 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨oid, atv1⟩; dsimp only; split
          · rfl
          · split
            · rfl
            · cases derGetTlv24 atv1 (atv1.getD 0 0) with
              | none => rfl
              | some p3 =>
                rcases p3 with ⟨_, r3⟩; cases r3 with
                | cons _ _ => rfl
                | nil =>
                  have hbl : (b0 :: tl).length = tl.length + 1 := rfl
                  dsimp only
                  rw [parseRdnAtvsAux_fuel_indep_local f1 f2 rest (by omega) (by omega)]

private theorem parseRdnAtvsAux_unfold_parseOneAtv {bs : List UInt8} (hne : bs ≠ []) :
    parseRdnAtvsAux bs.length bs =
      match parseOneAtv bs with
      | none => none
      | some (atv, rest) => (parseRdnAtvsAux rest.length rest).map (atv :: ·) := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, parseRdnAtvsAux, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, parseOneAtv]
    cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨atv, rest⟩
      obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv24_some_slice h30
      dsimp only
      cases derGetTlv24 atv 0x06 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨oid, atv1⟩; dsimp only; split
        · rfl
        · split
          · rfl
          · cases derGetTlv24 atv1 (atv1.getD 0 0) with
            | none => rfl
            | some p3 =>
              rcases p3 with ⟨val, r3⟩; cases r3 with
              | cons _ _ => rfl
              | nil =>
                have hbl : (b0 :: tl).length = tl.length + 1 := rfl
                dsimp only
                rw [parseRdnAtvsAux_fuel_indep_local tl.length rest.length rest
                  (by omega) (Nat.le_refl _)]

private theorem countTlv30Aux_of_parseRdnAtvsAux :
    ∀ (f : Nat) (bs : List UInt8) (ra : List NameAtv), bs.length ≤ f →
      parseRdnAtvsAux bs.length bs = some ra → countTlv30Aux bs.length bs = some ra.length
  | 0, [], ra, _, hp => by simp [parseRdnAtvsAux] at hp; subst hp; rfl
  | 0, _ :: _, _, hle, _ => by simp at hle
  | f + 1, bs, ra, hle, hp => by
    cases bs with
    | nil => simp [parseRdnAtvsAux] at hp; subst hp; rfl
    | cons b0 tl =>
      have hne : b0 :: tl ≠ [] := by simp
      rw [parseRdnAtvsAux_unfold_parseOneAtv hne] at hp
      rw [countTlv30Aux_unfold_ne_nil hne]
      cases h1 : parseOneAtv (b0 :: tl) with
      | none => rw [h1] at hp; cases hp
      | some p =>
        rcases p with ⟨atv, rest⟩; rw [h1] at hp; dsimp only at hp
        obtain ⟨val30, h30, hlenR, _, _⟩ := parseOneAtv_der30 h1
        rw [h30]; dsimp only
        cases hr : parseRdnAtvsAux rest.length rest with
        | none => rw [hr] at hp; cases hp
        | some tlA =>
          rw [hr] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
          have hbl : (b0 :: tl).length = tl.length + 1 := rfl
          have ih := countTlv30Aux_of_parseRdnAtvsAux f rest tlA (by omega) hr
          rw [ih]; rfl

private theorem countTlv30_step_of_parseOneAtv {bs rest : List UInt8} {atv : NameAtv} {remNa : Nat}
    (hne : bs ≠ []) (hP : parseOneAtv bs = some (atv, rest))
    (hCnt : countTlv30Aux bs.length bs = some remNa) :
    ∃ remNa', countTlv30Aux rest.length rest = some remNa' ∧ remNa' + 1 = remNa := by
  obtain ⟨_, h30, _, _, _⟩ := parseOneAtv_der30 hP
  rw [countTlv30Aux_unfold_ne_nil hne, h30] at hCnt; dsimp only at hCnt
  cases hr : countTlv30Aux rest.length rest with
  | none => rw [hr] at hCnt; cases hCnt
  | some k =>
    rw [hr] at hCnt; simp only [Option.map_some, Option.some.injEq] at hCnt; exact ⟨k, rfl, hCnt⟩

private def rdnOkSpec (aBs bBs : List UInt8) : Bool :=
  match parseRdnAtvsAux aBs.length aBs, parseRdnAtvsAux bBs.length bBs with
  | some ra, some rb =>
    !ra.isEmpty && ra.length == rb.length && decide (ra.length ≤ 64) && rdnListBijects ra rb
  | _, _ => false

private theorem rdnOkSpec_false_of_count_none_left {aBs bBs : List UInt8}
    (h : countTlv30Aux aBs.length aBs = none) : rdnOkSpec aBs bBs = false := by
  unfold rdnOkSpec
  cases hp : parseRdnAtvsAux aBs.length aBs with
  | none => rfl
  | some ra =>
    have hc := countTlv30Aux_of_parseRdnAtvsAux aBs.length aBs ra (Nat.le_refl _) hp
    rw [h] at hc; cases hc

private theorem rdnOkSpec_false_of_count_none_right {aBs bBs : List UInt8}
    (h : countTlv30Aux bBs.length bBs = none) : rdnOkSpec aBs bBs = false := by
  unfold rdnOkSpec
  cases parseRdnAtvsAux aBs.length aBs with
  | none => rfl
  | some _ =>
    cases hp : parseRdnAtvsAux bBs.length bBs with
    | none => rfl
    | some rb =>
      have hc := countTlv30Aux_of_parseRdnAtvsAux bBs.length bBs rb (Nat.le_refl _) hp
      rw [h] at hc; cases hc

private theorem rdnOkSpec_false_of_bad_counts {aBs bBs : List UInt8} {na nb : Nat}
    (ha : countTlv30Aux aBs.length aBs = some na) (hb : countTlv30Aux bBs.length bBs = some nb)
    (hbad : na = 0 ∨ na ≠ nb ∨ na > 64) : rdnOkSpec aBs bBs = false := by
  unfold rdnOkSpec
  cases hpa : parseRdnAtvsAux aBs.length aBs with
  | none => rfl
  | some ra =>
    cases hpb : parseRdnAtvsAux bBs.length bBs with
    | none => rfl
    | some rb =>
      have hca := countTlv30Aux_of_parseRdnAtvsAux aBs.length aBs ra (Nat.le_refl _) hpa
      have hcb := countTlv30Aux_of_parseRdnAtvsAux bBs.length bBs rb (Nat.le_refl _) hpb
      rw [ha] at hca; rw [hb] at hcb
      have hla : ra.length = na := Option.some.inj hca.symm
      have hlb : rb.length = nb := Option.some.inj hcb.symm
      rcases hbad with rfl | hne | hgt
      · have hnil : ra = [] := List.eq_nil_of_length_eq_zero hla; subst hnil; rfl
      · simp [hla, hlb, hne]
      · simp [hla, show ¬ (na ≤ 64) by omega]

private def parseRdnPrefixAux : Nat → List UInt8 → List NameAtv × Bool
  | 0, [] => ([], true)
  | 0, _ :: _ => ([], false)
  | fuel + 1, bs =>
    if bs.isEmpty then ([], true)
    else match parseOneAtv bs with
    | none => ([], false)
    | some (atv, rest) =>
      let p := parseRdnPrefixAux fuel rest
      (atv :: p.1, p.2)

private theorem parseRdnPrefixAux_fuel_indep :
    ∀ (f1 f2 : Nat) (bs : List UInt8), bs.length ≤ f1 → bs.length ≤ f2 →
      parseRdnPrefixAux f1 bs = parseRdnPrefixAux f2 bs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, bs, h1, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | _ + 1, 0, bs, _, h2 => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; rfl
  | f1 + 1, f2 + 1, bs, h1, h2 => by
    unfold parseRdnPrefixAux
    cases bs with
    | nil => rfl
    | cons b0 tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      cases h1p : parseOneAtv (b0 :: tl) with
      | none => rfl
      | some p =>
        rcases p with ⟨atv, rest⟩
        obtain ⟨_, _, hlenR, _, _⟩ := parseOneAtv_der30 h1p
        have hbl : (b0 :: tl).length = tl.length + 1 := rfl
        dsimp only; rw [parseRdnPrefixAux_fuel_indep f1 f2 rest (by omega) (by omega)]

private theorem parseRdnPrefixAux_unfold_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    parseRdnPrefixAux bs.length bs =
      match parseOneAtv bs with
      | none => ([], false)
      | some (atv, rest) =>
        let p := parseRdnPrefixAux rest.length rest
        (atv :: p.1, p.2) := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, parseRdnPrefixAux, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte]
    cases h1 : parseOneAtv (b0 :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨atv, rest⟩
      obtain ⟨_, _, hlenR, _, _⟩ := parseOneAtv_der30 h1
      have hbl : (b0 :: tl).length = tl.length + 1 := rfl
      dsimp only
      rw [parseRdnPrefixAux_fuel_indep tl.length rest.length rest (by omega) (Nat.le_refl _)]

private theorem parseRdnPrefix_spec :
    ∀ (f : Nat) (bs : List UInt8), bs.length ≤ f →
      ((parseRdnPrefixAux bs.length bs).2 = true →
        parseRdnAtvsAux bs.length bs = some (parseRdnPrefixAux bs.length bs).1) ∧
      ((parseRdnPrefixAux bs.length bs).2 = false → parseRdnAtvsAux bs.length bs = none) ∧
      (∀ n, countTlv30Aux bs.length bs = some n →
        (parseRdnPrefixAux bs.length bs).1.length ≤ n ∧
        ((parseRdnPrefixAux bs.length bs).2 = false →
          (parseRdnPrefixAux bs.length bs).1.length < n))
  | 0, [], _ => by
    refine ⟨fun _ => rfl, fun h => (by cases h), fun n hn => ?_⟩
    simp [countTlv30Aux] at hn; subst hn; exact ⟨Nat.le_refl _, fun h => by cases h⟩
  | 0, _ :: _, hle => by simp at hle
  | f + 1, bs, hle => by
    cases bs with
    | nil =>
      refine ⟨fun _ => rfl, fun h => (by cases h), fun n hn => ?_⟩
      simp [countTlv30Aux] at hn; subst hn; exact ⟨Nat.le_refl _, fun h => by cases h⟩
    | cons b0 tl =>
      have hne : b0 :: tl ≠ [] := by simp
      rw [parseRdnPrefixAux_unfold_ne_nil hne, parseRdnAtvsAux_unfold_parseOneAtv hne]
      cases h1 : parseOneAtv (b0 :: tl) with
      | none =>
        refine ⟨fun h => (by cases h), fun _ => rfl, fun n hn => ?_⟩
        rw [countTlv30Aux_unfold_ne_nil hne] at hn
        cases h30 : derGetTlv24 (b0 :: tl) 0x30 with
        | none => rw [h30] at hn; cases hn
        | some p =>
          rcases p with ⟨_, rest⟩; rw [h30] at hn; dsimp only at hn
          cases hr : countTlv30Aux rest.length rest with
          | none => rw [hr] at hn; cases hn
          | some m =>
            rw [hr] at hn; simp only [Option.map_some, Option.some.injEq] at hn
            exact ⟨Nat.zero_le _, fun _ => by simp; omega⟩
      | some p =>
        rcases p with ⟨atv, rest⟩
        obtain ⟨_, h30, hlenR, _, _⟩ := parseOneAtv_der30 h1
        have hbl : (b0 :: tl).length = tl.length + 1 := rfl
        obtain ⟨ihT, ihF, ihC⟩ := parseRdnPrefix_spec f rest (by omega)
        dsimp only
        refine ⟨fun ht => by rw [ihT ht]; rfl, fun hf => by rw [ihF hf]; rfl, fun n hn => ?_⟩
        rw [countTlv30Aux_unfold_ne_nil hne, h30] at hn; dsimp only at hn
        cases hr : countTlv30Aux rest.length rest with
        | none => rw [hr] at hn; cases hn
        | some m =>
          rw [hr] at hn; simp only [Option.map_some, Option.some.injEq] at hn
          obtain ⟨hcm1, hcm2⟩ := ihC m hr
          exact ⟨by simp; omega, fun hf => by simp; have := hcm2 hf; omega⟩

private def remAtvsFrom : List NameAtv → BitVec 64 → Nat → List NameAtv
  | [], _, _ => []
  | b :: rest, used, idx =>
    if used.getLsbD idx then remAtvsFrom rest used (idx + 1)
    else b :: remAtvsFrom rest used (idx + 1)

private theorem remAtvsFrom_zero (rb : List NameAtv) (idx : Nat) :
    remAtvsFrom rb 0#64 idx = rb := by
  induction rb generalizing idx with
  | nil => rfl
  | cons b rest ih => simp [remAtvsFrom, ih]

private theorem remAtvsFrom_append (l1 l2 : List NameAtv) (used : BitVec 64) (idx : Nat) :
    remAtvsFrom (l1 ++ l2) used idx =
      remAtvsFrom l1 used idx ++ remAtvsFrom l2 used (idx + l1.length) := by
  induction l1 generalizing idx with
  | nil => simp [remAtvsFrom]
  | cons x xs ih =>
    simp only [List.cons_append, remAtvsFrom, List.length_cons]
    have hidx : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    cases used.getLsbD idx <;> simp [ih, hidx]

private theorem remAtvsFrom_congr {rb : List NameAtv} {u1 u2 : BitVec 64} {idx : Nat}
    (h : ∀ j, idx ≤ j → j < idx + rb.length → u1.getLsbD j = u2.getLsbD j) :
    remAtvsFrom rb u1 idx = remAtvsFrom rb u2 idx := by
  induction rb generalizing idx with
  | nil => rfl
  | cons b rest ih =>
    simp only [remAtvsFrom, h idx (Nat.le_refl _) (by simp)]
    have hrest : remAtvsFrom rest u1 (idx + 1) = remAtvsFrom rest u2 (idx + 1) :=
      ih (fun j hj1 hj2 => h j (by omega) (by simp; omega))
    cases u2.getLsbD idx <;> simp [hrest]

private theorem eraseFirstMatchingAtv_append_no_match (a : NameAtv) {l1 l2 : List NameAtv}
    (hno : ∀ x ∈ l1, atvMatchesCanon a x = false) :
    eraseFirstMatchingAtv a (l1 ++ l2) = (eraseFirstMatchingAtv a l2).map (l1 ++ ·) := by
  induction l1 with
  | nil => cases h : eraseFirstMatchingAtv a l2 <;> simp [h]
  | cons x xs ih =>
    simp only [List.cons_append, eraseFirstMatchingAtv, hno x (by simp), Bool.false_eq_true,
      ↓reduceIte, ih (fun y hy => hno y (by simp [hy]))]
    cases eraseFirstMatchingAtv a l2 <;> rfl

private theorem atvMatchesCanon_eq_oid_and_val (a b : NameAtv) :
    atvMatchesCanon a b = ((a.oid == b.oid) && atvValMatchesCanon a.val a.vtag b.val b.vtag) := by
  unfold atvMatchesCanon atvValMatchesCanon
  by_cases hoid : a.oid = b.oid
  · rw [hoid]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    rfl
  · simp [bne_iff_ne.mpr hoid, beq_eq_false_iff_ne.mpr hoid]

private theorem bv64_and_shl1_eq_zero_iff (used : BitVec 64) {idx : Nat} (hi : idx < 64) :
    ((used &&& (1#64 <<< idx)) == 0#64) = !used.getLsbD idx := by
  cases h : used.getLsbD idx with
  | false =>
    simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      show (0#64 : BitVec 64).getLsbD j = false by simp]
    by_cases hji : j = idx
    · subst hji; simp [h]
    · by_cases hle : idx ≤ j
      · have hne0 : j - idx ≠ 0 := by omega
        simp [BitVec.getLsbD_one, hne0]
      · simp [hle]
  | true =>
    simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have hbit := congrArg (·.getLsbD idx) heq
    simp [hi] at hbit
    rw [BitVec.getLsbD_eq_getElem hi] at h
    rw [h] at hbit; cases hbit

private theorem bv64_or_shl1_getLsbD (used : BitVec 64) {idx j : Nat}
    (hi : idx < 64) (hj : j < 64) :
    (used ||| (1#64 <<< idx)).getLsbD j = (used.getLsbD j || decide (j = idx)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hj, BitVec.getLsbD_one]
  by_cases hji : j = idx
  · subst hji; simp
  · by_cases hle : idx ≤ j
    · have hne0 : j - idx ≠ 0 := by omega
      simp [hji, hne0]
    · simp [hle, hji]

private theorem rdnOkSpec_step_erase_none {aBs bBs remA restA : List UInt8} {atvA : NameAtv}
    {rbPfx : List NameAtv} {bAllOk : Bool} {usedV : BitVec 64}
    (hA0 : remA ≠ []) (hPA : parseOneAtv remA = some (atvA, restA))
    (hErase : eraseFirstMatchingAtv atvA (remAtvsFrom rbPfx usedV 0) = none)
    (hOkEq : rdnOkSpec aBs bBs =
      if bAllOk then
        match parseRdnAtvsAux remA.length remA with
        | some ra => rdnListBijects ra (remAtvsFrom rbPfx usedV 0)
        | none => false
      else false) : rdnOkSpec aBs bBs = false := by
  rw [hOkEq, parseRdnAtvsAux_unfold_parseOneAtv hA0, hPA]; dsimp only
  cases bAllOk with
  | false => rfl
  | true =>
    cases parseRdnAtvsAux restA.length restA with
    | none => rfl
    | some tlA => simp [rdnListBijects, hErase]

private theorem rdnOkSpec_step_erase_some {aBs bBs remA restA : List UInt8} {atvA : NameAtv}
    {rbPfx : List NameAtv} {bAllOk : Bool} {usedV used' : BitVec 64}
    (hA0 : remA ≠ []) (hPA : parseOneAtv remA = some (atvA, restA))
    (hErase : eraseFirstMatchingAtv atvA (remAtvsFrom rbPfx usedV 0) =
      some (remAtvsFrom rbPfx used' 0))
    (hOkEq : rdnOkSpec aBs bBs =
      if bAllOk then
        match parseRdnAtvsAux remA.length remA with
        | some ra => rdnListBijects ra (remAtvsFrom rbPfx usedV 0)
        | none => false
      else false) :
    rdnOkSpec aBs bBs =
      if bAllOk then
        match parseRdnAtvsAux restA.length restA with
        | some ra => rdnListBijects ra (remAtvsFrom rbPfx used' 0)
        | none => false
      else false := by
  rw [hOkEq, parseRdnAtvsAux_unfold_parseOneAtv hA0, hPA]; dsimp only
  cases bAllOk with
  | false => rfl
  | true =>
    cases parseRdnAtvsAux restA.length restA with
    | none => rfl
    | some tlA => simp [rdnListBijects, hErase]

private theorem rdnOkSpec_eq_prefix {aBs bBs : List UInt8} {na : Nat}
    (hCountA : countTlv30Aux aBs.length aBs = some na)
    (hCountB : countTlv30Aux bBs.length bBs = some na) (hna0 : na ≠ 0) (hLe64 : na ≤ 64) :
    let rbPfx := (parseRdnPrefixAux bBs.length bBs).1
    let bAllOk := (parseRdnPrefixAux bBs.length bBs).2
    rdnOkSpec aBs bBs =
      if bAllOk then
        match parseRdnAtvsAux aBs.length aBs with
        | some ra => rdnListBijects ra (remAtvsFrom rbPfx 0#64 0)
        | none => false
      else false := by
  obtain ⟨hbSpecT, hbSpecF, _⟩ := parseRdnPrefix_spec bBs.length bBs (Nat.le_refl _)
  intro rbPfx bAllOk
  unfold rdnOkSpec; rw [remAtvsFrom_zero]
  cases hb : bAllOk with
  | false => rw [hbSpecF hb]; cases parseRdnAtvsAux aBs.length aBs <;> rfl
  | true =>
    rw [hbSpecT hb]
    cases hpa : parseRdnAtvsAux aBs.length aBs with
    | none => rfl
    | some ra =>
      have hca := countTlv30Aux_of_parseRdnAtvsAux aBs.length aBs ra (Nat.le_refl _) hpa
      have hcb := countTlv30Aux_of_parseRdnAtvsAux bBs.length bBs rbPfx (Nat.le_refl _) (hbSpecT hb)
      rw [hCountA] at hca; rw [hCountB] at hcb
      have hla : ra.length = na := Option.some.inj hca.symm
      have hlb : rbPfx.length = na := Option.some.inj hcb.symm
      have hraNe : ra.isEmpty = false := by
        cases ra with | nil => simp at hla; omega | cons _ _ => rfl
      dsimp only [rbPfx] at hlb ⊢
      simp [hraNe, hla, hlb, hLe64]

private theorem remAtvsFrom_no_match_step {pfx : List NameAtv} {atvA atvB : NameAtv}
    {used : BitVec 64} (hNoMatch : ∀ x ∈ remAtvsFrom pfx used 0, atvMatchesCanon atvA x = false)
    (hSkip : used.getLsbD pfx.length = true ∨ atvMatchesCanon atvA atvB = false) :
    ∀ x ∈ remAtvsFrom (pfx ++ [atvB]) used 0, atvMatchesCanon atvA x = false := by
  rw [remAtvsFrom_append, Nat.zero_add, remAtvsFrom, remAtvsFrom]
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hNoMatch x h1
  · rcases hSkip with hSet | hNM
    · simp [hSet] at h2
    · cases hu : used.getLsbD pfx.length with
      | true => simp [hu] at h2
      | false =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2
        subst h2; exact hNM

private theorem remAtvsFrom_match_step {pfx restB : List NameAtv} {atvA atvB : NameAtv}
    {used : BitVec 64} (hLen : pfx.length + (atvB :: restB).length ≤ 64)
    (hNo : ∀ x ∈ remAtvsFrom pfx used 0, atvMatchesCanon atvA x = false)
    (hUnset : used.getLsbD pfx.length = false) (hMatch : atvMatchesCanon atvA atvB = true) :
    let used' := used ||| (1#64 <<< pfx.length)
    eraseFirstMatchingAtv atvA (remAtvsFrom (pfx ++ atvB :: restB) used 0) =
      some (remAtvsFrom (pfx ++ atvB :: restB) used' 0) ∧
    (remAtvsFrom (pfx ++ atvB :: restB) used' 0).length + 1 =
      (remAtvsFrom (pfx ++ atvB :: restB) used 0).length := by
  intro used'
  have hidxLt : pfx.length < 64 := by simp at hLen; omega
  have hL : remAtvsFrom (pfx ++ atvB :: restB) used 0 =
      remAtvsFrom pfx used 0 ++ atvB :: remAtvsFrom restB used (pfx.length + 1) := by
    rw [remAtvsFrom_append, Nat.zero_add, remAtvsFrom, hUnset]; simp
  have hPfxEq : remAtvsFrom pfx used' 0 = remAtvsFrom pfx used 0 :=
    remAtvsFrom_congr fun j hj1 hj2 => by
      rw [bv64_or_shl1_getLsbD used hidxLt (by omega)]
      simp [show ¬ (j = pfx.length) by omega]
  have hRestEq : remAtvsFrom restB used' (pfx.length + 1) =
      remAtvsFrom restB used (pfx.length + 1) :=
    remAtvsFrom_congr fun j hj1 hj2 => by
      rw [bv64_or_shl1_getLsbD used hidxLt (by simp at hLen; omega)]
      simp [show ¬ (j = pfx.length) by omega]
  have hSet : used'.getLsbD pfx.length = true := by
    dsimp only [used']; rw [bv64_or_shl1_getLsbD used hidxLt hidxLt]; simp
  have hR : remAtvsFrom (pfx ++ atvB :: restB) used' 0 =
      remAtvsFrom pfx used 0 ++ remAtvsFrom restB used (pfx.length + 1) := by
    rw [remAtvsFrom_append, Nat.zero_add, remAtvsFrom, hSet, hPfxEq, hRestEq]; rfl
  refine ⟨?_, ?_⟩
  · rw [hL, eraseFirstMatchingAtv_append_no_match atvA hNo, eraseFirstMatchingAtv, hMatch, hR]; rfl
  · rw [hL, hR, List.length_append, List.length_append, List.length_cons]; omega

/-! ## 2. Compositional Stage Combinators (`count_tlv30`, `parse_atv`, `cell8`, unwinders) -/

private theorem wpRoInd_sa_cell8_zero_local {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (region p 1 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (webPkiNullReserved ro m → webPkiNullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 1) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 1) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 1) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 1 1 (fun p done =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0#32, ()) } fun z =>
      .store (t := i8) (Arg.var z.fst) (Arg.var p) (body p done)) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  obtain ⟨v0, hm0c⟩ := region_to_cell8 hm0
  obtain ⟨hSt, hm1⟩ := store_cell (t := i8) 0#8 (by decide) hm0c
  refine ⟨hSt, hbody p _ (sep_mono (fun _ h => cell_to_region (b := 1) h) hm1)
    (fun hd => storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) hSt)
    (fun hn => let ⟨hn0, hp⟩ := hNull0 hn; ⟨nullReserved_of_store hn0, hp (by decide)⟩)
    done hdone⟩

private theorem wpRoInd_count_tlv30_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m m0 : Mem 64} {pC pTmp : BitVec 64} {done : Cont [i32]}
    {c0 : CBS} {bs : List UInt8} {Rother : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hpCNe : pC ≠ 0#64) (hpTmpNe : pTmp ≠ 0#64)
    (hbsLen : bs.length = c0.len.toNat) (hdNe : bs ≠ [] → c0.data ≠ 0#64)
    (hWrap : c0.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (c0.At pC) ⋆ region pTmp 16 ⋆ Rother ⋆ Eq m0) m)
    (hFb : WebPkiFrameBytesReadable ro m (Eq m0) c0.data bs)
    (hRet0 : ∀ (c' : CBS) (mOut : Mem 64),
      (Eq (c'.At pC) ⋆ region pTmp 16 ⋆ Rother ⋆ Eq m0) mOut →
      countTlv30Aux bs.length bs = none → done (0#32, ()) mOut)
    (hk : ∀ (n : Nat) (c' : CBS) (mOut : Mem 64),
      countTlv30Aux bs.length bs = some n → n ≤ bs.length →
      (Eq (c'.At pC) ⋆ region pTmp 16 ⋆ Rother ⋆ Eq m0) mOut →
      (∀ a, a ∈ m ↔ a ∈ mOut) →
      wpRoInd ro Γ Ψ Q X (k (BitVec.ofNat 64 n, ())) mOut) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [[i64]])
      (fun Js => Blocks.cons (fun cnt =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pC, Arg.imm 8#64, ()) } fun a =>
        .load i64 (Arg.var a.fst) fun ld =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 0#64, ()) } fun g =>
        .jnz (Arg.var g.fst)
          (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 48#32, ()) } fun tg =>
           .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
             (Arg.var pC, Arg.var tg.fst, Arg.var pTmp, ()) fun r =>
           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                   args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun cr =>
           .jnz (Arg.var cr.fst)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var cnt.fst, Arg.imm 1#64, ()) } fun nxt =>
              .jump Js.fst (Arg.var nxt.fst, ()))
             (.jump done (Arg.imm 0#32, ())))
          (k cnt)) Blocks.nil)
      fun Js => .jump Js.fst (Arg.imm 0#64, ())) m := by
  have hfit : bs.length < 2 ^ 64 := hbsLen ▸ c0.len.isLt
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun len xs ml =>
    ∃ (c : CBS) (rem : List UInt8) (acc : Nat),
      rem.length = len ∧ rem.length = c.len.toNat ∧ acc + rem.length ≤ bs.length ∧
      xs.1 = BitVec.ofNat 64 acc ∧
      (rem ≠ [] → c.data ≠ 0#64) ∧ c.data.toNat + rem.length < 2 ^ 64 ∧
      (Eq (c.At pC) ⋆ region pTmp 16 ⋆ Rother ⋆ Eq m0) ml ∧
      (∀ a, a ∈ m ↔ a ∈ ml) ∧
      WebPkiFrameBytesReadable ro ml (Eq m0) c.data rem ∧
      countTlv30Aux bs.length bs = (countTlv30Aux rem.length rem).map (acc + ·)
  refine wpRoInd_loop_group Inv ?_ fun Jl hJl =>
    hJl bs.length (0#64, ()) m ⟨c0, bs, 0, rfl, hbsLen, by omega, rfl, hdNe, hWrap, hm,
      fun _ => Iff.rfl, hFb, by cases countTlv30Aux bs.length bs <;> simp⟩
  intro Jl len ⟨cntV, ⟨⟩⟩ ml ih ⟨c, rem, acc, hlen, hcLen, haccLe, hcntEq, hcdNe, hcWrap, hmL,
    hdomL, hFbL, hCountEq⟩
  dsimp only at hcntEq
  dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64]
  refine ⟨c.len, load_cbs_len_ro (p := pC) (by fperm hmL), ?_⟩
  by_cases hR0 : rem = []
  · subst hR0
    have hc0 : c.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcLen.symm)
    rw [hc0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    rw [hcntEq]
    have hAccCount : countTlv30Aux bs.length bs = some acc := by
      simpa [countTlv30Aux] using hCountEq
    exact hk acc c ml hAccCount (by simpa using haccLe) hmL hdomL
  · have hPos : 0 < rem.length := by cases rem with | nil => exact absurd rfl hR0 | cons _ _ => simp
    have hGt0 : (0#64 : BitVec 64).ult c.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
    refine ⟨fun _ => ?_, fun hf => absurd (hGt0.symm.trans hf) (by decide)⟩
    refine wpRoInd_call_der24_u32_jnz hDer hpCNe hpTmpNe (hcdNe hR0) hcLen
      (by fperm hmL) (frameBytesReadable_weaken_R hFbL (fun _ hmr => ⟨Rother, by fperm hmr⟩)) ?_ ?_
    · intro hNone
      have hCNone : countTlv30Aux bs.length bs = none := by
        rw [hCountEq, countTlv30Aux_unfold_ne_nil hR0, show derGetTlv24 rem 0x30 = none from hNone]
        rfl
      exact hRet0 c ml hmL hCNone
    · intro val rest m2 hD30 hhdr hsum _ hrem hm2 hdom2 _ _
      let hdr := rem.length - (val.length + rest.length)
      let c' : CBS := { data := c.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 val.length,
                        len := BitVec.ofNat 64 rest.length }
      have hRestLen : rest.length = c'.len.toNat := by
        simp [c', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
      have hRestData : c'.data = c.data + BitVec.ofNat 64 (hdr + val.length) := by
        dsimp only [c']; rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hFbRest : WebPkiFrameBytesReadable ro m2 (Eq m0) c'.data rest := by
        have h1 := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hFbL (mem_inter_ro_of_same_dom hdom2))
          (off := hdr + val.length) (len := rest.length) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [List.length_drop]; omega), ← hRestData] at h1
        have hr' : rem.drop (hdr + val.length) = rest := hrem.symm
        rw [hr'] at h1; exact h1
      have hm2R : (Eq (c'.At pC) ⋆ region pTmp 16 ⋆ Rother ⋆ Eq m0) m2 := by
        have r := cbs_At_to_region (p := pTmp) (by fperm hm2); fperm r
      have hAdd1 : cntV + 1#64 = BitVec.ofNat 64 (acc + 1) := by
        rw [hcntEq, bv64_add_one_eq acc (by omega)]
      have hCountNext : countTlv30Aux bs.length bs =
          (countTlv30Aux rest.length rest).map (acc + 1 + ·) := by
        rw [hCountEq, countTlv30Aux_unfold_ne_nil hR0,
          show derGetTlv24 rem 0x30 = some (val, rest) from hD30]
        dsimp only
        cases countTlv30Aux rest.length rest with
        | none => rfl
        | some k => simp only [Option.map_some]; congr 1; omega
      have hRestLt : rest.length < len := by omega
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      exact ih rest.length (cntV + 1#64, ()) m2 hRestLt
        ⟨c', rest, acc + 1, rfl, hRestLen, by omega, hAdd1,
          fun _ => hRestData ▸ ptr_add_ne_zero (hcdNe hR0) hcWrap (by omega),
          hRestData ▸ ptr_add_no_wrap hcWrap (by omega), hm2R,
          fun a => (hdomL a).trans (hdom2 a), hFbRest, hCountNext⟩

private theorem wpRoInd_call_parse_atv_eq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m mR : Mem 64} {rdnPtr oidPtr tagPtr valPtr : BitVec 64}
    {rdn : CBS} {bs : List UInt8} {k : Tup Val [i32] → Expr Val Cont rs}
    (hAtv : Γ.Has "asym_parse_atv" (asymParseAtvSpec ro))
    (hNull : webPkiNullReserved ro m)
    (hRdnNe : rdnPtr ≠ 0#64) (hOidNe : oidPtr ≠ 0#64) (hValNe : valPtr ≠ 0#64)
    (hbsLen : bs.length = rdn.len.toNat) (hdNe : rdn.data ≠ 0#64)
    (hWrap : rdn.data.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (rdn.At rdnPtr) ⋆ region oidPtr 16 ⋆ region tagPtr 1 ⋆ region valPtr 16 ⋆ Eq mR) m)
    (hFb : WebPkiFrameBytesReadable ro m (Eq mR) rdn.data bs)
    (hkNone : parseOneAtv bs = none → ∀ m',
      (region rdnPtr 16 ⋆ region oidPtr 16 ⋆ region tagPtr 1 ⋆ region valPtr 16 ⋆ Eq mR) m' →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m')
    (hkSome : ∀ (atv : NameAtv) (rem : List UInt8) (oidCbs valCbs : CBS) (m' : Mem 64),
      parseOneAtv bs = some (atv, rem) →
      oidCbs.len = BitVec.ofNat 64 atv.oid.length →
      valCbs.len = BitVec.ofNat 64 atv.val.length →
      WebPkiFrameBytesReadable ro m' (Eq mR) oidCbs.data atv.oid →
      WebPkiFrameBytesReadable ro m' (Eq mR) valCbs.data atv.val →
      (Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
              len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
        Eq (oidCbs.At oidPtr) ⋆ cell8 tagPtr atv.vtag.toBitVec ⋆
        Eq (valCbs.At valPtr) ⋆ Eq mR) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "asym_parse_atv"
      (Arg.var rdnPtr, Arg.var oidPtr, Arg.var tagPtr, Arg.var valPtr, ()) k) m := by
  let PostA : Post [i32] := fun r m' =>
    match parseOneAtv bs with
    | none =>
      r.1 = 0#32 ∧ (region rdnPtr 16 ⋆ region oidPtr 16 ⋆ region tagPtr 1 ⋆ region valPtr 16 ⋆
        Eq mR) m'
    | some (atv, rem) =>
      r.1 = 1#32 ∧ ∃ (oidCbs valCbs : CBS),
        oidCbs.len = BitVec.ofNat 64 atv.oid.length ∧
        valCbs.len = BitVec.ofNat 64 atv.val.length ∧
        WebPkiFrameBytesReadable ro m' (Eq mR) oidCbs.data atv.oid ∧
        WebPkiFrameBytesReadable ro m' (Eq mR) valCbs.data atv.val ∧
        (Eq (({ data := rdn.data + BitVec.ofNat 64 (bs.length - rem.length),
                len := BitVec.ofNat 64 rem.length } : CBS).At rdnPtr) ⋆
          Eq (oidCbs.At oidPtr) ⋆ cell8 tagPtr atv.vtag.toBitVec ⋆
          Eq (valCbs.At valPtr) ⋆ Eq mR) m'
  refine wpRoInd_call_has hAtv PostA ?_ ?_
  · dsimp only [asymParseAtvSpec, vals, Arg.val]
    refine ⟨hNull, hRdnNe, hOidNe, hValNe, rdn, bs, Eq mR, hbsLen, hdNe, hWrap, hm, hFb, ?_⟩
    cases hP : parseOneAtv bs with
    | none => intro m' hm'; dsimp only [PostA]; rw [hP]; exact ⟨rfl, hm'⟩
    | some pr =>
      rcases pr with ⟨atv, rem⟩; intro m' hex; dsimp only [PostA]; rw [hP]; exact ⟨rfl, hex⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostA] at hPost
    cases hP : parseOneAtv bs with
    | none => rw [hP] at hPost; obtain ⟨rfl, hm'⟩ := hPost; exact hkNone hP m' hm'
    | some pr =>
      rcases pr with ⟨atv, rem⟩; rw [hP] at hPost
      obtain ⟨rfl, oidCbs, valCbs, hOidL, hValL, hFbO, hFbV, hm'⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_same_dom
          (same_dom_sep_2
            (same_dom_sep_2
              (same_dom_sep_2 (fun _ _ => cbs_At_same_dom) (fun _ _ => cbs_region_same_dom))
              (fun _ _ => cell8_region_same_dom))
            (fun _ _ => cbs_region_same_dom))
          (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl) hm hm'
      exact hkSome atv rem oidCbs valCbs m' hP hOidL hValL hFbO hFbV hm' hdom

private theorem parseOneAtv_next_cbs {ro : RoState} {m mPrev mNext : Mem 64}
    {c : CBS} {bs rem : List UInt8} {atv : NameAtv}
    (hP : parseOneAtv bs = some (atv, rem)) (hcLen : bs.length = c.len.toNat)
    (hcNe : c.data ≠ 0#64) (hcWrap : c.data.toNat + bs.length < 2 ^ 64)
    (hdom : ∀ a, a ∈ mPrev ↔ a ∈ mNext)
    (hFb : WebPkiFrameBytesReadable ro mPrev (Eq m) c.data bs) :
    let cRem : CBS := { data := c.data + BitVec.ofNat 64 (bs.length - rem.length),
                        len := BitVec.ofNat 64 rem.length }
    rem.length = cRem.len.toNat ∧ (rem ≠ [] → cRem.data ≠ 0#64) ∧
    cRem.data.toNat + rem.length < 2 ^ 64 ∧
    WebPkiFrameBytesReadable ro mNext (Eq m) cRem.data rem := by
  obtain ⟨val30, h30, hlenR, _, _⟩ := parseOneAtv_der30 hP
  obtain ⟨hhdr, hsum, _, hrem⟩ := derGetTlv24_some_slice h30
  have hfit : bs.length < 2 ^ 64 := hcLen ▸ c.len.isLt
  have hOffEq :
      bs.length - (val30.length + rem.length) + val30.length = bs.length - rem.length := by
    omega
  refine ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 2 ^ 64)],
    fun _ => ptr_add_ne_zero hcNe hcWrap (by omega), ptr_add_no_wrap hcWrap (by omega), ?_⟩
  have h1 := frameBytesReadable_slice
    (frameBytesReadable_ro_inter hFb (mem_inter_ro_of_same_dom hdom))
    (off := bs.length - rem.length) (len := rem.length) (by omega) (by omega)
  rw [List.take_of_length_le (by simp [List.length_drop]; omega)] at h1
  have hr' : bs.drop (bs.length - rem.length) = rem := by rw [← hOffEq]; exact hrem.symm
  rw [hr'] at h1; exact h1

private theorem wpRoInd_unwind_3level_5 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q1 Q2 Q3 : Post rs} {X1 X2 X3 : XPost} {p1 p2 p3 : BitVec 64} {n1 n2 n3 : Nat}
    {d1 d2 d3 : Cont [i32, i64, i64, i32, i32]} {j0 : Cont [i64]} {j1 : Cont [i64, i64, i32]}
    {jE : Cont [i32, i64, i32]} {usedV idxV : BitVec 64}
    (hd3 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p3 n3) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q3 X3
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump d2 (Arg.imm 0#32, Arg.var res.2.1, Arg.var res.2.2.1, Arg.var res.2.2.2.1,
              Arg.imm 0#32, ()))
           (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var res.1, Arg.imm 1#32, ()) } fun c1 =>
            .jnz (Arg.var c1.fst)
              (.jump d2 (Arg.imm 1#32, Arg.var res.2.1, Arg.var res.2.2.1, Arg.var res.2.2.2.1,
                 Arg.imm 0#32, ()))
              (.jump d2 (Arg.imm 1000#32, Arg.var usedV, Arg.var idxV, Arg.imm 0#32,
                 Arg.var res.2.2.2.2.1, ())))) m') → d3 res m_out)
    (hd2 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p2 n2) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q2 X2
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump d1 (Arg.imm 0#32, Arg.var res.2.1, Arg.var res.2.2.1, Arg.var res.2.2.2.1,
              Arg.imm 0#32, ()))
           (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var res.1, Arg.imm 1#32, ()) } fun c1 =>
            .jnz (Arg.var c1.fst)
              (.jump d1 (Arg.imm 1#32, Arg.var res.2.1, Arg.var res.2.2.1, Arg.var res.2.2.2.1,
                 Arg.imm 0#32, ()))
              (.jump d1 (Arg.imm 1000#32, Arg.var usedV, Arg.var idxV, Arg.imm 0#32,
                 Arg.var res.2.2.2.2.1, ())))) m') → d2 res m_out)
    (hd1 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p1 n1) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q1 X1
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump j0 (Arg.var res.2.2.1, ()))
           (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var res.1, Arg.imm 1#32, ()) } fun c1 =>
            .jnz (Arg.var c1.fst)
              (.jump j1 (Arg.var res.2.1, Arg.var res.2.2.1, Arg.var res.2.2.2.1, ()))
              (.jump jE (Arg.imm 1000#32, Arg.var usedV, Arg.var res.2.2.2.2.1, ())))) m') →
      d1 res m_out)
    (code : BitVec 32) (u' idx' : BitVec 64) (mch rv : BitVec 32)
    (H' : Mem 64 → Prop) (mOut : Mem 64)
    (hmO : (H' ⋆ region p1 n1 ⋆ region p2 n2 ⋆ region p3 n3) mOut)
    (hk : ∀ m3', H' m3' →
      (code = 0#32 → j0 (idx', ()) m3') ∧
      (code = 1#32 → j1 (u', idx', mch, ()) m3') ∧
      (code ≠ 0#32 → code ≠ 1#32 → jE (1000#32, usedV, rv, ()) m3')) :
    d3 (code, u', idx', mch, rv, ()) mOut := by
  refine hd3 (code, u', idx', mch, rv, ()) mOut (H' ⋆ region p1 n1 ⋆ region p2 n2)
    (by fperm hmO) fun m1' h1' => ?_
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  by_cases hc0 : code = 0#32
  · subst hc0; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine hd2 (0#32, u', idx', mch, 0#32, ()) m1' (H' ⋆ region p1 n1) (by fperm h1')
      fun m2' h2' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine hd1 (0#32, u', idx', mch, 0#32, ()) m2' H' (by fperm h2') fun m3' h3' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    exact ⟨fun _ => (hk m3' h3').1 rfl, fun hf => absurd hf (by decide)⟩
  · have hc0F : (code == 0#32) = false := beq_eq_false_iff_ne.mpr hc0
    refine ⟨fun ht => absurd (hc0F.symm.trans ht) (by decide), fun _ => ?_⟩
    by_cases hc1 : code = 1#32
    · subst hc1; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine hd2 (1#32, u', idx', mch, 0#32, ()) m1' (H' ⋆ region p1 n1) (by fperm h1')
        fun m2' h2' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ =>
        ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩⟩
      refine hd1 (1#32, u', idx', mch, 0#32, ()) m2' H' (by fperm h2') fun m3' h3' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      exact ⟨fun ht => absurd ht (by decide), fun _ =>
        ⟨fun _ => (hk m3' h3').2.1 rfl, fun hf => absurd hf (by decide)⟩⟩
    · have hc1F : (code == 1#32) = false := beq_eq_false_iff_ne.mpr hc1
      refine ⟨fun ht => absurd (hc1F.symm.trans ht) (by decide), fun _ => ?_⟩
      refine hd2 (1000#32, usedV, idxV, 0#32, rv, ()) m1' (H' ⋆ region p1 n1) (by fperm h1')
        fun m2' h2' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ =>
        ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
      refine hd1 (1000#32, usedV, idxV, 0#32, rv, ()) m2' H' (by fperm h2') fun m3' h3' => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      exact ⟨fun ht => absurd ht (by decide), fun _ =>
        ⟨fun ht => absurd ht (by decide), fun _ => (hk m3' h3').2.2 hc0 hc1⟩⟩

private theorem wpRoInd_unwind_3level_3 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q1 Q2 Q3 : Post rs} {X1 X2 X3 : XPost} {p1 p2 p3 : BitVec 64} {n1 n2 n3 : Nat}
    {d1 d2 d3 : Cont [i32, i64, i32]} {j0 : Cont [i64]} {jE : Cont [i32]} {usedV : BitVec 64}
    (hd3 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p3 n3) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q3 X3
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump d2 (Arg.imm 0#32, Arg.var res.2.1, Arg.imm 0#32, ()))
           (.jump d2 (Arg.imm 1000#32, Arg.var usedV, Arg.var res.2.2.1, ()))) m') → d3 res m_out)
    (hd2 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p2 n2) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q2 X2
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump d1 (Arg.imm 0#32, Arg.var res.2.1, Arg.imm 0#32, ()))
           (.jump d1 (Arg.imm 1000#32, Arg.var usedV, Arg.var res.2.2.1, ()))) m') → d2 res m_out)
    (hd1 : ∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p1 n1) m_out →
      (∀ m', H' m' → wpRoInd ro Γ Ψ Q1 X1
        (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var res.1, Arg.imm 0#32, ()) } fun c0 =>
         .jnz (Arg.var c0.fst)
           (.jump j0 (Arg.var res.2.1, ()))
           (.jump jE (Arg.var res.2.2.1, ()))) m') → d1 res m_out)
    (code : BitVec 32) (u' : BitVec 64) (rv : BitVec 32) (H' : Mem 64 → Prop) (mOut : Mem 64)
    (hmO : (H' ⋆ region p1 n1 ⋆ region p2 n2 ⋆ region p3 n3) mOut)
    (hk : ∀ m3', H' m3' → (code = 0#32 → j0 (u', ()) m3') ∧ (code ≠ 0#32 → jE (rv, ()) m3')) :
    d3 (code, u', rv, ()) mOut := by
  refine hd3 (code, u', rv, ()) mOut (H' ⋆ region p1 n1 ⋆ region p2 n2)
    (by fperm hmO) fun m1' h1' => ?_
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  by_cases hc0 : code = 0#32
  · subst hc0; refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine hd2 (0#32, u', 0#32, ()) m1' (H' ⋆ region p1 n1) (by fperm h1') fun m2' h2' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    refine hd1 (0#32, u', 0#32, ()) m2' H' (by fperm h2') fun m3' h3' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    exact ⟨fun _ => (hk m3' h3').1 rfl, fun hf => absurd hf (by decide)⟩
  · have hc0F : (code == 0#32) = false := beq_eq_false_iff_ne.mpr hc0
    refine ⟨fun ht => absurd (hc0F.symm.trans ht) (by decide), fun _ => ?_⟩
    refine hd2 (1000#32, usedV, rv, ()) m1' (H' ⋆ region p1 n1) (by fperm h1') fun m2' h2' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine hd1 (1000#32, usedV, rv, ()) m2' H' (by fperm h2') fun m3' h3' => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    exact ⟨fun ht => absurd ht (by decide), fun _ => (hk m3' h3').2 hc0⟩

private theorem cbs_cell_cbs_to_reg {p1 p2 p3 : BitVec 64} {c1 c3 : CBS} {v2 : BitVec 8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (c1.At p1) ⋆ cell8 p2 v2 ⋆ Eq (c3.At p3) ⋆ R) m) :
    (region p1 16 ⋆ region p2 1 ⋆ region p3 16 ⋆ R) m := by
  have r1 := cbs_At_to_region (p := p1) (by fperm hm)
  have r2 := cbs_At_to_region (p := p3) (by fperm r1)
  have r3 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm r2 : (cell8 p2 v2 ⋆ _) m)
  fperm r3

private theorem wpRoInd_rdn_check_bounds {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {dTmp : Cont [i32]} {k : Expr Val Cont rs}
    {aBs bBs : List UInt8} {na nb : Nat}
    (hCountA : countTlv30Aux aBs.length aBs = some na)
    (hCountB : countTlv30Aux bBs.length bBs = some nb)
    (hnaFit : na < 2 ^ 64) (hnbFit : nb < 2 ^ 64)
    (hRet0 : rdnOkSpec aBs bBs = false → dTmp (0#32, ()) m)
    (hk : na ≠ 0 → na = nb → na ≤ 64 → wpRoInd ro Γ Ψ Q X k m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var (BitVec.ofNat 64 na), Arg.imm 0#64, ()) } fun c0 =>
       .jnz (Arg.var c0.fst) (.jump dTmp (Arg.imm 0#32, ()))
         (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var (BitVec.ofNat 64 na), Arg.var (BitVec.ofNat 64 nb), ()) }
           fun c1 =>
          .jnz (Arg.var c1.fst) (.jump dTmp (Arg.imm 0#32, ()))
            (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var (BitVec.ofNat 64 na), Arg.imm 64#64, ()) } fun c2 =>
             .jnz (Arg.var c2.fst) (.jump dTmp (Arg.imm 0#32, ())) k))) m := by
  have hnaT : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaFit]
  have hnbT : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbFit]
  by_cases hna0 : na = 0
  · exact ⟨fun _ => hRet0 (rdnOkSpec_false_of_bad_counts hCountA hCountB (Or.inl hna0)),
      fun hf => absurd ((show (BitVec.ofNat 64 na == 0#64) = true by subst hna0; rfl).symm.trans hf)
        (by decide)⟩
  have hnaNe0 : (BitVec.ofNat 64 na == 0#64) = false := beq_eq_false_iff_ne.mpr fun hz =>
    hna0 (by have := congrArg BitVec.toNat hz; rwa [hnaT] at this)
  refine ⟨fun ht => absurd (hnaNe0.symm.trans ht) (by decide), fun _ => ?_⟩
  by_cases hne : na ≠ nb
  · have hNeT : (BitVec.ofNat 64 na != BitVec.ofNat 64 nb) = true := bne_iff_ne.mpr fun heq =>
      hne (by have := congrArg BitVec.toNat heq; rwa [hnaT, hnbT] at this)
    exact ⟨fun _ => hRet0 (rdnOkSpec_false_of_bad_counts hCountA hCountB (Or.inr (Or.inl hne))),
      fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
  have hEqNb : na = nb := Classical.not_not.mp hne; subst hEqNb
  refine ⟨fun ht => absurd ((bne_self_eq_false (BitVec.ofNat 64 na)).symm.trans ht) (by decide),
    fun _ => ?_⟩
  by_cases hgt64 : na > 64
  · have hGtT : (64#64 : BitVec 64).ult (BitVec.ofNat 64 na) = true := by
      simp only [BitVec.ult, hnaT, show (64#64 : BitVec 64).toNat = 64 from rfl,
        decide_eq_true_eq]; omega
    exact ⟨fun _ => hRet0 (rdnOkSpec_false_of_bad_counts hCountA hCountB (Or.inr (Or.inr hgt64))),
      fun hf => absurd (hGtT.symm.trans hf) (by decide)⟩
  have hGtF : (64#64 : BitVec 64).ult (BitVec.ofNat 64 na) = false := by
    simp only [BitVec.ult, hnaT, show (64#64 : BitVec 64).toNat = 64 from rfl,
      decide_eq_false_iff_not]; omega
  exact ⟨fun ht => absurd (hGtF.symm.trans ht) (by decide), fun _ => hk hna0 rfl (by omega)⟩

/-- Canonical FrameCalc V2.9 WP proof for `asym_rdn_eq_canon`. -/
public theorem asym_rdn_eq_canon_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlv24Spec ro))
    (hAtv : Γ.Has "asym_parse_atv" (asymParseAtvSpec ro))
    (hMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hValEq : Γ.Has "asym_atv_val_eq_canon" (asymAtvValEqCanonSpec ro)) :
    ∀ a m Q X, asymRdnEqCanonSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_rdn_eq_canon_body a m Q X := by
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_rdn_eq_canon_body
  dsimp only [asymRdnEqCanonSpec] at hspec
  obtain ⟨hNull, ca, cb, Ra, Rb, aBs, bBs, hmA, hmB, haLen, hbLen, haDataNe, haWrap, hbDataNe,
    hbWrap, hBrA, hBrB, hQ⟩ := hspec
  change Q (if rdnOkSpec aBs bBs = true then 1#32 else 0#32, ()) m at hQ
  refine wpRoInd_sa_cbs_copy hmA fun pCa m1 hm1 hD1 hN1 dCa hdCa => ?_
  obtain ⟨hN1', hpCaNe⟩ := hN1 hNull
  have hm1B : (Eq (cb.At bPtr) ⋆ (Rb ⋆ Eq (ca.At pCa))) m1 := by
    have h := sep_subst_eq_l (by fperm hm1 : (Eq m ⋆ Eq (ca.At pCa)) m1) hmB; fperm h
  refine wpRoInd_sa_cbs_copy hm1B fun pCb m2 hm2 hD2 hN2 dCb hdCb => ?_
  obtain ⟨hN2', hpCbNe⟩ := hN2 hN1'
  have hm2Full : (Eq (ca.At pCa) ⋆ Eq (cb.At pCb) ⋆ Eq m) m2 := by
    have h := sep_subst_eq_l (by fperm hm2 : (Eq m1 ⋆ Eq (cb.At pCb)) m2) hm1; fperm h
  refine wpRoInd_sa_cbs_zero hm2Full fun pTmp m3 hm3 hD3 hN3 dTmp hdTmp => ?_
  obtain ⟨hN3', hpTmpNe⟩ := hN3 hN2'
  have hRetTmp : ∀ (rc : BitVec 32) (cA' cB' : CBS) (mOut : Mem 64),
      (Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16 ⋆ Eq m) mOut → Q (rc, ()) m →
      dTmp (rc, ()) mOut := fun rc cA' cB' mOut hmO hq =>
    hdTmp (rc, ()) mOut (Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ Eq m) (by fperm hmO) fun m2' h2' =>
    hdCb (rc, ()) m2' (Eq (cA'.At pCa) ⋆ Eq m)
      (by have r := cbs_At_to_region (p := pCb) (by fperm h2'); fperm r) fun m1' h1' =>
    hdCa (rc, ()) m1' (Eq m)
      (by have r := cbs_At_to_region (p := pCa) (by fperm h1'); fperm r) fun m0' h0' => h0' ▸ hq
  have hFbA3 : WebPkiFrameBytesReadable ro m3 (Eq m) ca.data aBs :=
    fbr_of_br_eq hBrA (fun hd => hD3 (hD2 (hD1 hd)))
  have hFbB3 : WebPkiFrameBytesReadable ro m3 (Eq m) cb.data bBs :=
    fbr_of_br_eq hBrB (fun hd => hD3 (hD2 (hD1 hd)))
  -- Stages 1 & 2: count `0x30` TLVs in `ca` and `cb`
  refine wpRoInd_count_tlv30_loop hDer hpCaNe hpTmpNe haLen haDataNe haWrap (by fperm hm3) hFbA3
    (fun cA' mOut hmO hNoneA => by
      rw [rdnOkSpec_false_of_count_none_left hNoneA] at hQ
      exact hRetTmp 0#32 cA' cb mOut (by fperm hmO) hQ)
    fun na cA' m4 hCountA hnaLe hm4 hdom4 => ?_
  have hFbB4 : WebPkiFrameBytesReadable ro m4 (Eq m) cb.data bBs :=
    frameBytesReadable_ro_inter hFbB3 (mem_inter_ro_of_same_dom hdom4)
  refine wpRoInd_count_tlv30_loop hDer hpCbNe hpTmpNe hbLen hbDataNe hbWrap (by fperm hm4) hFbB4
    (fun cB' mOut hmO hNoneB => by
      rw [rdnOkSpec_false_of_count_none_right hNoneB] at hQ
      exact hRetTmp 0#32 cA' cB' mOut (by fperm hmO) hQ)
    fun nb cB' mBase hCountB hnbLe hmBase hdom5 => ?_
  have haFit : aBs.length < 2 ^ 64 := haLen ▸ ca.len.isLt
  have hbFit : bBs.length < 2 ^ 64 := hbLen ▸ cb.len.isLt
  have hNullBase : webPkiNullReserved ro mBase :=
    nullReserved_of_same_dom hdom5 (nullReserved_of_same_dom hdom4 hN3')
  refine wpRoInd_rdn_check_bounds hCountA hCountB (by omega) (by omega)
    (fun hF => by rw [hF] at hQ; exact hRetTmp 0#32 cA' cB' mBase (by fperm hmBase) hQ)
    fun hna0 hEqNb hLe64 => ?_
  subst hEqNb
  -- Stage 3: allocate `iter_a = *rdn_a_in` and run nested bijection loops
  have hmBaseFull : (Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16 ⋆ Eq m) mBase := by
    fperm hmBase
  have hmBaseA : (Eq (ca.At aPtr) ⋆ (Ra ⋆ Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16))
      mBase := by have h := sep_subst_eq_l (by fperm hmBaseFull : (Eq m ⋆ _) mBase) hmA; fperm h
  have hmBaseB : (Eq (cb.At bPtr) ⋆ (Rb ⋆ Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16))
      mBase := by have h := sep_subst_eq_l (by fperm hmBaseFull : (Eq m ⋆ _) mBase) hmB; fperm h
  have hFbABase : WebPkiFrameBytesReadable ro mBase (Eq mBase) ca.data aBs :=
    frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hFbA3
      (mem_inter_ro_of_same_dom fun a => (hdom4 a).trans (hdom5 a)))
      (fun _ hmr => hmr ▸ ⟨Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16, by fperm hmBaseFull⟩)
  have hFbBBase : WebPkiFrameBytesReadable ro mBase (Eq mBase) cb.data bBs :=
    frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hFbB4 (mem_inter_ro_of_same_dom hdom5))
      (fun _ hmr => hmr ▸ ⟨Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16, by fperm hmBaseFull⟩)
  refine wpRoInd_sa_cbs_copy hmBaseA fun pIA mIA hmIA hDIA hNIA dIA hdIA => ?_
  obtain ⟨hNIA', hpIANe⟩ := hNIA hNullBase
  have hRetIA : ∀ (rc : BitVec 32) (mOut : Mem 64), (region pIA 16 ⋆ Eq mBase) mOut →
      Q (rc, ()) m → dIA (rc, ()) mOut := fun rc mOut hmO hq =>
    hdIA (rc, ()) mOut (Eq mBase) (by fperm hmO) fun m' hm' =>
      hm' ▸ hRetTmp rc cA' cB' mBase hmBaseFull hq
  obtain ⟨hbSpecT, hbSpecF, hbSpecC⟩ := parseRdnPrefix_spec bBs.length bBs (Nat.le_refl _)
  obtain ⟨hbPfxLe, hbPfxLt⟩ := hbSpecC na hCountB
  let rbPfx := (parseRdnPrefixAux bBs.length bBs).1
  let bAllOk := (parseRdnPrefixAux bBs.length bBs).2
  let OuterInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun lenA xs mL =>
    ∃ (cIA : CBS) (remA : List UInt8) (remNa : Nat),
      remA.length = lenA ∧ remA.length = cIA.len.toNat ∧
      countTlv30Aux remA.length remA = some remNa ∧
      (remA ≠ [] → cIA.data ≠ 0#64) ∧ cIA.data.toNat + remA.length < 2 ^ 64 ∧
      (Eq (cIA.At pIA) ⋆ Eq mBase) mL ∧
      WebPkiFrameBytesReadable ro mL (Eq mBase) cIA.data remA ∧
      WebPkiFrameBytesReadable ro mL (Eq mBase) cb.data bBs ∧
      webPkiNullReserved ro mL ∧
      (bAllOk = true → (remAtvsFrom rbPfx xs.1 0).length = remNa) ∧
      (bAllOk = false → (remAtvsFrom rbPfx xs.1 0).length < remNa) ∧
      rdnOkSpec aBs bBs =
        (if bAllOk then
          match parseRdnAtvsAux remA.length remA with
          | some ra => rdnListBijects ra (remAtvsFrom rbPfx xs.1 0)
          | none => false
        else false)
  refine wpRoInd_loop_group OuterInv ?_ fun JOut hJOut =>
    hJOut aBs.length (0#64, ()) mIA ⟨ca, aBs, na, rfl, haLen, hCountA, haDataNe, haWrap,
      hmIA, frameBytesReadable_ro_inter hFbABase hDIA, frameBytesReadable_ro_inter hFbBBase hDIA,
      hNIA', fun ht => by
        rw [remAtvsFrom_zero]
        have hcb := countTlv30Aux_of_parseRdnAtvsAux bBs.length bBs rbPfx (Nat.le_refl _)
          (hbSpecT ht)
        rw [hCountB] at hcb; exact Option.some.inj hcb.symm,
      fun hf => by rw [remAtvsFrom_zero]; exact hbPfxLt hf,
      rdnOkSpec_eq_prefix hCountA hCountB hna0 hLe64⟩
  intro JOut lenA ⟨usedV, ⟨⟩⟩ mL ihOut ⟨cIA, remA, remNa, hLenA, hcIALen, hCntA, hcIAdNe, hcIAWrap,
    hmL, hFbAL, hFbBL, hNullL, hLenT, hLenF, hOkEq⟩
  dsimp only at hLenT hLenF hOkEq
  dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64]
  refine ⟨cIA.len, load_cbs_len_ro (p := pIA) (by fperm hmL), ?_⟩
  by_cases hA0 : remA = []
  · subst hA0
    have hc0 : cIA.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcIALen.symm)
    rw [hc0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    have hRemNa0 : remNa = 0 := by simp [countTlv30Aux] at hCntA; omega
    have hbTrue : bAllOk = true := by
      cases hb : bAllOk with | true => rfl | false => have := hLenF hb; omega
    have hRemNil : remAtvsFrom rbPfx usedV 0 = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hLenT hbTrue, hRemNa0])
    have hOkT : rdnOkSpec aBs bBs = true := by rw [hOkEq, hbTrue, hRemNil]; rfl
    rw [hOkT] at hQ; simp only [↓reduceIte] at hQ
    exact hRetIA 1#32 mL (cbs_At_to_region (p := pIA) hmL) hQ
  have hAPos : 0 < remA.length := by
    cases remA with | nil => exact absurd rfl hA0 | cons _ _ => simp
  have hAGt0 : (0#64 : BitVec 64).ult cIA.len = true := by
    simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
  refine ⟨fun _ => ?_, fun hf => absurd (hAGt0.symm.trans hf) (by decide)⟩
  refine wpRoInd_sa_cbs_zero hmL fun pOidA _ hmOA hDOA hNOA dOidA hdOidA => ?_
  obtain ⟨hNOA', hpOidANe⟩ := hNOA hNullL
  refine wpRoInd_sa_cbs_zero hmOA fun pValA _ hmVA hDVA hNVA dValA hdValA => ?_
  obtain ⟨hNVA', hpValANe⟩ := hNVA hNOA'
  refine wpRoInd_sa_cell8_zero_local hmVA fun pTagA mTA hmTA hDTA hNTA dTagA hdTagA => ?_
  obtain ⟨hNTA', hpTagANe⟩ := hNTA hNVA'
  have hInterTA : mL.inter ro.mem = ∅ → mTA.inter ro.mem = ∅ := fun hd => hDTA (hDVA (hDOA hd))
  have hFailTA : ∀ mOut, (region pIA 16 ⋆ Eq mBase ⋆ region pOidA 16 ⋆ region pValA 16 ⋆
      region pTagA 1) mOut → rdnOkSpec aBs bBs = false →
      dTagA (1000#32, usedV, 0#32, ()) mOut := fun mOut hmO hF => by
    rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    exact wpRoInd_unwind_3level_3 hdTagA hdValA hdOidA 1000#32 usedV 0#32
      (region pIA 16 ⋆ Eq mBase) mOut (by fperm hmO) fun m3' h3' =>
      ⟨fun h => absurd h (by decide), fun _ => hRetIA 0#32 m3' h3' hQ⟩
  refine wpRoInd_call_parse_atv_eq hAtv hNTA' hpIANe hpOidANe hpValANe hcIALen (hcIAdNe hA0)
    hcIAWrap (by fperm hmTA) (frameBytesReadable_ro_inter hFbAL hInterTA) ?_ ?_
  · intro hNone m1' hm1'
    have hF : rdnOkSpec aBs bBs = false := by
      rw [hOkEq, parseRdnAtvsAux_unfold_parseOneAtv hA0, hNone]; cases bAllOk <;> rfl
    exact wpRoInd_jnz_ne0_0 (hFailTA m1' (by fperm hm1') hF)
  · intro atvA restA cOidA cValA mA1 hPA hOidAL hValAL hFbOidA hFbValA hmA1 hdomA1
    refine wpRoInd_jnz_ne0_1 ?_
    obtain ⟨_, _, hlenRestA, hOidALe, hValALe⟩ := parseOneAtv_der30 hPA
    let cIA' : CBS := { data := cIA.data + BitVec.ofNat 64 (remA.length - restA.length),
                        len := BitVec.ofNat 64 restA.length }
    obtain ⟨hRestALen, hRestADNe, hRestAWrap, hFbRestA⟩ :=
      parseOneAtv_next_cbs hPA hcIALen (hcIAdNe hA0) hcIAWrap hdomA1
        (frameBytesReadable_ro_inter hFbAL hInterTA)
    have hNullA1 : webPkiNullReserved ro mA1 := nullReserved_of_same_dom hdomA1 hNTA'
    obtain ⟨remNa', hCntRestA', hRemNaEq⟩ := countTlv30_step_of_parseOneAtv hA0 hPA hCntA
    have hFbBA1 : WebPkiFrameBytesReadable ro mA1 (Eq mBase) cb.data bBs :=
      frameBytesReadable_ro_inter (frameBytesReadable_ro_inter hFbBL hInterTA)
        (mem_inter_ro_of_same_dom hdomA1)
    have hmA1B : (Eq (cb.At bPtr) ⋆ (Rb ⋆ Eq (cA'.At pCa) ⋆ Eq (cB'.At pCb) ⋆ region pTmp 16 ⋆
        Eq (cIA'.At pIA) ⋆ Eq (cOidA.At pOidA) ⋆ cell8 pTagA atvA.vtag.toBitVec ⋆
        Eq (cValA.At pValA))) mA1 := by
      have h := sep_subst_eq_l (by fperm hmA1 : (Eq mBase ⋆ _) mA1) hmBaseB; fperm h
    refine wpRoInd_sa_cbs_copy hmA1B fun pIB mIB hmIB hDIB hNIB dIB hdIB => ?_
    obtain ⟨hNIB', hpIBNe⟩ := hNIB hNullA1
    have hmA1Reg : (Eq (cIA'.At pIA) ⋆ Eq mBase ⋆ region pOidA 16 ⋆ region pValA 16 ⋆
        region pTagA 1) mA1 := by
      have r := cbs_cell_cbs_to_reg (p1 := pOidA) (p2 := pTagA) (p3 := pValA) (by fperm hmA1)
      fperm r
    have hFailIB : ∀ (mOut : Mem 64), (region pIB 16 ⋆ Eq mA1) mOut →
        rdnOkSpec aBs bBs = false → dIB (1000#32, usedV, 0#32, ()) mOut := fun mOut hmO hF => by
      refine hdIB (1000#32, usedV, 0#32, ()) mOut (Eq mA1) (by fperm hmO) fun m1' h1' => ?_
      subst h1'
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      exact ⟨fun ht => absurd ht (by decide), fun _ =>
        hFailTA mA1 (by have r := cbs_At_to_region (p := pIA) (by fperm hmA1Reg); fperm r) hF⟩
    refine wpRoInd_join_group
      (fun xs mE =>
        (region pIB 16 ⋆ Eq mA1) mE ∧
        (xs.2.2.1 = 0#32 → rdnOkSpec aBs bBs = false) ∧
        (xs.2.2.1 ≠ 0#32 →
          (bAllOk = true → (remAtvsFrom rbPfx xs.1 0).length = remNa') ∧
          (bAllOk = false → (remAtvsFrom rbPfx xs.1 0).length < remNa') ∧
          rdnOkSpec aBs bBs =
            if bAllOk then
              match parseRdnAtvsAux restA.length restA with
              | some ra => rdnListBijects ra (remAtvsFrom rbPfx xs.1 0)
              | none => false
            else false)) ?_ ?_
    · rintro _ ⟨u', idx', mch, ⟨⟩⟩ mE ⟨hmE, hM0, hM1⟩
      dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      by_cases hm0 : mch = 0#32
      · subst hm0
        exact ⟨fun _ => hFailIB mE hmE (hM0 rfl),
          fun hf => absurd ((show (0#32 == 0#32) = true from rfl).symm.trans hf) (by decide)⟩
      · have hNe0 : (mch == 0#32) = false := beq_eq_false_iff_ne.mpr hm0
        obtain ⟨hLT', hLF', hOk'⟩ := hM1 hm0
        refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
        refine hdIB (0#32, u', 0#32, ()) mE (Eq mA1) (by fperm hmE) fun m1' h1' => ?_
        subst h1'
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
          CmpOp.evalBits, i32]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        refine wpRoInd_unwind_3level_3 hdTagA hdValA hdOidA 0#32 u' 0#32
          (Eq (cIA'.At pIA) ⋆ Eq mBase) mA1 (by fperm hmA1Reg) fun m4' h4' =>
          ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hmA1AB : ((Eq (cIA'.At pIA) ⋆ Eq mBase) ⋆
            (region pOidA 16 ⋆ region pValA 16 ⋆ region pTagA 1)) mA1 := by fperm hmA1Reg
        have hSub4 : ∀ a, a ∈ m4' → a ∈ mA1 := by
          refine sep_eq_sub_dom ?_ h4' hmA1AB
          exact same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
            (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)
        exact ihOut restA.length (u', ()) m4' (by omega)
          ⟨cIA', restA, remNa', rfl, hRestALen, hCntRestA', hRestADNe, hRestAWrap, h4',
            frameBytesReadable_ro_inter hFbRestA (mem_inter_ro_of_sub hSub4),
            frameBytesReadable_ro_inter hFbBA1 (mem_inter_ro_of_sub hSub4),
            nullReserved_of_sep_eq hNullBase (by fperm h4' : (Eq mBase ⋆ _) m4'),
            hLT', hLF', hOk'⟩
    · intro JAfter hJAfter
      have hFbBA1_A1 : WebPkiFrameBytesReadable ro mA1 (Eq mA1) cb.data bBs :=
        frameBytesReadable_weaken_R hFbBA1
          (fun _ hmr => hmr ▸ ⟨Eq (cIA'.At pIA) ⋆ Eq (cOidA.At pOidA) ⋆
            cell8 pTagA atvA.vtag.toBitVec ⋆ Eq (cValA.At pValA), by fperm hmA1⟩)
      let InnerInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun lenB xs mI =>
        ∃ (cIB : CBS) (remB : List UInt8) (pfx restPfx : List NameAtv),
          remB.length = lenB ∧ remB.length = cIB.len.toNat ∧
          xs.1 = BitVec.ofNat 64 pfx.length ∧ rbPfx = pfx ++ restPfx ∧
          parseRdnPrefixAux remB.length remB = (restPfx, bAllOk) ∧
          (∀ x ∈ remAtvsFrom pfx usedV 0, atvMatchesCanon atvA x = false) ∧
          (remB ≠ [] → cIB.data ≠ 0#64) ∧ cIB.data.toNat + remB.length < 2 ^ 64 ∧
          (Eq (cIB.At pIB) ⋆ Eq mA1) mI ∧
          WebPkiFrameBytesReadable ro mI (Eq mA1) cIB.data remB ∧
          (mA1.inter ro.mem = ∅ → mI.inter ro.mem = ∅) ∧ webPkiNullReserved ro mI
      refine wpRoInd_loop_group InnerInv ?_ fun JIn hJIn =>
        hJIn bBs.length (0#64, ()) mIB ⟨cb, bBs, [], rbPfx, rfl, hbLen, rfl, rfl, rfl,
          fun _ hx => by simp [remAtvsFrom] at hx, hbDataNe, hbWrap, hmIB,
          frameBytesReadable_ro_inter hFbBA1_A1 hDIB, hDIB, hNIB'⟩
      intro JIn lenB ⟨idxV, ⟨⟩⟩ mI ihIn ⟨cIB, remB, pfx, restPfx, hLenB, hcIBLen, hIdxEq, hRbEq,
        hPfxRem, hNoMatch, hcIBdNe, hcIBWrap, hmI, hFbBI, hInterI, hNullI⟩
      dsimp only at hIdxEq
      dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨cIB.len, load_cbs_len_ro (p := pIB) (by fperm hmI), ?_⟩
      by_cases hB0 : remB = []
      · subst hB0
        have hc0 : cIB.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcIBLen.symm)
        rw [hc0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        refine hJAfter (usedV, idxV, 0#32, ()) mI ⟨cbs_At_to_region (p := pIB) hmI, fun _ => ?_,
          fun h => absurd rfl h⟩
        have hRestNil : restPfx = [] := by
          have := congrArg Prod.fst hPfxRem; simpa [parseRdnPrefixAux] using this.symm
        subst hRestNil
        have hEraseNone : eraseFirstMatchingAtv atvA (remAtvsFrom rbPfx usedV 0) = none := by
          rw [show rbPfx = pfx by simpa using hRbEq]
          simpa [eraseFirstMatchingAtv] using
            eraseFirstMatchingAtv_append_no_match atvA (l2 := []) hNoMatch
        exact rdnOkSpec_step_erase_none hA0 hPA hEraseNone hOkEq
      have hBPos : 0 < remB.length := by
        cases remB with | nil => exact absurd rfl hB0 | cons _ _ => simp
      have hBGt0 : (0#64 : BitVec 64).ult cIB.len = true := by
        simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
      refine ⟨fun _ => ?_, fun hf => absurd (hBGt0.symm.trans hf) (by decide)⟩
      refine wpRoInd_sa_cbs_zero hmI fun pOidB _ hmOB hDOB hNOB dOidB hdOidB => ?_
      obtain ⟨hNOB', hpOidBNe⟩ := hNOB hNullI
      refine wpRoInd_sa_cbs_zero hmOB fun pValB _ hmVB hDVB hNVB dValB hdValB => ?_
      obtain ⟨hNVB', hpValBNe⟩ := hNVB hNOB'
      refine wpRoInd_sa_cell8_zero_local hmVB fun pTagB mTB hmTB hDTB hNTB dTagB hdTagB => ?_
      obtain ⟨hNTB', hpTagBNe⟩ := hNTB hNVB'
      have hInterTB : mI.inter ro.mem = ∅ → mTB.inter ro.mem = ∅ := fun hd => hDTB (hDVB (hDOB hd))
      refine wpRoInd_call_parse_atv_eq hAtv hNTB' hpIBNe hpOidBNe hpValBNe hcIBLen (hcIBdNe hB0)
        hcIBWrap (by fperm hmTB) (frameBytesReadable_ro_inter hFbBI hInterTB) ?_ ?_
      · intro hNoneB m1' hm1'
        have hbF : bAllOk = false := by
          rw [parseRdnPrefixAux_unfold_ne_nil hB0, hNoneB] at hPfxRem
          exact (congrArg Prod.snd hPfxRem).symm
        exact wpRoInd_jnz_ne0_0 (wpRoInd_unwind_3level_5 hdTagB hdValB hdOidB 1000#32 usedV idxV
          0#32 0#32 (region pIB 16 ⋆ Eq mA1) m1' (by fperm hm1') fun m3' h3' =>
          ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
           fun _ _ => hFailIB m3' h3' (by rw [hOkEq, hbF]; rfl)⟩)
      · intro atvB restB cOidB cValB mB2 hPB hOidBL hValBL hFbOidB hFbValB hmB2 hdomB2
        refine wpRoInd_jnz_ne0_1 ?_
        obtain ⟨_, _, hlenRestB, hOidBLe, hValBLe⟩ := parseOneAtv_der30 hPB
        let cIB' : CBS := { data := cIB.data + BitVec.ofNat 64 (remB.length - restB.length),
                            len := BitVec.ofNat 64 restB.length }
        obtain ⟨hRestBLen, hRestBDNe, hRestBWrap, hFbRestB⟩ :=
          parseOneAtv_next_cbs hPB hcIBLen (hcIBdNe hB0) hcIBWrap hdomB2
            (frameBytesReadable_ro_inter hFbBI hInterTB)
        have hNullB2 : webPkiNullReserved ro mB2 := nullReserved_of_same_dom hdomB2 hNTB'
        have hRestPfxCons : ∃ restPfx', restPfx = atvB :: restPfx' ∧
            parseRdnPrefixAux restB.length restB = (restPfx', bAllOk) := by
          rw [parseRdnPrefixAux_unfold_ne_nil hB0, hPB] at hPfxRem
          simp only [Prod.mk.injEq] at hPfxRem
          exact ⟨_, hPfxRem.1.symm, Prod.ext rfl hPfxRem.2⟩
        obtain ⟨restPfx', hRestPfxEq, hPfxRestB⟩ := hRestPfxCons
        have hRbLenLe : pfx.length + (atvB :: restPfx').length ≤ 64 := by
          have := congrArg List.length hRbEq; rw [hRestPfxEq, List.length_append] at this
          dsimp only [rbPfx] at this; omega
        have hIdxLt64 : pfx.length < 64 := by simp at hRbLenLe; omega
        have hShlEq : (1#64 : BitVec 64) <<< (idxV.toNat % 64) = 1#64 <<< pfx.length := by
          rw [hIdxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pfx.length < 2 ^ 64),
            Nat.mod_eq_of_lt hIdxLt64]
        have hmB2Reg : (Eq (cIB'.At pIB) ⋆ Eq mA1 ⋆ region pOidB 16 ⋆ region pValB 16 ⋆
            region pTagB 1) mB2 := by
          have r := cbs_cell_cbs_to_reg (p1 := pOidB) (p2 := pTagB) (p3 := pValB) (by fperm hmB2)
          fperm r
        have hInterA1B2 : mA1.inter ro.mem = ∅ → mB2.inter ro.mem = ∅ := fun hd =>
          mem_inter_ro_of_same_dom hdomB2 (hInterTB (hInterI hd))
        refine wpRoInd_join_group
          (fun () mN => mN = mB2 ∧ (usedV.getLsbD pfx.length = true ∨
            atvMatchesCanon atvA atvB = false)) ?_ ?_
        · rintro _ ⟨⟩ mN ⟨rfl, hSkip⟩
          dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
          refine wpRoInd_unwind_3level_5 hdTagB hdValB hdOidB 0#32 usedV (idxV + 1#64) 0#32 0#32
            (Eq (cIB'.At pIB) ⋆ Eq mA1) mN (by fperm hmB2Reg) fun m3' h3' =>
            ⟨fun _ => ?_, fun h => absurd h (by decide), fun h _ => absurd rfl h⟩
          have hmB2AB : ((Eq (cIB'.At pIB) ⋆ Eq mA1) ⋆
              (region pOidB 16 ⋆ region pValB 16 ⋆ region pTagB 1)) mN := by fperm hmB2Reg
          have hSub3 : ∀ a, a ∈ m3' → a ∈ mN := by
            refine sep_eq_sub_dom ?_ h3' hmB2AB
            exact same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
              (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)
          exact ihIn restB.length (idxV + 1#64, ()) m3' (by omega)
            ⟨cIB', restB, pfx ++ [atvB], restPfx', rfl, hRestBLen,
              by rw [hIdxEq, bv64_add_one_eq pfx.length (by omega)]; simp,
              by rw [hRbEq, hRestPfxEq, List.append_assoc]; rfl, hPfxRestB,
              remAtvsFrom_no_match_step hNoMatch hSkip, hRestBDNe, hRestBWrap, h3',
              frameBytesReadable_ro_inter hFbRestB (mem_inter_ro_of_sub hSub3),
              fun hd => mem_inter_ro_of_sub hSub3 (hInterA1B2 hd),
              nullReserved_of_sep_eq hNullA1 (by fperm h3' : (Eq mA1 ⋆ _) m3')⟩
        · intro JNo hJNo
          have hBitZero : ((usedV &&& (1#64 <<< (idxV.toNat % 64))) == 0#64) =
              !usedV.getLsbD pfx.length := by
            rw [hShlEq]; exact bv64_and_shl1_eq_zero_iff usedV hIdxLt64
          cases hUsedBit : usedV.getLsbD pfx.length with
          | true =>
            have hF : ((usedV &&& (1#64 <<< (idxV.toNat % 64))) == 0#64) = false := by
              rw [hBitZero, hUsedBit]; rfl
            exact ⟨fun ht => absurd (hF.symm.trans ht) (by decide),
              fun _ => hJNo () mB2 ⟨rfl, Or.inl hUsedBit⟩⟩
          | false =>
            have hT : ((usedV &&& (1#64 <<< (idxV.toNat % 64))) == 0#64) = true := by
              rw [hBitZero, hUsedBit]; rfl
            refine ⟨fun _ => ?_, fun hf => absurd (hT.symm.trans hf) (by decide)⟩
            have hmB2A1 := sep_subst_eq_l (by fperm hmB2 : (Eq mA1 ⋆ _) mB2) hmA1
            refine ⟨cOidA.len, load_cbs_len_ro (p := pOidA) (by fperm hmB2A1),
              cOidB.len, load_cbs_len_ro (p := pOidB) (by fperm hmB2), ?_⟩
            have hOidALNat : atvA.oid.length = cOidA.len.toNat := by
              rw [hOidAL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hOidBLNat : atvB.oid.length = cOidB.len.toNat := by
              rw [hOidBL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            by_cases hOidLenEq : cOidA.len = cOidB.len
            · have hEqT : (cOidA.len == cOidB.len) = true := by rw [hOidLenEq]; simp
              refine ⟨fun _ => ?_, fun hf => absurd (hEqT.symm.trans hf) (by decide)⟩
              refine ⟨cOidA.data, load_cbs_data_ro (p := pOidA) (by fperm hmB2A1),
                cOidB.data, load_cbs_data_ro (p := pOidB) (by fperm hmB2),
                cOidA.len, load_cbs_len_ro (p := pOidA) (by fperm hmB2A1), ?_⟩
              have hBrOidA : BytesReadable ro mB2 cOidA.data atvA.oid :=
                bytesReadable_of_frame (by fperm hmB2A1 : (_ ⋆ Eq mBase) mB2)
                  (frameBytesReadable_ro_inter hFbOidA hInterA1B2)
              have hBrOidB : BytesReadable ro mB2 cOidB.data atvB.oid :=
                bytesReadable_of_frame (by fperm hmB2 : (_ ⋆ Eq mA1) mB2) hFbOidB
              refine wpRoInd_call_ct_memeq hMemeq hOidALNat (by rw [hOidBLNat, ← hOidLenEq]; rfl)
                hBrOidA hBrOidB ?_
              by_cases hOidEq : atvA.oid = atvB.oid
              · rw [ite_eq_left hOidEq]
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                refine ⟨atvA.vtag.toBitVec, load_cell8_ro (p := pTagA) (by fperm hmB2A1),
                  atvB.vtag.toBitVec, load_cell8_ro (p := pTagB) (by fperm hmB2), ?_⟩
                have hValALNat : atvA.val.length = cValA.len.toNat := by
                  rw [hValAL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hValBLNat : atvB.val.length = cValB.len.toNat := by
                  rw [hValBL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                refine wpRoInd_call_has hValEq
                  (fun r m' => r.1 = (if atvValMatchesCanon atvA.val atvA.vtag atvB.val atvB.vtag
                    then 1#32 else 0#32) ∧ m' = mB2) ?_ ?_
                · dsimp only [asymAtvValEqCanonSpec, vals, Arg.val]
                  let RaV := Eq (cIA'.At pIA) ⋆ Eq (cOidA.At pOidA) ⋆
                    cell8 pTagA atvA.vtag.toBitVec ⋆ Eq (cIB'.At pIB) ⋆ Eq (cOidB.At pOidB) ⋆
                    cell8 pTagB atvB.vtag.toBitVec ⋆ Eq (cValB.At pValB) ⋆ Eq mBase
                  let RbV := Eq (cIB'.At pIB) ⋆ Eq (cOidB.At pOidB) ⋆
                    cell8 pTagB atvB.vtag.toBitVec ⋆ Eq mA1
                  refine ⟨hNullB2, cValA, cValB, RaV, RbV, atvA.val, atvB.val, by fperm hmB2A1,
                    by fperm hmB2, hValALNat, hValBLNat,
                    frameBytesReadable_weaken_R (frameBytesReadable_ro_inter hFbValA hInterA1B2)
                      (fun _ hmr => ⟨Eq (cIA'.At pIA) ⋆ Eq (cOidA.At pOidA) ⋆
                        cell8 pTagA atvA.vtag.toBitVec ⋆ Eq (cIB'.At pIB) ⋆ Eq (cOidB.At pOidB) ⋆
                        cell8 pTagB atvB.vtag.toBitVec ⋆ Eq (cValB.At pValB), by fperm hmr⟩),
                    frameBytesReadable_weaken_R hFbValB
                      (fun _ hmr => ⟨Eq (cIB'.At pIB) ⋆ Eq (cOidB.At pOidB) ⋆
                        cell8 pTagB atvB.vtag.toBitVec, by fperm hmr⟩), rfl, rfl⟩
                · rintro ⟨rv, ⟨⟩⟩ m' ⟨hrv, hm'⟩; subst hrv; subst m'
                  cases hValM : atvValMatchesCanon atvA.val atvA.vtag atvB.val atvB.vtag with
                  | false =>
                    refine ⟨fun ht => absurd ht (by decide), fun _ =>
                      hJNo () mB2 ⟨rfl, Or.inr (by
                        rw [atvMatchesCanon_eq_oid_and_val, hValM]; simp)⟩⟩
                  | true =>
                    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                    have hMatchT : atvMatchesCanon atvA atvB = true := by
                      rw [atvMatchesCanon_eq_oid_and_val, hOidEq, hValM]; simp
                    obtain ⟨hEraseEq, hLenDec⟩ := remAtvsFrom_match_step hRbLenLe hNoMatch
                      hUsedBit hMatchT
                    rw [← hRestPfxEq, ← hRbEq] at hEraseEq hLenDec
                    refine wpRoInd_unwind_3level_5 hdTagB hdValB hdOidB 1#32
                      (usedV ||| (1#64 <<< (idxV.toNat % 64))) idxV 1#32 0#32
                      (region pIB 16 ⋆ Eq mA1) mB2
                      (by have r := cbs_At_to_region (p := pIB) (by fperm hmB2Reg); fperm r)
                      fun m3' h3' => ⟨fun h => absurd h (by decide), fun _ => ?_,
                        fun _ h => absurd rfl h⟩
                    refine hJAfter (usedV ||| (1#64 <<< (idxV.toNat % 64)), idxV, 1#32, ()) m3'
                      ⟨h3', fun h => absurd h (by dsimp only; decide), fun _ => ?_⟩
                    dsimp only; rw [hShlEq]
                    exact ⟨fun ht => by have := hLenT ht; omega,
                      fun hf => by have := hLenF hf; omega,
                      rdnOkSpec_step_erase_some hA0 hPA hEraseEq hOkEq⟩
              · rw [ite_eq_right hOidEq]
                exact ⟨fun ht => absurd ht (by decide), fun _ =>
                  hJNo () mB2 ⟨rfl, Or.inr (by
                    rw [atvMatchesCanon_eq_oid_and_val, beq_eq_false_iff_ne.mpr hOidEq]; rfl)⟩⟩
            · have hEqF : (cOidA.len == cOidB.len) = false := beq_eq_false_iff_ne.mpr hOidLenEq
              have hOidNe : atvA.oid ≠ atvB.oid := fun heq => hOidLenEq (BitVec.eq_of_toNat_eq (by
                rw [← hOidALNat, ← hOidBLNat, heq]))
              exact ⟨fun ht => absurd (hEqF.symm.trans ht) (by decide), fun _ =>
                hJNo () mB2 ⟨rfl, Or.inr (by
                  rw [atvMatchesCanon_eq_oid_and_val, beq_eq_false_iff_ne.mpr hOidNe]; rfl)⟩⟩

#assert_std3 asym_rdn_eq_canon_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
