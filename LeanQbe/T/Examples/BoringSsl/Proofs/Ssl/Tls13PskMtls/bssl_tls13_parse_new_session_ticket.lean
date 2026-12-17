/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.pm_has_prior_ext
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.pm_validate_nst_exts
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_parse_new_session_ticket`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-! ## 1. Pure Extension Validation Bridge (`validateNstExtsPure` ↔ RFC `validateNstExtensions`) -/

private theorem decodeExtensionsAux_fuel_irrel :
    ∀ n bs f1 f2, bs.length = n → n ≤ f1 → n ≤ f2 →
      decodeExtensionsAux bs f1 = decodeExtensionsAux bs f2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs f1 f2 hn hf1 hf2
    cases bs with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons b0 rest0 =>
      rcases f1 with _ | f1'; · simp at hn; omega
      rcases f2 with _ | f2'; · simp at hn; omega
      cases rest0 with
      | nil => rfl
      | cons b1 rest1 =>
        cases rest1 with
        | nil => rfl
        | cons l0 rest2 =>
          cases rest2 with
          | nil => rfl
          | cons l1 rest3 =>
            dsimp only [decodeExtensionsAux]
            split
            · have hrec := ih (rest3.drop (l0.toNat * 256 + l1.toNat)).length
                (by simp at hn ⊢; omega) _ f1' f2' rfl
                (by simp at hn ⊢; omega) (by simp at hn ⊢; omega)
              rw [hrec]
            · rfl

private theorem validateNstExtsPureAux_cases :
    ∀ fuel bs pos,
      validateNstExtsPureAux fuel bs pos = 1 ∨
      validateNstExtsPureAux fuel bs pos = -47 ∨
      validateNstExtsPureAux fuel bs pos = -50
  | 0, bs, pos => by
    unfold validateNstExtsPureAux; split <;> simp
  | fuel + 1, bs, pos => by
    unfold validateNstExtsPureAux
    split; · exact Or.inl rfl
    split; · exact Or.inr (Or.inr rfl)
    dsimp only
    split; · exact Or.inr (Or.inr rfl)
    split; · exact Or.inr (Or.inl rfl)
    split
    · split; · exact Or.inr (Or.inr rfl)
      exact validateNstExtsPureAux_cases fuel bs _
    · split
      · split; · exact Or.inr (Or.inr rfl)
        split; · exact Or.inr (Or.inr rfl)
        split; · exact Or.inr (Or.inl rfl)
        exact validateNstExtsPureAux_cases fuel bs _
      · exact validateNstExtsPureAux_cases fuel bs _

private theorem hasPriorExtAux_shift (bs : List UInt8) (curOff target : Nat) :
    ∀ fuel p k, p ≤ curOff →
      hasPriorExtAux fuel bs (p + k) (curOff + k) target =
      hasPriorExtAux fuel (bs.drop k) p curOff target
  | 0, p, k, _ => by
    dsimp only [hasPriorExtAux]
    by_cases h : p < curOff <;> simp [h, show p + k < curOff + k ↔ p < curOff by omega]
  | fuel + 1, p, k, hle => by
    unfold hasPriorExtAux
    by_cases hge : p ≥ curOff
    · rw [ite_eq_left (by omega : p + k ≥ curOff + k), ite_eq_left hge]
    · rw [ite_eq_right (by omega : ¬ p + k ≥ curOff + k), ite_eq_right hge]
      by_cases h4 : p + 4 > curOff
      · rw [ite_eq_left (by omega : p + k + 4 > curOff + k), ite_eq_left h4]
      · rw [ite_eq_right (by omega : ¬ p + k + 4 > curOff + k), ite_eq_right h4]
        have hget : ∀ j, (bs.drop k).getD j 0 = bs.getD (k + j) 0 := fun j => by
          simp only [List.getD, List.getElem?_drop]
        have het : cwReadU16Nat (bs.drop k) p = cwReadU16Nat bs (p + k) := by
          dsimp only [cwReadU16Nat]; rw [hget p, hget (p + 1), Nat.add_comm k p,
            show k + (p + 1) = p + k + 1 by omega]
        have hel : cwReadU16Nat (bs.drop k) (p + 2) = cwReadU16Nat bs (p + k + 2) := by
          dsimp only [cwReadU16Nat]; rw [hget (p + 2), hget (p + 3),
            show k + (p + 2) = p + k + 2 by omega, show k + (p + 3) = p + k + 2 + 1 by omega]
        rw [← het, ← hel]; dsimp only
        split
        · rfl
        · by_cases hnext : p + 4 + cwReadU16Nat (bs.drop k) (p + 2) ≤ curOff
          · rw [show p + k + 4 + cwReadU16Nat (bs.drop k) (p + 2) =
              (p + 4 + cwReadU16Nat (bs.drop k) (p + 2)) + k by omega]
            exact hasPriorExtAux_shift bs curOff target fuel _ k hnext
          · cases fuel with
            | zero =>
              dsimp only [hasPriorExtAux]
              rw [decide_eq_false (by omega), decide_eq_false (by omega)]
            | succ f' =>
              unfold hasPriorExtAux
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]

public theorem hasPriorExtPure_of_prevExts (bs : List UInt8) (prevExts : List Extension)
    (pos target : Nat)
    (hprev : bs.take pos = encodeExtensions prevExts)
    (hpos : pos ≤ bs.length)
    (hbound : ∀ e ∈ prevExts, e.extension_data.length < 65536) :
    hasPriorExtPure bs pos target = prevExts.any (fun e => e.extension_type.toNat == target) := by
  induction prevExts generalizing bs pos with
  | nil =>
    have h0 : pos = 0 := by
      have := congrArg List.length hprev
      rw [List.length_take_of_le hpos] at this; simpa [encodeExtensions] using this
    subst h0; rfl
  | cons e rest ih =>
    have heL : e.extension_data.length < 65536 := hbound e (by simp)
    have hrestB : ∀ e' ∈ rest, e'.extension_data.length < 65536 :=
      fun e' hm => hbound e' (by simp [hm])
    have henc : encodeExtensions (e :: rest) =
        encodeU16BE e.extension_type.toNat ++ encodeU16BE e.extension_data.length ++
        e.extension_data ++ encodeExtensions rest := by
      simp [encodeExtensions, Extension.encode, vecU16, List.append_assoc]
    have hlenPos : pos = 4 + e.extension_data.length + (encodeExtensions rest).length := by
      have := congrArg List.length hprev
      rw [List.length_take_of_le hpos, henc] at this
      simp only [List.length_append, encodeU16BE, List.length_cons, List.length_nil] at this
      omega
    have hposGe4 : 4 ≤ pos := by omega
    have hfuel : pos = (pos - 1) + 1 := by omega
    unfold hasPriorExtPure
    rw [hfuel]; unfold hasPriorExtAux
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hget : ∀ j, j < pos → bs.getD j 0 = (bs.take pos).getD j 0 := fun j hj => by
      simp only [List.getD, List.getElem?_take, ite_eq_left hj]
    have hdu16 : ∀ (n : Nat), n < 65536 →
        (UInt8.ofNat ((n / 256) % 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
      intro n hn; simp only [UInt8.toNat_ofNat', Nat.mod_mod]; omega
    have het : cwReadU16Nat bs 0 = e.extension_type.toNat := by
      dsimp only [cwReadU16Nat]
      rw [hget 0 (by omega), hget 1 (by omega), hprev, henc]
      dsimp only [encodeU16BE]; simp only [List.cons_append, List.nil_append, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact hdu16 e.extension_type.toNat (UInt16.toNat_lt e.extension_type)
    have hel : cwReadU16Nat bs 2 = e.extension_data.length := by
      dsimp only [cwReadU16Nat]
      rw [hget 2 (by omega), hget 3 (by omega), hprev, henc]
      dsimp only [encodeU16BE]; simp only [List.cons_append, List.nil_append, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact hdu16 e.extension_data.length heL
    rw [het, hel]
    simp only [List.any_cons]
    by_cases hmt : (e.extension_type.toNat == target) = true
    · rw [hmt]; rfl
    · have hmtF : (e.extension_type.toNat == target) = false := Bool.eq_false_iff.mpr hmt
      rw [hmtF]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      let k := 4 + e.extension_data.length
      let pos' := (encodeExtensions rest).length
      have hposEq : pos = pos' + k := by omega
      have htkDrop : (bs.drop k).take pos' = encodeExtensions rest := by
        rw [List.take_drop, show k + pos' = pos by omega, hprev, henc]
        have hkl : (encodeU16BE e.extension_type.toNat ++ encodeU16BE e.extension_data.length ++
            e.extension_data).length = k := by
          simp [encodeU16BE, k]; omega
        rw [← hkl, List.drop_left]
      rw [show (0 + 4 + e.extension_data.length) = 0 + k by omega, hposEq,
        show pos' + k - 1 + 1 = pos' + k by omega,
        hasPriorExtAux_shift bs pos' target (pos' + k - 1) 0 k (Nat.zero_le _),
        hasPriorExtAux_fuel_irrel (bs.drop k) pos' target pos' 0 (pos' + k - 1) pos'
          (by omega) (by omega) (Nat.le_refl _)]
      exact ih (bs.drop k) pos' htkDrop (by rw [List.length_drop]; omega) hrestB

private theorem extTypesNodup_append_singleton (prev : List Extension) (e : Extension) :
    extTypesNodup (prev ++ [e]) =
      (extTypesNodup prev && !(prev.any fun e' => e'.extension_type == e.extension_type)) := by
  induction prev with
  | nil => simp [extTypesNodup]
  | cons a rest ih =>
    simp only [List.cons_append, extTypesNodup, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, ih]
    have hcomm :
        (e.extension_type == a.extension_type) = (a.extension_type == e.extension_type) := by
      by_cases h : e.extension_type = a.extension_type
      · simp [h]
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rw [hcomm]
    cases rest.any (fun e' => e'.extension_type == a.extension_type) <;>
    cases (a.extension_type == e.extension_type) <;>
    cases extTypesNodup rest <;>
    cases rest.any (fun e' => e'.extension_type == e.extension_type) <;> decide

private theorem validateNstExtsPure_bridge_aux :
    ∀ n bs pos prevExts,
      bs.length - pos = n → pos ≤ bs.length →
      bs.take pos = encodeExtensions prevExts →
      (∀ e ∈ prevExts, e.extension_data.length < 65536) →
      extTypesNodup prevExts = true →
      prevExts.findSome? validateNstExtension = none →
      match decodeExtensions (bs.drop pos) with
      | none => validateNstExtsPureAux n bs pos ≠ 1
      | some tail =>
        (validateNstExtsPureAux n bs pos = 1 ↔
          validateNstExtensions (prevExts ++ tail) = none) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs pos prevExts hn hpos hprev hbound hnodup hprevOk
    by_cases hdone : pos = bs.length
    · subst hdone; have hn0 : n = 0 := by omega
      subst hn0
      have hdrop : bs.drop bs.length = [] := List.drop_eq_nil_iff.mpr (Nat.le_refl _)
      have hdec : decodeExtensions (bs.drop bs.length) = some [] := by rw [hdrop]; rfl
      rw [hdec]; dsimp only [validateNstExtsPureAux]
      simp only [le_refl, ↓reduceIte, List.append_nil, validateNstExtensions, hnodup,
        Bool.not_true, Bool.false_eq_true, hprevOk]
    · have hlt : pos < bs.length := by omega
      have hfuel : n = (n - 1) + 1 := by omega
      rw [hfuel]; unfold validateNstExtsPureAux
      rw [ite_eq_right (by omega : ¬ pos ≥ bs.length)]
      by_cases h4 : pos + 4 > bs.length
      · rw [ite_eq_left h4]
        have hdropL : (bs.drop pos).length < 4 := by rw [List.length_drop]; omega
        have hdecNone : decodeExtensions (bs.drop pos) = none := by
          unfold decodeExtensions
          have hposD : 0 < (bs.drop pos).length := by rw [List.length_drop]; omega
          cases hdl : bs.drop pos with
          | nil => rw [hdl] at hposD; simp at hposD
          | cons b0 r0 =>
            rw [hdl] at hdropL; simp only [List.length_cons] at hdropL ⊢
            cases r0 with
            | nil => rfl
            | cons b1 r1 =>
              cases r1 with
              | nil => rfl
              | cons l0 r2 =>
                cases r2 with
                | nil => rfl
                | cons l1 r3 => simp at hdropL; omega
        rw [hdecNone]; intro h; cases h
      · rw [ite_eq_right h4]
        let et := cwReadU16Nat bs pos
        let el := cwReadU16Nat bs (pos + 2)
        have hdropCons : bs.drop pos = bs.getD pos 0 :: bs.getD (pos + 1) 0 ::
            bs.getD (pos + 2) 0 :: bs.getD (pos + 3) 0 :: bs.drop (pos + 4) := by
          have h0 : pos < bs.length := by omega
          have h1 : pos + 1 < bs.length := by omega
          have h2 : pos + 2 < bs.length := by omega
          have h3 : pos + 3 < bs.length := by omega
          simp only [List.getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
            List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]
          rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
            List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3]
        have hdecUnfold : decodeExtensions (bs.drop pos) =
            if el ≤ (bs.drop (pos + 4)).length then
              match decodeExtensions (bs.drop (pos + 4 + el)) with
              | some tail =>
                some ({ extension_type := UInt16.ofNat et
                        extension_data := (bs.drop (pos + 4)).take el } :: tail)
              | none => none
            else none := by
          unfold decodeExtensions
          rw [hdropCons]
          rw [show (bs.getD pos 0 :: bs.getD (pos + 1) 0 :: bs.getD (pos + 2) 0 ::
              bs.getD (pos + 3) 0 :: bs.drop (pos + 4)).length =
              ((bs.drop (pos + 4)).length + 3) + 1 by simp]
          rw [decodeExtensionsAux]
          have hle1 : (bs.drop (pos + 4)).drop el = bs.drop (pos + 4 + el) := by
            rw [List.drop_drop]
          by_cases hel : el ≤ (bs.drop (pos + 4)).length
          · have hel' : (bs.getD (pos + 2) 0).toNat * 256 + (bs.getD (pos + 3) 0).toNat ≤
                (bs.drop (pos + 4)).length := hel
            dsimp only
            rw [ite_eq_left hel', ite_eq_left hel]
            have hfr := decodeExtensionsAux_fuel_irrel (bs.drop (pos + 4 + el)).length
              (bs.drop (pos + 4 + el)) ((bs.drop (pos + 4)).length + 3)
              (bs.drop (pos + 4 + el)).length rfl
              (by simp only [List.length_drop]; omega) (Nat.le_refl _)
            have hle1' : (bs.drop (pos + 4)).drop
                ((bs.getD (pos + 2) 0).toNat * 256 + (bs.getD (pos + 3) 0).toNat) =
                bs.drop (pos + 4 + el) := hle1
            rw [hle1', hfr]; rfl
          · have hel' : ¬ ((bs.getD (pos + 2) 0).toNat * 256 + (bs.getD (pos + 3) 0).toNat ≤
                (bs.drop (pos + 4)).length) := hel
            dsimp only
            rw [ite_eq_right hel', ite_eq_right hel]
        by_cases hoob : pos + 4 + el > bs.length
        · rw [ite_eq_left hoob, hdecUnfold, ite_eq_right (by rw [List.length_drop]; omega)]
          intro h; cases h
        · rw [ite_eq_right hoob]
          have helLe : el ≤ (bs.drop (pos + 4)).length := by rw [List.length_drop]; omega
          have hpriorEq := hasPriorExtPure_of_prevExts bs prevExts pos et hprev hpos hbound
          have hetLt : et < 65536 := by
            dsimp only [et, cwReadU16Nat]
            have ha := (bs.getD pos 0).toBitVec.isLt
            have hb := (bs.getD (pos + 1) 0).toBitVec.isLt
            dsimp only [UInt8.toNat] at ha hb ⊢; omega
          have helLt : el < 65536 := by
            dsimp only [el, cwReadU16Nat]
            have ha := (bs.getD (pos + 2) 0).toBitVec.isLt
            have hb := (bs.getD (pos + 3) 0).toBitVec.isLt
            dsimp only [UInt8.toNat] at ha hb ⊢; omega
          let curExt : Extension :=
            { extension_type := UInt16.ofNat et
              extension_data := (bs.drop (pos + 4)).take el }
          have hcurType : curExt.extension_type.toNat = et := by
            simp only [curExt, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hetLt]
          have hcurDataL : curExt.extension_data.length = el :=
            List.length_take_of_le helLe
          have hanyEq : (prevExts.any fun e => e.extension_type.toNat == et) =
              (prevExts.any fun e => e.extension_type == curExt.extension_type) := by
            congr 1; funext e
            by_cases h : e.extension_type = curExt.extension_type
            · simp [h, hcurType]
            · have hne : e.extension_type.toNat ≠ et := fun ht => h (by
                apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                change e.extension_type.toNat = curExt.extension_type.toNat
                rw [hcurType]; exact ht)
              rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]
          by_cases hdup : hasPriorExtPure bs pos et = true
          · rw [ite_eq_left hdup, hdecUnfold, ite_eq_left helLe]
            cases htail : decodeExtensions (bs.drop (pos + 4 + el)) with
            | none => intro h; cases h
            | some tail =>
              dsimp only
              constructor
              · intro h1; exact absurd h1 (by decide)
              · intro hval
                exfalso
                rw [hpriorEq, hanyEq] at hdup
                have hndF : extTypesNodup (prevExts ++ curExt :: tail) = false := by
                  have hsub : extTypesNodup (prevExts ++ [curExt]) = false := by
                    rw [extTypesNodup_append_singleton, hnodup, hdup]; rfl
                  -- `prevExts ++ curExt :: tail = (prevExts ++ [curExt]) ++ tail`
                  have hgen : ∀ l1 l2 : List Extension, extTypesNodup l1 = false →
                      extTypesNodup (l1 ++ l2) = false := by
                    intro l1 l2 hl1; induction l1 with
                    | nil => simp [extTypesNodup] at hl1
                    | cons a r ih' =>
                      simp only [List.cons_append, extTypesNodup, List.any_append] at hl1 ⊢
                      cases ha : r.any (fun e' => e'.extension_type == a.extension_type) <;>
                        simp [ha] at hl1 ⊢
                      intro _; exact ih' hl1
                  simpa [List.append_assoc] using hgen (prevExts ++ [curExt]) tail hsub
                dsimp only [validateNstExtensions] at hval
                rw [hndF] at hval; simp at hval
          · have hdupF : hasPriorExtPure bs pos et = false := Bool.eq_false_iff.mpr hdup
            rw [ite_eq_right hdup]
            rw [hpriorEq, hanyEq] at hdupF
            have hnodup' : extTypesNodup (prevExts ++ [curExt]) = true := by
              rw [extTypesNodup_append_singleton, hnodup, hdupF]; rfl
            have hcurValOk :
                (if et == 0x002a then
                  if el != 4 then -50
                  else validateNstExtsPureAux (n - 1) bs (pos + 4 + el)
                else if et == 0x003e then
                  if el < 2 then -50
                  else
                    let flen := (bs.getD (pos + 4) 0).toNat
                    if flen == 0 || 1 + flen != el then -50
                    else if bs.getD (pos + 4 + flen) 0 == 0 then -47
                    else validateNstExtsPureAux (n - 1) bs (pos + 4 + el)
                else validateNstExtsPureAux (n - 1) bs (pos + 4 + el)) =
                match validateNstExtension curExt with
                | none => validateNstExtsPureAux (n - 1) bs (pos + 4 + el)
                | some al => - (al.toUInt8.toNat : Int) := by
              unfold validateNstExtension
              have he2a : (curExt.extension_type == extTypeEarlyData) = (et == 0x002a) := by
                by_cases h : et = 0x002a
                · have hc : curExt.extension_type = extTypeEarlyData := by
                    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    change curExt.extension_type.toNat = (0x002a : UInt16).toNat
                    rw [hcurType, h]; rfl
                  simp [h, hc]
                · have hc : curExt.extension_type ≠ extTypeEarlyData := fun heq => h (by
                    rw [← hcurType, heq]; rfl)
                  rw [beq_eq_false_iff_ne.mpr hc, beq_eq_false_iff_ne.mpr h]
              have he3e : (curExt.extension_type == extTypeTlsFlags) = (et == 0x003e) := by
                by_cases h : et = 0x003e
                · have hc : curExt.extension_type = extTypeTlsFlags := by
                    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    change curExt.extension_type.toNat = (0x003e : UInt16).toNat
                    rw [hcurType, h]; rfl
                  simp [h, hc]
                · have hc : curExt.extension_type ≠ extTypeTlsFlags := fun heq => h (by
                    rw [← hcurType, heq]; rfl)
                  rw [beq_eq_false_iff_ne.mpr hc, beq_eq_false_iff_ne.mpr h]
              rw [he2a, he3e]
              by_cases h2a : et = 0x002a
              · simp only [h2a, beq_self_eq_true, ↓reduceIte, hcurDataL]
                by_cases hel4 : el = 4 <;> simp [hel4, AlertDescription.toUInt8, sslAdDecodeError]
              · simp only [beq_eq_false_iff_ne.mpr h2a, Bool.false_eq_true, ↓reduceIte]
                by_cases h3e : et = 0x003e
                · simp only [h3e, beq_self_eq_true, ↓reduceIte]
                  by_cases hel0 : el = 0
                  · have hnil : curExt.extension_data = [] := by
                      dsimp only [curExt]; rw [hel0]; rfl
                    rw [hnil, ite_eq_left (by omega : el < 2)]
                    rfl
                  · have hcons : curExt.extension_data = bs.getD (pos + 4) 0 ::
                        ((bs.drop (pos + 5)).take (el - 1)) := by
                      have h4l : pos + 4 < bs.length := by omega
                      dsimp only [curExt]
                      rw [List.drop_eq_getElem_cons h4l,
                        show el = (el - 1) + 1 by omega, List.take_succ_cons]
                      simp only [List.getD, List.getElem?_eq_getElem h4l, Option.getD_some]
                      rfl
                    rw [hcons]; dsimp only
                    have hfbL : ((bs.drop (pos + 5)).take (el - 1)).length = el - 1 :=
                      List.length_take_of_le (by rw [List.length_drop]; omega)
                    rw [hfbL]
                    by_cases hel2 : el < 2
                    · rw [ite_eq_left hel2]
                      have h1 : el = 1 := by omega
                      rw [h1]; simp only [Nat.sub_self]
                      by_cases hf0 : (bs.getD (pos + 4) 0).toNat = 0
                      · rw [hf0]; rfl
                      · rw [show ((bs.getD (pos + 4) 0).toNat == 0 ||
                            (0 != (bs.getD (pos + 4) 0).toNat)) = true by
                          simp only [Bool.or_eq_true, bne_iff_ne]; right; exact Ne.symm hf0]
                        rfl
                    · rw [ite_eq_right hel2]
                      let flen := (bs.getD (pos + 4) 0).toNat
                      by_cases hfBad : flen = 0 ∨ 1 + flen ≠ el
                      · have h1 : (flen == 0 || (1 + flen != el)) = true := by
                          rcases hfBad with h | h <;> simp [h]
                        have h2 : (flen == 0 || (el - 1 != flen)) = true := by
                          rcases hfBad with h | h
                          · simp [h]
                          · simp [show el - 1 ≠ flen by omega]
                        rw [h1, h2]; rfl
                      · rcases not_or.mp hfBad with ⟨hfNz, hfEq⟩
                        have hfEq' : 1 + flen = el := Classical.not_not.mp hfEq
                        have h1 : (flen == 0 || (1 + flen != el)) = false := by simp [hfNz, hfEq']
                        have h2 : (flen == 0 || (el - 1 != flen)) = false := by
                          simp [hfNz, show el - 1 = flen by omega]
                        rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
                        have hlast : ((bs.drop (pos + 5)).take (el - 1)).getLast? =
                            some (bs.getD (pos + 4 + flen) 0) := by
                          have hflPos : 0 < flen := by omega
                          have hidx : pos + 4 + flen < bs.length := by omega
                          rw [List.getLast?_eq_getElem?, hfbL,
                            List.getElem?_take_of_lt (by omega),
                            List.getElem?_drop,
                            show pos + 5 + (el - 1 - 1) = pos + 4 + flen by omega,
                            List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                        rw [hlast]
                        by_cases hz : bs.getD (pos + 4 + flen) 0 = 0
                        · rw [hz]; rfl
                        · rw [beq_eq_false_iff_ne.mpr hz]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [beq_eq_false_iff_ne.mpr h3e, Bool.false_eq_true, ↓reduceIte]
            rw [hcurValOk, hdecUnfold, ite_eq_left helLe]
            cases hcv : validateNstExtension curExt with
            | some al =>
              have halNe : -(al.toUInt8.toNat : Int) ≠ 1 := by omega
              cases htail : decodeExtensions (bs.drop (pos + 4 + el)) with
              | none => exact halNe
              | some tail =>
                dsimp only
                constructor
                · intro h1; exact absurd h1 halNe
                · intro hval; exfalso
                  dsimp only [validateNstExtensions] at hval
                  cases hnd : extTypesNodup (prevExts ++ curExt :: tail) with
                  | false => rw [hnd] at hval; simp at hval
                  | true =>
                    rw [hnd] at hval
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      List.findSome?_append, hprevOk, Option.none_or, List.findSome?_cons] at hval
                    dsimp only [curExt] at hcv; rw [hcv] at hval; cases hval
            | none =>
              have hprev' : bs.take (pos + 4 + el) = encodeExtensions (prevExts ++ [curExt]) := by
                have hsp : bs.take (pos + 4 + el) =
                    bs.take pos ++ (bs.drop pos).take (4 + el) := by
                  rw [← List.take_append_drop pos (bs.take (pos + 4 + el)),
                    List.take_take, Nat.min_eq_left (by omega), List.drop_take,
                    show pos + 4 + el - pos = 4 + el by omega]
                rw [hsp, hprev]
                simp only [encodeExtensions, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, Extension.encode, vecU16]
                congr 1
                rw [hdropCons, show 4 + el = (el + 3) + 1 by omega, List.take_succ_cons,
                  show el + 3 = (el + 2) + 1 by omega, List.take_succ_cons,
                  show el + 2 = (el + 1) + 1 by omega, List.take_succ_cons, List.take_succ_cons]
                have he16 : ∀ (x y : UInt8), encodeU16BE (x.toNat * 256 + y.toNat) = [x, y] := by
                  intro x y
                  have hx := x.toBitVec.isLt; have hy := y.toBitVec.isLt
                  dsimp only [encodeU16BE]
                  congr 1
                  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    change ((x.toNat * 256 + y.toNat) / 256 % 256) % 256 = x.toNat
                    dsimp only [UInt8.toNat] at hx hy ⊢; omega
                  · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                    change ((x.toNat * 256 + y.toNat) % 256) % 256 = y.toNat
                    dsimp only [UInt8.toNat] at hx hy ⊢; omega
                rw [hcurType, hcurDataL]
                dsimp only [et, el, cwReadU16Nat, curExt]
                rw [he16, he16]; rfl
              have hbound' : ∀ e ∈ prevExts ++ [curExt], e.extension_data.length < 65536 := by
                intro e hm; rcases List.mem_append.mp hm with h1 | h2
                · exact hbound e h1
                · rw [List.mem_singleton.mp h2, hcurDataL]; exact helLt
              have hprevOk' : (prevExts ++ [curExt]).findSome? validateNstExtension = none := by
                rw [List.findSome?_append, hprevOk, Option.none_or, List.findSome?_cons, hcv]
                rfl
              have hrec := ih (bs.length - (pos + 4 + el)) (by omega) bs (pos + 4 + el)
                (prevExts ++ [curExt]) rfl (by omega) hprev' hbound' hnodup' hprevOk'
              rw [validateNstExtsPureAux_fuel_irrel bs (bs.length - (pos + 4 + el)) (pos + 4 + el)
                (n - 1) (bs.length - (pos + 4 + el)) rfl (by omega) (Nat.le_refl _)]
              cases htail : decodeExtensions (bs.drop (pos + 4 + el)) with
              | none => rw [htail] at hrec; exact hrec
              | some tail =>
                rw [htail] at hrec; dsimp only at hrec ⊢
                simpa [List.append_assoc] using hrec

public theorem validateNstExtsPure_bridge (bs : List UInt8) :
    match decodeExtensions bs with
    | none => validateNstExtsPure bs = -47 ∨ validateNstExtsPure bs = -50
    | some exts =>
      (validateNstExtsPure bs = 1 ↔ validateNstExtensions exts = none) ∧
      (validateNstExtsPure bs = 1 ∨ validateNstExtsPure bs = -47 ∨
        validateNstExtsPure bs = -50) := by
  have h := validateNstExtsPure_bridge_aux bs.length bs 0 [] (by omega) (Nat.zero_le _)
    rfl (by simp) rfl rfl
  have hc := validateNstExtsPureAux_cases bs.length bs 0
  rw [List.drop_zero] at h
  dsimp only [validateNstExtsPure]
  cases hdec : decodeExtensions bs with
  | none =>
    rw [hdec] at h
    rcases hc with h1 | h47 | h50
    · exact absurd h1 h
    · exact Or.inl h47
    · exact Or.inr h50
  | some exts =>
    rw [hdec] at h; simp only [List.nil_append] at h
    exact ⟨h, hc⟩

/-! ## 2. Session Population Helper & Main WP Proof -/

private theorem sess_populated_At {sessPtr : BitVec 64} {cid : BitVec 16}
    {lifetime ageAdd : BitVec 32} {nlen tlen : Nat} {c : Tls13Cipher}
    {psk nonce ticket : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hpskL : psk.length = c.hash.digestLen) (hnl : nonce.length = nlen)
    (htl : ticket.length = tlen) (hnLe : nlen ≤ 16) (htLe : tlen ≤ 256)
    (hm : (cell (t := i16) sessPtr cid ⋆
      cell (t := i16) (sessPtr + 2#64) (BitVec.ofNat 16 tlen) ⋆
      cell (t := i8) (sessPtr + 4#64) (BitVec.ofNat 8 c.hash.digestLen) ⋆
      cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlen) ⋆
      cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
      cell (t := i8) (sessPtr + 7#64) 1#8 ⋆
      cell (t := i32) (sessPtr + 8#64) lifetime ⋆
      cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
      Eq (psk.At (sessPtr + 16#64)) ⋆
      Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
        (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
      Eq (nonce.At (sessPtr + 64#64)) ⋆
      Eq ((List.replicate (16 - nlen) (0 : UInt8)).At (sessPtr + 64#64 + BitVec.ofNat 64 nlen)) ⋆
      Eq (ticket.At (sessPtr + 80#64)) ⋆
      Eq ((List.replicate (256 - tlen) (0 : UInt8)).At
        (sessPtr + 80#64 + BitVec.ofNat 64 tlen)) ⋆ F) m) :
    let sess' : BSSL_SSL_SESSION :=
      { zeroSession with
        cipher_id := cid
        ticket_len := BitVec.ofNat 16 tlen
        secret_len := BitVec.ofNat 8 c.hash.digestLen
        nonce_len := BitVec.ofNat 8 nlen
        resumable := 1#8
        ticket_lifetime := lifetime
        ticket_age_add := ageAdd
        secret := c0ArrSetPrefix (c0ArrZero 48) psk
        nonce := c0ArrSetPrefix (c0ArrZero 16) nonce
        ticket := c0ArrSetPrefix (c0ArrZero 256) ticket }
    (Eq (sess'.At sessPtr) ⋆ F) m := by
  intro sess'
  have hdlLe48 : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have hzeroDrop : ∀ (k cap : Nat), k ≤ cap →
      (c0ArrToByteList (c0ArrZero cap)).drop k = List.replicate (cap - k) (0 : UInt8) := by
    intro k cap _
    have h0 : c0ArrToByteList (c0ArrZero cap) = List.replicate cap (0 : UInt8) :=
      c0ArrToBytes_c0ArrZero cap
    rw [h0, List.drop_replicate]
  have hbytes : sess'.toBytes =
      Int.toBytes 2 cid.toInt ++
      Int.toBytes 2 (BitVec.ofNat 16 tlen).toInt ++
      Int.toBytes 1 (BitVec.ofNat 8 c.hash.digestLen).toInt ++
      Int.toBytes 1 (BitVec.ofNat 8 nlen).toInt ++
      Int.toBytes 1 (0#8 : BitVec 8).toInt ++
      Int.toBytes 1 (1#8 : BitVec 8).toInt ++
      Int.toBytes 4 lifetime.toInt ++
      Int.toBytes 4 ageAdd.toInt ++
      (psk ++ List.replicate (48 - c.hash.digestLen) 0) ++
      (nonce ++ List.replicate (16 - nlen) 0) ++
      (ticket ++ List.replicate (256 - tlen) 0) := by
    have hlen := BSSL_SSL_SESSION.toBytes_length sess'
    have hsp : ∀ xs : List UInt8, xs.length = 336 →
        xs = xs.take 2 ++ (xs.drop 2).take 2 ++ (xs.drop 4).take 1 ++ (xs.drop 5).take 1 ++
          (xs.drop 6).take 1 ++ (xs.drop 7).take 1 ++ (xs.drop 8).take 4 ++
          (xs.drop 12).take 4 ++ (xs.drop 16).take 48 ++ (xs.drop 64).take 16 ++
          (xs.drop 80).take 256 := by
      intro xs hx
      have step (k n : Nat) (ys : List UInt8) :
          ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
        simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
      have h0 := (List.take_append_drop 2 xs).symm
      rw [step 2 2, step 4 1, step 5 1, step 6 1, step 7 1, step 8 4, step 12 4,
        step 16 48, step 64 16] at h0
      have htk : (xs.drop 80).take 256 = xs.drop 80 :=
        List.take_of_length_le (by rw [List.length_drop, hx]; decide)
      rw [htk]; simpa [List.append_assoc] using h0
    have hs := hsp sess'.toBytes hlen
    rw [BSSL_SSL_SESSION.slice_cipher_id, BSSL_SSL_SESSION.slice_ticket_len,
      BSSL_SSL_SESSION.slice_secret_len, BSSL_SSL_SESSION.slice_nonce_len,
      BSSL_SSL_SESSION.slice_peer_verified, BSSL_SSL_SESSION.slice_resumable,
      BSSL_SSL_SESSION.slice_ticket_lifetime, BSSL_SSL_SESSION.slice_ticket_age_add,
      BSSL_SSL_SESSION.slice_secret, BSSL_SSL_SESSION.slice_nonce,
      BSSL_SSL_SESSION.slice_ticket] at hs
    dsimp only [sess', zeroSession, c0ScalarToBytes] at hs
    have hcb : ∀ {n} (a : C0Arr (BitVec 8) n),
        c0ArrToBytes (c0ScalarToBytes 1 8) a = c0ArrToByteList a := fun _ => rfl
    rw [hcb, hcb, hcb,
      c0ArrToByteList_setPrefix _ psk (by rw [hpskL]; exact hdlLe48), hpskL,
      hzeroDrop c.hash.digestLen 48 hdlLe48,
      c0ArrToByteList_setPrefix _ nonce (by rw [hnl]; exact hnLe), hnl,
      hzeroDrop nlen 16 hnLe,
      c0ArrToByteList_setPrefix _ ticket (by rw [htl]; exact htLe), htl,
      hzeroDrop tlen 256 htLe] at hs
    exact hs
  have hAt : Eq (sess'.At sessPtr) =
      (cell (t := i16) sessPtr cid ⋆
       cell (t := i16) (sessPtr + 2#64) (BitVec.ofNat 16 tlen) ⋆
       cell (t := i8) (sessPtr + 4#64) (BitVec.ofNat 8 c.hash.digestLen) ⋆
       cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlen) ⋆
       cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
       cell (t := i8) (sessPtr + 7#64) 1#8 ⋆
       cell (t := i32) (sessPtr + 8#64) lifetime ⋆
       cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
       Eq (psk.At (sessPtr + 16#64)) ⋆
       Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
         (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
       Eq (nonce.At (sessPtr + 64#64)) ⋆
       Eq ((List.replicate (16 - nlen) (0 : UInt8)).At (sessPtr + 64#64 + BitVec.ofNat 64 nlen)) ⋆
       Eq (ticket.At (sessPtr + 80#64)) ⋆
       Eq ((List.replicate (256 - tlen) (0 : UInt8)).At
         (sessPtr + 80#64 + BitVec.ofNat 64 tlen))) := by
    have hc : ∀ (w n : Nat) (q : BitVec 64) (v : BitVec w),
        (Ty.bits w).bytes = n → 8 * n = w →
        Eq ((Int.toBytes n v.toInt).At q) = cell (t := .bits w) q v := by
      intro w n q v hn hw; subst hw; funext mx
      dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits] at *
      have hnb : (8 * n + 7) / 8 = n := hn
      rw [hnb, BitVec.setWidth_eq]
    have h48 : (psk ++ List.replicate (48 - c.hash.digestLen) (0 : UInt8)).length = 48 := by
      simp [hpskL]; omega
    have h16 : (nonce ++ List.replicate (16 - nlen) (0 : UInt8)).length = 16 := by
      simp [hnl]; omega
    have h256 : (ticket ++ List.replicate (256 - tlen) (0 : UInt8)).length = 256 := by
      simp [htl]; omega
    change Eq (sess'.toBytes.At sessPtr) = _
    rw [hbytes]
    simp only [List.append_assoc]
    have h2 : ∀ v : BitVec 16, (Int.toBytes 2 v.toInt).length = 2 := fun _ => Int.toBytes_length 2 _
    have h1 : ∀ v : BitVec 8, (Int.toBytes 1 v.toInt).length = 1 := fun _ => Int.toBytes_length 1 _
    have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
    rw [Mem.At_append_sep _ _ sessPtr (by simp [h2, h1, h4, hpskL, hnl, htl]; omega), h2,
      Mem.At_append_sep _ _ (sessPtr + 2#64) (by simp [h2, h1, h4, hpskL, hnl, htl]; omega), h2,
      BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 4#64) (by simp [h1, h4, hpskL, hnl, htl]; omega), h1,
      BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 5#64) (by simp [h1, h4, hpskL, hnl, htl]; omega), h1,
      BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 6#64) (by simp [h4, hpskL, hnl, htl]; omega), h1,
      BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 7#64) (by simp [h4, hpskL, hnl, htl]; omega), h1,
      BitVec.add_assoc, show (7#64 : BitVec 64) + 1#64 = 8#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 8#64) (by simp [h4, hpskL, hnl, htl]; omega), h4,
      BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 12#64) (by simp [h4, hpskL, hnl, htl]; omega), h4,
      BitVec.add_assoc, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl,
      Mem.At_append_sep _ _ (sessPtr + 16#64) (by simp [hpskL, hnl, htl]; omega), hpskL,
      Mem.At_append_sep _ _ (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)
        (by simp [hnl, htl]; omega),
      List.length_replicate,
      show sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen +
          BitVec.ofNat 64 (48 - c.hash.digestLen) = sessPtr + 64#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        cases c.hash <;> decide,
      Mem.At_append_sep _ _ (sessPtr + 64#64) (by simp [hnl, htl]; omega), hnl,
      Mem.At_append_sep _ _ (sessPtr + 64#64 + BitVec.ofNat 64 nlen)
        (by simp [htl]; omega),
      List.length_replicate,
      show sessPtr + 64#64 + BitVec.ofNat 64 nlen + BitVec.ofNat 64 (16 - nlen) =
          sessPtr + 80#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      Mem.At_append_sep _ _ (sessPtr + 80#64) (by simp [htl]; omega), htl,
      hc 16 2 _ _ rfl rfl, hc 16 2 _ _ rfl rfl, hc 8 1 _ _ rfl rfl, hc 8 1 _ _ rfl rfl,
      hc 8 1 _ _ rfl rfl, hc 8 1 _ _ rfl rfl, hc 32 4 _ _ rfl rfl, hc 32 4 _ _ rfl rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

private theorem zeroSession_split_cells (sessPtr : BitVec 64) :
    Eq (zeroSession.At sessPtr) =
      (cell (t := i16) sessPtr 0#16 ⋆
       cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
       cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
       cell (t := i8) (sessPtr + 5#64) 0#8 ⋆
       cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
       cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
       cell (t := i32) (sessPtr + 8#64) 0#32 ⋆
       cell (t := i32) (sessPtr + 12#64) 0#32 ⋆
       Eq ((List.replicate 48 (0 : UInt8)).At (sessPtr + 16#64)) ⋆
       Eq ((List.replicate 16 (0 : UInt8)).At (sessPtr + 64#64)) ⋆
       Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64))) := by
  have hz : zeroSession.toBytes =
      Int.toBytes 2 0 ++ Int.toBytes 2 0 ++ Int.toBytes 1 0 ++ Int.toBytes 1 0 ++
      Int.toBytes 1 0 ++ Int.toBytes 1 0 ++ Int.toBytes 4 0 ++ Int.toBytes 4 0 ++
      List.replicate 48 (0 : UInt8) ++ List.replicate 16 (0 : UInt8) ++
      List.replicate 256 (0 : UInt8) := by
    t_kernel_rfl
  have hceq : ∀ (w n : Nat) (q : BitVec 64), (Ty.bits w).bytes = n → 8 * n = w →
      Eq ((Int.toBytes n 0).At q) = cell (t := .bits w) q (BitVec.ofNat w 0) := by
    intro w n q hn hw; subst hw; funext mx
    dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits] at *
    have hnb : (8 * n + 7) / 8 = n := hn
    rw [hnb, BitVec.setWidth_eq]; simp
  have h2 : (Int.toBytes 2 0).length = 2 := Int.toBytes_length 2 0
  have h1 : (Int.toBytes 1 0).length = 1 := Int.toBytes_length 1 0
  have h4 : (Int.toBytes 4 0).length = 4 := Int.toBytes_length 4 0
  change Eq (zeroSession.toBytes.At sessPtr) = _
  rw [hz]; simp only [List.append_assoc]
  rw [Mem.At_append_sep _ _ sessPtr
        (by simp only [List.length_append, List.length_replicate, h2, h1, h4]; decide), h2,
    Mem.At_append_sep _ _ (sessPtr + 2#64)
        (by simp only [List.length_append, List.length_replicate, h2, h1, h4]; decide), h2,
    BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 4#64)
        (by simp only [List.length_append, List.length_replicate, h1, h4]; decide), h1,
    BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 5#64)
        (by simp only [List.length_append, List.length_replicate, h1, h4]; decide), h1,
    BitVec.add_assoc, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 6#64)
        (by simp only [List.length_append, List.length_replicate, h1, h4]; decide), h1,
    BitVec.add_assoc, show (6#64 : BitVec 64) + 1#64 = 7#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 7#64)
        (by simp only [List.length_append, List.length_replicate, h1, h4]; decide), h1,
    BitVec.add_assoc, show (7#64 : BitVec 64) + 1#64 = 8#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 8#64)
        (by simp only [List.length_append, List.length_replicate, h4]; decide), h4,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 12#64)
        (by simp only [List.length_append, List.length_replicate, h4]; decide), h4,
    BitVec.add_assoc, show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 16#64)
        (by simp only [List.length_append, List.length_replicate]; decide), List.length_replicate,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 48#64 = 64#64 from rfl,
    Mem.At_append_sep _ _ (sessPtr + 64#64)
        (by simp only [List.length_replicate]; decide), List.length_replicate,
    BitVec.add_assoc, show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl,
    hceq 16 2 _ rfl rfl, hceq 16 2 _ rfl rfl, hceq 8 1 _ rfl rfl, hceq 8 1 _ rfl rfl,
    hceq 8 1 _ rfl rfl, hceq 8 1 _ rfl rfl, hceq 32 4 _ rfl rfl, hceq 32 4 _ rfl rfl]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem replicate_split_sep (p : BitVec 64) (k cap : Nat) (hk : k ≤ cap)
    (hcap : cap < 2 ^ 64 := by omega) :
    Eq ((List.replicate cap (0 : UInt8)).At p) =
      (Eq ((List.replicate k (0 : UInt8)).At p) ⋆
        Eq ((List.replicate (cap - k) (0 : UInt8)).At (p + BitVec.ofNat 64 k))) := by
  have hrepAdd : ∀ a b, List.replicate (a + b) (0 : UInt8) =
      List.replicate a 0 ++ List.replicate b 0 := by
    intro a b; induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
  have hsp : List.replicate cap (0 : UInt8) =
      List.replicate k (0 : UInt8) ++ List.replicate (cap - k) (0 : UInt8) := by
    rw [← hrepAdd, Nat.add_sub_cancel' hk]
  rw [hsp, Mem.At_append_sep _ _ p (by simp only [List.length_replicate]; omega),
    List.length_replicate]

private theorem cell16_to_region_sep {a : BitVec 64} {v : BitVec 16} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i16) a v ⋆ R) m) : (region a 2 ⋆ R) m :=
  sep_mono (fun _ hc => ⟨Int.toBytes 2 v.toInt, Int.toBytes_length 2 _, hc.symm⟩) hm

private theorem cell32_to_region_sep {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell (t := i32) a v ⋆ R) m) : (region a 4 ⋆ R) m :=
  sep_mono (fun _ hc => ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 _, hc.symm⟩) hm

private theorem sess_cells_to_region_336 {sessPtr : BitVec 64}
    {v0 v2 : BitVec 16} {v4 v5 v6 v7 : BitVec 8} {v8 v12 : BitVec 32}
    {sA sB nA nB tA tB : List UInt8} {ks kn kt : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hsA : sA.length = ks) (hsB : sB.length = 48 - ks) (hks : ks ≤ 48)
    (hnA : nA.length = kn) (hnB : nB.length = 16 - kn) (hkn : kn ≤ 16)
    (htA : tA.length = kt) (htB : tB.length = 256 - kt) (hkt : kt ≤ 256)
    (hm : (cell (t := i16) sessPtr v0 ⋆ cell (t := i16) (sessPtr + 2#64) v2 ⋆
      cell (t := i8) (sessPtr + 4#64) v4 ⋆ cell (t := i8) (sessPtr + 5#64) v5 ⋆
      cell (t := i8) (sessPtr + 6#64) v6 ⋆ cell (t := i8) (sessPtr + 7#64) v7 ⋆
      cell (t := i32) (sessPtr + 8#64) v8 ⋆ cell (t := i32) (sessPtr + 12#64) v12 ⋆
      Eq (sA.At (sessPtr + 16#64)) ⋆
      Eq (sB.At (sessPtr + 16#64 + BitVec.ofNat 64 ks)) ⋆
      Eq (nA.At (sessPtr + 64#64)) ⋆
      Eq (nB.At (sessPtr + 64#64 + BitVec.ofNat 64 kn)) ⋆
      Eq (tA.At (sessPtr + 80#64)) ⋆
      Eq (tB.At (sessPtr + 80#64 + BitVec.ofNat 64 kt)) ⋆ F) m) :
    (region sessPtr 336 ⋆ F) m := by
  have r0 := cell16_to_region_sep (by fperm hm : (cell (t := i16) sessPtr v0 ⋆ _) m)
  have r2 := cell16_to_region_sep (by fperm r0 : (cell (t := i16) (sessPtr + 2#64) v2 ⋆ _) m)
  have r4 := cell8_to_region_sep (by fperm r2 : (cell (t := i8) (sessPtr + 4#64) v4 ⋆ _) m)
  have r5 := cell8_to_region_sep (by fperm r4 : (cell (t := i8) (sessPtr + 5#64) v5 ⋆ _) m)
  have r6 := cell8_to_region_sep (by fperm r5 : (cell (t := i8) (sessPtr + 6#64) v6 ⋆ _) m)
  have r7 := cell8_to_region_sep (by fperm r6 : (cell (t := i8) (sessPtr + 7#64) v7 ⋆ _) m)
  have r8 := cell32_to_region_sep (by fperm r7 : (cell (t := i32) (sessPtr + 8#64) v8 ⋆ _) m)
  have r12 := cell32_to_region_sep (by fperm r8 : (cell (t := i32) (sessPtr + 12#64) v12 ⋆ _) m)
  have r16a := bytes_At_to_region hsA (by fperm r12 : (Eq (sA.At (sessPtr + 16#64)) ⋆ _) m)
  have r16b := bytes_At_to_region hsB
    (by fperm r16a : (Eq (sB.At (sessPtr + 16#64 + BitVec.ofNat 64 ks)) ⋆ _) m)
  have r64a := bytes_At_to_region hnA (by fperm r16b : (Eq (nA.At (sessPtr + 64#64)) ⋆ _) m)
  have r64b := bytes_At_to_region hnB
    (by fperm r64a : (Eq (nB.At (sessPtr + 64#64 + BitVec.ofNat 64 kn)) ⋆ _) m)
  have r80a := bytes_At_to_region htA (by fperm r64b : (Eq (tA.At (sessPtr + 80#64)) ⋆ _) m)
  have r80b := bytes_At_to_region htB
    (by fperm r80a : (Eq (tB.At (sessPtr + 80#64 + BitVec.ofNat 64 kt)) ⋆ _) m)
  have hsp48 : region (sessPtr + 16#64) 48 =
      (region (sessPtr + 16#64) ks ⋆ region (sessPtr + 16#64 + BitVec.ofNat 64 ks) (48 - ks)) :=
    RegionBytes.region_split_eq (by omega) (by decide)
  have hsp16 : region (sessPtr + 64#64) 16 =
      (region (sessPtr + 64#64) kn ⋆ region (sessPtr + 64#64 + BitVec.ofNat 64 kn) (16 - kn)) :=
    RegionBytes.region_split_eq (by omega) (by decide)
  have hsp256 : region (sessPtr + 80#64) 256 =
      (region (sessPtr + 80#64) kt ⋆ region (sessPtr + 80#64 + BitVec.ofNat 64 kt) (256 - kt)) :=
    RegionBytes.region_split_eq (by omega) (by decide)
  have hsp336 : region sessPtr 336 =
      (region sessPtr 2 ⋆ region (sessPtr + 2#64) 2 ⋆ region (sessPtr + 4#64) 1 ⋆
       region (sessPtr + 5#64) 1 ⋆ region (sessPtr + 6#64) 1 ⋆ region (sessPtr + 7#64) 1 ⋆
       region (sessPtr + 8#64) 4 ⋆ region (sessPtr + 12#64) 4 ⋆
       region (sessPtr + 16#64) 48 ⋆ region (sessPtr + 64#64) 16 ⋆
       region (sessPtr + 80#64) 256) := by
    rw [show (336 : Nat) = 2 + (2 + (1 + (1 + (1 + (1 + (4 + (4 + (48 + (16 + 256))))))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide)]
    simp only [BitVec.add_assoc]
    rw [show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + 1#64) = 5#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + 1#64)) = 6#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + 1#64))) = 7#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + (1#64 + 1#64)))) = 8#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + (1#64 + (1#64 + 4#64))))) = 12#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + (1#64 + (1#64 + (4#64 + 4#64)))))) = 16#64
        from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + (1#64 + (1#64 + (4#64 +
        (4#64 + 48#64))))))) = 64#64 from rfl,
      show (2#64 : BitVec 64) + (2#64 + (1#64 + (1#64 + (1#64 + (1#64 + (4#64 + (4#64 +
        (48#64 + 16#64)))))))) = 80#64 from rfl]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hsp336, hsp48, hsp16, hsp256]; fperm r80b

private theorem nst_disj_from_reg {ro : RoState} {sessPtr pPl : BitVec 64} {m m_rem : Mem 64}
    (hro_sess : ∀ ma, region sessPtr 336 ma → ma.inter ro.mem = ∅)
    (hroPl : ∀ ma, region pPl 8 ma → ma.inter ro.mem = ∅)
    (hro_rem : m_rem.inter ro.mem = ∅)
    (hreg : (region sessPtr 336 ⋆ region pPl 8 ⋆ Eq m_rem) m) : m.inter ro.mem = ∅ := by
  rcases sep_iff.mp (by fperm hreg : (region sessPtr 336 ⋆ (region pPl 8 ⋆ Eq m_rem)) m) with
    ⟨ma, mb, hu1, _, hA, hB⟩
  rcases sep_iff.mp hB with ⟨mb1, mb2, hu2, _, hB1, hB2⟩
  subst hu1; subst hu2; subst hB2
  refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
  rcases mem_union_iff.mp hk with h1 | h2
  · exact Tls13Enc.mem_inter_empty_iff.mp (hro_sess ma hA) k h1
  · rcases mem_union_iff.mp h2 with h2a | h2b
    · exact Tls13Enc.mem_inter_empty_iff.mp (hroPl mb1 hB1) k h2a
    · exact Tls13Enc.mem_inter_empty_iff.mp hro_rem k h2b

set_option maxHeartbeats 500000 in
private theorem parse_nst_populate_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hSessInit : Γ.Has "bssl_session_init" bsslSessionInitSpec)
    (hDerivePsk : Γ.Has "bssl_tls13_derive_session_psk" (bsslTls13DeriveSessionPskSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {_msgPtr rmPtr sessPtr noncePtr ticketPtr nlenBv tlenBv : BitVec 64}
    {cid : BitVec 16} {lifetime ageAdd : BitVec 32} {c : Tls13Cipher}
    {_msgBs rmBs nonceBs ticketBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hcid : cipherIdToCipher? cid = some c)
    (hrmNz : rmPtr ≠ 0#64) (hnonceNz : nlenBv ≠ 0#64 → noncePtr ≠ 0#64)
    (hvalid : SessionPtrValid sessPtr) (hdisj : m.inter ro.mem = ∅)
    (hrmL : rmBs.length = c.hash.digestLen)
    (hnl : nonceBs.length = nlenBv.toNat) (htl : ticketBs.length = tlenBv.toNat)
    (hnLe : nlenBv.toNat ≤ 16) (_htPos : 0 < tlenBv.toNat) (htLe : tlenBv.toNat ≤ 256)
    (hm : (region sessPtr 336 ⋆ R) m)
    (hfrRm : FrameBytesReadable ro m R rmPtr rmBs)
    (hfrNonce : FrameBytesReadable ro m R noncePtr nonceBs)
    (hfrTicket : FrameBytesReadable ro m R ticketPtr ticketBs)
    (hQ : ∀ m',
      let psk := deriveSessionPsk (pmKdf c.hash) rmBs nonceBs
      let sess' : BSSL_SSL_SESSION :=
        { zeroSession with
          cipher_id := cid
          ticket_len := BitVec.ofNat 16 tlenBv.toNat
          secret_len := BitVec.ofNat 8 c.hash.digestLen
          nonce_len := BitVec.ofNat 8 nlenBv.toNat
          resumable := 1#8
          ticket_lifetime := lifetime
          ticket_age_add := ageAdd
          secret := c0ArrSetPrefix (c0ArrZero 48) psk
          nonce := c0ArrSetPrefix (c0ArrZero 16) nonceBs
          ticket := c0ArrSetPrefix (c0ArrZero 256) ticketBs }
      (Eq (sess'.At sessPtr) ⋆ R) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_session_init" (as := [i64]) (bs := []) (Arg.var sessPtr, ()) fun _ =>
       .stackalloc 8 8 (ts := [i32]) (fun pPskLen dPskLen =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var pPskLen)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 16#64, ()) } fun s0 =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s1 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var s0.fst, Arg.var s1.fst, ()) } fun s2 =>
          .call "bssl_tls13_derive_session_psk" (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
            (Arg.var cid, Arg.var rmPtr, Arg.var noncePtr,
             Arg.var nlenBv, Arg.var s2.fst, Arg.var pPskLen, ())
            fun dOk =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var dOk.fst, Arg.imm 0#32, ()) } fun dB =>
          .jnz (Arg.var dB.fst)
            (.store (t := i16) (Arg.var cid) (Arg.var sessPtr)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 8#64, ()) } fun l0 =>
              .store (t := i32) (Arg.var lifetime) (Arg.var l0.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 12#64, ()) } fun a0 =>
               .store (t := i32) (Arg.var ageAdd) (Arg.var a0.fst)
      (.let_ { sig := [i64], code := OpCode.trunc 64 8, args := (Arg.var nlenBv, ()) } fun n8 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var sessPtr, Arg.imm 5#64, ()) } fun n0 =>
                .store (t := i8) (Arg.var n8.fst) (Arg.var n0.fst)
                (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ { sig := [i64], code := OpCode.trunc 64 16, args := (Arg.var tlenBv, ()) } fun t16 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var sessPtr, Arg.imm 2#64, ()) } fun t0 =>
                  .store (t := i16) (Arg.var t16.fst) (Arg.var t0.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 80#64, ()) } fun tk0 =>
      .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun tk1 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var tk0.fst, Arg.var tk1.fst, ()) } fun tk2 =>
                   .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                     (Arg.var tk2.fst, Arg.var ticketPtr, Arg.var tlenBv, ()) fun _ =>
                   .load i64 (Arg.var pPskLen) fun ldPl =>
      .let_ { sig := [i64], code := OpCode.trunc 64 8, args := (Arg.var ldPl, ()) } fun sl8 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var sessPtr, Arg.imm 4#64, ()) } fun sl0 =>
                   .store (t := i8) (Arg.var sl8.fst) (Arg.var sl0.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 7#64, ()) } fun r0 =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1#32, ()) } fun r8 =>
                    .store (t := i8) (Arg.var r8.fst) (Arg.var r0.fst)
                    (.jump dPskLen (Arg.imm 1#32, ()))))) Blocks.nil)
                fun Jn =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                          args := (Arg.var nlenBv, Arg.imm 0#64, ()) } fun ngt =>
                  .jnz (Arg.var ngt.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var sessPtr, Arg.imm 64#64, ()) } fun nc0 =>
      .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun nc1 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var nc0.fst, Arg.var nc1.fst, ()) } fun nc2 =>
                     .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                       (Arg.var nc2.fst, Arg.var noncePtr, Arg.var nlenBv, ()) fun _ =>
                     .jump Jn.fst ())
                    (.jump Jn.fst ()))))))
            (.call "bssl_session_init" (as := [i64]) (bs := []) (Arg.var sessPtr, ()) fun _ =>
             .let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 80#32, ()) } fun n80 =>
             .jump dPskLen (Arg.var n80.fst, ()))))
         (fun r => .ret (Arg.var r.fst, ()))) m := by
  obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm
  have hro_sess := region_inter_ro_of_mem_disj hdisj hm_eq
  rcases sep_iff.mp hm_eq with ⟨_, _, hu0, _, _, rfl⟩
  have hro_rem : m_rem.inter ro.mem = ∅ :=
    Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
      Tls13Enc.mem_inter_empty_iff.mp hdisj k (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
  -- 1. bssl_session_init(out_sess)
  refine FC.Head.head_wpRoInd_call rfl (hSessInit _ _ _ _ ?_)
  dsimp only [bsslSessionInitSpec, vals, Arg.val]
  rw [ite_eq_right hvalid.1]
  refine ⟨Eq m_rem, hvalid, hm_eq, fun m1 hm1 => ?_⟩
  have hdisj1 : m1.inter ro.mem = ∅ :=
    inter_ro_empty_of_sep hro_rem
      (by have := bytes_At_to_region (BSSL_SSL_SESSION.toBytes_length zeroSession) hm1; fperm this)
      hro_sess
  -- 2. stackalloc `size_t psk_len = 0`
  refine FC.Head.head_wpRoInd_stackalloc_direct (size := 8) (align := 8)
    ⟨by decide, by decide, by decide⟩
    fun pPl bsL _ hbsL hroL m2 hm2 dPl hdPl => ?_
  have hpPlNz : pPl ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hroL
  have hdisj2 : m2.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj1 hm2 hroL
  have hroPl : ∀ ma, region pPl 8 ma → ma.inter ro.mem = ∅ := by
    rintro ma ⟨b, hb, rfl⟩; exact bytes_inter_ro_same_len hroL (by omega)
  dsimp only [bytes] at hm2
  obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl
    (sep_mono (fun _ h => ⟨bsL, by rw [hbsL]; rfl, h.symm⟩)
      (by fperm hm2 : (Eq (bsL.At pPl) ⋆ _) m2))
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m3 _ hm3 hdisj3
      change (cell64 pPl 0#64 ⋆ Eq m1) m3 at hm3
      have hm3_all : (Eq (zeroSession.At sessPtr) ⋆ cell64 pPl 0#64 ⋆ Eq m_rem) m3 := by
        have h1 := sep_mono_r (fun _ heq => heq ▸ hm1) hm3; fperm h1
      rw [zeroSession_split_cells] at hm3_all
      have hdlLe48 : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
      rw [replicate_split_sep (sessPtr + 16#64) c.hash.digestLen 48 hdlLe48] at hm3_all
      have hm3_secReg : (region (sessPtr + 16#64) c.hash.digestLen ⋆ region pPl 8 ⋆
          (cell (t := i16) sessPtr 0#16 ⋆ cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
           cell (t := i8) (sessPtr + 4#64) 0#8 ⋆ cell (t := i8) (sessPtr + 5#64) 0#8 ⋆
           cell (t := i8) (sessPtr + 6#64) 0#8 ⋆ cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
           cell (t := i32) (sessPtr + 8#64) 0#32 ⋆ cell (t := i32) (sessPtr + 12#64) 0#32 ⋆
           Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
             (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
           Eq ((List.replicate 16 (0 : UInt8)).At (sessPtr + 64#64)) ⋆
           Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64)) ⋆ Eq m_rem)) m3 := by
        have h1 := bytes_At_to_region (n := c.hash.digestLen) List.length_replicate
          (by fperm hm3_all :
            (Eq ((List.replicate c.hash.digestLen 0).At (sessPtr + 16#64)) ⋆ _) m3)
        have h2 := cell64_eq_region_8 (by fperm h1 : (cell64 pPl 0#64 ⋆ _) m3)
        fperm h2
      -- 3. bssl_tls13_derive_session_psk
      refine FC.Head.head_wpRoInd_call rfl (hDerivePsk _ _ _ _ ?_)
      dsimp only [bsslTls13DeriveSessionPskSpec, withZeroOutLen, vals, Arg.val]
      rw [bv64_signExtend_zero, BitVec.add_zero, ite_eq_right hpPlNz]
      obtain ⟨mFr3, hm3_plEq, hFr3⟩ := sep_eq_rem_intro
        (by fperm hm3_secReg : (region pPl 8 ⋆ _) m3)
      refine ⟨Eq mFr3, hm3_plEq, fun m4 hm4_eq => ?_⟩
      have hm4 := sep_eq_rem_elim hm4_eq hFr3
      have hdisj4 : m4.inter ro.mem = ∅ := by
        rcases sep_iff.mp hm3_plEq with ⟨_, _, hu3, _, _, rfl⟩
        have hroFr3 : mFr3.inter ro.mem = ∅ :=
          Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
            Tls13Enc.mem_inter_empty_iff.mp hdisj3 k (hu3 ▸ mem_union_iff.mpr (Or.inr hk))
        exact inter_ro_empty_of_sep hroFr3 (by have := cell64_eq_region_8 hm4_eq; fperm this) hroPl
      rw [hcid]; dsimp only
      have hsecNz : sessPtr + 16#64 ≠ 0#64 := sessionPtrValid_add_ne_null hvalid (by decide)
      rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | h1 | h1 | ⟨h1, h2⟩
                           · exact hrmNz h1
                           · exact hsecNz h1
                           · exact hpPlNz h1
                           · omega
                           · exact hnonceNz h1 h2)]
      let FrDerive : Mem 64 → Prop :=
        cell (t := i16) sessPtr 0#16 ⋆ cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
        cell (t := i8) (sessPtr + 4#64) 0#8 ⋆ cell (t := i8) (sessPtr + 5#64) 0#8 ⋆
        cell (t := i8) (sessPtr + 6#64) 0#8 ⋆ cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
        cell (t := i32) (sessPtr + 8#64) 0#32 ⋆ cell (t := i32) (sessPtr + 12#64) 0#32 ⋆
        Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
          (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
        Eq ((List.replicate 16 (0 : UInt8)).At (sessPtr + 64#64)) ⋆
        Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64))
      have hbrOfFr : ∀ {p : BitVec 64} {bs : List UInt8},
          FrameBytesReadable ro m R p bs → BytesReadable ro m4 p bs := by
        intro p bs hfr
        rcases hfr with hram | ⟨_, R_ro, hroM⟩
        · left
          obtain ⟨R', hR'⟩ := hram m_rem hRm
          have h1 : (Eq m_rem ⋆ (cell64 pPl 0#64 ⋆
              region (sessPtr + 16#64) c.hash.digestLen ⋆ FrDerive)) m4 := by
            dsimp only [FrDerive]; fperm hm4
          rcases sep_iff.mp h1 with ⟨_, mo, hu, hd, rfl, _⟩
          have h2 : ((Eq (bs.At p) ⋆ R') ⋆ Eq mo) m4 := sep_iff.mpr ⟨m_rem, mo, hu, hd, hR', rfl⟩
          exact ⟨R' ⋆ Eq mo, by fperm h2⟩
        · exact Or.inr ⟨hdisj4, R_ro, hroM⟩
      refine ⟨rmBs, nonceBs, FrDerive ⋆ Eq m_rem, hdisj4, hrmL, hnl,
        by dsimp only [FrDerive]; fperm hm4,
        hbrOfFr hfrRm, hbrOfFr hfrNonce, fun m5 hm5 => ?_⟩
      dsimp only [FrDerive] at hm5
      let psk := deriveSessionPsk (pmKdf c.hash) rmBs nonceBs
      have hpskL : psk.length = c.hash.digestLen :=
        c.hash.hkdfExpand_length _ _ _ (by cases c.hash <;> decide)
      -- Step past `dOk != 0`, write `cipher_id`, `ticket_lifetime`, `ticket_age_add`, `nonce_len`
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          rename_i m6 hm6
          rw [replicate_split_sep (sessPtr + 64#64) nlenBv.toNat 16 hnLe] at hm6
          -- Join after `if (nlen > 0) memcpy nonce`
          refine FC.Head.wpRoInd_join_group
            (fun (_ : Tup Val []) m_in =>
              (cell (t := i16) sessPtr cid ⋆
               cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
               cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
               cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
               cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
               cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
               cell (t := i32) (sessPtr + 8#64) lifetime ⋆
               cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
               Eq (psk.At (sessPtr + 16#64)) ⋆
               Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                 (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
               Eq (nonceBs.At (sessPtr + 64#64)) ⋆
               Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                 (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
               Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64)) ⋆
               cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ Eq m_rem) m_in) ?_ ?_
          · rintro _ ⟨⟩ m7 hm7
            rw [replicate_split_sep (sessPtr + 80#64) tlenBv.toNat 256 htLe] at hm7
            -- Write `ticket_len`, `bssl_memcpy_u8(&ticket[0], ticket_ptr, tlen)`
            sym =>
              fsteps_nogrp; ftactic =>
                rename_i m8 hm8
                have hm8_tkReg : (region (sessPtr + 80#64) tlenBv.toNat ⋆
                    (cell (t := i16) sessPtr cid ⋆
                     cell (t := i16) (sessPtr + 2#64) (BitVec.setWidth 16 tlenBv) ⋆
                     cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                     cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
                     cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                     cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                     cell (t := i32) (sessPtr + 8#64) lifetime ⋆
                     cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
                     Eq (psk.At (sessPtr + 16#64)) ⋆
                     Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                       (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                     Eq (nonceBs.At (sessPtr + 64#64)) ⋆
                     Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                       (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
                     Eq ((List.replicate (256 - tlenBv.toNat) (0 : UInt8)).At
                       (sessPtr + 80#64 + BitVec.ofNat 64 tlenBv.toNat)) ⋆
                     cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ Eq m_rem)) m8 := by
                  have h1 := bytes_At_to_region (n := tlenBv.toNat) List.length_replicate
                    (by fperm hm8 :
                      (Eq ((List.replicate tlenBv.toNat 0).At (sessPtr + 80#64)) ⋆ _) m8)
                  fperm h1
                have hdisj8 : m8.inter ro.mem = ∅ := by
                  have hreg8 := sess_cells_to_region_336 (sessPtr := sessPtr)
                    (ks := c.hash.digestLen) (kn := nlenBv.toNat) (kt := tlenBv.toNat)
                    hpskL List.length_replicate (by cases c.hash <;> decide)
                    hnl List.length_replicate hnLe
                    List.length_replicate List.length_replicate htLe
                    (by fperm hm8)
                  have hreg8' := cell64_eq_region_8
                    (by fperm hreg8 : (cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ _) m8)
                  exact nst_disj_from_reg hro_sess hroPl hro_rem (by fperm hreg8')
                refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
                dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                right; right; rw [bv64_signExtend_zero, BitVec.add_zero]
                let R_tk : Mem 64 → Prop :=
                  cell (t := i16) sessPtr cid ⋆
                  cell (t := i16) (sessPtr + 2#64) (BitVec.setWidth 16 tlenBv) ⋆
                  cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                  cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
                  cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                  cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                  cell (t := i32) (sessPtr + 8#64) lifetime ⋆
                  cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
                  Eq (psk.At (sessPtr + 16#64)) ⋆
                  Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                    (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                  Eq (nonceBs.At (sessPtr + 64#64)) ⋆
                  Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                    (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
                  Eq ((List.replicate (256 - tlenBv.toNat) (0 : UInt8)).At
                    (sessPtr + 80#64 + BitVec.ofNat 64 tlenBv.toNat)) ⋆
                  cell64 pPl (BitVec.ofNat 64 c.hash.digestLen)
                have htkSrc :
                    (∀ mr, (Eq m_rem ⋆ R_tk) mr → ∃ R', (Eq (ticketBs.At ticketPtr) ⋆ R') mr) ∨
                    (m8.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (ticketBs.At ticketPtr) ⋆ R_ro) ro.mem) := by
                  rcases hfrTicket with hram | ⟨_, R_ro, hroM⟩
                  · left; intro mr hmr
                    rcases sep_iff.mp hmr with ⟨_, mo, hu, hd, rfl, _⟩
                    obtain ⟨R', hR'⟩ := hram m_rem hRm
                    have hcomb : ((Eq (ticketBs.At ticketPtr) ⋆ R') ⋆ Eq mo) mr :=
                      sep_iff.mpr ⟨m_rem, mo, hu, hd, hR', rfl⟩
                    exact ⟨R' ⋆ Eq mo, by fperm hcomb⟩
                  · exact Or.inr ⟨hdisj8, R_ro, hroM⟩
                refine ⟨ticketBs, Eq m_rem ⋆ R_tk, htl,
                  by dsimp only [R_tk]; fperm hm8_tkReg, htkSrc, fun m9 hm9 => ?_⟩
                dsimp only [R_tk] at hm9
                have hldPl9 : loadVal (roLoadMem ro.mem m9) i64 pPl =
                    some (BitVec.ofNat 64 c.hash.digestLen) := by
                  have h1 : (cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆
                      (Eq (ticketBs.At (sessPtr + 80#64)) ⋆ Eq m_rem ⋆
                       cell (t := i16) sessPtr cid ⋆
                       cell (t := i16) (sessPtr + 2#64) (BitVec.setWidth 16 tlenBv) ⋆
                       cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                       cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
                       cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                       cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                       cell (t := i32) (sessPtr + 8#64) lifetime ⋆
                       cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
                       Eq (psk.At (sessPtr + 16#64)) ⋆
                       Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                         (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                       Eq (nonceBs.At (sessPtr + 64#64)) ⋆
                       Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                         (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
                       Eq ((List.replicate (256 - tlenBv.toNat) (0 : UInt8)).At
                         (sessPtr + 80#64 + BitVec.ofNat 64 tlenBv.toNat)))) m9 := by fperm hm9
                  unfold cell64 at h1
                  have h2 := loadVal_toBytes_bits (n := 64) (a := pPl)
                    (x := (BitVec.ofNat 64 c.hash.digestLen).toInt) (by decide) h1
                  rw [BitVec.ofInt_toInt] at h2; exact loadVal_roLoadMem_of_mem h2
                sym => fsteps; tactic =>
                  rename_i m10 hm10
                  have htr8 : BitVec.setWidth 8 (BitVec.ofNat 64 c.hash.digestLen) =
                      BitVec.ofNat 8 c.hash.digestLen := by cases c.hash <;> decide
                  have ht16 : BitVec.setWidth 16 tlenBv = BitVec.ofNat 16 tlenBv.toNat := by
                    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
                  rw [htr8, ht16] at hm10
                  have hregPl := cell64_eq_region_8
                    (by fperm hm10 : (cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ _) m10)
                  have hmg := sess_populated_At (sessPtr := sessPtr) (cid := cid)
                    (lifetime := lifetime) (ageAdd := ageAdd) (nlen := nlenBv.toNat)
                    (tlen := tlenBv.toNat) (c := c) (psk := psk) (nonce := nonceBs)
                    (ticket := ticketBs) (F := region pPl 8 ⋆ Eq m_rem)
                    hpskL hnl htl hnLe htLe (by fperm hregPl)
                  dsimp only at hmg
                  obtain ⟨mf, hmf, hRf⟩ := pop_stack_1
                    (by fperm hmg : (region pPl 8 ⋆ _) m10)
                  have hFinal := sep_eq_rem_elim (by fperm hRf : (_ ⋆ Eq m_rem) mf) hRm
                  exact ⟨mf, hmf, hQ mf hFinal⟩
          · -- Entry of `if (nlen > 0) memcpy nonce`
            intro Jn hJn
            have hn8Eq : BitVec.setWidth 8 nlenBv = BitVec.ofNat 8 nlenBv.toNat := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
            rw [hn8Eq] at hm6
            by_cases hn0 : nlenBv = 0#64
            · subst hn0
              have hnil : nonceBs = [] := List.eq_nil_of_length_eq_zero (by simpa using hnl)
              subst hnil
              sym => fsteps; tactic =>
                simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.replicate_zero] at hm6 ⊢
                fperm hm6
            · have hnPos : 0 < nlenBv.toNat :=
                Nat.pos_of_ne_zero fun h => hn0 (BitVec.eq_of_toNat_eq (by simpa using h))
              have hult : BitVec.ult 0#64 nlenBv = true := by
                rw [BitVec.ult]; exact decide_eq_true hnPos
              have hm6_ncReg : (region (sessPtr + 64#64) nlenBv.toNat ⋆
                  (cell (t := i16) sessPtr cid ⋆
                   cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
                   cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                   cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
                   cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                   cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                   cell (t := i32) (sessPtr + 8#64) lifetime ⋆
                   cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
                   Eq (psk.At (sessPtr + 16#64)) ⋆
                   Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                     (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                   Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                     (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
                   Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64)) ⋆
                   cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ Eq m_rem)) m6 := by
                have h1 := bytes_At_to_region (n := nlenBv.toNat) List.length_replicate
                  (by fperm hm6 :
                    (Eq ((List.replicate nlenBv.toNat 0).At (sessPtr + 64#64)) ⋆ _) m6)
                fperm h1
              have hdisj6 : m6.inter ro.mem = ∅ := by
                have hm6_sp := hm6
                rw [replicate_split_sep (sessPtr + 80#64) 0 256 (by decide)] at hm6_sp
                have hreg6 := sess_cells_to_region_336 (sessPtr := sessPtr)
                  (ks := c.hash.digestLen) (kn := nlenBv.toNat) (kt := 0)
                  hpskL List.length_replicate (by cases c.hash <;> decide)
                  List.length_replicate List.length_replicate hnLe
                  List.length_replicate List.length_replicate (by decide)
                  (by fperm hm6_sp)
                have hreg6' := cell64_eq_region_8
                  (by fperm hreg6 : (cell64 pPl (BitVec.ofNat 64 c.hash.digestLen) ⋆ _) m6)
                exact nst_disj_from_reg hro_sess hroPl hro_rem (by fperm hreg6')
              sym =>
                fsteps_nogrp; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
                  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                  right; right; rw [bv64_signExtend_zero, BitVec.add_zero]
                  let R_nc : Mem 64 → Prop :=
                    cell (t := i16) sessPtr cid ⋆
                    cell (t := i16) (sessPtr + 2#64) 0#16 ⋆
                    cell (t := i8) (sessPtr + 4#64) 0#8 ⋆
                    cell (t := i8) (sessPtr + 5#64) (BitVec.ofNat 8 nlenBv.toNat) ⋆
                    cell (t := i8) (sessPtr + 6#64) 0#8 ⋆
                    cell (t := i8) (sessPtr + 7#64) 0#8 ⋆
                    cell (t := i32) (sessPtr + 8#64) lifetime ⋆
                    cell (t := i32) (sessPtr + 12#64) ageAdd ⋆
                    Eq (psk.At (sessPtr + 16#64)) ⋆
                    Eq ((List.replicate (48 - c.hash.digestLen) (0 : UInt8)).At
                      (sessPtr + 16#64 + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                    Eq ((List.replicate (16 - nlenBv.toNat) (0 : UInt8)).At
                      (sessPtr + 64#64 + BitVec.ofNat 64 nlenBv.toNat)) ⋆
                    Eq ((List.replicate 256 (0 : UInt8)).At (sessPtr + 80#64)) ⋆
                    cell64 pPl (BitVec.ofNat 64 c.hash.digestLen)
                  have hncSrc :
                      (∀ mr, (Eq m_rem ⋆ R_nc) mr → ∃ R', (Eq (nonceBs.At noncePtr) ⋆ R') mr) ∨
                      (m6.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (nonceBs.At noncePtr) ⋆ R_ro) ro.mem) := by
                    rcases hfrNonce with hram | ⟨_, R_ro, hroM⟩
                    · left; intro mr hmr
                      rcases sep_iff.mp hmr with ⟨_, mo, hu, hd, rfl, _⟩
                      obtain ⟨R', hR'⟩ := hram m_rem hRm
                      have hcomb : ((Eq (nonceBs.At noncePtr) ⋆ R') ⋆ Eq mo) mr :=
                        sep_iff.mpr ⟨m_rem, mo, hu, hd, hR', rfl⟩
                      exact ⟨R' ⋆ Eq mo, by fperm hcomb⟩
                    · exact Or.inr ⟨hdisj6, R_ro, hroM⟩
                  refine ⟨nonceBs, Eq m_rem ⋆ R_nc, hnl,
                    by dsimp only [R_nc]; fperm hm6_ncReg, hncSrc, fun m6b hm6b => ?_⟩
                  dsimp only [R_nc] at hm6b
                  sym => fsteps; tactic => fperm hm6b

private theorem nst_decode_ne4_none {msgBs : List UInt8} (hmt4 : msgBs.getD 0 0 ≠ 4) :
    RfcNewSessionTicket.decodeMessage msgBs = none := by
  unfold RfcNewSessionTicket.decodeMessage HandshakeMessage.decode
  cases hms : msgBs with
  | nil => rfl
  | cons mt r1 =>
    rw [hms] at hmt4
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hmt4
    cases r1 with
    | nil => rfl
    | cons l0 r2 => cases r2 with
      | nil => rfl
      | cons l1 r3 => cases r3 with
        | nil => rfl
        | cons l2 rest =>
          dsimp only
          cases hty : HandshakeType.ofUInt8? mt with
          | none => rfl
          | some ty =>
            by_cases hnt : ty = .new_session_ticket
            · subst hnt; exfalso
              have hmtEq4 : mt = 4 := by
                revert hty; unfold HandshakeType.ofUInt8?
                split <;> intro h <;> (try cases h) <;> rfl
              exact hmt4 hmtEq4
            · by_cases hlen : rest.length = l0.toNat * 65536 + l1.toNat * 256 + l2.toNat
              · rw [beq_iff_eq.mpr hlen]; simp only [↓reduceIte, beq_eq_false_iff_ne.mpr hnt,
                  Bool.false_eq_true]
              · rw [beq_eq_false_iff_ne.mpr hlen]; rfl

private theorem nst_decode_u32_4 {msgBs : List UInt8} {off : Nat}
    (hfit : off + 4 ≤ msgBs.length) :
    decodeU32BE ((msgBs.drop off).take 4) =
      some (UInt32.ofBitVec (pmReadU32Bv (msgBs.getD off 0) (msgBs.getD (off + 1) 0)
        (msgBs.getD (off + 2) 0) (msgBs.getD (off + 3) 0))) := by
  have htk : (msgBs.drop off).take 4 =
      [msgBs.getD off 0, msgBs.getD (off + 1) 0,
       msgBs.getD (off + 2) 0, msgBs.getD (off + 3) 0] := by
    simp only [List.getD, List.getElem?_eq_getElem (by omega : off < msgBs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < msgBs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < msgBs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < msgBs.length), Option.getD_some]
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [htk]; dsimp only [decodeU32BE]; congr 1
  have h0 : (msgBs.getD off 0).toNat < 256 := (msgBs.getD off 0).toBitVec.isLt
  have h1 : (msgBs.getD (off + 1) 0).toNat < 256 := (msgBs.getD (off + 1) 0).toBitVec.isLt
  have h2 : (msgBs.getD (off + 2) 0).toNat < 256 := (msgBs.getD (off + 2) 0).toBitVec.isLt
  have h3 : (msgBs.getD (off + 3) 0).toNat < 256 := (msgBs.getD (off + 3) 0).toBitVec.isLt
  have hlt : (msgBs.getD off 0).toNat * 16777216 + (msgBs.getD (off + 1) 0).toNat * 65536 +
      (msgBs.getD (off + 2) 0).toNat * 256 + (msgBs.getD (off + 3) 0).toNat < 2 ^ 32 := by
    omega
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat', pmReadU32Bv_toNat]
  exact Nat.mod_eq_of_lt hlt

private theorem nst_decode_unfold1 {msgBs : List UInt8}
    (hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 :: msgBs.getD 3 0 :: msgBs.drop 4)
    (hblEq : 4 + cwReadU24Nat msgBs 1 = msgBs.length) (hblGe13 : 13 ≤ cwReadU24Nat msgBs 1) :
    let lifeBv := pmReadU32Bv (msgBs.getD 4 0) (msgBs.getD 5 0) (msgBs.getD 6 0) (msgBs.getD 7 0)
    let ageBv := pmReadU32Bv (msgBs.getD 8 0) (msgBs.getD 9 0) (msgBs.getD 10 0) (msgBs.getD 11 0)
    let nlen := (msgBs.getD 12 0).toNat
    RfcNewSessionTicket.decodeMessage msgBs =
      if nlen + 2 > (msgBs.drop 13).length then none
      else
        let rest2 := msgBs.drop (13 + nlen)
        match rest2 with
        | tHi :: tLo :: rest3 =>
          let tLen := tHi.toNat * 256 + tLo.toNat
          if tLen == 0 || tLen + 2 > rest3.length then none
          else
            let rest4 := rest3.drop tLen
            match rest4 with
            | eHi :: eLo :: extBytes =>
              let eLen := eHi.toNat * 256 + eLo.toNat
              if extBytes.length != eLen then none
              else
                (decodeExtensions extBytes).map fun exts =>
                  { ticket_lifetime := UInt32.ofBitVec lifeBv
                    ticket_age_add := UInt32.ofBitVec ageBv
                    ticket_nonce := (msgBs.drop 13).take nlen
                    ticket := rest3.take tLen
                    extensions := exts }
            | _ => none
        | _ => none := by
  intro lifeBv ageBv nlen
  dsimp only [cwReadU24Nat] at hblEq hblGe13
  rw [show (1 + 1 : Nat) = 2 from rfl, show (1 + 2 : Nat) = 3 from rfl] at hblEq hblGe13
  have hdlB : (msgBs.drop 4).length =
      (msgBs.getD 1 0).toNat * 65536 + (msgBs.getD 2 0).toNat * 256 + (msgBs.getD 3 0).toNat := by
    rw [List.length_drop]; omega
  have hml4 : 4 ≤ msgBs.length := by rw [hmsgCons]; simp
  unfold RfcNewSessionTicket.decodeMessage HandshakeMessage.decode
  conv => lhs; rw [hmsgCons]
  dsimp only [HandshakeType.ofUInt8?]
  rw [beq_iff_eq.mpr hdlB]; simp only [beq_self_eq_true, ↓reduceIte]
  unfold RfcNewSessionTicket.decodeBody
  rw [ite_eq_right (by rw [List.length_drop]; omega : ¬ (msgBs.drop 4).length < 13),
    nst_decode_u32_4 (off := 4) (by omega), List.drop_drop,
    nst_decode_u32_4 (off := 8) (by omega)]
  dsimp only; rw [List.drop_drop]
  have h12c : msgBs.drop 12 = msgBs.getD 12 0 :: msgBs.drop 13 := by
    rw [List.drop_eq_getElem_cons (by omega : 12 < msgBs.length)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 12 < msgBs.length)]
  rw [h12c]; dsimp only; rw [List.drop_drop]; rfl

private theorem nst_decode_lt4_none {msgBs : List UInt8} (hlt : msgBs.length < 4) :
    RfcNewSessionTicket.decodeMessage msgBs = none := by
  unfold RfcNewSessionTicket.decodeMessage HandshakeMessage.decode
  cases msgBs with
  | nil => rfl
  | cons _ r1 => cases r1 with
    | nil => rfl
    | cons _ r2 => cases r2 with
      | nil => rfl
      | cons _ r3 => cases r3 with
        | nil => rfl
        | cons _ _ => simp at hlt; omega

private theorem nst_decode_blen_bad_none {msgBs : List UInt8}
    (hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 :: msgBs.getD 3 0 :: msgBs.drop 4)
    (hblBad : 4 + cwReadU24Nat msgBs 1 ≠ msgBs.length ∨ cwReadU24Nat msgBs 1 < 13) :
    RfcNewSessionTicket.decodeMessage msgBs = none := by
  have hml4 : 4 ≤ msgBs.length := by rw [hmsgCons]; simp
  unfold RfcNewSessionTicket.decodeMessage HandshakeMessage.decode
  rw [hmsgCons]; dsimp only [HandshakeType.ofUInt8?, beq_self_eq_true]
  by_cases heq : (msgBs.drop 4).length =
      (msgBs.getD 1 0).toNat * 65536 + (msgBs.getD 2 0).toNat * 256 + (msgBs.getD 3 0).toNat
  · have hlt13 : (msgBs.drop 4).length < 13 := by
      rcases hblBad with hne | hlt
      · exfalso; rw [List.length_drop] at heq
        dsimp only [cwReadU24Nat] at hne
        rw [show (1 + 1 : Nat) = 2 from rfl, show (1 + 2 : Nat) = 3 from rfl] at hne; omega
      · dsimp only [cwReadU24Nat] at hlt
        rw [show (1 + 1 : Nat) = 2 from rfl, show (1 + 2 : Nat) = 3 from rfl] at hlt; omega
    rw [beq_iff_eq.mpr heq]; simp only [↓reduceIte]
    unfold RfcNewSessionTicket.decodeBody
    rw [ite_eq_left hlt13]; rfl
  · rw [beq_eq_false_iff_ne.mpr heq]; rfl

private theorem nst_decode_tlen_bad_none {msgBs : List UInt8}
    (hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 :: msgBs.getD 3 0 :: msgBs.drop 4)
    (hblEq : 4 + cwReadU24Nat msgBs 1 = msgBs.length) (hge13 : 13 ≤ cwReadU24Nat msgBs 1)
    (hnFit : 13 + (msgBs.getD 12 0).toNat + 2 ≤ msgBs.length)
    (htBad : cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) = 0 ∨
      15 + (msgBs.getD 12 0).toNat + cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) + 2 >
        msgBs.length) :
    RfcNewSessionTicket.decodeMessage msgBs = none := by
  let nlen := (msgBs.getD 12 0).toNat
  let tlen := cwReadU16Nat msgBs (13 + nlen)
  have htBad' : tlen = 0 ∨ 15 + nlen + tlen + 2 > msgBs.length := htBad
  have hdec1 := nst_decode_unfold1 hmsgCons hblEq hge13
  have hrest2 : msgBs.drop (13 + nlen) =
      msgBs.getD (13 + nlen) 0 :: msgBs.getD (13 + nlen + 1) 0 :: msgBs.drop (15 + nlen) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 13 + nlen + 1 + 1 = 15 + nlen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 13 + nlen < msgBs.length),
      List.getElem?_eq_getElem (by omega : 13 + nlen + 1 < msgBs.length)]
  rw [hdec1, ite_eq_right (by rw [List.length_drop]; omega), hrest2]; dsimp only
  have hcond : (((msgBs.getD (13 + nlen) 0).toNat * 256 +
      (msgBs.getD (13 + nlen + 1) 0).toNat) == 0 ||
      decide (((msgBs.getD (13 + nlen) 0).toNat * 256 +
        (msgBs.getD (13 + nlen + 1) 0).toNat) + 2 > (msgBs.drop (15 + nlen)).length)) = true := by
    rw [List.length_drop]; dsimp only [tlen, cwReadU16Nat] at htBad'
    rcases htBad' with h0 | hgt
    · rw [h0]; rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; right; omega
  rw [hcond]; rfl

private theorem nst_decode_elen_ne_none {msgBs : List UInt8}
    (hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 :: msgBs.getD 3 0 :: msgBs.drop 4)
    (hblEq : 4 + cwReadU24Nat msgBs 1 = msgBs.length) (hge13 : 13 ≤ cwReadU24Nat msgBs 1)
    (hnFit : 13 + (msgBs.getD 12 0).toNat + 2 ≤ msgBs.length)
    (htNz : cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) ≠ 0)
    (htFit : 15 + (msgBs.getD 12 0).toNat +
      cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) + 2 ≤ msgBs.length)
    (heNe : 17 + (msgBs.getD 12 0).toNat +
      cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) +
      cwReadU16Nat msgBs (15 + (msgBs.getD 12 0).toNat +
        cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat)) ≠ msgBs.length) :
    RfcNewSessionTicket.decodeMessage msgBs = none := by
  let nlen := (msgBs.getD 12 0).toNat
  let tlen := cwReadU16Nat msgBs (13 + nlen)
  let elen := cwReadU16Nat msgBs (15 + nlen + tlen)
  have htNz' : tlen ≠ 0 := htNz
  have htFit' : 15 + nlen + tlen + 2 ≤ msgBs.length := htFit
  have heNe' : 17 + nlen + tlen + elen ≠ msgBs.length := heNe
  have hdec1 := nst_decode_unfold1 hmsgCons hblEq hge13
  have hrest2 : msgBs.drop (13 + nlen) =
      msgBs.getD (13 + nlen) 0 :: msgBs.getD (13 + nlen + 1) 0 :: msgBs.drop (15 + nlen) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 13 + nlen + 1 + 1 = 15 + nlen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 13 + nlen < msgBs.length),
      List.getElem?_eq_getElem (by omega : 13 + nlen + 1 < msgBs.length)]
  have hrest4 : msgBs.drop (15 + nlen + tlen) =
      msgBs.getD (15 + nlen + tlen) 0 :: msgBs.getD (15 + nlen + tlen + 1) 0 ::
      msgBs.drop (17 + nlen + tlen) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 15 + nlen + tlen + 1 + 1 = 17 + nlen + tlen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 15 + nlen + tlen < msgBs.length),
      List.getElem?_eq_getElem (by omega : 15 + nlen + tlen + 1 < msgBs.length)]
  have htCondF : (((msgBs.getD (13 + nlen) 0).toNat * 256 +
      (msgBs.getD (13 + nlen + 1) 0).toNat) == 0 ||
      decide (((msgBs.getD (13 + nlen) 0).toNat * 256 +
        (msgBs.getD (13 + nlen + 1) 0).toNat) + 2 > (msgBs.drop (15 + nlen)).length)) = false := by
    rw [List.length_drop]; dsimp only [tlen, cwReadU16Nat] at htNz' htFit'
    rw [beq_eq_false_iff_ne.mpr htNz', decide_eq_false (by omega)]; rfl
  have htDropEq : (msgBs.drop (15 + nlen)).drop
      ((msgBs.getD (13 + nlen) 0).toNat * 256 + (msgBs.getD (13 + nlen + 1) 0).toNat) =
      msgBs.drop (15 + nlen + tlen) := by rw [List.drop_drop]; rfl
  rw [hdec1, ite_eq_right (by rw [List.length_drop]; omega), hrest2]; dsimp only
  rw [htCondF]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htDropEq, hrest4]; dsimp only
  rw [show ((msgBs.drop (17 + nlen + tlen)).length !=
      ((msgBs.getD (15 + nlen + tlen) 0).toNat * 256 +
        (msgBs.getD (15 + nlen + tlen + 1) 0).toNat)) = true by
    rw [List.length_drop]
    change (msgBs.length - (17 + nlen + tlen) != elen) = true
    simp only [bne_iff_ne]; omega]
  rfl

private theorem nst_decode_unfold2 {msgBs : List UInt8}
    (hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 :: msgBs.getD 3 0 :: msgBs.drop 4)
    (hblEq : 4 + cwReadU24Nat msgBs 1 = msgBs.length) (hge13 : 13 ≤ cwReadU24Nat msgBs 1)
    (hnFit : 13 + (msgBs.getD 12 0).toNat + 2 ≤ msgBs.length)
    (htNz : cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) ≠ 0)
    (htFit : 15 + (msgBs.getD 12 0).toNat +
      cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) + 2 ≤ msgBs.length)
    (heEq : 17 + (msgBs.getD 12 0).toNat +
      cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat) +
      cwReadU16Nat msgBs (15 + (msgBs.getD 12 0).toNat +
        cwReadU16Nat msgBs (13 + (msgBs.getD 12 0).toNat)) = msgBs.length) :
    let nlen := (msgBs.getD 12 0).toNat
    let tlen := cwReadU16Nat msgBs (13 + nlen)
    let lifeBv := pmReadU32Bv (msgBs.getD 4 0) (msgBs.getD 5 0) (msgBs.getD 6 0) (msgBs.getD 7 0)
    let ageBv := pmReadU32Bv (msgBs.getD 8 0) (msgBs.getD 9 0) (msgBs.getD 10 0) (msgBs.getD 11 0)
    RfcNewSessionTicket.decodeMessage msgBs =
      (decodeExtensions (msgBs.drop (17 + nlen + tlen))).map fun exts =>
        { ticket_lifetime := UInt32.ofBitVec lifeBv
          ticket_age_add := UInt32.ofBitVec ageBv
          ticket_nonce := (msgBs.drop 13).take nlen
          ticket := (msgBs.drop (15 + nlen)).take tlen
          extensions := exts } := by
  intro nlen tlen lifeBv ageBv
  let elen := cwReadU16Nat msgBs (15 + nlen + tlen)
  have htNz' : tlen ≠ 0 := htNz
  have htFit' : 15 + nlen + tlen + 2 ≤ msgBs.length := htFit
  have heEq' : 17 + nlen + tlen + elen = msgBs.length := heEq
  have hdec1 := nst_decode_unfold1 hmsgCons hblEq hge13
  have hrest2 : msgBs.drop (13 + nlen) =
      msgBs.getD (13 + nlen) 0 :: msgBs.getD (13 + nlen + 1) 0 :: msgBs.drop (15 + nlen) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 13 + nlen + 1 + 1 = 15 + nlen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 13 + nlen < msgBs.length),
      List.getElem?_eq_getElem (by omega : 13 + nlen + 1 < msgBs.length)]
  have hrest4 : msgBs.drop (15 + nlen + tlen) =
      msgBs.getD (15 + nlen + tlen) 0 :: msgBs.getD (15 + nlen + tlen + 1) 0 ::
      msgBs.drop (17 + nlen + tlen) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show 15 + nlen + tlen + 1 + 1 = 17 + nlen + tlen by omega]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 15 + nlen + tlen < msgBs.length),
      List.getElem?_eq_getElem (by omega : 15 + nlen + tlen + 1 < msgBs.length)]
  have htCondF : (((msgBs.getD (13 + nlen) 0).toNat * 256 +
      (msgBs.getD (13 + nlen + 1) 0).toNat) == 0 ||
      decide (((msgBs.getD (13 + nlen) 0).toNat * 256 +
        (msgBs.getD (13 + nlen + 1) 0).toNat) + 2 > (msgBs.drop (15 + nlen)).length)) = false := by
    rw [List.length_drop]; dsimp only [tlen, cwReadU16Nat] at htNz' htFit'
    rw [beq_eq_false_iff_ne.mpr htNz', decide_eq_false (by omega)]; rfl
  have htDropEq : (msgBs.drop (15 + nlen)).drop
      ((msgBs.getD (13 + nlen) 0).toNat * 256 + (msgBs.getD (13 + nlen + 1) 0).toNat) =
      msgBs.drop (15 + nlen + tlen) := by rw [List.drop_drop]; rfl
  rw [hdec1, ite_eq_right (by rw [List.length_drop]; omega), hrest2]; dsimp only
  rw [htCondF]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htDropEq, hrest4]; dsimp only
  rw [show ((msgBs.drop (17 + nlen + tlen)).length !=
      ((msgBs.getD (15 + nlen + tlen) 0).toNat * 256 +
        (msgBs.getD (15 + nlen + tlen + 1) 0).toNat)) = false by
    rw [List.length_drop]
    change (msgBs.length - (17 + nlen + tlen) != elen) = false
    simp only [bne_eq_false_iff_eq]; omega]
  rfl

-- preflight: allow-maxhb: RFC 8446 NewSessionTicket wire parsing and dup-ext WP proof
set_option maxHeartbeats 800000 in
/-- WP soundness proof for `bssl_tls13_parse_new_session_ticket`. -/
public theorem bssl_tls13_parse_new_session_ticket_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hU32 : Γ.Has "pm_read_u32" (pmReadU32Spec ro))
    (hValExts : Γ.Has "pm_validate_nst_exts" (pmValidateNstExtsSpec ro))
    (hSessInit : Γ.Has "bssl_session_init" bsslSessionInitSpec)
    (hDerivePsk : Γ.Has "bssl_tls13_derive_session_psk" (bsslTls13DeriveSessionPskSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, bsslTls13ParseNewSessionTicketSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_parse_new_session_ticket_body a m Q X := by
  rintro ⟨msgPtr, msgLen, cid, rmPtr, sessPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ParseNewSessionTicketSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_parse_new_session_ticket_body
  by_cases hbad0 : msgPtr = 0#64 ∨ rmPtr = 0#64 ∨ sessPtr = 0#64 ∨ (cipherIdToCipher? cid).isNone
  · rw [ite_eq_left hbad0] at hPre
    by_cases h1 : msgPtr = 0#64
    · subst h1; sym => fsteps
    · by_cases h2 : rmPtr = 0#64
      · subst h2; sym => fsteps
      · by_cases h3 : sessPtr = 0#64
        · subst h3; sym => fsteps
        · have hnone : cipherIdToCipher? cid = none := by
            rcases hbad0 with h | h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
            · cases hc : cipherIdToCipher? cid with
              | none => rfl
              | some _ => rw [hc] at h; simp at h
          sym => fsteps_nogrp; ftactic =>
            refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
            dsimp only [pmValidCipherSpec, vals, Arg.val]
            rw [ite_eq_right (cipherIdToCipher?_none_ne hnone)]; sym => fsteps
  · rw [ite_eq_right hbad0] at hPre
    rcases not_or.mp hbad0 with ⟨hmsgNz, hr1⟩
    rcases not_or.mp hr1 with ⟨hrmNz, hr2⟩
    rcases not_or.mp hr2 with ⟨hsessNz, _⟩
    rcases hPre with ⟨c, msgBs, rmBs, R, hcid, hml, hrmL, hmsgNoWrap, hvalid, hdisj,
      hmSess, hfrMsg, hfrRm, hMatch⟩
    have hmax : msgBs.length < 2 ^ 64 := hml ▸ msgLen.isLt
    have hbrMsg : BytesReadable ro m msgPtr msgBs := bytesReadable_of_frame hmSess hfrMsg
    have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
      rcases cipherIdToCipher?_some_cases hcid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hdecNone : RfcNewSessionTicket.decodeMessage msgBs = none →
        ∀ al : BitVec 32, (al = 10#32 ∨ al = 47#32 ∨ al = 50#32) → Q (-al, ()) m := by
      intro hn; rw [hn] at hMatch; exact hMatch
    sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        first | exact absurd ‹_› hmsgNz | exact absurd ‹_› hrmNz | exact absurd ‹_› hsessNz))
      ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]; rw [ite_eq_left hval]
        by_cases hlt4 : msgLen.toNat < 4
        · have hn : RfcNewSessionTicket.decodeMessage msgBs = none :=
            nst_decode_lt4_none (by omega)
          sym => fsteps_nogrp; all_goals tactic =>
            first
            | exact hn
            | exact Or.inr (Or.inr rfl)
            | exact hdecNone hn 50#32 (Or.inr (Or.inr rfl))
            | (exfalso; simp only [show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)
        · have hld0 : loadVal (roLoadMem ro.mem m) i8
              (msgPtr + BitVec.signExtend 64 (0 : Val i32)) =
              some (msgBs.getD 0 0).toBitVec := by
            rw [add_sext0]
            simpa using load_byte_getD_of_bytesReadable hbrMsg (off := 0) (by omega) hmax
          sym =>
            fsteps_nogrp
            all_goals (try (tactic =>
              (exfalso; simp only [show (4 : BitVec 64).toNat = 4 from rfl] at *; omega)))
            ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hld0 ?_
              by_cases hmt4 : msgBs.getD 0 0 ≠ 4
              · have hn : RfcNewSessionTicket.decodeMessage msgBs = none :=
                  nst_decode_ne4_none hmt4
                have hmtBv : (msgBs.getD 0 0).toBitVec ≠ 4#8 := fun h =>
                  hmt4 (UInt8.eq_of_toBitVec_eq h)
                sym => fsteps_nogrp; all_goals tactic =>
                  first
                  | exact hn
                  | exact Or.inl rfl
                  | exact hdecNone hn 10#32 (Or.inl rfl)
                  | (exfalso; apply hmtBv; bv_omega)
              · have hmtEq : (msgBs.getD 0 0).toBitVec = 4#8 := by
                  rw [Classical.not_not.mp hmt4]; rfl
                sym =>
                  fsteps_nogrp
                  all_goals (try (tactic => (exfalso; rw [hmtEq] at *; bv_omega)))
                  ftactic =>
                    refine call_pm_read_u24 hU24 hbrMsg (off := 1) (by omega) hmax
                      (by dsimp only [Arg.val]; rfl) ?_
                    obtain ⟨hblenZ, hblenLt⟩ := bv64_zext32_pmU24_lt msgBs 1
                    let blen := cwReadU24Nat msgBs 1
                    have hmsgCons : msgBs = 4 :: msgBs.getD 1 0 :: msgBs.getD 2 0 ::
                        msgBs.getD 3 0 :: msgBs.drop 4 := by
                      have h0 : 0 < msgBs.length := by omega
                      have h1 : 1 < msgBs.length := by omega
                      have h2 : 2 < msgBs.length := by omega
                      have h3 : 3 < msgBs.length := by omega
                      have h0v : msgBs[0] = 4 := by
                        have := Classical.not_not.mp hmt4
                        simpa [List.getD, List.getElem?_eq_getElem h0] using this
                      conv => lhs; rw [← List.drop_zero (l := msgBs),
                        List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
                        List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3, h0v]
                      simp only [List.getD, List.getElem?_eq_getElem h1,
                        List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some]
                    by_cases hblBad : 4 + blen ≠ msgLen.toNat ∨ blen < 13
                    · have hn : RfcNewSessionTicket.decodeMessage msgBs = none :=
                        nst_decode_blen_bad_none hmsgCons (by rw [hml]; exact hblBad)
                      sym => fsteps_nogrp; all_goals tactic =>
                        first
                        | exact hn
                        | exact Or.inr (Or.inr rfl)
                        | exact hdecNone hn 50#32 (Or.inr (Or.inr rfl))
                        | (exfalso; rcases hblBad with h | h
                           · apply h; rename_i hc1 hc2
                             have h1 := congrArg BitVec.toNat hc1
                             simp only [BitVec.toNat_add, hblenZ,
                               show (4 : BitVec 64).toNat = 4 from rfl] at h1
                             rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1
                           · simp only [hblenZ,
                               show (13 : BitVec 64).toNat = 13 from rfl] at *; omega)
                    · rcases not_or.mp hblBad with ⟨hblEq, hblGe13⟩
                      have hblEq' : 4 + blen = msgLen.toNat := Classical.not_not.mp hblEq
                      sym =>
                        fsteps_nogrp
                        all_goals (try (tactic =>
                          first
                          | (exfalso; rename_i hc; apply hc; apply BitVec.eq_of_toNat_eq
                             simp only [BitVec.toNat_add, hblenZ,
                               show (4 : BitVec 64).toNat = 4 from rfl]
                             rw [Nat.mod_eq_of_lt (by omega)]; exact hblEq')
                          | (exfalso; simp only [hblenZ,
                              show (13 : BitVec 64).toNat = 13 from rfl] at *; omega)))
                        ftactic =>
                          refine call_pm_read_u32 hU32 hbrMsg (off := 4) (by omega) hmax
                            (by dsimp only [Arg.val]; rfl) ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine call_pm_read_u32 hU32 hbrMsg (off := 8) (by omega) hmax
                              (by dsimp only [Arg.val]; rfl) ?_
                            have hld12 : loadVal (roLoadMem ro.mem m) i8 (msgPtr + 12#64) =
                                some (msgBs.getD 12 0).toBitVec :=
                              load_byte_getD_of_bytesReadable hbrMsg (off := 12) (by omega) hmax
                            let nlen := (msgBs.getD 12 0).toNat
                            have hnlenZ : (BitVec.setWidth 64 (msgBs.getD 12 0).toBitVec).toNat =
                                nlen := by rw [bv_zext_toNat (by decide : 8 ≤ 64)]; rfl
                            have hnlenLt : nlen < 256 := (msgBs.getD 12 0).toBitVec.isLt
                            let lifeBv := pmReadU32Bv (msgBs.getD 4 0) (msgBs.getD 5 0)
                              (msgBs.getD 6 0) (msgBs.getD 7 0)
                            let ageBv := pmReadU32Bv (msgBs.getD 8 0) (msgBs.getD 9 0)
                              (msgBs.getD 10 0) (msgBs.getD 11 0)
                            have hdecUnf1 := nst_decode_unfold1 hmsgCons
                              (by rw [hml]; exact hblEq') (by omega)
                            sym => fsteps_nogrp; ftactic =>
                              refine FC.Head.head_wpRoInd_load rfl hld12 ?_
                              by_cases hnOob : 13 + nlen + 2 > msgLen.toNat
                              · have hn : RfcNewSessionTicket.decodeMessage msgBs = none := by
                                  rw [hdecUnf1, ite_eq_left (by rw [List.length_drop, hml]; omega)]
                                sym => fsteps_nogrp; all_goals tactic =>
                                  first
                                  | exact hn
                                  | exact Or.inr (Or.inr rfl)
                                  | exact hdecNone hn 50#32 (Or.inr (Or.inr rfl))
                                  | (exfalso; simp only [hnlenZ,
                                      show (12 : BitVec 64).toNat = 12 from rfl,
                                      show (1 : BitVec 64).toNat = 1 from rfl,
                                      show (2 : BitVec 64).toNat = 2 from rfl,
                                      show (13 : BitVec 64).toNat = 13 from rfl] at *; omega)
                              have hp1Eq : (12 : BitVec 64) + (1 : BitVec 64) +
                                  BitVec.setWidth 64 (msgBs.getD 12 0).toBitVec =
                                  BitVec.ofNat 64 (13 + nlen) := by
                                apply BitVec.eq_of_toNat_eq
                                simp only [BitVec.toNat_add, hnlenZ, BitVec.toNat_ofNat,
                                  show (12 : BitVec 64).toNat = 12 from rfl,
                                  show (1 : BitVec 64).toNat = 1 from rfl]
                                try omega
                              sym =>
                                fsteps_nogrp
                                all_goals (try (tactic =>
                                  (exfalso; simp only [hnlenZ,
                                    show (12 : BitVec 64).toNat = 12 from rfl,
                                    show (1 : BitVec 64).toNat = 1 from rfl,
                                    show (2 : BitVec 64).toNat = 2 from rfl,
                                    show (13 : BitVec 64).toNat = 13 from rfl] at *; omega)))
                                ftactic =>
                                  refine call_pm_read_u16 hU16 hbrMsg (off := 13 + nlen)
                                    (by omega) hmax (by dsimp only [Arg.val]; rw [hp1Eq]) ?_
                                  obtain ⟨htlenZ, htlenLt⟩ := bv64_zext16_pmU16_lt msgBs (13 + nlen)
                                  let tlen := cwReadU16Nat msgBs (13 + nlen)
                                  by_cases htBad : tlen = 0 ∨ 15 + nlen + tlen + 2 > msgLen.toNat
                                  · have hn : RfcNewSessionTicket.decodeMessage msgBs = none :=
                                      nst_decode_tlen_bad_none hmsgCons (by rw [hml]; exact hblEq')
                                        (by omega) (by omega) (by rw [hml]; exact htBad)
                                    sym => fsteps_nogrp; all_goals tactic =>
                                      first
                                      | exact hn
                                      | exact Or.inr (Or.inr rfl)
                                      | exact hdecNone hn 50#32 (Or.inr (Or.inr rfl))
                                      | (exfalso; rcases htBad with h0 | hgt
                                         · rename_i hc1 hc2; apply hc1
                                           apply BitVec.eq_of_toNat_eq
                                           rw [htlenZ, BitVec.toNat_zero]; exact h0
                                         · simp only [hp1Eq, htlenZ, BitVec.toNat_add,
                                             BitVec.toNat_ofNat,
                                             show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)
                                  rcases not_or.mp htBad with ⟨htNz, htFit⟩
                                  have hp2Eq : BitVec.ofNat 64 (13 + nlen) + (2 : BitVec 64) +
                                      BitVec.setWidth 64 (pmReadU16Bv (msgBs.getD (13 + nlen) 0)
                                        (msgBs.getD (13 + nlen + 1) 0)) =
                                      BitVec.ofNat 64 (15 + nlen + tlen) := by
                                    apply BitVec.eq_of_toNat_eq
                                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, htlenZ,
                                      show (2 : BitVec 64).toNat = 2 from rfl]; omega
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (try (tactic =>
                                      first
                                      | (exfalso; apply htNz; rw [← htlenZ, ‹_›]; rfl)
                                      | (exfalso; simp only [hp1Eq, htlenZ,
                                          show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)))
                                    ftactic =>
                                      refine call_pm_read_u16 hU16 hbrMsg
                                        (off := 15 + nlen + tlen) (by omega) hmax
                                        (by dsimp only [Arg.val]; rw [hp1Eq, hp2Eq]) ?_
                                      obtain ⟨helenZ, helenLt⟩ :=
                                        bv64_zext16_pmU16_lt msgBs (15 + nlen + tlen)
                                      let elen := cwReadU16Nat msgBs (15 + nlen + tlen)
                                      by_cases heNe : 17 + nlen + tlen + elen ≠ msgLen.toNat
                                      · have hn : RfcNewSessionTicket.decodeMessage msgBs = none :=
                                          nst_decode_elen_ne_none hmsgCons
                                            (by rw [hml]; exact hblEq') (by omega) (by omega)
                                            htNz (by show 15 + nlen + tlen + 2 ≤ msgBs.length
                                                     omega)
                                            (by rw [hml]; exact heNe)
                                        sym => fsteps_nogrp; all_goals tactic =>
                                          first
                                          | exact hn
                                          | exact Or.inr (Or.inr rfl)
                                          | exact hdecNone hn 50#32 (Or.inr (Or.inr rfl))
                                          | (exfalso; apply heNe; rename_i hc
                                             have h1 := congrArg BitVec.toNat hc
                                             simp only [hp1Eq, hp2Eq, helenZ, BitVec.toNat_add,
                                               BitVec.toNat_ofNat,
                                               show (2 : BitVec 64).toNat = 2 from rfl] at h1
                                             omega)
                                      have heEq : 17 + nlen + tlen + elen = msgLen.toNat :=
                                        Classical.not_not.mp heNe
                                      have hp3Eq : BitVec.ofNat 64 (15 + nlen + tlen) +
                                          (2 : BitVec 64) =
                                          BitVec.ofNat 64 (17 + nlen + tlen) := by
                                        apply BitVec.eq_of_toNat_eq
                                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                                          show (2 : BitVec 64).toNat = 2 from rfl]; omega
                                      have hdecUnf2 := nst_decode_unfold2 hmsgCons
                                        (by rw [hml]; exact hblEq') (by omega) (by omega)
                                        htNz (by show 15 + nlen + tlen + 2 ≤ msgBs.length; omega)
                                        (by rw [hml]; exact heEq)
                                      let extBs := msgBs.drop (17 + nlen + tlen)
                                      have hextL : extBs.length = elen := by
                                        rw [List.length_drop, hml]; omega
                                      sym =>
                                        fsteps_nogrp
                                        all_goals (try (tactic =>
                                          (exfalso; rename_i hc; apply hc
                                           apply BitVec.eq_of_toNat_eq
                                           simp only [hp1Eq, hp2Eq, helenZ, BitVec.toNat_add,
                                             BitVec.toNat_ofNat,
                                             show (2 : BitVec 64).toNat = 2 from rfl]; omega)))
                                        ftactic =>
                                          refine FC.Head.head_wpRoInd_call rfl (hValExts _ _ _ _ ?_)
                                          dsimp only [pmValidateNstExtsSpec, vals, Arg.val]
                                          rw [hp1Eq, hp2Eq, hp3Eq]
                                          have hbrExt : BytesReadable ro m
                                              (msgPtr + BitVec.ofNat 64 (17 + nlen + tlen))
                                              extBs := by
                                            have hsub := bytesReadable_subslice hbrMsg
                                              (off := 17 + nlen + tlen) (n := elen)
                                              (by omega) hmax
                                            have htkE : (msgBs.drop (17 + nlen + tlen)).take elen =
                                                extBs :=
                                              List.take_of_length_le
                                                (by rw [hextL]; exact Nat.le_refl _)
                                            rwa [htkE] at hsub
                                          refine ⟨extBs, by rw [hextL, helenZ],
                                            by rw [helenZ]; omega, hbrExt, ?_⟩
                                          have hbrg := validateNstExtsPure_bridge extBs
                                          rw [hdecUnf2] at hMatch
                                          cases hdecE : decodeExtensions extBs with
                                          | none =>
                                            rw [hdecE] at hbrg hMatch
                                            simp only [Option.map_none] at hMatch
                                            rcases hbrg with h47 | h50
                                            · rw [h47]; sym => fsteps; tactic =>
                                                exact hMatch 47#32 (Or.inr (Or.inl rfl))
                                            · rw [h50]; sym => fsteps; tactic =>
                                                exact hMatch 50#32 (Or.inr (Or.inr rfl))
                                          | some exts =>
                                            rw [hdecE] at hbrg hMatch
                                            simp only [Option.map_some] at hMatch
                                            rcases hbrg with ⟨hiff, hcasesE⟩
                                            cases hve : validateNstExtensions exts with
                                            | some al =>
                                              rw [hve] at hMatch; dsimp only at hMatch
                                              have hne1 : validateNstExtsPure extBs ≠ 1 := by
                                                intro h1; rw [hiff.mp h1] at hve; cases hve
                                              rcases hcasesE with h1 | h47 | h50
                                              · exact absurd h1 hne1
                                              · rw [h47]; sym => fsteps; tactic =>
                                                  exact hMatch 47#32 (Or.inl rfl)
                                              · rw [h50]; sym => fsteps; tactic =>
                                                  exact hMatch 50#32 (Or.inr rfl)
                                            | none =>
                                              rw [hve] at hMatch; dsimp only at hMatch
                                              have hv1 : validateNstExtsPure extBs = 1 :=
                                                hiff.mpr hve
                                              rw [hv1]
                                              have hnl' : ((msgBs.drop 13).take nlen).length =
                                                  nlen :=
                                                List.length_take_of_le
                                                  (by rw [List.length_drop, hml]; omega)
                                              have htl' :
                                                  ((msgBs.drop (15 + nlen)).take tlen).length =
                                                  tlen :=
                                                List.length_take_of_le
                                                  (by rw [List.length_drop, hml]; omega)
                                              rw [hnl', htl'] at hMatch
                                              by_cases hcapBad : 16 < nlen ∨ 256 < tlen
                                              · rw [ite_eq_left hcapBad] at hMatch
                                                sym => fsteps_nogrp; all_goals tactic =>
                                                  first
                                                  | exact hMatch
                                                  | (exfalso; rcases hcapBad with h1 | h1 <;>
                                                      simp only [hnlenZ, htlenZ,
                                                        show (16 : BitVec 64).toNat = 16 from rfl,
                                                        show (256 : BitVec 64).toNat = 256 from rfl]
                                                        at * <;> omega)
                                              rw [ite_eq_right hcapBad] at hMatch
                                              rcases not_or.mp hcapBad with ⟨hnLe, htLe⟩
                                              have hfrN : FrameBytesReadable ro m R
                                                  (msgPtr + 13#64) ((msgBs.drop 13).take nlen) :=
                                                frameBytesReadable_subslice hfrMsg
                                                  (off := 13) (len := nlen) (by omega) hmax
                                              have hfrT : FrameBytesReadable ro m R
                                                  (msgPtr + BitVec.ofNat 64 (15 + nlen))
                                                  ((msgBs.drop (15 + nlen)).take tlen) :=
                                                frameBytesReadable_subslice hfrMsg
                                                  (off := 15 + nlen) (len := tlen)
                                                  (by omega) hmax
                                              have hncNz : BitVec.setWidth 64
                                                  (msgBs.getD 12 0).toBitVec ≠ 0#64 →
                                                  msgPtr + 13#64 ≠ 0#64 := by
                                                intro _ h0
                                                have hpos : 0 < msgPtr.toNat :=
                                                  Nat.pos_of_ne_zero fun hz =>
                                                    hmsgNz (BitVec.eq_of_toNat_eq
                                                      (by simpa using hz))
                                                have h1 := congrArg BitVec.toNat h0
                                                rw [BitVec.toNat_add, BitVec.toNat_zero,
                                                  show (13#64 : BitVec 64).toNat = 13 from rfl,
                                                  Nat.mod_eq_of_lt (by omega)] at h1
                                                omega
                                              sym =>
                                                fsteps_nogrp
                                                all_goals (try (tactic =>
                                                  (exfalso; simp only [hnlenZ, htlenZ,
                                                    show (16 : BitVec 64).toNat = 16 from rfl,
                                                    show (256 : BitVec 64).toNat = 256 from rfl]
                                                    at *; omega)))
                                                ftactic =>
                                                  have hp1Eq' : (13#64 : BitVec 64) +
                                                      BitVec.setWidth 64
                                                        (msgBs.getD 12 0).toBitVec =
                                                      BitVec.ofNat 64 (13 + nlen) := hp1Eq
                                                  have h15n : msgPtr + (BitVec.ofNat 64
                                                      (13 + nlen) + (2 : BitVec 64)) =
                                                      msgPtr + BitVec.ofNat 64 (15 + nlen) := by
                                                    congr 1; apply BitVec.eq_of_toNat_eq
                                                    simp only [BitVec.toNat_add,
                                                      BitVec.toNat_ofNat,
                                                      show (2 : BitVec 64).toNat = 2 from rfl]
                                                    omega
                                                  try rw [hp1Eq']
                                                  try rw [hp1Eq]
                                                  rw [h15n]
                                                  have hQpop : ∀ m',
                                                      let psk := deriveSessionPsk (pmKdf c.hash)
                                                        rmBs ((msgBs.drop 13).take nlen)
                                                      let sess' : BSSL_SSL_SESSION :=
                                                        { zeroSession with
                                                          cipher_id := cid
                                                          ticket_len := BitVec.ofNat 16
                                                            (BitVec.setWidth 64
                                                              (pmReadU16Bv
                                                                (msgBs.getD (13 + nlen) 0)
                                                                (msgBs.getD
                                                                  (13 + nlen + 1) 0))).toNat
                                                          secret_len := BitVec.ofNat 8
                                                            c.hash.digestLen
                                                          nonce_len := BitVec.ofNat 8
                                                            (BitVec.setWidth 64
                                                              (msgBs.getD 12 0).toBitVec).toNat
                                                          resumable := 1#8
                                                          ticket_lifetime := lifeBv
                                                          ticket_age_add := ageBv
                                                          secret := c0ArrSetPrefix
                                                            (c0ArrZero 48) psk
                                                          nonce := c0ArrSetPrefix (c0ArrZero 16)
                                                            ((msgBs.drop 13).take nlen)
                                                          ticket := c0ArrSetPrefix (c0ArrZero 256)
                                                            ((msgBs.drop (15 + nlen)).take tlen) }
                                                      (Eq (sess'.At sessPtr) ⋆ R) m' →
                                                      Q (1#32, ()) m' := by
                                                    intro m'; dsimp only; intro hm'
                                                    rw [hnlenZ, htlenZ] at hm'
                                                    exact hMatch m' hm'
                                                  clear hdecNone hdecUnf1 hdecUnf2 hdecE
                                                    hve hMatch hmsgCons
                                                  exact parse_nst_populate_wp (_msgPtr := msgPtr)
                                                    (_msgBs := msgBs) hNullRo hSessInit hDerivePsk
                                                    hMemcpy hcid hrmNz hncNz hvalid hdisj hrmL
                                                    (by rw [hnl', hnlenZ]) (by rw [htl', htlenZ])
                                                    (by rw [hnlenZ]; omega) (by rw [htlenZ]; omega)
                                                    (by rw [htlenZ]; omega) hmSess hfrRm hfrN hfrT
                                                    hQpop

#assert_std3 hasPriorExtPure_of_prevExts
#assert_std3 validateNstExtsPure_bridge
#assert_std3 bssl_tls13_parse_new_session_ticket_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
