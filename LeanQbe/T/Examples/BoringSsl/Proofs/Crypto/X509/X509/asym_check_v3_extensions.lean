/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.V3ExtHelpers
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Proof for `asym_check_v3_extensions`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private abbrev v3ExtIterStep (st : X509ExtState) (bs : List UInt8) :
    Option (X509ExtState × List UInt8) :=
  match derGetTlv bs 0x30 with
  | none => none
  | some (ext0, restExts) =>
    match derGetTlv ext0 0x06 with
    | none => none
    | some (oid, ext1) =>
      if oid.isEmpty then none
      else match v3OptBoolStep ext1 with
      | none => none
      | some (crit, ext2) =>
        match derGetTlv ext2 0x04 with
        | some (val, []) =>
          let next? :=
            if oid == [0x55, 0x1d, 0x13] then v3BcStep st val
            else v3KuOrOtherStep st oid val crit
          match next? with
          | none => none
          | some st' => some (st', restExts)
        | _ => none

private theorem checkV3ExtListFull_cons_eq (e0 : UInt8) (eRest : List UInt8) (st : X509ExtState) :
    checkV3ExtListFull (e0 :: eRest).length (e0 :: eRest) st =
      match v3ExtIterStep st (e0 :: eRest) with
      | none => none
      | some (st', rest) => checkV3ExtListFull rest.length rest st' := by
  simp only [checkV3ExtListFull, List.length_cons, List.isEmpty_cons, Bool.false_eq_true,
    ↓reduceIte, v3ExtIterStep]
  cases hD : derGetTlv (e0 :: eRest) 0x30 with
  | none => rfl
  | some p =>
    rcases p with ⟨ext0, restExts⟩
    have hRestLt : restExts.length < (e0 :: eRest).length := by
      have ⟨hh, hs, _, _⟩ := derGetTlv_some_slice hD; omega
    have hFuel : ∀ st',
        checkV3ExtListFull eRest.length restExts st' =
          checkV3ExtListFull restExts.length restExts st' := fun st' =>
      checkV3ExtListFull_fuel_indep eRest.length restExts.length restExts st'
        (by simp at hRestLt; omega) (Nat.le_refl _)
    cases h06 : derGetTlv ext0 0x06 with
    | none => simp [h06]
    | some p1 =>
      rcases p1 with ⟨oid, ext1⟩; simp only [h06]
      by_cases hemp : oid.isEmpty = true
      · simp [hemp]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        clear h06
        have hStepVal : ∀ {crit : Bool} {val : List UInt8},
            (if (oid == [0x55, 0x1d, 0x13]) = true then
               if st.seenBc = true then none
               else match derGetTlv val 0x30 with
               | some (bc0, []) =>
                 match (match bc0 with
                   | 0x01 :: _ =>
                     match derGetTlv bc0 0x01 with
                     | some ([0xff], r) => some (true, r) | some ([0x00], r) => some (false, r)
                     | _ => none
                   | _ => some (false, bc0)) with
                 | none => none
                 | some (ca, bc1) =>
                   if bc1.isEmpty = true then
                     checkV3ExtListFull eRest.length restExts { st with seenBc := true, bcCa := ca }
                   else if (!ca) = true then none
                   else match derGetTlv bc1 0x02 with
                   | some (plBs, []) =>
                     match parseDerUint64Sat plBs with
                     | some pl => checkV3ExtListFull eRest.length restExts
                         { st with seenBc := true, bcCa := true, hasPathlen := true, pathlen := pl }
                     | none => none
                   | _ => none
               | _ => none
             else if (oid == [0x55, 0x1d, 0x0f]) = true then
               if st.seenKu = true then none
               else match derGetTlv val 0x03 with
               | some (kuBits, []) =>
                 if (!derBitstringValid kuBits || decide (kuBits.length < 2)) = true then none
                 else checkV3ExtListFull eRest.length restExts
                   { st with seenKu := true, kuByte1 := kuBits.getD 1 0 }
               | _ => none
             else
               let knownCrit := oid == [0x55, 0x1d, 0x11] || oid == [0x55, 0x1d, 0x25]
               if (crit && !knownCrit) = true then none
               else checkV3ExtListFull eRest.length restExts st) =
            (match (match if (oid == [0x55, 0x1d, 0x13]) = true then v3BcStep st val
                          else v3KuOrOtherStep st oid val crit with
                    | none => none | some st' => some (st', restExts)) with
             | none => none
             | some (st', rest) => checkV3ExtListFull rest.length rest st') := by
          intro crit val
          simp only [v3BcStep, v3BcPlStep, v3KuOrOtherStep]
          by_cases hbc : (oid == [0x55, 0x1d, 0x13]) = true
          · simp only [hbc, ↓reduceIte]
            cases st.seenBc
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases derGetTlv val 0x30 with
              | none => rfl
              | some p4 =>
                rcases p4 with ⟨bc0, bRem⟩; cases bRem with
                | cons _ _ => rfl
                | nil =>
                  have hStepCa : ∀ {ca : Bool} {bc1 : List UInt8},
                      (if bc1.isEmpty = true then
                        checkV3ExtListFull eRest.length restExts
                          { st with seenBc := true, bcCa := ca }
                       else if (!ca) = true then none
                       else match derGetTlv bc1 0x02 with
                       | some (plBs, []) =>
                         match parseDerUint64Sat plBs with
                         | some pl => checkV3ExtListFull eRest.length restExts
                             { st with seenBc := true, bcCa := true, hasPathlen := true,
                                       pathlen := pl }
                         | none => none
                       | _ => none) =
                      (match match (if bc1.isEmpty = true then
                          some { st with seenBc := true, bcCa := ca }
                         else if (!ca) = true then none
                         else match derGetTlv bc1 0x02 with
                         | some (plBs, []) =>
                           match parseDerUint64Sat plBs with
                           | some pl => some { st with seenBc := true, bcCa := true,
                                                       hasPathlen := true, pathlen := pl }
                           | none => none
                         | _ => none) with
                         | none => none | some st' => some (st', restExts) with
                       | none => none
                       | some (st', rest) => checkV3ExtListFull rest.length rest st') := by
                    intro ca bc1
                    by_cases hb1 : bc1.isEmpty = true
                    · simp only [hb1, ↓reduceIte]; exact hFuel _
                    · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
                      cases ca
                      · rfl
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases derGetTlv bc1 0x02 with
                        | none => rfl
                        | some p6 =>
                          rcases p6 with ⟨plBs, pRem⟩; cases pRem with
                          | cons _ _ => rfl
                          | nil =>
                            dsimp only
                            cases parseDerUint64Sat plBs with
                            | none => rfl
                            | some pl => exact hFuel _
                  rcases bc0 with _ | ⟨b0, br⟩
                  · dsimp only [v3OptBoolStep]; exact hStepCa
                  · by_cases h1 : b0 = 0x01
                    · subst h1
                      cases hD1 : derGetTlv (0x01 :: br) 0x01 with
                      | none => simp [v3OptBoolStep, hD1]
                      | some q =>
                        rcases q with ⟨bv, brem⟩
                        rcases bv with _ | ⟨x, _ | ⟨_, _⟩⟩
                        · simp [v3OptBoolStep, hD1]
                        · by_cases hff : x = 0xff
                          · subst hff; simp only [v3OptBoolStep, hD1]; exact hStepCa
                          · by_cases h00 : x = 0x00
                            · subst h00; simp only [v3OptBoolStep, hD1]; exact hStepCa
                            · simp [v3OptBoolStep, hD1, hff, h00]
                        · simp [v3OptBoolStep, hD1]
                    · dsimp only; split
                      · rename_i heq
                        split at heq
                        · rename_i hc; exact absurd (List.cons.inj hc).1 h1
                        · cases heq
                      · rename_i ca bc1 heq
                        split at heq
                        · rename_i hc; exact absurd (List.cons.inj hc).1 h1
                        · cases heq
                          have hNe : v3OptBoolStep (b0 :: br) = some (false, b0 :: br) := by
                            unfold v3OptBoolStep; split
                            · rename_i hc; exact absurd (List.cons.inj hc).1 h1
                            · rfl
                          rw [hNe]; exact hStepCa
            · rfl
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
            by_cases hku : (oid == [0x55, 0x1d, 0x0f]) = true
            · simp only [hku, ↓reduceIte]
              cases st.seenKu
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases derGetTlv val 0x03 with
                | none => rfl
                | some p4 =>
                  rcases p4 with ⟨kb, kRem⟩; cases kRem with
                  | cons _ _ => rfl
                  | nil =>
                    by_cases hbad : (!derBitstringValid kb || decide (kb.length < 2)) = true
                    · simp [hbad]
                    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]; exact hFuel _
              · rfl
            · simp only [hku, Bool.false_eq_true, ↓reduceIte]
              cases hcr : (crit && !(oid == [0x55, 0x1d, 0x11] || oid == [0x55, 0x1d, 0x25]))
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFuel _
              · simp
        have hStepExt2 : ∀ (crit : Bool) (ext2 : List UInt8),
            (match derGetTlv ext2 0x04 with
             | some (val, []) =>
               if (oid == [0x55, 0x1d, 0x13]) = true then
                 if st.seenBc = true then none
                 else match derGetTlv val 0x30 with
                 | some (bc0, []) =>
                   match (match bc0 with
                     | 0x01 :: _ =>
                       match derGetTlv bc0 0x01 with
                       | some ([0xff], r) => some (true, r) | some ([0x00], r) => some (false, r)
                       | _ => none
                     | _ => some (false, bc0)) with
                   | none => none
                   | some (ca, bc1) =>
                     if bc1.isEmpty = true then
                       checkV3ExtListFull eRest.length restExts
                         { st with seenBc := true, bcCa := ca }
                     else if (!ca) = true then none
                     else match derGetTlv bc1 0x02 with
                     | some (plBs, []) =>
                       match parseDerUint64Sat plBs with
                       | some pl => checkV3ExtListFull eRest.length restExts
                           { st with seenBc := true, bcCa := true, hasPathlen := true,
                                     pathlen := pl }
                       | none => none
                     | _ => none
                 | _ => none
               else if (oid == [0x55, 0x1d, 0x0f]) = true then
                 if st.seenKu = true then none
                 else match derGetTlv val 0x03 with
                 | some (kuBits, []) =>
                   if (!derBitstringValid kuBits || decide (kuBits.length < 2)) = true then none
                   else checkV3ExtListFull eRest.length restExts
                     { st with seenKu := true, kuByte1 := kuBits.getD 1 0 }
                 | _ => none
               else
                 let knownCrit := oid == [0x55, 0x1d, 0x11] || oid == [0x55, 0x1d, 0x25]
                 if (crit && !knownCrit) = true then none
                 else checkV3ExtListFull eRest.length restExts st
             | _ => none) =
            (match match derGetTlv ext2 0x04 with
               | some (val, []) =>
                 match if (oid == [0x55, 0x1d, 0x13]) = true then v3BcStep st val
                       else v3KuOrOtherStep st oid val crit with
                 | none => none | some st' => some (st', restExts)
               | _ => none with
             | none => none
             | some (st', rest) => checkV3ExtListFull rest.length rest st') := by
          intro crit ext2
          cases derGetTlv ext2 0x04 with
          | none => rfl
          | some p3 =>
            rcases p3 with ⟨val, vRem⟩; cases vRem with
            | cons _ _ => rfl
            | nil => exact hStepVal
        rcases ext1 with _ | ⟨x0, xr⟩
        · dsimp only [v3OptBoolStep]; cases derGetTlv [] 0x04 with
          | none => rfl
          | some p3 => rcases p3 with ⟨val, vRem⟩; cases vRem with
            | cons _ _ => rfl
            | nil => exact hStepVal
        · by_cases hx : x0 = 0x01
          · subst hx
            cases hD1 : derGetTlv (0x01 :: xr) 0x01 with
            | none => simp [v3OptBoolStep, hD1]
            | some q =>
              rcases q with ⟨bv, brem⟩
              rcases bv with _ | ⟨x, _ | ⟨_, _⟩⟩
              · simp [v3OptBoolStep, hD1]
              · by_cases hff : x = 0xff
                · subst hff; simp only [v3OptBoolStep, hD1]
                  cases derGetTlv brem 0x04 with
                  | none => rfl
                  | some p3 => rcases p3 with ⟨val, vRem⟩; cases vRem with
                    | cons _ _ => rfl
                    | nil => exact hStepVal
                · by_cases h00 : x = 0x00
                  · subst h00; simp only [v3OptBoolStep, hD1]
                    cases derGetTlv brem 0x04 with
                    | none => rfl
                    | some p3 => rcases p3 with ⟨val, vRem⟩; cases vRem with
                      | cons _ _ => rfl
                      | nil => exact hStepVal
                  · simp [v3OptBoolStep, hD1, hff, h00]
              · simp [v3OptBoolStep, hD1]
          · split
            · rename_i heq
              split at heq
              · rename_i hc; exact absurd (List.cons.inj hc).1 hx
              · cases heq
            · rename_i crit ext2 heq
              split at heq
              · rename_i hc; exact absurd (List.cons.inj hc).1 hx
              · cases heq
                have hNe : v3OptBoolStep (x0 :: xr) = some (false, x0 :: xr) := by
                  unfold v3OptBoolStep; split
                  · rename_i hc; exact absurd (List.cons.inj hc).1 hx
                  · rfl
                rw [hNe]; dsimp only
                cases derGetTlv (x0 :: xr) 0x04 with
                | none => rfl
                | some p3 => rcases p3 with ⟨val, vRem⟩; cases vRem with
                  | cons _ _ => rfl
                  | nil => exact hStepVal

private theorem kuOrOther_preserves_bc {st st' : X509ExtState} {oidBs valBs : List UInt8}
    {crit : Bool} (h : v3KuOrOtherStep st oidBs valBs crit = some st') :
    st'.pathlen = st.pathlen ∧ st'.seenBc = st.seenBc ∧ st'.bcCa = st.bcCa ∧
      st'.hasPathlen = st.hasPathlen := by
  unfold v3KuOrOtherStep at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      · cases h
  · dsimp only at h; split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem wpRoInd_sa_pathlen_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (cell64 p 0#64 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 8) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 8) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 8 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun a =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var a.fst, Arg.imm 8#64, ()) } fun b =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var b.fst, ()) } fun c =>
       .store (t := i64) (Arg.imm 0#64) (Arg.var c.fst) (body p done))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  obtain ⟨v0, hm0C⟩ := region_to_cell64 hm0
  obtain ⟨hs0, hm1⟩ := store_cell64 0#64 hm0C
  refine ⟨hs0, ?_⟩
  have hAddr0 : p + BitVec.signExtend 64 0#32 * 8#64 = p := by
    rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero]
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [hAddr0]
  obtain ⟨hs1, hm2⟩ := store_cell64 0#64 hm1
  exact ⟨hs1, hbody p _ hm2
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) hs0) hs1)
    (fun hn => let ⟨hn0, hp⟩ := hNull0 hn
      ⟨nullReserved_of_store (nullReserved_of_store hn0), hp (by decide)⟩)
    done hdone⟩

private noncomputable abbrev v3UidStep (ver : Nat) (tag : UInt8) (bs : List UInt8) :
    Option (List UInt8) :=
  match bs with
  | b0 :: _ =>
    if b0 == tag then
      if decide (ver < 1) then none
      else match derGetTlv bs tag with
      | some (uid, rest) => if derBitstringValid uid then some rest else none
      | none => none
    else some bs
  | [] => some []

private theorem v3UidStep_none_of_fail {ver : Nat} {tag32 : BitVec 32} {bs : List UInt8}
    (hWhy : match bs with
      | b0 :: _ => b0 = UInt8.ofBitVec (tag32.setWidth 8) ∧
          (ver < 1 ∨
            match derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) with
            | none => True | some (uid, _) => derBitstringValid uid = false)
      | [] => False) :
    v3UidStep ver (UInt8.ofBitVec (tag32.setWidth 8)) bs = none := by
  cases bs with
  | nil => cases hWhy
  | cons b0 r0 =>
    obtain ⟨hb, hW⟩ := hWhy; subst hb; dsimp only [v3UidStep]
    rw [beq_self_eq_true]; rcases hW with hv | hd
    · simp [hv]
    · by_cases hv1 : ver < 1
      · simp [hv1]
      · simp only [hv1, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hD : derGetTlv (UInt8.ofBitVec (tag32.setWidth 8) :: r0)
            (UInt8.ofBitVec (tag32.setWidth 8)) with
        | none => rfl
        | some p => rw [hD] at hd; rcases p with ⟨uid, _⟩; simp [hd]

private theorem v3UidStep_some_of_ok {ver : Nat} {tag32 : BitVec 32} {bs bs' : List UInt8}
    (hStep : match bs with
      | b0 :: _ =>
        if b0 = UInt8.ofBitVec (tag32.setWidth 8) then
          1 ≤ ver ∧ ∃ uid, derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) = some (uid, bs') ∧
            derBitstringValid uid = true
        else bs' = bs
      | [] => bs' = []) :
    v3UidStep ver (UInt8.ofBitVec (tag32.setWidth 8)) bs = some bs' := by
  cases bs with
  | nil => subst hStep; rfl
  | cons b0 r0 =>
    dsimp only [v3UidStep] at hStep ⊢
    by_cases hb : b0 = UInt8.ofBitVec (tag32.setWidth 8)
    · subst hb; rw [ite_eq_left rfl] at hStep; obtain ⟨hv, uid, hD, hVal⟩ := hStep
      simp [show ¬(ver < 1) by omega, hD, hVal]
    · rw [ite_eq_right hb] at hStep; subst hStep
      rw [beq_eq_false_iff_ne.mpr hb]; rfl

/-- Unwrap `[3] EXPLICIT SEQUENCE` (`0xa3` then `0x30`) from `tbs` with exact trailing-byte checks.
-/
private theorem wpRoInd_v3_exts_unwrap_body {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pTbs pEw pEs : BitVec 64}
    {tbs2 : CBS} {t2 : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {eFail next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hpEwNe : pEw ≠ 0#64) (hpEsNe : pEs ≠ 0#64)
    (hd2Ne : tbs2.data ≠ 0#64) (ht2Len : t2.length = tbs2.len.toNat)
    (h2NW : tbs2.data.toNat + t2.length < 2 ^ 64)
    (hm : (Eq (tbs2.At pTbs) ⋆ region pEw 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F tbs2.data t2)
    (hFail : ∀ m', (region pTbs 16 ⋆ region pEw 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m' →
      (match derGetTlv t2 0xa3 with
       | some (ew, []) => match derGetTlv ew 0x30 with | some (_, []) => False | _ => True
       | _ => True) → wpRoInd ro Γ Ψ Q X eFail m')
    (hNext : ∀ (ewBs esBs : List UInt8) (cEs0 : CBS) (m8 : Mem 64),
      derGetTlv t2 0xa3 = some (ewBs, []) → derGetTlv ewBs 0x30 = some (esBs, []) →
      esBs.length = cEs0.len.toNat → cEs0.data ≠ 0#64 → cEs0.data.toNat + esBs.length < 2 ^ 64 →
      (Eq (cEs0.At pEs) ⋆ region pEw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) m8 →
      (∀ a, a ∈ m ↔ a ∈ m8) → X509FrameBytesReadable ro m8 F cEs0.data esBs →
      wpRoInd ro Γ Ψ Q X next m8) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 163#32, ()) } fun tg1 =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pTbs, Arg.var tg1.fst, Arg.var pEw, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pTbs, Arg.imm 8#64, ()) } fun lp1 =>
          .load i64 (Arg.var lp1.fst) fun tl1 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var tl1, Arg.imm 0#64, ()) } fun ne1 =>
          .jnz (Arg.var ne1.fst) eFail
            (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm 48#32, ()) } fun tg2 =>
             .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
               (Arg.var pEw, Arg.var tg2.fst, Arg.var pEs, ()) fun r2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pEw, Arg.imm 8#64, ()) } fun lp2 =>
                .load i64 (Arg.var lp2.fst) fun el2 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                        args := (Arg.var el2, Arg.imm 0#64, ()) } fun ne2 =>
                .jnz (Arg.var ne2.fst) eFail next)
               eFail))
         eFail) m := by
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpEwNe hd2Ne ht2Len (by fperm hm)
    (frameBytesReadable_weaken_R hfb fun _ hmr => ⟨region pEs 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
  · intro hNone
    exact hFail m (by have r := cbs_At_to_region (p := pTbs) (by fperm hm); fperm r)
      (by have hA3 : derGetTlv t2 0xa3 = none := hNone; simp [hA3])
  · intro ewBs t2Rem m7 hDa3 hhdrA3 hsumA3 _ _ hm7 hdom7 _ _
    let hdrA3 := t2.length - (ewBs.length + t2Rem.length)
    let cTbs' : CBS :=
      { data := tbs2.data + BitVec.ofNat 64 hdrA3 + BitVec.ofNat 64 ewBs.length
        len := BitVec.ofNat 64 t2Rem.length }
    let cEw : CBS :=
      { data := tbs2.data + BitVec.ofNat 64 hdrA3, len := BitVec.ofNat 64 ewBs.length }
    have hm7TbsR : (region pTbs 16 ⋆ Eq (cEw.At pEw) ⋆ region pEs 16 ⋆ Rest ⋆ F) m7 := by
      have r := cbs_At_to_region (p := pTbs) (by fperm hm7); fperm r
    refine ⟨cTbs'.len, load_cbs_len_ro (p := pTbs) (by fperm hm7), ?_⟩
    cases t2Rem with
    | cons bR rR =>
      have hNe0 : (cTbs'.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        have hlt : (bR :: rR).length < 2 ^ 64 := by have := tbs2.len.isLt; omega
        simp only [cTbs', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
      exact ⟨fun _ => hFail m7 (by have r := cbs_At_to_region (p := pEw) (by fperm hm7TbsR)
                                   fperm r)
          (by have hA3 : derGetTlv t2 0xa3 = some (ewBs, bR :: rR) := hDa3; simp [hA3]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cTbs'.len != 0#64) = false := by simp [cTbs']
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hDa3' : derGetTlv t2 0xa3 = some (ewBs, []) := hDa3
      have hEwLen : ewBs.length = cEw.len.toNat := by
        simp [cEw, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := tbs2.len.isLt; omega : ewBs.length < 2 ^ 64)]
      have hEwNe := ptr_add_ne_zero hd2Ne h2NW (off := hdrA3) (by omega)
      have hEwNW := ptr_add_no_wrap h2NW (off := hdrA3) (sub := ewBs.length) (by omega)
      have hfbEwM : X509FrameBytesReadable ro m7 F cEw.data ewBs := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdom7))
          (off := hdrA3) (len := ewBs.length) (by omega) (ht2Len ▸ Nat.le_of_lt tbs2.len.isLt)
        exact (derGetTlv_some_slice hDa3).2.2.1.symm ▸ h
      refine wpRoInd_call_der_u32_jnz hDer hpEwNe hpEsNe hEwNe hEwLen (by fperm hm7TbsR)
        (frameBytesReadable_weaken_R hfbEwM fun _ hmr => ⟨region pTbs 16 ⋆ Rest, by fperm hmr⟩)
        ?_ ?_
      · intro hNone
        exact hFail m7 (by have r := cbs_At_to_region (p := pEw) (by fperm hm7TbsR); fperm r)
          (by have h30 : derGetTlv ewBs 0x30 = none := hNone; simp [hDa3', h30])
      · intro esBs ewRem m8 hD30 hhdr30 hsum30 _ _ hm8 hdom8 _ _
        let hdr30 := ewBs.length - (esBs.length + ewRem.length)
        let cEw' : CBS :=
          { data := cEw.data + BitVec.ofNat 64 hdr30 + BitVec.ofNat 64 esBs.length
            len := BitVec.ofNat 64 ewRem.length }
        let cEs0 : CBS :=
          { data := cEw.data + BitVec.ofNat 64 hdr30, len := BitVec.ofNat 64 esBs.length }
        have hm8EwR : (region pEw 16 ⋆ Eq (cEs0.At pEs) ⋆ region pTbs 16 ⋆ Rest ⋆ F) m8 := by
          have r := cbs_At_to_region (p := pEw) (by fperm hm8); fperm r
        refine ⟨cEw'.len, load_cbs_len_ro (p := pEw) (by fperm hm8), ?_⟩
        cases ewRem with
        | cons bR rR =>
          have hNe0 : (cEw'.len != 0#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            have hlt : (bR :: rR).length < 2 ^ 64 := by have := tbs2.len.isLt; omega
            simp only [cEw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
          exact ⟨fun _ => hFail m8 (by have r := cbs_At_to_region (p := pEs) (by fperm hm8EwR)
                                       fperm r)
              (by have h30 : derGetTlv ewBs 0x30 = some (esBs, bR :: rR) := hD30
                  simp [hDa3', h30]),
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          have hEq0 : (cEw'.len != 0#64) = false := by simp [cEw']
          refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
          have hD30' : derGetTlv ewBs 0x30 = some (esBs, []) := hD30
          have hEs0Len : esBs.length = cEs0.len.toNat := by
            simp [cEs0, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := tbs2.len.isLt; omega : esBs.length < 2 ^ 64)]
          have hfbEs0M : X509FrameBytesReadable ro m8 F cEs0.data esBs := by
            have h := frameBytesReadable_slice
              (frameBytesReadable_ro_inter hfbEwM (mem_inter_ro_of_same_dom hdom8))
              (off := hdr30) (len := esBs.length) (by omega) (hEwLen ▸ Nat.le_of_lt cEw.len.isLt)
            exact (derGetTlv_some_slice hD30).2.2.1.symm ▸ h
          exact hNext ewBs esBs cEs0 m8 hDa3' hD30' hEs0Len
            (ptr_add_ne_zero hEwNe hEwNW (by omega)) (ptr_add_no_wrap hEwNW (by omega))
            (by fperm hm8EwR) (fun a => (hdom7 a).trans (hdom8 a)) hfbEs0M

/-- Loop-body prefix: parse `ext` (`0x30`), `oid` (`0x06`), and verify `oid.len != 0`. -/
private theorem wpRoInd_v3_ext_iter_prefix {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pEs pExt pOid : BitVec 64}
    {cEs : CBS} {curBs : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {eFail next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpEsNe : pEs ≠ 0#64) (hpExtNe : pExt ≠ 0#64) (hpOidNe : pOid ≠ 0#64)
    (hEsNe : cEs.data ≠ 0#64) (hcurLen : curBs.length = cEs.len.toNat)
    (hEsNW : cEs.data.toNat + curBs.length < 2 ^ 64)
    (hm : (Eq (cEs.At pEs) ⋆ region pExt 16 ⋆ region pOid 16 ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F cEs.data curBs)
    (hFail : ∀ m', (region pOid 16 ⋆ region pExt 16 ⋆ region pEs 16 ⋆ Rest ⋆ F) m' →
      (match derGetTlv curBs 0x30 with
       | none => True
       | some (ext0, _) =>
         match derGetTlv ext0 0x06 with | some (_ :: _, _) => False | _ => True) →
      wpRoInd ro Γ Ψ Q X eFail m')
    (hNext : ∀ (ext0 restExts ext1 : List UInt8) (o0 : UInt8) (oRest : List UInt8)
      (cEs' cExt1 cOid : CBS) (mE : Mem 64),
      derGetTlv curBs 0x30 = some (ext0, restExts) →
      derGetTlv ext0 0x06 = some (o0 :: oRest, ext1) →
      restExts.length < curBs.length →
      restExts.length = cEs'.len.toNat → ext1.length = cExt1.len.toNat →
      (o0 :: oRest).length = cOid.len.toNat →
      cEs'.data ≠ 0#64 → cEs'.data.toNat + restExts.length < 2 ^ 64 →
      cExt1.data ≠ 0#64 → cExt1.data.toNat + ext1.length < 2 ^ 64 →
      (Eq (cExt1.At pExt) ⋆ Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆ Rest ⋆ F) mE →
      (∀ a, a ∈ m ↔ a ∈ mE) →
      X509FrameBytesReadable ro mE F cEs'.data restExts →
      X509FrameBytesReadable ro mE F cOid.data (o0 :: oRest) →
      X509FrameBytesReadable ro mE F cExt1.data ext1 →
      wpRoInd ro Γ Ψ Q X next mE) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 48#32, ()) } fun tg1 =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pEs, Arg.var tg1.fst, Arg.var pExt, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 6#32, ()) } fun tg2 =>
          .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
            (Arg.var pExt, Arg.var tg2.fst, Arg.var pOid, ()) fun r2 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
          .jnz (Arg.var ok2.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pOid, Arg.imm 8#64, ()) } fun olp =>
             .load i64 (Arg.var olp.fst) fun ol =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var ol, Arg.imm 0#64, ()) } fun oeq0 =>
             .jnz (Arg.var oeq0.fst) eFail next)
            eFail)
         eFail) m := by
  refine wpRoInd_call_der_u32_jnz hDer hpEsNe hpExtNe hEsNe hcurLen (by fperm hm)
    (frameBytesReadable_weaken_R hfb fun _ hmr => ⟨region pOid 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
  · intro hNone
    exact hFail m (by have r := cbs_At_to_region (p := pEs) (by fperm hm); fperm r)
      (by have h30 : derGetTlv curBs 0x30 = none := hNone; simp [h30])
  · intro ext0 restExts mD hDExt hhdrE hsumE _ _ hmD hdomD _ _
    let hdrE := curBs.length - (ext0.length + restExts.length)
    let cEs' : CBS :=
      { data := cEs.data + BitVec.ofNat 64 hdrE + BitVec.ofNat 64 ext0.length
        len := BitVec.ofNat 64 restExts.length }
    let cExt0 : CBS :=
      { data := cEs.data + BitVec.ofNat 64 hdrE, len := BitVec.ofNat 64 ext0.length }
    have hExtLen : ext0.length = cExt0.len.toNat := by
      simp [cExt0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := cEs.len.isLt; omega : ext0.length < 2 ^ 64)]
    have hRestLen : restExts.length = cEs'.len.toNat := by
      simp [cEs', BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := cEs.len.isLt; omega : restExts.length < 2 ^ 64)]
    have hExtNe := ptr_add_ne_zero hEsNe hEsNW (off := hdrE) (by omega)
    have hExtNW := ptr_add_no_wrap hEsNW (off := hdrE) (sub := ext0.length) (by omega)
    have hRestData : cEs'.data = cEs.data + BitVec.ofNat 64 (hdrE + ext0.length) := by
      simp only [cEs', BitVec.ofNat_add, BitVec.add_assoc]
    have hfbDM := frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdomD)
    have hfbExt0M : X509FrameBytesReadable ro mD F cExt0.data ext0 := by
      have h := frameBytesReadable_slice hfbDM (off := hdrE) (len := ext0.length)
        (by omega) (hcurLen ▸ Nat.le_of_lt cEs.len.isLt)
      exact (derGetTlv_some_slice hDExt).2.2.1.symm ▸ h
    have hfbRestM : X509FrameBytesReadable ro mD F cEs'.data restExts := by
      have h := frameBytesReadable_slice hfbDM (off := hdrE + ext0.length) (len := restExts.length)
        (by omega) (hcurLen ▸ Nat.le_of_lt cEs.len.isLt)
      rw [← hRestData, List.take_of_length_le (by simp [List.length_drop, hdrE]; omega)] at h
      exact (derGetTlv_some_slice hDExt).2.2.2.symm ▸ h
    have hDExt' : derGetTlv curBs 0x30 = some (ext0, restExts) := hDExt
    refine wpRoInd_call_der_u32_jnz hDer hpExtNe hpOidNe hExtNe hExtLen (by fperm hmD)
      (frameBytesReadable_weaken_R hfbExt0M fun _ hmr => ⟨Eq (cEs'.At pEs) ⋆ Rest, by fperm hmr⟩)
      ?_ ?_
    · intro hNone
      exact hFail mD
        (by have r1 := cbs_At_to_region (p := pExt) (by fperm hmD)
            have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2)
        (by have h06 : derGetTlv ext0 0x06 = none := hNone; simp [hDExt', h06])
    · intro oidBs ext1 mE hDOid hhdrO hsumO _ _ hmE hdomE _ _
      let hdrO := ext0.length - (oidBs.length + ext1.length)
      let cExt1 : CBS :=
        { data := cExt0.data + BitVec.ofNat 64 hdrO + BitVec.ofNat 64 oidBs.length
          len := BitVec.ofNat 64 ext1.length }
      let cOid : CBS :=
        { data := cExt0.data + BitVec.ofNat 64 hdrO, len := BitVec.ofNat 64 oidBs.length }
      have hDOid' : derGetTlv ext0 0x06 = some (oidBs, ext1) := hDOid
      refine ⟨cOid.len, load_cbs_len_ro (p := pOid) (by fperm hmE), ?_⟩
      cases oidBs with
      | nil =>
        exact ⟨fun _ => hFail mE
            (by have r1 := cbs_At_to_region (p := pOid) (by fperm hmE)
                have r2 := cbs_At_to_region (p := pExt) (by fperm r1)
                have r3 := cbs_At_to_region (p := pEs) (by fperm r2); fperm r3)
            (by simp [hDExt', hDOid']),
          fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
      | cons o0 oRest =>
        have hOidNe0 : (cOid.len == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
          have hlt : (o0 :: oRest).length < 2 ^ 64 := by have := cEs.len.isLt; omega
          simp only [cOid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
        refine ⟨fun ht => absurd (hOidNe0.symm.trans ht) (by decide), fun _ => ?_⟩
        have hExt1Len : ext1.length = cExt1.len.toNat := by
          simp [cExt1, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := cEs.len.isLt; omega : ext1.length < 2 ^ 64)]
        have hOidLen : (o0 :: oRest).length = cOid.len.toNat := by
          have hlt : (o0 :: oRest).length < 2 ^ 64 := by have := cEs.len.isLt; omega
          simp only [cOid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hExt1Data : cExt1.data = cExt0.data + BitVec.ofNat 64 (hdrO + (o0 :: oRest).length) :=
          by simp only [cExt1, BitVec.ofNat_add, BitVec.add_assoc]
        have hfbEM := frameBytesReadable_ro_inter hfbExt0M (mem_inter_ro_of_same_dom hdomE)
        have hfbOidM : X509FrameBytesReadable ro mE F cOid.data (o0 :: oRest) := by
          have h := frameBytesReadable_slice hfbEM (off := hdrO) (len := (o0 :: oRest).length)
            (by omega) (hExtLen ▸ Nat.le_of_lt cExt0.len.isLt)
          exact (derGetTlv_some_slice hDOid).2.2.1.symm ▸ h
        have hfbExt1M : X509FrameBytesReadable ro mE F cExt1.data ext1 := by
          have h := frameBytesReadable_slice hfbEM (off := hdrO + (o0 :: oRest).length)
            (len := ext1.length) (by omega) (hExtLen ▸ Nat.le_of_lt cExt0.len.isLt)
          rw [← hExt1Data, List.take_of_length_le (by simp [List.length_drop, hdrO]; omega)] at h
          exact (derGetTlv_some_slice hDOid).2.2.2.symm ▸ h
        exact hNext ext0 restExts ext1 o0 oRest cEs' cExt1 cOid mE hDExt' hDOid' (by omega)
          hRestLen hExt1Len hOidLen (hRestData ▸ ptr_add_ne_zero hEsNe hEsNW (by omega))
          (by rw [hRestData]; exact ptr_add_no_wrap hEsNW (by omega))
          (hExt1Data ▸ ptr_add_ne_zero hExtNe hExtNW (by omega))
          (by rw [hExt1Data]; exact ptr_add_no_wrap hExtNW (by omega))
          (by fperm hmE) (fun a => (hdomD a).trans (hdomE a))
          (frameBytesReadable_ro_inter hfbRestM (mem_inter_ro_of_same_dom hdomE)) hfbOidM hfbExt1M

/-- Parse `extnValue` (`0x04`) and verify `ext.len == 0`. -/
private theorem wpRoInd_v3_ext_val04_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pExt pVal : BitVec 64}
    {cExt2 : CBS} {ext2 : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {eFail next : Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpExtNe : pExt ≠ 0#64) (hpValNe : pVal ≠ 0#64) (hExt2Ne : cExt2.data ≠ 0#64)
    (hExt2Len : ext2.length = cExt2.len.toNat) (hExt2NW : cExt2.data.toNat + ext2.length < 2 ^ 64)
    (hm : (Eq (cExt2.At pExt) ⋆ region pVal 16 ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F cExt2.data ext2)
    (hFail : ∀ m', (region pVal 16 ⋆ region pExt 16 ⋆ Rest ⋆ F) m' →
      (match derGetTlv ext2 0x04 with | some (_, []) => False | _ => True) →
      wpRoInd ro Γ Ψ Q X eFail m')
    (hNext : ∀ (valBs : List UInt8) (cVal : CBS) (mG : Mem 64),
      derGetTlv ext2 0x04 = some (valBs, []) → valBs.length = cVal.len.toNat →
      cVal.data ≠ 0#64 → cVal.data.toNat + valBs.length < 2 ^ 64 →
      (Eq (cVal.At pVal) ⋆ region pExt 16 ⋆ Rest ⋆ F) mG →
      (∀ a, a ∈ m ↔ a ∈ mG) → X509FrameBytesReadable ro mG F cVal.data valBs →
      wpRoInd ro Γ Ψ Q X next mG) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 4#32, ()) } fun tg =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var pExt, Arg.var tg.fst, Arg.var pVal, ()) fun r1 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
       .jnz (Arg.var ok1.fst)
         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pExt, Arg.imm 8#64, ()) } fun elp =>
          .load i64 (Arg.var elp.fst) fun el =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                  args := (Arg.var el, Arg.imm 0#64, ()) } fun ene0 =>
          .jnz (Arg.var ene0.fst) eFail next)
         eFail) m := by
  refine wpRoInd_call_der_u32_jnz hDer hpExtNe hpValNe hExt2Ne hExt2Len (by fperm hm)
    (frameBytesReadable_weaken_R hfb fun _ hmr => ⟨Rest, by fperm hmr⟩) ?_ ?_
  · intro hNone
    exact hFail m (by have r := cbs_At_to_region (p := pExt) (by fperm hm); fperm r)
      (by have h04 : derGetTlv ext2 0x04 = none := hNone; simp [h04])
  · intro valBs e2Rem mG hD04 hhdr04 hsum04 _ _ hmG hdomG _ _
    let hdr04 := ext2.length - (valBs.length + e2Rem.length)
    let cExt3 : CBS :=
      { data := cExt2.data + BitVec.ofNat 64 hdr04 + BitVec.ofNat 64 valBs.length
        len := BitVec.ofNat 64 e2Rem.length }
    let cVal : CBS :=
      { data := cExt2.data + BitVec.ofNat 64 hdr04, len := BitVec.ofNat 64 valBs.length }
    refine ⟨cExt3.len, load_cbs_len_ro (p := pExt) (by fperm hmG), ?_⟩
    cases e2Rem with
    | cons bR rR =>
      have hNe0 : (cExt3.len != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
        have hlt : (bR :: rR).length < 2 ^ 64 := by have := cExt2.len.isLt; omega
        simp only [cExt3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
      exact ⟨fun _ => hFail mG
          (by have r1 := cbs_At_to_region (p := pVal) (by fperm hmG)
              have r2 := cbs_At_to_region (p := pExt) (by fperm r1); fperm r2)
          (by have h04 : derGetTlv ext2 0x04 = some (valBs, bR :: rR) := hD04; simp [h04]),
        fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
    | nil =>
      have hEq0 : (cExt3.len != 0#64) = false := by simp [cExt3]
      refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
      have hD04' : derGetTlv ext2 0x04 = some (valBs, []) := hD04
      have hValLen : valBs.length = cVal.len.toNat := by
        simp [cVal, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := cExt2.len.isLt; omega : valBs.length < 2 ^ 64)]
      have hfbValM : X509FrameBytesReadable ro mG F cVal.data valBs := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfb (mem_inter_ro_of_same_dom hdomG))
          (off := hdr04) (len := valBs.length) (by omega) (hExt2Len ▸ Nat.le_of_lt cExt2.len.isLt)
        exact (derGetTlv_some_slice hD04).2.2.1.symm ▸ h
      exact hNext valBs cVal mG hD04' hValLen (ptr_add_ne_zero hExt2Ne hExt2NW (by omega))
        (ptr_add_no_wrap hExt2NW (by omega))
        (by have r := cbs_At_to_region (p := pExt) (by fperm hmG); fperm r) hdomG hfbValM

private theorem v3Uid81_eq (ver : Nat) (bs : List UInt8) :
    (match bs with
     | 0x81 :: _ =>
       if decide (ver < 1) then none
       else match derGetTlv bs 0x81 with
       | some (uid, rest) => if derBitstringValid uid then some rest else none
       | none => none
     | _ => some bs) = v3UidStep ver 0x81 bs := by
  cases bs with
  | nil => rfl
  | cons b0 tl =>
    dsimp only [v3UidStep]; by_cases hb : b0 = 0x81
    · subst hb; simp
    · rw [beq_eq_false_iff_ne.mpr hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hb
      · rfl

private theorem v3Uid82_eq (ver : Nat) (bs : List UInt8) :
    (match bs with
     | 0x82 :: _ =>
       if decide (ver < 1) then none
       else match derGetTlv bs 0x82 with
       | some (uid, rest) => if derBitstringValid uid then some rest else none
       | none => none
     | _ => some bs) = v3UidStep ver 0x82 bs := by
  cases bs with
  | nil => rfl
  | cons b0 tl =>
    dsimp only [v3UidStep]; by_cases hb : b0 = 0x82
    · subst hb; simp
    · rw [beq_eq_false_iff_ne.mpr hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hb
      · rfl

private theorem checkV3ExtensionsFull_unfold_uid (bs0 : List UInt8) (ver cm db : Nat) :
    checkV3ExtensionsFull bs0 ver cm db =
      (match v3UidStep ver 0x81 bs0 with
       | none => false
       | some t1 =>
         match v3UidStep ver 0x82 t1 with
         | none => false
         | some t2 =>
           match (if t2.isEmpty then some ({} : X509ExtState)
                  else if ver != 2 then none
                  else match derGetTlv t2 0xa3 with
                  | some (ew, []) =>
                    match derGetTlv ew 0x30 with
                    | some (es, []) => checkV3ExtListFull es.length es {}
                    | _ => none
                  | _ => none) with
           | none => false
           | some st =>
             if cm == 1 then
               st.bcCa && (!st.hasPathlen || decide (db ≤ st.pathlen)) &&
                 (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)
             else if cm == 0 then
               !st.seenKu || (st.kuByte1 &&& 0x80) != 0
             else
               let need : UInt8 := if st.bcCa then 0x84 else 0x80
               !st.seenKu || (st.kuByte1 &&& need) != 0) := by
  unfold checkV3ExtensionsFull; dsimp only
  have h1 :
      (match bs0 with
       | 0x81 :: _ =>
         if decide (ver < 1) then none
         else match derGetTlv bs0 0x81 with
         | some (uid, rest) => if derBitstringValid uid then some rest else none
         | none => none
       | _ => some bs0) = v3UidStep ver 0x81 bs0 := v3Uid81_eq ver bs0
  change (match
      (match bs0 with
       | 0x81 :: _ =>
         if decide (ver < 1) then none
         else match derGetTlv bs0 0x81 with
         | some (uid, rest) => if derBitstringValid uid then some rest else none
         | none => none
       | _ => some bs0) with
    | none => false
    | some t1 =>
      match
        (match t1 with
         | 0x82 :: _ =>
           if decide (ver < 1) then none
           else match derGetTlv t1 0x82 with
           | some (uid, rest) => if derBitstringValid uid then some rest else none
           | none => none
         | _ => some t1) with
      | none => false
      | some t2 => _) = _
  rw [h1]; cases v3UidStep ver 0x81 bs0 with
  | none => rfl
  | some t1 => dsimp only; rw [v3Uid82_eq]; cases v3UidStep ver 0x82 t1 <;> rfl

/-- Optional unique-ID branch (`0x81` / `0x82`) handling both empty and non-empty `tbs`. -/
private theorem wpRoInd_v3_uid_opt_join {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs : BitVec 64} {version : BitVec 8} {tag32 : BitVec 32}
    {tbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {J : Cont []} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (htgFit : tag32.toNat < 256) (hbsLen : bs.length = tbs.len.toNat)
    (hm : (Eq (tbs.At pTbs) ⋆ R) m)
    (hNonE : bs ≠ [] → x509NullReserved ro m ∧ pTbs ≠ 0#64 ∧ tbs.data ≠ 0#64 ∧
      tbs.data.toNat + bs.length < 2 ^ 64 ∧ X509FrameBytesReadable ro m R tbs.data bs)
    (hFail : ∀ m', (region pTbs 16 ⋆ R) m' →
      v3UidStep version.toNat (UInt8.ofBitVec (tag32.setWidth 8)) bs = none →
      dFail (0#32, ()) m')
    (hOk : ∀ (tbs' : CBS) (bs' : List UInt8) (m' : Mem 64),
      v3UidStep version.toNat (UInt8.ofBitVec (tag32.setWidth 8)) bs = some bs' →
      bs'.length = tbs'.len.toNat → (Eq (tbs'.At pTbs) ⋆ R) m' →
      (bs' ≠ [] → x509NullReserved ro m' ∧ pTbs ≠ 0#64 ∧ tbs'.data ≠ 0#64 ∧
        tbs'.data.toNat + bs'.length < 2 ^ 64 ∧ X509FrameBytesReadable ro m' R tbs'.data bs') →
      J () m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pTbs, Arg.imm 8#64, ()) } fun lp =>
       .load i64 (Arg.var lp.fst) fun tl =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var tl, Arg.imm 0#64, ()) } fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (.load i64 (Arg.var pTbs) fun td =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var td, Arg.var z0.fst, ()) } fun a0 =>
          .load i8 (Arg.var a0.fst) fun b0 =>
          .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b0, ()) } fun w0 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var w0.fst, Arg.imm tag32, ()) } fun eqT =>
          .jnz (Arg.var eqT.fst)
            (.stackalloc 16 8 (ts := [i32, i32]) (fun pUid dUid =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pUid)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pUid, Arg.imm 8#64, ()) } fun u1 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
               (.let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var version, ()) } fun vw =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                        args := (Arg.var vw.fst, Arg.imm 1#32, ()) } fun vlt =>
                .jnz (Arg.var vlt.fst) (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ()))
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm tag32, ()) } fun tg =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pTbs, Arg.var tg.fst, Arg.var pUid, ()) fun r1 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                   .jnz (Arg.var ok1.fst)
                     (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
                       (Arg.var pUid, ()) fun r2 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                      .jnz (Arg.var ok2.fst)
                        (.jump dUid (Arg.imm 0#32, Arg.imm 0#32, ()))
                        (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ())))
                     (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ())))))) fun r =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
             .jnz (Arg.var isOk.fst) (.jump J ()) (.jump dFail (Arg.var r.snd.fst, ())))
            (.jump J ()))
         (.jump J ())) m := by
  by_cases hE : bs = []
  · subst hE
    have hl0 : tbs.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hbsLen]; rfl)
    refine ⟨tbs.len, load_cbs_len_ro (p := pTbs) hm, ?_⟩
    have hgt : (0#64 : BitVec 64).ult tbs.len = false := by rw [hl0]; rfl
    exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide),
      fun _ => hOk tbs [] m rfl hbsLen hm fun h => absurd rfl h⟩
  cases bs with
  | nil => exact absurd rfl hE
  | cons b0 r0 =>
    obtain ⟨hNull, hpNe, hdNe, hNW, hfb⟩ := hNonE hE
    exact wpRoInd_v3_opt_uid hDer hBs hpNe htgFit hbsLen hm (fun _ => ⟨hNull, hdNe, hNW, hfb⟩)
      (fun m' hm' hWhy => hFail m' hm' (v3UidStep_none_of_fail (bs := b0 :: r0) hWhy))
      fun tbs' bs' m' hlen hm' hNonE' hStep =>
        hOk tbs' bs' m' (v3UidStep_some_of_ok (bs := b0 :: r0) hStep) hlen hm' fun hne =>
          let ⟨a, b, c, d⟩ := hNonE' hne; ⟨a, hpNe, b, c, d⟩

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_v3_extensions`. -/
public theorem asym_check_v3_extensions_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3Spec ro))
    (hPl : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro)) :
    ∀ a m Q X, asymCheckV3ExtensionsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_v3_extensions_body a m Q X := by
  rintro ⟨tbsPtr, version, certMode, depthBelow, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_check_v3_extensions_body
  dsimp only [asymCheckV3ExtensionsSpec] at hspec
  by_cases hp0 : tbsPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨tbs0, R0, hmTbs0, hBody⟩ := hspec
  refine wpRoInd_sa_cbs_copy hmTbs0 fun pTbs m1 hm1 hDisj1 hNull1 dTbs hdTbs => ?_
  have hRetVal : ∀ (rv : BitVec 32) mF, (region pTbs 16 ⋆ Eq m) mF → Q (rv, ()) m →
      dTbs (rv, ()) mF := fun rv mF hmF hq =>
    hdTbs (rv, ()) mF (Eq m) (by fperm hmF) fun _ heq => heq ▸ hq
  obtain ⟨bs0, hbs0Len, hNonE0, hQFull⟩ :
      ∃ bs0 : List UInt8,
        bs0.length = tbs0.len.toNat ∧
        (bs0 ≠ [] → x509NullReserved ro m1 ∧ pTbs ≠ 0#64 ∧ tbs0.data ≠ 0#64 ∧
          tbs0.data.toNat + bs0.length < 2 ^ 64 ∧
          X509FrameBytesReadable ro m1 (Eq m) tbs0.data bs0) ∧
        Q (if checkV3ExtensionsFull bs0 version.toNat certMode.toNat depthBelow.toNat
           then 1#32 else 0#32, ()) m := by
    by_cases hl0 : tbs0.len = 0#64
    · rw [ite_eq_left hl0] at hBody
      exact ⟨[], by rw [hl0]; rfl, fun h => absurd rfl h, hBody⟩
    · rw [ite_eq_right hl0] at hBody
      obtain ⟨hNull0, bs, hlen, hdNe, hnw, hbr, hq⟩ := hBody
      obtain ⟨hNull1', hpTbsNe⟩ := hNull1 hNull0
      exact ⟨bs, hlen, fun _ => ⟨hNull1', hpTbsNe, hdNe, hnw, x509Fbr_of_bytesReadable hbr hDisj1⟩,
        hq⟩
  refine wpRoInd_join_group (fun () m2 =>
      ∃ (tbs1 : CBS) (t1 : List UInt8),
        v3UidStep version.toNat 0x81 bs0 = some t1 ∧ t1.length = tbs1.len.toNat ∧
        (Eq (tbs1.At pTbs) ⋆ Eq m) m2 ∧
        (t1 ≠ [] → x509NullReserved ro m2 ∧ pTbs ≠ 0#64 ∧ tbs1.data ≠ 0#64 ∧
          tbs1.data.toNat + t1.length < 2 ^ 64 ∧
          X509FrameBytesReadable ro m2 (Eq m) tbs1.data t1)) ?_ ?_
  · rintro _ ⟨⟩ m2 ⟨tbs1, t1, hs1, ht1Len, hm2, hNonE1⟩
    refine wpRoInd_join_group (fun () m3 =>
        ∃ (tbs2 : CBS) (t2 : List UInt8),
          v3UidStep version.toNat 0x82 t1 = some t2 ∧ t2.length = tbs2.len.toNat ∧
          (Eq (tbs2.At pTbs) ⋆ Eq m) m3 ∧
          (t2 ≠ [] → x509NullReserved ro m3 ∧ pTbs ≠ 0#64 ∧ tbs2.data ≠ 0#64 ∧
            tbs2.data.toNat + t2.length < 2 ^ 64 ∧
            X509FrameBytesReadable ro m3 (Eq m) tbs2.data t2)) ?_ ?_
    · rintro _ ⟨⟩ m3 ⟨tbs2, t2, hs2, ht2Len, hm3, hNonE2⟩
      let extSt? : Option X509ExtState :=
        if t2.isEmpty then some {}
        else if version.toNat != 2 then none
        else match derGetTlv t2 0xa3 with
        | some (ew, []) =>
          match derGetTlv ew 0x30 with
          | some (es, []) => checkV3ExtListFull es.length es {}
          | _ => none
        | _ => none
      have hFullT2 : checkV3ExtensionsFull bs0 version.toNat certMode.toNat depthBelow.toNat =
          (match extSt? with
           | none => false
           | some st =>
             if certMode.toNat == 1 then
               st.bcCa && (!st.hasPathlen || decide (depthBelow.toNat ≤ st.pathlen)) &&
                 (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)
             else if certMode.toNat == 0 then
               !st.seenKu || (st.kuByte1 &&& 0x80) != 0
             else
               let need : UInt8 := if st.bcCa then 0x84 else 0x80
               !st.seenKu || (st.kuByte1 &&& need) != 0) := by
        rw [checkV3ExtensionsFull_unfold_uid, hs1]; dsimp only; rw [hs2]
      refine wpRoInd_sa_pathlen_zero (H := Eq m3) rfl
        fun pPath m4s hm4b hDisj4s hNull4sFn dPath hdPath => ?_
      have hm4sS : (cell64 pPath 0#64 ⋆ Eq (tbs2.At pTbs) ⋆ Eq m) m4s := by
        have h := sep_subst_eq_l (by fperm hm4b) hm3; fperm h
      have hRetPath : ∀ (rv : BitVec 32) mF pl',
          (cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) mF → Q (rv, ()) m → dPath (rv, ()) mF :=
        fun rv mF pl' hmF hq =>
          hdPath (rv, ()) mF (region pTbs 16 ⋆ Eq m)
            (by have h1 : (cell64 pPath pl' ⋆ (region pTbs 16 ⋆ Eq m)) mF := by fperm hmF
                have r := sep_mono (fun _ h => cell_to_region (b := 8)
                  (by rw [← cell64_eq_cell]; exact h)) h1; fperm r)
            fun m' hm' => hRetVal rv m' hm' hq
      refine wpRoInd_join_group (fun (s0, s1, s2, s3, s4, ()) mj =>
          ∃ st : X509ExtState,
            extSt? = some st ∧ st.pathlen < 2 ^ 64 ∧
            s0 = boolU8 st.seenBc ∧ s1 = boolU8 st.bcCa ∧ s2 = boolU8 st.hasPathlen ∧
            s3 = boolU8 st.seenKu ∧ s4 = st.kuByte1.toBitVec ∧
            (cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16 ⋆ Eq m) mj) ?_ ?_
      · rintro _ ⟨s0, s1, s2, s3, s4, ⟨⟩⟩ mj ⟨st, hExtS, hPlLt, rfl, rfl, rfl, rfl, rfl, hmj⟩
        exact wpRoInd_v3_policy hPlLt (by fperm hmj) fun rv hrv =>
          hRetPath rv mj _ hmj (by rw [hFullT2, hExtS] at hQFull; rw [hrv]; exact hQFull)
      · intro JPol hJPol
        refine ⟨tbs2.len, load_cbs_len_ro (p := pTbs) (by fperm hm4sS), ?_⟩
        cases t2 with
        | nil =>
          have hl0 : tbs2.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← ht2Len]; rfl)
          have hgt : (0#64 : BitVec 64).ult tbs2.len = false := by rw [hl0]; rfl
          exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ =>
            hJPol (0#8, 0#8, 0#8, 0#8, 0#8, ()) m4s ⟨{}, rfl, by decide, rfl, rfl, rfl, rfl, rfl,
              by have r := cbs_At_to_region (p := pTbs) (by fperm hm4sS); fperm r⟩⟩
        | cons t2b t2Rest =>
          obtain ⟨hNull3, hpTbsNe, hd2Ne, h2NW, hfb2⟩ := hNonE2 (List.cons_ne_nil _ _)
          obtain ⟨hNull4s, hpPathNe⟩ := hNull4sFn hNull3
          have hfb4s : X509FrameBytesReadable ro m4s (Eq m) tbs2.data (t2b :: t2Rest) :=
            frameBytesReadable_ro_inter hfb2 hDisj4s
          have hgt : (0#64 : BitVec 64).ult tbs2.len = true := by
            simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
            rw [← ht2Len]; simp
          refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
          have hFailExt : ∀ mF pl', (cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) mF →
              extSt? = none → dPath (0#32, ()) mF := fun mF pl' hmF hN =>
            hRetPath 0#32 mF pl' hmF (by rw [hFullT2, hN] at hQFull; exact hQFull)
          by_cases hv2 : version.toNat ≠ 2
          · have hNe2 : (BitVec.setWidth 32 version != 2#32) = true := by
              rw [bne_iff_ne]; intro heq; apply hv2
              have := congrArg BitVec.toNat heq
              rwa [Base.bv_zext_toNat (m := 8) (n := 32) (by decide)] at this
            exact ⟨fun _ => hFailExt m4s 0#64
                (by have r := cbs_At_to_region (p := pTbs) (by fperm hm4sS); fperm r)
                (by simp [extSt?, hv2]),
              fun hf => absurd (hNe2.symm.trans hf) (by decide)⟩
          have hvEq2 : version.toNat = 2 := Classical.not_not.mp hv2
          have hEq2 : (BitVec.setWidth 32 version != 2#32) = false := by
            rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
            rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), hvEq2]; rfl
          refine ⟨fun ht => absurd (hEq2.symm.trans ht) (by decide), fun _ => ?_⟩
          refine wpRoInd_sa_cbs_zero (H := Eq m4s) rfl fun pEw m5 hm5 hDisj5 hNull5 dEw hdEw => ?_
          obtain ⟨hNull5', hpEwNe⟩ := hNull5 hNull4s
          refine wpRoInd_sa_cbs_zero (H := Eq m5) rfl fun pEs m6 hm6 hDisj6 hNull6 dEs hdEs => ?_
          obtain ⟨hNull6', hpEsNe⟩ := hNull6 hNull5'
          have hm6S : (region pEs 16 ⋆ region pEw 16 ⋆ cell64 pPath 0#64 ⋆
              Eq (tbs2.At pTbs) ⋆ Eq m) m6 := by
            have h1 := sep_subst_eq_l (by fperm hm5) hm4sS
            have h2 := sep_subst_eq_l (by fperm hm6) h1; fperm h2
          have hfb6 : X509FrameBytesReadable ro m6 (Eq m) tbs2.data (t2b :: t2Rest) :=
            frameBytesReadable_ro_inter hfb4s (fun h => hDisj6 (hDisj5 h))
          have hExitEsFail : ∀ mF pl' s0 s1 s2 s3 s4,
              (region pEs 16 ⋆ region pEw 16 ⋆ cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) mF →
              extSt? = none → dEs (1000#32, s0, s1, s2, s3, s4, 0#32, ()) mF :=
            fun mF pl' s0 s1 s2 s3 s4 hmF hN =>
              hdEs (1000#32, s0, s1, s2, s3, s4, 0#32, ()) mF
                (region pEw 16 ⋆ cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) (by fperm hmF)
                fun m' hm' => ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                  fun _ => hdEw (1000#32, 0#8, 0#8, 0#8, 0#8, 0#8, 0#32, ()) m'
                    (cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) (by fperm hm') fun m'' hm'' =>
                    ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                     fun _ => hFailExt m'' pl' hm'' hN⟩⟩
          have hExitEsOk : ∀ mF (st : X509ExtState),
              extSt? = some st → st.pathlen < 2 ^ 64 →
              (region pEs 16 ⋆ region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                region pTbs 16 ⋆ Eq m) mF →
              dEs (0#32, boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
                boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) mF :=
            fun mF st hS hPlLt hmF =>
              hdEs (0#32, boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
                  boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) mF
                (region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                  region pTbs 16 ⋆ Eq m) (by fperm hmF) fun m' hm' =>
                ⟨fun _ => hdEw (0#32, boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
                    boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) m'
                  (cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16 ⋆ Eq m) (by fperm hm')
                  fun m'' hm'' =>
                    ⟨fun _ => hJPol (boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
                        boolU8 st.seenKu, st.kuByte1.toBitVec, ()) m''
                      ⟨st, hS, hPlLt, rfl, rfl, rfl, rfl, rfl, hm''⟩,
                     fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩,
                 fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
          refine wpRoInd_v3_exts_unwrap_body hDer hpTbsNe hpEwNe hpEsNe hd2Ne ht2Len h2NW
            (by fperm hm6S : (Eq (tbs2.At pTbs) ⋆ region pEw 16 ⋆ region pEs 16 ⋆
              cell64 pPath 0#64 ⋆ Eq m) m6) hfb6 ?_ ?_
          · intro mF hmF hCond
            refine hExitEsFail mF 0#64 0#8 0#8 0#8 0#8 0#8 (by fperm hmF) ?_
            dsimp only [extSt?]; simp only [hvEq2, bne_self_eq_false, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            cases hA : derGetTlv (t2b :: t2Rest) 0xa3 with
            | none => rfl
            | some p =>
              rcases p with ⟨ew, rem⟩; cases rem with
              | cons _ _ => rfl
              | nil =>
                rw [hA] at hCond; dsimp only at hCond ⊢
                cases hE : derGetTlv ew 0x30 with
                | none => rfl
                | some q =>
                  rcases q with ⟨_, er⟩; cases er with
                  | cons _ _ => rfl
                  | nil => rw [hE] at hCond; exact False.elim hCond
          · intro ewBs esBs cEs0 m8 hDa3' hD30' hEs0Len hEs0Ne hEs0NW hm8EwR hdom68 hfbEs0M
            have hExtEq : extSt? = checkV3ExtListFull esBs.length esBs {} := by
              simp [extSt?, hvEq2, hDa3', hD30']
            have hNull8 := nullReserved_of_same_dom hdom68 hNull6'
            refine wpRoInd_loop_group (fun remL (s0, s1, s2, s3, s4, ()) mL =>
                ∃ (cEs : CBS) (curBs : List UInt8) (st : X509ExtState),
                  remL = curBs.length ∧ curBs.length = cEs.len.toNat ∧
                  s0 = boolU8 st.seenBc ∧ s1 = boolU8 st.bcCa ∧ s2 = boolU8 st.hasPathlen ∧
                  s3 = boolU8 st.seenKu ∧ s4 = st.kuByte1.toBitVec ∧ st.pathlen < 2 ^ 64 ∧
                  (!st.seenBc → st.bcCa = false ∧ st.hasPathlen = false) ∧
                  cEs.data ≠ 0#64 ∧ cEs.data.toNat + curBs.length < 2 ^ 64 ∧
                  x509NullReserved ro mL ∧
                  (Eq (cEs.At pEs) ⋆ region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                    region pTbs 16 ⋆ Eq m) mL ∧
                  X509FrameBytesReadable ro mL (Eq m) cEs.data curBs ∧
                  checkV3ExtListFull curBs.length curBs st = extSt?) ?_ fun JLoop hJLoop =>
              hJLoop esBs.length (0#8, 0#8, 0#8, 0#8, 0#8, ()) m8
                ⟨cEs0, esBs, {}, rfl, hEs0Len, rfl, rfl, rfl, rfl, rfl, by decide,
                  fun _ => ⟨rfl, rfl⟩, hEs0Ne, hEs0NW, hNull8, by fperm hm8EwR, hfbEs0M,
                  hExtEq.symm⟩
            intro JLoop _ ⟨s0, s1, s2, s3, s4, ⟨⟩⟩ mL ihL hInv
            rcases hInv with ⟨cEs, curBs, st, rfl, hcurLen, rfl, rfl, rfl, rfl, rfl, hPlLt,
              hClean, hEsNe, hEsNW, hNullL, hmL, hfbL, hInvEq⟩
            dsimp only [Blocks.get]
            refine ⟨cEs.len, load_cbs_len_ro (p := pEs) (by fperm hmL), ?_⟩
            cases curBs with
            | nil =>
              have hl0 : cEs.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hcurLen]; rfl)
              have hgt : (0#64 : BitVec 64).ult cEs.len = false := by rw [hl0]; rfl
              exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ =>
                hExitEsOk mL st (by rw [← hInvEq]; rfl) hPlLt
                  (by have r := cbs_At_to_region (p := pEs) (by fperm hmL); fperm r)⟩
            | cons e0 eRest =>
              have hgt : (0#64 : BitVec 64).ult cEs.len = true := by
                simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl,
                  decide_eq_true_eq]
                rw [← hcurLen]; simp
              refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
              refine wpRoInd_sa_cbs_zero (H := Eq mL) rfl
                fun pExt mA hmA hDisjA hNullA dExt hdExt => ?_
              obtain ⟨hNullA', hpExtNe⟩ := hNullA hNullL
              refine wpRoInd_sa_cbs_zero (H := Eq mA) rfl
                fun pOid mB hmB hDisjB hNullB dOid hdOid => ?_
              obtain ⟨hNullB', hpOidNe⟩ := hNullB hNullA'
              refine wpRoInd_sa_cbs_zero (H := Eq mB) rfl
                fun pVal mC hmC hDisjC hNullC dVal hdVal => ?_
              obtain ⟨hNullC', hpValNe⟩ := hNullC hNullB'
              have hmCS : (region pVal 16 ⋆ region pOid 16 ⋆ region pExt 16 ⋆ Eq (cEs.At pEs) ⋆
                  region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                  region pTbs 16 ⋆ Eq m) mC := by
                have h1 := sep_subst_eq_l (by fperm hmA) hmL
                have h2 := sep_subst_eq_l (by fperm hmB) h1
                have h3 := sep_subst_eq_l (by fperm hmC) h2; fperm h3
              have hfbC : X509FrameBytesReadable ro mC (Eq m) cEs.data (e0 :: eRest) :=
                frameBytesReadable_ro_inter hfbL (fun h => hDisjC (hDisjB (hDisjA h)))
              have hPopFail : ∀ mF pl' u0 u1 u2 u3 u4,
                  (region pVal 16 ⋆ region pOid 16 ⋆ region pExt 16 ⋆ region pEs 16 ⋆
                    region pEw 16 ⋆ cell64 pPath pl' ⋆ region pTbs 16 ⋆ Eq m) mF →
                  v3ExtIterStep st (e0 :: eRest) = none →
                  dVal (1000#32, u0, u1, u2, u3, u4, 0#32, ()) mF :=
                fun mF pl' u0 u1 u2 u3 u4 hmF hN =>
                  let Base := region pEs 16 ⋆ region pEw 16 ⋆ cell64 pPath pl' ⋆
                    region pTbs 16 ⋆ Eq m
                  have hExtN : extSt? = none := by rw [← hInvEq, checkV3ExtListFull_cons_eq, hN]
                  hdVal (1000#32, u0, u1, u2, u3, u4, 0#32, ()) mF
                    (region pOid 16 ⋆ region pExt 16 ⋆ Base) (by dsimp only [Base]; fperm hmF)
                    fun m1' hm1' =>
                    ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                     fun _ => hdOid (1000#32, boolU8 st.seenBc, boolU8 st.bcCa,
                        boolU8 st.hasPathlen, boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) m1'
                        (region pExt 16 ⋆ Base) (by fperm hm1') fun m2' hm2' =>
                        ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                         fun _ => hdExt (1000#32, boolU8 st.seenBc, boolU8 st.bcCa,
                            boolU8 st.hasPathlen, boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ())
                            m2' Base (by fperm hm2') fun m3' hm3' =>
                            ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
                             fun _ => hExitEsFail m3' pl' 0#8 0#8 0#8 0#8 0#8 hm3' hExtN⟩⟩⟩
              refine wpRoInd_v3_ext_iter_prefix hDer hpEsNe hpExtNe hpOidNe hEsNe hcurLen hEsNW
                (by fperm hmCS : (Eq (cEs.At pEs) ⋆ region pExt 16 ⋆ region pOid 16 ⋆
                  (region pVal 16 ⋆ region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                    region pTbs 16) ⋆ Eq m) mC) hfbC ?_ ?_
              · intro mF hmF hCond
                refine hPopFail mF _ _ _ _ _ _ (by fperm hmF) ?_
                unfold v3ExtIterStep
                cases hE : derGetTlv (e0 :: eRest) 0x30 with
                | none => rfl
                | some p =>
                  rcases p with ⟨ext0, _⟩; rw [hE] at hCond; dsimp only at hCond ⊢
                  cases hO : derGetTlv ext0 0x06 with
                  | none => rfl
                  | some q =>
                    rcases q with ⟨oidBs, _⟩; cases oidBs with
                    | nil => rfl
                    | cons _ _ => rw [hO] at hCond; exact False.elim hCond
              · intro ext0 restExts ext1 o0 oRest cEs' cExt1 cOid mE hDExt' hDOid' hRestLt
                  hRestLen hExt1Len hOidLen hRestNe hRestNW hExt1Ne hExt1NW hmE hdomCE
                  hfbRestM hfbOidM hfbExt1M
                have hNullE := nullReserved_of_same_dom hdomCE hNullC'
                refine wpRoInd_join_group (fun (cr8, ()) mF =>
                    ∃ (crit : Bool) (cExt2 : CBS) (ext2 : List UInt8),
                      cr8 = boolU8 crit ∧ ext2.length = cExt2.len.toNat ∧
                      (Eq (cExt2.At pExt) ⋆ Eq (cOid.At pOid) ⋆ region pVal 16 ⋆
                        Eq (cEs'.At pEs) ⋆ region pEw 16 ⋆
                        cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16 ⋆ Eq m) mF ∧
                      (∀ a, a ∈ mC ↔ a ∈ mF) ∧ cExt2.data ≠ 0#64 ∧
                      cExt2.data.toNat + ext2.length < 2 ^ 64 ∧
                      X509FrameBytesReadable ro mF (Eq m) cExt2.data ext2 ∧
                      v3OptBoolStep ext1 = some (crit, ext2)) ?_ ?_
                · rintro _ ⟨cr8, ⟨⟩⟩ mF ⟨crit, cExt2, ext2, rfl, hExt2Len, hmF, hdomF,
                    hExt2Ne, hExt2NW, hfbExt2M, hCritEq⟩
                  refine wpRoInd_v3_ext_val04_step hDer hpExtNe hpValNe hExt2Ne hExt2Len hExt2NW
                    (by fperm hmF : (Eq (cExt2.At pExt) ⋆ region pVal 16 ⋆
                      (Eq (cOid.At pOid) ⋆ Eq (cEs'.At pEs) ⋆ region pEw 16 ⋆
                        cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16) ⋆ Eq m) mF)
                    hfbExt2M ?_ ?_
                  · intro mG hmG hCond
                    refine hPopFail mG _ _ _ _ _ _
                      (by have r1 := cbs_At_to_region (p := pOid) (by fperm hmG)
                          have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2) ?_
                    unfold v3ExtIterStep; simp only [hDExt', hDOid', hCritEq]
                    cases hV : derGetTlv ext2 0x04 with
                    | none => rfl
                    | some p =>
                      rcases p with ⟨_, r⟩; cases r with
                      | cons _ _ => rfl
                      | nil => rw [hV] at hCond; exact False.elim hCond
                  · intro valBs cVal mG hD04' hValLen hValNe hValNW hmGExtR hdomG hfbValM
                    have hdomCG : ∀ a, a ∈ mC ↔ a ∈ mG := fun a => (hdomF a).trans (hdomG a)
                    have hNullG := nullReserved_of_same_dom hdomCG hNullC'
                    have hBrOidG : BytesReadable ro mG cOid.data (o0 :: oRest) :=
                      bytesReadable_of_frame (by fperm hmGExtR : (_ ⋆ Eq m) mG)
                        (frameBytesReadable_ro_inter hfbOidM
                          (mem_inter_ro_of_same_dom fun a => (hdomCE a).symm.trans (hdomCG a)))
                    refine wpRoInd_join_group (fun (n0, n1, n2, n3, n4, ()) mH =>
                        ∃ st' : X509ExtState,
                          n0 = boolU8 st'.seenBc ∧ n1 = boolU8 st'.bcCa ∧
                          n2 = boolU8 st'.hasPathlen ∧ n3 = boolU8 st'.seenKu ∧
                          n4 = st'.kuByte1.toBitVec ∧ st'.pathlen < 2 ^ 64 ∧
                          (!st'.seenBc → st'.bcCa = false ∧ st'.hasPathlen = false) ∧
                          (region pVal 16 ⋆ region pOid 16 ⋆ region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆
                            region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆
                            region pTbs 16 ⋆ Eq m) mH ∧
                          (∀ a, a ∈ mC ↔ a ∈ mH) ∧
                          v3ExtIterStep st (e0 :: eRest) = some (st', restExts)) ?_ ?_
                    · rintro _ ⟨n0, n1, n2, n3, n4, ⟨⟩⟩ mH
                        ⟨st', rfl, rfl, rfl, rfl, rfl, hPlLt', hClean', hmH, hdomH, hStepS⟩
                      have hmH1 := pop_region_same_dom hmC
                        (by fperm hmH : ((region pOid 16 ⋆ region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆
                          region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆
                          region pTbs 16 ⋆ Eq m) ⋆ region pVal 16) mH) hdomH
                      refine hdVal (0#32, boolU8 st'.seenBc, boolU8 st'.bcCa,
                          boolU8 st'.hasPathlen, boolU8 st'.seenKu, st'.kuByte1.toBitVec, 0#32, ())
                        mH _ hmH1 fun m1' ⟨hm1', hdom1'⟩ =>
                        ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf)
                          (by decide)⟩
                      have hmH2 := pop_region_same_dom hmB
                        (by fperm hm1' : ((region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆ region pEw 16 ⋆
                          cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆ region pTbs 16 ⋆ Eq m) ⋆
                          region pOid 16) m1') hdom1'
                      refine hdOid (0#32, boolU8 st'.seenBc, boolU8 st'.bcCa,
                          boolU8 st'.hasPathlen, boolU8 st'.seenKu, st'.kuByte1.toBitVec, 0#32, ())
                        m1' _ hmH2 fun m2' ⟨hm2', hdom2'⟩ =>
                        ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf)
                          (by decide)⟩
                      have hmH3 := pop_region_same_dom hmA
                        (by fperm hm2' : ((Eq (cEs'.At pEs) ⋆ region pEw 16 ⋆
                          cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆ region pTbs 16 ⋆ Eq m) ⋆
                          region pExt 16) m2') hdom2'
                      refine hdExt (0#32, boolU8 st'.seenBc, boolU8 st'.bcCa,
                          boolU8 st'.hasPathlen, boolU8 st'.seenKu, st'.kuByte1.toBitVec, 0#32, ())
                        m2' _ hmH3 fun m3' ⟨hm3', hdom3'⟩ =>
                        ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf)
                          (by decide)⟩
                      have hfbRest3 : X509FrameBytesReadable ro m3' (Eq m) cEs'.data restExts :=
                        frameBytesReadable_ro_inter hfbRestM (inter_ro_empty_of_sub fun a ha =>
                          (hdomCE a).mp
                            (mem_of_sep_eq_l (by fperm hmC : (Eq mB ⋆ _) mC)
                              (mem_of_sep_eq_l (by fperm hmB : (Eq mA ⋆ _) mB)
                                (mem_of_sep_eq_l (by fperm hmA : (Eq mL ⋆ _) mA)
                                  ((hdom3' a).mpr ha)))))
                      exact ihL restExts.length (boolU8 st'.seenBc, boolU8 st'.bcCa,
                          boolU8 st'.hasPathlen, boolU8 st'.seenKu, st'.kuByte1.toBitVec, ())
                        m3' hRestLt
                        ⟨cEs', restExts, st', rfl, hRestLen, rfl, rfl, rfl, rfl, rfl, hPlLt',
                          hClean', hRestNe, hRestNW, nullReserved_of_same_dom hdom3' hNullL, hm3',
                          hfbRest3, by rw [← hInvEq, checkV3ExtListFull_cons_eq, hStepS]⟩
                    · intro JExt hJExt
                      refine wpRoInd_call_oid_ptr_jnz hOid hOidLen (by fperm hmGExtR) hBrOidG ?_ ?_
                      · intro hIsBc
                        have hBcEq : ((o0 :: oRest) == [0x55, 0x1d, 0x13]) = true := by
                          rw [hIsBc]; rfl
                        refine wpRoInd_v3_ext_bc
                          (Rest := Eq (cOid.At pOid) ⋆ region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆
                            region pEw 16 ⋆ region pTbs 16)
                          (F := Eq m) hDer hPl hpValNe hpPathNe hNullG hValNe hValNW hValLen hPlLt
                          hClean (by fperm hmGExtR) hfbValM
                          (fun m' pl' hm' _ hN => hPopFail m' pl' _ _ _ _ _
                            (by have r1 := cbs_At_to_region (p := pOid) (by fperm hm')
                                have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2)
                            (by simp [v3ExtIterStep, hDExt', hDOid', hCritEq, hD04', hBcEq, hN]))
                          fun st' m' hPlLt' hClean' hm' hdom' hS =>
                            hJExt (boolU8 st'.seenBc, boolU8 st'.bcCa, boolU8 st'.hasPathlen,
                              boolU8 st'.seenKu, st'.kuByte1.toBitVec, ()) m'
                            ⟨st', rfl, rfl, rfl, rfl, rfl, hPlLt', hClean',
                              by have r := cbs_At_to_region (p := pOid) (by fperm hm'); fperm r,
                              fun a => (hdomCG a).trans (hdom' a),
                              by simp [v3ExtIterStep, hDExt', hDOid', hCritEq, hD04', hBcEq, hS]⟩
                      · intro hNotBc
                        have hBcF : ((o0 :: oRest) == [0x55, 0x1d, 0x13]) = false :=
                          beq_eq_false_iff_ne.mpr hNotBc
                        refine wpRoInd_v3_ext_ku_or_other
                          (Rest := region pExt 16 ⋆ Eq (cEs'.At pEs) ⋆ region pEw 16 ⋆
                            cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16)
                          (F := Eq m) hDer hOid hBs hpValNe hNullG hValNe hOidLen hValLen
                          (by fperm hmGExtR) hBrOidG hfbValM
                          (fun m' hm' _ hN => hPopFail m' _ _ _ _ _ _
                            (by have r := cbs_At_to_region (p := pEs) (by fperm hm'); fperm r)
                            (by simp [v3ExtIterStep, hDExt', hDOid', hCritEq, hD04', hBcF, hN]))
                          fun st' m' hm' hdom' hS =>
                            let hSame := kuOrOther_preserves_bc hS
                            hJExt (boolU8 st'.seenBc, boolU8 st'.bcCa, boolU8 st'.hasPathlen,
                              boolU8 st'.seenKu, st'.kuByte1.toBitVec, ()) m'
                            ⟨st', rfl, rfl, rfl, rfl, rfl, hSame.1 ▸ hPlLt,
                              by rw [hSame.2.1, hSame.2.2.1, hSame.2.2.2]; exact hClean,
                              by rw [hSame.1]; fperm hm', fun a => (hdomCG a).trans (hdom' a),
                              by simp [v3ExtIterStep, hDExt', hDOid', hCritEq, hD04', hBcF, hS]⟩
                · intro JCr hJCr
                  refine wpRoInd_v3_opt_bool
                    (Rest := Eq (cOid.At pOid) ⋆ region pVal 16 ⋆ Eq (cEs'.At pEs) ⋆
                      region pEw 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ region pTbs 16)
                    (F := Eq m)
                    (kFail := fun r => .jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc),
                      Arg.var (boolU8 st.bcCa), Arg.var (boolU8 st.hasPathlen),
                      Arg.var (boolU8 st.seenKu), Arg.var st.kuByte1.toBitVec, Arg.var r, ()))
                    hDer hpExtNe hNullE hExt1Ne hExt1NW hExt1Len (by fperm hmE) hfbExt1M
                    (fun m' hm' _ hN => hPopFail m' _ _ _ _ _ _
                      (by have r1 := cbs_At_to_region (p := pOid) (by fperm hm')
                          have r2 := cbs_At_to_region (p := pEs) (by fperm r1); fperm r2)
                      (by simp [v3ExtIterStep, hDExt', hDOid', hN]))
                    fun crit cExt2 ext2 mF hExt2Len hmF hdomF hExt2Ne hExt2NW hfbExt2 hCritEq =>
                      hJCr (boolU8 crit, ()) mF ⟨crit, cExt2, ext2, rfl, hExt2Len, by fperm hmF,
                        fun a => (hdomCE a).trans (hdomF a), hExt2Ne, hExt2NW, hfbExt2, hCritEq⟩
    · intro J2 hJ2
      exact wpRoInd_v3_uid_opt_join (tag32 := 130#32) hDer hBs (by decide) ht1Len hm2 hNonE1
        (fun m' hm' hN => hRetVal 0#32 m' hm' (by
          have hN' : v3UidStep version.toNat 0x82 t1 = none := hN
          have hF : checkV3ExtensionsFull bs0 version.toNat certMode.toNat depthBelow.toNat =
              false := by rw [checkV3ExtensionsFull_unfold_uid, hs1]; dsimp only; rw [hN']
          rw [hF] at hQFull; exact hQFull))
        fun tbs2 t2 m' hS ht2Len hm' hNonE' => hJ2 () m' ⟨tbs2, t2, hS, ht2Len, hm', hNonE'⟩
  · intro J1 hJ1
    exact wpRoInd_v3_uid_opt_join (tag32 := 129#32) hDer hBs (by decide) hbs0Len hm1 hNonE0
      (fun m' hm' hN => hRetVal 0#32 m' hm' (by
        have hN' : v3UidStep version.toNat 0x81 bs0 = none := hN
        have hF : checkV3ExtensionsFull bs0 version.toNat certMode.toNat depthBelow.toNat =
            false := by rw [checkV3ExtensionsFull_unfold_uid, hN']
        rw [hF] at hQFull; exact hQFull))
      fun tbs1 t1 m' hS ht1Len hm' hNonE' => hJ1 () m' ⟨tbs1, t1, hS, ht1Len, hm', hNonE'⟩

#assert_std3 asym_check_v3_extensions_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
