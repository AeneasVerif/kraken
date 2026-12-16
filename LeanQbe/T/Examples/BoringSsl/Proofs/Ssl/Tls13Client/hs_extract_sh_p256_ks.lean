/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `hs_extract_sh_p256_ks`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem extractShP256KsAux_ge_fuel :
    ∀ fuel1 fuel2 body pos endPos,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      extractShP256KsAux fuel1 body pos endPos = extractShP256KsAux fuel2 body pos endPos
  | 0, 0, _, _, _, _, _ => rfl
  | 0, f2 + 1, body, pos, endPos, h1, _ => by
    unfold extractShP256KsAux; rw [ite_eq_left (by omega : pos ≥ endPos)]
  | f1 + 1, 0, body, pos, endPos, _, h2 => by
    unfold extractShP256KsAux; rw [ite_eq_left (by omega : pos ≥ endPos)]
  | f1 + 1, f2 + 1, body, pos, endPos, h1, h2 => by
    unfold extractShP256KsAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]; dsimp only
      by_cases hmatch : (hsReadU16Nat body pos == 51 && hsReadU16Nat body (pos + 2) == 69 &&
          hsReadU16Nat body (pos + 4) == 0x0017 && hsReadU16Nat body (pos + 4 + 2) == 65) = true
      · rw [ite_eq_left hmatch, ite_eq_left hmatch]
      · rw [ite_eq_right hmatch, ite_eq_right hmatch]
        exact extractShP256KsAux_ge_fuel f1 f2 body _ endPos (by omega) (by omega)

private theorem shExtsWellFramedAux_ge_fuel :
    ∀ fuel1 fuel2 body pos endPos,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      shExtsWellFramedAux fuel1 body pos endPos = shExtsWellFramedAux fuel2 body pos endPos
  | 0, 0, _, _, _, _, _ => rfl
  | 0, f2 + 1, body, pos, endPos, h1, _ => by
    unfold shExtsWellFramedAux
    have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge]; simp [hge]
  | f1 + 1, 0, body, pos, endPos, _, h2 => by
    unfold shExtsWellFramedAux
    have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge]; simp [hge]
  | f1 + 1, f2 + 1, body, pos, endPos, h1, h2 => by
    unfold shExtsWellFramedAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h4 : pos + 4 > endPos
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]; dsimp only
        by_cases hel : pos + 4 + hsReadU16Nat body (pos + 2) > endPos
        · rw [ite_eq_left hel, ite_eq_left hel]
        · rw [ite_eq_right hel, ite_eq_right hel]
          exact shExtsWellFramedAux_ge_fuel f1 f2 body _ endPos (by omega) (by omega)

/-- `hs_extract_sh_p256_ks(hs, body_ptr, body_len)` extracts a 65-byte SEC1 P-256 ServerHello
`key_share` into `hs->peer_ecdhe_p256`. -/
public theorem hs_extract_sh_p256_ks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, hsExtractShP256KsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_extract_sh_p256_ks_body xs m Q X := by
  rintro ⟨hsPtr, bodyPtr, bodyLen, ⟨⟩⟩ m Q X ⟨hs, body, R, hbl, h38, hwf, hm, hfb, hQ0⟩
  unfold Func.wpRoInd hs_extract_sh_p256_ks_body
  have hbodyMax : body.length < 2 ^ 64 := hbl ▸ bodyLen.isLt
  have hbr : BytesReadable ro m bodyPtr body := frameBytesReadable_to_bytesReadable hm hfb
  have h34 : loadVal (roLoadMem ro.mem m) i8 (bodyPtr + 34#64) = some (body.getD 34 0).toBitVec :=
    load_byte_bytesReadable (by omega) hbodyMax hbr
  let sid := (body.getD 34 0).toNat
  have hsidLt : sid < 256 := (body.getD 34 0).toBitVec.isLt
  have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sid := by
    rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
  have hpos0To : ((35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec + 3).toNat =
      35 + sid + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hsidZ, show (35 : BitVec 64).toNat = 35 from rfl,
      show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hpos0Bv : (35 : BitVec 64) + BitVec.setWidth 64 (body.getD 34 0).toBitVec + 3 =
      BitVec.ofNat 64 (35 + sid + 3) :=
    BitVec.eq_of_toNat_eq (by rw [hpos0To, bv64_ofNat_toNat (by omega)])
  dsimp only [extractShP256KsPure] at hQ0
  dsimp only [shExtsWellFramed] at hwf
  rw [ite_eq_right (by omega : ¬ (body.length < 38))] at hQ0 hwf
  dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i16, i32, i64]
  refine ⟨_, h34, ?_⟩
  by_cases hp0 : 35 + sid + 3 + 2 > body.length
  · rw [ite_eq_left hp0] at hQ0
    have hgtT : BitVec.ult bodyLen (BitVec.ofNat 64 (35 + sid + 3) + 2) = true := by
      simp [BitVec.ult, BitVec.toNat_add, bv64_ofNat_toNat (by omega : 35 + sid + 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 35 + sid + 3 + 2 < 2 ^ 64), ← hbl, hp0]
    rw [hpos0Bv]
    exact ⟨fun _ => hQ0, fun hf => (by rw [hgtT] at hf; cases hf)⟩
  · rw [ite_eq_right hp0] at hQ0 hwf
    have hgtF : BitVec.ult bodyLen (BitVec.ofNat 64 (35 + sid + 3) + 2) = false := by
      simp [BitVec.ult, BitVec.toNat_add, bv64_ofNat_toNat (by omega : 35 + sid + 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 35 + sid + 3 + 2 < 2 ^ 64), ← hbl]; omega
    rw [hpos0Bv]
    refine ⟨fun ht => (by rw [hgtF] at ht; cases ht), fun _ => ?_⟩
    refine ⟨fun r m' => r.1 = hsReadU16At body (35 + sid + 3) ∧ m = m', X,
      hU16 _ _ _ _ (bytesReadable_hsReadU16 (by omega) hbodyMax hbr ⟨rfl, rfl⟩), ?_,
      fun _ _ _ _ hx => hx⟩
    rintro ⟨extsBv0, ⟨⟩⟩ m' ⟨hr, rfl⟩
    have hextsEq : extsBv0 = hsReadU16At body (35 + sid + 3) := hr
    subst hextsEq
    let extsBv := hsReadU16At body (35 + sid + 3)
    have hextsNat : extsBv.toNat = hsReadU16Nat body (35 + sid + 3) :=
      hsReadU16At_toNat body (35 + sid + 3)
    have hextsZ : (BitVec.setWidth 64 extsBv).toNat = hsReadU16Nat body (35 + sid + 3) := by
      rw [bv16_zext64_toNat, hextsNat]
    have hextsLt : hsReadU16Nat body (35 + sid + 3) < 65536 := hextsNat ▸ extsBv.isLt
    let pos1 := 35 + sid + 3 + 2
    have hpos1Bv : BitVec.ofNat 64 (35 + sid + 3) + 2 = BitVec.ofNat 64 pos1 := by
      rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_add_ofNat]
    have hendBv : BitVec.ofNat 64 pos1 + BitVec.setWidth 64 extsBv =
        BitVec.ofNat 64 (pos1 + hsReadU16Nat body (35 + sid + 3)) :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), hextsZ,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])
    by_cases hlenNe : pos1 + hsReadU16Nat body (35 + sid + 3) ≠ body.length
    · have hneB : (pos1 + hsReadU16Nat body (35 + sid + 3) != body.length) = true := by
        simp [hlenNe]
      rw [ite_eq_left hneB] at hQ0
      have hbvNe : BitVec.ofNat 64 (pos1 + hsReadU16Nat body (35 + sid + 3)) ≠ bodyLen := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv64_ofNat_toNat (by omega), ← hbl] at this; exact hlenNe this
      rw [hpos1Bv, hendBv]
      exact ⟨fun _ => hQ0, fun hf => absurd (by simpa using hf) hbvNe⟩
    · have hlenEq : pos1 + hsReadU16Nat body (35 + sid + 3) = body.length :=
        Classical.byContradiction hlenNe
      have hneF : ¬ ((pos1 + hsReadU16Nat body (35 + sid + 3) != body.length) = true) := by
        simp [hlenEq]
      rw [ite_eq_right hneF] at hQ0 hwf
      have hbvEq : BitVec.ofNat 64 (pos1 + hsReadU16Nat body (35 + sid + 3)) = bodyLen :=
        BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat (by omega), hlenEq, hbl])
      rw [hpos1Bv, hendBv, hbvEq]
      refine ⟨fun ht => by simp at ht, fun _ => ?_⟩
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) m' =>
        m = m' ∧ p.toNat ≤ body.length ∧
        shExtsWellFramedAux (body.length - p.toNat) body p.toNat body.length = true ∧
        match extractShP256KsAux (body.length - p.toNat) body p.toNat body.length with
        | none => Q (0#32, ()) m
        | some pk65 =>
          ∀ m', (Eq ((hs.set_peer_ecdhe_p256
            (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65)).At hsPtr) ⋆ R) m' →
            Q (1#32, ()) m'
      intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
      have hloop : ∀ (n : Nat) (p : BitVec 64) (m' : Mem 64),
          body.length - p.toNat = n → Inv (p, ()) m' → J (p, ()) m' := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih_n =>
          intro p m' hn hInv
          refine hJ (p, ()) m' ?_
          have ih : ∀ (ys : Tup Val [i64]) (m'' : Mem 64),
              body.length - ys.1.toNat < body.length - p.toNat → Inv ys m'' → J ys m'' :=
            fun ⟨p', ⟨⟩⟩ m'' hlt hI => ih_n (body.length - p'.toNat) (hn ▸ hlt) p' m'' rfl hI
          rcases hInv with ⟨rfl, hpLe, hwfCur, hQ⟩
          by_cases hlt : p.toNat < body.length
          · obtain ⟨rem', hremEq⟩ := Nat.exists_eq_succ_of_ne_zero
              (by omega : body.length - p.toNat ≠ 0)
            rw [hremEq] at hQ hwfCur
            unfold shExtsWellFramedAux at hwfCur
            rw [ite_eq_right (by omega : ¬ (p.toNat ≥ body.length))] at hwfCur
            have h4Le : p.toNat + 4 ≤ body.length := Classical.byContradiction fun h4 => by
              have h4' : p.toNat + 4 > body.length := by omega
              rw [ite_eq_left h4'] at hwfCur; cases hwfCur
            rw [ite_eq_right (by omega : ¬ (p.toNat + 4 > body.length))] at hwfCur
            dsimp only at hwfCur
            have helLe : p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) ≤ body.length :=
              Classical.byContradiction fun hel => by
                have hel' : p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) > body.length := by omega
                rw [ite_eq_left hel'] at hwfCur; cases hwfCur
            rw [ite_eq_right (by omega : ¬ (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) >
              body.length))] at hwfCur
            unfold extractShP256KsAux at hQ
            rw [ite_eq_right (by omega : ¬ (p.toNat ≥ body.length))] at hQ
            have hofP : BitVec.ofNat 64 p.toNat = p := by simp
            have hofP2 : BitVec.ofNat 64 (p.toNat + 2) = p + 2#64 := by
              rw [BitVec.ofNat_add, hofP]
            have hofP4 : BitVec.ofNat 64 (p.toNat + 4) = p + 4#64 := by
              rw [BitVec.ofNat_add, hofP]
            have hofP6 : BitVec.ofNat 64 (p.toNat + 4 + 2) = p + 4#64 + 2#64 := by
              rw [BitVec.ofNat_add, hofP4]
            have hultT : BitVec.ult p bodyLen = true := by simp [BitVec.ult, ← hbl, hlt]
            have hU16_et : ∀ (xs : Tup Val [i64]) P E,
                (xs.1 = bodyPtr + p ∧ P (hsReadU16At body p.toNat, ()) m) →
                Γ "hs_read_u16" [i64] [i16] xs m P E := by
              rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
              exact hU16 _ _ _ _ (by
                rw [← hofP]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
            have hU16_el : ∀ (xs : Tup Val [i64]) P E,
                (xs.1 = bodyPtr + p + 2#64 ∧ P (hsReadU16At body (p.toNat + 2), ()) m) →
                Γ "hs_read_u16" [i64] [i16] xs m P E := by
              rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
              rw [BitVec.add_assoc]
              exact hU16 _ _ _ _ (by
                rw [← hofP2]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
            sym =>
              fsteps_nogrp
              all_goals (try (tactic => exfalso; bv_omega))
              fcall! hU16_et
              fsteps_nogrp
              fcall! hU16_el
              ftactic =>
                let et := hsReadU16At body p.toNat
                let elBv := hsReadU16At body (p.toNat + 2)
                have hetNat : et.toNat = hsReadU16Nat body p.toNat := hsReadU16At_toNat body p.toNat
                have helNat : elBv.toNat = hsReadU16Nat body (p.toNat + 2) :=
                  hsReadU16At_toNat body (p.toNat + 2)
                have helZ : (BitVec.setWidth 64 elBv).toNat = hsReadU16Nat body (p.toNat + 2) := by
                  rw [bv16_zext64_toNat, helNat]
                have hnextTo : (p + 4#64 + BitVec.setWidth 64 elBv).toNat =
                    p.toNat + 4 + hsReadU16Nat body (p.toNat + 2) := by
                  rw [BitVec.toNat_add, BitVec.toNat_add,
                    show (4#64 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega), helZ, Nat.mod_eq_of_lt (by omega)]
                have hstepNext :
                    (¬ ((hsReadU16Nat body p.toNat == 51 && hsReadU16Nat body (p.toNat + 2) == 69 &&
                      hsReadU16Nat body (p.toNat + 4) == 0x0017 &&
                      hsReadU16Nat body (p.toNat + 4 + 2) == 65) = true)) →
                    J (p + 4#64 + BitVec.setWidth 64 elBv, ()) m := fun hnotM => by
                  rw [ite_eq_right hnotM] at hQ
                  have hwf' := shExtsWellFramedAux_ge_fuel rem'
                    (body.length - (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)))
                    body (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)) body.length
                    (by omega) (Nat.le_refl _)
                  have hext' := extractShP256KsAux_ge_fuel rem'
                    (body.length - (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)))
                    body (p.toNat + 4 + hsReadU16Nat body (p.toNat + 2)) body.length
                    (by omega) (Nat.le_refl _)
                  rw [hwf'] at hwfCur; rw [hext'] at hQ
                  refine ih (p + 4#64 + BitVec.setWidth 64 elBv, ()) m (by simp [hnextTo]; omega)
                    ⟨rfl, by omega, ?_, ?_⟩
                  · simpa [hnextTo] using hwfCur
                  · simpa [hnextTo] using hQ
                have hU16_grp : hsReadU16Nat body (p.toNat + 2) = 69 →
                    ∀ (xs : Tup Val [i64]) P E,
                      (xs.1 = bodyPtr + (p + 4#64) ∧ P (hsReadU16At body (p.toNat + 4), ()) m) →
                      Γ "hs_read_u16" [i64] [i16] xs m P E := by
                  rintro hel69 ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
                  exact hU16 _ _ _ _ (by
                    rw [← hofP4]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
                have hU16_kl : hsReadU16Nat body (p.toNat + 2) = 69 →
                    ∀ (xs : Tup Val [i64]) P E,
                      (xs.1 = bodyPtr + (p + 4#64) + 2#64 ∧
                        P (hsReadU16At body (p.toNat + 4 + 2), ()) m) →
                      Γ "hs_read_u16" [i64] [i16] xs m P E := by
                  rintro hel69 ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
                  rw [BitVec.add_assoc]
                  exact hU16 _ _ _ _ (by
                    rw [← hofP6]; exact bytesReadable_hsReadU16 (by omega) hbodyMax hbr hP)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have het51 : hsReadU16Nat body p.toNat = 51 := by
                        have h := (bv16_zext32_eq_iff et 51#16).mp ‹_›
                        rw [← hetNat, h]; decide
                      have hel69 : hsReadU16Nat body (p.toNat + 2) = 69 := by
                        have h := congrArg BitVec.toNat (‹BitVec.setWidth 64 elBv = 69#64›)
                        rw [helZ] at h; exact h
                      have hUg := hU16_grp hel69
                      have hUk := hU16_kl hel69
                      sym =>
                        fcall! hUg
                        fsteps_nogrp
                        · ftactic =>
                            have hgrp23 : hsReadU16Nat body (p.toNat + 4) = 0x0017 := by
                              have h := (bv16_zext32_eq_iff
                                (hsReadU16At body (p.toNat + 4)) 0x0017#16).mp ‹_›
                              rw [← hsReadU16At_toNat, h]; decide
                            sym =>
                              fcall! hUk
                              fsteps_nogrp
                              · ftactic =>
                                  have hkl65 : hsReadU16Nat body (p.toNat + 4 + 2) = 65 := by
                                    have h := (bv16_zext32_eq_iff
                                      (hsReadU16At body (p.toNat + 4 + 2)) 65#16).mp ‹_›
                                    rw [← hsReadU16At_toNat, h]; decide
                                  have hmatch : (hsReadU16Nat body p.toNat == 51 &&
                                      hsReadU16Nat body (p.toNat + 2) == 69 &&
                                      hsReadU16Nat body (p.toNat + 4) == 0x0017 &&
                                      hsReadU16Nat body (p.toNat + 4 + 2) == 65) = true := by
                                    simp [het51, hel69, hgrp23, hkl65]
                                  rw [ite_eq_left hmatch] at hQ
                                  let pk65 := (body.drop (p.toNat + 4 + 4)).take 65
                                  have hpkL : pk65.length = 65 :=
                                    List.length_take_of_le (by rw [List.length_drop]; omega)
                                  have hofP8 : BitVec.ofNat 64 (p.toNat + 4 + 4) =
                                      p + 4#64 + 4#64 := by
                                    rw [BitVec.ofNat_add, hofP4]
                                  have hfocus := hs_focus_field (off := 2529) (n := 65) (by decide)
                                    (SSL_HANDSHAKE.slice_peer_ecdhe_p256 hs) hm
                                  have hreg := bytes_At_to_region
                                    (c0ArrToByteList_length hs.peer_ecdhe_p256) hfocus
                                  have hfb_pk :
                                      FrameBytesReadable ro m (hsFieldFrame hs hsPtr 2529 65 R)
                                      (bodyPtr + (p + 4#64) + 4#64) pk65 := by
                                    rw [BitVec.add_assoc, ← hofP8]
                                    have hfb1 := frameBytesReadable_slice
                                      (off := p.toNat + 4 + 4) (n := 65)
                                      (by omega) hbodyMax hfb
                                    unfold hsFieldFrame
                                    exact frameBytesReadable_extend_sep hfb1
                                  refine wpRoInd_call_m hCopy ?_
                                  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                  rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                                    BitVec.add_zero]
                                  refine Or.inr (Or.inr ⟨pk65, hsFieldFrame hs hsPtr 2529 65 R,
                                    hpkL, hreg, hfb_pk, fun m' hm' => ?_⟩)
                                  dsimp only [wpRoInd, Arg.val]
                                  have hpkArr : c0ArrToByteList
                                      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65) =
                                      pk65 := c0ArrToByteList_ofBytes pk65 hpkL
                                  have hset : hs.toBytes.take 2529 ++ pk65 ++
                                      hs.toBytes.drop (2529 + 65) =
                                      (hs.set_peer_ecdhe_p256
                                        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65
                                          pk65)).toBytes := by
                                    have hbase := SSL_HANDSHAKE.set_peer_ecdhe_p256_toBytes hs
                                      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65)
                                    change hs.toBytes.take 2529 ++
                                      c0ArrToByteList
                                        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65) ++
                                      hs.toBytes.drop (2529 + 65) = _ at hbase
                                    rwa [hpkArr] at hbase
                                  exact hQ m' (hs_repack_field hpkL (by decide) hset hm')
                              · ftactic =>
                                  refine hstepNext ?_
                                  intro hm'; simp only [Bool.and_eq_true, beq_iff_eq] at hm'
                                  have hkl : hsReadU16At body (p.toNat + 4 + 2) = 65#16 :=
                                    BitVec.eq_of_toNat_eq (by rw [hsReadU16At_toNat, hm'.2]; decide)
                                  exact ‹BitVec.setWidth 32
                                    (hsReadU16At body (p.toNat + 4 + 2)) ≠ 65#32›
                                    (by rw [hkl]; decide)
                        · ftactic =>
                            refine hstepNext ?_
                            intro hm'; simp only [Bool.and_eq_true, beq_iff_eq] at hm'
                            have hg : hsReadU16At body (p.toNat + 4) = 0x0017#16 :=
                              BitVec.eq_of_toNat_eq (by rw [hsReadU16At_toNat, hm'.1.2]; decide)
                            exact ‹BitVec.setWidth 32 (hsReadU16At body (p.toNat + 4)) ≠ 23#32›
                              (by rw [hg]; decide)
                  · ftactic =>
                      refine hstepNext ?_
                      intro hm'; simp only [Bool.and_eq_true, beq_iff_eq] at hm'
                      have helEq : BitVec.setWidth 64 elBv = 69#64 :=
                        BitVec.eq_of_toNat_eq (by rw [helZ, hm'.1.1.2]; decide)
                      exact ‹BitVec.setWidth 64 elBv ≠ 69#64› helEq
                  · ftactic =>
                      refine hstepNext ?_
                      intro hm'; simp only [Bool.and_eq_true, beq_iff_eq] at hm'
                      have hetEq : et = 51#16 :=
                        BitVec.eq_of_toNat_eq (by rw [hetNat, hm'.1.1.1]; decide)
                      exact ‹BitVec.setWidth 32 et ≠ 51#32› (by rw [hetEq]; decide)
          · have hpeq : p.toNat = body.length := by omega
            have hrem0 : body.length - p.toNat = 0 := by omega
            rw [hrem0] at hQ; unfold extractShP256KsAux at hQ
            have hultF : BitVec.ult p bodyLen = false := by simp [BitVec.ult, ← hbl]; omega
            sym =>
              fsteps_nogrp
              all_goals tactic => first | exact hQ | (exfalso; bv_omega)
      have hpos1To : (BitVec.ofNat 64 pos1).toNat = pos1 := bv64_ofNat_toNat (by omega)
      have hsub : body.length - pos1 = hsReadU16Nat body (35 + sid + 3) := by omega
      refine hloop (body.length - pos1) (BitVec.ofNat 64 pos1) m (by rw [hpos1To])
        ⟨rfl, by rw [hpos1To]; omega, ?_, ?_⟩
      · rw [hpos1To, hsub]; rwa [hlenEq] at hwf
      · rw [hpos1To, hsub]; rwa [hlenEq] at hQ0

#assert_std3 hs_extract_sh_p256_ks_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
