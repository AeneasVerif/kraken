/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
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
# WP Soundness Proof for `bssl_parse_tls13_sh_raw`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem parseTls13ShExtsAux_ge_fuel :
    ∀ fuel1 fuel2 body pos endPos isHrr st,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      parseTls13ShExtsAux fuel1 body pos endPos isHrr st =
        parseTls13ShExtsAux fuel2 body pos endPos isHrr st
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, body, pos, endPos, isHrr, st, h1, _ => by
    unfold parseTls13ShExtsAux
    rw [ite_eq_right (by omega : ¬ (pos < endPos)), ite_eq_left (by omega : pos ≥ endPos)]
  | f1 + 1, 0, body, pos, endPos, isHrr, st, _, h2 => by
    unfold parseTls13ShExtsAux
    rw [ite_eq_left (by omega : pos ≥ endPos), ite_eq_right (by omega : ¬ (pos < endPos))]
  | f1 + 1, f2 + 1, body, pos, endPos, isHrr, st, h1, h2 => by
    unfold parseTls13ShExtsAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]; dsimp only
      by_cases h43 : (hsReadU16Nat body pos == 43) = true
      · rw [ite_eq_left h43, ite_eq_left h43]
        exact parseTls13ShExtsAux_ge_fuel f1 f2 body _ endPos isHrr _ (by omega) (by omega)
      · rw [ite_eq_right h43, ite_eq_right h43]
        by_cases h51 : (hsReadU16Nat body pos == 51) = true
        · rw [ite_eq_left h51, ite_eq_left h51]
          by_cases hs2 : ((st.seenMask &&& 2) != 0) = true
          · rw [ite_eq_left hs2, ite_eq_left hs2]
          · rw [ite_eq_right hs2, ite_eq_right hs2]
            cases isHrr with
            | true =>
              simp only [↓reduceIte]
              by_cases hel : (hsReadU16Nat body (pos + 2) != 2) = true
              · rw [ite_eq_left hel, ite_eq_left hel]
              · rw [ite_eq_right hel, ite_eq_right hel]
                exact parseTls13ShExtsAux_ge_fuel f1 f2 body _ endPos true _ (by omega) (by omega)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hel4 : hsReadU16Nat body (pos + 2) < 4
              · rw [ite_eq_left hel4, ite_eq_left hel4]
              · rw [ite_eq_right hel4, ite_eq_right hel4]
                by_cases h4k :
                    (4 + hsReadU16Nat body (pos + 4 + 2) != hsReadU16Nat body (pos + 2)) = true
                · rw [ite_eq_left h4k, ite_eq_left h4k]
                · rw [ite_eq_right h4k, ite_eq_right h4k]
                  by_cases hk0 : (hsReadU16Nat body (pos + 4 + 2) == 0) = true
                  · rw [ite_eq_left hk0, ite_eq_left hk0]
                  · rw [ite_eq_right hk0, ite_eq_right hk0]
                    exact parseTls13ShExtsAux_ge_fuel f1 f2 body _ endPos false _
                      (by omega) (by omega)
        · rw [ite_eq_right h51, ite_eq_right h51]
          by_cases h44 : (hsReadU16Nat body pos == 44) = true
          · rw [ite_eq_left h44, ite_eq_left h44]
            cases isHrr with
            | false => simp only [Bool.not_false, ↓reduceIte]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hs4 : ((st.seenMask &&& 4) != 0) = true
              · rw [ite_eq_left hs4, ite_eq_left hs4]
              · rw [ite_eq_right hs4, ite_eq_right hs4]
                by_cases hel3 : hsReadU16Nat body (pos + 2) < 3
                · rw [ite_eq_left hel3, ite_eq_left hel3]
                · rw [ite_eq_right hel3, ite_eq_right hel3]
                  by_cases hck : (2 + hsReadU16Nat body (pos + 4) != hsReadU16Nat body (pos + 2) ||
                      hsReadU16Nat body (pos + 4) == 0) = true
                  · rw [ite_eq_left hck, ite_eq_left hck]
                  · rw [ite_eq_right hck, ite_eq_right hck]
                    exact parseTls13ShExtsAux_ge_fuel f1 f2 body _ endPos true _
                      (by omega) (by omega)
          · rw [ite_eq_right h44, ite_eq_right h44]

private theorem shExtsWellFramedAux_ge_fuel_raw :
    ∀ fuel1 fuel2 body pos endPos,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      shExtsWellFramedAux fuel1 body pos endPos = shExtsWellFramedAux fuel2 body pos endPos
  | 0, 0, _, _, _, _, _ => rfl
  | 0, f2 + 1, body, pos, endPos, h1, _ => by
    unfold shExtsWellFramedAux; have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge, decide_eq_true hge]
  | f1 + 1, 0, body, pos, endPos, _, h2 => by
    unfold shExtsWellFramedAux; have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge, decide_eq_true hge]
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
          exact shExtsWellFramedAux_ge_fuel_raw f1 f2 body _ endPos (by omega) (by omega)

private theorem shExtsWellFramedAux_of_shCheckSvExtAux :
    ∀ fuel body pos endPos svSeen svVal,
      shCheckSvExtAux fuel body pos endPos svSeen svVal = .ok () →
      shExtsWellFramedAux fuel body pos endPos = true
  | 0, _, pos, endPos, _, _, h => by
    unfold shCheckSvExtAux at h; unfold shExtsWellFramedAux
    by_cases hlt : pos < endPos
    · rw [ite_eq_left hlt] at h; cases h
    · exact decide_eq_true (by omega)
  | fuel + 1, body, pos, endPos, svSeen, svVal, h => by
    unfold shCheckSvExtAux at h; unfold shExtsWellFramedAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge]
    · rw [ite_eq_right hge] at h ⊢
      by_cases h4 : pos + 4 > endPos
      · rw [ite_eq_left h4] at h; cases h
      · rw [ite_eq_right h4] at h ⊢
        by_cases hel : pos + 4 + hsReadU16Nat body (pos + 2) > endPos
        · rw [ite_eq_left hel] at h; cases h
        · rw [ite_eq_right hel] at h ⊢
          by_cases h43 : (hsReadU16Nat body pos == 43) = true
          · rw [ite_eq_left h43] at h
            by_cases hsv : svSeen = true
            · rw [ite_eq_left hsv] at h; cases h
            · rw [ite_eq_right hsv] at h
              by_cases hel2 : (hsReadU16Nat body (pos + 2) != 2) = true
              · rw [ite_eq_left hel2] at h; cases h
              · rw [ite_eq_right hel2] at h
                exact shExtsWellFramedAux_of_shCheckSvExtAux fuel body _ endPos _ _ h
          · rw [ite_eq_right h43] at h
            exact shExtsWellFramedAux_of_shCheckSvExtAux fuel body _ endPos _ _ h

private theorem nat_and2_ne_zero_iff (n : Nat) : (n &&& 2) ≠ 0 ↔ n.testBit 1 = true := by
  constructor
  · intro h; by_cases ht : n.testBit 1 = true
    · exact ht
    · exfalso; apply h; apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      match k with
      | 0 => simp
      | 1 => simp [Bool.eq_false_iff.mpr ht]
      | k' + 2 =>
        have : (2 : Nat).testBit (k' + 2) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
  · intro ht h0; have := congrArg (·.testBit 1) h0; simp [ht] at this; revert this; decide

private theorem parseTls13ShExtsAux_ks_invar :
    ∀ fuel body pos endPos isHrr st,
      (st.peerKsPrefix ≠ [] → (st.seenMask &&& 2) ≠ 0) →
      match parseTls13ShExtsAux fuel body pos endPos isHrr st with
      | .ok st' => st.peerKsPrefix ≠ [] → st'.peerKsPrefix = st.peerKsPrefix
      | .error (_, st') => st.peerKsPrefix ≠ [] → st'.peerKsPrefix = st.peerKsPrefix
  | 0, _, pos, endPos, _, st, _ => by
    unfold parseTls13ShExtsAux; by_cases hlt : pos < endPos <;> simp [hlt]
  | fuel + 1, body, pos, endPos, isHrr, st, hinv => by
    unfold parseTls13ShExtsAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge]; exact fun _ => rfl
    · rw [ite_eq_right hge]; dsimp only
      by_cases h43 : (hsReadU16Nat body pos == 43) = true
      · rw [ite_eq_left h43]
        refine parseTls13ShExtsAux_ks_invar fuel body _ endPos isHrr _ fun hne => ?_
        rw [nat_and2_ne_zero_iff, Nat.testBit_or, (nat_and2_ne_zero_iff _).mp (hinv hne)]; rfl
      · rw [ite_eq_right h43]
        by_cases h51 : (hsReadU16Nat body pos == 51) = true
        · rw [ite_eq_left h51]
          by_cases hs2 : ((st.seenMask &&& 2) != 0) = true
          · rw [ite_eq_left hs2]; exact fun _ => rfl
          · rw [ite_eq_right hs2]
            have hnil : st.peerKsPrefix = [] := Classical.byContradiction fun hne => by
              have h2 := hinv hne; simp [h2] at hs2
            split <;> exact fun hne => absurd hnil hne
        · rw [ite_eq_right h51]
          by_cases h44 : (hsReadU16Nat body pos == 44) = true
          · rw [ite_eq_left h44]
            cases isHrr with
            | false => simp only [Bool.not_false, ↓reduceIte]; intro _; trivial
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hs4 : ((st.seenMask &&& 4) != 0) = true
              · rw [ite_eq_left hs4]; exact fun _ => rfl
              · rw [ite_eq_right hs4]
                by_cases hel3 : hsReadU16Nat body (pos + 2) < 3
                · rw [ite_eq_left hel3]; exact fun _ => rfl
                · rw [ite_eq_right hel3]
                  by_cases hck : (2 + hsReadU16Nat body (pos + 4) != hsReadU16Nat body (pos + 2) ||
                      hsReadU16Nat body (pos + 4) == 0) = true
                  · rw [ite_eq_left hck]; exact fun _ => rfl
                  · rw [ite_eq_right hck]
                    refine parseTls13ShExtsAux_ks_invar fuel body _ endPos true _ fun hne => ?_
                    rw [nat_and2_ne_zero_iff, Nat.testBit_or,
                      (nat_and2_ne_zero_iff _).mp (hinv hne)]; rfl
          · rw [ite_eq_right h44]; exact fun _ => rfl

private theorem shCheckSvExtAux_err_ne_one {body : List UInt8} {p ep : Nat} {al : UInt8}
    (hsv : shCheckSvExtPure body p ep = .error al) : -BitVec.ofNat 32 al.toNat ≠ 1#32 := by
  have hlt : al.toNat < 256 := al.toBitVec.isLt
  have hpos : 0 < al.toNat := by
    have : ∀ fuel p ep sv sVal, shCheckSvExtAux fuel body p ep sv sVal = .error al →
        0 < al.toNat := by
      intro fuel; induction fuel with
      | zero =>
        intro p ep sv sVal h; unfold shCheckSvExtAux at h
        split at h
        · cases h; decide
        · split at h <;> cases h; decide
      | succ f ihf =>
        intro p ep sv sVal h; unfold shCheckSvExtAux at h
        split at h
        · split at h <;> cases h; decide
        · split at h
          · cases h; decide
          · dsimp only at h
            split at h
            · cases h; decide
            · split at h
              · split at h
                · cases h; decide
                · split at h
                  · cases h; decide
                  · exact ihf _ _ _ _ h
              · exact ihf _ _ _ _ h
    exact this _ _ _ _ _ hsv
  intro h; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : al.toNat < 2 ^ 32),
    show (1#32 : BitVec 32).toNat = 1 from rfl] at h1
  omega

private def ShKsMem (outKs : BitVec 64) (ksSlot : Option (List UInt8)) (R_cur : Mem 64 → Prop)
    (pfx : List UInt8) : Mem 64 → Prop :=
  match ksSlot with
  | none => R_cur
  | some oldKs => Eq ((pfx ++ oldKs.drop pfx.length).At outKs) ⋆ R_cur

private def ShPostLoop (outC outG outKs outKsLen : BitVec 64) (ksSlot : Option (List UInt8))
    (R_cur : Mem 64 → Prop) (st : ParsedShRawState) (mc : Mem 64) : Prop :=
  (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG st.group ⋆
    cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆ ShKsMem outKs ksSlot R_cur st.peerKsPrefix) mc

private def ShQOfRes (outC outG outKs outKsLen : BitVec 64) (ksSlot : Option (List UInt8))
    (R_cur : Mem 64 → Prop) (Q : Post [i32]) (cipherBv : BitVec 16) (isHrr : Bool)
    (r : Except (UInt8 × ParsedShRawState) ParsedShRawState) : Prop :=
  match r with
  | .error (al, st') =>
    ∀ m', ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m' →
      Q (-BitVec.ofNat 32 al.toNat, ()) m'
  | .ok st' =>
    if isHrr then
      if (st'.seenMask &&& 6) == 0 then
        ∀ m', ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m' →
          Q (-BitVec.ofNat 32 sslAdIllegalParameter.toNat, ()) m'
      else
        ∀ m', (cell (t := i16) outC cipherBv ⋆ cell (t := i16) outG st'.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 st'.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur st'.peerKsPrefix) m' → Q (1#32, ()) m'
    else
      if (st'.seenMask &&& 2) == 0 then
        ∀ m', ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m' →
          Q (-BitVec.ofNat 32 sslAdMissingExtension.toNat, ()) m'
      else
        ∀ m', (cell (t := i16) outC cipherBv ⋆ cell (t := i16) outG st'.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 st'.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur st'.peerKsPrefix) m' → Q (1#32, ()) m'

private theorem sh_hbr_of_ks {ro : RoState} {bodyPtr outC outG outKs outKsLen : BitVec 64}
    {ksSlot : Option (List UInt8)} {R_cur : Mem 64 → Prop} {body pfx : List UInt8}
    {m mc : Mem 64} {cVal gVal : BitVec 16} {klVal : BitVec 64}
    (hfb_cur : FrameBytesReadable ro m R_cur bodyPtr body) (hdj : mc.inter ro.mem = ∅)
    (hmc : (cell (t := i16) outC cVal ⋆ cell (t := i16) outG gVal ⋆
      cell64 outKsLen klVal ⋆ ShKsMem outKs ksSlot R_cur pfx) mc) :
    BytesReadable ro mc bodyPtr body := by
  rcases hfb_cur with hram | ⟨_, R_ro, hro⟩
  · cases ksSlot with
    | none =>
      dsimp only [ShKsMem] at hmc
      obtain ⟨_, mR, hu, hd, _, hRmR⟩ := sep_iff.mp
        (by fperm hmc : ((cell (t := i16) outC cVal ⋆ cell (t := i16) outG gVal ⋆
          cell64 outKsLen klVal) ⋆ R_cur) mc)
      obtain ⟨R', h'⟩ := hram mR hRmR
      have h0 : (Eq _ ⋆ (Eq (body.At bodyPtr) ⋆ R')) mc := sep_iff.mpr ⟨_, mR, hu, hd, rfl, h'⟩
      exact Or.inl ⟨_, by fperm h0⟩
    | some oldKs =>
      dsimp only [ShKsMem] at hmc
      obtain ⟨_, mR, hu, hd, _, hRmR⟩ := sep_iff.mp
        (by fperm hmc : ((cell (t := i16) outC cVal ⋆ cell (t := i16) outG gVal ⋆
          cell64 outKsLen klVal ⋆ Eq ((pfx ++ oldKs.drop pfx.length).At outKs)) ⋆ R_cur) mc)
      obtain ⟨R', h'⟩ := hram mR hRmR
      have h0 : (Eq _ ⋆ (Eq (body.At bodyPtr) ⋆ R')) mc := sep_iff.mpr ⟨_, mR, hu, hd, rfl, h'⟩
      exact Or.inl ⟨_, by fperm h0⟩
  · exact Or.inr ⟨hdj, R_ro, hro⟩

private theorem sh_init_three_stores {ro : RoState} {outC outG outKs outKsLen : BitVec 64}
    {ksSlot : Option (List UInt8)} {R_cur : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅)
    (hm_cur : (region outC 2 ⋆ region outG 2 ⋆ region outKsLen 8 ⋆
      ShKsMem outKs ksSlot R_cur []) m) :
    let m_c := storeMem m i16 outC 0#16
    let m_g := storeMem m_c i16 outG 0#16
    let m1 := storeMem m_g i64 outKsLen 0#64
    storeOk m i16 outC ∧ storeOk m_c i16 outG ∧ storeOk m_g i64 outKsLen ∧
    m1.inter ro.mem = ∅ ∧
    (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG 0#16 ⋆ cell64 outKsLen 0#64 ⋆
      ShKsMem outKs ksSlot R_cur []) m1 := by
  intro m_c m_g m1
  obtain ⟨m_r, hm_eq, hRm⟩ := sep_eq_rem_intro
    (by fperm hm_cur : ((region outC 2 ⋆ region outG 2 ⋆ region outKsLen 8) ⋆
      ShKsMem outKs ksSlot R_cur []) m)
  obtain ⟨bC, hbCL, hmA⟩ := region_to_eq_At (by fperm hm_eq : (region outC 2 ⋆ _) m)
  obtain ⟨bG, hbGL, hmB⟩ := region_to_eq_At (by fperm hmA : (region outG 2 ⋆ _) m)
  obtain ⟨bK, hbKL, hmC⟩ := region_to_eq_At (by fperm hmB : (region outKsLen 8 ⋆ _) m)
  have hcellC : (cell (t := i16) outC (BitVec.ofInt 16 (Int.ofBytes bC)) ⋆ _) m :=
    sep_mono (fun _ h => by
      rw [cell_i16_eq_bytes]; dsimp only [bytes]
      rw [toBytes_ofInt_ofBytes 16 2 rfl hbCL]; exact h) (by fperm hmC)
  obtain ⟨hstC, hm_c⟩ := store_cell (t := i16) 0#16 (by decide) hcellC
  have hcellG : (cell (t := i16) outG (BitVec.ofInt 16 (Int.ofBytes bG)) ⋆ _) m_c :=
    sep_mono (fun _ h => by
      rw [cell_i16_eq_bytes]; dsimp only [bytes]
      rw [toBytes_ofInt_ofBytes 16 2 rfl hbGL]; exact h) (by fperm hm_c)
  obtain ⟨hstG, hm_g⟩ := store_cell (t := i16) 0#16 (by decide) hcellG
  have hcellK : (cell (t := i64) outKsLen (BitVec.ofInt 64 (Int.ofBytes bK)) ⋆ _) m_g :=
    sep_mono (fun _ h => by
      rw [cell_i64_eq]; unfold cell64
      rw [toBytes_ofInt_ofBytes 64 8 rfl hbKL]; exact h) (by fperm hm_g)
  obtain ⟨hstK, hm_k⟩ := store_cell (t := i64) 0#64 (by decide) hcellK
  have hdC : m_c.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj 0#16 hstC
  have hdG : m_g.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdC 0#16 hstG
  have hdisj1 : m1.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdG 0#64 hstK
  refine ⟨hstC, hstG, hstK, hdisj1, ?_⟩
  rw [cell_i64_eq] at hm_k
  have h3 := sep_eq_rem_elim (by fperm hm_k : (_ ⋆ Eq m_r) m1) hRm
  fperm h3

private theorem sh_post_loop_store_gk {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {outC outG outKs outKsLen : BitVec 64} {ksSlot : Option (List UInt8)} {R_cur : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {st : ParsedShRawState} {mc : Mem 64}
    (hmcDisj : mc.inter ro.mem = ∅)
    (hmcPost : ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc)
    (grp' : BitVec 16) (kl' : Nat) :
    ∃ m2, m2.inter ro.mem = ∅ ∧
      ShPostLoop outC outG outKs outKsLen ksSlot R_cur { st with group := grp', ksLen := kl' } m2 ∧
      ∀ (k : Expr Val Cont [i32]), wpRoInd ro Γ Ψ Q X k m2 →
        wpRoInd ro Γ Ψ Q X (.store (t := i16) (.var grp') (.var outG)
          (.store (t := i64) (.var (BitVec.ofNat 64 kl')) (.var outKsLen) k)) mc := by
  have hG : (cell (t := i16) outG st.group ⋆ (cell (t := i16) outC 0#16 ⋆
      cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
      ShKsMem outKs ksSlot R_cur st.peerKsPrefix)) mc := by
    dsimp only [ShPostLoop] at hmcPost; fperm hmcPost
  obtain ⟨hstG', hmG'⟩ := store_cell (t := i16) grp' (by decide) hG
  have hK : (cell (t := i64) outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
      (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grp' ⋆
        ShKsMem outKs ksSlot R_cur st.peerKsPrefix)) (storeMem mc i16 outG grp') := by
    rw [cell_i64_eq]; fperm hmG'
  obtain ⟨hstK', hmK'⟩ := store_cell (t := i64) (BitVec.ofNat 64 kl') (by decide) hK
  refine ⟨storeMem (storeMem mc i16 outG grp') i64 outKsLen (BitVec.ofNat 64 kl'),
    FC.Head.storeMem_roDisj_of (t := i64)
      (FC.Head.storeMem_roDisj_of (t := i16) hmcDisj grp' hstG') (BitVec.ofNat 64 kl') hstK',
    ?_, fun k hk => ⟨hstG', hstK', hk⟩⟩
  rw [cell_i64_eq] at hmK'; dsimp only [ShPostLoop]; fperm hmK'

private theorem sh_ks_copy_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {bodyPtr outC outG outKs outKsLen pos : BitVec 64} {ksSlot : Option (List UInt8)}
    {R_cur : Mem 64 → Prop} {body : List UInt8} {m m2 : Mem 64} {Q : Post [i32]} {X : XPost}
    {j51' : Cont []} {st : ParsedShRawState} {f' endPos : Nat}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hbodyMax : body.length < 2 ^ 64) (hp4To : (pos + 4).toNat = pos.toNat + 4)
    (he4elLe : pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2) ≤ endPos)
    (hendPosEq : endPos = body.length)
    (heq4k : 4 + hsReadU16Nat body (pos.toNat + 4 + 2) = hsReadU16Nat body (pos.toNat + 2))
    (hklPos : 0 < hsReadU16Nat body (pos.toNat + 4 + 2))
    (hle32 : hsReadU16Nat body (pos.toNat + 4 + 2) ≤ 32)
    (hks0 : outKs ≠ 0#64) (hs2Zero : st.seenMask &&& 2 = 0)
    (hksInvar : st.peerKsPrefix ≠ [] → (st.seenMask &&& 2) ≠ 0)
    (hksSlot : match ksSlot with | none => True | some oldKs => outKs ≠ 0#64 ∧ oldKs.length = 32)
    (hfb_cur : FrameBytesReadable ro m R_cur bodyPtr body)
    (hdj2 : m2.inter ro.mem = ∅)
    (hpost2 : ShPostLoop outC outG outKs outKsLen ksSlot R_cur
      { st with
        group := hsReadU16At body (pos.toNat + 4)
        ksLen := hsReadU16Nat body (pos.toNat + 4 + 2) } m2)
    (hksNone : ksSlot = none → outKs = 0#64 ∨
      match parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2)) endPos
          false
          { st with
            group := hsReadU16At body (pos.toNat + 4)
            ksLen := hsReadU16Nat body (pos.toNat + 4 + 2)
            peerKsPrefix := (body.drop (pos.toNat + 4 + 4)).take
              (hsReadU16Nat body (pos.toNat + 4 + 2))
            seenMask := st.seenMask ||| 2 } with
      | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = [])
    (hdone51 : ∀ m3, m3.inter ro.mem = ∅ →
      ShPostLoop outC outG outKs outKsLen ksSlot R_cur
        { st with
          group := hsReadU16At body (pos.toNat + 4)
          ksLen := hsReadU16Nat body (pos.toNat + 4 + 2)
          peerKsPrefix := (body.drop (pos.toNat + 4 + 4)).take
            (hsReadU16Nat body (pos.toNat + 4 + 2))
          seenMask := st.seenMask ||| 2 } m3 → j51' () m3) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun p66 =>
        .let_ (op2 (.add i64) (.var p66.fst) (.imm 4)) fun p67 =>
        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
          (.var outKs, .var p67.fst, .var (BitVec.ofNat 64 (hsReadU16Nat body (pos.toNat + 4 + 2))),
            ()) fun _ => .jump j51' ()) m2 := by
  let grpBv := hsReadU16At body (pos.toNat + 4)
  let klen := hsReadU16Nat body (pos.toNat + 4 + 2)
  let ksPfx := (body.drop (pos.toNat + 4 + 4)).take klen
  have hksPfxL : ksPfx.length = klen := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hksPfxNe : ksPfx ≠ [] := fun h => by rw [h] at hksPfxL; simp at hksPfxL; omega
  cases hslot : ksSlot with
  | none =>
    exfalso
    rcases hksNone hslot with h0 | hnil
    · exact hks0 h0
    · have hinv := parseTls13ShExtsAux_ks_invar f' body
        (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2)) endPos false
        { st with
          group := grpBv, ksLen := klen, peerKsPrefix := ksPfx
          seenMask := st.seenMask ||| 2 }
        (fun _ => by
          rw [nat_and2_ne_zero_iff, Nat.testBit_or, show Nat.testBit 2 1 = true by decide]; simp)
      cases hr : parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos false
          { st with
            group := grpBv, ksLen := klen, peerKsPrefix := ksPfx
            seenMask := st.seenMask ||| 2 } with
      | ok st'' =>
        rw [hr] at hinv hnil; have := hinv hksPfxNe; rw [hnil] at this; exact hksPfxNe this.symm
      | error e =>
        rw [hr] at hinv hnil; have := hinv hksPfxNe; rw [hnil] at this; exact hksPfxNe this.symm
  | some oldKs =>
    rw [hslot] at hksSlot
    have holdL : oldKs.length = 32 := hksSlot.2
    have hstNil : st.peerKsPrefix = [] := Classical.byContradiction fun hne => hksInvar hne hs2Zero
    dsimp only [ShPostLoop, ShKsMem] at hpost2
    rw [hslot] at hpost2; dsimp only at hpost2
    rw [hstNil, List.nil_append, List.length_nil, List.drop_zero] at hpost2
    have hksSplit := sep_slice_focus outKs oldKs 32 0 klen
      (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grpBv ⋆
        cell64 outKsLen (BitVec.ofNat 64 klen) ⋆ R_cur)
      m2 holdL (by omega) (by decide) (by fperm hpost2)
    have hAtNil : (([] : List UInt8).At outKs) = ∅ :=
      (eq_empty_eq_emp ▸ (congrFun (region_zero (a := outKs)) (([] : List UInt8).At outKs)).mp
        ⟨[], rfl, rfl⟩).symm
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, List.drop_zero,
      List.take_zero, Nat.zero_add, hAtNil, eq_empty_eq_emp, emp_sep] at hksSplit
    have hksReg : (region outKs klen ⋆ (Eq ((oldKs.drop klen).At (outKs + BitVec.ofNat 64 klen)) ⋆
        (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grpBv ⋆
          cell64 outKsLen (BitVec.ofNat 64 klen) ⋆ R_cur))) m2 :=
      sep_mono (fun _ (h : _ = _) => ⟨oldKs.take klen, List.length_take_of_le (by omega), h.symm⟩)
        (by fperm hksSplit : (Eq ((oldKs.take klen).At outKs) ⋆ _) m2)
    obtain ⟨m2_rem, hksReg_eq, hksReg_R⟩ := sep_eq_rem_intro hksReg
    step_ops
    refine wpRoInd_call_m hCopy ?_
    dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
    have hp8OfNat : bodyPtr + (pos + 4) + 4 = bodyPtr + BitVec.ofNat 64 (pos.toNat + 4 + 4) := by
      rw [BitVec.add_assoc]; congr 1
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hp4To, show (4 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])
    have hfbKsSrc : FrameBytesReadable ro m2
        (Eq ((oldKs.drop klen).At (outKs + BitVec.ofNat 64 klen)) ⋆
          (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grpBv ⋆
            cell64 outKsLen (BitVec.ofNat 64 klen) ⋆ R_cur))
        (bodyPtr + (pos + 4) + 4) ksPfx := by
      have hfb2 : FrameBytesReadable ro m2 R_cur bodyPtr body := by
        rcases hfb_cur with hram | ⟨_, R_ro, hro⟩
        · exact Or.inl hram
        · exact Or.inr ⟨hdj2, R_ro, hro⟩
      have hfbSl := frameBytesReadable_slice (off := pos.toNat + 4 + 4) (n := klen) (by omega)
        hbodyMax hfb2
      rw [← hp8OfNat] at hfbSl
      exact frameBytesReadable_extend_sep (frameBytesReadable_extend_sep hfbSl)
    refine Or.inr (Or.inr ⟨ksPfx, Eq m2_rem,
      by rw [hksPfxL, bv64_ofNat_toNat (by omega)],
      by rw [bv64_ofNat_toNat (by omega)]; exact hksReg_eq,
      frameBytesReadable_submap hksReg_R hdj2 hfbKsSrc, fun m3 hm3_eq => ?_⟩)
    rw [wpRoInd_jump]
    have hdj3 : m3.inter ro.mem = ∅ := by
      obtain ⟨_, _, hu2, hd2, ⟨b2, hb2L, rfl⟩, rfl⟩ := sep_iff.mp hksReg_eq
      obtain ⟨_, _, hu3, hd3, rfl, rfl⟩ := sep_iff.mp hm3_eq
      obtain ⟨hb2_d, hrem_d⟩ := sep_inter_ro_split hdj2
        (sep_iff.mpr ⟨b2.At outKs, m2_rem, hu2, hd2, rfl, rfl⟩)
      exact sep_inter_ro_empty (bytes_inter_ro_same_len hb2_d (by rw [hb2L, hksPfxL])) hrem_d
        (sep_iff.mpr ⟨ksPfx.At outKs, m2_rem, hu3, hd3, rfl, rfl⟩)
    have hm3 := sep_eq_rem_elim hm3_eq hksReg_R
    have hrep3 := sep_slice_repack outKs oldKs ksPfx (ksPfx ++ oldKs.drop ksPfx.length) 32 0 klen
      (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG grpBv ⋆
        cell64 outKsLen (BitVec.ofNat 64 klen) ⋆ R_cur)
      m3 holdL hksPfxL (by omega) (by decide) (by simp [hksPfxL])
      (by rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
            List.take_zero, hAtNil, eq_empty_eq_emp, emp_sep, Nat.zero_add]; fperm hm3)
    refine hdone51 m3 hdj3 ?_
    dsimp only [ShPostLoop, ShKsMem]; rw [hslot]; fperm hrep3

/-- Non-HRR `ext_type == 51` (`key_share`) branch WP helper. -/
private theorem sh_raw_ext51_sh_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {bodyPtr outC outG outKs outKsLen pos : BitVec 64} {ksSlot : Option (List UInt8)}
    {R_cur : Mem 64 → Prop} {body : List UInt8} {m mc : Mem 64} {Q : Post [i32]} {X : XPost}
    {cipherBv : BitVec 16} {j51 : Cont []} {st : ParsedShRawState} {f' endPos : Nat}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hbodyMax : body.length < 2 ^ 64) (hp4To : (pos + 4).toNat = pos.toNat + 4)
    (he4elLe : pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2) ≤ endPos)
    (hendPosEq : endPos = body.length) (hs2Zero : st.seenMask &&& 2 = 0)
    (hksInvar : st.peerKsPrefix ≠ [] → (st.seenMask &&& 2) ≠ 0)
    (hksSlot : match ksSlot with | none => True | some oldKs => outKs ≠ 0#64 ∧ oldKs.length = 32)
    (hfb_cur : FrameBytesReadable ro m R_cur bodyPtr body)
    (hmcDisj : mc.inter ro.mem = ∅)
    (hmcPost : ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc)
    (hbr_mc : BytesReadable ro mc bodyPtr body)
    (hksNone : ksSlot = none → outKs = 0#64 ∨
      match (if hsReadU16Nat body (pos.toNat + 2) < 4 then
          Except.error (sslAdDecodeError, st)
        else if (4 + hsReadU16Nat body (pos.toNat + 4 + 2) != hsReadU16Nat body (pos.toNat + 2)) =
            true then Except.error (sslAdDecodeError, st)
        else if (hsReadU16Nat body (pos.toNat + 4 + 2) == 0) = true then
          Except.error (sslAdIllegalParameter, st)
        else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2)) endPos
          false
          { st with
            group := hsReadU16At body (pos.toNat + 4)
            ksLen := hsReadU16Nat body (pos.toNat + 4 + 2)
            peerKsPrefix := if hsReadU16Nat body (pos.toNat + 4 + 2) ≤ 32 then
              (body.drop (pos.toNat + 4 + 4)).take (hsReadU16Nat body (pos.toNat + 4 + 2))
              else st.peerKsPrefix
            seenMask := st.seenMask ||| 2 }) with
      | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = [])
    (hQcur : ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv false
      (if hsReadU16Nat body (pos.toNat + 2) < 4 then Except.error (sslAdDecodeError, st)
       else if (4 + hsReadU16Nat body (pos.toNat + 4 + 2) != hsReadU16Nat body (pos.toNat + 2)) =
           true then Except.error (sslAdDecodeError, st)
       else if (hsReadU16Nat body (pos.toNat + 4 + 2) == 0) = true then
         Except.error (sslAdIllegalParameter, st)
       else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2)) endPos
         false
         { st with
           group := hsReadU16At body (pos.toNat + 4)
           ksLen := hsReadU16Nat body (pos.toNat + 4 + 2)
           peerKsPrefix := if hsReadU16Nat body (pos.toNat + 4 + 2) ≤ 32 then
             (body.drop (pos.toNat + 4 + 4)).take (hsReadU16Nat body (pos.toNat + 4 + 2))
             else st.peerKsPrefix
           seenMask := st.seenMask ||| 2 }))
    (hj51 : ∀ m51 (st' : ParsedShRawState), m51.inter ro.mem = ∅ →
      st'.seenMask = st.seenMask ||| 2 →
      ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m51 →
      (ksSlot = none → outKs = 0#64 ∨
        match parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
            endPos false st' with
        | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = []) →
      ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv false
        (parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos false st') → j51 () m51) :
    let el64 := BitVec.setWidth 64 (hsReadU16At body (pos.toNat + 2))
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.cmp .ult i64) (.var el64) (.imm 4)) fun p54 =>
        .jnz (.var p54.fst)
          (.let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ()))
          (.let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun p55 =>
          .call (as := [i64]) (bs := [i16]) "hs_read_u16" (.var p55.fst, ()) fun p56 =>
          .let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun p57 =>
          .let_ (op2 (.add i64) (.var p57.fst) (.imm 2)) fun p58 =>
          .call (as := [i64]) (bs := [i16]) "hs_read_u16" (.var p58.fst, ()) fun p59 =>
          .let_ (op1 (.zext 16 64) (.var p59.fst)) fun p60 =>
          .let_ (op2 (.add i64) (.imm 4) (.var p60.fst)) fun p61 =>
          .let_ (op2 (.cmp .ne i64) (.var p61.fst) (.var el64)) fun p62 =>
          .jnz (.var p62.fst)
            (.let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ()))
            (.let_ (op2 (.cmp .eq i64) (.var p60.fst) (.imm 0)) fun p63 =>
            .jnz (.var p63.fst)
              (.let_ (op1 (.neg i32) (.imm 47)) fun pn => .ret (.var pn.fst, ()))
              (.store (t := i16) (.var p56.fst) (.var outG)
                (.store (t := i64) (.var p60.fst) (.var outKsLen)
                  (.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ => .jump j51 ()) Blocks.nil)
                    fun Js =>
                    .let_ (op2 (.cmp .ne i64) (.var outKs) (.imm 0)) fun p64 =>
                    .jnz (.var p64.fst)
                      (.let_ (op2 (.cmp .ule i64) (.var p60.fst) (.imm 32)) fun p65 =>
                      .jnz (.var p65.fst)
                        (.let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun p66 =>
                        .let_ (op2 (.add i64) (.var p66.fst) (.imm 4)) fun p67 =>
                        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                          (.var outKs, .var p67.fst, .var p60.fst, ()) fun _ => .jump Js.fst ())
                        (.jump Js.fst ()))
                      (.jump Js.fst ()))))))) mc := by
  let elBv := hsReadU16At body (pos.toNat + 2)
  have helNat : elBv.toNat = hsReadU16Nat body (pos.toNat + 2) := hsReadU16At_toNat body _
  have helZ : (BitVec.setWidth 64 elBv).toNat = hsReadU16Nat body (pos.toNat + 2) := by
    rw [bv16_zext64_toNat, helNat]
  have helLt : hsReadU16Nat body (pos.toNat + 2) < 65536 := helNat ▸ elBv.isLt
  step_ops; rw [wpRoInd_jnz]
  by_cases hel4 : hsReadU16Nat body (pos.toNat + 2) < 4
  · rw [ite_eq_left hel4] at hQcur
    have hult4 : BitVec.ult (BitVec.setWidth 64 elBv) 4 = true := by
      rw [BitVec.ult, helZ]; exact decide_eq_true hel4
    refine ⟨fun _ => ?_, fun hf => (by dsimp only [elBv] at hult4; rw [hult4] at hf; cases hf)⟩
    step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
  · rw [ite_eq_right hel4] at hQcur hksNone
    have hult4F : BitVec.ult (BitVec.setWidth 64 elBv) 4 = false := by
      rw [BitVec.ult, helZ]; exact decide_eq_false hel4
    refine ⟨fun ht => (by dsimp only [elBv] at hult4F; rw [hult4F] at ht; cases ht), fun _ => ?_⟩
    step_ops
    refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat + 4) (by omega) hbodyMax (by
      dsimp only [Arg.val]; apply congrArg (bodyPtr + ·)
      exact BitVec.eq_of_toNat_eq (by rw [hp4To, bv64_ofNat_toNat (by omega)])) ?_
    step_ops
    refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat + 4 + 2) (by omega) hbodyMax (by
      dsimp only [Arg.val]; rw [BitVec.add_assoc]; congr 1
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hp4To, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])) ?_
    let grpBv := hsReadU16At body (pos.toNat + 4)
    let klBv := hsReadU16At body (pos.toNat + 4 + 2)
    have hklNat : klBv.toNat = hsReadU16Nat body (pos.toNat + 4 + 2) := hsReadU16At_toNat body _
    have hklZ : (BitVec.setWidth 64 klBv).toNat = hsReadU16Nat body (pos.toNat + 4 + 2) := by
      rw [bv16_zext64_toNat, hklNat]
    have hklLt : hsReadU16Nat body (pos.toNat + 4 + 2) < 65536 := hklNat ▸ klBv.isLt
    have h4klTo : (4 + BitVec.setWidth 64 klBv).toNat =
        4 + hsReadU16Nat body (pos.toNat + 4 + 2) := by
      rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl, hklZ,
        Nat.mod_eq_of_lt (by omega)]
    step_ops; rw [wpRoInd_jnz]
    by_cases h4kl : (4 + hsReadU16Nat body (pos.toNat + 4 + 2) !=
        hsReadU16Nat body (pos.toNat + 2)) = true
    · rw [ite_eq_left h4kl] at hQcur
      have hne4k : 4 + BitVec.setWidth 64 klBv ≠ BitVec.setWidth 64 elBv := fun h => by
        have := congrArg BitVec.toNat h; rw [h4klTo, helZ] at this
        simp only [bne_iff_ne] at h4kl; exact h4kl this
      refine ⟨fun _ => ?_, fun hf => (by
        dsimp only [klBv, elBv] at hne4k; exact absurd hne4k (decide_eq_false_iff_not.mp hf))⟩
      step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
    · rw [ite_eq_right h4kl] at hQcur hksNone
      have heq4k : 4 + hsReadU16Nat body (pos.toNat + 4 + 2) =
          hsReadU16Nat body (pos.toNat + 2) := by simpa using h4kl
      have hbv4k : 4 + BitVec.setWidth 64 klBv = BitVec.setWidth 64 elBv :=
        BitVec.eq_of_toNat_eq (by rw [h4klTo, helZ, heq4k])
      refine ⟨fun ht => (by
        dsimp only [klBv, elBv] at hbv4k; exact absurd hbv4k (decide_eq_true_eq.mp ht)),
        fun _ => ?_⟩
      step_ops; rw [wpRoInd_jnz]
      by_cases hkl0 : (hsReadU16Nat body (pos.toNat + 4 + 2) == 0) = true
      · rw [ite_eq_left hkl0] at hQcur
        have hbv0 : BitVec.setWidth 64 klBv = 0 :=
          BitVec.eq_of_toNat_eq (by rw [hklZ]; simpa using hkl0)
        refine ⟨fun _ => ?_, fun hf => (by dsimp only [klBv] at hbv0; simp [hbv0] at hf)⟩
        step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
      · rw [ite_eq_right hkl0] at hQcur hksNone
        have hklPos : 0 < hsReadU16Nat body (pos.toNat + 4 + 2) := by
          simp only [beq_iff_eq] at hkl0; omega
        have hbvNe0 : BitVec.setWidth 64 klBv ≠ 0 := fun h => by
          have := congrArg BitVec.toNat h
          rw [hklZ, show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
        refine ⟨fun ht => (by
          dsimp only [klBv] at hbvNe0; exact absurd (decide_eq_true_eq.mp ht) hbvNe0), fun _ => ?_⟩
        have hklBvEq : BitVec.setWidth 64 klBv =
            BitVec.ofNat 64 (hsReadU16Nat body (pos.toNat + 4 + 2)) :=
          BitVec.eq_of_toNat_eq (by rw [hklZ, bv64_ofNat_toNat (by omega)])
        obtain ⟨m2, hdj2, hpost2, hwrap2⟩ := sh_post_loop_store_gk hmcDisj hmcPost grpBv
          (hsReadU16Nat body (pos.toNat + 4 + 2))
        dsimp only [klBv] at hklBvEq; rw [hklBvEq]
        refine hwrap2 _ ?_
        rw [wpRoInd.eq_def]; rintro ⟨j51', ⟨⟩⟩ ⟨hj51', _⟩
        let ksPfx := if hsReadU16Nat body (pos.toNat + 4 + 2) ≤ 32 then
          (body.drop (pos.toNat + 4 + 4)).take (hsReadU16Nat body (pos.toNat + 4 + 2))
          else st.peerKsPrefix
        let stNext : ParsedShRawState :=
          { st with
            group := grpBv, ksLen := hsReadU16Nat body (pos.toNat + 4 + 2)
            peerKsPrefix := ksPfx, seenMask := st.seenMask ||| 2 }
        have hdone51 : ∀ m3, m3.inter ro.mem = ∅ →
            ShPostLoop outC outG outKs outKsLen ksSlot R_cur stNext m3 → j51' () m3 :=
          fun m3 hdj3 hpost3 => hj51' () m3 (by
            rw [wpRoInd_jump]; exact hj51 m3 stNext hdj3 rfl hpost3 hksNone hQcur)
        step_ops; rw [wpRoInd_jnz]
        by_cases hks0 : outKs = 0#64
        · refine ⟨fun ht => (by simp [hks0] at ht), fun _ => ?_⟩
          rw [wpRoInd_jump]
          have hslotNone : ksSlot = none := by
            cases hks : ksSlot with
            | none => rfl
            | some oldKs => rw [hks] at hksSlot; exact absurd hks0 hksSlot.1
          refine hdone51 m2 hdj2 ?_
          dsimp only [ShPostLoop, ShKsMem, stNext] at hpost2 ⊢; rw [hslotNone] at hpost2 ⊢
          exact hpost2
        · refine ⟨fun _ => ?_, fun hf => absurd hks0 (decide_eq_false_iff_not.mp hf)⟩
          step_ops; rw [wpRoInd_jnz]
          by_cases hle32 : hsReadU16Nat body (pos.toNat + 4 + 2) ≤ 32
          · have huleT : BitVec.ule (BitVec.ofNat 64 (hsReadU16Nat body (pos.toNat + 4 + 2))) 32 =
                true := by rw [BitVec.ule, bv64_ofNat_toNat (by omega)]; exact decide_eq_true hle32
            refine ⟨fun _ => ?_, fun hf => (by rw [huleT] at hf; cases hf)⟩
            have hksPfxEq : ksPfx =
                (body.drop (pos.toNat + 4 + 4)).take (hsReadU16Nat body (pos.toNat + 4 + 2)) := by
              dsimp only [ksPfx]; rw [ite_eq_left hle32]
            exact sh_ks_copy_step hCopy hbodyMax hp4To he4elLe hendPosEq heq4k hklPos hle32 hks0
              hs2Zero hksInvar hksSlot hfb_cur hdj2 hpost2
              (by simpa [ksPfx, hksPfxEq] using hksNone)
              (fun m3 hdj3 hp3 => hdone51 m3 hdj3 (by simpa [stNext, hksPfxEq] using hp3))
          · have huleF : BitVec.ule (BitVec.ofNat 64 (hsReadU16Nat body (pos.toNat + 4 + 2))) 32 =
                false := by
              rw [BitVec.ule, bv64_ofNat_toNat (by omega)]; exact decide_eq_false hle32
            refine ⟨fun ht => (by rw [huleF] at ht; cases ht), fun _ => ?_⟩
            rw [wpRoInd_jump]
            have hksEq : ksPfx = st.peerKsPrefix := by dsimp only [ksPfx]; rw [ite_eq_right hle32]
            refine hdone51 m2 hdj2 ?_
            dsimp only [ShPostLoop, stNext] at hpost2 ⊢; rw [hksEq]; exact hpost2

/-- `ext_type == 44` (HRR cookie) branch WP helper. -/
private theorem sh_raw_ext44_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {bodyPtr outC outG outKs outKsLen pos : BitVec 64} {ksSlot : Option (List UInt8)}
    {R_cur : Mem 64 → Prop} {body : List UInt8} {mc : Mem 64} {Q : Post [i32]} {X : XPost}
    {cipherBv : BitVec 16} {seen : BitVec 32} {isHrr : Bool} {j1' : Cont [i32]}
    {st : ParsedShRawState} {f' endPos : Nat}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hbodyMax : body.length < 2 ^ 64) (hp4To : (pos + 4).toNat = pos.toNat + 4)
    (he4elLe : pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2) ≤ endPos)
    (hendPosEq : endPos = body.length) (hseen8 : st.seenMask < 8)
    (hseenEq : seen = BitVec.ofNat 32 st.seenMask)
    (hksInvar : st.peerKsPrefix ≠ [] → (st.seenMask &&& 2) ≠ 0)
    (hmcPost : ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc)
    (hbr_mc : BytesReadable ro mc bodyPtr body)
    (hksNone : ksSlot = none → outKs = 0#64 ∨
      match (if !isHrr then Except.error (sslAdUnsupportedExtension, st)
        else if ((st.seenMask &&& 4) != 0) = true then Except.error (sslAdIllegalParameter, st)
        else if hsReadU16Nat body (pos.toNat + 2) < 3 then Except.error (sslAdDecodeError, st)
        else if (2 + hsReadU16Nat body (pos.toNat + 4) != hsReadU16Nat body (pos.toNat + 2) ||
            hsReadU16Nat body (pos.toNat + 4) == 0) = true then
          Except.error (sslAdDecodeError, st)
        else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos isHrr { st with seenMask := st.seenMask ||| 4 }) with
      | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = [])
    (hQcur : ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr
      (if !isHrr then Except.error (sslAdUnsupportedExtension, st)
       else if ((st.seenMask &&& 4) != 0) = true then Except.error (sslAdIllegalParameter, st)
       else if hsReadU16Nat body (pos.toNat + 2) < 3 then Except.error (sslAdDecodeError, st)
       else if (2 + hsReadU16Nat body (pos.toNat + 4) != hsReadU16Nat body (pos.toNat + 2) ||
           hsReadU16Nat body (pos.toNat + 4) == 0) = true then
         Except.error (sslAdDecodeError, st)
       else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
         endPos isHrr { st with seenMask := st.seenMask ||| 4 }))
    (hj1'' : ∀ (seen' : BitVec 32),
      let st' : ParsedShRawState := { st with seenMask := st.seenMask ||| 4 }
      st'.seenMask < 8 → seen' = BitVec.ofNat 32 st'.seenMask →
      (st'.peerKsPrefix ≠ [] → (st'.seenMask &&& 2) ≠ 0) →
      (ksSlot = none → outKs = 0#64 ∨
        match parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
            endPos isHrr st' with
        | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = []) →
      ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr
        (parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos isHrr st') → j1' (seen', ()) mc) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.cmp .eq i64) (.var (if isHrr = true then 1#64 else 0#64)) (.imm 0)) fun p53 =>
        .jnz (.var p53.fst)
          (.let_ (op1 (.neg i32) (.imm 110)) fun pn => .ret (.var pn.fst, ()))
          (.let_ (op2 (.and i32) (.var seen) (.imm 4)) fun p54 =>
          .let_ (op2 (.cmp .ne i32) (.var p54.fst) (.imm 0)) fun p55 =>
          .jnz (.var p55.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun pn => .ret (.var pn.fst, ()))
            (.let_ (op2 (.cmp .ult i64)
                (.var (BitVec.setWidth 64 (hsReadU16At body (pos.toNat + 2)))) (.imm 3)) fun p56 =>
            .jnz (.var p56.fst)
              (.let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ()))
              (.let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun pa =>
              .call (as := [i64]) (bs := [i16]) "hs_read_u16" (.var pa.fst, ()) fun pr =>
              .let_ (op1 (.zext 16 64) (.var pr.fst)) fun pz =>
              .group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  .let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ())) Blocks.nil)
                fun Js1 =>
                .let_ (op2 (.add i64) (.imm 2) (.var pz.fst)) fun p57 =>
                .let_ (op2 (.cmp .ne i64) (.var p57.fst)
                    (.var (BitVec.setWidth 64 (hsReadU16At body (pos.toNat + 2))))) fun p58 =>
                .jnz (.var p58.fst) (.jump Js1.fst ())
                  (.let_ (op2 (.cmp .eq i64) (.var pz.fst) (.imm 0)) fun p59 =>
                  .jnz (.var p59.fst) (.jump Js1.fst ())
                    (.let_ (op2 (.or i32) (.var seen) (.imm 4)) fun por =>
                      .jump j1' (.var por.fst, ()))))))) mc := by
  let elBv := hsReadU16At body (pos.toNat + 2)
  have helNat : elBv.toNat = hsReadU16Nat body (pos.toNat + 2) := hsReadU16At_toNat body _
  have helZ : (BitVec.setWidth 64 elBv).toNat = hsReadU16Nat body (pos.toNat + 2) := by
    rw [bv16_zext64_toNat, helNat]
  have helLt : hsReadU16Nat body (pos.toNat + 2) < 65536 := helNat ▸ elBv.isLt
  step_ops; rw [wpRoInd_jnz]
  cases isHrr with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hQcur ⊢
    refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩
    step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQcur hksNone ⊢
    refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
    step_ops; rw [wpRoInd_jnz]
    by_cases hs4 : ((st.seenMask &&& 4) != 0) = true
    · rw [ite_eq_left hs4] at hQcur
      have hs4Ne : seen &&& 4 ≠ 0 := by
        rw [hseenEq, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
          ne_eq, bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs4
      refine ⟨fun _ => ?_, fun hf => absurd hs4Ne (decide_eq_false_iff_not.mp hf)⟩
      step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
    · rw [ite_eq_right hs4] at hQcur hksNone
      have hs4Bv0 : seen &&& 4 = 0 := by
        rw [hseenEq, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
          bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs4
      refine ⟨fun ht => absurd hs4Bv0 (decide_eq_true_eq.mp ht), fun _ => ?_⟩
      step_ops; rw [wpRoInd_jnz]
      by_cases hel3 : hsReadU16Nat body (pos.toNat + 2) < 3
      · rw [ite_eq_left hel3] at hQcur
        have hult3 : BitVec.ult (BitVec.setWidth 64 elBv) 3 = true := by
          rw [BitVec.ult, helZ]; exact decide_eq_true hel3
        refine ⟨fun _ => ?_, fun hf => (by dsimp only [elBv] at hult3; rw [hult3] at hf; cases hf)⟩
        step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
      · rw [ite_eq_right hel3] at hQcur hksNone
        have hult3F : BitVec.ult (BitVec.setWidth 64 elBv) 3 = false := by
          rw [BitVec.ult, helZ]; exact decide_eq_false hel3
        refine ⟨fun ht => (by dsimp only [elBv] at hult3F; rw [hult3F] at ht; cases ht),
          fun _ => ?_⟩
        step_ops
        refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat + 4) (by omega) hbodyMax (by
          dsimp only [Arg.val]; apply congrArg (bodyPtr + ·)
          exact BitVec.eq_of_toNat_eq (by rw [hp4To, bv64_ofNat_toNat (by omega)])) ?_
        let ckBv := hsReadU16At body (pos.toNat + 4)
        have hckNat : ckBv.toNat = hsReadU16Nat body (pos.toNat + 4) := hsReadU16At_toNat body _
        have hckZ : (BitVec.setWidth 64 ckBv).toNat = hsReadU16Nat body (pos.toNat + 4) := by
          rw [bv16_zext64_toNat, hckNat]
        have hckLt : hsReadU16Nat body (pos.toNat + 4) < 65536 := hckNat ▸ ckBv.isLt
        have h2ckTo : (2 + BitVec.setWidth 64 ckBv).toNat =
            2 + hsReadU16Nat body (pos.toNat + 4) := by
          rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, hckZ,
            Nat.mod_eq_of_lt (by omega)]
        step_ops
        by_cases hckBad : (2 + hsReadU16Nat body (pos.toNat + 4) !=
            hsReadU16Nat body (pos.toNat + 2) || hsReadU16Nat body (pos.toNat + 4) == 0) = true
        · rw [ite_eq_left hckBad] at hQcur
          refine wpRoInd_group1_rev (ts := []) (fun () m' => mc = m')
            (fun _ _ _ h => by
              subst h; simp only [Blocks.get]; step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost)
            fun j50 hj50 => ?_
          step_ops; rw [wpRoInd_jnz]
          simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hckBad
          by_cases hne : 2 + hsReadU16Nat body (pos.toNat + 4) ≠ hsReadU16Nat body (pos.toNat + 2)
          · have hbvNe : 2 + BitVec.setWidth 64 ckBv ≠ BitVec.setWidth 64 elBv := fun h => hne (by
              have := congrArg BitVec.toNat h; rwa [h2ckTo, helZ] at this)
            refine ⟨fun _ => by rw [wpRoInd_jump]; exact hj50 () mc rfl, fun hf => (by
              dsimp only [ckBv, elBv] at hbvNe; exact absurd hbvNe (decide_eq_false_iff_not.mp hf))⟩
          · have hck0 : hsReadU16Nat body (pos.toNat + 4) = 0 := hckBad.resolve_left hne
            have hbvEq : 2 + BitVec.setWidth 64 ckBv = BitVec.setWidth 64 elBv :=
              BitVec.eq_of_toNat_eq (by rw [h2ckTo, helZ, Classical.not_not.mp hne])
            have hbv0 : BitVec.setWidth 64 ckBv = 0 :=
              BitVec.eq_of_toNat_eq (by rw [hckZ, hck0]; rfl)
            refine ⟨fun ht => (by
              dsimp only [ckBv, elBv] at hbvEq; exact absurd hbvEq (decide_eq_true_eq.mp ht)),
              fun _ => ?_⟩
            step_ops; rw [wpRoInd_jnz]
            refine ⟨fun _ => by rw [wpRoInd_jump]; exact hj50 () mc rfl, fun hf => (by
              dsimp only [ckBv] at hbv0; simp [hbv0] at hf)⟩
        · rw [ite_eq_right hckBad] at hQcur hksNone
          have hckOk : 2 + hsReadU16Nat body (pos.toNat + 4) =
              hsReadU16Nat body (pos.toNat + 2) ∧ hsReadU16Nat body (pos.toNat + 4) ≠ 0 := by
            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or,
              Classical.not_not] at hckBad; exact hckBad
          have hbvEq : 2 + BitVec.setWidth 64 ckBv = BitVec.setWidth 64 elBv :=
            BitVec.eq_of_toNat_eq (by rw [h2ckTo, helZ, hckOk.1])
          have hbvNe0 : BitVec.setWidth 64 ckBv ≠ 0 := fun h => hckOk.2 (by
            have := congrArg BitVec.toNat h; rw [hckZ] at this; exact this)
          refine wpRoInd_group1_rev (ts := []) (fun _ _ => False) (fun _ _ _ h => h.elim)
            fun _ _ => ?_
          step_ops; rw [wpRoInd_jnz]
          refine ⟨fun ht => (by
            dsimp only [ckBv, elBv] at hbvEq; exact absurd hbvEq (decide_eq_true_eq.mp ht)),
            fun _ => ?_⟩
          step_ops; rw [wpRoInd_jnz]
          refine ⟨fun ht => (by
            dsimp only [ckBv] at hbvNe0; exact absurd (decide_eq_true_eq.mp ht) hbvNe0),
            fun _ => ?_⟩
          step_ops; rw [wpRoInd_jump]
          have hor4 : seen ||| 4 = BitVec.ofNat 32 (st.seenMask ||| 4) := by
            rw [hseenEq, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl]
            exact bv32_or_ofNat (by omega) (by decide)
          exact hj1'' (seen ||| 4)
            (Nat.or_lt_two_pow (n := 3) hseen8 (by decide)) hor4 (fun hne => by
              rw [nat_and2_ne_zero_iff, Nat.testBit_or, (nat_and2_ne_zero_iff _).mp (hksInvar hne)]
              rfl) hksNone hQcur

/-- Loop-exit `seen & 6` / `seen & 2` check + `*out_cipher = cipher; return 1;` WP helper. -/
private theorem sh_raw_loop_exit_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {outC outG outKs outKsLen : BitVec 64} {ksSlot : Option (List UInt8)}
    {R_cur : Mem 64 → Prop} {mc : Mem 64} {Q : Post [i32]} {X : XPost}
    {cipherBv : BitVec 16} {seen : BitVec 32} {isHrr : Bool} {st : ParsedShRawState}
    (hseen8 : st.seenMask < 8) (hseenEq : seen = BitVec.ofNat 32 st.seenMask)
    (hmcPost : ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc)
    (hQcur : ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr (.ok st)) :
    let isHrr64 : BitVec 64 := if isHrr = true then 1#64 else 0#64
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          .store (t := i16) (.var cipherBv) (.var outC) (.ret (.imm 1, ()))) Blocks.nil)
        fun Js =>
        .let_ (op2 (.cmp .eq i64) (.var isHrr64) (.imm 1)) fun pc =>
        .jnz (.var pc.fst)
          (.let_ (op2 (.and i32) (.var seen) (.imm 6)) fun pa =>
          .let_ (op2 (.cmp .eq i32) (.var pa.fst) (.imm 0)) fun pe =>
          .jnz (.var pe.fst)
            (.let_ (op1 (.neg i32) (.imm 47)) fun pn => .ret (.var pn.fst, ())) (.jump Js.fst ()))
          (.let_ (op2 (.and i32) (.var seen) (.imm 2)) fun pa =>
          .let_ (op2 (.cmp .eq i32) (.var pa.fst) (.imm 0)) fun pe =>
          .jnz (.var pe.fst)
            (.let_ (op1 (.neg i32) (.imm 109)) fun pn => .ret (.var pn.fst, ()))
            (.jump Js.fst ()))) mc := by
  dsimp only [ShQOfRes] at hQcur
  refine wpRoInd_group1_rev (ts := []) (fun () m_ok => mc = m_ok ∧
    ∀ m', (cell (t := i16) outC cipherBv ⋆ cell (t := i16) outG st.group ⋆
      cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
      ShKsMem outKs ksSlot R_cur st.peerKsPrefix) m' → Q (1#32, ()) m') ?_ ?_
  · rintro _ ⟨⟩ _ ⟨rfl, hQok⟩
    simp only [Blocks.get]
    have hC : (cell (t := i16) outC 0#16 ⋆ (cell (t := i16) outG st.group ⋆
        cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
        ShKsMem outKs ksSlot R_cur st.peerKsPrefix)) mc := by
      dsimp only [ShPostLoop] at hmcPost; fperm hmcPost
    obtain ⟨hstC', hmC'⟩ := store_cell (t := i16) cipherBv (by decide) hC
    rw [wpRoInd_store]; dsimp only [Arg.val]; refine ⟨hstC', ?_⟩
    rw [wpRoInd_ret]; exact hQok _ (by fperm hmC')
  · intro jok hjok
    step_ops; rw [wpRoInd_jnz]
    cases isHrr with
    | true =>
      simp only [↓reduceIte] at hQcur ⊢
      refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩
      step_ops; rw [wpRoInd_jnz]
      by_cases hs6 : ((st.seenMask &&& 6) == 0) = true
      · rw [ite_eq_left hs6] at hQcur
        have hs6Bv0 : seen &&& 6 = 0 := by
          rw [hseenEq, show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl,
            bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs6
        refine ⟨fun _ => ?_, fun hf => absurd hs6Bv0 (decide_eq_false_iff_not.mp hf)⟩
        step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
      · rw [ite_eq_right hs6] at hQcur
        have hs6Ne : seen &&& 6 ≠ 0 := by
          rw [hseenEq, show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl,
            ne_eq, bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs6
        refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hs6Ne, fun _ => ?_⟩
        rw [wpRoInd_jump]; exact hjok () mc ⟨rfl, hQcur⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hQcur ⊢
      refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
      step_ops; rw [wpRoInd_jnz]
      by_cases hs2 : ((st.seenMask &&& 2) == 0) = true
      · rw [ite_eq_left hs2] at hQcur
        have hs2Bv0 : seen &&& 2 = 0 := by
          rw [hseenEq, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
            bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs2
        refine ⟨fun _ => ?_, fun hf => absurd hs2Bv0 (decide_eq_false_iff_not.mp hf)⟩
        step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
      · rw [ite_eq_right hs2] at hQcur
        have hs2Ne : seen &&& 2 ≠ 0 := by
          rw [hseenEq, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
            ne_eq, bv32_and_eq_zero_iff (by omega) (by decide)]; simpa using hs2
        refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hs2Ne, fun _ => ?_⟩
        rw [wpRoInd_jump]; exact hjok () mc ⟨rfl, hQcur⟩

private theorem sh_init_loop_props {outC outG outKs outKsLen : BitVec 64}
    {ksSlot : Option (List UInt8)} {R_cur : Mem 64 → Prop} {Q : Post [i32]}
    {body : List UInt8} {pos0 pos1 pos2 endPos : Nat} {isHrr : Bool}
    (hsub : endPos - pos2 = hsReadU16Nat body pos1)
    (hksSlot : match ksSlot with
      | none => outKs = 0#64 ∨
          (match (match parseTls13ShExtsAux (hsReadU16Nat body pos1) body pos2 endPos isHrr {} with
            | .error e => Except.error e
            | .ok st =>
              if isHrr = true then
                if (st.seenMask &&& 6 == 0) = true then Except.error (sslAdIllegalParameter, st)
                else Except.ok (ParsedShRaw.mk (hsReadU16At body pos0) st.group st.ksLen
                  st.peerKsPrefix true (st.seenMask &&& 4 != 0))
              else
                if (st.seenMask &&& 2 == 0) = true then Except.error (sslAdMissingExtension, st)
                else Except.ok (ParsedShRaw.mk (hsReadU16At body pos0) st.group st.ksLen
                  st.peerKsPrefix false false)) with
           | .ok res => res.peerKsPrefix = [] | .error (_, st) => st.peerKsPrefix = [])
      | some oldKs => outKs ≠ 0#64 ∧ oldKs.length = 32)
    (hQ_cur : match (match parseTls13ShExtsAux (hsReadU16Nat body pos1) body pos2 endPos isHrr {}
        with
        | .error e => Except.error e
        | .ok st =>
          if isHrr = true then
            if (st.seenMask &&& 6 == 0) = true then Except.error (sslAdIllegalParameter, st)
            else Except.ok (ParsedShRaw.mk (hsReadU16At body pos0) st.group st.ksLen
              st.peerKsPrefix true (st.seenMask &&& 4 != 0))
          else
            if (st.seenMask &&& 2 == 0) = true then Except.error (sslAdMissingExtension, st)
            else Except.ok (ParsedShRaw.mk (hsReadU16At body pos0) st.group st.ksLen
              st.peerKsPrefix false false)) with
      | .ok res => ∀ m', (cell (t := i16) outC res.cipher ⋆ cell (t := i16) outG res.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 res.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur res.peerKsPrefix) m' → Q (1#32, ()) m'
      | .error (al, st) => ∀ m', (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG st.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur st.peerKsPrefix) m' → Q (-BitVec.ofNat 32 al.toNat, ()) m') :
    (ksSlot = none → outKs = 0#64 ∨
      match parseTls13ShExtsAux (endPos - pos2) body pos2 endPos isHrr {} with
      | .ok st' => st'.peerKsPrefix = [] | .error (_, st') => st'.peerKsPrefix = []) ∧
    ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q (hsReadU16At body pos0) isHrr
      (parseTls13ShExtsAux (endPos - pos2) body pos2 endPos isHrr {}) := by
  rw [hsub]
  refine ⟨fun hnone => ?_, ?_⟩
  · rw [hnone] at hksSlot
    rcases hksSlot with h0 | hks0
    · exact Or.inl h0
    · right
      cases hr : parseTls13ShExtsAux (hsReadU16Nat body pos1) body pos2 endPos isHrr {} with
      | error e => rw [hr] at hks0; exact hks0
      | ok st' =>
        rw [hr] at hks0; dsimp only at hks0 ⊢
        cases isHrr with
        | true =>
          simp only [↓reduceIte] at hks0
          by_cases h6 : ((st'.seenMask &&& 6) == 0) = true
          · rw [ite_eq_left h6] at hks0; exact hks0
          · rw [ite_eq_right h6] at hks0; exact hks0
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hks0
          by_cases h2 : ((st'.seenMask &&& 2) == 0) = true
          · rw [ite_eq_left h2] at hks0; exact hks0
          · rw [ite_eq_right h2] at hks0; exact hks0
  · dsimp only [ShQOfRes]
    cases hr : parseTls13ShExtsAux (hsReadU16Nat body pos1) body pos2 endPos isHrr {} with
    | error e => rw [hr] at hQ_cur; exact hQ_cur
    | ok st' =>
      rw [hr] at hQ_cur; dsimp only at hQ_cur ⊢
      cases isHrr with
      | true =>
        simp only [↓reduceIte] at hQ_cur ⊢
        by_cases h6 : ((st'.seenMask &&& 6) == 0) = true
        · rw [ite_eq_left h6] at hQ_cur ⊢; exact hQ_cur
        · rw [ite_eq_right h6] at hQ_cur ⊢; exact hQ_cur
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hQ_cur ⊢
        by_cases h2 : ((st'.seenMask &&& 2) == 0) = true
        · rw [ite_eq_left h2] at hQ_cur ⊢; exact hQ_cur
        · rw [ite_eq_right h2] at hQ_cur ⊢; exact hQ_cur

/-- HRR `ext_type == 51` (`key_share`) branch WP helper. -/
private theorem sh_raw_ext51_hrr_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {bodyPtr outC outG outKs outKsLen pos : BitVec 64} {ksSlot : Option (List UInt8)}
    {R_cur : Mem 64 → Prop} {body : List UInt8} {mc : Mem 64} {Q : Post [i32]} {X : XPost}
    {cipherBv : BitVec 16} {j51 : Cont []} {st : ParsedShRawState} {f' endPos : Nat}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hbodyMax : body.length < 2 ^ 64) (hp4To : (pos + 4).toNat = pos.toNat + 4)
    (he4elLe : pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2) ≤ endPos)
    (hendPosEq : endPos = body.length) (hmcDisj : mc.inter ro.mem = ∅)
    (hmcPost : ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc)
    (hbr_mc : BytesReadable ro mc bodyPtr body)
    (hksNone : ksSlot = none → outKs = 0#64 ∨
      match (if (hsReadU16Nat body (pos.toNat + 2) != 2) = true then
          Except.error (sslAdDecodeError, st)
        else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos true
          { st with
            group := hsReadU16At body (pos.toNat + 4)
            ksLen := 0
            seenMask := st.seenMask ||| 2 }) with
      | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = [])
    (hQcur : ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv true
      (if (hsReadU16Nat body (pos.toNat + 2) != 2) = true then Except.error (sslAdDecodeError, st)
       else parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
         endPos true
         { st with
           group := hsReadU16At body (pos.toNat + 4)
           ksLen := 0
           seenMask := st.seenMask ||| 2 }))
    (hj51 : ∀ m2 (st' : ParsedShRawState), m2.inter ro.mem = ∅ →
      st'.seenMask = st.seenMask ||| 2 →
      ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m2 →
      (ksSlot = none → outKs = 0#64 ∨
        match parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
            endPos true st' with
        | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = []) →
      ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv true
        (parseTls13ShExtsAux f' body (pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2))
          endPos true st') → j51 () m2) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.cmp .ne i64)
          (.var (BitVec.setWidth 64 (hsReadU16At body (pos.toNat + 2)))) (.imm 2)) fun p54 =>
        .jnz (.var p54.fst)
          (.let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ()))
          (.let_ (op2 (.add i64) (.var bodyPtr) (.var (pos + 4))) fun p55 =>
          .call (as := [i64]) (bs := [i16]) "hs_read_u16" (.var p55.fst, ()) fun p56 =>
          .store (t := i16) (.var p56.fst) (.var outG)
            (.store (t := i64) (.imm 0) (.var outKsLen) (.jump j51 ())))) mc := by
  let elBv := hsReadU16At body (pos.toNat + 2)
  have helZ : (BitVec.setWidth 64 elBv).toNat = hsReadU16Nat body (pos.toNat + 2) := by
    rw [bv16_zext64_toNat, hsReadU16At_toNat]
  step_ops; rw [wpRoInd_jnz]
  by_cases hel2 : (hsReadU16Nat body (pos.toNat + 2) != 2) = true
  · rw [ite_eq_left hel2] at hQcur
    have hne2 : BitVec.setWidth 64 elBv ≠ 2 := fun h => by
      have := congrArg BitVec.toNat h; rw [helZ] at this
      simp only [bne_iff_ne] at hel2; exact hel2 this
    refine ⟨fun _ => ?_, fun hf => (by
      dsimp only [elBv] at hne2; exact absurd hne2 (decide_eq_false_iff_not.mp hf))⟩
    step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
  · rw [ite_eq_right hel2] at hQcur hksNone
    have helEq : hsReadU16Nat body (pos.toNat + 2) = 2 := by simpa using hel2
    have hbv2 : BitVec.setWidth 64 elBv = 2 :=
      BitVec.eq_of_toNat_eq (by rw [helZ, helEq]; rfl)
    refine ⟨fun ht => (by dsimp only [elBv] at hbv2; simp [hbv2] at ht), fun _ => ?_⟩
    step_ops
    refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat + 4) (by omega) hbodyMax (by
      dsimp only [Arg.val]; apply congrArg (bodyPtr + ·)
      exact BitVec.eq_of_toNat_eq (by rw [hp4To, bv64_ofNat_toNat (by omega)])) ?_
    obtain ⟨m2, hdj2, hpost2, hwrap2⟩ :=
      sh_post_loop_store_gk hmcDisj hmcPost (hsReadU16At body (pos.toNat + 4)) 0
    refine hwrap2 _ ?_; rw [wpRoInd_jump]
    exact hj51 m2
      { st with
        group := hsReadU16At body (pos.toNat + 4), ksLen := 0
        seenMask := st.seenMask ||| 2 }
      hdj2 rfl hpost2 hksNone hQcur

private theorem sh_raw_wf_unpack {body : List UInt8} {pos f' endPos : Nat}
    (hlt : pos < endPos) (hf' : endPos - pos = f' + 1)
    (hwf : shExtsWellFramedAux (f' + 1) body pos endPos = true) :
    pos + 4 ≤ endPos ∧ pos + 4 + hsReadU16Nat body (pos + 2) ≤ endPos ∧
    shExtsWellFramedAux (endPos - (pos + 4 + hsReadU16Nat body (pos + 2))) body
      (pos + 4 + hsReadU16Nat body (pos + 2)) endPos = true := by
  unfold shExtsWellFramedAux at hwf
  rw [ite_eq_right (by omega : ¬ (pos ≥ endPos))] at hwf
  have h4Le : pos + 4 ≤ endPos := Classical.byContradiction fun _ => by
    rw [ite_eq_left (by omega)] at hwf; cases hwf
  rw [ite_eq_right (by omega : ¬ (pos + 4 > endPos))] at hwf
  have helLe : pos + 4 + hsReadU16Nat body (pos + 2) ≤ endPos :=
    Classical.byContradiction fun _ => by rw [ite_eq_left (by omega)] at hwf; cases hwf
  rw [ite_eq_right (by omega : ¬ (pos + 4 + hsReadU16Nat body (pos + 2) > endPos))] at hwf
  refine ⟨h4Le, helLe, ?_⟩
  rw [← shExtsWellFramedAux_ge_fuel_raw f' _ body _ endPos (by omega) (Nat.le_refl _)]; exact hwf

private def ShLoopInv (ro : RoState) (outC outG outKs outKsLen : BitVec 64)
    (ksSlot : Option (List UInt8)) (R_cur : Mem 64 → Prop) (Q : Post [i32])
    (body : List UInt8) (endPos : Nat) (cipherBv : BitVec 16) (isHrr : Bool)
    (xs : Tup Val [i64, i32]) (mc : Mem 64) : Prop :=
  let (pos, seen, ()) := xs
  pos.toNat ≤ endPos ∧ mc.inter ro.mem = ∅ ∧
  shExtsWellFramedAux (endPos - pos.toNat) body pos.toNat endPos = true ∧
  ∃ st : ParsedShRawState,
    st.seenMask < 8 ∧ seen = BitVec.ofNat 32 st.seenMask ∧
    (st.peerKsPrefix ≠ [] → (st.seenMask &&& 2) ≠ 0) ∧
    (ksSlot = none → outKs = 0#64 ∨
      match parseTls13ShExtsAux (endPos - pos.toNat) body pos.toNat endPos isHrr st with
      | .ok st' => st'.peerKsPrefix = [] | .error (_, st') => st'.peerKsPrefix = []) ∧
    ShPostLoop outC outG outKs outKsLen ksSlot R_cur st mc ∧
    ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr
      (parseTls13ShExtsAux (endPos - pos.toNat) body pos.toNat endPos isHrr st)

private def ShStepInv (ro : RoState) (outC outG outKs outKsLen : BitVec 64)
    (ksSlot : Option (List UInt8)) (R_cur : Mem 64 → Prop) (Q : Post [i32])
    (body : List UInt8) (nextPos endPos : Nat) (cipherBv : BitVec 16) (isHrr : Bool)
    (xs : Tup Val [i32]) (m_next : Mem 64) : Prop :=
  let (seen', ()) := xs
  m_next.inter ro.mem = ∅ ∧
  ∃ st' : ParsedShRawState,
    st'.seenMask < 8 ∧ seen' = BitVec.ofNat 32 st'.seenMask ∧
    (st'.peerKsPrefix ≠ [] → (st'.seenMask &&& 2) ≠ 0) ∧
    (ksSlot = none → outKs = 0#64 ∨
      match parseTls13ShExtsAux (endPos - nextPos) body nextPos endPos isHrr st' with
      | .ok st'' => st''.peerKsPrefix = [] | .error (_, st'') => st''.peerKsPrefix = []) ∧
    ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m_next ∧
    ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr
      (parseTls13ShExtsAux (endPos - nextPos) body nextPos endPos isHrr st')

private theorem sh_raw_leg_ver_comp_err {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {legVerBv : BitVec 16} {comp : UInt8} {m1 : Mem 64}
    {eCont : Expr Val Cont [i32]}
    (hlcBad : (legVerBv.toNat != 0x0303 || comp != 0) = true)
    (hQ50 : Q (-50#32, ()) m1) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          .let_ (op1 (.neg i32) (.imm 50)) fun pn => .ret (.var pn.fst, ())) Blocks.nil)
        fun Js =>
        .let_ (op1 (.zext 16 32) (.var legVerBv)) fun p1 =>
        .let_ (op2 (.cmp .ne i32) (.var p1.fst) (.imm 771)) fun p2 =>
        .jnz (.var p2.fst) (.jump Js.fst ())
          (.let_ (op1 (.zext 8 32) (.var comp.toBitVec)) fun p3 =>
          .let_ (op2 (.cmp .ne i32) (.var p3.fst) (.imm 0)) fun p4 =>
          .jnz (.var p4.fst) (.jump Js.fst ()) eCont)) m1 := by
  rw [wpRoInd.eq_def]; rintro ⟨j50, ⟨⟩⟩ ⟨hj50, _⟩
  have hj50Ok : j50 () m1 := hj50 () m1 (by step_ops; rw [wpRoInd_ret]; exact hQ50)
  step_ops; rw [wpRoInd_jnz]
  by_cases hlv : legVerBv.toNat ≠ 0x0303
  · have hne32 : BitVec.setWidth 32 legVerBv ≠ 771 := fun h => hlv (by
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, show (771 : BitVec 32).toNat = 771 from rfl] at h1
      have : legVerBv.toNat < 65536 := legVerBv.isLt; omega)
    refine ⟨fun _ => by rw [wpRoInd_jump]; exact hj50Ok,
      fun hf => absurd hne32 (decide_eq_false_iff_not.mp hf)⟩
  · have hlvEq : legVerBv = 0x0303#16 :=
      BitVec.eq_of_toNat_eq (by rw [Classical.not_not.mp hlv]; rfl)
    have hlcOr : legVerBv.toNat ≠ 0x0303 ∨ comp ≠ 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne] at hlcBad; exact hlcBad
    have hcpNe : comp ≠ 0 := hlcOr.resolve_left hlv
    have hcp32 : BitVec.setWidth 32 comp.toBitVec ≠ 0 := fun h => hcpNe (by
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        show (0 : BitVec 32).toNat = 0 from rfl] at h1
      have : comp.toNat < 256 := comp.toBitVec.isLt
      have h0 : comp.toNat = 0 := by omega
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        rw [UInt8.toNat_toBitVec]; exact h0)))
    refine ⟨fun ht => (by rw [hlvEq] at ht; simp at ht), fun _ => ?_⟩
    step_ops; rw [wpRoInd_jnz]
    refine ⟨fun _ => by rw [wpRoInd_jump]; exact hj50Ok,
      fun hf => absurd hcp32 (decide_eq_false_iff_not.mp hf)⟩

private theorem bssl_parse_tls13_sh_raw_core (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hSv : Γ.Has "sh_check_sv_ext" (shCheckSvExtSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (bodyPtr bodyLen outC outG outKs outKsLen : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (body : List UInt8) (ksSlot : Option (List UInt8)) (R_cur : Mem 64 → Prop)
    (hbl : body.length = bodyLen.toNat) (hdisj : m.inter ro.mem = ∅)
    (hhrr : HrrRandomRo ro)
    (hksSlot : match ksSlot with
      | none => outKs = 0#64 ∨
          (match parseTls13ShRawPure body with
           | .ok res => res.peerKsPrefix = [] | .error (_, st) => st.peerKsPrefix = [])
      | some oldKs => outKs ≠ 0#64 ∧ oldKs.length = 32)
    (hm_cur : (region outC 2 ⋆ region outG 2 ⋆ region outKsLen 8 ⋆
      ShKsMem outKs ksSlot R_cur []) m)
    (hfb_cur : FrameBytesReadable ro m R_cur bodyPtr body)
    (hQ_cur : match parseTls13ShRawPure body with
      | .ok res => ∀ m', (cell (t := i16) outC res.cipher ⋆ cell (t := i16) outG res.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 res.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur res.peerKsPrefix) m' → Q (1#32, ()) m'
      | .error (al, st) => ∀ m', (cell (t := i16) outC 0#16 ⋆ cell (t := i16) outG st.group ⋆
          cell64 outKsLen (BitVec.ofNat 64 st.ksLen) ⋆
          ShKsMem outKs ksSlot R_cur st.peerKsPrefix) m' → Q (-BitVec.ofNat 32 al.toNat, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_parse_tls13_sh_raw_body
      (bodyPtr, bodyLen, outC, outG, outKs, outKsLen, ()) m Q X := by
  unfold Func.wpRoInd bssl_parse_tls13_sh_raw_body
  have hbodyMax : body.length < 2 ^ 64 := hbl ▸ bodyLen.isLt
  rcases hhrr with ⟨hrrPtr, R_hrr, hhrrAddr, hhrrRo⟩
  obtain ⟨hstC, hstG, hstK, hdisj1, hm1⟩ := sh_init_three_stores hdisj hm_cur
  step_ops; rw [show BitVec.setWidth 16 (0 : BitVec 32) = 0#16 by decide, wpRoInd_store]
  refine ⟨hstC, ?_⟩
  step_ops; rw [show BitVec.setWidth 16 (0 : BitVec 32) = 0#16 by decide, wpRoInd_store]
  refine ⟨hstG, ?_⟩
  rw [wpRoInd_store]; refine ⟨hstK, ?_⟩
  let m1 := storeMem (storeMem (storeMem m i16 outC 0#16) i16 outG 0#16) i64 outKsLen 0#64
  change wpRoInd ro Γ Ψ Q X _ m1
  have hbr1 : BytesReadable ro m1 bodyPtr body := sh_hbr_of_ks hfb_cur hdisj1 hm1
  dsimp only [parseTls13ShRawPure] at hQ_cur hksSlot
  step_ops; rw [wpRoInd_jnz]
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at hQ_cur
    have hlt38 : BitVec.ult bodyLen 38 = true := by simp [BitVec.ult, ← hbl, h38]
    refine ⟨fun _ => ?_, fun hf => (by rw [hlt38] at hf; cases hf)⟩
    step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
  · rw [ite_eq_right h38] at hQ_cur hksSlot
    have hge38 : 38 ≤ body.length := by omega
    have hlt38F : BitVec.ult bodyLen 38 = false := by simp [BitVec.ult, ← hbl]; omega
    refine ⟨fun ht => (by rw [hlt38F] at ht; cases ht), fun _ => ?_⟩
    refine wpRoInd_call_u16 hU16 hbr1 (off := 0) (by omega) hbodyMax (by simp [Arg.val]) ?_
    step_ops; rw [wpRoInd_load]; dsimp only [Arg.val]
    rw [show BitVec.signExtend 64 (34 : BitVec 32) = 34#64 by decide]
    refine ⟨_, load_byte_bytesReadable (off := 34) (by omega) hbodyMax hbr1, ?_⟩
    let legVerBv := hsReadU16At body 0
    have hlegNat : legVerBv.toNat = hsReadU16Nat body 0 := hsReadU16At_toNat body 0
    let sid := (body.getD 34 0).toNat
    have hsidLt : sid < 256 := (body.getD 34 0).toBitVec.isLt
    have hsidZ : (BitVec.setWidth 64 (body.getD 34 0).toBitVec).toNat = sid := by
      rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
    step_ops; rw [wpRoInd_jnz]
    by_cases hsid32 : sid > 32
    · rw [ite_eq_left hsid32] at hQ_cur
      have hgt32 : BitVec.ult 32 (BitVec.setWidth 64 (body.getD 34 0).toBitVec) = true := by
        rw [BitVec.ult, show (32 : BitVec 64).toNat = 32 from rfl, hsidZ]
        exact decide_eq_true hsid32
      refine ⟨fun _ => ?_, fun hf => (by rw [hgt32] at hf; cases hf)⟩
      step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
    · rw [ite_eq_right hsid32] at hQ_cur hksSlot
      have hgt32F : BitVec.ult 32 (BitVec.setWidth 64 (body.getD 34 0).toBitVec) = false := by
        rw [BitVec.ult, show (32 : BitVec 64).toNat = 32 from rfl, hsidZ]
        exact decide_eq_false (by omega)
      refine ⟨fun ht => (by rw [hgt32F] at ht; cases ht), fun _ => ?_⟩
      let pos0 := 35 + sid
      have hpos0Bv : 35 + BitVec.setWidth 64 (body.getD 34 0).toBitVec = BitVec.ofNat 64 pos0 :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, show (35 : BitVec 64).toNat = 35 from rfl, hsidZ,
            Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])
      step_ops; rw [hpos0Bv]; step_ops; rw [wpRoInd_jnz]
      have hp03To : (BitVec.ofNat 64 pos0 + 3).toNat = pos0 + 3 := by
        rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), show (3 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hp0 : pos0 + 3 > body.length
      · rw [ite_eq_left hp0] at hQ_cur
        have hugt : BitVec.ult bodyLen (BitVec.ofNat 64 pos0 + 3) = true := by
          rw [BitVec.ult, hp03To, ← hbl]; exact decide_eq_true hp0
        refine ⟨fun _ => ?_, fun hf => (by rw [hugt] at hf; cases hf)⟩
        step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
      · rw [ite_eq_right hp0] at hQ_cur hksSlot
        have hugtF : BitVec.ult bodyLen (BitVec.ofNat 64 pos0 + 3) = false := by
          rw [BitVec.ult, hp03To, ← hbl]; exact decide_eq_false (by omega)
        refine ⟨fun ht => (by rw [hugtF] at ht; cases ht), fun _ => ?_⟩
        step_ops
        refine wpRoInd_call_u16 hU16 hbr1 (off := pos0) (by omega) hbodyMax (by rfl) ?_
        let cipherBv := hsReadU16At body pos0
        step_ops; rw [wpRoInd_load]; dsimp only [Arg.val]
        rw [show BitVec.ofNat 64 pos0 + 2 = BitVec.ofNat 64 (pos0 + 2) from
          BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega),
              show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
              bv64_ofNat_toNat (by omega)])]
        refine ⟨_, load_byte_bytesReadable (off := pos0 + 2) (by omega) hbodyMax hbr1, ?_⟩
        let comp := body.getD (pos0 + 2) 0
        let pos1 := pos0 + 3
        have hpos1Bv : BitVec.ofNat 64 pos0 + 3 = BitVec.ofNat 64 pos1 :=
          BitVec.eq_of_toNat_eq (by rw [hp03To, bv64_ofNat_toNat (by omega)])
        step_ops; rw [hpos1Bv]; step_ops; rw [wpRoInd_jnz]
        by_cases hp1Eq : pos1 = body.length
        · rw [ite_eq_left (beq_iff_eq.mpr hp1Eq)] at hQ_cur
          have hbvEq : BitVec.ofNat 64 pos1 = bodyLen :=
            BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat (by omega), ← hbl, hp1Eq])
          refine ⟨fun _ => ?_, fun hf => (by simp [hbvEq] at hf)⟩
          step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
        · rw [ite_eq_right (fun h => hp1Eq (beq_iff_eq.mp h))] at hQ_cur hksSlot
          have hbvNe : BitVec.ofNat 64 pos1 ≠ bodyLen := fun h => hp1Eq (by
            have := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat (by omega), ← hbl] at this)
          refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hbvNe, fun _ => ?_⟩
          have hp12To : (BitVec.ofNat 64 pos1 + 2).toNat = pos1 + 2 := by
            rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega),
              show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
          step_ops; rw [wpRoInd_jnz]
          by_cases hp12 : pos1 + 2 > body.length
          · rw [ite_eq_left hp12] at hQ_cur
            have hugt2 : BitVec.ult bodyLen (BitVec.ofNat 64 pos1 + 2) = true := by
              rw [BitVec.ult, hp12To, ← hbl]; exact decide_eq_true hp12
            refine ⟨fun _ => ?_, fun hf => (by rw [hugt2] at hf; cases hf)⟩
            step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
          · rw [ite_eq_right hp12] at hQ_cur hksSlot
            have hugt2F : BitVec.ult bodyLen (BitVec.ofNat 64 pos1 + 2) = false := by
              rw [BitVec.ult, hp12To, ← hbl]; exact decide_eq_false (by omega)
            refine ⟨fun ht => (by rw [hugt2F] at ht; cases ht), fun _ => ?_⟩
            step_ops
            refine wpRoInd_call_u16 hU16 hbr1 (off := pos1) (by omega) hbodyMax (by rfl) ?_
            let extsBv := hsReadU16At body pos1
            have hextsNat : extsBv.toNat = hsReadU16Nat body pos1 := hsReadU16At_toNat body pos1
            have hextsZ : (BitVec.setWidth 64 extsBv).toNat = hsReadU16Nat body pos1 := by
              rw [bv16_zext64_toNat, hextsNat]
            have hextsLt : hsReadU16Nat body pos1 < 65536 := hextsNat ▸ extsBv.isLt
            let pos2 := pos1 + 2
            have hpos2Bv : BitVec.ofNat 64 pos1 + 2 = BitVec.ofNat 64 pos2 :=
              BitVec.eq_of_toNat_eq (by rw [hp12To, bv64_ofNat_toNat (by omega)])
            have hendTo : (BitVec.ofNat 64 pos2 + BitVec.setWidth 64 extsBv).toNat =
                pos2 + hsReadU16Nat body pos1 := by
              rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), hextsZ,
                Nat.mod_eq_of_lt (by omega)]
            step_ops; rw [hpos2Bv]; step_ops; rw [wpRoInd_jnz]
            by_cases hlenNe : pos2 + hsReadU16Nat body pos1 ≠ body.length
            · rw [ite_eq_left (bne_iff_ne.mpr hlenNe)] at hQ_cur
              have hbvNe2 : BitVec.ofNat 64 pos2 + BitVec.setWidth 64 extsBv ≠ bodyLen := fun h =>
                hlenNe (by have := congrArg BitVec.toNat h; rwa [hendTo, ← hbl] at this)
              refine ⟨fun _ => ?_, fun hf => (by
                dsimp only [extsBv] at hbvNe2; exact absurd hbvNe2 (decide_eq_false_iff_not.mp hf))⟩
              step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
            · have hlenEq : pos2 + hsReadU16Nat body pos1 = body.length :=
                Classical.byContradiction hlenNe
              rw [ite_eq_right (fun h => bne_iff_ne.mp h hlenEq)] at hQ_cur hksSlot
              have hbvEq2 : BitVec.ofNat 64 pos2 + BitVec.setWidth 64 extsBv = bodyLen :=
                BitVec.eq_of_toNat_eq (by rw [hendTo, hlenEq, hbl])
              refine ⟨fun ht => (by
                dsimp only [extsBv] at hbvEq2; exact absurd hbvEq2 (decide_eq_true_eq.mp ht)),
                fun _ => ?_⟩
              step_ops; rw [wpRoInd_jnz]
              by_cases hexts0 : hsReadU16Nat body pos1 = 0
              · rw [ite_eq_left (beq_iff_eq.mpr hexts0)] at hQ_cur
                have hz0 : BitVec.setWidth 64 extsBv = 0 :=
                  BitVec.eq_of_toNat_eq (by rw [hextsZ, hexts0]; rfl)
                refine ⟨fun _ => ?_, fun hf => (by dsimp only [extsBv] at hz0; simp [hz0] at hf)⟩
                step_ops; rw [wpRoInd_ret]; exact hQ_cur m1 hm1
              · rw [ite_eq_right (fun h => hexts0 (beq_iff_eq.mp h))] at hQ_cur hksSlot
                have hzNe0 : BitVec.setWidth 64 extsBv ≠ 0 := fun h => hexts0 (by
                  have := congrArg BitVec.toNat h; rwa [hextsZ] at this)
                refine ⟨fun ht => (by
                  dsimp only [extsBv] at hzNe0; exact absurd (decide_eq_true_eq.mp ht) hzNe0),
                  fun _ => ?_⟩
                step_ops; rw [hbvEq2]
                refine wpRoInd_call_m hSv ?_
                dsimp only [shCheckSvExtSpec, vals, Arg.val]
                have hpos2To : (BitVec.ofNat 64 pos2).toNat = pos2 := bv64_ofNat_toNat (by omega)
                refine ⟨body, by rw [hpos2To, ← hbl]; omega, by rw [← hbl]; exact Nat.le_refl _,
                  by rw [← hbl]; omega, hbodyMax, hbr1, ?_⟩
                rw [hpos2To, ← hbl, ← hlenEq]
                cases hsv : shCheckSvExtPure body pos2 (pos2 + hsReadU16Nat body pos1) with
                | error al =>
                  rw [hsv] at hQ_cur; dsimp only
                  have halNe := shCheckSvExtAux_err_ne_one hsv
                  step_ops; rw [wpRoInd_jnz]
                  refine ⟨fun _ => ?_, fun hf => absurd halNe (decide_eq_false_iff_not.mp hf)⟩
                  rw [wpRoInd_ret]; exact hQ_cur m1 hm1
                | ok u =>
                  cases u; rw [hsv] at hQ_cur hksSlot
                  have hwf0 : shExtsWellFramedAux (hsReadU16Nat body pos1) body pos2
                      (pos2 + hsReadU16Nat body pos1) = true := by
                    have h := shExtsWellFramedAux_of_shCheckSvExtAux
                      (pos2 + hsReadU16Nat body pos1 - pos2) body pos2
                      (pos2 + hsReadU16Nat body pos1) false 0 hsv
                    rwa [Nat.add_sub_cancel_left] at h
                  step_ops; rw [wpRoInd_jnz]
                  refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
                  by_cases hlcBad : (hsReadU16Nat body 0 != 0x0303 || comp != 0) = true
                  · rw [ite_eq_left hlcBad] at hQ_cur
                    exact sh_raw_leg_ver_comp_err (legVerBv := legVerBv)
                      (by rw [hlegNat]; exact hlcBad) (hQ_cur m1 hm1)
                  · rw [ite_eq_right hlcBad] at hQ_cur hksSlot
                    have hlcOk : hsReadU16Nat body 0 = 0x0303 ∧ comp = 0 := by
                      simp only [Bool.or_eq_true, bne_iff_ne, not_or,
                        Classical.not_not] at hlcBad; exact hlcBad
                    have hlvEq : legVerBv = 0x0303#16 :=
                      BitVec.eq_of_toNat_eq (by rw [hlegNat, hlcOk.1]; rfl)
                    rw [wpRoInd.eq_def]; rintro ⟨_, ⟨⟩⟩ _; step_ops; rw [wpRoInd_jnz]
                    refine ⟨fun ht => (by
                      exfalso; dsimp only [legVerBv] at hlvEq; rw [hlvEq] at ht; simp at ht),
                      fun _ => ?_⟩
                    step_ops; rw [wpRoInd_jnz]
                    refine ⟨fun ht => (by
                      exfalso; dsimp only [comp] at hlcOk; rw [hlcOk.2] at ht; simp at ht),
                      fun _ => ?_⟩
                    step_ops; rw [wpRoInd.eq_def]; refine ⟨hrrPtr, hhrrAddr, ?_⟩; step_ops
                    refine wpRoInd_call_m hEq ?_
                    dsimp only [bsslCtMemeqSpec, vals, Arg.val]
                    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
                    have hbrRand : BytesReadable ro m1 (bodyPtr + 2) ((body.drop 2).take 32) := by
                      rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl]
                      exact bytesReadable_slice (off := 2) (n := 32) (by omega) hbodyMax hbr1
                    refine ⟨(body.drop 2).take 32, kHelloRetryRequest,
                      List.length_take_of_le (by rw [List.length_drop]; omega), by decide,
                      hbrRand, Or.inr ⟨hdisj1, R_hrr, hhrrRo⟩, ?_⟩
                    generalize hisHrrDef : ((body.drop 2).take 32 == kHelloRetryRequest) = isHrr
                      at hQ_cur hksSlot
                    have hisHrrIff :
                        ((body.drop 2).take 32 = kHelloRetryRequest) ↔ isHrr = true := by
                      rw [← hisHrrDef]; exact beq_iff_eq.symm
                    simp only [hisHrrIff]
                    let endPos := pos2 + hsReadU16Nat body pos1
                    have hendPosEq : endPos = body.length := hlenEq
                    dsimp only at hksSlot hQ_cur
                    obtain ⟨hInitKs, hInitQ⟩ := sh_init_loop_props (outC := outC) (outG := outG)
                      (outKs := outKs) (outKsLen := outKsLen) (ksSlot := ksSlot) (R_cur := R_cur)
                      (Q := Q) (pos0 := pos0) (pos1 := pos1) (pos2 := pos2) (endPos := endPos)
                      (by omega) hksSlot hQ_cur
                    refine wpRoInd_loop_inv (ts := [i64, i32])
                      (ShLoopInv ro outC outG outKs outKsLen ksSlot R_cur Q body endPos cipherBv
                        isHrr) (fun (pos, _, ()) _ => endPos - pos.toNat) ?_ ?_
                    · intro J hJ; rw [wpRoInd_jump]
                      exact hJ (BitVec.ofNat 64 pos2, 0#32, ()) m1
                        ⟨by rw [hpos2To]; omega, hdisj1,
                          by rw [hpos2To, show endPos - pos2 = hsReadU16Nat body pos1 by omega]
                             exact hwf0,
                          {}, by decide, rfl, fun h => (by simp at h),
                          by rw [hpos2To]; exact hInitKs, hm1, by rw [hpos2To]; exact hInitQ⟩
                    · rintro J ⟨pos, seen, ⟨⟩⟩ mc
                        ⟨hpLe, hmcDisj, hwf, st, hseen8, hseenEq, hksInvar, hksNone, hmcPost,
                          hQcur⟩ ih
                      simp only [Blocks.get]
                      have hbr_mc : BytesReadable ro mc bodyPtr body :=
                        sh_hbr_of_ks hfb_cur hmcDisj hmcPost
                      step_ops; rw [wpRoInd_jnz]
                      by_cases hlt : pos.toNat < endPos
                      · have hultT : BitVec.ult pos bodyLen = true := by
                          rw [BitVec.ult, ← hbl, ← hendPosEq]; exact decide_eq_true hlt
                        obtain ⟨f', hf'⟩ : ∃ f', endPos - pos.toNat = f' + 1 :=
                          ⟨endPos - pos.toNat - 1, by omega⟩
                        rw [hf'] at hwf hksNone hQcur
                        obtain ⟨h4Le, helLe, hwfNext⟩ := sh_raw_wf_unpack hlt hf' hwf
                        unfold parseTls13ShExtsAux at hksNone hQcur
                        rw [ite_eq_right (by omega : ¬ (pos.toNat ≥ endPos))] at hksNone hQcur
                        refine ⟨fun _ => ?_, fun hf => (by rw [hultT] at hf; cases hf)⟩
                        step_ops
                        refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat) (by omega) hbodyMax
                          (by simp [Arg.val]) ?_
                        step_ops
                        refine wpRoInd_call_u16 hU16 hbr_mc (off := pos.toNat + 2) (by omega)
                          hbodyMax (by
                            dsimp only [Arg.val]; rw [BitVec.add_assoc]
                            apply congrArg (bodyPtr + ·)
                            exact BitVec.eq_of_toNat_eq (by
                              rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                                Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])) ?_
                        let etBv := hsReadU16At body pos.toNat
                        let elBv := hsReadU16At body (pos.toNat + 2)
                        have hetNat : etBv.toNat = hsReadU16Nat body pos.toNat :=
                          hsReadU16At_toNat body _
                        have helNat : elBv.toNat = hsReadU16Nat body (pos.toNat + 2) :=
                          hsReadU16At_toNat body _
                        have helZ : (BitVec.setWidth 64 elBv).toNat =
                            hsReadU16Nat body (pos.toNat + 2) := by rw [bv16_zext64_toNat, helNat]
                        have helLt : hsReadU16Nat body (pos.toNat + 2) < 65536 := helNat ▸ elBv.isLt
                        have hp4To : (pos + 4).toNat = pos.toNat + 4 := by
                          rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hnextTo : (pos + 4 + BitVec.setWidth 64 elBv).toNat =
                            pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2) := by
                          rw [BitVec.toNat_add, hp4To, helZ, Nat.mod_eq_of_lt (by omega)]
                        step_ops
                        let nextPos := pos.toNat + 4 + hsReadU16Nat body (pos.toNat + 2)
                        refine wpRoInd_group1_rev (ts := [i32])
                          (ShStepInv ro outC outG outKs outKsLen ksSlot R_cur Q body nextPos endPos
                            cipherBv isHrr) ?_ ?_
                        · rintro _ ⟨seen', ⟨⟩⟩ m_next
                            ⟨hdjN, st', hs8', hsEq', hinv', hkn', hpost', hQN⟩
                          simp only [Blocks.get]; step_ops; rw [wpRoInd_jump]
                          refine ih (pos + 4 + BitVec.setWidth 64 elBv, seen', ()) m_next
                            (by dsimp only; rw [hnextTo]; omega)
                            ⟨by rw [hnextTo]; omega, hdjN, by rw [hnextTo]; exact hwfNext,
                              st', hs8', hsEq', hinv', by rw [hnextTo]; exact hkn', hpost',
                              by rw [hnextTo]; exact hQN⟩
                        · intro j1 hj1
                          have hfuelEq := fun st' => parseTls13ShExtsAux_ge_fuel f'
                            (endPos - nextPos) body nextPos endPos isHrr st'
                            (by omega) (Nat.le_refl _)
                          step_ops; rw [wpRoInd_jnz]
                          by_cases h43 : (hsReadU16Nat body pos.toNat == 43) = true
                          · rw [ite_eq_left h43] at hQcur hksNone
                            have het43 : etBv = 43#16 :=
                              BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h43)
                            refine ⟨fun _ => ?_, fun hf => (by
                              exfalso; dsimp only [etBv] at het43; rw [het43] at hf
                              exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                            step_ops; rw [wpRoInd_jump]
                            have hor1 : seen ||| 1 = BitVec.ofNat 32 (st.seenMask ||| 1) := by
                              rw [hseenEq, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
                              exact bv32_or_ofNat (by omega) (by decide)
                            refine hj1 (seen ||| 1, ()) mc ⟨hmcDisj,
                              { st with seenMask := st.seenMask ||| 1 },
                              Nat.or_lt_two_pow (n := 3) hseen8 (by decide), hor1,
                              fun hne => by
                                rw [nat_and2_ne_zero_iff, Nat.testBit_or,
                                  (nat_and2_ne_zero_iff _).mp (hksInvar hne)]; rfl,
                              by rw [← hfuelEq]; exact hksNone, hmcPost,
                              by rw [← hfuelEq]; exact hQcur⟩
                          · rw [ite_eq_right h43] at hQcur hksNone
                            have hetNe43 : etBv ≠ 43#16 := fun h => h43 (by
                              simp only [beq_iff_eq, ← hetNat, h]; rfl)
                            refine ⟨fun ht => (by
                              exfalso; apply hetNe43; dsimp only [etBv]
                              have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                            rw [wpRoInd.eq_def]; rintro ⟨j1', ⟨⟩⟩ ⟨hj1', _⟩
                            have hj1'' : ∀ xs m',
                                ShStepInv ro outC outG outKs outKsLen ksSlot R_cur Q body nextPos
                                  endPos cipherBv isHrr xs m' → j1' xs m' := fun xs m' hP =>
                              hj1' xs m' (by rw [wpRoInd_jump]; exact hj1 xs m' hP)
                            clear hj1 hj1'; step_ops; rw [wpRoInd_jnz]
                            by_cases h51 : (hsReadU16Nat body pos.toNat == 51) = true
                            · rw [ite_eq_left h51] at hQcur hksNone
                              have het51 : etBv = 51#16 :=
                                BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h51)
                              refine ⟨fun _ => ?_, fun hf => (by
                                exfalso; dsimp only [etBv] at het51; rw [het51] at hf
                                exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                              step_ops; rw [wpRoInd_jnz]
                              by_cases hs2 : ((st.seenMask &&& 2) != 0) = true
                              · rw [ite_eq_left hs2] at hQcur
                                have hs2Ne : seen &&& 2 ≠ 0 := by
                                  rw [hseenEq, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
                                    ne_eq, bv32_and_eq_zero_iff (by omega) (by decide)]
                                  simpa using hs2
                                refine ⟨fun _ => ?_, fun hf =>
                                  absurd hs2Ne (decide_eq_false_iff_not.mp hf)⟩
                                step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
                              · rw [ite_eq_right hs2] at hQcur hksNone
                                have hs2Zero : st.seenMask &&& 2 = 0 := by simpa using hs2
                                have hs2Bv0 : seen &&& 2 = 0 := by
                                  rw [hseenEq, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
                                    bv32_and_eq_zero_iff (by omega) (by decide)]; exact hs2Zero
                                refine ⟨fun ht => absurd hs2Bv0 (decide_eq_true_eq.mp ht),
                                  fun _ => ?_⟩
                                refine wpRoInd_group1_rev (ts := [])
                                  (fun () m51 => m51.inter ro.mem = ∅ ∧ ∃ st' : ParsedShRawState,
                                    st'.seenMask = st.seenMask ||| 2 ∧
                                    ShPostLoop outC outG outKs outKsLen ksSlot R_cur st' m51 ∧
                                    (ksSlot = none → outKs = 0#64 ∨
                                      match parseTls13ShExtsAux (endPos - nextPos) body nextPos
                                          endPos isHrr st' with
                                      | .ok st'' => st''.peerKsPrefix = []
                                      | .error (_, st'') => st''.peerKsPrefix = []) ∧
                                    ShQOfRes outC outG outKs outKsLen ksSlot R_cur Q cipherBv isHrr
                                      (parseTls13ShExtsAux (endPos - nextPos) body nextPos endPos
                                        isHrr st')) ?_ ?_
                                · rintro _ ⟨⟩ m51 ⟨hdj51, st', hsm', hpost51, hkn51, hQ51⟩
                                  simp only [Blocks.get]; step_ops; rw [wpRoInd_jump]
                                  have hor2 : seen ||| 2 = BitVec.ofNat 32 st'.seenMask := by
                                    rw [hseenEq, hsm',
                                      show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl]
                                    exact bv32_or_ofNat (by omega) (by decide)
                                  have hbit2 : (st'.seenMask &&& 2) ≠ 0 := by
                                    rw [hsm', nat_and2_ne_zero_iff, Nat.testBit_or,
                                      show Nat.testBit 2 1 = true by decide]; simp
                                  exact hj1'' (seen ||| 2, ()) m51 ⟨hdj51, st',
                                    (by rw [hsm']
                                        exact Nat.or_lt_two_pow (n := 3) hseen8 (by decide)),
                                    hor2, fun _ => hbit2, hkn51, hpost51, hQ51⟩
                                · intro j51 hj51; step_ops; rw [wpRoInd_jnz]
                                  cases isHrr with
                                  | true =>
                                    simp only [↓reduceIte] at hQcur hksNone ⊢
                                    refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩
                                    exact sh_raw_ext51_hrr_wp hU16 hbodyMax hp4To helLe hendPosEq
                                      hmcDisj hmcPost hbr_mc hksNone hQcur
                                      (fun m2 st' hdj2 hsm' hp2 hkn2 hQ2 =>
                                        hj51 () m2 ⟨hdj2, st', hsm', hp2,
                                          by rw [← hfuelEq]; exact hkn2,
                                          by rw [← hfuelEq]; exact hQ2⟩)
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hQcur hksNone ⊢
                                    refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
                                    exact sh_raw_ext51_sh_wp hU16 hCopy hbodyMax hp4To helLe
                                      hendPosEq hs2Zero hksInvar
                                      (by cases ksSlot with
                                          | none => trivial | some _ => exact hksSlot)
                                      hfb_cur hmcDisj hmcPost hbr_mc hksNone hQcur
                                      (fun m51 st' hdj51 hsm' hp51 hkn51 hQ51 =>
                                        hj51 () m51 ⟨hdj51, st', hsm', hp51,
                                          by rw [← hfuelEq]; exact hkn51,
                                          by rw [← hfuelEq]; exact hQ51⟩)
                            · rw [ite_eq_right h51] at hQcur hksNone
                              have hetNe51 : etBv ≠ 51#16 := fun h => h51 (by
                                simp only [beq_iff_eq, ← hetNat, h]; rfl)
                              refine ⟨fun ht => (by
                                exfalso; apply hetNe51; dsimp only [etBv]
                                have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                              step_ops; rw [wpRoInd_jnz]
                              by_cases h44 : (hsReadU16Nat body pos.toNat == 44) = true
                              · rw [ite_eq_left h44] at hQcur hksNone
                                have het44 : etBv = 44#16 :=
                                  BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h44)
                                refine ⟨fun _ => ?_, fun hf => (by
                                  exfalso; dsimp only [etBv] at het44; rw [het44] at hf
                                  exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                                exact sh_raw_ext44_wp hU16 hbodyMax hp4To helLe hendPosEq hseen8
                                  hseenEq hksInvar hmcPost hbr_mc hksNone hQcur
                                  (fun seen' hs8' hsEq' hinv' hkn' hQ' =>
                                    hj1'' (seen', ()) mc ⟨hmcDisj,
                                      { st with seenMask := st.seenMask ||| 4 }, hs8', hsEq', hinv',
                                      by rw [← hfuelEq]; exact hkn', hmcPost,
                                      by rw [← hfuelEq]; exact hQ'⟩)
                              · rw [ite_eq_right h44] at hQcur
                                have hetNe44 : etBv ≠ 44#16 := fun h => h44 (by
                                  simp only [beq_iff_eq, ← hetNat, h]; rfl)
                                refine ⟨fun ht => (by
                                  exfalso; apply hetNe44; dsimp only [etBv]
                                  have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                                step_ops; rw [wpRoInd_ret]; exact hQcur mc hmcPost
                      · have hpEq : pos.toNat = endPos := by omega
                        have hultF : BitVec.ult pos bodyLen = false := by
                          rw [BitVec.ult, ← hbl, ← hendPosEq]; exact decide_eq_false (by omega)
                        rw [hpEq, Nat.sub_self] at hQcur; unfold parseTls13ShExtsAux at hQcur
                        rw [ite_eq_right (by omega : ¬ (endPos < endPos))] at hQcur
                        refine ⟨fun ht => (by rw [hultF] at ht; cases ht), fun _ => ?_⟩
                        exact sh_raw_loop_exit_wp hseen8 hseenEq hmcPost hQcur

/-- `bssl_parse_tls13_sh_raw` parses TLS 1.3 `ServerHello` and `HelloRetryRequest` bodies across
arbitrary extension ordering (`43`, `51`, HRR `44` cookie), X25519/P-256 key shares, and exact
alert codes with exact partial-output state. -/
public theorem bssl_parse_tls13_sh_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hSv : Γ.Has "sh_check_sv_ext" (shCheckSvExtSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslParseTls13ShRawSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_parse_tls13_sh_raw_body xs m Q X := by
  rintro ⟨bodyPtr, bodyLen, outC, outG, outKs, outKsLen, ⟨⟩⟩ m Q X
    ⟨body, R, hbl, hdisj, hhrr, hm, hfb, hrest⟩
  cases hparse : parseTls13ShRawPure body with
  | ok res =>
    rw [hparse] at hrest; dsimp only at hrest
    by_cases huse : outKs ≠ 0#64 ∧ res.peerKsPrefix ≠ []
    · rw [ite_eq_left huse] at hrest
      rcases hrest with ⟨oldKs, R1, holdL, hm1, hfb1, hQ1⟩
      exact bssl_parse_tls13_sh_raw_core ro Γ Ψ hU16 hSv hEq hCopy
        bodyPtr bodyLen outC outG outKs outKsLen m Q X body (some oldKs) R1
        hbl hdisj hhrr ⟨huse.1, holdL⟩ (by dsimp only [ShKsMem]; simp only [List.nil_append,
          List.length_nil, List.drop_zero]; fperm hm1) hfb1
        (by rw [hparse]; exact fun m' hm' => hQ1 m' (by dsimp only [ShKsMem] at hm'; fperm hm'))
    · rw [ite_eq_right huse] at hrest
      have hdisjOr : outKs = 0#64 ∨ res.peerKsPrefix = [] := by
        by_cases h0 : outKs = 0#64
        · exact Or.inl h0
        · exact Or.inr (Classical.byContradiction fun hne => huse ⟨h0, hne⟩)
      exact bssl_parse_tls13_sh_raw_core ro Γ Ψ hU16 hSv hEq hCopy
        bodyPtr bodyLen outC outG outKs outKsLen m Q X body none R
        hbl hdisj hhrr (by rw [hparse]; exact hdisjOr) hm hfb (by rw [hparse]; exact hrest)
  | error e =>
    rcases e with ⟨al, st⟩
    rw [hparse] at hrest; dsimp only at hrest
    by_cases huse : outKs ≠ 0#64 ∧ st.peerKsPrefix ≠ []
    · rw [ite_eq_left huse] at hrest
      rcases hrest with ⟨oldKs, R1, holdL, hm1, hfb1, hQ1⟩
      exact bssl_parse_tls13_sh_raw_core ro Γ Ψ hU16 hSv hEq hCopy
        bodyPtr bodyLen outC outG outKs outKsLen m Q X body (some oldKs) R1
        hbl hdisj hhrr ⟨huse.1, holdL⟩ (by dsimp only [ShKsMem]; simp only [List.nil_append,
          List.length_nil, List.drop_zero]; fperm hm1) hfb1
        (by rw [hparse]; exact fun m' hm' => hQ1 m' (by dsimp only [ShKsMem] at hm'; fperm hm'))
    · rw [ite_eq_right huse] at hrest
      have hdisjOr : outKs = 0#64 ∨ st.peerKsPrefix = [] := by
        by_cases h0 : outKs = 0#64
        · exact Or.inl h0
        · exact Or.inr (Classical.byContradiction fun hne => huse ⟨h0, hne⟩)
      exact bssl_parse_tls13_sh_raw_core ro Γ Ψ hU16 hSv hEq hCopy
        bodyPtr bodyLen outC outG outKs outKsLen m Q X body none R
        hbl hdisj hhrr (by rw [hparse]; exact hdisjOr) hm hfb (by rw [hparse]; exact hrest)

#assert_std3 bssl_parse_tls13_sh_raw_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
