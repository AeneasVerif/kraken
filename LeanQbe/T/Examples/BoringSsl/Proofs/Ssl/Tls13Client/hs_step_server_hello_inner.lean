/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Frame
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.ServerHelloHelpers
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
# WP Soundness Proof for `hs_step_server_hello_inner`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem shCheckSvExtAux_alert_pos :
    ∀ fuel body p ep sv sVal al,
      shCheckSvExtAux fuel body p ep sv sVal = .error al → 0 < al.toNat
  | 0, _, _, _, _, _, _, h => by
    unfold shCheckSvExtAux at h
    split at h
    · cases h; decide
    · split at h <;> cases h; decide
  | f + 1, body, p, ep, sv, sVal, al, h => by
    unfold shCheckSvExtAux at h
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
              · exact shCheckSvExtAux_alert_pos f _ _ _ _ _ _ h
          · exact shCheckSvExtAux_alert_pos f _ _ _ _ _ _ h

private theorem parseTls13ShExtsAux_alert_pos :
    ∀ fuel body p ep isHrr st al st',
      parseTls13ShExtsAux fuel body p ep isHrr st = .error (al, st') → 0 < al.toNat
  | 0, _, _, _, _, _, _, _, h => by
    unfold parseTls13ShExtsAux at h; split at h <;> cases h; decide
  | f + 1, body, p, ep, isHrr, st, al, st', h => by
    unfold parseTls13ShExtsAux at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · exact parseTls13ShExtsAux_alert_pos f _ _ _ _ _ _ _ h
      · split at h
        · split at h
          · cases h; decide
          · split at h
            · split at h
              · cases h; decide
              · exact parseTls13ShExtsAux_alert_pos f _ _ _ _ _ _ _ h
            · split at h
              · cases h; decide
              · split at h
                · cases h; decide
                · split at h
                  · cases h; decide
                  · exact parseTls13ShExtsAux_alert_pos f _ _ _ _ _ _ _ h
        · split at h
          · split at h
            · cases h; decide
            · split at h
              · cases h; decide
              · split at h
                · cases h; decide
                · split at h
                  · cases h; decide
                  · exact parseTls13ShExtsAux_alert_pos f _ _ _ _ _ _ _ h
          · cases h; decide

private theorem parseTls13ShRawPure_alert_pos {body : List UInt8} {al : UInt8}
    {st : ParsedShRawState} (h : parseTls13ShRawPure body = .error (al, st)) : 0 < al.toNat := by
  dsimp only [parseTls13ShRawPure] at h
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at h; cases h; decide
  · rw [ite_eq_right h38] at h
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid] at h; cases h; decide
    · rw [ite_eq_right hsid] at h
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0] at h; cases h; decide
      · rw [ite_eq_right hp0] at h
        by_cases hp1 : (35 + (body.getD 34 0).toNat + 3 == body.length) = true
        · rw [ite_eq_left hp1] at h; cases h; decide
        · rw [ite_eq_right hp1] at h
          by_cases hp12 : 35 + (body.getD 34 0).toNat + 3 + 2 > body.length
          · rw [ite_eq_left hp12] at h; cases h; decide
          · rw [ite_eq_right hp12] at h
            by_cases hel : (35 + (body.getD 34 0).toNat + 3 + 2 +
                hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) != body.length) = true
            · rw [ite_eq_left hel] at h; cases h; decide
            · rw [ite_eq_right hel] at h
              by_cases he0 : (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) == 0) = true
              · rw [ite_eq_left he0] at h; cases h; decide
              · rw [ite_eq_right he0] at h
                cases hsv : shCheckSvExtPure body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) with
                | error al0 =>
                  rw [hsv] at h; cases h
                  exact shCheckSvExtAux_alert_pos _ _ _ _ _ _ _ hsv
                | ok u =>
                  cases u; rw [hsv] at h; dsimp only at h
                  by_cases hlc : (hsReadU16Nat body 0 != 0x0303 ||
                      body.getD (35 + (body.getD 34 0).toNat + 2) 0 != 0) = true
                  · rw [ite_eq_left hlc] at h; cases h; decide
                  · rw [ite_eq_right hlc] at h
                    cases he : parseTls13ShExtsAux
                        (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) body
                        (35 + (body.getD 34 0).toNat + 3 + 2)
                        (35 + (body.getD 34 0).toNat + 3 + 2 +
                          hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3))
                        ((body.drop 2).take 32 == kHelloRetryRequest) {} with
                    | error e =>
                      rw [he] at h; cases h
                      exact parseTls13ShExtsAux_alert_pos _ _ _ _ _ _ _ _ he
                    | ok st0 =>
                      rw [he] at h; dsimp only at h
                      split at h <;> split at h <;> cases h <;> decide

private theorem parseTls13ShRaw_sid_bounds {body : List UInt8} {res : ParsedShRaw}
    (h : parseTls13ShRawPure body = .ok res) :
    (body.getD 34 0).toNat ≤ 32 ∧ 35 + (body.getD 34 0).toNat + 3 ≤ body.length := by
  dsimp only [parseTls13ShRawPure] at h
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at h; cases h
  · rw [ite_eq_right h38] at h
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid] at h; cases h
    · rw [ite_eq_right hsid] at h
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0] at h; cases h
      · exact ⟨by omega, by omega⟩

private theorem parseTls13ShRaw_peerKs_le32 :
    ∀ fuel body pos endPos isHrr st,
      st.peerKsPrefix.length ≤ 32 →
      match parseTls13ShExtsAux fuel body pos endPos isHrr st with
      | .ok st' => st'.peerKsPrefix.length ≤ 32
      | .error (_, st') => st'.peerKsPrefix.length ≤ 32
  | 0, _, pos, endPos, _, st, hle => by
    unfold parseTls13ShExtsAux; by_cases hlt : pos < endPos <;> simp [hlt, hle]
  | fuel + 1, body, pos, endPos, isHrr, st, hle => by
    unfold parseTls13ShExtsAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge]; exact hle
    · rw [ite_eq_right hge]
      by_cases h43 : (hsReadU16Nat body pos == 43) = true
      · rw [ite_eq_left h43]; exact parseTls13ShRaw_peerKs_le32 fuel body _ endPos isHrr _ hle
      · rw [ite_eq_right h43]
        by_cases h51 : (hsReadU16Nat body pos == 51) = true
        · rw [ite_eq_left h51]
          by_cases hs2 : ((st.seenMask &&& 2) != 0) = true
          · rw [ite_eq_left hs2]; exact hle
          · rw [ite_eq_right hs2]
            cases isHrr with
            | true =>
              simp only [↓reduceIte]
              by_cases hel2 : (hsReadU16Nat body (pos + 2) != 2) = true
              · rw [ite_eq_left hel2]; exact hle
              · rw [ite_eq_right hel2]
                exact parseTls13ShRaw_peerKs_le32 fuel body _ endPos true _ hle
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hel4 : hsReadU16Nat body (pos + 2) < 4
              · rw [ite_eq_left hel4]; exact hle
              · rw [ite_eq_right hel4]
                by_cases h4k : (4 + hsReadU16Nat body (pos + 4 + 2) !=
                    hsReadU16Nat body (pos + 2)) = true
                · rw [ite_eq_left h4k]; exact hle
                · rw [ite_eq_right h4k]
                  by_cases hk0 : (hsReadU16Nat body (pos + 4 + 2) == 0) = true
                  · rw [ite_eq_left hk0]; exact hle
                  · rw [ite_eq_right hk0]
                    refine parseTls13ShRaw_peerKs_le32 fuel body _ endPos false _ ?_
                    by_cases hk32 : hsReadU16Nat body (pos + 4 + 2) ≤ 32
                    · rw [ite_eq_left hk32]
                      exact Nat.le_trans (List.length_take_le _ _) hk32
                    · rw [ite_eq_right hk32]; exact hle
        · rw [ite_eq_right h51]
          by_cases h44 : (hsReadU16Nat body pos == 44) = true
          · rw [ite_eq_left h44]
            cases isHrr with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact hle
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hs4 : ((st.seenMask &&& 4) != 0) = true
              · rw [ite_eq_left hs4]; exact hle
              · rw [ite_eq_right hs4]
                by_cases hel3 : hsReadU16Nat body (pos + 2) < 3
                · rw [ite_eq_left hel3]; exact hle
                · rw [ite_eq_right hel3]
                  by_cases hck : (2 + hsReadU16Nat body (pos + 4) != hsReadU16Nat body (pos + 2) ||
                      hsReadU16Nat body (pos + 4) == 0) = true
                  · rw [ite_eq_left hck]; exact hle
                  · rw [ite_eq_right hck]
                    exact parseTls13ShRaw_peerKs_le32 fuel body _ endPos true _ hle
          · rw [ite_eq_right h44]; exact hle

private theorem parseTls13ShRawPure_peerKs_le32 (body : List UInt8) :
    match parseTls13ShRawPure body with
    | .ok res => res.peerKsPrefix.length ≤ 32
    | .error (_, st) => st.peerKsPrefix.length ≤ 32 := by
  dsimp only [parseTls13ShRawPure]
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38]; exact Nat.zero_le 32
  · rw [ite_eq_right h38]
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid]; exact Nat.zero_le 32
    · rw [ite_eq_right hsid]
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0]; exact Nat.zero_le 32
      · rw [ite_eq_right hp0]
        by_cases hp1 : (35 + (body.getD 34 0).toNat + 3 == body.length) = true
        · rw [ite_eq_left hp1]; exact Nat.zero_le 32
        · rw [ite_eq_right hp1]
          by_cases hp12 : 35 + (body.getD 34 0).toNat + 3 + 2 > body.length
          · rw [ite_eq_left hp12]; exact Nat.zero_le 32
          · rw [ite_eq_right hp12]
            by_cases hel : (35 + (body.getD 34 0).toNat + 3 + 2 +
                hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) != body.length) = true
            · rw [ite_eq_left hel]; exact Nat.zero_le 32
            · rw [ite_eq_right hel]
              by_cases he0 : (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) == 0) = true
              · rw [ite_eq_left he0]; exact Nat.zero_le 32
              · rw [ite_eq_right he0]
                cases hsv : shCheckSvExtPure body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) with
                | error _ => exact Nat.zero_le 32
                | ok u =>
                  cases u; dsimp only
                  by_cases hlc : (hsReadU16Nat body 0 != 0x0303 ||
                      body.getD (35 + (body.getD 34 0).toNat + 2) 0 != 0) = true
                  · rw [ite_eq_left hlc]; exact Nat.zero_le 32
                  · rw [ite_eq_right hlc]
                    have h := parseTls13ShRaw_peerKs_le32
                      (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) body
                      (35 + (body.getD 34 0).toNat + 3 + 2)
                      (35 + (body.getD 34 0).toNat + 3 + 2 +
                        hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3))
                      ((body.drop 2).take 32 == kHelloRetryRequest) {} (Nat.zero_le 32)
                    cases he : parseTls13ShExtsAux _ _ _ _ _ _ with
                    | error e => rw [he] at h; exact h
                    | ok st =>
                      rw [he] at h; dsimp only at h ⊢
                      by_cases hhrr : ((body.drop 2).take 32 == kHelloRetryRequest) = true
                      · rw [ite_eq_left hhrr]
                        by_cases h6 : ((st.seenMask &&& 6) == 0) = true
                        · rw [ite_eq_left h6]; exact h
                        · rw [ite_eq_right h6]; exact h
                      · rw [ite_eq_right hhrr]
                        by_cases h2 : ((st.seenMask &&& 2) == 0) = true
                        · rw [ite_eq_left h2]; exact h
                        · rw [ite_eq_right h2]; exact h

private theorem parseTls13ShExtsAux_ksLen_lt :
    ∀ fuel b p ep ih st,
      st.ksLen < 65536 →
      match parseTls13ShExtsAux fuel b p ep ih st with
      | .ok st' => st'.ksLen < 65536
      | .error _ => True
  | 0, _, p, ep, _, st, hlt => by
    unfold parseTls13ShExtsAux; by_cases h : p < ep <;> simp [h, hlt]
  | f + 1, b, p, ep, ih, st, hlt => by
    unfold parseTls13ShExtsAux
    by_cases hge : p ≥ ep
    · rw [ite_eq_left hge]; exact hlt
    · rw [ite_eq_right hge]
      by_cases h43 : (hsReadU16Nat b p == 43) = true
      · rw [ite_eq_left h43]; exact parseTls13ShExtsAux_ksLen_lt f _ _ _ _ _ hlt
      · rw [ite_eq_right h43]
        by_cases h51 : (hsReadU16Nat b p == 51) = true
        · rw [ite_eq_left h51]
          by_cases hs2 : ((st.seenMask &&& 2) != 0) = true
          · rw [ite_eq_left hs2]; trivial
          · rw [ite_eq_right hs2]
            cases ih with
            | true =>
              simp only [↓reduceIte]
              by_cases hel2 : (hsReadU16Nat b (p + 2) != 2) = true
              · rw [ite_eq_left hel2]; trivial
              · rw [ite_eq_right hel2]
                exact parseTls13ShExtsAux_ksLen_lt f _ _ _ true _ (by decide : 0 < 65536)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hel4 : hsReadU16Nat b (p + 2) < 4
              · rw [ite_eq_left hel4]; trivial
              · rw [ite_eq_right hel4]
                by_cases h4k : (4 + hsReadU16Nat b (p + 4 + 2) != hsReadU16Nat b (p + 2)) = true
                · rw [ite_eq_left h4k]; trivial
                · rw [ite_eq_right h4k]
                  by_cases hk0 : (hsReadU16Nat b (p + 4 + 2) == 0) = true
                  · rw [ite_eq_left hk0]; trivial
                  · rw [ite_eq_right hk0]
                    exact parseTls13ShExtsAux_ksLen_lt f _ _ _ false _
                      (by rw [← hsReadU16At_toNat]; exact BitVec.isLt _)
        · rw [ite_eq_right h51]
          by_cases h44 : (hsReadU16Nat b p == 44) = true
          · rw [ite_eq_left h44]
            cases ih with
            | false => simp only [Bool.not_false, ↓reduceIte]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hs4 : ((st.seenMask &&& 4) != 0) = true
              · rw [ite_eq_left hs4]; trivial
              · rw [ite_eq_right hs4]
                by_cases hel3 : hsReadU16Nat b (p + 2) < 3
                · rw [ite_eq_left hel3]; trivial
                · rw [ite_eq_right hel3]
                  by_cases hck : (2 + hsReadU16Nat b (p + 4) != hsReadU16Nat b (p + 2) ||
                      hsReadU16Nat b (p + 4) == 0) = true
                  · rw [ite_eq_left hck]; trivial
                  · rw [ite_eq_right hck]
                    exact parseTls13ShExtsAux_ksLen_lt f _ _ _ true _ hlt
          · rw [ite_eq_right h44]; trivial

private theorem parseTls13ShRawPure_ksLen_lt {body : List UInt8} {res : ParsedShRaw}
    (h : parseTls13ShRawPure body = .ok res) : res.ksLen < 65536 := by
  dsimp only [parseTls13ShRawPure] at h
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at h; cases h
  · rw [ite_eq_right h38] at h
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid] at h; cases h
    · rw [ite_eq_right hsid] at h
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0] at h; cases h
      · rw [ite_eq_right hp0] at h
        by_cases hp1 : (35 + (body.getD 34 0).toNat + 3 == body.length) = true
        · rw [ite_eq_left hp1] at h; cases h
        · rw [ite_eq_right hp1] at h
          by_cases hp12 : 35 + (body.getD 34 0).toNat + 3 + 2 > body.length
          · rw [ite_eq_left hp12] at h; cases h
          · rw [ite_eq_right hp12] at h
            by_cases hel : (35 + (body.getD 34 0).toNat + 3 + 2 +
                hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) != body.length) = true
            · rw [ite_eq_left hel] at h; cases h
            · rw [ite_eq_right hel] at h
              by_cases he0 : (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) == 0) = true
              · rw [ite_eq_left he0] at h; cases h
              · rw [ite_eq_right he0] at h
                cases hsv : shCheckSvExtPure body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) with
                | error _ => rw [hsv] at h; cases h
                | ok u =>
                  cases u; rw [hsv] at h; dsimp only at h
                  by_cases hlc : (hsReadU16Nat body 0 != 0x0303 ||
                      body.getD (35 + (body.getD 34 0).toNat + 2) 0 != 0) = true
                  · rw [ite_eq_left hlc] at h; cases h
                  · rw [ite_eq_right hlc] at h
                    have h0 := parseTls13ShExtsAux_ksLen_lt
                      (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) body
                      (35 + (body.getD 34 0).toNat + 3 + 2)
                      (35 + (body.getD 34 0).toNat + 3 + 2 +
                        hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3))
                      ((body.drop 2).take 32 == kHelloRetryRequest) {} (by decide)
                    cases he : parseTls13ShExtsAux _ _ _ _ _ _ with
                    | error _ => rw [he] at h; cases h
                    | ok st0 =>
                      rw [he] at h0 h; dsimp only at h0 h
                      split at h <;> split at h <;> cases h <;> exact h0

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

private theorem parseTls13ShRawPure_wellFramed {body : List UInt8} {res : ParsedShRaw}
    (h : parseTls13ShRawPure body = .ok res) : shExtsWellFramed body = true := by
  dsimp only [parseTls13ShRawPure] at h
  unfold shExtsWellFramed
  by_cases h38 : body.length < 38
  · rw [ite_eq_left h38] at h; cases h
  · rw [ite_eq_right h38] at h ⊢
    by_cases hsid : (body.getD 34 0).toNat > 32
    · rw [ite_eq_left hsid] at h; cases h
    · rw [ite_eq_right hsid] at h
      by_cases hp0 : 35 + (body.getD 34 0).toNat + 3 > body.length
      · rw [ite_eq_left hp0] at h; cases h
      · rw [ite_eq_right hp0] at h
        by_cases hp1 : (35 + (body.getD 34 0).toNat + 3 == body.length) = true
        · rw [ite_eq_left hp1] at h; cases h
        · rw [ite_eq_right hp1] at h
          by_cases hp12 : 35 + (body.getD 34 0).toNat + 3 + 2 > body.length
          · rw [ite_eq_left hp12] at h; cases h
          · rw [ite_eq_right hp12] at h ⊢
            by_cases hel : (35 + (body.getD 34 0).toNat + 3 + 2 +
                hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) != body.length) = true
            · rw [ite_eq_left hel] at h; cases h
            · rw [ite_eq_right hel] at h ⊢
              by_cases he0 : (hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3) == 0) = true
              · rw [ite_eq_left he0] at h; cases h
              · rw [ite_eq_right he0] at h
                cases hsv : shCheckSvExtPure body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) with
                | error _ => rw [hsv] at h; cases h
                | ok u =>
                  cases u
                  have hwf := shExtsWellFramedAux_of_shCheckSvExtAux
                    ((35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) -
                      (35 + (body.getD 34 0).toNat + 3 + 2))
                    body (35 + (body.getD 34 0).toNat + 3 + 2)
                    (35 + (body.getD 34 0).toNat + 3 + 2 +
                      hsReadU16Nat body (35 + (body.getD 34 0).toNat + 3)) false 0 hsv
                  rwa [Nat.add_sub_cancel_left] at hwf

private theorem sh_inner_parse_call_spec {ro : RoState}
    {hsPtr inPtr inLen pC pG pK : BitVec 64} {hs : SSL_HANDSHAKE} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {msg : List UInt8} {R R1 : Mem 64 → Prop} {m m_rem m_s : Mem 64}
    {X : XPost}
    (hv : HsPtrValid hsPtr) (hge42 : 42 ≤ msg.length) (hmsgMax : msg.length < 2 ^ 64)
    (hbodyL : (msg.drop 4).length = (inLen - 4#64).toNat)
    (hdisj_s : m_s.inter ro.mem = ∅) (hhrr : HrrRandomRo ro)
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m)
    (hfb : FrameBytesReadable ro m R inPtr msg)
    (hm_eq : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hRm : R1 m_rem)
    (hfb1 : FrameBytesReadable ro m R1 inPtr msg)
    (hm_s_reg : (region pC 2 ⋆ region pG 2 ⋆ region pK 8 ⋆ Eq m) m_s) :
    bsslParseTls13ShRawSpec ro (inPtr + 4#64, inLen - 4#64, pC, pG, hsPtr + 2200#64, pK, ()) m_s
      (fun r m_p =>
        match parseTls13ShRawPure (msg.drop 4) with
        | .error (al, st) =>
          let hs1 := if st.peerKsPrefix.isEmpty then hs
            else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey st.peerKsPrefix)
          r.1 = -BitVec.ofNat 32 al.toNat ∧
          (cell (t := i16) pC 0#16 ⋆ cell (t := i16) pG st.group ⋆
            cell64 pK (BitVec.ofNat 64 st.ksLen) ⋆ Eq (hs1.At hsPtr) ⋆ Eq m_rem) m_p
        | .ok res =>
          let hs1 := if res.peerKsPrefix.isEmpty then hs
            else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey res.peerKsPrefix)
          r.1 = 1#32 ∧
          (cell (t := i16) pC res.cipher ⋆ cell (t := i16) pG res.group ⋆
            cell64 pK (BitVec.ofNat 64 res.ksLen) ⋆ Eq (hs1.At hsPtr) ⋆ Eq m_rem) m_p) X := by
  have hpkPtrNe : hsPtr + 2200#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
  have hfb_m_body : FrameBytesReadable ro m_s (Eq m) (inPtr + 4#64) (msg.drop 4) := by
    rcases frameBytesReadable_to_bytesReadable hm hfb with ⟨R_m, hm_m⟩ | ⟨_, R_ro, hro⟩
    · refine Or.inl fun _ heq => ?_; subst heq
      have hsl := sep_slice_focus inPtr msg msg.length 4 (msg.length - 4) R_m m rfl
        (by omega) hmsgMax hm_m
      rw [List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)] at hsl
      exact ⟨_, hsl⟩
    · refine Or.inr ⟨hdisj_s, ?_⟩
      have hsl := sep_slice_focus inPtr msg msg.length 4 (msg.length - 4) R_ro ro.mem rfl
        (by omega) hmsgMax hro
      rw [List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)] at hsl
      exact ⟨_, hsl⟩
  have hm_s_pk : (region pC 2 ⋆ region pG 2 ⋆ region pK 8 ⋆
      Eq ((c0ArrToByteList hs.peer_pubkey).At (hsPtr + 2200#64)) ⋆
      hsFieldFrame hs hsPtr 2200 32 (Eq m_rem)) m_s := by
    have hf := hs_focus_field (off := 2200) (n := 32) (by decide)
      (SSL_HANDSHAKE.slice_peer_pubkey hs) hm_eq
    obtain ⟨a, _, hu, hd, ha, rfl⟩ := sep_iff.mp
      (by fperm hm_s_reg : ((region pC 2 ⋆ region pG 2 ⋆ region pK 8) ⋆ Eq m) m_s)
    have hcomb : ((region pC 2 ⋆ region pG 2 ⋆ region pK 8) ⋆
        (Eq ((c0ArrToByteList hs.peer_pubkey).At (hsPtr + 2200#64)) ⋆
          hsFieldFrame hs hsPtr 2200 32 (Eq m_rem))) m_s := sep_iff.mpr ⟨a, m, hu, hd, ha, hf⟩
    fperm hcomb
  have hfb_pk_body : FrameBytesReadable ro m_s (hsFieldFrame hs hsPtr 2200 32 (Eq m_rem))
      (inPtr + 4#64) (msg.drop 4) := by
    have hsl := frameBytesReadable_slice (off := 4) (n := msg.length - 4) (by omega) hmsgMax
      (frameBytesReadable_submap hRm hdisj_s hfb1)
    rw [List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)] at hsl
    unfold hsFieldFrame; exact frameBytesReadable_extend_sep hsl
  have hksLe32 := parseTls13ShRawPure_peerKs_le32 (msg.drop 4)
  dsimp only [bsslParseTls13ShRawSpec]
  refine ⟨msg.drop 4, Eq m, hbodyL, hdisj_s, hhrr, hm_s_reg, hfb_m_body, ?_⟩
  cases hparse : parseTls13ShRawPure (msg.drop 4) with
  | error e =>
    rcases e with ⟨al, st⟩
    rw [hparse] at hksLe32; dsimp only at hksLe32 ⊢
    cases hp : st.peerKsPrefix with
    | cons b bs =>
      rw [ite_eq_left ⟨hpkPtrNe, by simp⟩]
      refine ⟨c0ArrToByteList hs.peer_pubkey, hsFieldFrame hs hsPtr 2200 32 (Eq m_rem),
        c0ArrToByteList_length _, hm_s_pk, hfb_pk_body, fun m_p hm_p => ?_⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, sh_inner_repack_pk (b :: bs) 0#16 st.group (BitVec.ofNat 64 st.ksLen)
        (by rw [← hp]; exact hksLe32) hm_p⟩
    | nil =>
      rw [ite_eq_right (fun h => h.2 rfl)]
      intro m_p hm_p; simp only [List.isEmpty_nil, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      obtain ⟨a, _, hu, hd, ha, rfl⟩ := sep_iff.mp
        (by fperm hm_p : ((cell (t := i16) pC 0#16 ⋆ cell (t := i16) pG st.group ⋆
          cell64 pK (BitVec.ofNat 64 st.ksLen)) ⋆ Eq m) m_p)
      have hcomb : ((cell (t := i16) pC 0#16 ⋆ cell (t := i16) pG st.group ⋆
          cell64 pK (BitVec.ofNat 64 st.ksLen)) ⋆ (Eq (hs.At hsPtr) ⋆ Eq m_rem)) m_p :=
        sep_iff.mpr ⟨a, m, hu, hd, ha, hm_eq⟩
      fperm hcomb
  | ok res =>
    rw [hparse] at hksLe32; dsimp only at hksLe32 ⊢
    cases hp : res.peerKsPrefix with
    | cons b bs =>
      rw [ite_eq_left ⟨hpkPtrNe, by simp⟩]
      refine ⟨c0ArrToByteList hs.peer_pubkey, hsFieldFrame hs hsPtr 2200 32 (Eq m_rem),
        c0ArrToByteList_length _, hm_s_pk, hfb_pk_body, fun m_p hm_p => ?_⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, sh_inner_repack_pk (b :: bs) res.cipher res.group
        (BitVec.ofNat 64 res.ksLen) (by rw [← hp]; exact hksLe32) hm_p⟩
    | nil =>
      rw [ite_eq_right (fun h => h.2 rfl)]
      intro m_p hm_p; simp only [List.isEmpty_nil, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      obtain ⟨a, _, hu, hd, ha, rfl⟩ := sep_iff.mp
        (by fperm hm_p : ((cell (t := i16) pC res.cipher ⋆ cell (t := i16) pG res.group ⋆
          cell64 pK (BitVec.ofNat 64 res.ksLen)) ⋆ Eq m) m_p)
      have hcomb : ((cell (t := i16) pC res.cipher ⋆ cell (t := i16) pG res.group ⋆
          cell64 pK (BitVec.ofNat 64 res.ksLen)) ⋆ (Eq (hs.At hsPtr) ⋆ Eq m_rem)) m_p :=
        sep_iff.mpr ⟨a, m, hu, hd, ha, hm_eq⟩
      fperm hcomb

private theorem sh_inner_neg_al_slt0 {al : UInt8} (halPos : 0 < al.toNat) :
    BitVec.slt (-BitVec.ofNat 32 al.toNat) 0 = true := by
  have halLt : al.toNat < 256 := al.toBitVec.isLt
  rw [BitVec.slt, show (0 : BitVec 32).toInt = 0 from rfl]
  have hbvTo : (BitVec.ofNat 32 al.toNat).toNat = al.toNat :=
    BitVec.toNat_ofNat _ _ ▸ Nat.mod_eq_of_lt (by omega)
  have hbvInt : (BitVec.ofNat 32 al.toNat).toInt = (al.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hbvTo, ite_eq_left (by omega)]
  have hneMin : BitVec.ofNat 32 al.toNat ≠ BitVec.intMin 32 := fun h => by
    have := congrArg BitVec.toNat h; rw [hbvTo] at this; simp [BitVec.intMin] at this; omega
  rw [BitVec.toInt_neg_of_ne_intMin hneMin, hbvInt]; exact decide_eq_true (by omega)

/-- `hs_step_server_hello_inner(hs, in, in_len)` covers ALL 3 ciphers, X25519 & P-256, HRR
(including post-HRR `PROTOCOL_VERSION → ILLEGAL_PARAMETER` and HRR cipher-suite lock), session-ID
echo, and key installation via `hs_sh_handle_hrr_inner` / `hs_sh_install_keys_inner`. -/
public theorem hs_step_server_hello_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParse : Γ.Has "bssl_parse_tls13_sh_raw" (bsslParseTls13ShRawSpec ro))
    (hSup : Γ.Has "is_supported_tls13_cipher" isSupportedTls13CipherSpec)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHrr : Γ.Has "hs_sh_handle_hrr_inner" (hsShHandleHrrInnerSpec ro))
    (hP256Ks : Γ.Has "hs_extract_sh_p256_ks" (hsExtractShP256KsSpec ro))
    (hTrInit : Γ.Has "bssl_transcript_init_hash" (bsslTranscriptInitHashSpec ro))
    (hInst : Γ.Has "hs_sh_install_keys_inner" (hsShInstallKeysInnerSpec ro)) :
    ∀ xs m Q X, hsStepServerHelloInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_server_hello_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X hspec
  dsimp only [hsStepServerHelloInnerSpec] at hspec
  unfold Func.wpRoInd hs_step_server_hello_inner_body
  by_cases h42 : inLen.toNat < 42
  · rw [ite_eq_left h42] at hspec
    sym => fsteps_nogrp; all_goals tactic =>
      first | (change Q (-50#32, ()) m; exact hspec) | (exfalso; bv_omega)
  · rw [ite_eq_right h42] at hspec
    rcases hspec with ⟨hs, bt, cid?, msg, R, hv, hdisj, hhrr, hml, hm, hfb, hrest⟩
    have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
    have hge42 : 42 ≤ msg.length := by omega
    obtain ⟨_, R1, hm_hs, hrepack, hfb1⟩ := hsWithTranscriptMem_to_hs hm
    obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm_hs
    step_ops; rw [wpRoInd_jnz]
    have hult42F : BitVec.ult inLen 42 = false := by
      rw [BitVec.ult, show (42 : BitVec 64).toNat = 42 from rfl]; exact decide_eq_false h42
    refine ⟨fun ht => (by rw [hult42F] at ht; cases ht), fun _ => ?_⟩
    refine ⟨⟨by decide, by decide, by decide⟩,
      fun pC bsC _ hbsCL hCRo ma1 hma1 done1 hdone1 => ?_⟩
    have hdisj1 : ma1.inter ro.mem = ∅ :=
      sep_inter_ro_empty hdisj hCRo (by simpa [bytes] using hma1)
    obtain ⟨hstC, hm_c⟩ := store_cell (t := i16) 0#16 (by decide)
      (sep_mono (fun _ h => by
        rw [cell_i16_eq_bytes]; dsimp only [bytes]; rw [toBytes_ofInt_ofBytes 16 2 rfl hbsCL]
        exact h) (by dsimp only [bytes] at hma1; fperm hma1) :
        (cell (t := i16) pC (BitVec.ofInt 16 (Int.ofBytes bsC)) ⋆ Eq m) ma1)
    step_ops; rw [show BitVec.setWidth 16 (0 : BitVec 32) = 0#16 by decide, wpRoInd_store]
    refine ⟨hstC, ?_⟩
    let m_c := storeMem ma1 i16 pC 0#16; change wpRoInd ro Γ Ψ _ _ _ m_c
    have hdisj_c : m_c.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj1 0#16 hstC
    refine ⟨⟨by decide, by decide, by decide⟩,
      fun pG bsG _ hbsGL hGRo ma2 hma2 done2 hdone2 => ?_⟩
    have hdisj2 : ma2.inter ro.mem = ∅ :=
      sep_inter_ro_empty hdisj_c hGRo (by simpa [bytes] using hma2)
    obtain ⟨hstG, hm_g⟩ := store_cell (t := i16) 0#16 (by decide)
      (sep_mono (fun _ h => by
        rw [cell_i16_eq_bytes]; dsimp only [bytes]; rw [toBytes_ofInt_ofBytes 16 2 rfl hbsGL]
        exact h) (by dsimp only [bytes] at hma2; fperm hma2) :
        (cell (t := i16) pG (BitVec.ofInt 16 (Int.ofBytes bsG)) ⋆ Eq m_c) ma2)
    step_ops; rw [show BitVec.setWidth 16 (0 : BitVec 32) = 0#16 by decide, wpRoInd_store]
    refine ⟨hstG, ?_⟩
    let m_g := storeMem ma2 i16 pG 0#16; change wpRoInd ro Γ Ψ _ _ _ m_g
    have hdisj_g : m_g.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj2 0#16 hstG
    refine ⟨⟨by decide, by decide, by decide⟩,
      fun pK bsK _ hbsKL hKRo ma3 hma3 done3 hdone3 => ?_⟩
    have hdisj3 : ma3.inter ro.mem = ∅ :=
      sep_inter_ro_empty hdisj_g hKRo (by simpa [bytes] using hma3)
    obtain ⟨hstK, hm_k⟩ := store_cell (t := i64) 0#64 (by decide)
      (sep_mono (fun _ h => by
        rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbsKL]; exact h)
        (by dsimp only [bytes] at hma3; fperm hma3) :
        (cell (t := i64) pK (BitVec.ofInt 64 (Int.ofBytes bsK)) ⋆ Eq m_g) ma3)
    rw [wpRoInd_store]; refine ⟨hstK, ?_⟩
    let m_s := storeMem ma3 i64 pK 0#64; change wpRoInd ro Γ Ψ _ _ _ m_s
    have hdisj_s : m_s.inter ro.mem = ∅ := FC.Head.storeMem_roDisj_of hdisj3 0#64 hstK
    let S_stk : Mem 64 → Prop := region pC 2 ⋆ region pG 2 ⋆ region pK 8
    have hS_ro := sh_inner_S_ro hbsCL hCRo hbsGL hGRo hbsKL hKRo
    have hpop3 : ∀ (r : Tup Val [i32]) (m_out : Mem 64),
        (∃ m', (Eq m' ⋆ S_stk) m_out ∧ Q r m') → done3 r m_out := by
      rintro r m_out ⟨m', hm', hQr⟩
      obtain ⟨mf3, hmf3, hr3⟩ := pop_stack_1
        (by unfold S_stk at hm'; fperm hm' : (region pK 8 ⋆ (region pG 2 ⋆ (region pC 2 ⋆ Eq m')))
          m_out)
      refine hdone3 r m_out ⟨mf3, hmf3, by
        rw [wpRoInd_jump]; obtain ⟨mf2, hmf2, hr2⟩ := pop_stack_1 hr3
        refine hdone2 r mf3 ⟨mf2, hmf2, by
          rw [wpRoInd_jump]; obtain ⟨mf1, hmf1, rfl⟩ := pop_stack_1 hr2
          exact hdone1 r mf2 ⟨m', hmf1, by rw [wpRoInd_ret]; exact hQr⟩⟩⟩
    have hm_s_reg : (region pC 2 ⋆ region pG 2 ⋆ region pK 8 ⋆ Eq m) m_s := by
      rw [cell_i64_eq] at hm_k
      obtain ⟨a3, _, hu3, hd3, ha3, rfl⟩ := sep_iff.mp hm_k
      obtain ⟨a2, _, hu2, hd2, ha2, rfl⟩ := sep_iff.mp hm_g
      obtain ⟨a1, _, hu1, hd1, ha1, rfl⟩ := sep_iff.mp hm_c
      have hcomb : (cell64 pK 0#64 ⋆ (cell (t := i16) pG 0#16 ⋆
          (cell (t := i16) pC 0#16 ⋆ Eq m))) m_s :=
        sep_iff.mpr ⟨a3, m_g, hu3, hd3, ha3,
          sep_iff.mpr ⟨a2, m_c, hu2, hd2, ha2, sep_iff.mpr ⟨a1, m, hu1, hd1, ha1, rfl⟩⟩⟩
      have h := sh_inner_cells_to_stk (pC := pC) (pG := pG) (pK := pK) 0#16 0#16 0#64 (Eq m) m_s
        (by fperm hcomb)
      fperm h
    clear hm_k hm_g hm_c hma3 hma2 hma1 hdisj1 hdisj2 hdisj3 hdisj_c hdisj_g
    step_ops
    have hsext4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
    have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    have hbodyL : (msg.drop 4).length = (inLen - 4#64).toNat := by
      rw [List.length_drop, hml, BitVec.toNat_sub_of_le
        (BitVec.le_def.mpr (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)),
        show (4#64 : BitVec 64).toNat = 4 from rfl]
    refine wpRoInd_call_q hParse _
      (by dsimp only [vals, Arg.val]
          rw [hsext4, hsext0, BitVec.add_zero, show (4 : BitVec 64) = 4#64 from rfl,
            show (2200 : BitVec 64) = 2200#64 from rfl]
          exact sh_inner_parse_call_spec hv hge42 hmsgMax hbodyL hdisj_s hhrr hm hfb hm_eq hRm
            (hfb1 inPtr msg hfb) hm_s_reg) ?_
    rintro ⟨parsed, ⟨⟩⟩ m_p hQP
    cases hparse : parseTls13ShRawPure (msg.drop 4) with
    | error e =>
      rcases e with ⟨al, st⟩
      rw [hparse] at hQP hrest; dsimp only at hQP hrest; rcases hQP with ⟨rfl, hm_p⟩
      let hs1 := if st.peerKsPrefix.isEmpty then hs
        else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey st.peerKsPrefix)
      have hhs1_st : hs1.state = hs.state := by dsimp only [hs1]; split <;> rfl
      have hhs1_tr : hs1.transcript = hs.transcript := by dsimp only [hs1]; split <;> rfl
      have hsltT := sh_inner_neg_al_slt0 (parseTls13ShRawPure_alert_pos hparse)
      step_ops; rw [wpRoInd_jnz]
      refine ⟨fun _ => ?_, fun hf => (by rw [hsltT] at hf; cases hf)⟩
      refine sh_inner_parse_err_wp hhs1_st (by fperm hm_p) ?_
      have hst := sh_inner_cells_to_stk 0#16 st.group (BitVec.ofNat 64 st.ksLen)
        (Eq (hs1.At hsPtr) ⋆ Eq m_rem) m_p (by fperm hm_p)
      obtain ⟨m_hs1, m_stk, hu, hd, hmhs1, hstk⟩ := sep_iff.mp hst
      exact hpop3 _ m_p ⟨m_hs1, sep_iff.mpr ⟨m_hs1, m_stk, hu, hd, rfl, hstk⟩,
        hrest m_hs1 (hrepack hs1 m_hs1 hhs1_tr (sep_eq_rem_elim hmhs1 hRm))⟩
    | ok res =>
      rw [hparse] at hQP hrest; dsimp only at hQP hrest; rcases hQP with ⟨rfl, hm_p⟩
      let hs1 := if res.peerKsPrefix.isEmpty then hs
        else hs.set_peer_pubkey (c0ArrSetPrefix hs.peer_pubkey res.peerKsPrefix)
      have hhs1_st : hs1.state = hs.state := by dsimp only [hs1]; split <;> rfl
      have hhs1_tr : hs1.transcript = hs.transcript := by dsimp only [hs1]; split <;> rfl
      have hhs1_cip : hs1.cipher_id = hs.cipher_id := by dsimp only [hs1]; split <;> rfl
      have hhs1_grp : hs1.selected_group = hs.selected_group := by dsimp only [hs1]; split <;> rfl
      have hhs1_sidl : hs1.legacy_session_id_len = hs.legacy_session_id_len := by
        dsimp only [hs1]; split <;> rfl
      have hhs1_sid : hs1.legacy_session_id = hs.legacy_session_id := by
        dsimp only [hs1]; split <;> rfl
      have hsid38Le : (msg.getD 38 0).toNat ≤ 32 ∧ 39 + (msg.getD 38 0).toNat ≤ msg.length := by
        have h := parseTls13ShRaw_sid_bounds hparse
        have hg : (msg.drop 4).getD 34 0 = msg.getD 38 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hg, List.length_drop] at h; omega
      have hpopHs : ∀ (hsX : SSL_HANDSHAKE) (rc : BitVec 32) (mx : Mem 64),
          hsX.transcript = hs.transcript →
          (cell (t := i16) pC res.cipher ⋆ cell (t := i16) pG res.group ⋆
            cell64 pK (BitVec.ofNat 64 res.ksLen) ⋆ Eq (hsX.At hsPtr) ⋆ Eq m_rem) mx →
          (∀ m', (HsWithTranscriptMem ro hsPtr hsX bt cid? ⋆ R) m' → Q (rc, ()) m') →
          done3 (rc, ()) mx := fun hsX rc mx htrX hmx hQX => by
        obtain ⟨m_hsX, m_stk, hu, hd, hmhsX, hstk⟩ := sep_iff.mp
          (sh_inner_cells_to_stk res.cipher res.group (BitVec.ofNat 64 res.ksLen)
            (Eq (hsX.At hsPtr) ⋆ Eq m_rem) mx (by fperm hmx))
        exact hpop3 (rc, ()) mx ⟨m_hsX, sep_iff.mpr ⟨m_hsX, m_stk, hu, hd, rfl, hstk⟩,
          hQX m_hsX (hrepack hsX m_hsX htrX (sep_eq_rem_elim hmhsX hRm))⟩
      have hdisj_p : m_p.inter ro.mem = ∅ := by
        obtain ⟨m_hs1, m_stk, hu, hd, hmhs1, hstk⟩ := sep_iff.mp
          (sh_inner_cells_to_stk res.cipher res.group (BitVec.ofNat 64 res.ksLen)
            (Eq (hs1.At hsPtr) ⋆ Eq m_rem) m_p (by fperm hm_p))
        exact sep_inter_ro_empty (hs_replace_disj_ro hdisj hm_eq hmhs1) (hS_ro m_stk hstk)
          (sep_iff.mpr ⟨m_hs1, m_stk, hu, hd, rfl, rfl⟩)
      step_ops; rw [wpRoInd_jnz]
      refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
      rw [wpRoInd_load]; refine ⟨res.cipher, loadVal_cell16_ro (by fperm hm_p), ?_⟩
      refine wpRoInd_call_m hSup ?_; dsimp only [isSupportedTls13CipherSpec, vals, Arg.val]
      cases hcip : cipherIdToCipher? res.cipher with
      | none =>
        rw [hcip] at hrest; dsimp only at hrest
        have hsupF : ¬ (res.cipher = 0x1301#16 ∨ res.cipher = 0x1302#16 ∨ res.cipher = 0x1303#16) :=
          by have h := (cipherIdToCipher?_eq_none_iff res.cipher).mp hcip
             rintro (h1 | h2 | h3); exact h.1 h1; exact h.2.1 h2; exact h.2.2 h3
        rw [ite_eq_right hsupF]; step_ops; rw [wpRoInd_jnz]
        refine ⟨fun _ => (by
            step_ops; rw [wpRoInd_jump]; exact hpopHs hs1 (-47#32) m_p hhs1_tr hm_p hrest),
          fun hf => (by simp at hf)⟩
      | some c =>
        rw [hcip] at hrest; dsimp only at hrest
        rw [ite_eq_left ((cipherIdToCipher?_eq_some_iff res.cipher).mp ⟨c, hcip⟩)]
        step_ops; rw [wpRoInd_jnz]
        refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
        have hbr_p := sh_inner_br_of_hs hRm (hfb1 inPtr msg hfb) hdisj_p hm_p
        step_ops; rw [wpRoInd_load]; dsimp only [Arg.val]
        rw [show BitVec.signExtend 64 (38 : BitVec 32) = 38#64 by decide]
        refine ⟨_, load_byte_bytesReadable (off := 38) (by omega) hmsgMax hbr_p, ?_⟩
        step_ops; rw [wpRoInd_load]
        have hldSidL : loadVal (roLoadMem ro.mem m_p) i8 (hsPtr + 2313) =
            some hs1.legacy_session_id_len := by
          have h := load_hs_field_bits (ro := ro) (hs := hs1) (off := 2313) (n := 8) (by decide)
            (by decide) (SSL_HANDSHAKE.slice_legacy_session_id_len hs1) (by fperm hm_p)
          simpa [show (2313 : BitVec 64) = 2313#64 from rfl] using h
        refine ⟨_, hldSidL, ?_⟩; step_ops; rw [wpRoInd_jnz]
        let sidLen := (msg.getD 38 0).toNat
        have hsidZ : (BitVec.setWidth 64 (msg.getD 38 0).toBitVec).toNat = sidLen := by
          rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
        have hhsSidZ : (BitVec.setWidth 64 hs1.legacy_session_id_len).toNat =
            hs.legacy_session_id_len.toNat := by rw [bv8_zext64_toNat, hhs1_sidl]
        by_cases hsidNe : sidLen ≠ hs.legacy_session_id_len.toNat
        · rw [ite_eq_left (Or.inl hsidNe)] at hrest
          have hbvNe : BitVec.setWidth 64 (msg.getD 38 0).toBitVec ≠
              BitVec.setWidth 64 hs1.legacy_session_id_len := fun h => hsidNe (by
            have := congrArg BitVec.toNat h; rwa [hsidZ, hhsSidZ] at this)
          refine ⟨fun _ => (by
              step_ops; rw [wpRoInd_jump]; exact hpopHs hs1 (-47#32) m_p hhs1_tr hm_p hrest),
            fun hf => absurd hbvNe (decide_eq_false_iff_not.mp hf)⟩
        · have hbvEq : BitVec.setWidth 64 (msg.getD 38 0).toBitVec =
              BitVec.setWidth 64 hs1.legacy_session_id_len :=
            BitVec.eq_of_toNat_eq (by rw [hsidZ, hhsSidZ, Classical.byContradiction hsidNe])
          refine ⟨fun ht => absurd hbvEq (decide_eq_true_eq.mp ht), fun _ => ?_⟩
          refine wpRoInd_group1_rev (ts := []) (fun () m_sid => m_p = m_sid ∧
            ¬ (0 < sidLen ∧ (msg.drop 39).take sidLen ≠
              (c0ArrToByteList hs.legacy_session_id).take sidLen)) ?_ ?_
          · rintro _ ⟨⟩ _ ⟨rfl, hsidMatch⟩; simp only [Blocks.get]
            rw [ite_eq_right (by rintro (h | h); exact hsidNe h; exact hsidMatch h)] at hrest
            let srvRand := (msg.drop 6).take 32
            let hs2 := hs1.set_server_random (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 srvRand)
            have hhs2_st : hs2.state = hs.state := hhs1_st
            have hhs2_tr : hs2.transcript = hs.transcript := hhs1_tr
            have hhs2_cip : hs2.cipher_id = hs.cipher_id := hhs1_cip
            have hhs2_grp : hs2.selected_group = hs.selected_group := hhs1_grp
            step_ops
            rw [show BitVec.signExtend 64 (6 : BitVec 32) = 6#64 by decide, hsext0, BitVec.add_zero]
            obtain ⟨m_sr_rem, hregSR_eq, hfbSR, hrepSR⟩ :=
              sh_inner_copy_sr_repack hge42 hmsgMax hRm (hfb1 inPtr msg hfb) hdisj_p hm_p
            refine wpRoInd_call_m hCopy ?_; dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
            rw [show (2072 : BitVec 64) = 2072#64 from rfl]
            refine Or.inr (Or.inr ⟨srvRand, Eq m_sr_rem,
              List.length_take_of_le (by rw [List.length_drop]; omega), hregSR_eq, hfbSR,
              fun m2 hm2_eq => ?_⟩)
            obtain ⟨hdisj2, hm2_hs2⟩ := hrepSR m2 hm2_eq
            rcases hhrr with ⟨hrrPtr, R_hrr, hhrrAddr, hhrrRo⟩
            rw [wpRoInd.eq_def]; refine ⟨hrrPtr, hhrrAddr, ?_⟩
            step_ops; rw [hsext0, BitVec.add_zero]
            have hbr2 := sh_inner_br_of_hs hRm (hfb1 inPtr msg hfb) hdisj2 hm2_hs2
            refine wpRoInd_call_m hEq ?_; dsimp only [bsslCtMemeqSpec, vals, Arg.val]
            refine ⟨srvRand, kHelloRetryRequest,
              List.length_take_of_le (by rw [List.length_drop]; omega), by decide,
              bytesReadable_slice (off := 6) (n := 32) (by omega) hmsgMax hbr2,
              Or.inr ⟨hdisj2, R_hrr, hhrrRo⟩, ?_⟩
            step_ops; rw [wpRoInd_jnz]
            by_cases hhrrEq : srvRand = kHelloRetryRequest
            · rw [ite_eq_left hhrrEq] at hrest ⊢
              refine ⟨fun _ => ?_, fun hf => (by simp at hf)⟩
              rw [wpRoInd_load]; refine ⟨res.cipher, loadVal_cell16_ro (by fperm hm2_hs2), ?_⟩
              rw [wpRoInd_load]; refine ⟨res.group, loadVal_cell16_ro (by fperm hm2_hs2), ?_⟩
              rw [wpRoInd_load]
              refine ⟨BitVec.ofNat 64 res.ksLen, loadVal_cell64_ro (by fperm hm2_hs2), ?_⟩
              obtain ⟨m_hs2, m_stk, hu, hd, hmhs2, hstk⟩ := sep_iff.mp
                (sh_inner_cells_to_stk res.cipher res.group (BitVec.ofNat 64 res.ksLen)
                  (Eq (hs2.At hsPtr) ⋆ Eq m_rem) m2 (by fperm hm2_hs2))
              refine wpRoInd_call_q hHrr done3 ?_ (fun r m_out h => by rw [wpRoInd_jump]; exact h)
              have hXEq : (fun g cs xs m_out =>
                  (((fun m_out => (X g cs xs ⋆ region pC 2) m_out) ⋆ region pG 2) ⋆ region pK 8)
                    m_out) = (fun g cs xs m_out => (X g cs xs ⋆ S_stk) m_out) := by
                funext g cs xs m_out; apply propext
                have hη : (fun m_out => (X g cs xs ⋆ region pC 2) m_out) =
                    (X g cs xs ⋆ region pC 2) := rfl
                rw [hη]; dsimp only [S_stk]; constructor <;> intro h <;> fperm h
              rw [hXEq]
              exact hsShHandleHrrInnerSpec_frame hS_ro
                (sep_iff.mpr ⟨m_hs2, m_stk, hu, hd, rfl, hstk⟩) hpop3
                (hrest m_hs2 (hrepack hs2 m_hs2 hhs1_tr (sep_eq_rem_elim hmhs2 hRm)))
            · rw [ite_eq_right hhrrEq] at hrest ⊢
              refine ⟨fun ht => (by simp at ht), fun _ => ?_⟩
              refine wpRoInd_group1_rev (ts := [])
                (fun () m_c2 => m2 = m_c2 ∧ ¬ (hs.state = 2#32 ∧ res.cipher ≠ hs.cipher_id)) ?_ ?_
              · rintro _ ⟨⟩ _ ⟨rfl, hnotCipLock⟩; simp only [Blocks.get]
                rw [ite_eq_right hnotCipLock] at hrest
                let wantGrp : BitVec 16 :=
                  if hs.selected_group ≠ 0#16 then hs.selected_group else 0x001d#16
                refine wpRoInd_group1_rev (ts := [i32])
                  (fun (wg32, ()) m_w => m2 = m_w ∧ BitVec.setWidth 16 wg32 = wantGrp) ?_ ?_
                · rintro _ ⟨wg32, ⟨⟩⟩ _ ⟨rfl, hwgEq⟩; simp only [Blocks.get]
                  step_ops; rw [hwgEq]; rw [wpRoInd_load]
                  refine ⟨res.group, loadVal_cell16_ro (by fperm hm2_hs2), ?_⟩
                  step_ops; rw [wpRoInd_jnz]
                  by_cases hgrpNe : res.group ≠ wantGrp
                  · rw [ite_eq_left hgrpNe] at hrest
                    have hne32 : BitVec.setWidth 32 res.group ≠ BitVec.setWidth 32 wantGrp :=
                      fun h => hgrpNe (by
                        have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at h1
                        exact BitVec.eq_of_toNat_eq (by
                          have := res.group.isLt; have := wantGrp.isLt; omega))
                    refine ⟨fun _ => (by
                        step_ops; rw [wpRoInd_jump]
                        exact hpopHs hs2 (-47#32) m2 hhs2_tr hm2_hs2 hrest),
                      fun hf => absurd hne32 (decide_eq_false_iff_not.mp hf)⟩
                  · have hgrpEq : res.group = wantGrp := Classical.byContradiction hgrpNe
                    rw [ite_eq_right hgrpNe] at hrest
                    refine ⟨fun ht => (by simp [hgrpEq] at ht), fun _ => ?_⟩
                    refine wpRoInd_group1_rev (ts := []) (fun () m_g2 =>
                      ∃ hs2b : SSL_HANDSHAKE,
                        hs2b.state = hs.state ∧ hs2b.transcript = hs.transcript ∧
                        (cell (t := i16) pC res.cipher ⋆ cell (t := i16) pG res.group ⋆
                          cell64 pK (BitVec.ofNat 64 res.ksLen) ⋆ Eq (hs2b.At hsPtr) ⋆
                          Eq m_rem) m_g2 ∧
                        ShGrpPost ro hsPtr inPtr inLen hs hs2b bt cid? c res.cipher res.group
                          R Q X) ?_ ?_
                    · rintro _ ⟨⟩ m_g2 ⟨hs2b, h2bSt, h2bTr, hmg2, hQgrp⟩; simp only [Blocks.get]
                      exact sh_inner_meta_and_install_wp hTrInit hInst hv hdisj hm_eq hcip h2bSt
                        h2bTr hRm hS_ro hpop3 hrepack hmg2 hQgrp
                    · intro jGrp hjGrp
                      exact sh_inner_p256_or_x25519_wp (hs2 := hs2) hP256Ks hge42 hmsgMax hbodyL
                        (parseTls13ShRawPure_ksLen_lt hparse)
                        (parseTls13ShRawPure_wellFramed hparse)
                        hRm (hfb1 inPtr msg hfb) hdisj2 hm2_hs2
                        (fun hp hne => by
                          rw [ite_eq_left hp, ite_eq_left hne] at hrest
                          exact hpopHs hs2 (-47#32) m2 hhs2_tr hm2_hs2 hrest)
                        (fun hp h65 hnone => by
                          rw [ite_eq_left hp, ite_eq_right (by omega), hnone] at hrest
                          exact hpopHs hs2 (-50#32) m2 hhs2_tr hm2_hs2 hrest)
                        (fun hp h65 pk65 m2p hsome _ hm2p => by
                          rw [ite_eq_left hp, ite_eq_right (by omega), hsome] at hrest
                          exact hjGrp () m2p
                            ⟨hs2.set_peer_ecdhe_p256
                               (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pk65),
                             hhs2_st, hhs2_tr, hm2p, hrest⟩)
                        (fun hneP h32 => by
                          rw [ite_eq_right hneP, ite_eq_left h32] at hrest
                          exact hpopHs hs2 (-47#32) m2 hhs2_tr hm2_hs2 hrest)
                        (fun hneP h32 => by
                          rw [ite_eq_right hneP, ite_eq_right (by omega)] at hrest
                          exact hjGrp () m2 ⟨hs2, hhs2_st, hhs2_tr, hm2_hs2, hrest⟩)
                · intro jWg hjWg
                  exact sh_inner_want_grp_wp (hs2 := hs2) hhs2_grp (by fperm hm2_hs2)
                    (fun wg32 hwg => hjWg (wg32, ()) m2 ⟨rfl, hwg⟩)
              · intro jPc hjPc
                exact sh_inner_hrr_cipher_wp (hs2 := hs2) hhs2_st hhs2_cip (by fperm hm2_hs2)
                  (fun hbad => by
                    rw [ite_eq_left hbad] at hrest
                    exact hpopHs hs2 (-47#32) m2 hhs2_tr hm2_hs2 hrest)
                  (fun hok => hjPc () m2 ⟨rfl, hok⟩)
          · intro jSid hjSid
            exact sh_inner_sid_check_wp hEq hhs1_sid hmsgMax hsid38Le hbr_p (by fperm hm_p)
              (fun hbad => by
                rw [ite_eq_left (Or.inr hbad)] at hrest
                exact hpopHs hs1 (-47#32) m_p hhs1_tr hm_p hrest)
              (fun hok => hjSid () m_p ⟨rfl, hok⟩)

#assert_std3 hs_step_server_hello_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
