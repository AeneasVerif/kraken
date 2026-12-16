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
# WP Soundness Proof for `hs_alpn_contains`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem alpnContainsAux_ge_fuel :
    ∀ fuel1 fuel2 alpnBuf total p proto,
      total - p ≤ fuel1 → total - p ≤ fuel2 →
      alpnContainsAux fuel1 alpnBuf total p proto = alpnContainsAux fuel2 alpnBuf total p proto
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, alpnBuf, total, p, proto, h1, _ => by
    unfold alpnContainsAux; rw [ite_eq_left (by omega : p ≥ total)]
  | f1 + 1, 0, alpnBuf, total, p, proto, _, h2 => by
    unfold alpnContainsAux; rw [ite_eq_left (by omega : p ≥ total)]
  | f1 + 1, f2 + 1, alpnBuf, total, p, proto, h1, h2 => by
    unfold alpnContainsAux
    by_cases hge : p ≥ total
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      dsimp only
      by_cases hbad : (alpnBuf.getD p 0).toNat = 0 ∨ p + 1 + (alpnBuf.getD p 0).toNat > total
      · rw [ite_eq_left hbad, ite_eq_left hbad]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        by_cases hmatch : ((alpnBuf.getD p 0).toNat == proto.length &&
            (alpnBuf.drop (p + 1)).take (alpnBuf.getD p 0).toNat == proto) = true
        · rw [ite_eq_left hmatch, ite_eq_left hmatch]
        · rw [ite_eq_right hmatch, ite_eq_right hmatch]
          exact alpnContainsAux_ge_fuel f1 f2 alpnBuf total _ proto (by omega) (by omega)

/-- `hs_alpn_contains(hs, proto, plen)` checks membership of `proto[0..plen)` in `hs->alpn`. -/
public theorem hs_alpn_contains_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ xs m Q X, hsAlpnContainsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_alpn_contains_body xs m Q X := by
  rintro ⟨hsPtr, protoPtr, plen, ⟨⟩⟩ m Q X ⟨hs, proto, R, halpnLe, hplen, hm, hbr, hQ0⟩
  unfold Func.wpRoInd hs_alpn_contains_body
  let alpnBs := c0ArrToByteList hs.alpn
  have halpnL : alpnBs.length = 32 := c0ArrToByteList_length hs.alpn
  have hbrAlpn : BytesReadable ro m (hsPtr + 2664#64) alpnBs :=
    hs_bytesReadable_field (off := 2664) (n := 32) (by decide) (SSL_HANDSHAKE.slice_alpn hs) hm
  have htotTo : (BitVec.setWidth 64 hs.alpn_len).toNat = hs.alpn_len.toNat :=
    bv8_zext64_toNat hs.alpn_len
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) m' =>
    m = m' ∧ p.toNat ≤ hs.alpn_len.toNat ∧
    Q (if alpnContainsAux (hs.alpn_len.toNat - p.toNat) alpnBs hs.alpn_len.toNat p.toNat proto
       then 1#32 else 0#32, ()) m
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_loop_inv (ts := [i64]) Inv (fun (p, ()) _ => hs.alpn_len.toNat - p.toNat)
        (fun J hJ => ?_) (fun J (p, ()) m' hInv ih => ?_)
      · dsimp only [wpRoInd, Arg.val]
        refine hJ (0#64, ()) m ⟨rfl, Nat.zero_le _, ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero]
        exact hQ0
      · rcases hInv with ⟨rfl, hpLe, hQ⟩
        clear hm
        dsimp only [Blocks.get]
        by_cases hlt : p.toNat < hs.alpn_len.toNat
        · obtain ⟨rem', hremEq⟩ := Nat.exists_eq_succ_of_ne_zero
            (by omega : hs.alpn_len.toNat - p.toNat ≠ 0)
          rw [hremEq] at hQ
          unfold alpnContainsAux at hQ
          rw [ite_eq_right (by omega : ¬ (p.toNat ≥ hs.alpn_len.toNat))] at hQ
          have hofP : BitVec.ofNat 64 p.toNat = p := by simp
          have hldN : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 2664#64 + p) =
              some (alpnBs.getD p.toNat 0).toBitVec := by
            have h := load_byte_bytesReadable (off := p.toNat) (by rw [halpnL]; omega)
              (by rw [halpnL]; decide) hbrAlpn
            rwa [hofP] at h
          let nb := alpnBs.getD p.toNat 0
          have hnbLt : nb.toNat < 256 := nb.toBitVec.isLt
          have hnbZ : (BitVec.setWidth 64 nb.toBitVec).toNat = nb.toNat := by
            rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
          have hp1To : (p + 1#64).toNat = p.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hp1nTo : (p + 1#64 + BitVec.setWidth 64 nb.toBitVec).toNat =
              p.toNat + 1 + nb.toNat := by
            rw [BitVec.toNat_add, hp1To, hnbZ, Nat.mod_eq_of_lt (by omega)]
          have hltBv : p < BitVec.setWidth 64 hs.alpn_len :=
            BitVec.lt_def.mpr (by rw [htotTo]; exact hlt)
          sym =>
            fsteps_nogrp
            all_goals (try (tactic => exfalso; bv_omega))
            ftactic =>
              refine ⟨_, hldN, ?_⟩
              by_cases hbad : nb.toNat = 0 ∨ p.toNat + 1 + nb.toNat > hs.alpn_len.toNat
              · rw [ite_eq_left hbad, ite_eq_right (by decide)] at hQ
                have hnbBvEq : nb.toNat = nb.toBitVec.toNat := (UInt8.toNat_toBitVec nb).symm
                rw [hnbBvEq] at hbad
                dsimp only [nb] at hbad
                sym =>
                  fsteps
                  all_goals tactic =>
                    first | exact hQ | (exfalso; rcases hbad with h0 | hgt <;> bv_omega)
              · rw [ite_eq_right hbad] at hQ
                have hnbPos : 0 < nb.toNat := by omega
                have hfit : p.toNat + 1 + nb.toNat ≤ hs.alpn_len.toNat := by omega
                have hfitBv :
                    p + 1#64 + BitVec.setWidth 64 nb.toBitVec ≤ BitVec.setWidth 64 hs.alpn_len :=
                  BitVec.le_def.mpr (by rw [hp1nTo, htotTo]; exact hfit)
                have hnbNzBv : BitVec.setWidth 64 nb.toBitVec ≠ 0#64 := fun h => by
                  have := congrArg BitVec.toNat h; rw [hnbZ] at this; simp at this; omega
                have hfeq := alpnContainsAux_ge_fuel rem'
                  (hs.alpn_len.toNat - (p.toNat + 1 + nb.toNat))
                  alpnBs hs.alpn_len.toNat (p.toNat + 1 + nb.toNat) proto
                  (by omega) (Nat.le_refl _)
                by_cases hnEq : nb.toNat = proto.length
                · have hofP1 : BitVec.ofNat 64 (p.toNat + 1) = p + 1#64 := by
                    rw [BitVec.ofNat_add, hofP]
                  have hbrSlice : BytesReadable ro m (hsPtr + 2664#64 + (p + 1#64))
                      ((alpnBs.drop (p.toNat + 1)).take nb.toNat) := by
                    rw [← hofP1]
                    exact bytesReadable_slice (by rw [halpnL]; omega)
                      (by rw [halpnL]; decide) hbrAlpn
                  have hnbPlen : BitVec.setWidth 64 nb.toBitVec = plen :=
                    BitVec.eq_of_toNat_eq (by rw [hnbZ, hnEq, hplen])
                  sym =>
                    fsteps
                    all_goals (try (tactic => exfalso; first
                      | exact ‹_ ≠ plen› hnbPlen | exact hnbNzBv ‹_› | bv_omega))
                    ftactic =>
                      refine wpRoInd_call_m hEq ?_
                      dsimp only [bsslCtMemeqSpec, vals, Arg.val]
                      refine ⟨(alpnBs.drop (p.toNat + 1)).take nb.toNat, proto,
                        by rw [List.length_take_of_le (by rw [List.length_drop, halpnL]; omega),
                            hnbZ],
                        by rw [hnbZ, hnEq], hbrSlice, hbr, ?_⟩
                      by_cases hmeq : (alpnBs.drop (p.toNat + 1)).take nb.toNat = proto
                      · rw [ite_eq_left hmeq]
                        have hcond : (nb.toNat == proto.length &&
                            (alpnBs.drop (p.toNat + 1)).take nb.toNat == proto) = true := by
                          simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hnEq, hmeq⟩
                        rw [ite_eq_left hcond, ite_eq_left rfl] at hQ
                        sym =>
                          fsteps
                          all_goals tactic => first | exact hQ | (exfalso; bv_omega)
                      · rw [ite_eq_right hmeq]
                        have hcond : ¬ ((nb.toNat == proto.length &&
                            (alpnBs.drop (p.toNat + 1)).take nb.toNat == proto) = true) := by
                          simp [hmeq]
                        rw [ite_eq_right hcond, hfeq] at hQ
                        sym =>
                          fsteps
                          all_goals (try (tactic => exfalso; bv_omega))
                          · tactic =>
                              change hs.alpn_len.toNat - (p + 1#64 + _).toNat < _
                              rw [hp1nTo]; omega
                          · tactic =>
                              exact ⟨rfl, by change (p + 1#64 + _).toNat ≤ _; rw [hp1nTo]; omega,
                                by change Q (if alpnContainsAux
                                    (hs.alpn_len.toNat - (p + 1#64 + _).toNat)
                                    alpnBs hs.alpn_len.toNat (p + 1#64 + _).toNat proto = true
                                    then 1#32 else 0#32, ()) m; rw [hp1nTo]; exact hQ⟩
                · have hnbNePlen : BitVec.setWidth 64 nb.toBitVec ≠ plen := fun h =>
                    hnEq (by
                      have := congrArg BitVec.toNat h; rw [hnbZ, ← hplen] at this; exact this)
                  have hcond : ¬ ((nb.toNat == proto.length &&
                      (alpnBs.drop (p.toNat + 1)).take nb.toNat == proto) = true) := by
                    simp [hnEq]
                  rw [ite_eq_right hcond, hfeq] at hQ
                  sym =>
                    fsteps
                    all_goals (try (tactic => exfalso; first
                      | exact hnbNePlen ‹_› | exact hnbNzBv ‹_› | bv_omega))
                    · tactic =>
                        change hs.alpn_len.toNat - (p + 1#64 + _).toNat < _
                        rw [hp1nTo]; omega
                    · tactic =>
                        exact ⟨rfl, by change (p + 1#64 + _).toNat ≤ _; rw [hp1nTo]; omega,
                          by change Q (if alpnContainsAux (hs.alpn_len.toNat - (p + 1#64 + _).toNat)
                              alpnBs hs.alpn_len.toNat (p + 1#64 + _).toNat proto = true
                              then 1#32 else 0#32, ()) m; rw [hp1nTo]; exact hQ⟩
        · have hpeq : p.toNat = hs.alpn_len.toNat := by omega
          have hrem0 : hs.alpn_len.toNat - p.toNat = 0 := by omega
          rw [hrem0] at hQ
          unfold alpnContainsAux at hQ
          rw [ite_eq_right (by decide)] at hQ
          sym =>
            fsteps_nogrp
            all_goals tactic =>
              first | exact hQ | (exfalso; bv_omega)

#assert_std3 hs_alpn_contains_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
