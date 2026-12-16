/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.SeenHelpers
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
# WP Soundness Proof for `hs_step_encrypted_ext_inner`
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
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1,
    lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem parseEncryptedExtAux_ge_fuel :
    ∀ f1 f2 chMask alpnBuf alpnLen msg epos seen,
      msg.length - epos ≤ f1 → msg.length - epos ≤ f2 →
      parseEncryptedExtAux f1 chMask alpnBuf alpnLen msg epos seen =
        parseEncryptedExtAux f2 chMask alpnBuf alpnLen msg epos seen
  | 0, 0, _, _, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, chMask, alpnBuf, alpnLen, msg, epos, seen, h1, _ => by
    unfold parseEncryptedExtAux
    rw [ite_eq_right (by omega : ¬ (epos < msg.length)),
      ite_eq_left (by omega : epos ≥ msg.length)]
  | f1 + 1, 0, chMask, alpnBuf, alpnLen, msg, epos, seen, _, h2 => by
    unfold parseEncryptedExtAux
    rw [ite_eq_left (by omega : epos ≥ msg.length),
      ite_eq_right (by omega : ¬ (epos < msg.length))]
  | f1 + 1, f2 + 1, chMask, alpnBuf, alpnLen, msg, epos, seen, h1, h2 => by
    unfold parseEncryptedExtAux
    by_cases hge : epos ≥ msg.length
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h4 : epos + 4 > msg.length
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]; dsimp only
        by_cases hel : epos + 4 + hsReadU16Nat msg (epos + 2) > msg.length
        · rw [ite_eq_left hel, ite_eq_left hel]
        · rw [ite_eq_right hel, ite_eq_right hel]
          by_cases hdup : seen.contains (hsReadU16Nat msg epos) = true
          · rw [ite_eq_left hdup, ite_eq_left hdup]
          · rw [ite_eq_right hdup, ite_eq_right hdup]
            by_cases h0 : (hsReadU16Nat msg epos == 0) = true
            · rw [ite_eq_left h0, ite_eq_left h0]
              by_cases hm0 : (chMask &&& 1#16) = 0#16
              · rw [ite_eq_left hm0, ite_eq_left hm0]
              · rw [ite_eq_right hm0, ite_eq_right hm0]
                by_cases hl0 : (hsReadU16Nat msg (epos + 2) != 0) = true
                · rw [ite_eq_left hl0, ite_eq_left hl0]
                · rw [ite_eq_right hl0, ite_eq_right hl0]
                  exact parseEncryptedExtAux_ge_fuel f1 f2 _ _ _ _ _ _ (by omega) (by omega)
            · rw [ite_eq_right h0, ite_eq_right h0]
              by_cases ha : (hsReadU16Nat msg epos == 10) = true
              · rw [ite_eq_left ha, ite_eq_left ha]
                by_cases hma : (chMask &&& 2#16) = 0#16
                · rw [ite_eq_left hma, ite_eq_left hma]
                · rw [ite_eq_right hma, ite_eq_right hma]
                  exact parseEncryptedExtAux_ge_fuel f1 f2 _ _ _ _ _ _ (by omega) (by omega)
              · rw [ite_eq_right ha, ite_eq_right ha]
                by_cases h10 : (hsReadU16Nat msg epos == 16) = true
                · rw [ite_eq_left h10, ite_eq_left h10]
                  by_cases hm10 : (chMask &&& 8#16) = 0#16
                  · rw [ite_eq_left hm10, ite_eq_left hm10]
                  · rw [ite_eq_right hm10, ite_eq_right hm10]
                    by_cases hel4 : hsReadU16Nat msg (epos + 2) < 4
                    · rw [ite_eq_left hel4, ite_eq_left hel4]
                    · rw [ite_eq_right hel4, ite_eq_right hel4]
                      by_cases hll :
                          2 + hsReadU16Nat msg (epos + 4) ≠ hsReadU16Nat msg (epos + 2) ∨
                          hsReadU16Nat msg (epos + 4) < 2
                      · rw [ite_eq_left hll, ite_eq_left hll]
                      · rw [ite_eq_right hll, ite_eq_right hll]
                        by_cases hpl : ((msg.getD (epos + 4 + 2) 0).toNat == 0 ||
                            1 + (msg.getD (epos + 4 + 2) 0).toNat !=
                              hsReadU16Nat msg (epos + 4)) = true
                        · rw [ite_eq_left hpl, ite_eq_left hpl]
                        · rw [ite_eq_right hpl, ite_eq_right hpl]
                          by_cases halp : (!alpnContainsPure alpnBuf alpnLen
                              ((msg.drop (epos + 4 + 3)).take
                                (msg.getD (epos + 4 + 2) 0).toNat)) = true
                          · rw [ite_eq_left halp, ite_eq_left halp]
                          · rw [ite_eq_right halp, ite_eq_right halp]
                            exact parseEncryptedExtAux_ge_fuel f1 f2 _ _ _ _ _ _
                              (by omega) (by omega)
                · rw [ite_eq_right h10, ite_eq_right h10]

private def EePostOk (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (msg : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) : Prop :=
  if bt.err then Q (-80#32, ()) m
  else match bt.md? with
  | some h => bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
    ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
      hs' = ((hs.set_transcript hs'.transcript).set_state 4#32).set_wait 3#32 →
      (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) m' → Q (1#32, ()) m'
  | none => if bt.bufferCap - bt.buffer.length < msg.length then
      ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64), hs' = hs.set_transcript hs'.transcript →
        (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' → Q (-80#32, ()) m'
    else
      ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        hs' = ((hs.set_transcript hs'.transcript).set_state 4#32).set_wait 3#32 →
        (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 none ⋆ R) m' → Q (1#32, ()) m'

private theorem ee_mask_iff {m : BitVec 16} {k : BitVec 32} {k16 : BitVec 16}
    (hk : BitVec.setWidth 16 k = k16) :
    (BitVec.setWidth 32 m &&& BitVec.setWidth 32 (BitVec.setWidth 16 k) = 0) ↔
      (m &&& k16 = 0#16) := by
  rw [hk, bv16_zext32_and_eq_zero]

private theorem ee_seen_disj_br {ro : RoState} {pSeen inPtr : BitVec 64} {bsSeen msg : List UInt8}
    {seen : List Nat} {m mc : Mem 64}
    (hbsSeenL : bsSeen.length = 32) (hSeenRo : (bsSeen.At pSeen).inter ro.mem = ∅)
    (hdisj : m.inter ro.mem = ∅) (hbr : BytesReadable ro m inPtr msg)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc) :
    mc.inter ro.mem = ∅ ∧ BytesReadable ro mc inPtr msg := by
  have hmc_disj : mc.inter ro.mem = ∅ := by
    obtain ⟨ms, _, hu, hd, hms, rfl⟩ := sep_iff.mp hmc
    obtain ⟨b, hl, rfl⟩ := seenU16Arr_to_region hms
    exact sep_inter_ro_empty (bytes_inter_ro_same_len hSeenRo (by rw [hbsSeenL, hl])) hdisj
      (sep_iff.mpr ⟨b.At pSeen, m, hu, hd, rfl, rfl⟩)
  refine ⟨hmc_disj, ?_⟩
  rcases hbr with ⟨R_m, hm_msg⟩ | ⟨_, R_ro, hro⟩
  · obtain ⟨ms, _, hu, hd, _, rfl⟩ := sep_iff.mp hmc
    have hcomb : (Eq ms ⋆ (Eq (msg.At inPtr) ⋆ R_m)) mc :=
      sep_iff.mpr ⟨ms, m, hu, hd, rfl, hm_msg⟩
    exact Or.inl ⟨Eq ms ⋆ R_m, by fperm hcomb⟩
  · exact Or.inr ⟨hmc_disj, R_ro, hro⟩

private theorem ee_seen_hs_lift {ro : RoState} {hsPtr pSeen : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {R : Mem 64 → Prop} {seen : List Nat}
    {m mc : Mem 64} (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc) :
    (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pSeen 32 ⋆ R)) mc ∧
    ∃ R1, (Eq (hs.At hsPtr) ⋆ (SeenU16Arr pSeen seen ⋆ R1)) mc := by
  obtain ⟨ms, _, hu, hd, hms, rfl⟩ := sep_iff.mp hmc
  have hwt : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pSeen 32 ⋆ R)) mc := by
    obtain ⟨a, b, hum, hdm, ha, hb⟩ := sep_iff.mp hm
    have hcomb : (region pSeen 32 ⋆ (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R)) mc :=
      sep_iff.mpr ⟨ms, m, hu, hd, seenU16Arr_to_region hms,
        sep_iff.mpr ⟨a, b, hum, hdm, ha, hb⟩⟩
    fperm hcomb
  obtain ⟨_, R1, hm_hs, _, _⟩ := hsWithTranscriptMem_to_hs hm
  refine ⟨hwt, R1, ?_⟩
  obtain ⟨a, b, hum, hdm, ha, hb⟩ := sep_iff.mp hm_hs
  have hcomb : (SeenU16Arr pSeen seen ⋆ (Eq (hs.At hsPtr) ⋆ R1)) mc :=
    sep_iff.mpr ⟨ms, m, hu, hd, hms, sep_iff.mpr ⟨a, b, hum, hdm, ha, hb⟩⟩
  fperm hcomb

private theorem ee_alpn_load_plen {ro : RoState} {inPtr epos : BitVec 64}
    {msg : List UInt8} {m2 : Mem 64}
    (hmsgMax : msg.length < 2 ^ 64) (hmsgLe : msg.length ≤ 65541)
    (hep4To : (epos + 4#64).toNat = epos.toNat + 4) (hfit : epos.toNat + 4 + 2 + 1 ≤ msg.length)
    (hbr_m2 : BytesReadable ro m2 inPtr msg) :
    loadVal (roLoadMem ro.mem m2) i8 (inPtr + (epos + 4 + 2)) =
      some (msg.getD (epos.toNat + 4 + 2) 0).toBitVec := by
  rw [show epos + 4 + 2 = BitVec.ofNat 64 (epos.toNat + 4 + 2) from
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, show (4 : BitVec 64) = 4#64 from rfl, hep4To,
        show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
        bv64_ofNat_toNat (by omega)])]
  exact load_byte_bytesReadable (off := epos.toNat + 4 + 2) (by omega) hmsgMax hbr_m2

private theorem ee_alpn_call {ro : RoState} {Γ : Env} {hsPtr inPtr epos : BitVec 64}
    {hs : SSL_HANDSHAKE} {msg : List UInt8} {R1 : Mem 64 → Prop} {m2 : Mem 64}
    (hAlpn : Γ.Has "hs_alpn_contains" (hsAlpnContainsSpec ro))
    (halpnLe : hs.alpn_len.toNat ≤ 32) (hmsgMax : msg.length < 2 ^ 64)
    (hmsgLe : msg.length ≤ 65541) (hep4To : (epos + 4#64).toNat = epos.toNat + 4)
    (hfitP : epos.toNat + 4 + 3 + (msg.getD (epos.toNat + 4 + 2) 0).toNat ≤ msg.length)
    (hm2_hs : (Eq (hs.At hsPtr) ⋆ R1) m2) (hbr_m2 : BytesReadable ro m2 inPtr msg) :
    let plenByte := msg.getD (epos.toNat + 4 + 2) 0
    ∀ (xs : Tup Val [i64, i64, i64]) P E,
      (xs.1 = hsPtr ∧ xs.2.1 = inPtr + (epos + 4#64) + 3#64 ∧
        xs.2.2.1 = BitVec.setWidth 64 plenByte.toBitVec ∧
        P (if alpnContainsPure (c0ArrToByteList hs.alpn) hs.alpn_len.toNat
              ((msg.drop (epos.toNat + 4 + 3)).take plenByte.toNat)
           then 1#32 else 0#32, ()) m2) →
      Γ "hs_alpn_contains" [i64, i64, i64] [i32] xs m2 P E := by
  intro plenByte
  have hplenZ : (BitVec.setWidth 64 plenByte.toBitVec).toNat = plenByte.toNat := by
    rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
  rintro ⟨_, _, _, ⟨⟩⟩ P E ⟨rfl, rfl, rfl, hP⟩
  have hbrProto : BytesReadable ro m2 (inPtr + (epos + 4#64) + 3#64)
      ((msg.drop (epos.toNat + 4 + 3)).take plenByte.toNat) := by
    rw [BitVec.add_assoc, show epos + 4#64 + 3#64 = BitVec.ofNat 64 (epos.toNat + 4 + 3) from
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hep4To, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])]
    exact bytesReadable_slice (off := epos.toNat + 4 + 3) (n := plenByte.toNat)
      (by dsimp only [plenByte]; omega) hmsgMax hbr_m2
  exact hAlpn _ _ _ _ ⟨hs, _, _, halpnLe,
    by rw [List.length_take_of_le (by rw [List.length_drop]; dsimp only [plenByte]; omega), hplenZ],
    hm2_hs, hbrProto, hP⟩

private theorem ee_tr_fb {ro : RoState} {hsPtr inPtr pSeen : BitVec 64} {hs : SSL_HANDSHAKE}
    {msg : List UInt8} {R : Mem 64 → Prop} {m mc : Mem 64}
    (hfb : TrFrameBytesReadable ro m R inPtr msg) :
    TrFrameBytesReadable ro mc (hsFieldFrame hs hsPtr 48 248 (region pSeen 32 ⋆ R)) inPtr msg := by
  unfold hsFieldFrame
  exact trFrameBytesReadable_extend_sep (trFrameBytesReadable_extend_sep (m' := m) hfb)

/-- `hs_step_encrypted_ext_inner(hs, in, in_len)` validates the full `EncryptedExtensions`
extension loop (SNI, SupportedGroups, ALPN + `hs_alpn_contains`, duplicate & unsolicited checks),
updates transcript, and advances `state := 4, wait := 3`. -/
public theorem hs_step_encrypted_ext_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hAlpn : Γ.Has "hs_alpn_contains" (hsAlpnContainsSpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ xs m Q X, hsStepEncryptedExtInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_encrypted_ext_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, halpnLe, hml, h4, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_step_encrypted_ext_inner_body
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  have hbr := frameBytesReadable_to_bytesReadable hm (trFrameBytesReadable_to_frame hfb)
  have hblenTo : (inLen - 4#64).toNat = msg.length - 4 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [← hml]; exact h4)), ← hml]; rfl
  dsimp only [parseEncryptedExtPure] at hrest
  by_cases hlt6 : msg.length < 6
  · rw [ite_eq_left (Or.inl hlt6)] at hrest
    sym => fsteps_nogrp; all_goals tactic =>
      first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; bv_omega)
  · have hge6 : 6 ≤ msg.length := by omega
    have hU16_4 : ∀ (xs : Tup Val [i64]) P E,
        (xs.1 = inPtr + BitVec.signExtend 64 4#32 ∧ P (hsReadU16At msg 4, ()) m) →
        Γ "hs_read_u16" [i64] [i16] xs m P E := by
      rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
      exact hU16 _ _ _ _ (by
        rw [show BitVec.signExtend 64 4#32 = BitVec.ofNat 64 4 by decide]
        exact bytesReadable_hsReadU16 (off := 4) (by omega) hmsgMax hbr hP)
    let extsBv := hsReadU16At msg 4
    have hextsNat : extsBv.toNat = hsReadU16Nat msg 4 := hsReadU16At_toNat msg 4
    have hextsZ : (BitVec.setWidth 64 extsBv).toNat = hsReadU16Nat msg 4 :=
      (bv16_zext64_toNat _).trans hextsNat
    have hextsLt : hsReadU16Nat msg 4 < 65536 := hextsNat ▸ extsBv.isLt
    have h2eTo : (2#64 + BitVec.setWidth 64 extsBv).toNat = 2 + hsReadU16Nat msg 4 := by
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, hextsZ,
        Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      all_goals (try (tactic => exfalso; bv_omega))
      fcall! hU16_4
      ftactic =>
        by_cases hlenNe : 2 + hsReadU16Nat msg 4 ≠ msg.length - 4
        · rw [ite_eq_left (Or.inr hlenNe)] at hrest
          have hbvNe : 2#64 + BitVec.setWidth 64 extsBv ≠ inLen - 4#64 := fun h =>
            hlenNe (by have := congrArg BitVec.toNat h; rwa [h2eTo, hblenTo] at this)
          sym => fsteps_nogrp; all_goals tactic =>
            first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; exact hbvNe ‹_›)
        · rw [ite_eq_right (by rintro (h | h); exact hlt6 h; exact hlenNe h)] at hrest
          have hlenEq : 2 + hsReadU16Nat msg 4 = msg.length - 4 := Classical.byContradiction hlenNe
          have hmsgLe : msg.length ≤ 65541 := by omega
          have hbvEq : 2#64 + BitVec.setWidth 64 extsBv = inLen - 4#64 :=
            BitVec.eq_of_toNat_eq (by rw [h2eTo, hblenTo]; omega)
          step_ops; rw [wpRoInd_jnz]
          refine ⟨fun ht => by
            exfalso; simp only [show (2 : BitVec 64) = 2#64 from rfl,
              show (4 : BitVec 64) = 4#64 from rfl] at ht
            exact (decide_eq_true_eq.mp ht) hbvEq, fun _ => ?_⟩
          refine ⟨⟨by decide, by decide, by decide⟩,
            fun pSeen bsSeen _ hbsSeenL hSeenRo ma hma done hdone => ?_⟩
          have hpop : ∀ (rc : BitVec 32) (m_end : Mem 64) (seen : List Nat),
              (SeenU16Arr pSeen seen ⋆ Eq m) m_end → Q (rc, ()) m → done (rc, ()) m_end :=
            fun rc m_end seen hme hQrc => by
              obtain ⟨mf, hmf, rfl⟩ :=
                pop_stack_1 (sep_mono (fun _ h => seenU16Arr_to_region h) hme)
              exact hdone (rc, ()) m_end ⟨m, hmf, by dsimp only [wpRoInd, Arg.val]; exact hQrc⟩
          have hma_at : (Eq (bsSeen.At pSeen) ⋆ Eq m) ma := by dsimp only [bytes] at hma; fperm hma
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep
            ftactic =>
              rename_i pk4 _ hpk4 hm4
              refine capture_mem (P := SeenU16Arr pSeen [] ⋆ Eq m)
                (sep_mono (fun _ heq =>
                  ⟨by decide, by simp, pk4, by omega, heq.symm, fun j hj => (by simp at hj)⟩) hm4)
                fun m0 hm0 => ?_
              clear hma hma_at
              let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (epos, nSeen, ()) mc =>
                epos.toNat ≤ msg.length ∧
                ∃ seen : List Nat, nSeen = BitVec.ofNat 64 seen.length ∧
                  (SeenU16Arr pSeen seen ⋆ Eq m) mc ∧
                  match parseEncryptedExtAux (msg.length - epos.toNat) hs.ch_exts_sent_mask
                      (c0ArrToByteList hs.alpn) hs.alpn_len.toNat msg epos.toNat seen with
                  | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                  | .ok () => EePostOk ro hsPtr hs bt cid? msg R m Q
              refine wpRoInd_loop_inv (ts := [i64, i64]) Inv
                (fun (epos, _, ()) _ => msg.length - epos.toNat) ?_ ?_
              · intro J hJ; dsimp only [wpRoInd, vals, Arg.val]
                exact hJ (6#64, 0#64, ()) m0
                  ⟨by rw [show (6#64 : BitVec 64).toNat = 6 from rfl]; omega, [], rfl, hm0, hrest⟩
              · rintro J ⟨epos, nSeen, ⟨⟩⟩ mc ⟨hepLe, seen, hnEq, hmc, hmatch⟩ ih
                simp only [Blocks.get]
                obtain ⟨hmc_disj, hbr_mc⟩ := ee_seen_disj_br hbsSeenL hSeenRo hdisj hbr hmc
                by_cases hlt : epos.toNat < msg.length
                · have hultT : BitVec.ult epos inLen = true := by simp [BitVec.ult, ← hml, hlt]
                  obtain ⟨f', hf'⟩ : ∃ f', msg.length - epos.toNat = f' + 1 :=
                    ⟨msg.length - epos.toNat - 1, by omega⟩
                  rw [hf'] at hmatch; unfold parseEncryptedExtAux at hmatch
                  rw [ite_eq_right (by omega : ¬ (epos.toNat ≥ msg.length))] at hmatch
                  step_ops; rw [wpRoInd_jnz]
                  refine ⟨fun _ => ?_, fun hf => by rw [hultT] at hf; cases hf⟩
                  have hep4To : (epos + 4#64).toNat = epos.toNat + 4 := by
                    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  step_ops; rw [wpRoInd_jnz]
                  by_cases h4gt : epos.toNat + 4 > msg.length
                  · rw [ite_eq_left h4gt] at hmatch
                    have hugtT : BitVec.ult inLen (epos + 4) = true := by
                      simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hep4To, ← hml, h4gt]
                    refine ⟨fun _ => ?_, fun hf => by rw [hugtT] at hf; cases hf⟩
                    step_ops; rw [wpRoInd_jump]; exact hpop (-50#32) mc seen hmc hmatch
                  · rw [ite_eq_right h4gt] at hmatch; dsimp only at hmatch
                    have hugtF : BitVec.ult inLen (epos + 4) = false := by
                      simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hep4To, ← hml]
                      omega
                    refine ⟨fun ht => (by rw [hugtF] at ht; cases ht), fun _ => ?_⟩
                    step_ops
                    refine wpRoInd_call_u16 hU16 hbr_mc (off := epos.toNat) (by omega) hmsgMax
                      (by simp [Arg.val]) ?_
                    step_ops
                    refine wpRoInd_call_u16 hU16 hbr_mc (off := epos.toNat + 2) (by omega) hmsgMax
                      (by dsimp only [Arg.val]; rw [BitVec.add_assoc]; apply congrArg (inPtr + ·)
                          exact BitVec.eq_of_toNat_eq (by
                            rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                              Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])) ?_
                    let etBv := hsReadU16At msg epos.toNat
                    let elBv := hsReadU16At msg (epos.toNat + 2)
                    have hetNat : etBv.toNat = hsReadU16Nat msg epos.toNat :=
                      hsReadU16At_toNat msg _
                    have helNat : elBv.toNat = hsReadU16Nat msg (epos.toNat + 2) :=
                      hsReadU16At_toNat msg _
                    have helZ : (BitVec.setWidth 64 elBv).toNat =
                        hsReadU16Nat msg (epos.toNat + 2) := by rw [bv16_zext64_toNat, helNat]
                    have helLt : hsReadU16Nat msg (epos.toNat + 2) < 65536 := helNat ▸ elBv.isLt
                    have he4elTo : ((epos + 4#64) + BitVec.setWidth 64 elBv).toNat =
                        epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) := by
                      rw [BitVec.toNat_add, hep4To, helZ, Nat.mod_eq_of_lt (by omega)]
                    step_ops; rw [wpRoInd_jnz]
                    by_cases helGt :
                        epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) > msg.length
                    · rw [ite_eq_left helGt] at hmatch
                      have hugt2 :
                          BitVec.ult inLen ((epos + 4) + BitVec.setWidth 64 elBv) = true := by
                        simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, he4elTo, ← hml,
                          helGt]
                      refine ⟨fun _ => ?_, fun hf => by rw [hugt2] at hf; cases hf⟩
                      step_ops; rw [wpRoInd_jump]; exact hpop (-50#32) mc seen hmc hmatch
                    · rw [ite_eq_right helGt] at hmatch
                      have hugt2F : BitVec.ult inLen ((epos + 4) + BitVec.setWidth 64 elBv) =
                          false := by
                        simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, he4elTo, ← hml]
                        omega
                      refine ⟨fun ht => (by rw [hugt2F] at ht; cases ht), fun _ => ?_⟩
                      refine wpRoInd_seen_dup_scan hnEq hmc
                        (fun hcont => by
                          rw [hetNat] at hcont; rw [ite_eq_left hcont] at hmatch
                          exact hpop (-47#32) mc seen hmc hmatch) fun hcontF => ?_
                      rw [hetNat] at hcontF
                      simp only [hcontF, Bool.false_eq_true, ↓reduceIte] at hmatch
                      let seen' := if seen.length < 16 then
                        seen ++ [hsReadU16Nat msg epos.toNat] else seen
                      refine wpRoInd_group1_rev (ts := [i64])
                        (fun (nSeen', ()) m2 => nSeen' = BitVec.ofNat 64 seen'.length ∧
                          (SeenU16Arr pSeen seen' ⋆ Eq m) m2) ?_ ?_
                      · rintro _ ⟨nSeen', ⟨⟩⟩ m2 ⟨hn'Eq, hm2⟩
                        simp only [Blocks.get]
                        refine wpRoInd_group1_rev (ts := []) (fun () m3 => m2 = m3 ∧
                          match parseEncryptedExtAux (msg.length - (epos.toNat + 4 +
                              hsReadU16Nat msg (epos.toNat + 2))) hs.ch_exts_sent_mask
                              (c0ArrToByteList hs.alpn) hs.alpn_len.toNat msg
                              (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)) seen' with
                          | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                          | .ok () => EePostOk ro hsPtr hs bt cid? msg R m Q) ?_ ?_
                        · rintro _ ⟨⟩ m3 ⟨rfl, hmatchNext⟩
                          simp only [Blocks.get]; step_ops; rw [wpRoInd_jump]
                          have hnextTo : ((epos + 4) + BitVec.setWidth 64 elBv).toNat =
                              epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) := by
                            simpa [show (4 : BitVec 64) = 4#64 from rfl] using he4elTo
                          refine ih ((epos + 4) + BitVec.setWidth 64 elBv, nSeen', ()) m2
                            (by dsimp only; rw [hnextTo]; omega)
                            ⟨by rw [hnextTo]; omega, seen', hn'Eq, hm2, ?_⟩
                          rw [hnextTo]; exact hmatchNext
                        · intro j3 hj3
                          obtain ⟨hm2_disj, hbr_m2⟩ :=
                            ee_seen_disj_br hbsSeenL hSeenRo hdisj hbr hm2
                          obtain ⟨_, R1, hm2_hs⟩ := ee_seen_hs_lift hm hm2
                          have hnextFuel := parseEncryptedExtAux_ge_fuel f'
                            (msg.length - (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)))
                            hs.ch_exts_sent_mask (c0ArrToByteList hs.alpn) hs.alpn_len.toNat msg
                            (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)) seen'
                            (by omega) (Nat.le_refl _)
                          have hjump3 : (match parseEncryptedExtAux f' hs.ch_exts_sent_mask
                                (c0ArrToByteList hs.alpn) hs.alpn_len.toNat msg
                                (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)) seen' with
                              | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                              | .ok () => EePostOk ro hsPtr hs bt cid? msg R m Q) → j3 () m2 :=
                            fun hmNext => hj3 () m2 ⟨rfl, by rw [← hnextFuel]; exact hmNext⟩
                          clear hdone; step_ops; rw [wpRoInd_jnz]
                          by_cases h0 : (hsReadU16Nat msg epos.toNat == 0) = true
                          · rw [ite_eq_left h0] at hmatch
                            have het0 : etBv = 0#16 :=
                              BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h0)
                            refine ⟨fun _ => ?_, fun hf => (by
                              exfalso; dsimp only [etBv] at het0; rw [het0] at hf
                              exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                            clear hm hmc hU16_4 hbr hbr_mc hj3
                            by_cases hm0 : (hs.ch_exts_sent_mask &&& 1#16) = 0#16
                            · rw [ite_eq_left hm0] at hmatch
                              have hm0' := (ee_mask_iff (k := 1) (by decide)).mpr hm0
                              sym => fsteps_nogrp; all_goals tactic => first
                                | exact hpop (-110#32) m2 seen' hm2 hmatch
                                | (exfalso; apply absurd hm0'; assumption)
                            · rw [ite_eq_right hm0] at hmatch
                              have hm0' := mt (ee_mask_iff (k := 1) (by decide)).mp hm0
                              by_cases hel0 : (hsReadU16Nat msg (epos.toNat + 2) != 0) = true
                              · rw [ite_eq_left hel0] at hmatch
                                sym => fsteps_nogrp; all_goals tactic => first
                                  | exact hpop (-50#32) m2 seen' hm2 hmatch
                                  | (exfalso; apply hm0'; assumption)
                                  | (exfalso; simp only [bne_iff_ne] at hel0;
                                     dsimp only [elBv] at helZ; rw [← helZ] at hel0; bv_omega)
                              · rw [ite_eq_right hel0] at hmatch
                                have helZ0 : BitVec.setWidth 64 elBv = 0#64 :=
                                  BitVec.eq_of_toNat_eq (by
                                    rw [helZ]; simp only [bne_iff_ne, Classical.not_not] at hel0
                                    exact hel0)
                                sym => fsteps_nogrp; all_goals tactic => first
                                  | exact hmatch | exact hjump3 hmatch
                                  | (exfalso; apply hm0'; assumption)
                                  | (exfalso; dsimp only [elBv] at helZ0; rw [helZ0] at *;
                                     bv_omega)
                          · rw [ite_eq_right h0] at hmatch
                            have hetNe0 : etBv ≠ 0#16 := fun h => h0 (by
                              simp only [beq_iff_eq, ← hetNat, h]; rfl)
                            refine ⟨fun ht => (by
                              exfalso; apply hetNe0; dsimp only [etBv]
                              have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                            rw [wpRoInd.eq_def]; rintro ⟨j3', ⟨⟩⟩ ⟨hj3', _⟩
                            have hjump3' :
                                (match parseEncryptedExtAux f' hs.ch_exts_sent_mask
                                    (c0ArrToByteList hs.alpn) hs.alpn_len.toNat msg
                                    (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)) seen' with
                                  | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                                  | .ok () => EePostOk ro hsPtr hs bt cid? msg R m Q) →
                                j3' () m2 := fun hmNext =>
                              hj3' () m2 (by dsimp only [wpRoInd, Arg.val]; exact hjump3 hmNext)
                            clear hj3 hj3'; step_ops; rw [wpRoInd_jnz]
                            by_cases ha : (hsReadU16Nat msg epos.toNat == 10) = true
                            · rw [ite_eq_left ha] at hmatch
                              have het10 : etBv = 10#16 :=
                                BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using ha)
                              refine ⟨fun _ => ?_, fun hf => (by
                                exfalso; dsimp only [etBv] at het10; rw [het10] at hf
                                exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                              clear hm hmc hU16_4 hbr hbr_mc
                              by_cases hma : (hs.ch_exts_sent_mask &&& 2#16) = 0#16
                              · rw [ite_eq_left hma] at hmatch
                                have hma' := (ee_mask_iff (k := 2) (by decide)).mpr hma
                                sym => fsteps_nogrp; all_goals tactic => first
                                  | exact hpop (-110#32) m2 seen' hm2 hmatch
                                  | (exfalso; apply absurd hma'; assumption)
                              · rw [ite_eq_right hma] at hmatch
                                have hma' := mt (ee_mask_iff (k := 2) (by decide)).mp hma
                                sym => fsteps_nogrp; all_goals tactic => first
                                  | exact hmatch | exact hjump3' hmatch
                                  | (exfalso; apply hma'; assumption)
                            · rw [ite_eq_right ha] at hmatch
                              have hetNe10 : etBv ≠ 10#16 := fun h => ha (by
                                simp only [beq_iff_eq, ← hetNat, h]; rfl)
                              refine ⟨fun ht => (by
                                exfalso; apply hetNe10; dsimp only [etBv]
                                have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                              step_ops; rw [wpRoInd_jnz]
                              by_cases h16 : (hsReadU16Nat msg epos.toNat == 16) = true
                              · rw [ite_eq_left h16] at hmatch
                                have het16 : etBv = 16#16 :=
                                  BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h16)
                                refine ⟨fun _ => ?_, fun hf => (by
                                  exfalso; dsimp only [etBv] at het16; rw [het16] at hf
                                  exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                                clear hm hmc hU16_4 hbr hbr_mc
                                by_cases hm16 : (hs.ch_exts_sent_mask &&& 8#16) = 0#16
                                · rw [ite_eq_left hm16] at hmatch
                                  have hm16' := (ee_mask_iff (k := 8) (by decide)).mpr hm16
                                  sym => fsteps_nogrp; all_goals tactic => first
                                    | exact hpop (-110#32) m2 seen' hm2 hmatch
                                    | (exfalso; apply absurd hm16'; assumption)
                                · rw [ite_eq_right hm16] at hmatch
                                  have hm16' := mt (ee_mask_iff (k := 8) (by decide)).mp hm16
                                  by_cases hel4 : hsReadU16Nat msg (epos.toNat + 2) < 4
                                  · rw [ite_eq_left hel4] at hmatch
                                    sym => fsteps_nogrp; all_goals tactic => first
                                      | exact hpop (-50#32) m2 seen' hm2 hmatch
                                      | (exfalso; apply hm16'; assumption)
                                      | (exfalso; dsimp only [elBv] at helZ;
                                         rw [← helZ] at hel4; bv_omega)
                                  · rw [ite_eq_right hel4] at hmatch
                                    let llBv := hsReadU16At msg (epos.toNat + 4)
                                    have hllNat : llBv.toNat =
                                        hsReadU16Nat msg (epos.toNat + 4) := hsReadU16At_toNat msg _
                                    have hllZ : (BitVec.setWidth 64 llBv).toNat =
                                        hsReadU16Nat msg (epos.toNat + 4) := by
                                      rw [bv16_zext64_toNat, hllNat]
                                    have hllLt : hsReadU16Nat msg (epos.toNat + 4) < 65536 :=
                                      hllNat ▸ llBv.isLt
                                    sym =>
                                      fsteps_nogrp
                                      all_goals (try (tactic => exfalso; first
                                        | (apply hm16'; assumption)
                                        | (dsimp only [elBv] at helZ; rw [← helZ] at hel4;
                                           bv_omega)))
                                      ftactic =>
                                        refine wpRoInd_call_u16 hU16 hbr_m2 (off := epos.toNat + 4)
                                          (by omega) hmsgMax (by
                                            dsimp only [Arg.val]; apply congrArg (inPtr + ·)
                                            exact BitVec.eq_of_toNat_eq (by
                                              rw [show (4 : BitVec 64) = 4#64 from rfl, hep4To,
                                                bv64_ofNat_toNat (by omega)])) ?_
                                        by_cases hllBad :
                                            2 + hsReadU16Nat msg (epos.toNat + 4) ≠
                                              hsReadU16Nat msg (epos.toNat + 2) ∨
                                            hsReadU16Nat msg (epos.toNat + 4) < 2
                                        · rw [ite_eq_left hllBad] at hmatch
                                          sym => fsteps_nogrp; all_goals tactic => first
                                            | exact hpop (-50#32) m2 seen' hm2 hmatch
                                            | (exfalso; dsimp only [llBv, elBv] at hllZ helZ;
                                               rcases hllBad with hne | hlt2
                                               · apply hne; rw [← hllZ, ← helZ]; bv_omega
                                               · rw [← hllZ] at hlt2; bv_omega)
                                        · rw [ite_eq_right hllBad] at hmatch
                                          have hllEq :
                                              2 + hsReadU16Nat msg (epos.toNat + 4) =
                                                hsReadU16Nat msg (epos.toNat + 2) ∧
                                              2 ≤ hsReadU16Nat msg (epos.toNat + 4) :=
                                            ⟨Classical.byContradiction (fun h => hllBad (Or.inl h)),
                                             Nat.le_of_not_lt (fun h => hllBad (Or.inr h))⟩
                                          let plenByte := msg.getD (epos.toNat + 4 + 2) 0
                                          have hplenZ :
                                              (BitVec.setWidth 64 plenByte.toBitVec).toNat =
                                                plenByte.toNat := by
                                            rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
                                          have hplenLt : plenByte.toNat < 256 :=
                                            plenByte.toBitVec.isLt
                                          sym =>
                                            fsteps_nogrp
                                            all_goals (try (tactic =>
                                              exfalso
                                              dsimp only [llBv, elBv] at hllZ helZ
                                              rw [← hllZ, ← helZ] at hllEq; bv_omega))
                                            ftactic =>
                                              rw [wpRoInd_load]; dsimp only [Arg.val]
                                              have hldPlen : loadVal (roLoadMem ro.mem m2) i8
                                                  (inPtr + (epos + 4 + 2)) =
                                                  some plenByte.toBitVec :=
                                                ee_alpn_load_plen hmsgMax hmsgLe hep4To (by omega)
                                                  hbr_m2
                                              refine ⟨_, hldPlen, ?_⟩
                                              by_cases hplBad :
                                                  (plenByte.toNat == 0 ||
                                                    1 + plenByte.toNat !=
                                                      hsReadU16Nat msg (epos.toNat + 4)) = true
                                              · rw [ite_eq_left hplBad] at hmatch
                                                sym => fsteps_nogrp; all_goals tactic => first
                                                  | exact hpop (-50#32) m2 seen' hm2 hmatch
                                                  | (exfalso; dsimp only [llBv] at hllZ;
                                                     simp only [Bool.or_eq_true, beq_iff_eq,
                                                       bne_iff_ne] at hplBad
                                                     rcases hplBad with hp0 | hpne
                                                     · rw [← hplenZ] at hp0; bv_omega
                                                     · apply hpne; rw [← hplenZ, ← hllZ]; bv_omega)
                                              · rw [ite_eq_right hplBad] at hmatch
                                                have hplOk : plenByte.toNat ≠ 0 ∧
                                                    1 + plenByte.toNat =
                                                      hsReadU16Nat msg (epos.toNat + 4) := by
                                                  simp only [Bool.or_eq_true, beq_iff_eq,
                                                    bne_iff_ne, not_or, Classical.not_not] at hplBad
                                                  exact hplBad
                                                have hAlpnCall := ee_alpn_call hAlpn halpnLe
                                                  hmsgMax hmsgLe hep4To
                                                  (by dsimp only [plenByte] at hplOk; omega)
                                                  hm2_hs hbr_m2
                                                sym =>
                                                  fsteps_nogrp
                                                  all_goals (try (tactic =>
                                                    exfalso
                                                    dsimp only [llBv] at hllZ
                                                    rw [← hplenZ, ← hllZ] at hplOk; bv_omega))
                                                  fcall! hAlpnCall
                                                  ftactic =>
                                                    cases halp : alpnContainsPure
                                                        (c0ArrToByteList hs.alpn) hs.alpn_len.toNat
                                                        ((msg.drop (epos.toNat + 4 + 3)).take
                                                          plenByte.toNat) with
                                                    | false =>
                                                      rw [ite_eq_right (by decide)]
                                                      dsimp only [plenByte] at halp
                                                      simp only [halp, Bool.not_false,
                                                        ↓reduceIte] at hmatch
                                                      sym => fsteps_nogrp; all_goals tactic => first
                                                        | exact hpop (-47#32) m2 seen' hm2 hmatch
                                                        | (exfalso; bv_omega)
                                                    | true =>
                                                      rw [ite_eq_left rfl]
                                                      dsimp only [plenByte] at halp
                                                      simp only [halp, Bool.not_true,
                                                        Bool.false_eq_true, ↓reduceIte] at hmatch
                                                      sym => fsteps_nogrp; all_goals tactic => first
                                                        | exact hmatch | exact hjump3' hmatch
                                                        | (exfalso; bv_omega)
                              · rw [ite_eq_right h16] at hmatch
                                have hetNe16 : etBv ≠ 16#16 := fun h => h16 (by
                                  simp only [beq_iff_eq, ← hetNat, h]; rfl)
                                refine ⟨fun ht => (by
                                  exfalso; apply hetNe16; dsimp only [etBv]
                                  have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                                step_ops; rw [wpRoInd_jump]
                                exact hpop (-110#32) m2 seen' hm2 hmatch
                      · intro j2 hj2
                        refine wpRoInd_seen_push (etBv := etBv) hnEq hmc fun nSeen' m2 h => ?_
                        exact hj2 (nSeen', ()) m2 (by dsimp only [seen']; rw [← hetNat]; exact h)
                · have hepEq : epos.toNat = msg.length := by omega
                  have hultF : BitVec.ult epos inLen = false := by simp [BitVec.ult, ← hml, hepEq]
                  rw [hepEq, Nat.sub_self] at hmatch; unfold parseEncryptedExtAux at hmatch
                  rw [ite_eq_right (by omega : ¬ (msg.length < msg.length))] at hmatch
                  step_ops; rw [wpRoInd_jnz]
                  refine ⟨fun ht => (by rw [hultF] at ht; cases ht), fun _ => ?_⟩
                  dsimp only [EePostOk] at hmatch
                  by_cases herr : bt.err = true
                  · rw [ite_eq_left herr] at hmatch; step_ops
                    refine wpRoInd_call_m hTrUpd ?_
                    dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                    rw [show (48 : BitVec 64) = 48#64 from rfl]
                    refine ⟨bt, cid?, hs.transcript.buffer,
                      (if bt.md?.isNone then TranscriptBufMem hs.transcript.buffer bt else emp) ⋆
                        hsFieldFrame hs hsPtr 48 248 (region pSeen 32 ⋆ R), ?_⟩
                    rw [ite_eq_left herr]
                    refine ⟨hsWithTranscriptMem_focus_tr (ee_seen_hs_lift hm hmc).1, ?_⟩
                    step_ops; rw [wpRoInd_jnz]
                    refine ⟨fun ht => (by cases ht), fun _ => ?_⟩
                    step_ops; rw [wpRoInd_jump]; exact hpop (-80#32) mc seen hmc hmatch
                  · refine wpRoInd_tr_upd_set_state_pop hTrUpd hml hmc_disj
                      (ee_seen_hs_lift hm hmc).1 (ee_tr_fb hfb)
                      (fun r m_out ⟨m', hm', hQ⟩ => hdone r m_out ⟨m', hm', by
                        dsimp only [wpRoInd, Arg.val]; exact hQ⟩) ?_
                    rw [ite_eq_right herr] at hmatch ⊢
                    cases hmd : bt.md? with
                    | some h => rw [hmd] at hmatch; exact hmatch
                    | none =>
                      have hcidNone : cid? = none := by
                        obtain ⟨htr, _⟩ := hsWithTranscriptMem_to_hs hm
                        unfold TranscriptStructMem at htr; rw [hmd] at htr; exact htr.2.2.1
                      subst hcidNone; rw [hmd] at hmatch; exact hmatch

#assert_std3 hs_step_encrypted_ext_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
