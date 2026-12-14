/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Record
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.TailrecLoopSyntax
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Verification of `bssl_tls_open_record` Core & Unpad (`Proofs.RecordOpen`)

Core pure specification, branchless reverse-unpadding loop verification, and post-AEAD helpers for
`bssl_tls_open_record` (`ssl/tls_record.cc:115-260`) in `BoringSsl.Record` (see companion module
`Proofs.RecordOpenCt` for headline `bssl_tls_open_record_wp`, constant-time proofs, and witnesses):
1. Branchless bitwise reverse-unpadding equivalence (`bsslUnpadBitwiseStep`,
   `bsslUnpadBitwiseScan_eq_tls13UnpadScanBssl`, `wpRoInd_bssl_unpad_rev_loop`) matching
   `Spec.tls13UnpadScanBssl` and `Tls13.tls13UnpadInnerPlaintext`.
2. Pure `bsslOpenOutcome` refinement bridges to `Spec.tlsRecordOpenBssl` and
   `Spec.tlsRecordOpenBsslWire`.
3. Shared `bsslTlsOpenRecordSpec`, pre-AEAD helpers, and post-AEAD / post-unpad WP helpers
   (`bssl_tls_open_record_post_unpad_wp`, `bssl_tls_open_record_post_openv_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Types LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.Proofs.Base LeanQbe.T.Examples.BoringSsl.Proofs.Record
open scoped LeanQbe.T.FC

/-! ## 1. Pure Branchless Bitwise Reverse-Unpadding & `bsslOpenOutcome` Refinement -/

public section

/-- Single branchless bitwise step matching `bssl_tls_open_record` (`Record.lean:242-248`). -/
@[expose] public def bsslUnpadBitwiseStep (found foundIdx : BitVec 64) (foundType : BitVec 8)
    (idx : BitVec 64) (b : BitVec 8) : BitVec 64 × BitVec 64 × BitVec 8 :=
  let bv : BitVec 64 := BitVec.setWidth 64 b
  let nz : BitVec 64 := (bv ||| (0#64 - bv)) >>> 63
  let mask : BitVec 64 := 0#64 - (nz &&& (found ^^^ 1#64))
  (found ||| nz, (foundIdx &&& ~~~mask) ||| (idx &&& mask),
   BitVec.setWidth 8 ((BitVec.setWidth 64 foundType &&& ~~~mask) ||| (bv &&& mask)))

/-- Full branchless reverse-unpadding loop visiting `rem - 1` down to `0`. -/
@[expose] public def bsslUnpadBitwiseLoop (inner : List UInt8) :
    Nat → BitVec 64 × BitVec 64 × BitVec 8 → BitVec 64 × BitVec 64 × BitVec 8
  | 0, st => st
  | rem + 1, (f, fi, ft) => bsslUnpadBitwiseLoop inner rem
      (bsslUnpadBitwiseStep f fi ft (BitVec.ofNat 64 rem) (inner.getD rem 0).toBitVec)

/-- Option-valued wrapper of `bsslUnpadBitwiseLoop` matching `Spec.tls13UnpadScanBssl`. -/
@[expose] public def bsslUnpadBitwiseScan (inner : List UInt8) : Option (List UInt8 × UInt8) :=
  let (f, fi, ft) := bsslUnpadBitwiseLoop inner inner.length (0#64, 0#64, 0#8)
  if f != 0#64 then some (inner.take fi.toNat, UInt8.ofBitVec ft) else none

/-- Encode `Tls13.tls13UnpadScanStep` state `(Bool × Nat × UInt8)` into machine registers. -/
@[expose] public def encodeUnpadState (st : Bool × Nat × UInt8) :
    BitVec 64 × BitVec 64 × BitVec 8 :=
  (if st.1 then 1#64 else 0#64, BitVec.ofNat 64 st.2.1, st.2.2.toBitVec)

/-- Pure outcome of `bssl_tls_open_record` matching `Record.lean:191-266` line-for-line. -/
@[expose] public noncomputable def bsslOpenOutcome (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) : List UInt8 → RecordOpenResult
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if rest.length != wireLen then .err sslAdDecodeError
    else if b1 != 0x03 || b2 != 0x03 then .err sslAdProtocolVersion
    else if wireLen > bsslMaxEncryptedLen then .err sslAdRecordOverflow
    else if seq == 0xffffffffffffffff then .err sslAdInternalError
    else if wireLen < 16 then .err sslAdBadRecordMac
    else
      match tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq) [b0, b1, b2, b3, b4] rest with
      | none => .err sslAdBadRecordMac
      | some inner =>
        if wireLen - 16 > tls13MaxInnerPlainLen then .err sslAdRecordOverflow
        else if b0 != ssl3RtApplicationData then .err sslAdDecodeError
        else match tls13UnpadScanBssl inner with
          | none => .err sslAdDecryptError
          | some (content, ctype) =>
            if ctype == ssl3RtChangeCipherSpec then .err sslAdUnexpectedMessage
            else if (ctype == ssl3RtAlert || ctype == ssl3RtHandshake) && content.isEmpty then
              .err sslAdUnexpectedMessage
            else .ok content ctype
  | _ => .err sslAdDecodeError

private theorem bv8_zext64_eq_zero_iff (b : BitVec 8) :
    (BitVec.setWidth 64 b = 0#64) ↔ (b = 0#8) :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
      have ht := congrArg BitVec.toNat h; rwa [bv_zext_toNat (by decide)] at ht),
   fun h => by subst h; decide⟩

private theorem bv8_trunc_zext64 (b : BitVec 8) : BitVec.setWidth 8 (BitVec.setWidth 64 b) = b :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, bv_zext_toNat (by decide), Nat.mod_eq_of_lt b.isLt])

private theorem bv64_mask_zero_select (a b : BitVec 64) :
    (a &&& ~~~(0#64 - 0#64)) ||| (b &&& (0#64 - 0#64)) = a := by
  rw [show (0#64 - 0#64 : BitVec 64) = 0#64 by decide,
    show ~~~(0#64 : BitVec 64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

private theorem bv64_mask_one_select (a b : BitVec 64) :
    (a &&& ~~~(0#64 - 1#64)) ||| (b &&& (0#64 - 1#64)) = b := by
  rw [show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 by decide,
    show ~~~(BitVec.allOnes 64) = 0#64 by decide,
    BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

/-- Exact single-step equivalence between `bsslUnpadBitwiseStep` and `Tls13.tls13UnpadScanStep`. -/
public theorem bsslUnpadBitwiseStep_eq_scanStep (st : Bool × Nat × UInt8) (idx : Nat) (b : UInt8) :
    let (f, fi, ft) := encodeUnpadState st
    bsslUnpadBitwiseStep f fi ft (BitVec.ofNat 64 idx) b.toBitVec =
      encodeUnpadState (Tls13.tls13UnpadScanStep st idx b) := by
  rcases st with ⟨found, pos, ct⟩
  dsimp only [encodeUnpadState, bsslUnpadBitwiseStep, Tls13.tls13UnpadScanStep]
  rw [bv64_ct_nz_indicator]
  by_cases hb : b = 0
  · subst hb
    rw [show BitVec.setWidth 64 (0 : UInt8).toBitVec = 0#64 by decide, ite_eq_left rfl,
      show ((0 : UInt8) != 0) = false from rfl]
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false, Bool.or_false]
      rw [show (0#64 : BitVec 64) &&& (0#64 ^^^ 1#64) = 0#64 by decide,
        show (0#64 : BitVec 64) ||| 0#64 = 0#64 by decide,
        bv64_mask_zero_select, bv64_mask_zero_select, bv8_trunc_zext64]
    · simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true]
      rw [show (0#64 : BitVec 64) &&& (1#64 ^^^ 1#64) = 0#64 by decide,
        show (1#64 : BitVec 64) ||| 0#64 = 1#64 by decide,
        bv64_mask_zero_select, bv64_mask_zero_select, bv8_trunc_zext64]
  · have hbvNe : BitVec.setWidth 64 b.toBitVec ≠ 0#64 := fun h =>
      hb (UInt8.eq_of_toBitVec_eq ((bv8_zext64_eq_zero_iff b.toBitVec).mp h))
    rw [ite_eq_right hbvNe, show (b != 0) = true by simp [bne, beq_false_of_ne hb]]
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_or]
      rw [show (1#64 : BitVec 64) &&& (0#64 ^^^ 1#64) = 1#64 by decide,
        show (0#64 : BitVec 64) ||| 1#64 = 1#64 by decide,
        bv64_mask_one_select, bv64_mask_one_select, bv8_trunc_zext64]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_or, Bool.false_eq_true]
      rw [show (1#64 : BitVec 64) &&& (1#64 ^^^ 1#64) = 0#64 by decide,
        show (1#64 : BitVec 64) ||| 1#64 = 1#64 by decide,
        bv64_mask_zero_select, bv64_mask_zero_select, bv8_trunc_zext64]

/-- Exact loop equivalence between `bsslUnpadBitwiseLoop` and `Tls13.tls13UnpadRevLoop`. -/
public theorem bsslUnpadBitwiseLoop_eq_revLoop (inner : List UInt8) :
    ∀ (rem : Nat) (st : Bool × Nat × UInt8),
      bsslUnpadBitwiseLoop inner rem (encodeUnpadState st) =
        encodeUnpadState (Tls13.tls13UnpadRevLoop inner rem st)
  | 0, _ => rfl
  | rem + 1, st => by
      dsimp only [bsslUnpadBitwiseLoop, Tls13.tls13UnpadRevLoop]
      have hstep := bsslUnpadBitwiseStep_eq_scanStep st rem (inner.getD rem 0)
      dsimp only at hstep; rw [hstep]; exact bsslUnpadBitwiseLoop_eq_revLoop inner rem _

/-- Upper bound on the found index produced by `Tls13.tls13UnpadRevLoop`. -/
public theorem tls13UnpadRevLoop_pos_lt (inner : List UInt8) :
    ∀ (rem : Nat) (st : Bool × Nat × UInt8),
      (st.1 = true → st.2.1 < inner.length) → rem ≤ inner.length →
      let res := Tls13.tls13UnpadRevLoop inner rem st
      res.1 = true → res.2.1 < inner.length
  | 0, _, hst, _, hr => hst hr
  | rem + 1, ⟨found, pos, ct⟩, hst, hle, hr => by
      dsimp only [Tls13.tls13UnpadRevLoop] at hr ⊢
      refine tls13UnpadRevLoop_pos_lt inner rem _ ?_ (by omega) hr
      dsimp only [Tls13.tls13UnpadScanStep]; intro h1
      cases found
      · simp only [Bool.not_false, Bool.true_and, Bool.false_or] at h1 ⊢; rw [h1]; simp; omega
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hst rfl

/-- Exact equivalence of `bsslUnpadBitwiseScan` with `Spec.tls13UnpadScanBssl` and
`Tls13.tls13UnpadInnerPlaintext` for all buffers fitting in `2^64`. -/
public theorem bsslUnpadBitwiseScan_eq_tls13UnpadScanBssl (inner : List UInt8)
    (hlen : inner.length < 2 ^ 64) :
    bsslUnpadBitwiseScan inner = Spec.tls13UnpadScanBssl inner ∧
    bsslUnpadBitwiseScan inner = Tls13.tls13UnpadInnerPlaintext inner := by
  have hloop := bsslUnpadBitwiseLoop_eq_revLoop inner inner.length (false, 0, 0)
  have hlt := tls13UnpadRevLoop_pos_lt inner inner.length (false, 0, 0)
    (fun h => absurd h (by decide)) (Nat.le_refl _)
  have h1 : bsslUnpadBitwiseScan inner = Spec.tls13UnpadScanBssl inner := by
    dsimp only [bsslUnpadBitwiseScan, Spec.tls13UnpadScanBssl, Tls13.tls13UnpadScanCT]
    change (let (f, fi, ft) :=
              bsslUnpadBitwiseLoop inner inner.length (encodeUnpadState (false, 0, 0))
            if f != 0#64 then some (inner.take fi.toNat, UInt8.ofBitVec ft) else none) = _
    rw [hloop]
    rcases hrev : Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) with ⟨f, pos, ct⟩
    rw [hrev] at hlt
    cases f
    · rfl
    · have hposLt : pos < inner.length := hlt rfl
      have hpos64 : (BitVec.ofNat 64 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hct : UInt8.ofBitVec ct.toBitVec = ct := by cases ct; rfl
      dsimp only [encodeUnpadState]; rw [hpos64, hct]; rfl
  exact ⟨h1, h1.trans (Spec.tls13UnpadScanBssl_eq_unpad inner)⟩

/-- `Tls13.tls13AeadOpen` preserves exact length `inner.length = ctTag.length - 16`. -/
public theorem tls13AeadOpen_length (c : Tls13Cipher) (key iv12 aad ctTag inner : List UInt8)
    (h : Tls13.tls13AeadOpen c key iv12 aad ctTag = some inner) :
    inner.length = ctTag.length - 16 := by
  dsimp only [Tls13.tls13AeadOpen] at h; split at h
  · cases h
  · have hctL : (ctTag.take (ctTag.length - 16)).length = ctTag.length - 16 :=
      List.length_take_of_le (Nat.sub_le _ _)
    cases c <;> dsimp only [AesGcm.aes128GcmOpen, AesGcm.aes256GcmOpen,
      ChaChaPoly.aead_chacha20_poly1305_open] at h
    · split at h
      · cases h; rw [AesGcm.gctrWithRks_length, hctL]
      · cases h
    · split at h
      · cases h; rw [AesGcm.gctrWithRks_length, hctL]
      · cases h
    · split at h
      · split at h
        · cases h; rw [ChaChaPoly.chacha20_xor_length, hctL]
        · cases h
      · cases h

/-- `bsslOpenOutcome` equals `Spec.tlsRecordOpenBssl` on outer-`0x17` records
with `17 ≤ wireLen ≤ 16640`. -/
public theorem bsslOpenOutcome_eq_tlsRecordOpenBssl (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b3 b4 : UInt8) (rest : List UInt8)
    (hlen : rest.length = b3.toNat * 256 + b4.toNat)
    (hge : 17 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16640) :
    bsslOpenOutcome c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
      Spec.tlsRecordOpenBssl c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) := by
  dsimp only [bsslOpenOutcome, Spec.tlsRecordOpenBssl]
  have hmaxEq : UInt64.ofNat (2 ^ 64 - 1) = (0xffffffffffffffff : UInt64) := by decide
  simp only [show (rest.length != b3.toNat * 256 + b4.toNat) = false by simp [hlen],
    show ¬ (b3.toNat * 256 + b4.toNat > Spec.bsslMaxEncryptedLen) by
      dsimp only [Spec.bsslMaxEncryptedLen]; omega,
    show ¬ (b3.toNat * 256 + b4.toNat > Spec.tls13MaxWireCipherLen) by
      dsimp only [Spec.tls13MaxWireCipherLen]; omega,
    show ¬ (b3.toNat * 256 + b4.toNat < 16) by omega,
    show ¬ (b3.toNat * 256 + b4.toNat < 17) by omega, hmaxEq, Spec.ssl3RtApplicationData,
    bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · cases hopen : Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv seq)
        [23, 3, 3, b3, b4] rest with
    | none => rfl
    | some inner =>
      dsimp only
      have hinL : inner.length = b3.toNat * 256 + b4.toNat - 16 := by
        rw [tls13AeadOpen_length c _ _ _ _ _ hopen, hlen]
      simp only [hinL, Spec.tls13UnpadScanBssl_eq_unpad]; rfl

/-- `bsslOpenOutcome` equals `Spec.tlsRecordOpenBsslWire` on outer-`0x17` records
with `16 ≤ wireLen ≤ 16401` (`innerLen ≤ 16385`). -/
public theorem bsslOpenOutcome_eq_tlsRecordOpenBsslWire (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (b3 b4 : UInt8) (rest : List UInt8)
    (hlen : rest.length = b3.toNat * 256 + b4.toNat)
    (hge : 16 ≤ b3.toNat * 256 + b4.toNat) (hle : b3.toNat * 256 + b4.toNat ≤ 16401) :
    bsslOpenOutcome c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
      Spec.tlsRecordOpenBsslWire c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) := by
  dsimp only [bsslOpenOutcome, Spec.tlsRecordOpenBsslWire]
  have hmaxEq : UInt64.ofNat (2 ^ 64 - 1) = (0xffffffffffffffff : UInt64) := by decide
  simp only [show (rest.length != b3.toNat * 256 + b4.toNat) = false by simp [hlen],
    show ¬ (b3.toNat * 256 + b4.toNat > Spec.bsslMaxEncryptedLen) by
      dsimp only [Spec.bsslMaxEncryptedLen]; omega,
    show ¬ (5 + (b3.toNat * 256 + b4.toNat) > Spec.tls13MaxWireCipherLen) by
      dsimp only [Spec.tls13MaxWireCipherLen]; omega,
    show ¬ (b3.toNat * 256 + b4.toNat < 16) by omega,
    show ¬ (b3.toNat * 256 + b4.toNat - 16 > Spec.tls13MaxInnerPlainLen) by
      dsimp only [Spec.tls13MaxInnerPlainLen]; omega,
    hmaxEq, Spec.ssl3RtApplicationData, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, decide_false]
  split
  · rfl
  · cases Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv seq)
        [23, 3, 3, b3, b4] rest <;> rfl

/-- Any record accepted by `bsslOpenOutcome` unconditionally satisfies BOTH
`Spec.tlsRecordOpenBssl` and `Spec.tlsRecordOpenBsslWire` with `.ok content ctype`. -/
public theorem bsslOpenOutcome_ok_implies_specs (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (recBs content : List UInt8) (ctype : UInt8)
    (hok : bsslOpenOutcome c keys seq recBs = .ok content ctype) :
    Spec.tlsRecordOpenBssl c keys seq recBs = .ok content ctype ∧
    Spec.tlsRecordOpenBsslWire c keys seq recBs = .ok content ctype := by
  rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · cases hok
  · cases hok
  · cases hok
  · cases hok
  · cases hok
  dsimp only [bsslOpenOutcome] at hok
  by_cases hlen : (rest.length != b3.toNat * 256 + b4.toNat) = true
  · rw [ite_eq_left hlen] at hok; cases hok
  rw [ite_eq_right hlen] at hok
  by_cases hver : (b1 != 0x03 || b2 != 0x03) = true
  · rw [ite_eq_left hver] at hok; cases hok
  rw [ite_eq_right hver] at hok
  by_cases hovf : b3.toNat * 256 + b4.toNat > Spec.bsslMaxEncryptedLen
  · rw [ite_eq_left hovf] at hok; cases hok
  rw [ite_eq_right hovf] at hok
  by_cases hseq : (seq == 0xffffffffffffffff) = true
  · rw [ite_eq_left hseq] at hok; cases hok
  rw [ite_eq_right hseq] at hok
  by_cases h16 : b3.toNat * 256 + b4.toNat < 16
  · rw [ite_eq_left h16] at hok; cases hok
  rw [ite_eq_right h16] at hok
  cases hopen : Tls13.tls13AeadOpen c keys.key (Tls13.tls13RecordNonce keys.iv seq)
      [b0, b1, b2, b3, b4] rest with
  | none => rw [hopen] at hok; cases hok
  | some inner =>
    rw [hopen] at hok; dsimp only at hok
    by_cases hinOvf : b3.toNat * 256 + b4.toNat - 16 > Spec.tls13MaxInnerPlainLen
    · rw [ite_eq_left hinOvf] at hok; cases hok
    rw [ite_eq_right hinOvf] at hok
    by_cases hb0 : (b0 != Spec.ssl3RtApplicationData) = true
    · rw [ite_eq_left hb0] at hok; cases hok
    rw [ite_eq_right hb0] at hok
    have hb0Eq : b0 = 0x17 := by
      simp only [bne_iff_ne, ne_eq, Classical.not_not, Spec.ssl3RtApplicationData] at hb0; exact hb0
    have hb12 : b1 = 0x03 ∧ b2 = 0x03 := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hver; exact hver
    have hrestL : rest.length = b3.toNat * 256 + b4.toNat := by
      simp only [bne_iff_ne, ne_eq, Classical.not_not] at hlen; exact hlen
    have hinL : inner.length = b3.toNat * 256 + b4.toNat - 16 := by
      rw [tls13AeadOpen_length c _ _ _ _ _ hopen, hrestL]
    have h17 : 17 ≤ b3.toNat * 256 + b4.toNat := by
      cases inner with | nil => cases hok | cons _ _ => simp only [List.length_cons] at hinL; omega
    have hle16401 : b3.toNat * 256 + b4.toNat ≤ 16401 := by
      dsimp only [Spec.tls13MaxInnerPlainLen] at hinOvf; omega
    subst hb0Eq; rcases hb12 with ⟨rfl, rfl⟩
    have hokFull : bsslOpenOutcome c keys seq (0x17 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) =
        .ok content ctype := by
      dsimp only [bsslOpenOutcome]
      rw [ite_eq_right hlen, ite_eq_right hver, ite_eq_right hovf, ite_eq_right hseq,
        ite_eq_right h16, hopen]; dsimp only
      rw [ite_eq_right hinOvf, ite_eq_right hb0]; exact hok
    exact ⟨by rw [← bsslOpenOutcome_eq_tlsRecordOpenBssl c keys seq b3 b4 rest hrestL h17
                (by omega)]; exact hokFull,
           by rw [← bsslOpenOutcome_eq_tlsRecordOpenBsslWire c keys seq b3 b4 rest hrestL
                (by omega) hle16401]; exact hokFull⟩

end

/-! ## 2. Exact Reverse-Unpadding Loop AST & `wpRoInd` Discharge -/

public section

/-- Single-block body of the constant-time reverse-unpadding loop in `bssl_tls_open_record_body`. -/
@[expose] public def bsslUnpadRevLoopBody {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (innerBuf innerLen : V i64) (k : V i64 → V i64 → V i8 → Expr V L rs)
    (J : L [i64, i64, i8, i64]) (p79 : Tup V [i64, i64, i8, i64]) : Expr V L rs :=
  .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
          args := (.var p79.2.2.2.1, .var innerLen, ()) } fun p80 =>
  .jnz (.var p80.1)
    (.let_ { sig := [i64, i64], code := .sub i64, args := (.var innerLen, .imm 1, ()) } fun pa =>
     .let_ { sig := [i64, i64], code := .sub i64, args := (.var pa.1, .var p79.2.2.2.1, ()) }
       fun pb =>
     .let_ { sig := [i64, i64], code := .add i64, args := (.var innerBuf, .var pb.1, ()) }
       fun p81 =>
     .load i8 (.var p81.1) fun ld =>
     .let_ { sig := [i8], code := .zext 8 64, args := (.var ld, ()) } fun p82 =>
     .let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var p82.1, ()) } fun p83 =>
     .let_ { sig := [i64, i64], code := .or i64, args := (.var p82.1, .var p83.1, ()) } fun p84 =>
     .let_ { sig := [i32], code := .sext 32 64, args := (.imm 63, ()) } fun p85 =>
     .let_ { sig := [i64, i64], code := .lshr i64, args := (.var p84.1, .var p85.1, ()) } fun p86 =>
     .let_ { sig := [i64, i64], code := .xor i64, args := (.var p79.1, .imm 1, ()) } fun p87 =>
     .let_ { sig := [i64, i64], code := .and i64, args := (.var p86.1, .var p87.1, ()) } fun p88 =>
     .let_ { sig := [i64, i64], code := .sub i64, args := (.imm 0, .var p88.1, ()) } fun p89 =>
     .let_ { sig := [i64], code := .not i64, args := (.var p89.1, ()) } fun p90 =>
     .let_ { sig := [i64, i64], code := .and i64, args := (.var p79.2.1, .var p90.1, ()) }
       fun p91 =>
     .let_ { sig := [i64, i64], code := .and i64, args := (.var pb.1, .var p89.1, ()) } fun pc =>
     .let_ { sig := [i64, i64], code := .or i64, args := (.var p91.1, .var pc.1, ()) } fun pd =>
     .let_ { sig := [i8], code := .zext 8 64, args := (.var p79.2.2.1, ()) } fun p92 =>
     .let_ { sig := [i64], code := .not i64, args := (.var p89.1, ()) } fun p93 =>
     .let_ { sig := [i64, i64], code := .and i64, args := (.var p92.1, .var p93.1, ()) } fun p94 =>
     .let_ { sig := [i64, i64], code := .and i64, args := (.var p82.1, .var p89.1, ()) } fun p95 =>
     .let_ { sig := [i64, i64], code := .or i64, args := (.var p94.1, .var p95.1, ()) } fun p96 =>
     .let_ { sig := [i64], code := .trunc 64 8, args := (.var p96.1, ()) } fun p97 =>
     .let_ { sig := [i64, i64], code := .or i64, args := (.var p79.1, .var p86.1, ()) } fun p98 =>
     .let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun p99 =>
     .let_ { sig := [i64, i64], code := .add i64, args := (.var p79.2.2.2.1, .var p99.1, ()) }
       fun p100 =>
     .jump J (.var p98.1, .var pd.1, .var p97.1, .var p100.1, ()))
    (k p79.1 p79.2.1 p79.2.2.1)

/-- Exact PHOAS AST of the constant-time reverse-unpadding loop inside `bssl_tls_open_record_body`
(`Record.lean:236-249`), parameterized by `(innerBuf, innerLen)` and post-loop continuation `k`. -/
@[expose] public def bsslUnpadRevLoopExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (innerBuf innerLen : V i64) (k : V i64 → V i64 → V i8 → Expr V L rs) : Expr V L rs :=
  .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p77 =>
  .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p78 =>
  loop1 (bsslUnpadRevLoopBody innerBuf innerLen k)
    (fun J => .jump J (.imm 0, .imm 0, .var p77.1, .var p78.1, ()))

public theorem sext64_63_mod64 : (BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64 = 63 := by
  decide

public theorem list_getD_eq_getElem' {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

@[expose] public def unpadStAt (inner : List UInt8) (rev : Nat) : Bool × Nat × UInt8 :=
  Nat.rec (false, 0, 0) (fun r acc =>
    let idx := inner.length - 1 - r
    Tls13.tls13UnpadScanStep acc idx (inner.getD idx 0)) rev

public theorem unpadStAt_shift (inner : List UInt8) :
    ∀ rev, rev ≤ inner.length →
      Tls13.tls13UnpadRevLoop inner (inner.length - rev) (unpadStAt inner rev) =
        Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0)
  | 0, _ => rfl
  | r + 1, hrev => by
      have hprev := unpadStAt_shift inner r (by omega)
      rw [show inner.length - r = (inner.length - (r + 1)) + 1 by omega] at hprev
      simpa [unpadStAt, Tls13.tls13UnpadRevLoop,
        show inner.length - 1 - r = inner.length - (r + 1) by omega] using hprev

public theorem unpad_rev_step {inner : List UInt8} {innerLen rev f fi : BitVec 64} {ft : BitVec 8}
    (hlen : inner.length = innerLen.toNat) (hrevLt : rev.toNat < innerLen.toNat)
    (hstEq : (f, fi, ft) = encodeUnpadState (unpadStAt inner rev.toNat)) :
    let idx := innerLen - (1 : BitVec 64) - rev
    let b := (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec
    idx = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) ∧
    (rev + BitVec.signExtend 64 (1 : BitVec 32)).toNat = rev.toNat + 1 ∧
    bsslUnpadBitwiseStep f fi ft idx b =
      encodeUnpadState (unpadStAt inner (rev + BitVec.signExtend 64 (1 : BitVec 32)).toNat) := by
  have hi := innerLen.isLt
  have hidx : innerLen - (1 : BitVec 64) - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [hlen]; wnf; omega)
  have hrev1 : (rev + BitVec.signExtend 64 (1 : BitVec 32)).toNat = rev.toNat + 1 := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 from bv64_signExtend_one,
      BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hidx, hrev1, ?_⟩
  rw [hrev1, hidx]; dsimp only [unpadStAt]
  have hstep := bsslUnpadBitwiseStep_eq_scanStep (unpadStAt inner rev.toNat)
    (inner.length - 1 - rev.toNat) (inner.getD (inner.length - 1 - rev.toNat) 0)
  dsimp only at hstep; rwa [← hstEq] at hstep

public theorem unpad_final_disj (inner : List UInt8) (hinLt : inner.length < 2 ^ 64) :
    let (f, fi, ft) := encodeUnpadState (Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0))
    (f = 0#64 ∧ Spec.tls13UnpadScanBssl inner = none) ∨
    (f = 1#64 ∧ fi.toNat < inner.length ∧
      Spec.tls13UnpadScanBssl inner = some (inner.take fi.toNat, UInt8.ofBitVec ft)) := by
  have hltPos := tls13UnpadRevLoop_pos_lt inner inner.length (false, 0, 0)
    (fun h => absurd h (by decide)) (Nat.le_refl _)
  rcases hrev : Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) with ⟨fb, pos, ct⟩
  rw [hrev] at hltPos
  dsimp only [encodeUnpadState, Spec.tls13UnpadScanBssl, Tls13.tls13UnpadScanCT]; rw [hrev]
  cases fb
  · exact Or.inl ⟨rfl, rfl⟩
  · have hposLt : pos < inner.length := hltPos rfl
    have hpos64 : (BitVec.ofNat 64 pos).toNat = pos := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hct : UInt8.ofBitVec ct.toBitVec = ct := by cases ct; rfl
    exact Or.inr ⟨rfl, by rw [hpos64]; exact hposLt, by rw [hpos64, hct]; rfl⟩

/-- Direct `wpRoInd` discharge for the exact branchless reverse-unpadding loop in
`bssl_tls_open_record_body`: scans all `innerLen` bytes in reverse without modifying memory and
delivers `(found, foundIdx, foundType)` matching `Spec.tls13UnpadScanBssl`. -/
public theorem wpRoInd_bssl_unpad_rev_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {innerBuf innerLen : BitVec 64}
    {inner : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Val i8 → Expr Val Cont rs}
    (hlen : inner.length = innerLen.toNat) (hm : (bytes innerBuf inner ⋆ R) m)
    (hk :
      let (f, fi, ft) := encodeUnpadState (Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0))
      ((f = 0#64 ∧ Spec.tls13UnpadScanBssl inner = none) ∨
       (f = 1#64 ∧ fi.toNat < inner.length ∧
        Spec.tls13UnpadScanBssl inner = some (inner.take fi.toNat, UInt8.ofBitVec ft))) →
      wpRoInd ro Γ Ψ Q X (k f fi ft) m) :
    wpRoInd ro Γ Ψ Q X (bsslUnpadRevLoopExpr innerBuf innerLen k) m := by
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [bsslUnpadRevLoopExpr]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i8, i32, i64]
  refine Proofs.Base.wpRoInd_loop1 (ts := [i64, i64, i8, i64])
    (bsslUnpadRevLoopBody innerBuf innerLen k)
    (fun J => .jump J (.imm 0, .imm 0, .var (BitVec.setWidth 8 0#32),
      .var (BitVec.signExtend 64 0#32), ()))
    (fun n xs ml => m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧
      n = inner.length - xs.2.2.2.1.toNat ∧
      (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat)) ?_ ?_
  · rintro J n ⟨f, fi, ft, rev, ⟨⟩⟩ ml ih ⟨rfl, hrevLe, hn, hstEq⟩
    dsimp only at hrevLe hn hstEq
    dsimp only [bsslUnpadRevLoopBody, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64]
    constructor
    · intro hltB
      have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
      obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
      have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
      have hld : loadVal (roLoadMem ro.mem m) i8 (innerBuf + (innerLen - 1#64 - rev)) =
          some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
        rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
        have h := load_byte_off_ro ro innerBuf inner inner.length (inner.length - 1 - rev.toNat)
          R m rfl hidxLt hinLt hm
        rwa [list_getD_eq_getElem' inner _ 0 hidxLt]
      refine ⟨(inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld, ?_⟩
      rw [sext64_63_mod64]
      exact ih (inner.length - (rev.toNat + 1)) _ m (by omega)
        ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep⟩
    · intro hgeB
      have hge : innerLen.toNat ≤ rev.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
      have hfin : unpadStAt inner inner.length =
          Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
        simpa [Nat.sub_self, Tls13.tls13UnpadRevLoop] using
          unpadStAt_shift inner inner.length (Nat.le_refl _)
      rw [show rev.toNat = inner.length by omega, hfin] at hstEq
      rcases Prod.mk.inj hstEq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact hk (unpad_final_disj inner hinLt)
  · intro J hJ
    refine hJ inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m ?_
    dsimp only; rw [bv64_signExtend_zero]; exact ⟨rfl, Nat.zero_le _, by simp, rfl⟩

#assert_std3 bsslUnpadBitwiseStep_eq_scanStep
#assert_std3 bsslUnpadBitwiseLoop_eq_revLoop
#assert_std3 tls13UnpadRevLoop_pos_lt
#assert_std3 bsslUnpadBitwiseScan_eq_tls13UnpadScanBssl
#assert_std3 tls13AeadOpen_length
#assert_std3 bsslOpenOutcome_eq_tlsRecordOpenBssl
#assert_std3 bsslOpenOutcome_eq_tlsRecordOpenBsslWire
#assert_std3 bsslOpenOutcome_ok_implies_specs
#assert_std3 wpRoInd_bssl_unpad_rev_loop

end

/-! ## 3. Shared Specs, Pre-AEAD Helpers, & Post-AEAD / Post-Unpad WP -/

public section

public theorem eq_of_cmp_eq_true {n : Nat} {a b : BitVec n}
    (h : liftCmp (fun {k} => CmpOp.eq.evalBits (n := k)) CmpOp.eq.evalBool (.bits n) a b = true) :
    a = b := by simpa [liftCmp, CmpOp.evalBits] using h

public theorem ne_of_cmp_eq_false {n : Nat} {a b : BitVec n}
    (h : liftCmp (fun {k} => CmpOp.eq.evalBits (n := k)) CmpOp.eq.evalBool (.bits n) a b = false) :
    a ≠ b := by simpa [liftCmp, CmpOp.evalBits] using h

public theorem eq_of_cmp_ne_false {n : Nat} {a b : BitVec n}
    (h : liftCmp (fun {k} => CmpOp.ne.evalBits (n := k)) CmpOp.ne.evalBool (.bits n) a b = false) :
    a = b := by simpa [liftCmp, CmpOp.evalBits] using h

public theorem bv64_sext_2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
public theorem bv64_sext_3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
public theorem bv64_sext_4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := by decide
public theorem bv64_sext_8_mod64 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by
  decide
public theorem neg_zext_20 : -BitVec.setWidth 64 (20 : BitVec 32) = -20#64 := by decide

public theorem bv64_add_one_eq_zero_iff (s : BitVec 64) :
    (s + 1#64 = 0#64) ↔ (s = 0xffffffffffffffff#64) :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by have ht := congrArg BitVec.toNat h; wnf at *; omega),
   fun h => by subst h; decide⟩

public theorem bv64_u16be_eq (b3 b4 : BitVec 8) :
    ((BitVec.setWidth 64 b3 <<< 8) ||| BitVec.setWidth 64 b4) =
      BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    show b3.toNat * 256 + b4.toNat = 2 ^ 8 * b3.toNat + b4.toNat by omega,
    Nat.testBit_two_pow_mul_add _ b4.isLt]
  by_cases h8 : i < 8
  · simp [h8, hi, BitVec.getLsbD]
  · have hb4f : b4.toNat.testBit i = false := by
      have h := BitVec.getLsbD_of_ge b4 i (by omega); rwa [BitVec.getLsbD] at h
    simp [h8, hi, show i - 8 < 64 by omega, BitVec.getLsbD, hb4f]

public theorem bv32_u16be_eq (b1 b2 : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b1) <<< 8) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b2))) =
    BitVec.ofNat 32 (b1.toNat * 256 + b2.toNat) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    show b1.toNat * 256 + b2.toNat = 2 ^ 8 * b1.toNat + b2.toNat by omega,
    Nat.testBit_two_pow_mul_add _ b2.isLt]
  by_cases h8 : i < 8
  · simp [h8, hi, show i < 16 by omega, BitVec.getLsbD]
  · by_cases h16 : i < 16
    · have hb2f : b2.toNat.testBit i = false := by
        have h := BitVec.getLsbD_of_ge b2 i (by omega); rwa [BitVec.getLsbD] at h
      simp [h8, h16, hi, show i - 8 < 16 by omega, show i - 8 < 32 by omega, BitVec.getLsbD, hb2f]
    · have hb1f : b1.toNat.testBit (i - 8) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h8, h16, hi, hb1f]

public theorem rec_ver_eq_771_iff (b1 b2 : UInt8) :
    BitVec.ofNat 32 (b1.toBitVec.toNat * 256 + b2.toBitVec.toNat) = 771#32 ↔
      (b1 = 0x03 ∧ b2 = 0x03) := by
  have h1 := b1.toBitVec.isLt; have h2 := b2.toBitVec.isLt
  have h3 : (3 : UInt8).toBitVec.toNat = 3 := rfl
  constructor
  · intro h; have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.toBitVec.toNat * 256 +
      b2.toBitVec.toNat < 2 ^ 32)] at ht
    exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h3]; omega)),
           UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h3]; omega))⟩
  · rintro ⟨rfl, rfl⟩; decide

public theorem bytes_append_eq' (p : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 xs.length) ys) = bytes p (xs ++ ys) :=
  (Mem.At_append_sep xs ys p hfit).symm

public theorem replicate_add_eq' {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem inter_ro_bytes_same_len' {p : BitVec 64} {bs1 bs2 : List UInt8} {roMem : Mem 64}
    (hlen : bs1.length = bs2.length) (hd : (bs1.At p).inter roMem = ∅) :
    (bs2.At p).inter roMem = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at hd ⊢; intro k hk; rw [inter_eq, mem_inter_iff] at hk
  have hk1 : k ∈ bs1.At p := by have := hk.1; rwa [mem_At_iff, ← hlen, ← mem_At_iff] at this
  exact hd k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk1, hk.2⟩)

private theorem inter_ro_sep_of' {P Q : Mem 64 → Prop} {roMem m : Mem 64} (hm : (P ⋆ Q) m)
    (hP : ∀ mp, P mp → mp.inter roMem = ∅) (hQ : ∀ mq, Q mq → mq.inter roMem = ∅) :
    m.inter roMem = ∅ := by
  obtain ⟨mp, mq, hu, _, hmp, hmq⟩ := sep_iff.mp hm
  have hdp := hP mp hmp; have hdq := hQ mq hmq
  rw [← hu, eq_empty_iff_forall_not_mem]; rw [eq_empty_iff_forall_not_mem] at hdp hdq
  intro k hk; rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  rcases hk.1 with hkl | hkr
  · exact hdp k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkl, hk.2⟩)
  · exact hdq k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkr, hk.2⟩)

private theorem inter_ro_sep_elim' {P Q : Mem 64 → Prop} {roMem m : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (P ⋆ Q) m) :
    ∃ mp mq, mp.union mq = m ∧ mp.inter mq = ∅ ∧
      P mp ∧ Q mq ∧ mp.inter roMem = ∅ ∧ mq.inter roMem = ∅ := by
  obtain ⟨mp, mq, hu, hdisj, hmp, hmq⟩ := sep_iff.mp hm
  have hsub : ∀ {a b : Mem 64}, a.union b = m → a.inter roMem = ∅ := fun {a b} hab => by
    rw [← hab] at hd; rw [eq_empty_iff_forall_not_mem] at hd ⊢
    intro k hk; rw [inter_eq, mem_inter_iff] at hk
    exact hd k (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inl hk.1, hk.2⟩)
  exact ⟨mp, mq, hu, hdisj, hmp, hmq, hsub hu,
    hsub ((union_comm_of_disjoint mq mp (disjoint_symm hdisj)).trans hu)⟩

@[expose] public def withRoDisj' (R : Mem 64 → Prop) (roMem : Mem 64) : Mem 64 → Prop :=
  fun mr => R mr ∧ mr.inter roMem = ∅

public theorem sep_carry_ro_disj' {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (P ⋆ R) m) : (P ⋆ withRoDisj' R roMem) m := by
  obtain ⟨mp, mr, hu, hdisj, hmp, hmr, _, hdmr⟩ := inter_ro_sep_elim' hd hm
  exact sep_iff.mpr ⟨mp, mr, hu, hdisj, hmp, ⟨hmr, hdmr⟩⟩

private theorem sep_drop_ro_perm' {P Q R : Mem 64 → Prop} {roMem : Mem 64} {m : Mem 64}
    (hm : (P ⋆ withRoDisj' R roMem) m) (hperm : (P ⋆ R) m → Q m) : Q m := by
  obtain ⟨mp, mr, hu, hd, hmp, hmr⟩ := sep_iff.mp hm
  exact hperm (sep_iff.mpr ⟨mp, mr, hu, hd, hmp, hmr.1⟩)

public theorem unwind_stack' {P : Mem 64 → Prop} {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : (P ⋆ region p n) m) : ∃ m', (Eq m' ⋆ region p n) m ∧ P m' := by
  obtain ⟨m', mp, hu, hd, hm', hmp⟩ := sep_iff.mp hm
  exact ⟨m', sep_iff.mpr ⟨m', mp, hu, hd, rfl, hmp⟩, hm'⟩

public theorem ssl_aead_ctx_split_state' (actx : SSL_AEAD_CTX) (p : BitVec 64) :
    Eq (actx.At p) =
      (bytes p (actx.toBytes.take 24) ⋆
        (bytes (p + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
          bytes (p + 584#64) (actx.toBytes.drop 584))) := by
  have hlen := SSL_AEAD_CTX.toBytes_length actx; have hst := SSL_AEAD_CTX.slice_ctx_state actx
  have hstL : (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state).length = 560 := by
    rw [← hst]; simp [hlen]
  have h1 := bytes_append_eq' p (actx.toBytes.take 24) (actx.toBytes.drop 24) (by simp [hlen])
  have h2 := bytes_append_eq' (p + 24#64)
    (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state)
    (actx.toBytes.drop 584) (by simp [hstL, hlen])
  have hadd : p + 24#64 + BitVec.ofNat 64 560 = p + 584#64 := BitVec.eq_of_toNat_eq (by wnf; omega)
  have hdrop : c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state ++ actx.toBytes.drop 584 =
      actx.toBytes.drop 24 := by
    rw [← hst]; simpa [List.drop_drop, show 24 + 560 = 584 from rfl] using
      List.take_append_drop 560 (actx.toBytes.drop 24)
  rw [hstL, hadd, hdrop] at h2
  rw [show (actx.toBytes.take 24).length = 24 by simp [hlen], ← h2] at h1
  simpa [bytes, SSL_AEAD_CTX.At, List.take_append_drop] using h1.symm

public theorem c0ArrToBytes_u8_eq' {n : Nat} (a : C0Arr (BitVec 8) n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) a = c0ArrToByteList a := by
  rcases a with ⟨l, hl⟩; dsimp only [c0ArrToBytes, c0ArrToByteList]; clear hl
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have h1 : c0ScalarToBytes 1 8 b = [UInt8.ofBitVec b] := by revert b; decide
    simp only [List.flatMap_cons, List.map_cons, h1, List.singleton_append]
    exact congrArg (UInt8.ofBitVec b :: ·) ih

public theorem c0ArrToByteList_length' {n : Nat} (a : C0Arr (BitVec 8) n) :
    (c0ArrToByteList a).length = n := by
  dsimp only [c0ArrToByteList]; rw [List.length_map, a.length_toList]

public theorem open_hdBase {actx : SSL_AEAD_CTX}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {recBs outPtOld : List UInt8} {oldLen : BitVec 64} {oldType : BitVec 8}
    {R : Mem 64 → Prop} {m roMem : Mem 64} (hdisj : m.inter roMem = ∅)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
      cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R) m) :
    (actx.toBytes.At actxPtr).inter roMem = ∅ ∧ (recBs.At recPtr).inter roMem = ∅ ∧
    (outPtOld.At outPtPtr).inter roMem = ∅ ∧
    ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅ ∧
    ((Int.toBytes 1 oldType.toInt).At outTypePtr).inter roMem = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim' hdisj
      (by fperm hm : (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R)) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim' hdisj
      (by fperm hm : (bytes recPtr recBs ⋆ (Eq (actx.At actxPtr) ⋆ bytes outPtPtr outPtOld ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim' hdisj
      (by fperm hm : (bytes outPtPtr outPtOld ⋆ (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim' hdisj
      (by fperm hm : (cell64 outLenPtr oldLen ⋆ (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
        bytes outPtPtr outPtOld ⋆ cell (t := i8) outTypePtr oldType ⋆ R)) m)
    rw [cell64_eq_bytes] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim' hdisj
      (by fperm hm : (cell (t := i8) outTypePtr oldType ⋆ (Eq (actx.At actxPtr) ⋆
        bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆ R)) m)
    rw [cell_i8_eq_bytes] at hmp; exact hmp ▸ hdp

public theorem open_hdM8 {roMem m8 : Mem 64} {actx : SSL_AEAD_CTX} {iov : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr innerBuf actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {segAd segIov segN segIn nonceBs recBs outPtOld : List UInt8}
    {oldLen : BitVec 64} {oldType : BitVec 8} {R : Mem 64 → Prop}
    (hIovL : segIov.length = 24) (hNL : segN.length = 12)
    (hnonceL : nonceBs.length = 12) (hInL : segIn.length = 16688)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdIn : (segIn.At innerBuf).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧ (recBs.At recPtr).inter roMem = ∅ ∧
      (outPtOld.At outPtPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅ ∧
      ((Int.toBytes 1 oldType.toInt).At outTypePtr).inter roMem = ∅)
    (hm8 : (Eq (iov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes innerBuf (List.replicate 16688 0) ⋆ Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
      bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆
      withRoDisj' R roMem ⋆ bytes adPtr segAd) m8) : m8.inter roMem = ∅ := by
  have hm8R : (bytes adPtr segAd ⋆ (Eq (iov.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
      (bytes innerBuf (List.replicate 16688 0) ⋆ (Eq (actx.At actxPtr) ⋆ (bytes recPtr recBs ⋆
      (bytes outPtPtr outPtOld ⋆ (cell64 outLenPtr oldLen ⋆ (cell (t := i8) outTypePtr oldType ⋆
        withRoDisj' R roMem))))))))) m8 := by framecalc using hm8
  exact inter_ro_sep_of' hm8R (fun _ h => h ▸ hdAd) fun _ h => inter_ro_sep_of' h
    (fun _ h => by dsimp only [CRYPTO_IOVEC.At] at h; exact h ▸
      inter_ro_bytes_same_len' (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
    fun _ h => inter_ro_sep_of' h
      (fun _ h => h ▸ inter_ro_bytes_same_len' (by rw [hNL, hnonceL]) hdN)
    fun _ h => inter_ro_sep_of' h
      (fun _ h => h ▸ inter_ro_bytes_same_len' (by rw [hInL, List.length_replicate]) hdIn)
    fun _ h => inter_ro_sep_of' h
      (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
    fun _ h => inter_ro_sep_of' h (fun _ h => h ▸ hdBase.2.1)
    fun _ h => inter_ro_sep_of' h (fun _ h => h ▸ hdBase.2.2.1)
    fun _ h => inter_ro_sep_of' h
      (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2.2.1)
    fun _ h => inter_ro_sep_of' h
      (fun _ h => by rw [cell_i8_eq_bytes] at h; exact h ▸ hdBase.2.2.2.2) (fun _ h => h.2)

public theorem open_post_openv_pack {roMem m9 : Mem 64} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC}
    {actxPtr iovPtr adPtr innerBuf recPtr noncePtr outPtPtr outLenPtr outTypePtr : BitVec 64}
    {ctBs outBs nonceBs aadBs outPtOld : List UInt8}
    {oldLen : BitVec 64} {oldType : BitVec 8} {innerLen : Nat} {R : Mem 64 → Prop}
    (hiovIn : iovV.in = recPtr + 5#64) (hiovOut : iovV.out = innerBuf) (hadIn : adV.in = recPtr)
    (haadL : aadBs.length = 5) (hfit : aadBs.length + ctBs.length ≤ 2 ^ 64)
    (hm9 : (bytes (actxPtr + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
      Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes iovV.in ctBs ⋆
      bytes iovV.out outBs ⋆ bytes noncePtr nonceBs ⋆ bytes adV.in aadBs ⋆
      (bytes actxPtr (actx.toBytes.take 24) ⋆ bytes (actxPtr + 584#64) (actx.toBytes.drop 584) ⋆
       bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
       bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
       cell (t := i8) outTypePtr oldType ⋆ withRoDisj' R roMem)) m9) :
    (bytes noncePtr nonceBs ⋆ (bytes innerBuf outBs ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr (aadBs ++ ctBs) ⋆ bytes outPtPtr outPtOld ⋆
      cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆
      region iovPtr 24 ⋆ region adPtr 16 ⋆ R)) m9 := by
  have hRecEq : (bytes recPtr aadBs ⋆ bytes (recPtr + 5#64) ctBs) =
      bytes recPtr (aadBs ++ ctBs) := by
    have h := bytes_append_eq' recPtr aadBs ctBs hfit; rwa [haadL] at h
  rw [hiovIn, hiovOut, hadIn] at hm9
  have hmW : ((bytes noncePtr nonceBs ⋆ bytes innerBuf outBs ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr (aadBs ++ ctBs) ⋆ bytes outPtPtr outPtOld ⋆
      cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆
      region iovPtr 24 ⋆ region adPtr 16) ⋆ withRoDisj' R roMem) m9 := by
    rw [ssl_aead_ctx_split_state' actx actxPtr, ← hRecEq]; framecalc using hm9
  exact sep_drop_ro_perm' hmW (fun h => by fperm h)

private theorem open_inner_zero_to_region {innerBuf : BitVec 64} {innerLen : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hle : innerLen ≤ 16688)
    (hm : (bytes innerBuf (List.replicate innerLen 0) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆ P) m) :
    (P ⋆ region innerBuf 16688) m := by
  have hcomb := bytes_append_eq' innerBuf (List.replicate innerLen 0)
    (List.replicate (16688 - innerLen) 0)
    (by rw [List.length_replicate, List.length_replicate]; omega)
  rw [List.length_replicate, ← replicate_add_eq',
    show innerLen + (16688 - innerLen) = 16688 by omega] at hcomb
  have h1 : (bytes innerBuf (List.replicate 16688 0) ⋆ P) m := by rw [← hcomb]; fperm hm
  framecalc using h1

public theorem repack_mem' {P : Mem 64 → Prop} (Q : Mem 64 → Prop) {m : Mem 64}
    (hm : P m) (h : P m → Q m) : Q m := h hm

public theorem open_recBs_cons5 {recBs : List UInt8} (h5 : 5 ≤ recBs.length) :
    ∃ b0 b1 b2 b3 b4 rest, recBs = b0 :: b1 :: b2 :: b3 :: b4 :: rest := by
  rcases recBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩ <;> simp at h5
  exact ⟨b0, b1, b2, b3, b4, rest, rfl⟩

/-- Unified postcondition predicate for `bssl_tls_open_record` given a pure `RecordOpenResult`. -/
@[expose] public def openOutcomePost (actx : SSL_AEAD_CTX)
    (actxPtr recPtr outPtPtr outLenPtr outTypePtr : BitVec 64)
    (recBs outPtOld : List UInt8) (oldLen : BitVec 64) (oldType : BitVec 8)
    (R : Mem 64 → Prop) (Q : Post [i64]) : RecordOpenResult → Prop
  | .err alert =>
    ∀ m', (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R) m' →
      Q (-BitVec.setWidth 64 (BitVec.ofNat 32 alert.toNat), ()) m'
  | .ok content ctype =>
    content.length ≤ outPtOld.length ∧ outPtOld.length < 2 ^ 64 ∧
    ∀ m', (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ bytes recPtr recBs ⋆
        bytes outPtPtr (content ++ outPtOld.drop content.length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆
        cell (t := i8) outTypePtr ctype.toBitVec ⋆ R) m' →
      Q (1#64, ()) m'

/-- Complete functional specification of `bssl_tls_open_record(actx, rec, rec_len, out_pt,
out_len, out_type)` across all upstream `ssl/tls_record.cc:115-260` alert & valid paths. -/
@[expose] public def bsslTlsOpenRecordSpec (ro : RoState) (c : Tls13Cipher) (key : List UInt8)
    (aead : EVP_AEAD) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, recPtr, recLen, outPtPtr, outLenPtr, outTypePtr, ()) m Q _ =>
    if recLen.toNat < 5 ∨ recPtr = 0#64 then Q (-50#64, ()) m
    else
      ∃ (recBs : List UInt8) (R_rec : Mem 64 → Prop),
        recBs.length = recLen.toNat ∧ (bytes recPtr recBs ⋆ R_rec) m ∧
        match recBs with
        | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
          let wireLen : Nat := b3.toNat * 256 + b4.toNat
          if 5 + wireLen ≠ recLen.toNat then Q (-50#64, ()) m
          else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then Q (-70#64, ()) m
          else if wireLen > Spec.bsslMaxEncryptedLen then Q (-22#64, ()) m
          else if actxPtr = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨ outTypePtr = 0#64 then
            Q (-80#64, ()) m
          else
            ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop),
              (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
              if actx.ctx.aead = 0#64 ∨ actx.seq + 1#64 = 0#64 then Q (-80#64, ()) m
              else if wireLen < 16 then Q (-20#64, ()) m
              else
                ∃ (R_ro : Mem 64 → Prop) (outPtOld : List UInt8) (oldLen : BitVec 64)
                  (oldType : BitVec 8) (R : Mem 64 → Prop),
                  (Eq (actx.At actxPtr) ⋆ bytes recPtr (b0 :: b1 :: b2 :: b3 :: b4 :: rest) ⋆
                    bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
                    cell (t := i8) outTypePtr oldType ⋆ R) m ∧
                  m.inter ro.mem = ∅ ∧ (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem ∧
                  openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr
                    (b0 :: b1 :: b2 :: b3 :: b4 :: rest) outPtOld oldLen oldType R Q
                    (bsslOpenOutcome c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
                      (UInt64.ofBitVec actx.seq) (b0 :: b1 :: b2 :: b3 :: b4 :: rest))
        | _ => False

@[expose] public def openWipeErrExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (innerBuf : V i64) (lenArg : Arg V i64) (doneAd : L [i64]) (alert : BitVec 32) :
    Expr V L rs :=
  .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p1 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var innerBuf, .var p1.1, ()) } fun p2 =>
  .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (.var p2.1, lenArg, ()) fun _ =>
  .let_ { sig := [i32], code := .zext 32 64, args := (.imm alert, ()) } fun p3 =>
  .let_ { sig := [i64], code := .neg i64, args := (.var p3.1, ()) } fun p4 =>
  .jump doneAd (.var p4.1, ())

@[expose] public def openPostUnpadExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (actxPtr outPtPtr outLenPtr outTypePtr innerBuf innerLenBv foundIdx : V i64)
    (foundType : V i8) (doneAd : L [i64]) : Expr V L rs :=
  .group (sig := [[]])
    (fun _ => .cons (fun _ => openWipeErrExpr innerBuf (.var innerLenBv) doneAd 10) .nil)
    fun Js =>
    .let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p82 =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl, args := (.var p82.1, .imm 20, ()) }
      fun p83 =>
    .jnz (.var p83.1) (.jump Js.1 ())
      (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p86 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var innerBuf, .var p86.1, ()) } fun p87 =>
              .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                (.var p87.1, .var innerLenBv, ()) fun _ =>
              .let_ { sig := [i64, i64], code := .add i64, args := (.var actxPtr, .imm 8, ()) }
                fun p89 =>
              .load i64 (.var p89.1) fun ldSeq =>
              .let_ { sig := [i64, i64], code := .add i64, args := (.var ldSeq, .imm 1, ()) }
                fun p90 =>
              .let_ { sig := [i64, i64], code := .add i64, args := (.var actxPtr, .imm 8, ()) }
                fun p91 =>
              .store (.var p90.1) (.var p91.1)
                (.store (.var foundIdx) (.var outLenPtr)
                  (.store (.var foundType) (.var outTypePtr)
                    (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 1, ()) } fun pRet =>
                     .jump doneAd (.var pRet.1, ()))))) .nil)
            fun Js2 =>
            .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                    args := (.var foundIdx, .imm 0, ()) } fun p85 =>
            .jnz (.var p85.1)
              (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p86 =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var innerBuf, .var p86.1, ()) } fun p87 =>
               .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                 (.var outPtPtr, .var p87.1, .var foundIdx, ()) fun _ => .jump Js2.1 ())
              (.jump Js2.1 ())) .nil)
        fun Js1 =>
        .group (sig := [[]])
          (fun _ => .cons (fun _ =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                    args := (.var foundIdx, .imm 0, ()) } fun p0 =>
            .jnz (.var p0.1) (.jump Js.1 ()) (.jump Js1.1 ())) .nil)
          fun Js2 =>
          .let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p1 =>
          .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                  args := (.var p1.1, .imm 21, ()) } fun p2 =>
          .jnz (.var p2.1) (.jump Js2.1 ())
            (.let_ { sig := [i8], code := .zext 8 32, args := (.var foundType, ()) } fun p3 =>
             .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl,
                     args := (.var p3.1, .imm 22, ()) } fun p4 =>
             .jnz (.var p4.1) (.jump Js2.1 ()) (.jump Js1.1 ())))

@[expose] public def openPostOpenvExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (actxPtr recPtr outPtPtr outLenPtr outTypePtr innerBuf innerLenBv : V i64)
    (rc : V i32) (doneAd : L [i64]) : Expr V L rs :=
  .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool rfl, args := (.var rc, .imm 0, ()) }
    fun p71 =>
  .jnz (.var p71.1) (openWipeErrExpr innerBuf (.imm 16688) doneAd 20)
    (.let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
             args := (.var innerLenBv, .imm 16385, ()) } fun p72 =>
     .jnz (.var p72.1) (openWipeErrExpr innerBuf (.var innerLenBv) doneAd 22)
       (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p73 =>
        .let_ { sig := [i64, i64], code := .add i64, args := (.var recPtr, .var p73.1, ()) }
          fun p74 =>
        .load i8 (.var p74.1) fun ld =>
        .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p75 =>
        .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool rfl,
                args := (.var p75.1, .imm 23, ()) } fun p76 =>
        .jnz (.var p76.1) (openWipeErrExpr innerBuf (.var innerLenBv) doneAd 50)
          (bsslUnpadRevLoopExpr innerBuf innerLenBv fun found foundIdx foundType =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                    args := (.var found, .imm 0, ()) } fun p81 =>
            .jnz (.var p81.1) (openWipeErrExpr innerBuf (.var innerLenBv) doneAd 51)
              (openPostUnpadExpr actxPtr outPtPtr outLenPtr outTypePtr innerBuf innerLenBv
                foundIdx foundType doneAd))))

private theorem open_wipe_err_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {innerBuf noncePtr iovPtr adPtr : BitVec 64} {innerLen : Nat}
    {outBs : List UInt8} {P_caller : Mem 64 → Prop} {m : Mem 64} {alert : BitVec 32}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hinLe : innerLen ≤ 16688) (houtL : outBs.length = innerLen)
    (hm : (bytes innerBuf outBs ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
      P_caller ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m)
    (hdone : ∀ mOut, (P_caller ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
      region iovPtr 24 ⋆ region adPtr 16) mOut →
      doneAd (-BitVec.setWidth 64 alert, ()) mOut) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (openWipeErrExpr innerBuf (.var (BitVec.ofNat 64 innerLen)) doneAd alert) m := by
  dsimp only [openWipeErrExpr]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  have hlenBv : (BitVec.ofNat 64 innerLen).toNat = innerLen := by wnf; omega
  refine FC.Head.head_wpRoInd_call (vs := (innerBuf, BitVec.ofNat 64 innerLen, ()))
    (by simp [vals, Arg.val, bv64_signExtend_zero])
    (hMemzero (innerBuf, BitVec.ofNat 64 innerLen, ()) m _ _
      ⟨outBs, _, by rw [hlenBv]; exact houtL, by fperm hm, fun m' hm' => ?_⟩)
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
  apply hdone; rw [hlenBv] at hm'
  have hz := open_inner_zero_to_region (P := P_caller ⋆ region noncePtr 12 ⋆
    region iovPtr 24 ⋆ region adPtr 16) hinLe (by fperm hm')
  fperm hz

private theorem bssl_zext8_32_eq_iff (b : BitVec 8) (k : UInt8) :
    (BitVec.setWidth 32 b = BitVec.ofNat 32 k.toNat) ↔ (UInt8.ofBitVec b = k) := by
  constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.toBitVec.isLt; dsimp only [UInt8.toNat] at *; omega)] at ht
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [bv_zext_toNat (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := b.isLt; dsimp only [UInt8.toNat]; omega)]; rfl

public theorem bssl_tls_open_record_post_unpad_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr innerBuf noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {recBs outBs outPtOld : List UInt8}
    {oldLen foundIdx : BitVec 64} {oldType foundType : BitVec 8}
    {innerLen : Nat} {R : Mem 64 → Prop} {m10 : Mem 64}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hinLe : innerLen ≤ 16688) (houtBsL : outBs.length = innerLen)
    (hIdxLt : foundIdx.toNat < innerLen)
    (hm10 : (bytes innerBuf outBs ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆ bytes outPtPtr outPtOld ⋆
      cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R ⋆
      region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m10)
    (hOutcome :
      let content := outBs.take foundIdx.toNat
      let ctype := UInt8.ofBitVec foundType
      let Rstk := R ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
        region iovPtr 24 ⋆ region adPtr 16
      openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr recBs outPtOld
        oldLen oldType Rstk doneAd
        (if ctype == Spec.ssl3RtChangeCipherSpec then .err Spec.sslAdUnexpectedMessage
         else if (ctype == Spec.ssl3RtAlert || ctype == Spec.ssl3RtHandshake) && content.isEmpty
           then .err Spec.sslAdUnexpectedMessage
         else .ok content ctype)) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (openPostUnpadExpr actxPtr outPtPtr outLenPtr outTypePtr innerBuf
        (BitVec.ofNat 64 innerLen) foundIdx foundType doneAd) m10 := by
  dsimp only [openPostUnpadExpr]
  let content := outBs.take foundIdx.toNat; let ctype := UInt8.ofBitVec foundType
  let innerLenBv : BitVec 64 := BitVec.ofNat 64 innerLen
  let P_caller : Mem 64 → Prop := Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
    bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R
  have hinBvNat : innerLenBv.toNat = innerLen := by dsimp only [innerLenBv]; wnf; omega
  have hcontL : content.length = foundIdx.toNat := List.length_take_of_le (by omega)
  refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m10 = ml ∧
      (ctype = Spec.ssl3RtChangeCipherSpec ∨
       ((ctype = Spec.ssl3RtAlert ∨ ctype = Spec.ssl3RtHandshake) ∧ foundIdx = 0#64))) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, herr10⟩
    have h10 : (if ctype == Spec.ssl3RtChangeCipherSpec then
        RecordOpenResult.err Spec.sslAdUnexpectedMessage
      else if (ctype == Spec.ssl3RtAlert || ctype == Spec.ssl3RtHandshake) &&
          content.isEmpty then .err Spec.sslAdUnexpectedMessage
      else .ok content ctype) = .err Spec.sslAdUnexpectedMessage := by
      rcases herr10 with h20 | ⟨hct, hidx0⟩
      · simp [h20]
      · have hnil : content = [] := List.eq_nil_of_length_eq_zero (by rw [hcontL, hidx0]; rfl)
        have hemp : content.isEmpty = true := by rw [hnil]; rfl
        rcases hct with h21 | h22
        · simp [h21, Spec.ssl3RtChangeCipherSpec, Spec.ssl3RtAlert, hemp]
        · simp [h22, Spec.ssl3RtChangeCipherSpec, Spec.ssl3RtHandshake, hemp]
    dsimp only at hOutcome; rw [h10] at hOutcome; dsimp only [openOutcomePost] at hOutcome
    exact open_wipe_err_wp (P_caller := P_caller) (alert := 10#32) hMemzero hinLe houtBsL
      (by dsimp only [P_caller]; fperm hm10) (fun mOut hmOut => hOutcome mOut (by fperm hmOut))
  intro J_err10 hJ_err10
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h20; exact hJ_err10 () m10 ⟨rfl, Or.inl ((bssl_zext8_32_eq_iff foundType
      Spec.ssl3RtChangeCipherSpec).mp (eq_of_cmp_eq_true h20))⟩
  intro hne20
  have hne20' : ctype ≠ Spec.ssl3RtChangeCipherSpec := fun heq =>
    ne_of_cmp_eq_false hne20 ((bssl_zext8_32_eq_iff foundType Spec.ssl3RtChangeCipherSpec).mpr heq)
  refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m10 = ml ∧
      ¬ ((ctype = Spec.ssl3RtAlert ∨ ctype = Spec.ssl3RtHandshake) ∧ foundIdx = 0#64)) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, hokCond⟩
    have hOkRes : (if ctype == Spec.ssl3RtChangeCipherSpec then
        RecordOpenResult.err Spec.sslAdUnexpectedMessage
      else if (ctype == Spec.ssl3RtAlert || ctype == Spec.ssl3RtHandshake) &&
          content.isEmpty then .err Spec.sslAdUnexpectedMessage
      else .ok content ctype) = .ok content ctype := by
      have hb20 : (ctype == Spec.ssl3RtChangeCipherSpec) = false := beq_false_of_ne hne20'
      have hnonEmpty : (ctype = Spec.ssl3RtAlert ∨ ctype = Spec.ssl3RtHandshake) →
          content.isEmpty = false := fun h => by
        have hne0 : foundIdx ≠ 0#64 := fun h0 => hokCond ⟨h, h0⟩
        have hpos : 0 < content.length := by
          rw [hcontL]; exact Nat.pos_of_ne_zero fun hz =>
            hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
        cases hce : content with
        | nil => exact absurd (hce ▸ hpos) (by decide)
        | cons _ _ => rfl
      have hbEm : ((ctype == Spec.ssl3RtAlert || ctype == Spec.ssl3RtHandshake) &&
          content.isEmpty) = false := by
        cases h1 : (ctype == Spec.ssl3RtAlert) <;> cases h2 : (ctype == Spec.ssl3RtHandshake)
        · rfl
        · rw [hnonEmpty (Or.inr (eq_of_beq h2))]; rfl
        · rw [hnonEmpty (Or.inl (eq_of_beq h1))]; rfl
        · rw [hnonEmpty (Or.inl (eq_of_beq h1))]; rfl
      simp only [hb20, hbEm, Bool.false_eq_true, ↓reduceIte]
    dsimp only at hOutcome; rw [hOkRes] at hOutcome; dsimp only [openOutcomePost] at hOutcome
    rcases hOutcome with ⟨hOutCap, hOutLt, hDoneOk⟩
    refine FC.Head.wpRoInd_join_group (ts := []) (fun () mCp =>
      (bytes innerBuf outBs ⋆
       bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
       Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
       bytes outPtPtr (content ++ outPtOld.drop content.length) ⋆
       cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R ⋆
       region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) mCp) ?_ ?_
    · rintro _ ⟨⟩ mCp hmCp
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
      refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      refine FC.Head.head_wpRoInd_call (vs := (innerBuf, innerLenBv, ()))
        (by simp [vals, Arg.val, bv64_signExtend_zero, innerLenBv])
        (hMemzero (innerBuf, innerLenBv, ()) mCp _ _
          ⟨outBs, _, by rw [hinBvNat]; exact houtBsL, by fperm hmCp, fun mZ hmZ => ?_⟩)
      rw [hinBvNat] at hmZ
      have hmZReg := open_inner_zero_to_region
        (P := Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
          bytes outPtPtr (content ++ outPtOld.drop content.length) ⋆
          cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R ⋆
          region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) hinLe (by fperm hmZ)
      have hmZTop : (Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
          bytes outPtPtr (content ++ outPtOld.drop content.length) ⋆
          cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆
          (R ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
            region adPtr 16)) mZ := by fperm hmZReg
      clear hmZ hmZReg
      sym =>
        fsteps_nogrp
        ftactic =>
          have hIdxEq : BitVec.ofNat 64 content.length = foundIdx := by rw [hcontL]; simp
          rw [hIdxEq]; framecalc
    intro J_postCp hJ_postCp
    refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
    · intro _
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
      refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      have hSpIn := bytes_append_eq' innerBuf content (outBs.drop foundIdx.toNat)
        (by rw [hcontL, List.length_drop, houtBsL]; omega)
      have hTakeL : (outPtOld.take foundIdx.toNat).length = foundIdx.toNat :=
        List.length_take_of_le (by omega)
      have hSpOut := bytes_append_eq' outPtPtr (outPtOld.take foundIdx.toNat)
        (outPtOld.drop foundIdx.toNat) (by rw [hTakeL, List.length_drop]; omega)
      have hSpOut2 := bytes_append_eq' outPtPtr content (outPtOld.drop content.length)
        (by rw [hcontL, List.length_drop]; omega)
      rw [hcontL, List.take_append_drop] at hSpIn
      rw [hTakeL, List.take_append_drop] at hSpOut; rw [hcontL] at hSpOut2
      let Rcp : Mem 64 → Prop :=
        bytes (innerBuf + BitVec.ofNat 64 foundIdx.toNat) (outBs.drop foundIdx.toNat) ⋆
        bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
        Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
        bytes (outPtPtr + BitVec.ofNat 64 foundIdx.toNat) (outPtOld.drop foundIdx.toNat) ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R ⋆
        region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16
      refine FC.Head.head_wpRoInd_call (vs := (outPtPtr, innerBuf, foundIdx, ()))
        (by simp [vals, Arg.val, bv64_signExtend_zero])
        (hMemcpy (outPtPtr, innerBuf, foundIdx, ()) m10 _ _
          ⟨outPtOld.take foundIdx.toNat, content, Rcp, hTakeL, hcontL,
           by rw [← hSpOut, ← hSpIn] at hm10; dsimp only [Rcp]; fperm hm10, fun mCp hmCp => ?_⟩)
      exact hJ_postCp () mCp
        (by rw [hcontL, ← hSpIn, ← hSpOut2]; dsimp only [Rcp] at hmCp; fperm hmCp)
    · intro hZero
      have h0 : foundIdx.toNat = 0 := by
        dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hZero
        simp only [BitVec.ult, decide_eq_false_iff_not] at hZero
        have : (0 : BitVec 64).toNat = 0 := rfl; omega
      have hNil : content = [] := List.eq_nil_of_length_eq_zero (by rw [hcontL]; exact h0)
      apply hJ_postCp () m10
      rw [hNil, List.length_nil, List.drop_zero, List.nil_append]; exact hm10
  intro J_ok hJ_ok
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun () ml => m10 = ml ∧ (ctype = Spec.ssl3RtAlert ∨ ctype = Spec.ssl3RtHandshake)) ?_ ?_
  · rintro _ ⟨⟩ ml ⟨rfl, hAH⟩
    exact FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
      (fun h0 => hJ_err10 () m10 ⟨rfl, Or.inr ⟨hAH, eq_of_cmp_eq_true h0⟩⟩)
      (fun hne0 => hJ_ok () m10 ⟨rfl, fun h => ne_of_cmp_eq_false hne0 h.2⟩))
  intro J_chk0 hJ_chk0
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h21
    exact hJ_chk0 () m10 ⟨rfl, Or.inl ((bssl_zext8_32_eq_iff foundType Spec.ssl3RtAlert).mp
      (eq_of_cmp_eq_true h21))⟩
  intro hne21
  have hne21' : ctype ≠ Spec.ssl3RtAlert := fun heq =>
    ne_of_cmp_eq_false hne21 ((bssl_zext8_32_eq_iff foundType Spec.ssl3RtAlert).mpr heq)
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_))
  · intro h22; exact hJ_chk0 () m10 ⟨rfl, Or.inr ((bssl_zext8_32_eq_iff foundType
      Spec.ssl3RtHandshake).mp (eq_of_cmp_eq_true h22))⟩
  intro hne22
  have hne22' : ctype ≠ Spec.ssl3RtHandshake := fun heq =>
    ne_of_cmp_eq_false hne22 ((bssl_zext8_32_eq_iff foundType Spec.ssl3RtHandshake).mpr heq)
  exact hJ_ok () m10 ⟨rfl, fun h => by rcases h.1 with h1 | h2; exact hne21' h1; exact hne22' h2⟩

public theorem bssl_tls_open_record_post_openv_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {c : Tls13Cipher} {key : List UInt8} {Q_ad : Post [i64]} {X_ad : XPost} {doneAd : Cont [i64]}
    {actxPtr recPtr outPtPtr outLenPtr outTypePtr innerBuf noncePtr iovPtr adPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {b0 b3 b4 : UInt8} {rest outBs outPtOld : List UInt8}
    {oldLen : BitVec 64} {oldType : BitVec 8} {rc : BitVec 32} {R : Mem 64 → Prop} {m10 : Mem 64}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hrestL : rest.length = b3.toNat * 256 + b4.toNat)
    (h16 : 16 ≤ b3.toNat * 256 + b4.toNat) (hmax : b3.toNat * 256 + b4.toNat ≤ 16704)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (houtBsL : outBs.length = b3.toNat * 256 + b4.toNat - 16)
    (hOpenRes :
      let nonceBs := Tls13.tls13RecordNonce (c0ArrToByteList actx.fixed_nonce)
        (UInt64.ofBitVec actx.seq)
      (rc = 0#32 ∧ Tls13.tls13AeadOpen c key nonceBs [b0, 0x03, 0x03, b3, b4] rest = none) ∨
      (rc = 1#32 ∧ Tls13.tls13AeadOpen c key nonceBs [b0, 0x03, 0x03, b3, b4] rest = some outBs))
    (hm10 : (bytes innerBuf outBs ⋆
      bytes (innerBuf + BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16))
        (List.replicate (16688 - (b3.toNat * 256 + b4.toNat - 16)) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes recPtr (b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest) ⋆
      bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R ⋆
      region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16) m10)
    (hOutcome :
      let recBs := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
      let Rstk := R ⋆ region innerBuf 16688 ⋆ region noncePtr 12 ⋆
        region iovPtr 24 ⋆ region adPtr 16
      openOutcomePost actx actxPtr recPtr outPtPtr outLenPtr outTypePtr recBs outPtOld
        oldLen oldType Rstk doneAd
        (bsslOpenOutcome c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
          (UInt64.ofBitVec actx.seq) recBs)) :
    wpRoInd ro Γ Ψ Q_ad X_ad
      (openPostOpenvExpr actxPtr recPtr outPtPtr outLenPtr outTypePtr innerBuf
        (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)) rc doneAd) m10 := by
  dsimp only [openPostOpenvExpr]
  let wireLen := b3.toNat * 256 + b4.toNat; let innerLen := wireLen - 16
  let innerLenBv : BitVec 64 := BitVec.ofNat 64 innerLen
  let recBs : List UInt8 := b0 :: 0x03 :: 0x03 :: b3 :: b4 :: rest
  let P_caller : Mem 64 → Prop := Eq (actx.At actxPtr) ⋆ bytes recPtr recBs ⋆
    bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R
  have hinLe : innerLen ≤ 16688 := by dsimp only [innerLen, wireLen]; omega
  have hinBvNat : innerLenBv.toNat = innerLen := by dsimp only [innerLenBv]; wnf; omega
  have hOutcomePre :
      bsslOpenOutcome c ⟨key, c0ArrToByteList actx.fixed_nonce⟩ (UInt64.ofBitVec actx.seq) recBs =
        match Tls13.tls13AeadOpen c key
            (Tls13.tls13RecordNonce (c0ArrToByteList actx.fixed_nonce) (UInt64.ofBitVec actx.seq))
            [b0, 0x03, 0x03, b3, b4] rest with
        | none => .err Spec.sslAdBadRecordMac
        | some inner =>
          if innerLen > Spec.tls13MaxInnerPlainLen then .err Spec.sslAdRecordOverflow
          else if b0 != Spec.ssl3RtApplicationData then .err Spec.sslAdDecodeError
          else match Spec.tls13UnpadScanBssl inner with
            | none => .err Spec.sslAdDecryptError
            | some (content, ctype) =>
              if ctype == Spec.ssl3RtChangeCipherSpec then .err Spec.sslAdUnexpectedMessage
              else if (ctype == Spec.ssl3RtAlert || ctype == Spec.ssl3RtHandshake) &&
                  content.isEmpty then .err Spec.sslAdUnexpectedMessage
              else .ok content ctype := by
    dsimp only [bsslOpenOutcome, recBs]
    have hseqB : (UInt64.ofBitVec actx.seq == 0xffffffffffffffff) = false :=
      beq_false_of_ne (fun h => hseqNe (congrArg UInt64.toBitVec h))
    simp only [show (rest.length != b3.toNat * 256 + b4.toNat) = false by simp [hrestL],
      show ¬ (b3.toNat * 256 + b4.toNat > Spec.bsslMaxEncryptedLen) by
        dsimp only [Spec.bsslMaxEncryptedLen]; omega,
      hseqB, show ¬ (b3.toNat * 256 + b4.toNat < 16) by omega,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only at hOutcome; rw [hOutcomePre] at hOutcome
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hrc0
    have hrcEq : rc = 0#32 := eq_of_cmp_eq_true hrc0
    rcases hOpenRes with ⟨_, hNone⟩ | ⟨h1, _⟩
    · rw [hNone] at hOutcome; dsimp only [openOutcomePost] at hOutcome
      have hcomb := bytes_append_eq' innerBuf outBs (List.replicate (16688 - innerLen) 0)
        (by rw [houtBsL, List.length_replicate]; omega)
      rw [houtBsL] at hcomb
      have hm10Full : (bytes innerBuf (outBs ++ List.replicate (16688 - innerLen) 0) ⋆
          (P_caller ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)) m10 := by
        rw [← hcomb]; dsimp only [P_caller, recBs, innerLen, wireLen]; fperm hm10
      dsimp only [openWipeErrExpr]
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
      refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      refine FC.Head.head_wpRoInd_call (vs := (innerBuf, 16688#64, ()))
        (by simp [vals, Arg.val, bv64_signExtend_zero])
        (hMemzero (innerBuf, 16688#64, ()) m10 _ _
          ⟨outBs ++ List.replicate (16688 - innerLen) 0, _,
           by rw [List.length_append, houtBsL, List.length_replicate,
                  show (16688#64 : BitVec 64).toNat = 16688 from rfl]; omega,
           hm10Full, fun m11 hm11 => ?_⟩)
      refine FC.Head.head_wpRoInd_let ?_
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
      refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i64]
      rw [show (16688#64 : BitVec 64).toNat = 16688 from rfl] at hm11
      dsimp only [P_caller] at hm11; exact hOutcome m11 (by framecalc using hm11)
    · rw [h1] at hrcEq; cases hrcEq
  intro hrcNe
  have hrcNe0 : rc ≠ 0#32 := ne_of_cmp_eq_false hrcNe
  rcases hOpenRes with ⟨h0, _⟩ | ⟨_, hSome⟩
  · exact absurd h0 hrcNe0
  rw [hSome] at hOutcome; dsimp only at hOutcome
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hovf
    have hovfNat : innerLen > Spec.tls13MaxInnerPlainLen := by
      dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits, Spec.tls13MaxInnerPlainLen] at hovf ⊢
      simp only [BitVec.ult, decide_eq_true_eq, show (16385 : BitVec 64).toNat = 16385 from rfl]
        at hovf
      have hofN : (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)).toNat = innerLen := hinBvNat
      rw [hofN] at hovf; omega
    rw [ite_eq_left hovfNat] at hOutcome; dsimp only [openOutcomePost] at hOutcome
    exact open_wipe_err_wp (P_caller := P_caller) (alert := 22#32) hMemzero hinLe houtBsL
      (by dsimp only [P_caller, recBs, innerLen, wireLen]; fperm hm10)
      (fun mOut hmOut => hOutcome mOut (by fperm hmOut))
  intro hnotOvf
  have hnotOvfNat : ¬ (innerLen > Spec.tls13MaxInnerPlainLen) := by
    dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits, Spec.tls13MaxInnerPlainLen] at hnotOvf ⊢
    simp only [BitVec.ult, decide_eq_false_iff_not, show (16385 : BitVec 64).toNat = 16385 from rfl]
      at hnotOvf
    have hofN : (BitVec.ofNat 64 (b3.toNat * 256 + b4.toNat - 16)).toNat = innerLen := hinBvNat
    rw [hofN] at hnotOvf; omega
  rw [ite_eq_right hnotOvfNat] at hOutcome
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  have hld0 : loadVal (roLoadMem ro.mem m10) i8
      (recPtr + BitVec.signExtend 64 (0 : BitVec 32)) = some b0.toBitVec := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from bv64_signExtend_zero]
    have h := load_byte_off_ro ro recPtr recBs recBs.length 0
      (bytes innerBuf outBs ⋆
       bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16688 - innerLen) 0) ⋆
       Eq (actx.At actxPtr) ⋆ bytes outPtPtr outPtOld ⋆ cell64 outLenPtr oldLen ⋆
       cell (t := i8) outTypePtr oldType ⋆ R ⋆
       region noncePtr 12 ⋆ region iovPtr 24 ⋆ region adPtr 16)
      m10 rfl (by simp [recBs]) (by simp [recBs, hrestL]; omega)
      (by dsimp only [recBs, innerLen, wireLen]; framecalc using hm10)
    simpa [recBs] using h
  refine FC.Head.head_wpRoInd_load rfl hld0
    (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)))
  · intro hb0Ne
    have hb0Ne' : (b0 != Spec.ssl3RtApplicationData) = true := by
      dsimp only [vals, Arg.val, lift1, liftCmp, CmpOp.evalBits] at hb0Ne
      have hne : b0 ≠ 23 := fun heq => by subst heq; exact absurd hb0Ne (by decide)
      simp [Spec.ssl3RtApplicationData, bne, beq_false_of_ne hne]
    rw [ite_eq_left hb0Ne'] at hOutcome; dsimp only [openOutcomePost] at hOutcome
    exact open_wipe_err_wp (P_caller := P_caller) (alert := 50#32) hMemzero hinLe houtBsL
      (by dsimp only [P_caller, recBs, innerLen, wireLen]; fperm hm10)
      (fun mOut hmOut => hOutcome mOut (by fperm hmOut))
  intro hb0Eq
  have hb0Eq' : b0 = 23 := (bssl_zext8_32_eq_iff b0.toBitVec 23).mp (eq_of_cmp_ne_false hb0Eq)
  rw [ite_eq_right (by rw [hb0Eq']; decide)] at hOutcome
  refine wpRoInd_bssl_unpad_rev_loop (inner := outBs) (by rw [hinBvNat]; exact houtBsL)
    (by fperm hm10) ?_
  intro hScan
  generalize hTup : encodeUnpadState (Tls13.tls13UnpadRevLoop outBs outBs.length (false, 0, 0))
    = tup at hScan ⊢
  rcases tup with ⟨found, foundIdx, foundType⟩
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro hf0
    rcases hScan with ⟨_, hNone⟩ | ⟨h1, _⟩
    · rw [hNone] at hOutcome; dsimp only [openOutcomePost] at hOutcome
      exact open_wipe_err_wp (P_caller := P_caller) (alert := 51#32) hMemzero hinLe houtBsL
        (by dsimp only [P_caller, recBs, innerLen, wireLen]; fperm hm10)
        (fun mOut hmOut => hOutcome mOut (by fperm hmOut))
    · rw [h1] at hf0; exact absurd hf0 (by decide)
  · intro hf1
    rcases hScan with ⟨h0, _⟩ | ⟨_, hIdxLt, hSomeU⟩
    · rw [h0] at hf1; exact absurd hf1 (by decide)
    rw [hSomeU] at hOutcome
    exact bssl_tls_open_record_post_unpad_wp hMemzero hMemcpy hinLe houtBsL (by omega) hm10 hOutcome


#assert_std3 sext64_63_mod64
#assert_std3 list_getD_eq_getElem'
#assert_std3 unpadStAt_shift
#assert_std3 unpad_rev_step
#assert_std3 unpad_final_disj
#assert_std3 eq_of_cmp_eq_true
#assert_std3 ne_of_cmp_eq_false
#assert_std3 eq_of_cmp_ne_false
#assert_std3 bv64_sext_2
#assert_std3 bv64_sext_3
#assert_std3 bv64_sext_4
#assert_std3 bv64_sext_8_mod64
#assert_std3 neg_zext_20
#assert_std3 bv64_add_one_eq_zero_iff
#assert_std3 bv64_u16be_eq
#assert_std3 bv32_u16be_eq
#assert_std3 rec_ver_eq_771_iff
#assert_std3 bytes_append_eq'
#assert_std3 replicate_add_eq'
#assert_std3 sep_carry_ro_disj'
#assert_std3 unwind_stack'
#assert_std3 ssl_aead_ctx_split_state'
#assert_std3 c0ArrToBytes_u8_eq'
#assert_std3 c0ArrToByteList_length'
#assert_std3 open_hdBase
#assert_std3 open_hdM8
#assert_std3 open_post_openv_pack
#assert_std3 repack_mem'
#assert_std3 open_recBs_cons5
#assert_std3 bssl_tls_open_record_post_unpad_wp
#assert_std3 bssl_tls_open_record_post_openv_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.RecordOpen
