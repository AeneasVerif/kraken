/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.TlsRecord
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Chunk 3 FSM/Finished Helpers (`Proofs.Ssl.Tls13Server.FsmFinHelpers`)

FrameCalc V2.9 helpers (`0` `public section`, `set_option framecalc.check true`, `#assert_std3` on
all exported theorems) shared across `srv_fin_verify_and_switch`, `bssl_tls13_server_fin_step`,
`bssl_tls13_server_step`, and `bssl_tls13_server_feed_bytes`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure BitVec, Cipher, AEAD, OpenOutcome, & Alert Helpers -/

public theorem alert_byte_eq_ff (alert : BitVec 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32)) =
      UInt8.ofNat (alert.toNat % 256) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, UInt8.toNat_toBitVec, UInt8.toNat_ofNat']

public theorem seal_alert_ok_len_ff (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (al : UInt8) (hseq : seq.toBitVec ≠ 0xffffffffffffffff#64) :
    ∃ sealed, tlsRecordSealBssl c keys seq [2, al] 21 0 = .ok sealed ∧ sealed.length = 24 := by
  have hlt : seq.toNat < 2 ^ 64 - 1 := by
    have hlt2 := seq.toBitVec.isLt
    have hne : seq.toNat ≠ 2 ^ 64 - 1 := fun h => hseq (BitVec.eq_of_toNat_eq h)
    have : seq.toBitVec.toNat = seq.toNat := rfl
    omega
  refine ⟨tls13RecordSeal c keys seq [2, al] 21 0, ?_, ?_⟩
  · unfold tlsRecordSealBssl
    have hseqNe : ¬ seq = 18446744073709551615 := fun h => by
      have : seq.toNat = 2 ^ 64 - 1 := by rw [h]; decide
      omega
    simp [hseqNe, tls13MaxInnerPlainLen]
  · dsimp only [tls13RecordSeal]
    rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
      tls13PackInnerPlaintext_length]
    rfl

public theorem srvFailEmitBytes_len_le_30 (hs : SSL_HANDSHAKE) (alert : BitVec 32)
    (allowPlain : Bool) (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) :
    (srvFailEmitBytes hs alert allowPlain wrAead?).length ≤ 30 := by
  unfold srvFailEmitBytes
  split
  · cases wrAead? with
    | none => simp
    | some ck =>
      rcases ck with ⟨c, keys⟩
      dsimp only
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · cases hres : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
            [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 with
        | error _ => simp
        | ok sealed =>
          unfold tlsRecordSealBssl at hres
          have : UInt64.ofBitVec hs.write_aead.seq = 18446744073709551615 := by
            apply UInt64.toBitVec_inj.mp; simpa using hseq
          simp [this] at hres
      · obtain ⟨sealed, hSeal, hLen⟩ := seal_alert_ok_len_ff c keys
          (UInt64.ofBitVec hs.write_aead.seq) (UInt8.ofNat (alert.toNat % 256))
          (by simpa using hseq)
        have hSeal' : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
            [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .ok sealed := hSeal
        rw [hSeal']; dsimp only; rw [List.length_append, hLen]
        split <;> simp [ccsRecordBytes]
  · split
    · simp [plainFatalAlertBytes]
    · simp

public theorem srvFailEmitOutMem_elim {hs : SSL_HANDSHAKE} {alert : BitVec 32}
    {allowPlain : Bool} {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    {outPtr outLenPtr : BitVec 64} {outCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hLenNN : outLenPtr ≠ 0#64) (hCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hm : (SrvFailEmitOutMem hs alert allowPlain wrAead? outPtr outLenPtr outCap 0#64 ⋆ F) m) :
    ∃ (outBs : List UInt8) (outLen' : BitVec 64),
      outBs.length = outLen'.toNat ∧ outLen'.toNat ≤ outCap ∧
      (outPtr = 0#64 → outBs = [] ∧ outLen' = 0#64) ∧
      ((if outPtr = 0#64 then emp
        else Eq (outBs.At outPtr) ⋆ region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
        cell64 outLenPtr outLen' ⋆ F) m := by
  unfold SrvFailEmitOutMem at hm
  by_cases hOut : outPtr = 0#64
  · rw [ite_eq_left (Or.inl hOut), ite_eq_left hOut, ite_eq_right hLenNN] at hm
    refine ⟨[], 0#64, rfl, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [ite_eq_left hOut]; exact hm
  · have hno : ¬ (outPtr = 0#64 ∨ outLenPtr = 0#64) := by rintro (h | h) <;> contradiction
    rw [ite_eq_right hno] at hm
    obtain ⟨h30, _⟩ := hCap hOut
    by_cases hsat : hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.write_aead.seq = 0xffffffffffffffff#64
    · rw [ite_eq_left hsat] at hm
      refine ⟨[], 0#64, rfl, Nat.zero_le _, fun h => absurd h hOut, ?_⟩
      rw [ite_eq_right hOut]
      simp only [BitVec.add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
      have hnil : Eq (([] : List UInt8).At outPtr) = emp := bytes_nil_eq_emp outPtr
      rw [hnil]; framecalc using hm
    · rw [ite_eq_right hsat] at hm
      let bs := srvFailEmitBytes hs alert allowPlain wrAead?
      have hbsLe : bs.length ≤ 30 := srvFailEmitBytes_len_le_30 hs alert allowPlain wrAead?
      have hto : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨bs, BitVec.ofNat 64 bs.length, hto.symm, by omega, fun h => absurd h hOut, ?_⟩
      rw [ite_eq_right hOut, hto]
      exact hm

private theorem tls13AeadOpen_some_len (c : Tls13Cipher) (key iv12 aad ctTag pt : List UInt8)
    (h : tls13AeadOpen c key iv12 aad ctTag = some pt) : pt.length = ctTag.length - 16 := by
  dsimp only [tls13AeadOpen] at h
  split at h
  · cases h
  · have htk : (ctTag.take (ctTag.length - 16)).length = ctTag.length - 16 :=
      List.length_take_of_le (by omega)
    cases c
    · dsimp only [AesGcm.aes128GcmOpen] at h; split at h
      · injection h with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
      · cases h
    · dsimp only [AesGcm.aes256GcmOpen] at h; split at h
      · injection h with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
      · cases h
    · dsimp only [ChaChaPoly.aead_chacha20_poly1305_open] at h; split at h
      · split at h
        · injection h with hpt; subst hpt; rw [ChaChaPoly.chacha20_xor_length, htk]
        · cases h
      · cases h

private theorem tls13UnpadInner_len_lt :
    ∀ (bs content : List UInt8) (ct : UInt8),
      tls13UnpadInnerPlaintext bs = some (content, ct) → content.length + 1 ≤ bs.length
  | [], _, _, h => by cases h
  | b :: rest, content, ct, h => by
    unfold tls13UnpadInnerPlaintext at h
    cases hr : tls13UnpadInnerPlaintext rest with
    | some p =>
      rcases p with ⟨pBs, pCt⟩
      rw [hr] at h; dsimp only at h; injection h with hEq; injection hEq with hc hct
      subst hc hct
      have ih := tls13UnpadInner_len_lt rest pBs pCt hr
      simp; omega
    | none =>
      rw [hr] at h; dsimp only at h
      by_cases hb0 : b = 0
      · simp [hb0] at h
      · simp [hb0] at h; rcases h with ⟨rfl, _⟩; simp

public theorem bsslOpenOutcome_ok_bounds {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    {seq : UInt64} {recBs content : List UInt8} {ctype : UInt8}
    (hok : bsslOpenOutcome c keys seq recBs = .ok content ctype) :
    content.length ≤ 16384 ∧ content.length < recBs.length ∧
      (ctype = 21 ∨ ctype = 22 → 0 < content.length) := by
  cases recBs with
  | nil => cases hok
  | cons b0 r1 => cases r1 with
  | nil => cases hok
  | cons b1 r2 => cases r2 with
  | nil => cases hok
  | cons b2 r3 => cases r3 with
  | nil => cases hok
  | cons b3 r4 => cases r4 with
  | nil => cases hok
  | cons b4 rest =>
    dsimp only [bsslOpenOutcome] at hok
    split at hok; · cases hok
    rename_i hlen
    simp only [bne_iff_ne, ne_eq, Classical.not_not] at hlen
    split at hok; · cases hok
    split at hok; · cases hok
    split at hok; · cases hok
    split at hok; · cases hok
    cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
        [b0, b1, b2, b3, b4] rest with
    | none => rw [ha] at hok; cases hok
    | some inner =>
      rw [ha] at hok; dsimp only at hok
      split at hok; · cases hok
      rename_i hmax
      split at hok; · cases hok
      cases hu : tls13UnpadScanBssl inner with
      | none => rw [hu] at hok; cases hok
      | some p =>
        rcases p with ⟨cnt, ct⟩
        rw [hu] at hok; dsimp only at hok
        split at hok; · cases hok
        split at hok; · cases hok
        rename_i hneEmpty
        injection hok with h1 h2; subst h1 h2
        have hIL := tls13AeadOpen_some_len c _ _ _ _ inner ha
        rw [tls13UnpadScanBssl_eq_unpad] at hu
        have hCL := tls13UnpadInner_len_lt inner cnt ct hu
        have hM : tls13MaxInnerPlainLen = 16385 := rfl
        refine ⟨by omega, by simp; omega, fun hct => ?_⟩
        cases cnt with
        | nil =>
          exfalso; apply hneEmpty
          rcases hct with rfl | rfl <;> rfl
        | cons _ _ => simp

public theorem beU24_toNat_lt (b0 b1 b2 : UInt8) :
    (beU24 [b0, b1, b2] 0).toNat < 2 ^ 24 := by
  dsimp only [beU24, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hlt : ∀ (x : BitVec 32), (∀ i, 24 ≤ i → i < 32 → x.getLsbD i = false) →
      x.toNat < 2 ^ 24 := by
    intro x hx
    have hsw : x = (x.setWidth 24).setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h24 : i < 24
      · simp [h24]
      · simp [h24, hx i (by omega) hi]
    rw [hsw, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (x.setWidth 24).isLt (by decide))]
    exact (x.setWidth 24).isLt
  have hbv8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false := fun b k hk => by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hk))
  apply hlt; intro i hi1 hi2
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hi2, decide_true, Bool.true_and, show ¬ i < 8 by omega, show ¬ i < 16 by omega,
    hbv8 b0 (i - 16) (by omega), hbv8 b1 (i - 8) (by omega), hbv8 b2 i (by omega)]
  simp

public theorem evpAeadRo_cipher {ro : RoState} (h : EvpAeadRo ro) (c : Tls13Cipher) :
    EvpAeadCipherRo ro c := by
  cases c with
  | aes128GcmSha256 => exact h.1
  | aes256GcmSha384 => exact h.2.1
  | chacha20Poly1305Sha256 => exact h.2.2

public theorem srvAeadState_set_seq {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq' : BitVec 64}
    (h : SrvAeadState ro actx (some (c, keys))) :
    SrvAeadState ro (actx.set_seq seq') (some (c, keys)) := by
  obtain ⟨hInv, hVt⟩ := h
  refine ⟨?_, hVt⟩
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, h12, h13, h14⟩

public theorem srvAeadState_of_inv {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys}
    (hInv : SslAeadCtxInv ro actx c keys 0) (hRo : EvpAeadCipherRo ro c) :
    SrvAeadState ro actx (some (c, keys)) ∧ actx.seq = 0#64 := by
  have hseq : actx.seq = 0#64 := hInv.2.2.2.2.2.2.2.2.2.2.1
  have haddr : ro.addr (evpAeadSym c) = some actx.ctx.aead := hInv.2.2.1
  obtain ⟨ap, hroAddr, _, hVt⟩ := hRo
  rw [haddr] at hroAddr; injection hroAddr with hEq; subst hEq
  refine ⟨⟨?_, hVt⟩, hseq⟩
  simpa [hseq] using hInv

public theorem hsAeadVtablesRo_of_srvAead {ro : RoState} {m : Mem 64} {hs : SSL_HANDSHAKE}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    (hDisj : m.inter ro.mem = ∅)
    (hRd : SrvAeadState ro hs.read_aead rdAead?)
    (hWr : SrvAeadState ro hs.write_aead wrAead?) :
    HsAeadVtablesRo ro m hs := by
  constructor
  · intro hne
    cases rdAead? with
    | none => exact absurd hRd hne
    | some _ => exact ⟨hDisj, hRd.2⟩
  · intro hne
    cases wrAead? with
    | none => exact absurd hWr hne
    | some _ => exact ⟨hDisj, hWr.2⟩

public theorem c0ArrToByteList_setPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n)
    (bs : List UInt8) (hle : bs.length ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  unfold c0ArrSetPrefix
  have hlen : (bs ++ (c0ArrToByteList xs).drop bs.length).length = n := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  rw [c0ArrToByteList_fromBytes n _ hlen, List.take_left]

public theorem cipherIdToCipher?_hlen_eq {cid : BitVec 16} {c : Tls13Cipher}
    (h : cipherIdToCipher? cid = some c) :
    (if cid = 0x1302#16 then 48 else 32) = c.hash.digestLen := by
  unfold cipherIdToCipher? cipherFromId? at h
  split at h
  · injection h with hc; subst hc
    have hne : cid ≠ 0x1302#16 := by
      intro heq; subst heq; rename_i h1; exact absurd h1 (by decide)
    simp [hne, Tls13Cipher.hash, Tls13Hash.digestLen]
  · split at h
    · injection h with hc; subst hc
      rename_i _ h2
      have heq : cid = 0x1302#16 := by
        have := congrArg UInt16.toBitVec (beq_iff_eq.mp h2)
        simpa [tlsCipherAes256GcmSha384] using this
      simp [heq, Tls13Cipher.hash, Tls13Hash.digestLen]
    · split at h
      · injection h with hc; subst hc
        have hne : cid ≠ 0x1302#16 := by
          intro heq; subst heq; rename_i _ _ h3; exact absurd h3 (by decide)
        simp [hne, Tls13Cipher.hash, Tls13Hash.digestLen]
      · cases h

public theorem cipher_keyLen_16_or_32 (c : Tls13Cipher) :
    c.keyLen = 16 ∨ c.keyLen = 32 := by
  cases c <;> simp [Tls13Cipher.keyLen]

public theorem cipher_digestLen_32_or_48 (c : Tls13Cipher) :
    c.hash.digestLen = 32 ∨ c.hash.digestLen = 48 := by
  cases c <;> simp [Tls13Cipher.hash, Tls13Hash.digestLen]

/-! ## 2. Memory, `.rodata` Disjointness, `stackalloc`, & Struct Framing Helpers -/

public theorem stackalloc_ne_zero_of_reserved {ro : RoState} {m m_all : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hRes : tlsBothNullReserved ro m) (hPos : 0 < bs.length)
    (hm : (Eq m ⋆ bytes p bs) m_all) (hRo : (bs.At p).inter ro.mem = ∅) :
    p ≠ 0#64 := by
  intro hp; subst hp
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 :=
    (mem_At_iff bs 0#64 0#64).mpr ⟨0, hPos, by simp⟩
  rcases hRes with h0m | h0ro
  · obtain ⟨m1, m2, _, hd, rfl, rfl⟩ := sep_iff.mp hm
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨h0m, h0in⟩
  · have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hRo 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨h0in, h0ro⟩

public theorem tlsBothNullReserved_of_dom_eq {ro : RoState} {m m' : Mem 64}
    (hRes : tlsBothNullReserved ro m) (hdom : ∀ k, k ∈ m → k ∈ m') :
    tlsBothNullReserved ro m' :=
  hRes.elim (fun h => Or.inl (hdom 0#64 h)) Or.inr

public theorem sep_eq_rem_intro_ff {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ m_rem, (A ⋆ Eq m_rem) m ∧ B m_rem := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩, h2⟩

public theorem sep_eq_rem_elim_ff {A B : Mem 64 → Prop} {m_rem m' : Mem 64}
    (hb : B m_rem) (h : (A ⋆ Eq m_rem) m') : (A ⋆ B) m' := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  cases h2
  exact sep_iff.mpr ⟨m1, m_rem, hu, hd, h1, hb⟩

public theorem at_mem_same_len {p : BitVec 64} {a b : List UInt8} (hl : a.length = b.length)
    (k : BitVec 64) : k ∈ a.At p ↔ k ∈ b.At p := by
  simp only [mem_At_iff, hl]

public theorem sep_replace_bytes_ro_disj {p : BitVec 64} {a b : List UInt8} {m_rem m m' r : Mem 64}
    (hl : a.length = b.length) (hdisj : m.inter r = ∅)
    (hm : (Eq (a.At p) ⋆ Eq m_rem) m) (hm' : (Eq (b.At p) ⋆ Eq m_rem) m') :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') := by
  obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu', _, rfl, rfl⟩ := sep_iff.mp hm'
  rw [← hu] at hdisj
  refine ⟨?_, fun k hk => ?_⟩
  · rw [← hu']
    exact inter_union_empty (at_inter_empty_of_len_eq hl (inter_of_union_left hdisj))
      (inter_of_union_right hdisj)
  · rw [← hu] at hk; rw [← hu']
    rcases Std.ExtHashMap.mem_union_iff.mp hk with h1 | h2
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl ((at_mem_same_len hl k).mp h1))
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr h2)

public theorem sep_replace_hs_ro_disj {hsPtr : BitVec 64} {hs hs' : SSL_HANDSHAKE}
    {m_rem m m' r : Mem 64} (hdisj : m.inter r = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m') :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') :=
  sep_replace_bytes_ro_disj (by simp [SSL_HANDSHAKE.toBytes_length]) hdisj hm hm'

public theorem sep_replace_ctx_ro_disj {ctxPtr : BitVec 64} {ctx ctx' : SSL_SERVER_CTX}
    {m_rem m m' r : Mem 64} (hdisj : m.inter r = ∅)
    (hm : (Eq (ctx.At ctxPtr) ⋆ Eq m_rem) m) (hm' : (Eq (ctx'.At ctxPtr) ⋆ Eq m_rem) m') :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') :=
  sep_replace_bytes_ro_disj (by simp [SSL_SERVER_CTX.toBytes_length]) hdisj hm hm'

public theorem sep_replace_cell64_ro_disj {p v v' : BitVec 64}
    {m_rem m m' r : Mem 64} (hdisj : m.inter r = ∅)
    (hm : (cell64 p v ⋆ Eq m_rem) m) (hm' : (cell64 p v' ⋆ Eq m_rem) m') :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') :=
  sep_replace_bytes_ro_disj (by simp [Int.toBytes_length]) hdisj hm hm'

public theorem sep_replace_region_ro_disj {p : BitVec 64} {n : Nat}
    {m_rem m m' r : Mem 64} (hdisj : m.inter r = ∅)
    (hm : (region p n ⋆ Eq m_rem) m) (hm' : (region p n ⋆ Eq m_rem) m') :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') := by
  obtain ⟨_, _, hu, hd, ⟨a, ha, rfl⟩, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu', hd', ⟨b, hb, rfl⟩, rfl⟩ := sep_iff.mp hm'
  exact sep_replace_bytes_ro_disj (ha.trans hb.symm) hdisj
    (sep_iff.mpr ⟨a.At p, m_rem, hu, hd, rfl, rfl⟩)
    (sep_iff.mpr ⟨b.At p, m_rem, hu', hd', rfl, rfl⟩)

public theorem ctx_split_hs_ff (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) :
    Eq (ctx.At ctxPtr) =
      (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) := by
  change bytes ctxPtr ctx.toBytes = _
  rw [bytes_split_n ctxPtr ctx.toBytes 2752 (by simp [SSL_SERVER_CTX.toBytes_length])
    (by simp [SSL_SERVER_CTX.toBytes_length])]
  have hhs : ctx.toBytes.take 2752 = ctx.hs.toBytes := by simpa using SSL_SERVER_CTX.slice_hs ctx
  rw [hhs]; rfl

public theorem ctx_repack_hs_ff (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (hs' : SSL_HANDSHAKE) :
    (Eq (hs'.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) =
      Eq ((ctx.set_hs hs').At ctxPtr) := by
  rw [ctx_split_hs_ff ctxPtr (ctx.set_hs hs')]
  have h1 : (ctx.set_hs hs').hs = hs' := rfl
  have h2 : (ctx.set_hs hs').toBytes.drop 2752 = ctx.toBytes.drop 2752 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes]; simp [SSL_HANDSHAKE.toBytes_length]
  rw [h1, h2]

@[expose] public def hsFieldFrame (hs : SSL_HANDSHAKE) (hsPtr : BitVec 64) (off n : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
  (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R)

public theorem hs_focus_field_ff {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = bs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (bs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm
  rw [hslice] at hf; exact hf

public theorem hs_repack_field_ff {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : bs.length = n) (hfit : off + n ≤ 2752)
    (hset : hs.toBytes.take off ++ bs ++ hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (bs.At (hsPtr + BitVec.ofNat 64 off)) ⋆ hsFieldFrame hs hsPtr off n R) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m :=
  sep_slice_repack hsPtr hs.toBytes bs hs'.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hl hfit (by decide) hset hm

public theorem hs_memzero_arr_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr ptr : BitVec 64} {off n : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrZero n) ++ hs.toBytes.drop (off + n) =
      hs'.toBytes)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hptr : ptr = hsPtr + BitVec.ofNat 64 off)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
        (Arg.var ptr, Arg.imm (BitVec.ofNat 64 n), ()) e) m := by
  have hn_to : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfoc := hs_focus_field_ff hfit hslice hm
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨hsFieldFrame hs hsPtr off n R,
    by rw [hptr, hn_to]; have hL := c0ArrToByteList_length arr; framecalc using hfoc,
    fun m' hm' => ?_⟩
  rw [hptr, hn_to, show List.replicate n (0 : UInt8) = c0ArrToByteList (c0ArrZero n) from
    (c0ArrToBytes_c0ArrZero n).symm] at hm'
  exact hk m' (hs_repack_field_ff (c0ArrToByteList_length _) hfit hset hm')

public theorem hs_zero_step_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64} {off n : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrZero n) ++ hs.toBytes.drop (off + n) =
      hs'.toBytes)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm (BitVec.ofNat 64 off), ()) } fun p1 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p1.fst, Arg.var s0.fst, ()) } fun p2 =>
       .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
         (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 n), ()) e) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  exact hs_memzero_arr_wp hMemzero hfit hslice hset hm
    (by rw [bv64_signExtend_zero, BitVec.add_zero]) hk

/-! ## 3. `TranscriptStructMem` Materialization (Preserving `buffer` & `buffer_cap`) -/

private theorem bv64_add_ofNat_ff (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem transcriptHdrMem_to_bytes_ff {trPtr mdPtr : BitVec 64} {act err : BitVec 32}
    {blen bcap bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptHdrMem trPtr mdPtr act err blen bcap bufPtr m) :
    ∃ bs : List UInt8, bs.length = 40 ∧ m = bs.At trPtr ∧
      (bs.drop 24).take 8 = Int.toBytes 8 bcap.toInt ∧
      (bs.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt := by
  unfold TranscriptHdrMem at hm
  rw [cell_i32_eq_bytes, cell_i32_eq_bytes] at hm
  dsimp only [bytes, cell64] at hm
  let b0 := Int.toBytes 8 mdPtr.toInt
  let b1 := Int.toBytes 4 act.toInt
  let b2 := Int.toBytes 4 err.toInt
  let b3 := Int.toBytes 8 blen.toInt
  let b4 := Int.toBytes 8 bcap.toInt
  let b5 := Int.toBytes 8 bufPtr.toInt
  have hl0 : b0.length = 8 := Int.toBytes_length 8 _
  have hl1 : b1.length = 4 := Int.toBytes_length 4 _
  have hl2 : b2.length = 4 := Int.toBytes_length 4 _
  have hl3 : b3.length = 8 := Int.toBytes_length 8 _
  have hl4 : b4.length = 8 := Int.toBytes_length 8 _
  have hl5 : b5.length = 8 := Int.toBytes_length 8 _
  let bs := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5
  have hbsL : bs.length = 40 := by
    simp only [bs, List.length_append, hl0, hl1, hl2, hl3, hl4, hl5]
  have hAt : Eq (bs.At trPtr) m := by
    have h45 : Eq ((b4 ++ b5).At (trPtr + 24#64)) =
        (Eq (b4.At (trPtr + 24#64)) ⋆ Eq (b5.At (trPtr + 32#64))) := by
      rw [Mem.At_append_sep b4 b5 (trPtr + 24#64) (by omega), hl4, bv64_add_ofNat_ff]
    have h345 : Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64)) =
        (Eq (b3.At (trPtr + 16#64)) ⋆ Eq ((b4 ++ b5).At (trPtr + 24#64))) := by
      rw [Mem.At_append_sep b3 (b4 ++ b5) (trPtr + 16#64) (by simp [hl3, hl4, hl5]), hl3,
        bv64_add_ofNat_ff]
    have h2345 : Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64)) =
        (Eq (b2.At (trPtr + 12#64)) ⋆ Eq ((b3 ++ (b4 ++ b5)).At (trPtr + 16#64))) := by
      rw [Mem.At_append_sep b2 _ (trPtr + 12#64) (by simp [hl2, hl3, hl4, hl5]), hl2,
        bv64_add_ofNat_ff]
    have h12345 : Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64)) =
        (Eq (b1.At (trPtr + 8#64)) ⋆ Eq ((b2 ++ (b3 ++ (b4 ++ b5))).At (trPtr + 12#64))) := by
      rw [Mem.At_append_sep b1 _ (trPtr + 8#64) (by simp [hl1, hl2, hl3, hl4, hl5]), hl1,
        bv64_add_ofNat_ff]
    have h012345 : Eq ((b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5))))).At trPtr) =
        (Eq (b0.At trPtr) ⋆ Eq ((b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))).At (trPtr + 8#64))) := by
      rw [Mem.At_append_sep b0 _ trPtr (by simp [hl0, hl1, hl2, hl3, hl4, hl5]), hl0]
    have hassoc : bs = b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))) := by simp [bs]
    rw [hassoc, h012345, h12345, h2345, h345, h45]
    fperm hm
  have hcap : (bs.drop 24).take 8 = b4 := by
    have hpre : (b0 ++ b1 ++ b2 ++ b3).length = 24 := by
      simp only [List.length_append, hl0, hl1, hl2, hl3]
    have hass : bs = (b0 ++ b1 ++ b2 ++ b3) ++ (b4 ++ b5) := by simp [bs]
    rw [hass, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hbuf : (bs.drop 32).take 8 = b5 := by
    have hpre : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 32 := by
      simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]
    change ((b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).drop 32).take 8 = b5
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.take_of_length_le (by omega)]
  exact ⟨bs, hbsL, hAt.symm, hcap, hbuf⟩

private theorem array_i32_to_bytes_ff {p : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64}
    (hlen : 4 * xs.length ≤ 2 ^ 64) (hm : array (t := i32) p xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    rw [cell_i32_eq_bytes] at h1; dsimp only [bytes] at h1
    have h1' : m1 = (Int.toBytes 4 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 4 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 4#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 4 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 4 x.toInt).At p) ⋆ Eq (bs2.At (p + 4#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 4 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem array64_to_bytes_ff {p : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (hlen : 8 * xs.length ≤ 2 ^ 64) (hm : array64 p xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ m = bs.At p := by
  induction xs generalizing p m with
  | nil =>
    have h0 : ([] : List UInt8).At p = ∅ :=
      (eq_empty_eq_emp ▸
        (congrFun (region_zero (a := p)) (([] : List UInt8).At p)).mp ⟨[], rfl, rfl⟩).symm
    exact ⟨[], rfl, by rw [h0]; exact emp_iff.mp hm⟩
  | cons x tl ih =>
    simp only [array64] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨bs2, hl2, rfl⟩ := ih (by simp at hlen; omega) h2
    have h1' : m1 = (Int.toBytes 8 x.toInt).At p := h1.symm
    have htot : (Int.toBytes 8 x.toInt).length + bs2.length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, hl2]; simp at hlen; omega
    have hsep : (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) m :=
      sep_iff.mpr ⟨m1, bs2.At (p + 8#64), hu, hd, h1'.symm, rfl⟩
    rw [← show Eq (((Int.toBytes 8 x.toInt) ++ bs2).At p) =
      (Eq ((Int.toBytes 8 x.toInt).At p) ⋆ Eq (bs2.At (p + 8#64))) by
        rw [Mem.At_append_sep _ _ p htot, Int.toBytes_length]] at hsep
    exact ⟨Int.toBytes 8 x.toInt ++ bs2,
      by rw [List.length_append, Int.toBytes_length, hl2]; simp; omega, hsep.symm⟩

private theorem hashCtxMem_to_bytes_ff {h : Tls13Hash} {acc : List UInt8} {p : BitVec 64}
    {m : Mem 64} (hm : HashCtxMem h acc p m) :
    ∃ bs : List UInt8, bs.length = 208 ∧ m = bs.At p := by
  cases h with
  | sha256 =>
    unfold HashCtxMem Sha256CtxMem at hm
    have hr : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have htailL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
      unfold HmacHkdf.sha256Tail; rw [List.length_drop]; omega
    have hm_r : (array (t := i32) p (HmacHkdf.sha256Chain acc).toWords ⋆
        (cell (t := i32) (p + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
        (cell (t := i32) (p + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
        (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆
        (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        (cell (t := i32) (p + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
        (cell (t := i32) (p + 108#64) 32#32 ⋆ region (p + 112#64) 96))))))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    have hwl : (HmacHkdf.sha256Chain acc).toWords.length = 8 := rfl
    obtain ⟨ba, hbaL, rfl⟩ := array_i32_to_bytes_ff (by rw [hwl]; decide) hma
    have hba32 : ba.length = 32 := by rw [hwl] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨mc, m3, huc, hdc, hmc, hm3⟩ := sep_iff.mp hm2
    obtain ⟨md, m4, hud, hdd, hmd, hm4⟩ := sep_iff.mp hm3
    obtain ⟨me, m5, hue, hde, ⟨be, hbeL, rfl⟩, hm5⟩ := sep_iff.mp hm4
    obtain ⟨mf, m6, huf, hdf, hmf, hm6⟩ := sep_iff.mp hm5
    obtain ⟨mg, m7, hug, hdg, hmg, ⟨breg, hbregL, rfl⟩⟩ := sep_iff.mp hm6
    rw [cell_i32_eq_bytes] at hmb hmc hmf hmg; dsimp only [bytes] at hmb hmc hmf hmg
    let bb := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8)).toInt
    let bc := Int.toBytes 4 (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)).toInt
    let bd := HmacHkdf.sha256Tail acc
    let bf := Int.toBytes 4 (BitVec.ofNat 32 (acc.length % 64)).toInt
    let bg := Int.toBytes 4 (32#32 : BitVec 32).toInt
    have hbdL : bd.length = acc.length % 64 := htailL
    let bs := ba ++ bb ++ bc ++ bd ++ be ++ bf ++ bg ++ breg
    have hbsL : bs.length = 208 := by
      simp only [bs, bb, bc, bf, bg, List.length_append, Int.toBytes_length,
        hba32, hbdL, hbeL, hbregL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 32#64)) ⋆ Eq (bc.At (p + 36#64)) ⋆
          Eq (bd.At (p + 40#64)) ⋆ Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64))) ⋆
          Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m := by
        have h6 : (Eq (bg.At (p + 108#64)) ⋆ Eq (breg.At (p + 112#64))) m6 :=
          sep_iff.mpr ⟨mg, breg.At _, hug, hdg, hmg, rfl⟩
        have h5 : (Eq (bf.At (p + 104#64)) ⋆ _) m5 := sep_iff.mpr ⟨mf, m6, huf, hdf, hmf, h6⟩
        have h4 : (Eq (be.At _) ⋆ _) m4 := sep_iff.mpr ⟨be.At _, m5, hue, hde, rfl, h5⟩
        have h3 : (Eq (bd.At _) ⋆ _) m3 := sep_iff.mpr ⟨md, m4, hud, hdd, hmd, h4⟩
        have h2 : (Eq (bc.At _) ⋆ _) m2 := sep_iff.mpr ⟨mc, m3, huc, hdc, hmc, h3⟩
        have h1 : (Eq (bb.At _) ⋆ _) m1 := sep_iff.mpr ⟨mb, m2, hub, hdb, hmb, h2⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, h1⟩
        fperm h0
      have hde_m : Eq ((bd ++ be).At (p + 40#64)) =
          (Eq (bd.At (p + 40#64)) ⋆
            Eq (be.At (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)))) := by
        rw [Mem.At_append_sep bd be (p + 40#64) (by rw [hbdL, hbeL]; omega), hbdL]
      have hfg_m : Eq ((bf ++ bg).At (p + 104#64)) =
          (Eq (bf.At (p + 104#64)) ⋆ Eq (bg.At (p + 108#64))) := by
        rw [Mem.At_append_sep bf bg (p + 104#64) (by simp [bf, bg, Int.toBytes_length]),
          show bf.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_ff]
      have hfgr_m : Eq (((bf ++ bg) ++ breg).At (p + 104#64)) =
          (Eq ((bf ++ bg).At (p + 104#64)) ⋆ Eq (breg.At (p + 112#64))) := by
        rw [Mem.At_append_sep (bf ++ bg) breg (p + 104#64)
            (by simp [bf, bg, Int.toBytes_length, hbregL]),
          show (bf ++ bg).length = 8 by simp [bf, bg, Int.toBytes_length], bv64_add_ofNat_ff]
      have hdefgr_m : Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64)) =
          (Eq ((bd ++ be).At (p + 40#64)) ⋆ Eq (((bf ++ bg) ++ breg).At (p + 104#64))) := by
        have hlen : (bd ++ be).length = 64 := by rw [List.length_append, hbdL, hbeL]; omega
        rw [Mem.At_append_sep (bd ++ be) _ (p + 40#64)
            (by simp [hlen, bf, bg, Int.toBytes_length, hbregL]), hlen, bv64_add_ofNat_ff]
      have hc_m : Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64)) =
          (Eq (bc.At (p + 36#64)) ⋆ Eq (((bd ++ be) ++ ((bf ++ bg) ++ breg)).At (p + 40#64))) := by
        rw [Mem.At_append_sep bc _ (p + 36#64)
            (by simp [bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bc.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_ff]
      have hb_m : Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64)) =
          (Eq (bb.At (p + 32#64)) ⋆
            Eq ((bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))).At (p + 36#64))) := by
        rw [Mem.At_append_sep bb _ (p + 32#64)
            (by simp [bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          show bb.length = 4 from Int.toBytes_length 4 _, bv64_add_ofNat_ff]
      have ha_m : Eq ((ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg))))).At p) =
          (Eq (ba.At p) ⋆
            Eq ((bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))).At (p + 32#64))) := by
        rw [Mem.At_append_sep ba _ p
            (by simp [hba32, bb, bc, bf, bg, Int.toBytes_length, hbdL, hbeL, hbregL]; omega),
          hba32]
      have hassoc : bs = ba ++ (bb ++ (bc ++ ((bd ++ be) ++ ((bf ++ bg) ++ breg)))) := by
        simp [bs]
      rw [hassoc, ha_m, hb_m, hc_m, hdefgr_m, hde_m, hfgr_m, hfg_m]
      fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩
  | sha384 =>
    unfold HashCtxMem Sha384CtxMem at hm
    have hr : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
    have htailL : (sha384Tail acc).length = acc.length % 128 := by
      unfold sha384Tail; rw [List.length_drop]; omega
    have hm_r : (array64 p (sha384Chain acc).toList ⋆
        (array64 (p + 64#64)
          [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64), BitVec.ofNat 64 acc.length] ⋆
        (Eq ((sha384Tail acc).At (p + 80#64)) ⋆
          region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128))
            (128 - acc.length % 128)))) m := by
      fperm hm
    obtain ⟨ma, m1, hua, hda, hma, hm1⟩ := sep_iff.mp hm_r
    have hll : (sha384Chain acc).toList.length = 8 := rfl
    obtain ⟨ba, hbaL, rfl⟩ := array64_to_bytes_ff (by rw [hll]; decide) hma
    have hba64 : ba.length = 64 := by rw [hll] at hbaL; exact hbaL
    obtain ⟨mb, m2, hub, hdb, hmb, hm2⟩ := sep_iff.mp hm1
    obtain ⟨bb, hbbL, rfl⟩ := array64_to_bytes_ff (by simp) hmb
    have hbb16 : bb.length = 16 := by simpa using hbbL
    obtain ⟨mc, md, huc, hdc, hmc, ⟨bd, hbdL, rfl⟩⟩ := sep_iff.mp hm2
    let bc := sha384Tail acc
    have hbcL : bc.length = acc.length % 128 := htailL
    let bs := ba ++ bb ++ bc ++ bd
    have hbsL : bs.length = 208 := by
      simp only [bs, List.length_append, hba64, hbb16, hbcL, hbdL]; omega
    have hcat : Eq (bs.At p) m := by
      have hm_all : (Eq (ba.At p) ⋆ Eq (bb.At (p + 64#64)) ⋆ Eq (bc.At (p + 80#64)) ⋆
          Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m := by
        have hcd : (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) m2 :=
          sep_iff.mpr ⟨mc, bd.At _, huc, hdc, hmc, rfl⟩
        have hbcd : (Eq (bb.At (p + 64#64)) ⋆ _) m1 :=
          sep_iff.mpr ⟨bb.At _, m2, hub, hdb, rfl, hcd⟩
        have h0 : (Eq (ba.At p) ⋆ _) m := sep_iff.mpr ⟨ba.At p, m1, hua, hda, rfl, hbcd⟩
        fperm h0
      have hcd_m : Eq ((bc ++ bd).At (p + 80#64)) =
          (Eq (bc.At (p + 80#64)) ⋆
            Eq (bd.At (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)))) := by
        rw [Mem.At_append_sep bc bd (p + 80#64) (by rw [hbcL, hbdL]; omega), hbcL]
      have hbcd_m : Eq ((bb ++ (bc ++ bd)).At (p + 64#64)) =
          (Eq (bb.At (p + 64#64)) ⋆ Eq ((bc ++ bd).At (p + 80#64))) := by
        rw [Mem.At_append_sep bb (bc ++ bd) (p + 64#64) (by simp [hbb16, hbcL, hbdL]; omega),
          hbb16, bv64_add_ofNat_ff]
      have habcd_m : Eq ((ba ++ (bb ++ (bc ++ bd))).At p) =
          (Eq (ba.At p) ⋆ Eq ((bb ++ (bc ++ bd)).At (p + 64#64))) := by
        rw [Mem.At_append_sep ba _ p (by simp [hba64, hbb16, hbcL, hbdL]; omega), hba64]
      have hassoc : bs = ba ++ (bb ++ (bc ++ bd)) := by simp [bs]
      rw [hassoc, habcd_m, hbcd_m, hcd_m]; fperm hm_all
    exact ⟨bs, hbsL, hcat.symm⟩

private theorem transcript_hdr_tail_to_struct_ff {trPtr bcap bufPtr : BitVec 64} {m : Mem 64}
    {bs1 bs2 : List UInt8} (hl1 : bs1.length = 40) (hl2 : bs2.length = 208)
    (hcap : (bs1.drop 24).take 8 = Int.toBytes 8 bcap.toInt)
    (hbuf : (bs1.drop 32).take 8 = Int.toBytes 8 bufPtr.toInt)
    (hm : (Eq (bs1.At trPtr) ⋆ Eq (bs2.At (trPtr + 40#64))) m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer_cap = bcap ∧ tr.buffer = bufPtr := by
  let bs := bs1 ++ bs2
  have hbsL : bs.length = 248 := by rw [List.length_append, hl1, hl2]
  have hAt : m = bs.At trPtr := by
    have ha := Mem.At_append_sep bs1 bs2 trPtr (by omega)
    rw [hl1] at ha
    exact (ha.symm ▸ hm).symm
  let tr := SSL_TRANSCRIPT.fromBytes bs
  have htrB : tr.toBytes = bs := SSL_TRANSCRIPT.toBytes_fromBytes bs (by omega)
  have hmod : ∀ v : BitVec 64,
      BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v := fun v => by
    rw [ofBytes_toBytes_mod 8 v.toInt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have hv := v.isLt
    have hti : v.toInt % (2 ^ (8 * 8) : Int) = (v.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    rw [hti]; omega
  have htrCap : tr.buffer_cap = bcap := by
    have hsl := SSL_TRANSCRIPT.slice_buffer_cap tr
    rw [htrB] at hsl
    have hd : ((bs1 ++ bs2).drop 24).take 8 = (bs1.drop 24).take 8 := by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl1]; omega)]
    rw [hd, hcap] at hsl
    have hi := congrArg (BitVec.ofInt 64 ∘ Int.ofBytes) hsl
    simp only [Function.comp_apply, hmod] at hi; exact hi.symm
  have htrBuf : tr.buffer = bufPtr := by
    have hsl := SSL_TRANSCRIPT.slice_buffer tr
    rw [htrB] at hsl
    have hd : ((bs1 ++ bs2).drop 32).take 8 = (bs1.drop 32).take 8 := by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hl1]; omega)]
    rw [hd, hbuf] at hsl
    have hi := congrArg (BitVec.ofInt 64 ∘ Int.ofBytes) hsl
    simp only [Function.comp_apply, hmod] at hi; exact hi.symm
  exact ⟨tr, by rw [hAt, SSL_TRANSCRIPT.At, htrB], htrCap, htrBuf⟩

public theorem transcriptStructMem_to_struct_ff {ro : RoState} {trPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {bufPtr : BitVec 64} {m : Mem 64}
    (hm : TranscriptStructMem ro trPtr bt cid? bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧
      tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap ∧ tr.buffer = bufPtr := by
  unfold TranscriptStructMem at hm
  rcases hm with ⟨_, _, hmd⟩
  cases hbt : bt.md? with
  | none =>
    rw [hbt] at hmd; rcases hmd with ⟨_, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hcap, hbuf⟩ := transcriptHdrMem_to_bytes_ff hh
      exact transcript_hdr_tail_to_struct_ff hl1 hl2 hcap hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hrest
      obtain ⟨b1, hl1, rfl, hcap, hbuf⟩ := transcriptHdrMem_to_bytes_ff hh
      exact transcript_hdr_tail_to_struct_ff hl1 hl2 hcap hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
  | some h =>
    rw [hbt] at hmd; rcases hmd with ⟨_, _, _, _, _, _, hrest⟩
    split at hrest
    · rcases hrest with ⟨_, _, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, ⟨b2, hl2, rfl⟩⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hcap, hbuf⟩ := transcriptHdrMem_to_bytes_ff hh
      exact transcript_hdr_tail_to_struct_ff hl1 hl2 hcap hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)
    · rcases hrest with ⟨_, hm1⟩
      obtain ⟨m1, m2, hu, hd, hh, hhc⟩ := sep_iff.mp hm1
      obtain ⟨b1, hl1, rfl, hcap, hbuf⟩ := transcriptHdrMem_to_bytes_ff hh
      obtain ⟨b2, hl2, rfl⟩ := hashCtxMem_to_bytes_ff hhc
      exact transcript_hdr_tail_to_struct_ff hl1 hl2 hcap hbuf
        (sep_iff.mpr ⟨b1.At trPtr, b2.At (trPtr + 40#64), hu, hd, rfl, rfl⟩)

public theorem transcriptStructMem_buffer_cap_eq {ro : RoState} {trPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {tr : SSL_TRANSCRIPT}
    (hm : TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr)) :
    tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap := by
  obtain ⟨tr', hEq, hcap, _⟩ := transcriptStructMem_to_struct_ff hm
  have hB : tr.toBytes = tr'.toBytes := by
    apply List.ext_getElem
    · rw [SSL_TRANSCRIPT.toBytes_length, SSL_TRANSCRIPT.toBytes_length]
    · intro i hi1 hi2
      have h1 := load_byte_off_ro RoState.empty trPtr tr.toBytes 248 i emp (tr.At trPtr)
        (SSL_TRANSCRIPT.toBytes_length tr) (by rw [SSL_TRANSCRIPT.toBytes_length] at hi1; exact hi1)
        (by decide) (by rw [sep_emp])
      have h2 := load_byte_off_ro RoState.empty trPtr tr'.toBytes 248 i emp (tr'.At trPtr)
        (SSL_TRANSCRIPT.toBytes_length tr')
        (by rw [SSL_TRANSCRIPT.toBytes_length] at hi2; exact hi2)
        (by decide) (by rw [sep_emp])
      rw [hEq] at h1
      have h3 : (tr.toBytes[i]'hi1).toBitVec = (tr'.toBytes[i]'hi2).toBitVec := by
        rw [h2] at h1; injection h1 with hbv; exact hbv.symm
      exact UInt8.toBitVec_inj.mp h3
  have htrEq : tr = tr' := by
    have h1 := SSL_TRANSCRIPT.fromBytes_toBytes tr
    have h2 := SSL_TRANSCRIPT.fromBytes_toBytes tr'
    rw [← h1, ← h2, hB]
  rw [htrEq, hcap]

/-! ## 4. Transcript Wipe, `fail_closed`, `fail_emit`, & `process_alert` Wrappers -/

public theorem trBuf_wipe_pre_ff (hs : SSL_HANDSHAKE) (trBuf : List UInt8)
    (hTrWf : TrBufWf hs.transcript trBuf) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (TrBufMem hs.transcript trBuf ⋆ F) m) :
    (HsTrWipePre hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
       else TrBufMem hs.transcript trBuf) ⋆ F) m := by
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hb.1
    rw [HsTrWipePre, ite_eq_left hb, ite_eq_left hb]
    rw [TrBufMem, ite_eq_right hb.1] at hm
    change (bytes hs.transcript.buffer trBuf ⋆ F) m at hm
    rw [bytes_split_n hs.transcript.buffer trBuf hs.transcript.buffer_len.toNat hle
      (by omega)] at hm
    have htkL : (trBuf.take hs.transcript.buffer_len.toNat).length =
        hs.transcript.buffer_len.toNat := List.length_take_of_le hle
    framecalc using hm
  · rw [HsTrWipePre, ite_eq_right hb, ite_eq_right hb, emp_sep]; exact hm

public theorem trBuf_wipe_post_ff (hs : SSL_HANDSHAKE) (trBuf : List UInt8)
    (hTrWf : TrBufWf hs.transcript trBuf) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (HsTrWipePost hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
       else TrBufMem hs.transcript trBuf) ⋆ F) m) :
    (TrBufMem hs.transcript
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        List.replicate hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop hs.transcript.buffer_len.toNat
       else trBuf) ⋆ F) m := by
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hb.1
    rw [HsTrWipePost, ite_eq_left hb, ite_eq_left hb] at hm
    rw [ite_eq_left hb, TrBufMem, ite_eq_right hb.1]
    change (bytes hs.transcript.buffer _ ⋆ F) m
    rw [← bytes_append_eq _ _ _ (by simp [List.length_drop]; omega), List.length_replicate]
    framecalc using hm
  · rw [HsTrWipePost, ite_eq_right hb, ite_eq_right hb, emp_sep] at hm
    rw [ite_eq_right hb]; exact hm

public theorem srv_fail_closed_spec_wrap {ro : RoState} {hsPtr : BitVec 64} {alert : BitVec 32}
    {hs : SSL_HANDSHAKE} {trBuf : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hHsNN : hsPtr ≠ 0#64) (hVtab : HsAeadVtablesRo ro m hs)
    (hTrWf : TrBufWf hs.transcript trBuf) (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ F) m)
    (hQ : ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
      (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆ F) m' →
      Q () m') :
    bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m Q X := by
  dsimp only [bsslTls13FailClosedSpec]
  rw [ite_eq_right hHsNN]
  by_cases hb : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rcases hTrWf with h0 | ⟨_, hle, hmax⟩
    · exact absurd h0 hb.1
    rw [TrBufMem, ite_eq_right hb.1] at hm
    change (Eq (hs.At hsPtr) ⋆ bytes hs.transcript.buffer trBuf ⋆ F) m at hm
    rw [bytes_split_n hs.transcript.buffer trBuf hs.transcript.buffer_len.toNat hle
      (by omega)] at hm
    change (Eq (hs.At hsPtr) ⋆
      (Eq ((trBuf.take hs.transcript.buffer_len.toNat).At hs.transcript.buffer) ⋆
       Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
         (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))) ⋆ F) m at hm
    obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
      (by fperm hm : ((Eq (hs.At hsPtr) ⋆
        Eq ((trBuf.take hs.transcript.buffer_len.toNat).At hs.transcript.buffer)) ⋆
        (Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat)) ⋆ F)) m)
    refine ⟨hs, Eq m_rem, hVtab.1, hVtab.2, ?_⟩
    rw [ite_eq_left hb]
    have htkL : (trBuf.take hs.transcript.buffer_len.toNat).length =
        hs.transcript.buffer_len.toNat := List.length_take_of_le hle
    refine ⟨by framecalc using hmR, fun m' hm' => ?_⟩
    have hm'1 : ((Eq ((hsFailClosed hs alert).At hsPtr) ⋆
        Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer)) ⋆
        Eq m_rem) m' := by fperm hm'
    have hD' : m'.inter ro.mem = ∅ := by
      obtain ⟨m12, _, hu, _, h12, rfl⟩ := sep_iff.mp hmR
      obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
      obtain ⟨m12', _, hu', _, h12', rfl⟩ := sep_iff.mp hm'1
      obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
      rw [← hu, ← hu12] at hDisj
      rw [← hu', ← hu12']
      have hL1 := inter_of_union_left (inter_of_union_left hDisj)
      have hL2 := inter_of_union_right (inter_of_union_left hDisj)
      have hR1 := inter_of_union_right hDisj
      exact inter_union_empty
        (inter_union_empty
          (at_inter_empty_of_len_eq (by simp [SSL_HANDSHAKE.toBytes_length]) hL1)
          (at_inter_empty_of_len_eq (htkL.trans List.length_replicate.symm) hL2)) hR1
    have hm'2 := sep_eq_rem_elim_ff hFrem hm'1
    let trBuf' := List.replicate hs.transcript.buffer_len.toNat 0 ++
      trBuf.drop hs.transcript.buffer_len.toNat
    refine hQ trBuf' m' hD' ?_
    rw [TrBufMem, ite_eq_right hb.1]
    change (_ ⋆ bytes hs.transcript.buffer trBuf' ⋆ F) m'
    rw [show bytes hs.transcript.buffer trBuf' =
      (bytes hs.transcript.buffer (List.replicate hs.transcript.buffer_len.toNat 0) ⋆
        bytes (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat)
          (trBuf.drop hs.transcript.buffer_len.toNat)) by
      rw [← bytes_append_eq _ _ _ (by simp [List.length_drop]; omega), List.length_replicate]]
    framecalc using hm'2
  · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
      (by fperm hm : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆ F)) m)
    refine ⟨hs, Eq m_rem, hVtab.1, hVtab.2, ?_⟩
    rw [ite_eq_right hb]
    refine ⟨hmR, fun m' hm' => ?_⟩
    exact hQ trBuf m' (sep_replace_hs_ro_disj hDisj hmR hm').1
      (by have := sep_eq_rem_elim_ff hFrem hm'; fperm this)

public theorem srv_fail_emit_spec_wrap {ro : RoState} {hsPtr outPtr outLenPtr : BitVec 64}
    {alert : BitVec 32} {allowP : BitVec 8}
    {hs : SSL_HANDSHAKE} {trBuf : List UInt8} {outCap : Nat} {oldOutLen : BitVec 64}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hVtab : HsAeadVtablesRo ro m hs)
    (hTrWf : TrBufWf hs.transcript trBuf) (hAead : SrvAeadState ro hs.write_aead wrAead?)
    (hOutCap : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 →
      tlsBothNullReserved ro m ∧
      (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ F) m)
    (hQ : ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
      (Eq ((hsAfterSrvFailEmit hs alert outPtr outLenPtr).At hsPtr) ⋆
        TrBufMem hs.transcript trBuf' ⋆
        SrvFailEmitOutMem hs alert (decide (allowP ≠ 0#8)) wrAead?
          outPtr outLenPtr outCap oldOutLen ⋆ F) m' →
      Q (-alert, ()) m') :
    bsslTls13FailEmitSpec ro (hsPtr, alert, outPtr, outLenPtr, allowP, ()) m Q X := by
  dsimp only [bsslTls13FailEmitSpec]
  by_cases hnull : outPtr = 0#64 ∨ outLenPtr = 0#64
  · rw [ite_eq_left hnull]
    refine srv_fail_closed_spec_wrap hHsV.1 hVtab hTrWf hDisj
      (F := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ F)
      (by fperm hm) (fun trBuf' m' hD' hm' => ?_)
    have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr = hsFailClosed hs alert := by
      unfold hsAfterSrvFailEmit
      have hnot : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
          hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
          hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) := by
        rcases hnull with rfl | rfl <;> simp
      rw [ite_eq_right hnot]
    refine hQ trBuf' m' hD' ?_
    rw [hhsEq, SrvFailEmitOutMem, ite_eq_left hnull]
    framecalc using hm'
  · rw [ite_eq_right hnull]
    have hOutNN : outPtr ≠ 0#64 := fun h => hnull (Or.inl h)
    have hLenNN : outLenPtr ≠ 0#64 := fun h => hnull (Or.inr h)
    obtain ⟨hCap30, hCapMax⟩ := hOutCap ⟨hOutNN, hLenNN⟩
    rw [ite_eq_right hOutNN, ite_eq_right hLenNN] at hm
    let trRest : Mem 64 → Prop :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + BitVec.ofNat 64 hs.transcript.buffer_len.toNat))
      else TrBufMem hs.transcript trBuf
    let trBuf' :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        List.replicate hs.transcript.buffer_len.toNat 0 ++
          trBuf.drop hs.transcript.buffer_len.toNat
      else trBuf
    have hmTr : (HsTrWipePre hs ⋆ Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr oldOutLen ⋆ trRest ⋆ F) m := by
      have h1 := trBuf_wipe_pre_ff hs trBuf hTrWf
        (F := Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldOutLen ⋆ F)
        (by fperm hm)
      dsimp only [trRest]; fperm h1
    have hDomPre : ∀ (P Qp : Mem 64 → Prop) (m' : Mem 64) (m_rem : Mem 64),
        (P ⋆ Eq m_rem) m → (Qp ⋆ Eq m_rem) m' →
        (∀ mp mq k, P mp → Qp mq → k ∈ mq → k ∈ mp) → m'.inter ro.mem = ∅ := by
      intro P Qp m' m_rem hm1 hm2 hsub
      obtain ⟨mp, _, hu, _, hP, rfl⟩ := sep_iff.mp hm1
      obtain ⟨mq, _, hu', _, hQp, rfl⟩ := sep_iff.mp hm2
      rw [← hu] at hDisj; rw [← hu']
      have hmpD := inter_of_union_left hDisj
      have hmrD := inter_of_union_right hDisj
      refine inter_union_empty ?_ hmrD
      apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
      have hkp : k ∈ mp := hsub mp mq k hP hQp hk.1
      have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hmpD k
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
      exact hbot ⟨hkp, hk.2⟩
    have hSubTr : ∀ mp mq k, HsTrWipePre hs mp → HsTrWipePost hs mq → k ∈ mq → k ∈ mp := by
      intro mp mq k hp hq hk
      unfold HsTrWipePre at hp; unfold HsTrWipePost at hq
      split at hp
      · rename_i hb; rw [ite_eq_left hb] at hq
        obtain ⟨bs0, hl0, rfl⟩ := hp; subst hq
        exact (at_mem_same_len (hl0.trans List.length_replicate.symm) k).mpr hk
      · rename_i hb; rw [ite_eq_right hb] at hq
        rw [emp_iff.mp hp, emp_iff.mp hq] at *; exact hk
    have hSubReg : ∀ (q : BitVec 64) (sz : Nat) (bs : List UInt8), bs.length = sz →
        ∀ mp mq k, region q sz mp → Eq (bs.At q) mq → k ∈ mq → k ∈ mp := by
      intro q sz bs hbs mp mq k ⟨bs0, hl0, hmp⟩ hq hk; subst hmp hq
      exact (at_mem_same_len (hl0.trans hbs.symm) k).mpr hk
    have hSubCell : ∀ (q v : BitVec 64) mp mq k,
        region q 8 mp → cell64 q v mq → k ∈ mq → k ∈ mp :=
      fun q v => hSubReg q 8 (Int.toBytes 8 v.toInt) (Int.toBytes_length 8 _)
    have hSubHs : ∀ (hs1 : SSL_HANDSHAKE) mp mq k,
        Eq (hs.At hsPtr) mp → Eq (hs1.At hsPtr) mq → k ∈ mq → k ∈ mp := by
      intro hs1 mp mq k hp hq hk; subst hp hq
      exact (at_mem_same_len (by simp [SSL_HANDSHAKE.toBytes_length]) k).mpr hk
    have hSubSep : ∀ {P1 P2 Q1 Q2 : Mem 64 → Prop},
        (∀ mp mq k, P1 mp → Q1 mq → k ∈ mq → k ∈ mp) →
        (∀ mp mq k, P2 mp → Q2 mq → k ∈ mq → k ∈ mp) →
        ∀ mp mq k, (P1 ⋆ P2) mp → (Q1 ⋆ Q2) mq → k ∈ mq → k ∈ mp := by
      intro P1 P2 Q1 Q2 h1 h2 mp mq k hp hq hk
      obtain ⟨mp1, mp2, hup, _, hp1, hp2⟩ := sep_iff.mp hp
      obtain ⟨mq1, mq2, huq, _, hq1, hq2⟩ := sep_iff.mp hq
      rw [← huq] at hk; rw [← hup]
      rcases Std.ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
      · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (h1 mp1 mq1 k hp1 hq1 hk1))
      · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr (h2 mp2 mq2 k hp2 hq2 hk2))
    by_cases ha0 : hs.write_aead.ctx.aead = 0#64
    · by_cases hap : allowP = 0#8
      · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by framecalc using hmTr :
            ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
              (region outPtr outCap ⋆ trRest ⋆ F)) m)
        refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
        rw [ite_eq_left ha0, ite_eq_left hap]
        refine ⟨by fperm hmR, fun m' hm' => ?_⟩
        have hD' := hDomPre _
          (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆ cell64 outLenPtr 0#64)
          m' m_rem hmR (by fperm hm')
          (hSubSep (hSubSep (hSubHs _) hSubTr) (hSubCell _ _))
        have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
        have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr = hsFailClosed hs alert := by
          simp [hsAfterSrvFailEmit, ha0]
        have hBsEq : srvFailEmitBytes hs alert (decide (allowP ≠ 0#8)) wrAead? = [] := by
          simp [srvFailEmitBytes, ha0, hap]
        refine hQ trBuf' m' hD' ?_
        rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_right (by simp [ha0]), hBsEq]
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
          (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr 0#64 ⋆ F) (by dsimp only [trRest] at hm'2; framecalc using hm'2)
        dsimp only [trBuf']; framecalc using h1
      · have hsp7 : region outPtr outCap =
            (region outPtr 7 ⋆ region (outPtr + 7#64) (outCap - 7)) := by
          conv => lhs; rw [show outCap = 7 + (outCap - 7) by omega]
          exact region_split (n1 := 7) (n2 := outCap - 7) (by omega)
        rw [hsp7] at hmTr
        obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by framecalc using hmTr :
            ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 7 ⋆ region outLenPtr 8) ⋆
              (region (outPtr + 7#64) (outCap - 7) ⋆ trRest ⋆ F)) m)
        refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
        rw [ite_eq_left ha0, ite_eq_right hap]
        refine ⟨by fperm hmR, fun m' hm' => ?_⟩
        have hD' := hDomPre _
          (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
            Eq ((plainFatalAlertRecord alert).At outPtr) ⋆ cell64 outLenPtr 7#64)
          m' m_rem hmR (by fperm hm')
          (hSubSep (hSubSep (hSubSep (hSubHs _) hSubTr) (hSubReg _ 7 _ rfl)) (hSubCell _ _))
        have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
        have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr = hsFailClosed hs alert := by
          simp [hsAfterSrvFailEmit, ha0]
        have hBsEq : srvFailEmitBytes hs alert (decide (allowP ≠ 0#8)) wrAead? =
            plainFatalAlertRecord alert := by
          simp only [srvFailEmitBytes, ha0, ne_eq, not_true_eq_false, ↓reduceIte, hap,
            not_false_eq_true, decide_true, plainFatalAlertBytes, plainFatalAlertRecord,
            alert_byte_eq_ff]
        refine hQ trBuf' m' hD' ?_
        have hpl7 : (plainFatalAlertRecord alert).length = 7 := rfl
        rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_right (by simp [ha0]), hBsEq]
        dsimp only; rw [hpl7]
        have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
          (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆
            Eq ((plainFatalAlertRecord alert).At outPtr) ⋆
            region (outPtr + 7#64) (outCap - 7) ⋆ cell64 outLenPtr 7#64 ⋆ F)
          (by dsimp only [trRest] at hm'2; framecalc using hm'2)
        dsimp only [trBuf']; framecalc using h1
    · let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
      have hhsEq : hsAfterSrvFailEmit hs alert outPtr outLenPtr =
          hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert := by
        unfold hsAfterSrvFailEmit
        by_cases hsc : sendCcs
        · simp [hOutNN, hLenNN, ha0, hsc, sendCcs]
        · have : ¬ (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
              hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
              hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8) := by
            intro ⟨_, _, _, a, b, c⟩; exact hsc ⟨a, b, c⟩
          simp [this, hsc]
      by_cases hseq : hs.write_aead.seq = 0xffffffffffffffff#64
      · by_cases hsc : sendCcs
        · have hsp6 : region outPtr outCap =
              (region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6)) := by
            conv => lhs; rw [show outCap = 6 + (outCap - 6) by omega]
            exact region_split (n1 := 6) (n2 := outCap - 6) (by omega)
          rw [hsp6] at hmTr
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 6 ⋆ region outLenPtr 8) ⋆
                (region (outPtr + 6#64) (outCap - 6) ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_left hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          have hD' := hDomPre _
            (Eq ((hsFailClosed (hs.set_ccs_sent 1#8) alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
              Eq (compatCcsRecord.At outPtr) ⋆ cell64 outLenPtr 0#64)
            m' m_rem hmR (by rw [ite_eq_left hsc, ite_eq_left hsc] at hm'; fperm hm')
            (hSubSep (hSubSep (hSubSep (hSubHs _) hSubTr) (hSubReg _ 6 _ rfl)) (hSubCell _ _))
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          dsimp only [sendCcs] at hhsEq; rw [ite_eq_left hsc] at hhsEq
          refine hQ trBuf' m' hD' ?_
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_left ⟨ha0, hseq⟩, hsp6]
          have hccsL : compatCcsRecord.length = 6 := rfl
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed (hs.set_ccs_sent 1#8) alert).At hsPtr) ⋆
              region outPtr 6 ⋆ region (outPtr + 6#64) (outCap - 6) ⋆ cell64 outLenPtr 0#64 ⋆ F)
            (by rw [ite_eq_left hsc, ite_eq_left hsc] at hm'2; dsimp only [trRest] at hm'2
                framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1
        · obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8) ⋆
                (region outPtr outCap ⋆ trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_left hseq]
          dsimp only [sendCcs] at hsc; rw [ite_eq_right hsc]
          refine ⟨by fperm hmR, fun m' hm' => ?_⟩
          have hD' := hDomPre _
            (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆ cell64 outLenPtr 0#64)
            m' m_rem hmR (by rw [ite_eq_right hsc, ite_eq_right hsc] at hm'; fperm hm')
            (hSubSep (hSubSep (hSubHs _) hSubTr) (hSubCell _ _))
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          dsimp only [sendCcs] at hhsEq; rw [ite_eq_right hsc] at hhsEq
          refine hQ trBuf' m' hD' ?_
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_left ⟨ha0, hseq⟩]
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed hs alert).At hsPtr) ⋆ region outPtr outCap ⋆
              cell64 outLenPtr 0#64 ⋆ F)
            (by rw [ite_eq_right hsc, ite_eq_right hsc] at hm'2; dsimp only [trRest] at hm'2
                framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1
      · cases hwr : wrAead? with
        | none => rw [hwr] at hAead; exact absurd hAead ha0
        | some ck =>
          rcases ck with ⟨c, keys⟩
          rw [hwr] at hAead
          obtain ⟨hInv, _⟩ := hAead
          obtain ⟨hNullR, hOut6⟩ := hNullRes ⟨hOutNN, hLenNN, ha0⟩
          let ccsOff : Nat := if sendCcs then 6 else 0
          have hOffLe : ccsOff + 24 ≤ outCap := by dsimp only [ccsOff]; split <;> omega
          have hsp : region outPtr outCap =
              (region outPtr (ccsOff + 24) ⋆
                region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24))) := by
            conv => lhs; rw [show outCap = (ccsOff + 24) + (outCap - (ccsOff + 24)) by omega]
            exact region_split (n1 := ccsOff + 24) (n2 := outCap - (ccsOff + 24)) (by omega)
          rw [hsp] at hmTr
          obtain ⟨sealedAl, hSeal, hSealLen⟩ := seal_alert_ok_len_ff c keys
            (UInt64.ofBitVec hs.write_aead.seq) (UInt8.ofNat (alert.toNat % 256))
            (by simpa using hseq)
          obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
            (by framecalc using hmTr :
              ((Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr (ccsOff + 24) ⋆
                region outLenPtr 8) ⋆
                (region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
                  trRest ⋆ F)) m)
          refine ⟨hs, Eq m_rem, hHsV, hVtab, ?_⟩
          rw [ite_eq_right ha0, ite_eq_right hseq]
          refine ⟨c, keys, hNullR, hOut6, hInv, by fperm hmR, ?_⟩
          rw [alert_byte_eq_ff, hSeal]
          intro m' hm'
          have hBsLen : ((if sendCcs then compatCcsRecord else []) ++ sealedAl).length =
              ccsOff + 24 := by
            rw [List.length_append, hSealLen]; dsimp only [ccsOff]; split <;> rfl
          have hD' := hDomPre _
            (Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
              HsTrWipePost hs ⋆
              Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24)))
            m' m_rem hmR (by fperm hm')
            (hSubSep (hSubSep (hSubSep (hSubHs _) hSubTr)
              (hSubReg _ (ccsOff + 24) _ hBsLen)) (hSubCell _ _))
          have hm'2 := sep_eq_rem_elim_ff hFrem (by fperm hm')
          have hBsEq : srvFailEmitBytes hs alert (decide (allowP ≠ 0#8)) (some (c, keys)) =
              (if sendCcs then compatCcsRecord else []) ++ sealedAl := by
            unfold srvFailEmitBytes; rw [ite_eq_left ha0]; dsimp only
            have hSeal' : tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                [2, UInt8.ofNat (alert.toNat % 256)] ssl3RtAlert 0 = .ok sealedAl := hSeal
            rw [hSeal']; rfl
          refine hQ trBuf' m' hD' ?_
          have hnotSat : ¬ (hs.write_aead.ctx.aead ≠ 0#64 ∧
              hs.write_aead.seq = 0xffffffffffffffff#64) := fun h => hseq h.2
          rw [hhsEq, SrvFailEmitOutMem, ite_eq_right hnull, ite_eq_right hnotSat, hwr, hBsEq]
          dsimp only; rw [hBsLen]
          have h1 := trBuf_wipe_post_ff hs trBuf hTrWf (m := m')
            (F := Eq ((hsFailClosed (if sendCcs then hs.set_ccs_sent 1#8 else hs) alert).At hsPtr) ⋆
              Eq (((if sendCcs then compatCcsRecord else []) ++ sealedAl).At outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 (ccsOff + 24)) (outCap - (ccsOff + 24)) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24)) ⋆ F)
            (by dsimp only [trRest] at hm'2; framecalc using hm'2)
          dsimp only [trBuf']; framecalc using h1

public theorem srv_process_alert_spec_wrap {ro : RoState}
    {hsPtr alertPtr alertLen outPtr outLenPtr : BitVec 64} {allowP : BitVec 8}
    {hs : SSL_HANDSHAKE} {alertBs trBuf : List UInt8} {outCap : Nat}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hAlNN : alertPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hAlLen : alertBs.length = alertLen.toNat)
    (hVtab : HsAeadVtablesRo ro m hs) (hTrWf : TrBufWf hs.transcript trBuf)
    (hAead : SrvAeadState ro hs.write_aead wrAead?)
    (hOutCap : outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 →
      tlsBothNullReserved ro m ∧
      (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
      cell64 outLenPtr 0#64 ⋆ F) m)
    (hAlBr : alertLen = 2#64 → BytesReadable ro m alertPtr alertBs)
    (hQ : match srvAlertOutcome hs alertBs with
      | .warningUserCanceled nw =>
        ∀ m', m'.inter ro.mem = ∅ →
          (Eq ((hs.set_warning_alert_count nw).At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ F) m' → Q (2#32, ()) m'
      | .warningOverflow nw =>
        let hs1 := hs.set_warning_alert_count nw
        ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs1 10#32 outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript trBuf' ⋆
            SrvFailEmitOutMem hs 10#32 (decide (allowP ≠ 0#8)) wrAead?
              outPtr outLenPtr outCap 0#64 ⋆ F) m' → Q (-10#32, ()) m'
      | .peerFatal pr pad =>
        ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
          (Eq ((hsFailClosed (hs.set_peer_alert_received pr) pad).At hsPtr) ⋆
            TrBufMem hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ F) m' → Q (-pad, ()) m'
      | .closeNotifyReject =>
        Q (0#32, ()) m
      | .failEmit al =>
        ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ →
          (Eq ((hsAfterSrvFailEmit hs al outPtr outLenPtr).At hsPtr) ⋆
            TrBufMem hs.transcript trBuf' ⋆
            SrvFailEmitOutMem hs al (decide (allowP ≠ 0#8)) wrAead?
              outPtr outLenPtr outCap 0#64 ⋆ F) m' → Q (-al, ()) m') :
    bsslTls13ProcessAlertSpec ro
      (hsPtr, alertPtr, alertLen, outPtr, outLenPtr, allowP, ()) m Q X := by
  dsimp only [bsslTls13ProcessAlertSpec, withZeroOutLen]
  rw [ite_eq_right hLenNN]
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (cell64 outLenPtr 0#64 ⋆
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆ F)) m)
  refine ⟨Eq m_rem, by framecalc using hmR, fun m1 hm1 => ?_⟩
  have hm1Eq : m1 = m := by
    obtain ⟨m1a, _, hu1, _, h1a, rfl⟩ := sep_iff.mp hm1
    obtain ⟨ma, _, hu, _, ha, rfl⟩ := sep_iff.mp hmR
    rw [← hu1, ← hu, ← h1a, ← ha]
  rw [hm1Eq]
  have hno : ¬ (hsPtr = 0#64 ∨ alertPtr = 0#64) := by
    rintro (h | h); exact hHsV.1 h; exact hAlNN h
  rw [ite_eq_right hno]
  by_cases hlen2 : alertLen ≠ 2#64
  · rw [ite_eq_left hlen2]
    have hnot2 : alertBs.length ≠ 2 := by
      intro h2; apply hlen2; apply BitVec.eq_of_toNat_eq
      change alertLen.toNat = 2; omega
    have hout : srvAlertOutcome hs alertBs = .failEmit 50#32 := by
      cases alertBs with
      | nil => rfl
      | cons a r1 => cases r1 with
      | nil => rfl
      | cons b r2 => cases r2 with
      | nil => simp at hnot2
      | cons c r3 => rfl
    rw [hout] at hQ
    exact srv_fail_emit_spec_wrap hHsV hVtab hTrWf hAead (fun h => hOutCap h.1)
      (fun h => hNullRes ⟨h.1, h.2.2⟩) hDisj (by rw [ite_eq_right hLenNN]; exact hm) hQ
  · rw [ite_eq_right hlen2]
    have hlenEq : alertLen = 2#64 := Classical.not_not.mp hlen2
    have hlenB : alertBs.length = 2 := by rw [hAlLen, hlenEq]; rfl
    cases hAl : alertBs with
    | nil => simp [hAl] at hlenB
    | cons lvl r1 => cases r1 with
    | nil => simp [hAl] at hlenB
    | cons desc r2 => cases r2 with
    | cons _ _ => simp [hAl] at hlenB
    | nil =>
      rw [hAl] at hQ
      refine ⟨lvl, desc, hAl ▸ hAlBr hlenEq, ?_⟩
      by_cases hl1 : lvl = 1
      · rw [ite_eq_left hl1]
        by_cases hd0 : desc = sslAdCloseNotify
        · rw [ite_eq_left hd0]
          have hout : srvAlertOutcome hs [lvl, desc] = .closeNotifyReject := by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd0, sslAdCloseNotify]
          rw [hout] at hQ; exact hQ
        · rw [ite_eq_right hd0]
          by_cases hd90 : desc ≠ sslAdUserCanceled
          · rw [ite_eq_left hd90]
            have hout : srvAlertOutcome hs [lvl, desc] = .failEmit 50#32 := by
              have h0 : (desc == 0) = false := beq_false_of_ne hd0
              have h90 : (desc != 90) = true := bne_iff_ne.mpr hd90
              simp [srvAlertOutcome, srvAlertOutcomePure, hl1, h0, h90]
            rw [hout] at hQ
            exact srv_fail_emit_spec_wrap hHsV hVtab hTrWf hAead (fun h => hOutCap h.1)
              (fun h => hNullRes ⟨h.1, h.2.2⟩) hDisj (by rw [ite_eq_right hLenNN]; exact hm) hQ
          · rw [ite_eq_right hd90]
            have hd90Eq : desc = 90 := Classical.not_not.mp hd90
            obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff
              (by fperm hm : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                cell64 outLenPtr 0#64 ⋆ F)) m)
            refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
            obtain ⟨hD2, hdom2⟩ := sep_replace_hs_ro_disj hDisj hmR2 hm2
            have hm2' := sep_eq_rem_elim_ff hFr2 hm2
            let cnt' := hs.warning_alert_count + 1#8
            let hs1 := hs.set_warning_alert_count cnt'
            by_cases h4 : 4 < cnt'.toNat
            · rw [ite_eq_left h4]
              have hout : srvAlertOutcome hs [lvl, desc] = .warningOverflow cnt' := by
                have h4' : 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                  simpa [cnt', BitVec.toNat_add] using h4
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']
              rw [hout] at hQ
              have hVtab1 : HsAeadVtablesRo ro m2 hs1 :=
                ⟨fun h => ⟨hD2, (hVtab.1 h).2⟩, fun h => ⟨hD2, (hVtab.2 h).2⟩⟩
              have hNullRes1 : outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧
                  hs1.write_aead.ctx.aead ≠ 0#64 →
                  tlsBothNullReserved ro m2 ∧
                  (hs1.is_server = 0#8 ∧ hs1.ccs_sent = 0#8 ∧ hs1.in_handshake ≠ 0#8 →
                    outPtr + 6#64 ≠ 0#64) := fun h =>
                let ⟨hr, ho⟩ := hNullRes ⟨h.1, h.2.2⟩
                ⟨tlsBothNullReserved_of_dom_eq hr hdom2, ho⟩
              exact srv_fail_emit_spec_wrap hHsV hVtab1 hTrWf hAead (fun h => hOutCap h.1)
                hNullRes1 hD2 (by rw [ite_eq_right hLenNN]; fperm hm2') hQ
            · rw [ite_eq_right h4]
              have hout : srvAlertOutcome hs [lvl, desc] = .warningUserCanceled cnt' := by
                have h4' : ¬ 4 < (hs.warning_alert_count.toNat + 1) % 256 := by
                  simpa [cnt', BitVec.toNat_add] using h4
                simp [srvAlertOutcome, srvAlertOutcomePure, hl1, hd90Eq, cnt', h4']
              rw [hout] at hQ
              exact hQ m2 hD2 (by fperm hm2')
      · rw [ite_eq_right hl1]
        by_cases hl2 : lvl = 2
        · rw [ite_eq_left hl2]
          obtain ⟨m_r2, hmR2, hFr2⟩ := sep_eq_rem_intro_ff
            (by fperm hm : (Eq (hs.At hsPtr) ⋆ (TrBufMem hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ F)) m)
          refine ⟨hs, Eq m_r2, hmR2, fun m2 hm2 => ?_⟩
          obtain ⟨hD2, _⟩ := sep_replace_hs_ro_disj hDisj hmR2 hm2
          have hm2' := sep_eq_rem_elim_ff hFr2 hm2
          let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
          let pad : BitVec 32 := if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
          have hpadEq : pad = (if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32) := by
            dsimp only [pad]; split
            · apply BitVec.eq_of_toNat_eq
              have hlt : desc.toNat < 256 := desc.toBitVec.isLt
              simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : desc.toNat < 2 ^ 32)]
            · rfl
          have hout : srvAlertOutcome hs [lvl, desc] = .peerFatal peerAd pad := by
            simp [srvAlertOutcome, srvAlertOutcomePure, hl2, peerAd, hpadEq]
          rw [hout] at hQ
          have hVtab1 : HsAeadVtablesRo ro m2 (hs.set_peer_alert_received peerAd) :=
            ⟨fun h => ⟨hD2, (hVtab.1 h).2⟩, fun h => ⟨hD2, (hVtab.2 h).2⟩⟩
          exact srv_fail_closed_spec_wrap hHsV.1 hVtab1 hTrWf hD2
            (F := (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ F) (by fperm hm2')
            (fun trBuf' m' hD' hm' => hQ trBuf' m' hD' (by fperm hm'))
        · rw [ite_eq_right hl2]
          have hout : srvAlertOutcome hs [lvl, desc] = .failEmit 47#32 := by
            have h1 : (lvl == 1) = false := beq_false_of_ne hl1
            have h2 : (lvl == 2) = false := beq_false_of_ne hl2
            simp [srvAlertOutcome, srvAlertOutcomePure, h1, h2]
          rw [hout] at hQ
          exact srv_fail_emit_spec_wrap hHsV hVtab hTrWf hAead (fun h => hOutCap h.1)
            (fun h => hNullRes ⟨h.1, h.2.2⟩) hDisj (by rw [ite_eq_right hLenNN]; exact hm) hQ

/-! ## 5. `fin_step` Domain, Stackalloc, `ptBuf`, Open-Record, & Verify Helpers -/

public theorem ptr_ne_of_sep_bytes_region {p q : BitVec 64} {bs : List UInt8} {n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hbp : 0 < bs.length) (hn : 0 < n)
    (hm : (Eq (bs.At p) ⋆ region q n ⋆ F) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, hd, rfl, ⟨bs2, hl2, rfl⟩⟩ := sep_iff.mp h12
  have hp1 : p ∈ bs.At p := (mem_At_iff bs p p).mpr ⟨0, hbp, by simp⟩
  have hp2 : p ∈ bs2.At p := (mem_At_iff bs2 p p).mpr ⟨0, by omega, by simp⟩
  have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd p
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
  exact hbot ⟨hp1, hp2⟩

public theorem dom_mono_of_sep_left {P : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h : (Eq m0 ⋆ P) m1) : ∀ k, k ∈ m0 → k ∈ m1 := by
  obtain ⟨_, _, hu, _, rfl, _⟩ := sep_iff.mp h
  intro k hk; exact hu ▸ Std.ExtHashMap.mem_union_iff.mpr (Or.inl hk)

public theorem inBs_in_R_of_ram {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {inPtr : BitVec 64} {inBs : List UInt8}
    (hPos : 0 < inBs.length) (hD : m.inter ro.mem = ∅)
    (hBr : BytesReadableDisj ro R m inPtr inBs)
    (hRam : ∃ R_in, (Eq (inBs.At inPtr) ⋆ R_in) m) :
    ∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr := by
  rcases hBr with hR | ⟨_, R_ro, hro⟩
  · exact hR
  · exfalso
    obtain ⟨R_in, hmIn⟩ := hRam
    obtain ⟨_, _, hu, _, rfl, _⟩ := sep_iff.mp hmIn
    obtain ⟨_, _, hur, _, rfl, _⟩ := sep_iff.mp hro
    have hin : inPtr ∈ inBs.At inPtr := (mem_At_iff inBs inPtr inPtr).mpr ⟨0, hPos, by simp⟩
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hD inPtr
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hu ▸ Std.ExtHashMap.mem_union_iff.mpr (Or.inl hin),
      hur ▸ Std.ExtHashMap.mem_union_iff.mpr (Or.inl hin)⟩

public theorem neg_trunc_neg_u8 (al : UInt8) :
    -BitVec.setWidth 32 (-(-BitVec.setWidth 64 (BitVec.ofNat 32 al.toNat))) =
      -(al.toBitVec.setWidth 32) := by
  rw [BitVec.neg_neg]; congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : al.toNat < 256 := al.toBitVec.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : al.toNat < 2 ^ 32),
    UInt8.toNat_toBitVec]

public theorem alert_neg_slt_zero (al : UInt8) (hpos : 0 < al.toNat) :
    (-(al.toBitVec.setWidth 32)).toInt < 0 := by
  have hlt : al.toNat < 256 := al.toBitVec.isLt
  have hbv : (al.toBitVec.setWidth 32).toNat = al.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (by omega : al.toNat < 2 ^ 32)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hbv]
  have hmod : (2 ^ 32 - al.toNat) % 2 ^ 32 = 2 ^ 32 - al.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hmod]; split <;> omega

public theorem open_err_pos {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    {inBs : List UInt8} {al : UInt8} (herr : bsslOpenOutcome c keys seq inBs = .err al) :
    0 < al.toNat := by
  cases inBs with
  | nil => cases herr; decide
  | cons b0 r1 => cases r1 with
  | nil => cases herr; decide
  | cons b1 r2 => cases r2 with
  | nil => cases herr; decide
  | cons b2 r3 => cases r3 with
  | nil => cases herr; decide
  | cons b3 r4 => cases r4 with
  | nil => cases herr; decide
  | cons b4 rest =>
    dsimp only [bsslOpenOutcome] at herr
    split at herr; · injection herr with h; subst h; decide
    split at herr; · injection herr with h; subst h; decide
    split at herr; · injection herr with h; subst h; decide
    split at herr; · injection herr with h; subst h; decide
    split at herr; · injection herr with h; subst h; decide
    cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seq)
        [b0, b1, b2, b3, b4] rest with
    | none => rw [ha] at herr; injection herr with h; subst h; decide
    | some inner =>
      rw [ha] at herr; dsimp only at herr
      split at herr; · injection herr with h; subst h; decide
      split at herr; · injection herr with h; subst h; decide
      cases hu : tls13UnpadScanBssl inner with
      | none => rw [hu] at herr; injection herr with h; subst h; decide
      | some p =>
        rcases p with ⟨cnt, ct⟩; rw [hu] at herr; dsimp only at herr
        split at herr; · injection herr with h; subst h; decide
        split at herr; · injection herr with h; subst h; decide
        cases herr

public theorem sep_dom_eq_ro {P Qp : Mem 64 → Prop} {m m' m_rem r : Mem 64}
    (hD : m.inter r = ∅) (hm : (P ⋆ Eq m_rem) m) (hm' : (Qp ⋆ Eq m_rem) m')
    (heq : ∀ mp mq k, P mp → Qp mq → (k ∈ mp ↔ k ∈ mq)) :
    m'.inter r = ∅ ∧ (∀ k, k ∈ m → k ∈ m') := by
  obtain ⟨mp, _, hu, _, hP, rfl⟩ := sep_iff.mp hm
  obtain ⟨mq, _, hu', _, hQ, rfl⟩ := sep_iff.mp hm'
  rw [← hu] at hD; rw [← hu']
  have hmpD := inter_of_union_left hD; have hmrD := inter_of_union_right hD
  refine ⟨inter_union_empty ?_ hmrD, fun k hk => ?_⟩
  · apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hmpD k
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨(heq mp mq k hP hQ).mpr hk.1, hk.2⟩
  · rw [← hu] at hk
    rcases Std.ExtHashMap.mem_union_iff.mp hk with h1 | h2
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl ((heq mp mq k hP hQ).mp h1))
    · exact Std.ExtHashMap.mem_union_iff.mpr (Or.inr h2)

public theorem dom_eq_sep {P1 P2 Q1 Q2 : Mem 64 → Prop}
    (h1 : ∀ mp mq k, P1 mp → Q1 mq → (k ∈ mp ↔ k ∈ mq))
    (h2 : ∀ mp mq k, P2 mp → Q2 mq → (k ∈ mp ↔ k ∈ mq)) :
    ∀ mp mq k, (P1 ⋆ P2) mp → (Q1 ⋆ Q2) mq → (k ∈ mp ↔ k ∈ mq) := by
  intro mp mq k hp hq
  obtain ⟨mp1, mp2, hup, _, hp1, hp2⟩ := sep_iff.mp hp
  obtain ⟨mq1, mq2, huq, _, hq1, hq2⟩ := sep_iff.mp hq
  rw [← hup, ← huq]
  change k ∈ mp1 ∪ mp2 ↔ k ∈ mq1 ∪ mq2
  rw [Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff]
  exact or_congr (h1 mp1 mq1 k hp1 hq1) (h2 mp2 mq2 k hp2 hq2)

public theorem dom_eq_reg_bytes {p : BitVec 64} {n : Nat} {bs : List UInt8} (hl : bs.length = n) :
    ∀ mp mq k, region p n mp → Eq (bs.At p) mq → (k ∈ mp ↔ k ∈ mq) := by
  intro mp mq k ⟨bs0, hl0, hmp⟩ hmq; subst hmp hmq
  exact at_mem_same_len (hl0.trans hl.symm) k

public theorem dom_eq_bytes_bytes {p : BitVec 64} {a b : List UInt8} (hl : a.length = b.length) :
    ∀ mp mq k, Eq (a.At p) mp → Eq (b.At p) mq → (k ∈ mp ↔ k ∈ mq) := by
  intro mp mq k hp hq; subst hp hq; exact at_mem_same_len hl k

public theorem stackalloc2_exit_disj {ro : RoState} {H : Mem 64 → Prop} {p0 p1 : BitVec 64}
    {s0 s1 : Nat} {m : Mem 64} {r : BitVec 32 × PUnit} {done0 : Post [i32]} {P : Mem 64 → Prop}
    (hD : m.inter ro.mem = ∅) (hm : (H ⋆ region p0 s0 ⋆ region p1 s1) m)
    (hd0 : ∀ mA, (∃ mB, (Eq mB ⋆ region p0 s0) mA ∧ P mB) → done0 r mA)
    (hP : ∀ mB, mB.inter ro.mem = ∅ → H mB → P mB) :
    ∃ mA, (Eq mA ⋆ region p1 s1) m ∧ done0 r mA := by
  obtain ⟨mA, m1, hu1, hd1, hA, h1⟩ :=
    sep_iff.mp (by fperm hm : ((H ⋆ region p0 s0) ⋆ region p1 s1) m)
  have hDA : mA.inter ro.mem = ∅ := inter_of_union_left (hu1 ▸ hD)
  refine ⟨mA, sep_iff.mpr ⟨mA, m1, hu1, hd1, rfl, h1⟩, hd0 mA ?_⟩
  obtain ⟨mB, m0, hu0, hd0', hB, h0⟩ := sep_iff.mp hA
  exact ⟨mB, sep_iff.mpr ⟨mB, m0, hu0, hd0', rfl, h0⟩, hP mB (inter_of_union_left (hu0 ▸ hDA)) hB⟩

public theorem stackalloc3_exit_disj {ro : RoState} {H : Mem 64 → Prop} {p0 p1 p2 : BitVec 64}
    {s0 s1 s2 : Nat} {m : Mem 64} {r : BitVec 32 × PUnit} {done0 done1 : Post [i32]}
    {P : Mem 64 → Prop}
    (hD : m.inter ro.mem = ∅) (hm : (H ⋆ region p0 s0 ⋆ region p1 s1 ⋆ region p2 s2) m)
    (hd1 : ∀ mA, (∃ mB, (Eq mB ⋆ region p1 s1) mA ∧ done0 r mB) → done1 r mA)
    (hd0 : ∀ mB, (∃ mC, (Eq mC ⋆ region p0 s0) mB ∧ P mC) → done0 r mB)
    (hP : ∀ mC, mC.inter ro.mem = ∅ → H mC → P mC) :
    ∃ mA, (Eq mA ⋆ region p2 s2) m ∧ done1 r mA := by
  obtain ⟨mA, m2, hu2, hd2, hA, h2⟩ :=
    sep_iff.mp (by fperm hm : ((H ⋆ region p0 s0 ⋆ region p1 s1) ⋆ region p2 s2) m)
  have hDA : mA.inter ro.mem = ∅ := inter_of_union_left (hu2 ▸ hD)
  exact ⟨mA, sep_iff.mpr ⟨mA, m2, hu2, hd2, rfl, h2⟩,
    hd1 mA (stackalloc2_exit_disj hDA hA hd0 hP)⟩

public theorem ptBuf_split_region {hs : SSL_HANDSHAKE} {outPtr : BitVec 64} {outCap n : Nat}
    {hsBufBs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hCapMax : outCap ≤ 2 ^ 64)
    (hW : hs.work_buf = 0#64 → n ≤ outCap)
    (hW2 : hs.work_buf ≠ 0#64 → n ≤ srvWlim hs)
    (hm : (SrvWorkMem hs hsBufBs ⋆ region outPtr outCap ⋆ F) m) :
    let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
    let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
    (region ptBuf n ⋆ region (ptBuf + BitVec.ofNat 64 n) (ptCap - n) ⋆
      (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
       else SrvWorkMem hs hsBufBs) ⋆ F) m := by
  dsimp only; unfold SrvWorkMem at hm ⊢
  by_cases hw : hs.work_buf = 0#64
  · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte] at hm ⊢
    have hle := hW hw
    have hsp : region outPtr outCap =
        (region outPtr n ⋆ region (outPtr + BitVec.ofNat 64 n) (outCap - n)) := by
      conv => lhs; rw [show outCap = n + (outCap - n) by omega]
      exact region_split (n1 := n) (n2 := outCap - n) (by omega)
    rw [hsp] at hm; framecalc using hm
  · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte] at hm ⊢
    have hle := hW2 hw
    have hWmax : srvWlim hs ≤ 2 ^ 64 := by
      unfold srvWlim; split
      · exact Nat.le_of_lt (hs.hs_buf - hs.work_buf).isLt
      · exact Nat.le_of_lt hs.work_cap.isLt
    have hsp : region hs.work_buf (srvWlim hs) =
        (region hs.work_buf n ⋆ region (hs.work_buf + BitVec.ofNat 64 n) (srvWlim hs - n)) := by
      conv => lhs; rw [show srvWlim hs = n + (srvWlim hs - n) by omega]
      exact region_split (n1 := n) (n2 := srvWlim hs - n) (by omega)
    rw [hsp] at hm; framecalc using hm

public theorem ptBuf_rejoin_region {hs : SSL_HANDSHAKE} {outPtr : BitVec 64} {outCap n : Nat}
    {hsBufBs bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hCapMax : outCap ≤ 2 ^ 64) (hbsL : bs.length = n)
    (hW : hs.work_buf = 0#64 → n ≤ outCap) (hW2 : hs.work_buf ≠ 0#64 → n ≤ srvWlim hs)
    (hm : (Eq (bs.At (if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr)) ⋆
      region ((if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr) + BitVec.ofNat 64 n)
        ((if hs.work_buf ≠ 0#64 then srvWlim hs else outCap) - n) ⋆
      (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
       else SrvWorkMem hs hsBufBs) ⋆ F) m) :
    (SrvWorkMem hs hsBufBs ⋆ region outPtr outCap ⋆ F) m := by
  unfold SrvWorkMem at hm ⊢
  by_cases hw : hs.work_buf = 0#64
  · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte] at hm ⊢
    have hle := hW hw
    have hsp : region outPtr outCap =
        (region outPtr n ⋆ region (outPtr + BitVec.ofNat 64 n) (outCap - n)) := by
      conv => lhs; rw [show outCap = n + (outCap - n) by omega]
      exact region_split (n1 := n) (n2 := outCap - n) (by omega)
    rw [hsp]; framecalc using hm
  · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte] at hm ⊢
    have hle := hW2 hw
    have hWmax : srvWlim hs ≤ 2 ^ 64 := by
      unfold srvWlim; split
      · exact Nat.le_of_lt (hs.hs_buf - hs.work_buf).isLt
      · exact Nat.le_of_lt hs.work_cap.isLt
    have hsp : region hs.work_buf (srvWlim hs) =
        (region hs.work_buf n ⋆ region (hs.work_buf + BitVec.ofNat 64 n) (srvWlim hs - n)) := by
      conv => lhs; rw [show srvWlim hs = n + (srvWlim hs - n) by omega]
      exact region_split (n1 := n) (n2 := srvWlim hs - n) (by omega)
    rw [hsp]; framecalc using hm

public theorem fin_step_open_spec_wrap {ro : RoState}
    {hsPtr inPtr inLen outPtr outLenPtr pCtype pDec : BitVec 64}
    {hs : SSL_HANDSHAKE} {inBs hsBufBs trBuf : List UInt8} {outCap : Nat}
    {rdAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (_hHsV : HsPtrValid hsPtr) (hInNN : inPtr ≠ 0#64) (_hOutNN : outPtr ≠ 0#64)
    (hGe5 : 5 ≤ inLen.toNat) (hInLen : inBs.length = inLen.toNat)
    (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hRdAead : SrvAeadState ro hs.read_aead rdAead?)
    (hW0 : hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap)
    (hW1 : hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ srvWlim hs)
    (hInInR : ∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr)
    (hDisj : m.inter ro.mem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
      cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R) m)
    (hErr : ∀ (orc : BitVec 64), orc.toInt < 0 →
      let al : BitVec 32 := BitVec.setWidth 32 (-orc)
      (-al).toInt < 0 →
      (∀ c rdKeys, rdAead? = some (c, rdKeys) → -al ≠ -80#32 →
        ∃ al8 : UInt8, bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs.read_aead.seq) inBs = .err al8 ∧
          -al = -(al8.toBitVec.setWidth 32)) →
      Q (orc, ()) m)
    (hOk : ∀ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys) (ptBs : List UInt8) (ctype : UInt8)
      (m' : Mem 64),
      rdAead? = some (c, rdKeys) →
      bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs.read_aead.seq) inBs = .ok ptBs ctype →
      ptBs.length ≤ 16384 → ptBs.length < inLen.toNat →
      (ctype = 21 ∨ ctype = 22 → 0 < ptBs.length) →
      m'.inter ro.mem = ∅ → (tlsBothNullReserved ro m → tlsBothNullReserved ro m') →
      let hs1 := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
      let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
      let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
      (Eq (hs1.At hsPtr) ⋆ Eq (ptBs.At ptBuf) ⋆
        region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
        (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
         else SrvWorkMem hs hsBufBs) ⋆
        TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆
        cell (t := i8) pCtype ctype.toBitVec ⋆
        cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆ R) m' →
      Q (1#64, ()) m') :
    let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
    bsslTlsOpenRecordSpec ro (hsPtr + 296#64, inPtr, inLen, ptBuf, pDec, pCtype, ()) m Q X := by
  dsimp only [bsslTlsOpenRecordSpec]
  have hno5 : ¬ (inLen.toNat < 5 ∨ inPtr = 0#64) := by rintro (h | h); omega; exact hInNN h
  rw [ite_eq_right hno5]
  have hBr : BytesReadable ro m inPtr inBs :=
    bytesReadable_of_disj (by fperm hm) (Or.inl hInInR)
  refine ⟨inBs, hInLen, hBr, ?_⟩
  cases hBs : inBs with
  | nil => simp [hBs] at hInLen; omega
  | cons b0 r1 => cases r1 with
  | nil => simp [hBs] at hInLen; omega
  | cons b1 r2 => cases r2 with
  | nil => simp [hBs] at hInLen; omega
  | cons b2 r3 => cases r3 with
  | nil => simp [hBs] at hInLen; omega
  | cons b3 r4 => cases r4 with
  | nil => simp [hBs] at hInLen; omega
  | cons b4 rest =>
    rw [hBs] at hInLen hInInR hBr hErr hOk
    dsimp only
    let wireLen := b3.toNat * 256 + b4.toNat
    have hrestL : rest.length + 5 = inLen.toNat := by simp at hInLen; omega
    by_cases hwl : 5 + wireLen ≠ inLen.toNat
    · rw [ite_eq_left hwl]
      refine hErr (-50#64) (by decide) (by decide) fun c rdKeys _ _ => ⟨50, ?_, by decide⟩
      have hne : (rest.length != wireLen) = true := by rw [bne_iff_ne]; omega
      simp [bsslOpenOutcome, wireLen, hne, sslAdDecodeError]
    rw [ite_eq_right hwl]
    have hrestEq : rest.length = wireLen := by omega
    by_cases hv : b1 ≠ 0x03 ∨ b2 ≠ 0x03
    · rw [ite_eq_left hv]
      refine hErr (-70#64) (by decide) (by decide) fun c rdKeys _ _ => ⟨70, ?_, by decide⟩
      have hv' : (b1 != 0x03 || b2 != 0x03) = true := by
        rcases hv with h | h <;> simp [bne_iff_ne, h]
      simp [bsslOpenOutcome, wireLen, hrestEq, hv', sslAdProtocolVersion]
    rw [ite_eq_right hv]
    have hb12 : b1 = 0x03 ∧ b2 = 0x03 :=
      ⟨Classical.not_not.mp (fun h => hv (Or.inl h)),
       Classical.not_not.mp (fun h => hv (Or.inr h))⟩
    by_cases hov : wireLen > bsslMaxEncryptedLen
    · rw [ite_eq_left hov]
      refine hErr (-22#64) (by decide) (by decide) fun c rdKeys _ _ => ⟨22, ?_, by decide⟩
      simp [bsslOpenOutcome, wireLen, hrestEq, hb12.1, hb12.2, hov, sslAdRecordOverflow]
    rw [ite_eq_right hov]
    by_cases hNull : hsPtr + 296#64 = 0#64 ∨
        (if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr) = 0#64 ∨
        pDec = 0#64 ∨ pCtype = 0#64
    · rw [ite_eq_left hNull]
      exact hErr (-80#64) (by decide) (by decide) (fun _ _ _ hne => absurd rfl hne)
    rw [ite_eq_right hNull]
    have hFoc := hs_focus_field_ff (by decide : 296 + 608 ≤ 2752)
      (SSL_HANDSHAKE.slice_read_aead hs)
      (by fperm hm : (Eq (hs.At hsPtr) ⋆ (SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
        cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R)) m)
    refine ⟨hs.read_aead, _, hFoc, ?_⟩
    by_cases ha0 : hs.read_aead.ctx.aead = 0#64 ∨ hs.read_aead.seq + 1#64 = 0#64
    · rw [ite_eq_left ha0]
      exact hErr (-80#64) (by decide) (by decide) (fun _ _ _ hne => absurd rfl hne)
    rw [ite_eq_right ha0]
    have haNN : hs.read_aead.ctx.aead ≠ 0#64 := fun h => ha0 (Or.inl h)
    have hSeqNeMax : hs.read_aead.seq ≠ 0xffffffffffffffff#64 := fun h => by
      apply ha0; right; rw [h]; decide
    by_cases hlt16 : wireLen < 16
    · rw [ite_eq_left hlt16]
      refine hErr (-20#64) (by decide) (by decide) fun c rdKeys _ _ => ⟨20, ?_, by decide⟩
      have hSeqNe : UInt64.ofBitVec hs.read_aead.seq ≠ 18446744073709551615 := fun h =>
        hSeqNeMax (by simpa using congrArg UInt64.toBitVec h)
      simp [bsslOpenOutcome, wireLen, hrestEq, hb12.1, hb12.2, hov, hSeqNe, hlt16,
        sslAdBadRecordMac]
    rw [ite_eq_right hlt16]
    cases hrd : rdAead? with
    | none => rw [hrd] at hRdAead; exact absurd hRdAead haNN
    | some ck =>
      rcases ck with ⟨c, rdKeys⟩
      rw [hrd] at hRdAead
      obtain ⟨hInv, hVt⟩ := hRdAead
      have hOpenMem : ∃ R_open, (Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆
          Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At inPtr) ⋆ R_open) m := by
        have h1 : ((Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆
            hsFieldFrame hs hsPtr 296 608
              (SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
                cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64)) ⋆ R) m := by
          unfold hsFieldFrame at hFoc ⊢; fperm hFoc
        obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp h1
        obtain ⟨R', hR'⟩ := hInInR mR hR
        have hcomb : ((Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆
            hsFieldFrame hs hsPtr 296 608
              (SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆
                cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64)) ⋆
            (Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At inPtr) ⋆ R')) m :=
          sep_iff.mpr ⟨mL, mR, hu, hd, hL, hR'⟩
        exact ⟨_, by fperm hcomb⟩
      obtain ⟨R_open, hOpenMem'⟩ := hOpenMem
      refine ⟨c, rdKeys, R_open, hInv, hDisj, hVt, hOpenMem', ?_⟩
      cases hout : bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs.read_aead.seq)
          (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
      | err al8 =>
        have hpos := open_err_pos hout
        have hnegEq := neg_trunc_neg_u8 al8
        have h64neg : (-BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)).toInt < 0 := by
          have hlt : al8.toNat < 256 := al8.toBitVec.isLt
          have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)).toNat = al8.toNat := by
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : al8.toNat < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : al8.toNat < 2 ^ 64)]
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, hsw]
          have hmod : (2 ^ 64 - al8.toNat) % 2 ^ 64 = 2 ^ 64 - al8.toNat :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod]; split <;> omega
        refine hErr (-BitVec.setWidth 64 (BitVec.ofNat 32 al8.toNat)) h64neg
          (by rw [hnegEq]; exact alert_neg_slt_zero al8 hpos) fun c' rdKeys' hEq _ => ?_
        rw [hrd] at hEq; injection hEq with hP; injection hP with hc hrk; subst hc hrk
        exact ⟨al8, hout, hnegEq⟩
      | ok ptBs ctype =>
        obtain ⟨hle16k, hltIn, hNonEmp⟩ := bsslOpenOutcome_ok_bounds hout
        have hltLen : ptBs.length < inLen.toNat := by omega
        have hMin : ptBs.length ≤ min inLen.toNat 16384 := by omega
        have hmSp := ptBuf_split_region (n := ptBs.length) hOutCap.2
          (fun hw => Nat.le_trans hMin (hW0 hw)) (fun hw => Nat.le_trans hMin (hW1 hw))
          (F := Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆
            cell (t := i8) pCtype 0#8 ⋆ cell64 pDec 0#64 ⋆ R) (by fperm hm)
        let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
        let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
        let restWork :=
          if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
          else SrvWorkMem hs hsBufBs
        let restFrame : Mem 64 → Prop :=
          region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆ restWork ⋆
          TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr 0#64 ⋆ R
        have hFoc2 := hs_focus_field_ff (by decide : 296 + 608 ≤ 2752)
          (SSL_HANDSHAKE.slice_read_aead hs)
          (by dsimp only [restFrame, ptBuf, ptCap, restWork] at hmSp ⊢
              fperm hmSp : (Eq (hs.At hsPtr) ⋆
                (region ptBuf ptBs.length ⋆ cell64 pDec 0#64 ⋆ cell (t := i8) pCtype 0#8 ⋆
                  restFrame)) m)
        obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
          (by unfold hsFieldFrame at hFoc2
              framecalc using hFoc2 :
                ((Eq (hs.read_aead.At (hsPtr + 296#64)) ⋆ region ptBuf ptBs.length ⋆
                  region pDec 8 ⋆ region pCtype 1) ⋆
                  (Eq ((hs.toBytes.drop 904).At (hsPtr + 296#64 + 608#64)) ⋆
                    Eq ((hs.toBytes.take 296).At hsPtr) ⋆ restFrame)) m)
        refine ⟨Eq m_rem, by fperm hmR, fun m' hm' => ?_⟩
        have hDomEq : m'.inter ro.mem = ∅ ∧ (∀ k, k ∈ m → k ∈ m') :=
          sep_dom_eq_ro hDisj hmR
            (by fperm hm' : ((Eq ((hs.read_aead.set_seq (hs.read_aead.seq + 1#64)).At
                (hsPtr + 296#64)) ⋆ Eq (ptBs.At ptBuf) ⋆
              cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆
              cell (t := i8) pCtype ctype.toBitVec) ⋆ Eq m_rem) m')
            (dom_eq_sep (dom_eq_sep (dom_eq_sep
              (dom_eq_bytes_bytes (by simp [SSL_AEAD_CTX.toBytes_length]))
              (dom_eq_reg_bytes rfl))
              (dom_eq_reg_bytes (Int.toBytes_length 8 _)))
              (by rw [FC.cell_i8_eq_bytes]; exact dom_eq_reg_bytes (Int.toBytes_length 1 _)))
        have hm'1 := sep_eq_rem_elim_ff hFrem (by fperm hm' :
          ((Eq ((hs.read_aead.set_seq (hs.read_aead.seq + 1#64)).At (hsPtr + 296#64)) ⋆
            Eq (ptBs.At ptBuf) ⋆ cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆
            cell (t := i8) pCtype ctype.toBitVec) ⋆ Eq m_rem) m')
        have hm'Hs := hs_repack_field_ff (hs := hs)
          (hs' := hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64)))
          (SSL_AEAD_CTX.toBytes_length _) (by decide : 296 + 608 ≤ 2752)
          (SSL_HANDSHAKE.set_read_aead_toBytes hs _)
          (R := Eq (ptBs.At ptBuf) ⋆ cell64 pDec (BitVec.ofNat 64 ptBs.length) ⋆
            cell (t := i8) pCtype ctype.toBitVec ⋆ restFrame)
          (by unfold hsFieldFrame; fperm hm'1)
        exact hOk c rdKeys ptBs ctype m' hrd hout hle16k hltLen hNonEmp hDomEq.1
          (fun hr => tlsBothNullReserved_of_dom_eq hr hDomEq.2)
          (by dsimp only [restFrame, ptBuf, ptCap, restWork] at hm'Hs; fperm hm'Hs)

public theorem fin_step_verify_spec_wrap {ro : RoState}
    {hsPtr msgPtr msgLen outPtr outLenPtr : BitVec 64}
    {hs hsM : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {msgBs hsBufBs' trBuf : List UInt8} {outCap : Nat}
    {wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {W : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hHsV : HsPtrValid hsPtr) (hDead : hsM.dead = 0#8)
    (hVtab : HsAeadVtablesRo ro m hsM) (hMethRo : SrvProtocolMethodRo ro hsM.method)
    (hEvpAead : EvpAeadRo ro) (hMsgL : msgBs.length = msgLen.toNat)
    (hTrWf : SrvTrWf ro hsPtr hsM bt cid? trBuf)
    (hWrAead : SrvAeadState ro hsM.write_aead wrAead?)
    (hOutNN : outPtr ≠ 0#64) (hLenNN : outLenPtr ≠ 0#64)
    (hOutCap : 30 ≤ outCap ∧ outCap ≤ 2 ^ 64)
    (hNullRes : hsM.write_aead.ctx.aead ≠ 0#64 →
      tlsBothNullReserved ro m ∧
      (hsM.is_server = 0#8 ∧ hsM.ccs_sent = 0#8 ∧ hsM.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64))
    (hDisj : m.inter ro.mem = ∅)
    (hLenEq : msgLen.toNat = 4 + hsM.hash_len.toNat)
    (hCidProps : ∀ c, cipherIdToCipher? hsM.cipher_id = some c →
      hsM.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      hsM.key_len = BitVec.ofNat 8 c.keyLen ∧
      bt.err = false ∧ bt.md? = some c.hash ∧
      bt.hashedMsgs.length + 128 < maxHashMsgBytes c.hash)
    (hPreBuf : hsM.read_buf = hs.read_buf ∧ hsM.read_buf_cap = hs.read_buf_cap ∧
      hsM.read_buf_len = hs.read_buf_len ∧
      hsM.work_buf = hs.work_buf ∧ hsM.work_cap = hs.work_cap ∧
      hsM.hs_buf = hs.hs_buf ∧ hsM.hs_buf_cap = hs.hs_buf_cap ∧
      hsM.transcript.buffer = hs.transcript.buffer ∧
      hsM.transcript.buffer_cap = hs.transcript.buffer_cap ∧
      hsM.method = hs.method ∧
      (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 →
        hsBufBs'.length = hs.hs_buf_cap.toNat ∧ hsM.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat))
    (hMem :
      (msgPtr = outPtr ∧ msgLen.toNat ≤ outCap ∧
        (Eq (hsM.At hsPtr) ⋆ W ⋆ TrBufMem hs.transcript trBuf ⋆
          Eq (msgBs.At outPtr) ⋆ region (outPtr + msgLen) (outCap - msgLen.toNat) ⋆
          cell64 outLenPtr 0#64) m) ∨
      (msgPtr ≠ outPtr ∧
        (Eq (hsM.At hsPtr) ⋆ W ⋆ TrBufMem hs.transcript trBuf ⋆
          region outPtr outCap ⋆ cell64 outLenPtr 0#64) m ∧
        (∀ mr, W mr → ∃ R', (Eq (msgBs.At msgPtr) ⋆ R') mr)))
    (hQ : ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (trBuf' outBs : List UInt8)
      (outLen' : BitVec 64) m',
      (rc = 1#32 ∨ rc = -51#32 ∨ rc = -80#32) → m'.inter ro.mem = ∅ →
      hs'.read_buf = hs.read_buf → hs'.read_buf_cap = hs.read_buf_cap →
      hs'.read_buf_len = hs.read_buf_len →
      hs'.work_buf = hs.work_buf → hs'.work_cap = hs.work_cap →
      hs'.hs_buf = hs.hs_buf → hs'.hs_buf_cap = hs.hs_buf_cap →
      hs'.transcript.buffer = hs.transcript.buffer →
      hs'.transcript.buffer_cap = hs.transcript.buffer_cap →
      hs'.method = hs.method →
      (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 →
        hsBufBs'.length = hs.hs_buf_cap.toNat ∧ hs'.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat) →
      outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
      (rc = 1#32 →
        hs'.finished_verified = 1#8 ∧ hs'.in_handshake = 0#8 ∧
        hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧ hs'.dead = 0#8 ∧
        hs'.expected_verify_data = c0ArrZero 48 ∧ hs'.secret = c0ArrZero 48 ∧
        hs'.client_handshake_secret = c0ArrZero 48 ∧ hs'.server_handshake_secret = c0ArrZero 48 ∧
        hs'.ecdhe_private = c0ArrZero 32 ∧ hs'.ecdhe_shared = c0ArrZero 32) →
      (rc = -51#32 → hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32) →
      (Eq (hs'.At hsPtr) ⋆ W ⋆ TrBufMem hs.transcript trBuf' ⋆
        Eq (outBs.At outPtr) ⋆ region (outPtr + outLen') (outCap - outLen'.toNat) ⋆
        cell64 outLenPtr outLen') m' → Q (rc, ()) m') :
    srvFinVerifyAndSwitchSpec ro (hsPtr, msgPtr, msgLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [srvFinVerifyAndSwitchSpec]
  have hTrEq : TrBufMem hsM.transcript trBuf = TrBufMem hs.transcript trBuf := by
    unfold TrBufMem; rw [hPreBuf.2.2.2.2.2.2.2.1]
  have hTrEq' : ∀ tb, TrBufMem hsM.transcript tb = TrBufMem hs.transcript tb := fun tb => by
    unfold TrBufMem; rw [hPreBuf.2.2.2.2.2.2.2.1]
  refine ⟨hsM, bt, cid?, msgBs, trBuf, outCap, 0#64, wrAead?, W,
    hHsV, hVtab, hDead, hMethRo, hMsgL, hTrWf, hWrAead, hLenNN, fun _ => hOutCap,
    fun h => hNullRes h.2, ?_, ?_, ?_, hDisj, ?_⟩
  · rcases hMem with ⟨rfl, _, hm⟩ | ⟨hne, hm, _⟩
    · rw [ite_eq_right hOutNN, ite_eq_left rfl, hTrEq]; fperm hm
    · rw [ite_eq_right hOutNN, ite_eq_right hne, hTrEq]; fperm hm
  · intro ⟨_, heq⟩
    rcases hMem with ⟨_, hle, _⟩ | ⟨hne, _, _⟩
    · exact hle
    · exact absurd heq hne
  · intro hor
    rcases hMem with ⟨rfl, _, _⟩ | ⟨_, _, hBr⟩
    · rcases hor with h | h
      · exact absurd h hOutNN
      · exact absurd rfl h
    · exact hBr
  · cases hcid : cipherIdToCipher? hsM.cipher_id with
    | none =>
      intro trBuf' m' hD' _ hm'
      rw [hTrEq'] at hm'
      obtain ⟨outBs, outLen', hbl, hle, _, hm''⟩ :=
        srvFailEmitOutMem_elim hLenNN (fun _ => hOutCap) (by fperm hm')
      rw [ite_eq_right hOutNN] at hm''
      let hsF := hsAfterSrvFailEmit (hsM.set_expected_verify_data (c0ArrZero 48)) 51#32 outPtr
        outLenPtr
      have hBufF : hsF.read_buf = hs.read_buf ∧ hsF.read_buf_cap = hs.read_buf_cap ∧
          hsF.read_buf_len = hs.read_buf_len ∧ hsF.work_buf = hs.work_buf ∧
          hsF.work_cap = hs.work_cap ∧ hsF.hs_buf = hs.hs_buf ∧
          hsF.hs_buf_cap = hs.hs_buf_cap ∧ hsF.transcript.buffer = hs.transcript.buffer ∧
          hsF.transcript.buffer_cap = hs.transcript.buffer_cap ∧ hsF.method = hs.method ∧
          hsF.hs_buf_len = hsM.hs_buf_len ∧ hsF.dead = 1#8 ∧ hsF.state = 255#32 ∧
          hsF.wait = 0#32 := by
        unfold hsF hsAfterSrvFailEmit; split <;>
          exact ⟨hPreBuf.1, hPreBuf.2.1, hPreBuf.2.2.1, hPreBuf.2.2.2.1, hPreBuf.2.2.2.2.1,
            hPreBuf.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.2.1,
            hPreBuf.2.2.2.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl⟩
      exact hQ (-51#32) hsF trBuf' outBs outLen' m' (Or.inr (Or.inl rfl)) hD'
        hBufF.1 hBufF.2.1 hBufF.2.2.1 hBufF.2.2.2.1 hBufF.2.2.2.2.1 hBufF.2.2.2.2.2.1
        hBufF.2.2.2.2.2.2.1 hBufF.2.2.2.2.2.2.2.1 hBufF.2.2.2.2.2.2.2.2.1
        hBufF.2.2.2.2.2.2.2.2.2.1
        (fun hb => by rw [hBufF.2.2.2.2.2.2.2.2.2.2.1]; exact hPreBuf.2.2.2.2.2.2.2.2.2.2 hb)
        hbl hle (fun h => absurd h (by decide))
        (fun _ => ⟨hBufF.2.2.2.2.2.2.2.2.2.2.2.1, hBufF.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hBufF.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        (by fperm hm'')
    | some c =>
      obtain ⟨hHl, hKl, hErr, hMd, hBound⟩ := hCidProps c hcid
      have hGetH : bt.getHash = some (c.hash.hash bt.hashedMsgs) := by
        simp [BufferedTranscript.getHash, hErr, hMd]
      have hHlNat : hsM.hash_len.toNat = c.hash.digestLen := by
        rw [hHl]; rcases cipher_digestLen_32_or_48 c with h | h <;> simp [h]
      have hPtL : msgLen.toNat = 4 + c.hash.digestLen := by omega
      have hBnd : bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes c.hash := by
        rcases cipher_digestLen_32_or_48 c with h | h <;> omega
      refine ⟨c.hash.hash bt.hashedMsgs, evpAeadRo_cipher hEvpAead c, hHl, hKl, hPtL, hErr, hMd,
        hGetH, hBnd, ?_⟩
      split
      · intro trBuf' m' hD' _ hm'
        rw [hTrEq'] at hm'
        obtain ⟨outBs, outLen', hbl, hle, _, hm''⟩ :=
          srvFailEmitOutMem_elim hLenNN (fun _ => hOutCap) (by fperm hm')
        rw [ite_eq_right hOutNN] at hm''
        let hsF := hsAfterSrvFailEmit (hsM.set_expected_verify_data (c0ArrZero 48)) 51#32 outPtr
          outLenPtr
        have hBufF : hsF.read_buf = hs.read_buf ∧ hsF.read_buf_cap = hs.read_buf_cap ∧
            hsF.read_buf_len = hs.read_buf_len ∧ hsF.work_buf = hs.work_buf ∧
            hsF.work_cap = hs.work_cap ∧ hsF.hs_buf = hs.hs_buf ∧
            hsF.hs_buf_cap = hs.hs_buf_cap ∧ hsF.transcript.buffer = hs.transcript.buffer ∧
            hsF.transcript.buffer_cap = hs.transcript.buffer_cap ∧ hsF.method = hs.method ∧
            hsF.hs_buf_len = hsM.hs_buf_len ∧ hsF.dead = 1#8 ∧ hsF.state = 255#32 ∧
            hsF.wait = 0#32 := by
          unfold hsF hsAfterSrvFailEmit; split <;>
            exact ⟨hPreBuf.1, hPreBuf.2.1, hPreBuf.2.2.1, hPreBuf.2.2.2.1, hPreBuf.2.2.2.2.1,
              hPreBuf.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.2.1,
              hPreBuf.2.2.2.2.2.2.2.2.1, hPreBuf.2.2.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl⟩
        exact hQ (-51#32) hsF trBuf' outBs outLen' m' (Or.inr (Or.inl rfl)) hD'
          hBufF.1 hBufF.2.1 hBufF.2.2.1 hBufF.2.2.2.1 hBufF.2.2.2.2.1 hBufF.2.2.2.2.2.1
          hBufF.2.2.2.2.2.2.1 hBufF.2.2.2.2.2.2.2.1 hBufF.2.2.2.2.2.2.2.2.1
          hBufF.2.2.2.2.2.2.2.2.2.1
          (fun hb => by rw [hBufF.2.2.2.2.2.2.2.2.2.2.1]; exact hPreBuf.2.2.2.2.2.2.2.2.2.2 hb)
          hbl hle (fun h => absurd h (by decide))
          (fun _ => ⟨hBufF.2.2.2.2.2.2.2.2.2.2.2.1, hBufF.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hBufF.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
          (by fperm hm'')
      · intro hs' trBuf' m' hD' hInst hh3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hWip
          p7 p8 p9 p10 p11 _ _ _ _ _ _ hm'
        rw [hTrEq'] at hm'
        exact hQ 1#32 hs' trBuf' [] 0#64 m' (Or.inl rfl) hD'
          (hInst.1.trans hPreBuf.1) (hInst.2.1.trans hPreBuf.2.1)
          (hInst.2.2.1.trans hPreBuf.2.2.1) (hInst.2.2.2.1.trans hPreBuf.2.2.2.1)
          (hInst.2.2.2.2.1.trans hPreBuf.2.2.2.2.1) (hInst.2.2.2.2.2.1.trans hPreBuf.2.2.2.2.2.1)
          (hInst.2.2.2.2.2.2.1.trans hPreBuf.2.2.2.2.2.2.1)
          (hInst.2.2.2.2.2.2.2.1.trans hPreBuf.2.2.2.2.2.2.2.1)
          (hInst.2.2.2.2.2.2.2.2.1.trans hPreBuf.2.2.2.2.2.2.2.2.1)
          (hInst.2.2.2.2.2.2.2.2.2.trans hPreBuf.2.2.2.2.2.2.2.2.2.1)
          (fun hb => by rw [hh3]; exact hPreBuf.2.2.2.2.2.2.2.2.2.2 hb)
          rfl (Nat.zero_le _)
          (fun _ => ⟨p7, p8, p9, p10, p11, hWip.1, hWip.2.1, hWip.2.2.1, hWip.2.2.2.1,
            hWip.2.2.2.2.1, hWip.2.2.2.2.2⟩)
          (fun h => absurd h (by decide))
          (by rw [show Eq (([] : List UInt8).At outPtr) = emp from bytes_nil_eq_emp outPtr]
              simp only [BitVec.add_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
              fperm hm')

/-! ## 6. `#assert_std3` Audits -/

public theorem srvAlertOutcome_peerFatal_neg_fs {hs : SSL_HANDSHAKE} {bs : List UInt8}
    {pr : BitVec 8} {pad : BitVec 32} (hAl : srvAlertOutcome hs bs = .peerFatal pr pad) :
    (-pad).toInt < 0 ∧ -pad ≠ 0#32 := by
  have hbounds : 0 < pad.toNat ∧ pad.toNat < 256 := by
    unfold srvAlertOutcome srvAlertOutcomePure at hAl
    cases hdb : bs with
    | nil => simp [hdb] at hAl
    | cons a r1 => cases r1 with
    | nil => simp [hdb] at hAl
    | cons b r2 => cases r2 with
    | cons _ _ => simp [hdb] at hAl
    | nil =>
      simp [hdb] at hAl
      split at hAl
      · split at hAl
        · cases hAl
        · split at hAl
          · split at hAl <;> cases hAl
          · cases hAl
      · split at hAl
        · injection hAl with _ hp; subst hp
          split
          · decide
          · rename_i hbn0
            have hlt : b.toNat < 256 := b.toBitVec.isLt
            have hbpos : 0 < b.toNat := by
              by_cases hz : b.toNat = 0
              · exfalso; apply hbn0; exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hz)
              · omega
            rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
              Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
            exact ⟨hbpos, hlt⟩
        · cases hAl
  have hNeg : (-pad).toInt < 0 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg]
    have hm : (2 ^ 32 - pad.toNat) % 2 ^ 32 = 2 ^ 32 - pad.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]; split <;> omega
  exact ⟨hNeg, fun h => by rw [h] at hNeg; exact absurd hNeg (by decide)⟩

public theorem srvAlertOutcome_failEmit_cases_fs {hs : SSL_HANDSHAKE} {bs : List UInt8}
    {al : BitVec 32} (hAl : srvAlertOutcome hs bs = .failEmit al) :
    al = 50#32 ∨ al = 47#32 := by
  unfold srvAlertOutcome srvAlertOutcomePure at hAl
  cases hdb : bs with
  | nil => simp [hdb] at hAl; exact Or.inl hAl.symm
  | cons a r1 => cases r1 with
  | nil => simp [hdb] at hAl; exact Or.inl hAl.symm
  | cons b r2 => cases r2 with
  | cons _ _ => simp [hdb] at hAl; exact Or.inl hAl.symm
  | nil =>
    simp [hdb] at hAl
    split at hAl
    · split at hAl
      · cases hAl
      · split at hAl
        · split at hAl <;> cases hAl
        · injection hAl with h; exact Or.inl h.symm
    · split at hAl; · cases hAl
      injection hAl with h; exact Or.inr h.symm

public theorem fin_step_memzero_ptbuf_spec {ro : RoState}
    {hs : SSL_HANDSHAKE} {outPtr : BitVec 64} {outCap : Nat} {ptBs hsBufBs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hOutMax : outCap ≤ 2 ^ 64) (hPtLe : ptBs.length ≤ 16384)
    (hW0 : hs.work_buf = 0#64 → ptBs.length ≤ outCap)
    (hW1 : hs.work_buf ≠ 0#64 → ptBs.length ≤ srvWlim hs)
    (hD : m.inter ro.mem = ∅)
    (hm :
      let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
      let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
      (Eq (ptBs.At ptBuf) ⋆ region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
        (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
         else SrvWorkMem hs hsBufBs) ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ → (∀ k, k ∈ m → k ∈ m') →
      (SrvWorkMem hs hsBufBs ⋆ region outPtr outCap ⋆ F) m' → Q () m') :
    let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
    bsslMemzeroU8Spec (ptBuf, BitVec.ofNat 64 ptBs.length, ()) m Q X := by
  dsimp only at hm ⊢
  let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
  let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
  let restWork :=
    if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
    else SrvWorkMem hs hsBufBs
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (Eq (ptBs.At ptBuf) ⋆
      (region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆ restWork ⋆ F)) m)
  refine ⟨Eq m_rem, ?_, fun m' hm' => ?_⟩
  · have hn : (BitVec.ofNat 64 ptBs.length).toNat = ptBs.length := by
      simp [Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
    rw [hn]; framecalc using hmR
  · have hn : (BitVec.ofNat 64 ptBs.length).toNat = ptBs.length := by
      simp [Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
    rw [hn] at hm'
    obtain ⟨hD', hdom'⟩ := sep_dom_eq_ro hD hmR hm'
      (dom_eq_bytes_bytes (by simp [List.length_replicate]))
    have hm'1 := sep_eq_rem_elim_ff hFrem hm'
    exact hQ m' hD' hdom' (ptBuf_rejoin_region hOutMax List.length_replicate hW0 hW1
      (by dsimp only [ptBuf, ptCap, restWork] at hm'1; fperm hm'1))

public theorem fin_step_memcpy_abuf_spec {ro : RoState}
    {pAbuf ptBuf : BitVec 64} {ptBs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hPos : 0 < ptBs.length) (hLe4 : ptBs.length ≤ 4) (hD : m.inter ro.mem = ∅)
    (hm : (region pAbuf 4 ⋆ Eq (ptBs.At ptBuf) ⋆ F) m)
    (hQ : ∀ m', m'.inter ro.mem = ∅ → (∀ k, k ∈ m → k ∈ m') →
      (Eq (ptBs.At pAbuf) ⋆ region (pAbuf + BitVec.ofNat 64 ptBs.length) (4 - ptBs.length) ⋆
        Eq (ptBs.At ptBuf) ⋆ F) m' → Q () m') :
    bsslMemcpyU8Spec ro (pAbuf, ptBuf, BitVec.ofNat 64 ptBs.length, ()) m Q X := by
  have hsp : region pAbuf 4 =
      (region pAbuf ptBs.length ⋆
        region (pAbuf + BitVec.ofNat 64 ptBs.length) (4 - ptBs.length)) := by
    conv => lhs; rw [show (4 : Nat) = ptBs.length + (4 - ptBs.length) by omega]
    exact region_split (n1 := ptBs.length) (n2 := 4 - ptBs.length) (by omega)
  rw [hsp] at hm
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (region pAbuf ptBs.length ⋆
      (region (pAbuf + BitVec.ofNat 64 ptBs.length) (4 - ptBs.length) ⋆ Eq (ptBs.At ptBuf) ⋆ F)) m)
  have hn : (BitVec.ofNat 64 ptBs.length).toNat = ptBs.length := by
    simp [Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
  refine Or.inr (Or.inr ⟨ptBs, Eq m_rem, by omega, by rw [hn]; exact hmR, Or.inl (fun mr hmr => by
    subst hmr; exact ⟨_, by fperm hFrem⟩), fun m' hm' => ?_⟩)
  obtain ⟨hD', hdom'⟩ := sep_dom_eq_ro hD hmR hm' (dom_eq_reg_bytes rfl)
  have hm'1 := sep_eq_rem_elim_ff hFrem hm'
  exact hQ m' hD' hdom' (by fperm hm'1)

public theorem fin_step_hs_buf_append_spec {ro : RoState}
    {hs : SSL_HANDSHAKE} {outPtr : BitVec 64} {outCap : Nat} {ptBs hsBufBs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hOutMax : outCap ≤ 2 ^ 64) (hPtLe : ptBs.length ≤ 16384)
    (hW0 : hs.work_buf = 0#64 → ptBs.length ≤ outCap)
    (hW1 : hs.work_buf ≠ 0#64 → ptBs.length ≤ srvWlim hs)
    (hHb : hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64)
    (hHsBuf : hsBufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
      hs.hs_buf_cap.toNat + 32 < 2 ^ 64)
    (hFit : ptBs.length ≤ hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat)
    (hD : m.inter ro.mem = ∅)
    (hm :
      let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
      let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
      (Eq (ptBs.At ptBuf) ⋆ region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
        (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
         else SrvWorkMem hs hsBufBs) ⋆ F) m)
    (hQ : ∀ (hsBufBs' : List UInt8) m', hsBufBs'.length = hs.hs_buf_cap.toNat →
      hsBufBs' = hsBufBs.take hs.hs_buf_len.toNat ++
        (ptBs ++ hsBufBs.drop (hs.hs_buf_len.toNat + ptBs.length)) →
      m'.inter ro.mem = ∅ → (∀ k, k ∈ m → k ∈ m') →
      (SrvWorkMem hs hsBufBs' ⋆ region outPtr outCap ⋆ F) m' → Q () m') :
    let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
    bsslMemcpyU8Spec ro
      (hs.hs_buf + hs.hs_buf_len, ptBuf, BitVec.ofNat 64 ptBs.length, ()) m Q X := by
  dsimp only at hm ⊢
  let ptBuf := if hs.work_buf ≠ 0#64 then hs.work_buf else outPtr
  let ptCap := if hs.work_buf ≠ 0#64 then srvWlim hs else outCap
  let len0 := hs.hs_buf_len.toNat
  let pre := hsBufBs.take len0
  let mid := (hsBufBs.drop len0).take ptBs.length
  let suf := hsBufBs.drop (len0 + ptBs.length)
  have hpreL : pre.length = len0 := List.length_take_of_le (by omega)
  have hmidL : mid.length = ptBs.length := by
    simp only [mid, List.length_take, List.length_drop]; omega
  have hsufL : suf.length = hs.hs_buf_cap.toNat - (len0 + ptBs.length) := by
    simp only [suf, List.length_drop]; omega
  have hSplitHb : HsBufMem hs hsBufBs =
      (Eq (pre.At hs.hs_buf) ⋆ Eq (mid.At (hs.hs_buf + hs.hs_buf_len)) ⋆
        Eq (suf.At (hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 ptBs.length))) := by
    rw [HsBufMem, ite_eq_left hHb]
    have h1 : hsBufBs = pre ++ (mid ++ suf) := by
      have hdrop : hsBufBs.drop len0 = mid ++ suf := by
        simpa [mid, suf, List.drop_drop, Nat.add_comm] using
          (List.take_append_drop ptBs.length (hsBufBs.drop len0)).symm
      rw [← hdrop]; exact (List.take_append_drop len0 hsBufBs).symm
    rw [h1, Mem.At_append_sep pre (mid ++ suf) hs.hs_buf
        (by simp [hpreL, hmidL, hsufL]; omega),
      Mem.At_append_sep mid suf (hs.hs_buf + BitVec.ofNat 64 pre.length)
        (by simp [hmidL, hsufL]; omega),
      hpreL, hmidL, show BitVec.ofNat 64 len0 = hs.hs_buf_len by simp [len0]]
    funext m0; apply propext; constructor <;> intro h <;> fperm h
  have hRestSplit : (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs ⋆ region outPtr outCap
        else SrvWorkMem hs hsBufBs) =
      (HsBufMem hs hsBufBs ⋆ if hs.work_buf ≠ 0#64 then region outPtr outCap else emp) := by
    by_cases hw : hs.work_buf = 0#64
    · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte, SrvWorkMem, emp_sep, sep_emp]
    · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
  rw [hRestSplit, hSplitHb] at hm
  let W_tail : Mem 64 → Prop :=
    Eq (pre.At hs.hs_buf) ⋆ Eq (suf.At (hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 ptBs.length)) ⋆
    Eq (ptBs.At ptBuf) ⋆ region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
    (if hs.work_buf ≠ 0#64 then region outPtr outCap else emp) ⋆ F
  obtain ⟨m_rem, hmR, hFrem⟩ := sep_eq_rem_intro_ff
    (by fperm hm : (Eq (mid.At (hs.hs_buf + hs.hs_buf_len)) ⋆ W_tail) m)
  have hn : (BitVec.ofNat 64 ptBs.length).toNat = ptBs.length := by
    simp [Nat.mod_eq_of_lt (by omega : ptBs.length < 2 ^ 64)]
  refine Or.inr (Or.inr ⟨ptBs, Eq m_rem, by omega, by rw [hn]; framecalc using hmR,
    Or.inl (fun mr hmr => by
    subst hmr; exact ⟨_, by dsimp only [W_tail] at hFrem; fperm hFrem⟩), fun m' hm' => ?_⟩)
  obtain ⟨hD', hdom'⟩ := sep_dom_eq_ro hD hmR hm' (dom_eq_bytes_bytes hmidL)
  have hm'1 := sep_eq_rem_elim_ff hFrem hm'
  let hsBufBs' := pre ++ (ptBs ++ suf)
  have hLen' : hsBufBs'.length = hs.hs_buf_cap.toNat := by
    simp only [hsBufBs', List.length_append, hpreL, hsufL]; omega
  have hJoinHb : (Eq (pre.At hs.hs_buf) ⋆ Eq (ptBs.At (hs.hs_buf + hs.hs_buf_len)) ⋆
      Eq (suf.At (hs.hs_buf + hs.hs_buf_len + BitVec.ofNat 64 ptBs.length))) =
      HsBufMem hs hsBufBs' := by
    rw [HsBufMem, ite_eq_left hHb]
    rw [show hsBufBs' = pre ++ (ptBs ++ suf) from rfl,
      Mem.At_append_sep pre (ptBs ++ suf) hs.hs_buf (by simp [hpreL, hsufL]; omega),
      Mem.At_append_sep ptBs suf (hs.hs_buf + BitVec.ofNat 64 pre.length) (by simp [hsufL]; omega),
      hpreL, show BitVec.ofNat 64 len0 = hs.hs_buf_len by simp [len0]]
    funext m0; apply propext; constructor <;> intro h <;> fperm h
  have hm'2 : (Eq (ptBs.At ptBuf) ⋆
      region (ptBuf + BitVec.ofNat 64 ptBs.length) (ptCap - ptBs.length) ⋆
      (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs' ⋆ region outPtr outCap
       else SrvWorkMem hs hsBufBs') ⋆ F) m' := by
    have hRestJoin :
        (HsBufMem hs hsBufBs' ⋆ if hs.work_buf ≠ 0#64 then region outPtr outCap else emp) =
        (if hs.work_buf ≠ 0#64 then HsBufMem hs hsBufBs' ⋆ region outPtr outCap
         else SrvWorkMem hs hsBufBs') := by
      by_cases hw : hs.work_buf = 0#64
      · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte, SrvWorkMem, emp_sep, sep_emp]
      · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [← hRestJoin, ← hJoinHb]
    dsimp only [W_tail] at hm'1; fperm hm'1
  exact hQ hsBufBs' m' hLen' rfl hD' hdom' (ptBuf_rejoin_region hOutMax rfl hW0 hW1 hm'2)

public theorem fin_step_hs_dom_eq {ro : RoState} {hsPtr pCtype pDec decVal : BitVec 64}
    {hsA hsB : SSL_HANDSHAKE} {m_r mA mB : Mem 64}
    (hDA : mA.inter ro.mem = ∅)
    (hmA : ((Eq (hsA.At hsPtr) ⋆ cell (t := i8) pCtype 22#8 ⋆ cell64 pDec decVal) ⋆ Eq m_r) mA)
    (hmB : (Eq (hsB.At hsPtr) ⋆ cell (t := i8) pCtype 22#8 ⋆ cell64 pDec decVal ⋆ Eq m_r) mB) :
    ∀ k, k ∈ mA → k ∈ mB :=
  (sep_dom_eq_ro hDA hmA
    (by fperm hmB :
      ((Eq (hsB.At hsPtr) ⋆ cell (t := i8) pCtype 22#8 ⋆ cell64 pDec decVal) ⋆ Eq m_r) mB)
    (dom_eq_sep
      (dom_eq_sep (dom_eq_bytes_bytes (by simp [SSL_HANDSHAKE.toBytes_length]))
        (fun _ _ _ h1 h2 => by
          rw [FC.cell_i8_eq_bytes] at h1 h2; exact dom_eq_bytes_bytes rfl _ _ _ h1 h2))
      (dom_eq_bytes_bytes rfl))).2

public theorem fin_step_match_triv {hs : SSL_HANDSHAKE} {inBs ptBs0 : List UInt8}
    {rdAead? : Option (Tls13Cipher × Tls13TrafficKeys)}
    {c0 : Tls13Cipher} {rdKeys0 : Tls13TrafficKeys}
    (hRd0 : rdAead? = some (c0, rdKeys0))
    (hOpenHs : bsslOpenOutcome c0 rdKeys0 (UInt64.ofBitVec hs.read_aead.seq) inBs = .ok ptBs0 22)
    (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys)
    (hrd : rdAead? = some (c, rdKeys)) (_ : rc ≠ -80#32) :
    match bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs.read_aead.seq) inBs with
    | .err al => rc = -(al.toBitVec.setWidth 32) ∧ hs'.dead = 1#8
    | .ok ptBs ctype =>
      if ctype = 21 then
        match srvAlertOutcome hs ptBs with
        | .warningUserCanceled nw => rc = 2#32 ∧ hs'.warning_alert_count = nw ∧ hs'.dead = 0#8
        | .warningOverflow _ => rc = -10#32 ∧ hs'.dead = 1#8
        | .peerFatal pr pad => rc = -pad ∧ hs'.dead = 1#8 ∧ hs'.peer_alert_received = pr
        | .closeNotifyReject => rc = -10#32 ∧ hs'.dead = 1#8
        | .failEmit al => rc = -al ∧ hs'.dead = 1#8
      else if ctype ≠ 22 then rc = -10#32 ∧ hs'.dead = 1#8
      else True := by
  rw [hRd0] at hrd; injection hrd with hP; injection hP with hc hrk; subst hc hrk
  rw [hOpenHs]; simp

#assert_std3 alert_byte_eq_ff
#assert_std3 seal_alert_ok_len_ff
#assert_std3 srvFailEmitBytes_len_le_30
#assert_std3 srvFailEmitOutMem_elim
#assert_std3 bsslOpenOutcome_ok_bounds
#assert_std3 beU24_toNat_lt
#assert_std3 evpAeadRo_cipher
#assert_std3 srvAeadState_set_seq
#assert_std3 srvAeadState_of_inv
#assert_std3 hsAeadVtablesRo_of_srvAead
#assert_std3 c0ArrToByteList_setPrefix_take
#assert_std3 cipherIdToCipher?_hlen_eq
#assert_std3 cipher_keyLen_16_or_32
#assert_std3 cipher_digestLen_32_or_48
#assert_std3 stackalloc_ne_zero_of_reserved
#assert_std3 tlsBothNullReserved_of_dom_eq
#assert_std3 sep_eq_rem_intro_ff
#assert_std3 sep_eq_rem_elim_ff
#assert_std3 at_mem_same_len
#assert_std3 sep_replace_bytes_ro_disj
#assert_std3 sep_replace_hs_ro_disj
#assert_std3 sep_replace_ctx_ro_disj
#assert_std3 sep_replace_cell64_ro_disj
#assert_std3 sep_replace_region_ro_disj
#assert_std3 ctx_split_hs_ff
#assert_std3 ctx_repack_hs_ff
#assert_std3 hs_focus_field_ff
#assert_std3 hs_repack_field_ff
#assert_std3 hs_memzero_arr_wp
#assert_std3 hs_zero_step_wp
#assert_std3 transcriptStructMem_to_struct_ff
#assert_std3 transcriptStructMem_buffer_cap_eq
#assert_std3 trBuf_wipe_pre_ff
#assert_std3 trBuf_wipe_post_ff
#assert_std3 srv_fail_closed_spec_wrap
#assert_std3 srv_fail_emit_spec_wrap
#assert_std3 srv_process_alert_spec_wrap
#assert_std3 ptr_ne_of_sep_bytes_region
#assert_std3 dom_mono_of_sep_left
#assert_std3 inBs_in_R_of_ram
#assert_std3 neg_trunc_neg_u8
#assert_std3 alert_neg_slt_zero
#assert_std3 open_err_pos
#assert_std3 sep_dom_eq_ro
#assert_std3 dom_eq_sep
#assert_std3 dom_eq_reg_bytes
#assert_std3 dom_eq_bytes_bytes
#assert_std3 stackalloc2_exit_disj
#assert_std3 stackalloc3_exit_disj
#assert_std3 ptBuf_split_region
#assert_std3 ptBuf_rejoin_region
#assert_std3 fin_step_open_spec_wrap
#assert_std3 fin_step_verify_spec_wrap
#assert_std3 srvAlertOutcome_peerFatal_neg_fs
#assert_std3 srvAlertOutcome_failEmit_cases_fs
#assert_std3 fin_step_memzero_ptbuf_spec
#assert_std3 fin_step_memcpy_abuf_spec
#assert_std3 fin_step_hs_buf_append_spec
#assert_std3 fin_step_hs_dom_eq
#assert_std3 fin_step_match_triv

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
