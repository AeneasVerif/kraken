/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.Rfc8446
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure BIO-Driven `SSL_*` Conservation & CSPRNG Soundness Proofs (`Proofs.Ref.BioSsl`)

Zero-axiom (`<= std3`, `0` `sorry`, `0` `public section`) protocol soundness proofs over
`Ref.BioSsl` and `Spec.Ref.Rfc8446Record`:

1. **Byte-Stream Conservation across Arbitrary `WANT_READ`/`WANT_WRITE` Pauses:**
   - `flushWriteStep_conserves_virtualTx`, `flushWriteSteps_conserves_virtualTx`,
     `flushWriteSteps_drained_exact`
   - `fillReadStep_conserves_virtualRx`, `fillReadSteps_conserves_virtualRx`,
     `fillReadSteps_preserves_transport_splitStream`
2. **`SSL_peek` Non-Consumption & `SSL_read` Exact Consumption:**
   - `peekBuffered_preserves_pendingApp`, `readBuffered_exact_consumption`,
     `peek_then_read_agreement`, `readBufferedChunks_conserves_bytes`
3. **`SSL_write` Chunking into Valid RFC 8446 `rfc8446AppDataRecord`s:**
   - `effectiveMaxFrag_bounds`, `chunkPlaintext_flatten`, `chunkPlaintext_bounds`,
     `writePlan_prefix_or_full`, `write_chunks_seal_and_open_roundtrip`
4. **Two-Stage `SSL_shutdown` (`0` then `1`) RFC 8446 §6.1 Soundness:**
   - `shutdown_stage1_returns_0_emits_close_notify`,
     `shutdown_stage1_wantWrite_idempotent`,
     `shutdown_two_stage_bidirectional`,
     `shutdown_close_notify_rfc8446_roundtrip`,
     `getError_classification_sound`
5. **Mandatory CSPRNG Fail-Closed Safety (Retiring `BSSL-DEV-011`):**
   - `isAllZeroBytes_iff_all_zero`, `csprngDrawOk_fail_closed`, `csprngServerRandomOk_safe`
6. **Non-Vacuous Concrete Protocol Witnesses (`bioSsl_ref_concrete_witness`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ref.BioSsl

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446

private theorem list_isPrefixOf_self (xs : List UInt8) : xs.isPrefixOf xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem list_isPrefixOf_append (xs ys : List UInt8) :
    xs.isPrefixOf (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem list_isEmpty_of_pos {α : Type} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => cases h
  | cons _ _ => rfl

/-! ## 1. Byte-Stream Conservation Across Arbitrary `WANT_READ` / `WANT_WRITE` Pauses -/

/-- Every single `flushWriteStep` (`flushed`, `wantWrite`, or `error`) conserves the virtual
outbound byte stream `wbio.tx ++ stagedTx` byte-for-byte, and `wbio.tx` grows monotonically. -/
public theorem flushWriteStep_conserves_virtualTx (s : SslApiState) (grant : Nat)
    (hardFail : Bool) :
    let next := match s.flushWriteStep grant hardFail with
      | .flushed s' => s'
      | .wantWrite s' => s'
      | .error s' => s'
    next.virtualTx = s.virtualTx ∧ s.wbio.tx.isPrefixOf next.wbio.tx = true := by
  dsimp only [SslApiState.flushWriteStep, SslApiState.virtualTx]
  by_cases hemp : s.stagedTx.isEmpty = true
  · rw [ite_eq_left hemp]; exact ⟨rfl, list_isPrefixOf_self _⟩
  · rw [ite_eq_right hemp]
    dsimp only [BioStream.writeStep]
    cases hardFail
    · rw [ite_eq_right (by decide)]
      by_cases h0 : (min grant s.stagedTx.length == 0) = true
      · rw [ite_eq_left h0]; exact ⟨rfl, list_isPrefixOf_self _⟩
      · rw [ite_eq_right h0]; dsimp only
        let n := min grant s.stagedTx.length
        have hcons : s.wbio.tx ++ s.stagedTx.take n ++ s.stagedTx.drop n =
            s.wbio.tx ++ s.stagedTx := by
          rw [List.append_assoc, List.take_append_drop]
        have hpref := list_isPrefixOf_append s.wbio.tx (s.stagedTx.take n)
        by_cases hrem : (s.stagedTx.drop n).isEmpty = true
        · rw [ite_eq_left hrem]; exact ⟨hcons, hpref⟩
        · rw [ite_eq_right hrem]; exact ⟨hcons, hpref⟩
    · rw [ite_eq_left rfl]; exact ⟨rfl, list_isPrefixOf_self _⟩

/-- Any arbitrary sequence of `flushWriteStep` grants (including arbitrary `0`-byte `WANT_WRITE`
pauses and partial writes) conserves `wbio.tx ++ stagedTx` byte-for-byte. -/
public theorem flushWriteSteps_conserves_virtualTx (s : SslApiState) (grants : List Nat) :
    (s.flushWriteSteps grants).virtualTx = s.virtualTx := by
  induction grants generalizing s with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [SslApiState.flushWriteSteps]
    have hstep := (flushWriteStep_conserves_virtualTx s g false).1
    cases hf : s.flushWriteStep g false with
    | flushed s' => rw [hf] at hstep; exact hstep
    | wantWrite s' => rw [hf] at hstep; rw [ih s', hstep]
    | error s' => rw [hf] at hstep; exact hstep

/-- When `flushWriteSteps` drains `stagedTx` completely, `wbio.tx` equals the exact original
virtual outbound stream `s.wbio.tx ++ s.stagedTx`. -/
public theorem flushWriteSteps_drained_exact (s : SslApiState) (grants : List Nat)
    (hEmpty : (s.flushWriteSteps grants).stagedTx = []) :
    (s.flushWriteSteps grants).wbio.tx = s.wbio.tx ++ s.stagedTx := by
  have hc := flushWriteSteps_conserves_virtualTx s grants
  dsimp only [SslApiState.virtualTx] at hc
  rw [hEmpty, List.append_nil] at hc
  exact hc

/-- Every single `fillReadStep` (`ready`, `wantRead`, `eof`, or `error`) conserves the virtual
inbound byte stream `stagedRx ++ rbio.rx` byte-for-byte, and `stagedRx` grows monotonically. -/
public theorem fillReadStep_conserves_virtualRx (s : SslApiState) (target grant : Nat)
    (hardFail : Bool) :
    let next := match s.fillReadStep target grant hardFail with
      | .ready s' => s'
      | .wantRead s' => s'
      | .eof s' => s'
      | .error s' => s'
    next.virtualRx = s.virtualRx ∧ s.stagedRx.isPrefixOf next.stagedRx = true := by
  dsimp only [SslApiState.fillReadStep, SslApiState.virtualRx]
  by_cases hle : target ≤ s.stagedRx.length
  · rw [ite_eq_left hle]; exact ⟨rfl, list_isPrefixOf_self _⟩
  · rw [ite_eq_right hle]
    dsimp only [BioStream.readStep]
    cases hardFail
    · rw [ite_eq_right (by decide)]
      by_cases hemp : s.rbio.rx.isEmpty = true
      · rw [ite_eq_left hemp]
        cases hEof : s.rbio.rxEof
        · rw [ite_eq_right (by decide)]; exact ⟨rfl, list_isPrefixOf_self _⟩
        · rw [ite_eq_left rfl]; exact ⟨rfl, list_isPrefixOf_self _⟩
      · rw [ite_eq_right hemp]
        let n := min (min (target - s.stagedRx.length) grant) s.rbio.rx.length
        by_cases h0 : (n == 0) = true
        · rw [ite_eq_left h0]; exact ⟨rfl, list_isPrefixOf_self _⟩
        · rw [ite_eq_right h0]; dsimp only
          have hcons : s.stagedRx ++ s.rbio.rx.take n ++ s.rbio.rx.drop n =
              s.stagedRx ++ s.rbio.rx := by
            rw [List.append_assoc, List.take_append_drop]
          have hpref := list_isPrefixOf_append s.stagedRx (s.rbio.rx.take n)
          by_cases hdone : target ≤ (s.stagedRx ++ s.rbio.rx.take n).length
          · rw [ite_eq_left hdone]; exact ⟨hcons, hpref⟩
          · rw [ite_eq_right hdone]; exact ⟨hcons, hpref⟩
    · rw [ite_eq_left rfl]; exact ⟨rfl, list_isPrefixOf_self _⟩

/-- Any arbitrary sequence of `fillReadStep` grants (including arbitrary `0`-byte `WANT_READ`
pauses and 1-byte TCP splits) conserves `stagedRx ++ rbio.rx` byte-for-byte. -/
public theorem fillReadSteps_conserves_virtualRx (s : SslApiState) (target : Nat)
    (grants : List Nat) :
    (s.fillReadSteps target grants).virtualRx = s.virtualRx := by
  induction grants generalizing s with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [SslApiState.fillReadSteps]
    have hstep := (fillReadStep_conserves_virtualRx s target g false).1
    cases hf : s.fillReadStep target g false with
    | ready s' => rw [hf] at hstep; exact hstep
    | wantRead s' => rw [hf] at hstep; rw [ih s', hstep]
    | eof s' => rw [hf] at hstep; exact hstep
    | error s' => rw [hf] at hstep; exact hstep

/-- Because `fillReadSteps` conserves `virtualRx = stagedRx ++ rbio.rx` identically, the RFC 8446
§5.1 `TransportStream.splitStream` framing of the virtual inbound wire stream is invariant across
all non-blocking `WANT_READ` pauses and arbitrary BIO chunk schedules. -/
public theorem fillReadSteps_preserves_transport_splitStream (s : SslApiState) (target : Nat)
    (grants : List Nat) (maxBodyLen : Nat := bsslMaxEncryptedLen) :
    TransportStream.splitStream (s.fillReadSteps target grants).virtualRx maxBodyLen =
      TransportStream.splitStream s.virtualRx maxBodyLen := by
  rw [fillReadSteps_conserves_virtualRx]

/-! ## 2. `SSL_peek` Non-Consumption & `SSL_read` Exact Consumption -/

/-- `SSL_peek` returns the exact prefix `s.pendingApp.take num` without consuming any byte from
`s.pendingApp`. -/
public theorem peekBuffered_preserves_pendingApp (s : SslApiState) (num : Nat) :
    (s.peekBuffered num).1 = s.pendingApp.take num ∧
    (s.peekBuffered num).2.pendingApp = s.pendingApp ∧
    (s.peekBuffered num).1.length = min num s.pendingApp.length := by
  refine ⟨rfl, rfl, ?_⟩
  simp [SslApiState.peekBuffered]

/-- `SSL_read` returns the exact prefix `s.pendingApp.take (min num s.pendingApp.length)` and
conserves all pending bytes: `delivered ++ next.pendingApp = s.pendingApp`. -/
public theorem readBuffered_exact_consumption (s : SslApiState) (num : Nat) :
    let (delivered, s') := s.readBuffered num
    delivered.length = min num s.pendingApp.length ∧
    delivered ++ s'.pendingApp = s.pendingApp := by
  dsimp only [SslApiState.readBuffered]
  refine ⟨?_, List.take_append_drop _ _⟩
  rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]

/-- Repeated `SSL_peek` followed by `SSL_read` with the same `num` yields byte-for-byte identical
plaintext, with `SSL_read` consuming exactly the peeked prefix. -/
public theorem peek_then_read_agreement (s : SslApiState) (num : Nat) :
    let (peeked, s1) := s.peekBuffered num
    let (readOut, s2) := s1.readBuffered num
    peeked = readOut ∧ readOut ++ s2.pendingApp = s.pendingApp := by
  dsimp only [SslApiState.peekBuffered, SslApiState.readBuffered]
  have htake : s.pendingApp.take num = s.pendingApp.take (min num s.pendingApp.length) := by
    by_cases h : num ≤ s.pendingApp.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (Nat.le_refl _)]
  exact ⟨htake, List.take_append_drop _ _⟩

/-- Draining `s.pendingApp` across ANY arbitrary list of caller `SSL_read` chunk sizes (`read_size`
= 1, 7, 16384, etc.) conserves every single byte: `delivered ++ s'.pendingApp = s.pendingApp`. -/
public theorem readBufferedChunks_conserves_bytes (s : SslApiState) (sizes : List Nat) :
    let (delivered, s') := s.readBufferedChunks sizes
    delivered ++ s'.pendingApp = s.pendingApp := by
  induction sizes generalizing s with
  | nil => simp [SslApiState.readBufferedChunks]
  | cons n ns ih =>
    dsimp only [SslApiState.readBufferedChunks]
    have h1 := (readBuffered_exact_consumption s n).2
    have h2 := ih (s.readBuffered n).2
    rw [List.append_assoc, h2]
    exact h1

/-! ## 3. `SSL_write` Plaintext Chunking & RFC 8446 `rfc8446AppDataRecord` Soundness -/

/-- `effectiveMaxFrag` always lies in `[1, 16384]`. -/
public theorem effectiveMaxFrag_bounds (maxFrag : Nat) :
    1 ≤ effectiveMaxFrag maxFrag ∧ effectiveMaxFrag maxFrag ≤ ssl3RtMaxPlainLen := by
  dsimp only [effectiveMaxFrag, ssl3RtMaxPlainLen]
  by_cases h0 : maxFrag = 0
  · subst h0; simp
  · simp only [beq_iff_eq, h0, ↓reduceIte]; omega

private theorem chunkPlaintextAux_flatten :
    ∀ (fuel k : Nat) (bs : List UInt8),
      bs.length ≤ fuel → 0 < k → (chunkPlaintextAux fuel k bs).flatten = bs
  | 0, _, bs, hlen, _ => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; rfl
  | _ + 1, _, [], _, _ => rfl
  | fuel + 1, k, b :: rest, hlen, hk => by
    dsimp only [chunkPlaintextAux]
    have hkne : (k == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by rw [hkne]; decide)]
    simp only [List.flatten_cons]
    have hdropLen : ((b :: rest).drop k).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
    have hstep := chunkPlaintextAux_flatten fuel k ((b :: rest).drop k) hdropLen hk
    rw [hstep, List.take_append_drop]

private theorem chunkPlaintextAux_bounds :
    ∀ (fuel k : Nat) (bs : List UInt8),
      bs.length ≤ fuel → 0 < k →
      ∀ c ∈ chunkPlaintextAux fuel k bs, 1 ≤ c.length ∧ c.length ≤ k
  | 0, _, _, _, _, _, hc => by simp [chunkPlaintextAux] at hc
  | _ + 1, _, [], _, _, _, hc => by simp [chunkPlaintextAux] at hc
  | fuel + 1, k, b :: rest, hlen, hk, c, hc => by
    dsimp only [chunkPlaintextAux] at hc
    have hkne : (k == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by rw [hkne]; decide)] at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · simp only [List.length_take, List.length_cons]; omega
    · have hdropLen : ((b :: rest).drop k).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
      exact chunkPlaintextAux_bounds fuel k ((b :: rest).drop k) hdropLen hk c hc'

/-- **Plaintext Conservation under `SSL_write` Chunking:** concatenating all chunks produced by
`chunkPlaintext maxFrag pt` recovers `pt` byte-for-byte. -/
public theorem chunkPlaintext_flatten (maxFrag : Nat) (pt : List UInt8) :
    (chunkPlaintext maxFrag pt).flatten = pt :=
  chunkPlaintextAux_flatten pt.length (effectiveMaxFrag maxFrag) pt (Nat.le_refl _)
    (effectiveMaxFrag_bounds maxFrag).1

/-- Every chunk produced by `chunkPlaintext maxFrag pt` is non-empty and fits within both
`effectiveMaxFrag maxFrag` and RFC 8446 §5.1 `ssl3RtMaxPlainLen` (`16384` B). -/
public theorem chunkPlaintext_bounds (maxFrag : Nat) (pt : List UInt8) :
    ∀ c ∈ chunkPlaintext maxFrag pt,
      1 ≤ c.length ∧ c.length ≤ effectiveMaxFrag maxFrag ∧ c.length ≤ ssl3RtMaxPlainLen := by
  have hb := effectiveMaxFrag_bounds maxFrag
  intro c hc
  have h1 := chunkPlaintextAux_bounds pt.length (effectiveMaxFrag maxFrag) pt (Nat.le_refl _)
    hb.1 c hc
  exact ⟨h1.1, h1.2, Nat.le_trans h1.2 hb.2⟩

/-- In `SSL_MODE_ENABLE_PARTIAL_WRITE`, `writePlan` selects a prefix of the full chunked plaintext;
in default mode, `writePlan` covers the entire plaintext `pt`. -/
public theorem writePlan_prefix_or_full (s : SslApiState) (pt : List UInt8) :
    (s.writePlan pt).flatten.isPrefixOf pt = true ∧
    (s.partialWrite = false → (s.writePlan pt).flatten = pt) := by
  dsimp only [SslApiState.writePlan]
  have hflat := chunkPlaintext_flatten s.maxSendFrag pt
  cases s.partialWrite
  · refine ⟨by rw [ite_eq_right (by decide), hflat]; exact list_isPrefixOf_self _,
            fun _ => by rw [ite_eq_right (by decide), hflat]⟩
  · refine ⟨?_, fun h => absurd h (by decide)⟩
    rw [ite_eq_left rfl]
    cases hcs : chunkPlaintext s.maxSendFrag pt with
    | nil => rfl
    | cons c cs =>
      rw [hcs, List.flatten_cons] at hflat
      rw [← hflat]; simp [list_isPrefixOf_append]

/-- Pure multi-record RFC 8446 sealing of application chunks (matching `Spec.Ssl.SslLib`). -/
public def sealAppChunks (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64) :
    List (List UInt8) → Except UInt8 (List (List UInt8))
  | [] => .ok []
  | c :: cs =>
    match rfc8446AppDataRecord cipher keys seq c 0 with
    | .error ad => .error ad
    | .ok rec =>
      match sealAppChunks cipher keys (seq + 1) cs with
      | .error ad => .error ad
      | .ok rest => .ok (rec :: rest)

private theorem sealAppChunks_roundtrip_aux (cipher : CipherSuite) (keys : TrafficKeys) :
    ∀ (chunks : List (List UInt8)) (seq : UInt64),
      (∀ c ∈ chunks, c.length ≤ ssl3RtMaxPlainLen) →
      seq.toNat + chunks.length ≤ 2 ^ 64 - 1 →
      ∃ recs : List (List UInt8),
        sealAppChunks cipher keys seq chunks = .ok recs ∧
        recs.length = chunks.length ∧
        ∀ (i : Nat) (hi : i < chunks.length) (hri : i < recs.length),
          TLSCiphertext.open cipher keys (seq + UInt64.ofNat i) recs[i] =
            .ok chunks[i] ContentType.application_data.toUInt8
  | [], seq, _, _ => ⟨[], rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | c :: cs, seq, hbounds, hseq => by
    have hcLe : c.length ≤ ssl3RtMaxPlainLen := hbounds c (List.mem_cons_self ..)
    have hseqNe : seq ≠ UInt64.ofNat (2 ^ 64 - 1) := by
      intro heq
      have h1 : seq.toNat = 2 ^ 64 - 1 := by rw [heq]; decide
      simp only [List.length_cons] at hseq; omega
    let inner : TLSInnerPlaintext := { content := c, type := .application_data, zeros := 0 }
    have hinnerLe : inner.encode.length ≤ tls13MaxInnerPlainLen := by
      dsimp only [inner, TLSInnerPlaintext.encode, ssl3RtMaxPlainLen,
        tls13MaxInnerPlainLen] at hcLe ⊢
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    have hseal1 : rfc8446AppDataRecord cipher keys seq c 0 =
        .ok (TLSCiphertext.sealRaw cipher keys seq inner) := by
      dsimp only [rfc8446AppDataRecord, TLSCiphertext.seal]
      have hsb : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := beq_false_of_ne hseqNe
      rw [ite_eq_right (by rw [hsb]; decide),
        ite_eq_right (by change ¬ inner.encode.length > tls13MaxInnerPlainLen; omega)]
    have hseq1 : (seq + 1).toNat = seq.toNat + 1 := by
      have hlt : seq.toBitVec.toNat + 1 < 2 ^ 64 := by
        change seq.toNat + 1 < 2 ^ 64
        simp only [List.length_cons] at hseq; omega
      change (seq.toBitVec + 1#64).toNat = seq.toBitVec.toNat + 1
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]
    have hcsLen : (seq + 1).toNat + cs.length ≤ 2 ^ 64 - 1 := by
      rw [hseq1]; simp only [List.length_cons] at hseq; omega
    obtain ⟨rest, hrestOk, hrestLen, hrestOpen⟩ :=
      sealAppChunks_roundtrip_aux cipher keys cs (seq + 1)
        (fun x hx => hbounds x (List.mem_cons_of_mem c hx)) hcsLen
    refine ⟨TLSCiphertext.sealRaw cipher keys seq inner :: rest, ?_, by simp [hrestLen], ?_⟩
    · dsimp only [sealAppChunks]; rw [hseal1, hrestOk]
    · intro i hi hri
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hz : seq + UInt64.ofNat 0 = seq := by
          apply UInt64.eq_of_toBitVec_eq; simp
        rw [hz]
        exact TLSCiphertext.open_seal_roundtrip cipher keys seq hseqNe inner
          (by intro h; cases h) (by rintro (h | h) <;> cases h) hinnerLe
          (TLSCiphertext.sealRaw cipher keys seq inner) hseal1
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hadd : seq + UInt64.ofNat (j + 1) = (seq + 1) + UInt64.ofNat j := by
          apply UInt64.eq_of_toBitVec_eq
          change seq.toBitVec + BitVec.ofNat 64 (j + 1) =
            seq.toBitVec + 1#64 + BitVec.ofNat 64 j
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        rw [hadd]
        exact hrestOpen j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hri; omega)

/-- **End-to-End `SSL_write` Chunking & RFC 8446 Record Soundness:** For any cipher suite, traffic
keys, `maxFrag`, and plaintext `pt` without sequence wrap, `chunkPlaintext maxFrag pt` seals
cleanly via `rfc8446AppDataRecord` into `TLSCiphertext` records whose individual
`TLSCiphertext.open` decryptions recover every chunk identically (and their concatenation recovers
`pt` byte-for-byte). -/
public theorem write_chunks_seal_and_open_roundtrip (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) (maxFrag : Nat) (pt : List UInt8)
    (hseq : seq.toNat + (chunkPlaintext maxFrag pt).length ≤ 2 ^ 64 - 1) :
    let chunks := chunkPlaintext maxFrag pt
    ∃ recs : List (List UInt8),
      sealAppChunks cipher keys seq chunks = .ok recs ∧
      recs.length = chunks.length ∧
      chunks.flatten = pt ∧
      ∀ (i : Nat) (hi : i < chunks.length) (hri : i < recs.length),
        TLSCiphertext.open cipher keys (seq + UInt64.ofNat i) recs[i] =
          .ok chunks[i] ContentType.application_data.toUInt8 := by
  obtain ⟨recs, hok, hlen, hopen⟩ := sealAppChunks_roundtrip_aux cipher keys
    (chunkPlaintext maxFrag pt) seq
    (fun c hc => (chunkPlaintext_bounds maxFrag pt c hc).2.2) hseq
  exact ⟨recs, hok, hlen, chunkPlaintext_flatten maxFrag pt, hopen⟩

/-! ## 4. Two-Stage `SSL_shutdown` (`0` then `1`) RFC 8446 §6.1 Soundness -/

private theorem flushWriteStep_full_eq (s : SslApiState) (grant : Nat)
    (hpos : 0 < s.stagedTx.length) (hgrant : s.stagedTx.length ≤ grant) :
    s.flushWriteStep grant false =
      .flushed { s with
        stagedTx := []
        wbio := { s.wbio with tx := s.wbio.tx ++ s.stagedTx, retryFlags := .clear } } := by
  dsimp only [SslApiState.flushWriteStep, BioStream.writeStep]
  have hemp : s.stagedTx.isEmpty = false := list_isEmpty_of_pos hpos
  have hmin : min grant s.stagedTx.length = s.stagedTx.length := Nat.min_eq_right hgrant
  have hminNe : (s.stagedTx.length == 0) = false := beq_false_of_ne (by omega)
  have hdrop : s.stagedTx.drop s.stagedTx.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
  have htake : s.stagedTx.take s.stagedTx.length = s.stagedTx :=
    List.take_of_length_le (Nat.le_refl _)
  rw [ite_eq_right (by rw [hemp]; decide), ite_eq_right (by decide), hmin,
    ite_eq_right (by rw [hminNe]; decide)]
  dsimp only
  rw [hdrop, htake, ite_eq_left (by decide)]

private theorem flushWriteStep_zero_eq (s : SslApiState) (hpos : 0 < s.stagedTx.length) :
    s.flushWriteStep 0 false =
      .wantWrite { s with
        wbio := { s.wbio with retryFlags := .wantWrite }
        rwstate := .wantWrite } := by
  dsimp only [SslApiState.flushWriteStep, BioStream.writeStep]
  have hemp : s.stagedTx.isEmpty = false := list_isEmpty_of_pos hpos
  rw [ite_eq_right (by rw [hemp]; decide), ite_eq_right (by decide), Nat.zero_min,
    ite_eq_left (by decide)]

/-- **Stage 1 `SSL_shutdown` (`0` return):** On an active connection with `writeShutdown = none`,
`readShutdown = none`, and sufficient `wbio` grant, Stage 1 emits exact `closeNotifyRec` onto
`wbio.tx`, marks `writeShutdown = closeNotify`, and returns `0`. -/
public theorem shutdown_stage1_returns_0_emits_close_notify (s : SslApiState)
    (cnRec : List UInt8) (grant : Nat)
    (hrole : s.role ≠ .unset) (hinit : s.inInit = false) (hquiet : s.quietShutdown = false)
    (hdead : s.dead = false) (hw : s.writeShutdown = .none) (hr : s.readShutdown = .none)
    (hq : s.closeNotifyQueued = false) (hcnNe : cnRec ≠ [])
    (hgrant : (s.stagedTx ++ cnRec).length ≤ grant) :
    let res := s.shutdownStep cnRec grant .wantRead false
    res.ret = 0 ∧
    res.next.writeShutdown = .closeNotify ∧
    res.next.readShutdown = .none ∧
    res.next.stagedTx = [] ∧
    res.next.wbio.tx = s.virtualTx ++ cnRec ∧
    res.next.getShutdownMask = 1 := by
  have hroleB : (s.role == .unset) = false := beq_false_of_ne hrole
  have hpos : 0 < (s.stagedTx ++ cnRec).length := by
    cases cnRec with
    | nil => exact absurd rfl hcnNe
    | cons _ _ => simp only [List.length_append, List.length_cons]; omega
  dsimp only [SslApiState.shutdownStep, SslApiState.shutdownStage1]
  rw [ite_eq_right (by rw [hroleB]; decide), ite_eq_right (by rw [hinit]; decide),
    ite_eq_right (by rw [hquiet]; decide), ite_eq_left (by rw [hw]; decide),
    ite_eq_right (by rw [hw, hdead]; decide), ite_eq_right (by rw [hq]; decide)]
  rw [flushWriteStep_full_eq _ grant hpos hgrant]
  dsimp only [SslApiState.virtualTx, SslApiState.getShutdownMask]
  rw [hr]
  refine ⟨rfl, rfl, rfl, rfl, by simp [List.append_assoc], by simp⟩

/-- **Stage 1 `WANT_WRITE` Idempotence:** If Stage 1 hits `WANT_WRITE` (`grant = 0`), retrying
Stage 1 once `wbio` accepts the bytes NEVER queues a duplicate `close_notify` record: exact
`wbio.tx = s.virtualTx ++ cnRec` (single copy!). -/
public theorem shutdown_stage1_wantWrite_idempotent (s : SslApiState) (cnRec : List UInt8)
    (grant2 : Nat)
    (hrole : s.role ≠ .unset) (hinit : s.inInit = false) (hquiet : s.quietShutdown = false)
    (hdead : s.dead = false) (herr : s.errCode = 0)
    (hw : s.writeShutdown = .none) (hr : s.readShutdown = .none)
    (hq : s.closeNotifyQueued = false) (hcnNe : cnRec ≠ [])
    (hgrant2 : (s.stagedTx ++ cnRec).length ≤ grant2) :
    let r1 := s.shutdownStep cnRec 0 .wantRead false
    let r2 := r1.next.shutdownStep cnRec grant2 .wantRead false
    r1.ret = -1 ∧ r1.next.getError r1.ret = .wantWrite ∧
    r1.next.closeNotifyQueued = true ∧ r1.next.virtualTx = s.virtualTx ++ cnRec ∧
    r2.ret = 0 ∧ r2.next.writeShutdown = .closeNotify ∧
    r2.next.wbio.tx = s.virtualTx ++ cnRec ∧ r2.next.stagedTx = [] := by
  have hroleB : (s.role == .unset) = false := beq_false_of_ne hrole
  have hpos : 0 < (s.stagedTx ++ cnRec).length := by
    cases cnRec with
    | nil => exact absurd rfl hcnNe
    | cons _ _ => simp only [List.length_append, List.length_cons]; omega
  have hr1 : s.shutdownStep cnRec 0 .wantRead false =
      ⟨-1, { s with
        stagedTx := s.stagedTx ++ cnRec
        closeNotifyQueued := true
        wbio := { s.wbio with retryFlags := .wantWrite }
        rwstate := .wantWrite }⟩ := by
    dsimp only [SslApiState.shutdownStep, SslApiState.shutdownStage1]
    rw [ite_eq_right (by rw [hroleB]; decide), ite_eq_right (by rw [hinit]; decide),
      ite_eq_right (by rw [hquiet]; decide), ite_eq_left (by rw [hw]; decide),
      ite_eq_right (by rw [hw, hdead]; decide), ite_eq_right (by rw [hq]; decide),
      flushWriteStep_zero_eq _ hpos]
  have hr2 : (s.shutdownStep cnRec 0 .wantRead false).next.shutdownStep cnRec grant2 .wantRead
      false =
      ⟨0, { s with
        stagedTx := []
        closeNotifyQueued := true
        writeShutdown := .closeNotify
        wbio := { s.wbio with tx := s.wbio.tx ++ (s.stagedTx ++ cnRec), retryFlags := .clear }
        rwstate := .none }⟩ := by
    rw [hr1]
    dsimp only [SslApiState.shutdownStep, SslApiState.shutdownStage1]
    rw [ite_eq_right (by rw [hroleB]; decide), ite_eq_right (by rw [hinit]; decide),
      ite_eq_right (by rw [hquiet]; decide), ite_eq_left (by rw [hw]; decide),
      ite_eq_right (by rw [hw, hdead]; decide), ite_eq_left rfl,
      flushWriteStep_full_eq _ grant2 hpos hgrant2]
    dsimp only; rw [hr]; rfl
  dsimp only
  rw [hr2, hr1]
  dsimp only [SslApiState.virtualTx, SslApiState.getError]
  refine ⟨rfl, ?_, rfl, by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc], rfl⟩
  rw [herr, hdead]
  simp [BioRetryFlags.wantWrite]

/-- **Full Two-Stage Bidirectional `SSL_shutdown` (`0` then `1`):** Calling `shutdownStep` in
Stage 1 returns `0` (`SENT_SHUTDOWN = 1`), and calling `shutdownStep` in Stage 2 upon receiving the
peer's `close_notify` (with empty `pendingApp`) returns `1` with both halves cleanly closed
(`SENT_SHUTDOWN | RECEIVED_SHUTDOWN = 3`). -/
public theorem shutdown_two_stage_bidirectional (s : SslApiState) (cnRec : List UInt8)
    (grant : Nat)
    (hrole : s.role ≠ .unset) (hinit : s.inInit = false) (hquiet : s.quietShutdown = false)
    (hdead : s.dead = false) (hw : s.writeShutdown = .none) (hr : s.readShutdown = .none)
    (hq : s.closeNotifyQueued = false) (happ : s.pendingApp = [])
    (hcnNe : cnRec ≠ []) (hgrant : (s.stagedTx ++ cnRec).length ≤ grant) :
    let r1 := s.shutdownStep cnRec grant .wantRead false
    let r2 := r1.next.shutdownStep cnRec grant .receivedCloseNotify false
    r1.ret = 0 ∧ r1.next.getShutdownMask = 1 ∧
    r2.ret = 1 ∧ r2.next.getShutdownMask = 3 ∧
    r2.next.writeShutdown = .closeNotify ∧ r2.next.readShutdown = .closeNotify ∧
    r2.next.wbio.tx = s.virtualTx ++ cnRec := by
  have hroleB : (s.role == .unset) = false := beq_false_of_ne hrole
  have hpos : 0 < (s.stagedTx ++ cnRec).length := by
    cases cnRec with
    | nil => exact absurd rfl hcnNe
    | cons _ _ => simp only [List.length_append, List.length_cons]; omega
  have hr1 : s.shutdownStep cnRec grant .wantRead false =
      ⟨0, { s with
        stagedTx := []
        closeNotifyQueued := true
        writeShutdown := .closeNotify
        wbio := { s.wbio with tx := s.wbio.tx ++ (s.stagedTx ++ cnRec), retryFlags := .clear }
        rwstate := .none }⟩ := by
    dsimp only [SslApiState.shutdownStep, SslApiState.shutdownStage1]
    rw [ite_eq_right (by rw [hroleB]; decide), ite_eq_right (by rw [hinit]; decide),
      ite_eq_right (by rw [hquiet]; decide), ite_eq_left (by rw [hw]; decide),
      ite_eq_right (by rw [hw, hdead]; decide), ite_eq_right (by rw [hq]; decide),
      flushWriteStep_full_eq _ grant hpos hgrant]
    dsimp only; rw [hr]; rfl
  have hr2 : (s.shutdownStep cnRec grant .wantRead false).next.shutdownStep cnRec grant
      .receivedCloseNotify false =
      ⟨1, { s with
        stagedTx := []
        closeNotifyQueued := true
        writeShutdown := .closeNotify
        readShutdown := .closeNotify
        wbio := { s.wbio with tx := s.wbio.tx ++ (s.stagedTx ++ cnRec), retryFlags := .clear }
        rwstate := .zeroReturn }⟩ := by
    rw [hr1]
    dsimp only [SslApiState.shutdownStep, SslApiState.shutdownStage2]
    rw [ite_eq_right (by rw [hroleB]; decide), ite_eq_right (by rw [hinit]; decide),
      ite_eq_right (by rw [hquiet]; decide), ite_eq_right (by decide),
      ite_eq_right (by rw [hr]; decide), ite_eq_right (by rw [happ]; decide)]
  dsimp only
  rw [hr2, hr1]
  dsimp only [SslApiState.getShutdownMask, SslApiState.virtualTx]
  rw [hr]
  exact ⟨rfl, by simp, rfl, by simp, rfl, rfl, by simp [List.append_assoc]⟩

/-- **RFC 8446 §6.1 `close_notify` Wire Roundtrip:** The exact `rfc8446CloseNotifyRecord` emitted
by Stage 1 of `SSL_shutdown` is non-empty (24 bytes) and opens on the peer via `TLSCiphertext.open`
to exact `RfcAlert.closeNotify.encode = [1, 0]` (`Alert(warning, close_notify)`). -/
public theorem shutdown_close_notify_rfc8446_roundtrip (cipher : CipherSuite) (keys : TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1)) :
    ∃ cnRec : List UInt8,
      rfc8446CloseNotifyRecord cipher keys seq = .ok cnRec ∧
      cnRec.length = 24 ∧ cnRec ≠ [] ∧
      TLSCiphertext.open cipher keys seq cnRec =
        .ok RfcAlert.closeNotify.encode ContentType.alert.toUInt8 := by
  let inner : TLSInnerPlaintext :=
    { content := RfcAlert.closeNotify.encode, type := .alert, zeros := 0 }
  have hinnerLen : inner.encode.length = 3 := rfl
  have hseal : rfc8446CloseNotifyRecord cipher keys seq =
      .ok (TLSCiphertext.sealRaw cipher keys seq inner) := by
    dsimp only [rfc8446CloseNotifyRecord, TLSCiphertext.seal]
    have hsb : (seq == UInt64.ofNat (2 ^ 64 - 1)) = false := beq_false_of_ne hseq
    rw [ite_eq_right (by rw [hsb]; decide), ite_eq_right (by rw [hinnerLen]; decide)]
  have hlen : (TLSCiphertext.sealRaw cipher keys seq inner).length = 24 := by
    dsimp only [TLSCiphertext.sealRaw, Spec.Rfc8446.tls13RecordAad]
    rw [List.length_append, Crypto.Tls13.tls13AeadSeal_length, hinnerLen]; rfl
  have hne : TLSCiphertext.sealRaw cipher keys seq inner ≠ [] := by
    intro h; rw [h] at hlen; cases hlen
  have hopen := TLSCiphertext.open_seal_roundtrip cipher keys seq hseq inner
    (by decide) (by intro _; decide) (by rw [hinnerLen]; decide)
    (TLSCiphertext.sealRaw cipher keys seq inner) hseal
  exact ⟨_, hseal, hlen, hne, hopen⟩

/-- Deterministic `SSL_get_error` classification soundness across all 6 core outcomes (`NONE`,
`SSL`, `ZERO_RETURN`, `WANT_READ`, `WANT_WRITE`, `SYSCALL`). -/
public theorem getError_classification_sound (s : SslApiState) :
    (∀ rc : Int32, 0 < rc → s.getError rc = .none) ∧
    (∀ rc : Int32, ¬ (0 < rc) → (s.errCode ≠ 0 ∨ s.dead = true) → s.getError rc = .ssl) ∧
    (s.errCode = 0 → s.dead = false → s.rwstate = .zeroReturn → s.getError 0 = .zeroReturn) ∧
    (s.errCode = 0 → s.dead = false → s.rwstate ≠ .zeroReturn → s.getError 0 = .syscall) ∧
    (s.errCode = 0 → s.dead = false → s.rwstate = .wantRead →
      s.rbio.retryFlags = .wantRead → s.getError (-1) = .wantRead) ∧
    (s.errCode = 0 → s.dead = false → s.rwstate = .wantWrite →
      s.wbio.retryFlags = .wantWrite → s.getError (-1) = .wantWrite) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc hpos; simp [SslApiState.getError, hpos]
  · intro rc hle herr
    dsimp only [SslApiState.getError]
    rw [ite_eq_right hle]
    have hb : (s.errCode != 0 || s.dead) = true := by
      rcases herr with h | h
      · simp [bne_iff_ne, h]
      · simp [h]
    simp [hb]
  · intro h0 hd hrw
    simp [SslApiState.getError, h0, hd, hrw]
  · intro h0 hd hrw
    have hne : (s.rwstate == .zeroReturn) = false := beq_false_of_ne hrw
    simp [SslApiState.getError, h0, hd, hne]
  · intro h0 hd hrw hfl
    simp [SslApiState.getError, h0, hd, hrw, hfl, BioRetryFlags.wantRead]
  · intro h0 hd hrw hfl
    simp [SslApiState.getError, h0, hd, hrw, hfl, BioRetryFlags.wantWrite]

/-! ## 5. Mandatory Fail-Closed CSPRNG Safety (Retiring `BSSL-DEV-011`) -/

private theorem foldl_or_zero_iff (bs : List UInt8) :
    ∀ acc : UInt8, (bs.foldl (fun a b => a ||| b) acc = 0) ↔ (acc = 0 ∧ ∀ b ∈ bs, b = 0) := by
  induction bs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hor, hxs⟩
      have hbv : acc.toBitVec ||| x.toBitVec = 0#8 := congrArg UInt8.toBitVec hor
      have ha : acc = 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
        have h := congrArg (fun v => v.getLsbD i) hbv
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        simpa using h.1)
      have hx : x = 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by
        have h := congrArg (fun v => v.getLsbD i) hbv
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        simpa using h.2)
      exact ⟨ha, hx, hxs⟩
    · rintro ⟨rfl, rfl, hxs⟩; exact ⟨rfl, hxs⟩

/-- `isAllZeroBytes bs = true` holds iff every single byte in `bs` is `0`. -/
public theorem isAllZeroBytes_iff_all_zero (bs : List UInt8) :
    isAllZeroBytes bs = true ↔ ∀ b ∈ bs, b = 0 := by
  dsimp only [isAllZeroBytes]
  rw [beq_iff_eq, foldl_or_zero_iff]
  simp

/-- **CSPRNG Fail-Closed Safety:** `csprngDrawOk` strictly rejects:
1. Missing / null callback (`hasFn = false`),
2. Non-`1` return code (`rc ≠ 1`),
3. Zero requested length (`reqLen = 0`),
4. All-zero entropy (`List.replicate n 0`);
and whenever `csprngDrawOk` accepts, `out` has exact length `reqLen > 0` and contains at least one
non-zero byte. -/
public theorem csprngDrawOk_fail_closed :
    (∀ rc reqLen out, csprngDrawOk false rc reqLen out = false) ∧
    (∀ hasFn rc reqLen out, rc ≠ 1 → csprngDrawOk hasFn rc reqLen out = false) ∧
    (∀ hasFn rc out, csprngDrawOk hasFn rc 0 out = false) ∧
    (∀ hasFn rc reqLen n, csprngDrawOk hasFn rc reqLen (List.replicate n 0) = false) ∧
    (∀ hasFn rc reqLen out, csprngDrawOk hasFn rc reqLen out = true →
      hasFn = true ∧ rc = 1 ∧ 0 < reqLen ∧ out.length = reqLen ∧ ∃ b ∈ out, b ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rc reqLen out; rfl
  · intro hasFn rc reqLen out hne
    simp [csprngDrawOk, beq_false_of_ne hne]
  · intro hasFn rc out; simp [csprngDrawOk]
  · intro hasFn rc reqLen n
    have hz : isAllZeroBytes (List.replicate n 0) = true :=
      (isAllZeroBytes_iff_all_zero _).mpr (fun b hb => List.eq_of_mem_replicate hb)
    simp [csprngDrawOk, hz]
  · intro hasFn rc reqLen out hok
    simp only [csprngDrawOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨⟨⟨hfn, hrc⟩, hlenNe⟩, houtL⟩, hnz⟩
    refine ⟨hfn, hrc, Nat.pos_of_ne_zero hlenNe, houtL, ?_⟩
    exact Classical.byContradiction fun hno => by
      have hall : ∀ b ∈ out, b = 0 := fun b hb =>
        Classical.byContradiction fun hbne => hno ⟨b, hb, hbne⟩
      have htrue : isAllZeroBytes out = true := (isAllZeroBytes_iff_all_zero out).mpr hall
      rw [htrue] at hnz; cases hnz

/-- **RFC 8446 §4.1.3 Server Random Safety:** `csprngServerRandomOk` strictly rejects
`kHelloRetryRequest` and guarantees that any accepted `server_random` is 32 bytes long, non-zero,
from a registered callback returning `1`, and distinct from the HRR magic sentinel. -/
public theorem csprngServerRandomOk_safe :
    (∀ hasFn rc, csprngServerRandomOk hasFn rc kHelloRetryRequest = false) ∧
    (∀ hasFn rc out, csprngServerRandomOk hasFn rc out = true →
      hasFn = true ∧ rc = 1 ∧ out.length = 32 ∧
      (∃ b ∈ out, b ≠ 0) ∧ out ≠ kHelloRetryRequest) := by
  refine ⟨fun hasFn rc => by simp [csprngServerRandomOk], fun hasFn rc out hok => ?_⟩
  simp only [csprngServerRandomOk, Bool.and_eq_true, bne_iff_ne] at hok
  have ⟨hfn, hrc, _, hl, hnz⟩ := csprngDrawOk_fail_closed.2.2.2.2 hasFn rc 32 out hok.1
  exact ⟨hfn, hrc, hl, hnz, hok.2⟩

/-! ## 6. Concrete Non-Vacuous Protocol Witnesses -/

/-- Non-vacuous kernel-checked concrete witnesses for `Ref.BioSsl` (`by decide`). -/
public theorem bioSsl_ref_concrete_witness :
    -- 1. Partial writes + 0-byte WANT_WRITE pauses conserve virtualTx
    let sW : SslApiState :=
      { stagedTx := [1, 2, 3, 4, 5], wbio := { rx := [], tx := [0] } }
    (sW.flushWriteSteps [0, 2, 0, 2, 1]).wbio.tx = [0, 1, 2, 3, 4, 5] ∧
    (sW.flushWriteSteps [0, 2, 0, 2, 1]).stagedTx = [] ∧
    -- 2. SSL_peek does not consume; SSL_read across [2, 1, 5] recovers all bytes
    let sR : SslApiState := { pendingApp := [0x41, 0x42, 0x43, 0x44] }
    (sR.peekBuffered 2).1 = [0x41, 0x42] ∧
    (sR.peekBuffered 2).2.pendingApp = [0x41, 0x42, 0x43, 0x44] ∧
    (sR.readBufferedChunks [2, 1, 5]).1 = [0x41, 0x42, 0x43, 0x44] ∧
    -- 3. CSPRNG rejects null, all-zero, and HRR sentinel; accepts non-zero 32B draw
    csprngDrawOk false 1 32 (List.replicate 32 1) = false ∧
    csprngDrawOk true 1 32 (List.replicate 32 0) = false ∧
    csprngServerRandomOk true 1 kHelloRetryRequest = false ∧
    csprngServerRandomOk true 1 (List.replicate 32 0x5a) = true := by
  decide

#assert_std3 flushWriteStep_conserves_virtualTx
#assert_std3 flushWriteSteps_conserves_virtualTx
#assert_std3 flushWriteSteps_drained_exact
#assert_std3 fillReadStep_conserves_virtualRx
#assert_std3 fillReadSteps_conserves_virtualRx
#assert_std3 fillReadSteps_preserves_transport_splitStream
#assert_std3 peekBuffered_preserves_pendingApp
#assert_std3 readBuffered_exact_consumption
#assert_std3 peek_then_read_agreement
#assert_std3 readBufferedChunks_conserves_bytes
#assert_std3 effectiveMaxFrag_bounds
#assert_std3 chunkPlaintext_flatten
#assert_std3 chunkPlaintext_bounds
#assert_std3 writePlan_prefix_or_full
#assert_std3 write_chunks_seal_and_open_roundtrip
#assert_std3 shutdown_stage1_returns_0_emits_close_notify
#assert_std3 shutdown_stage1_wantWrite_idempotent
#assert_std3 shutdown_two_stage_bidirectional
#assert_std3 shutdown_close_notify_rfc8446_roundtrip
#assert_std3 getError_classification_sound
#assert_std3 isAllZeroBytes_iff_all_zero
#assert_std3 csprngDrawOk_fail_closed
#assert_std3 csprngServerRandomOk_safe
#assert_std3 bioSsl_ref_concrete_witness

end LeanQbe.T.Examples.BoringSsl.Proofs.Ref.BioSsl
