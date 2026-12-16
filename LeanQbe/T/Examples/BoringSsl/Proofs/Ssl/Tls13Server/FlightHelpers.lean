/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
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
# Shared Chunk 2 Server Flight Helpers (`Proofs.Ssl.Tls13Server.FlightHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. `SSL_SERVER_CTX` & `SSL_HANDSHAKE` Split / Repack -/

public theorem flt_ctx_split_hs (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) :
    Eq (ctx.At ctxPtr) =
      (Eq (ctx.hs.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) := by
  change bytes ctxPtr ctx.toBytes = _
  rw [bytes_split_n ctxPtr ctx.toBytes 2752 (by simp [SSL_SERVER_CTX.toBytes_length])
    (by simp [SSL_SERVER_CTX.toBytes_length])]
  have hhs : ctx.toBytes.take 2752 = ctx.hs.toBytes := by simpa using SSL_SERVER_CTX.slice_hs ctx
  rw [hhs]; rfl

public theorem flt_ctx_repack_hs (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (hs' : SSL_HANDSHAKE) :
    (Eq (hs'.At ctxPtr) ⋆ Eq ((ctx.toBytes.drop 2752).At (ctxPtr + 2752#64))) =
      Eq ((ctx.set_hs hs').At ctxPtr) := by
  rw [flt_ctx_split_hs ctxPtr (ctx.set_hs hs')]
  have h1 : (ctx.set_hs hs').hs = hs' := rfl
  have h2 : (ctx.set_hs hs').toBytes.drop 2752 = ctx.toBytes.drop 2752 := by
    rw [← SSL_SERVER_CTX.set_hs_toBytes]; simp [SSL_HANDSHAKE.toBytes_length]
  rw [h1, h2]

public theorem hs_split_transcript (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (hs.transcript.At (hsPtr + 48#64)) ⋆
      Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
      Eq ((hs.toBytes.take 48).At hsPtr) ⋆ R) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 48 248 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_transcript hs,
    show hsPtr + 48#64 + 248#64 = hsPtr + 296#64 by rw [BitVec.add_assoc]; rfl] at hf
  fperm hf

public theorem hs_repack_transcript (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (tr' : SSL_TRANSCRIPT) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (tr'.At (hsPtr + 48#64)) ⋆
      Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
      Eq ((hs.toBytes.take 48).At hsPtr) ⋆ R) m) :
    (Eq ((hs.set_transcript tr').At hsPtr) ⋆ R) m :=
  sep_slice_repack hsPtr hs.toBytes tr'.toBytes (hs.set_transcript tr').toBytes
    2752 48 248 R m (SSL_HANDSHAKE.toBytes_length hs) (SSL_TRANSCRIPT.toBytes_length tr')
    (by decide) (by decide) (by rw [← SSL_HANDSHAKE.set_transcript_toBytes])
    (by
      rw [show hsPtr + 48#64 + 248#64 = hsPtr + 296#64 by rw [BitVec.add_assoc]; rfl]
      fperm hm)

public theorem hs_split_write_aead (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (hs.write_aead.At (hsPtr + 904#64)) ⋆
      Eq ((hs.toBytes.drop 1512).At (hsPtr + 1512#64)) ⋆
      Eq ((hs.toBytes.take 904).At hsPtr) ⋆ R) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 904 608 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_write_aead hs,
    show hsPtr + 904#64 + 608#64 = hsPtr + 1512#64 by rw [BitVec.add_assoc]; rfl] at hf
  fperm hf

public theorem hs_repack_write_aead (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (wa' : SSL_AEAD_CTX) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (wa'.At (hsPtr + 904#64)) ⋆
      Eq ((hs.toBytes.drop 1512).At (hsPtr + 1512#64)) ⋆
      Eq ((hs.toBytes.take 904).At hsPtr) ⋆ R) m) :
    (Eq ((hs.set_write_aead wa').At hsPtr) ⋆ R) m :=
  sep_slice_repack hsPtr hs.toBytes wa'.toBytes (hs.set_write_aead wa').toBytes
    2752 904 608 R m (SSL_HANDSHAKE.toBytes_length hs) (SSL_AEAD_CTX.toBytes_length wa')
    (by decide) (by decide) (by rw [← SSL_HANDSHAKE.set_write_aead_toBytes])
    (by
      rw [show hsPtr + 904#64 + 608#64 = hsPtr + 1512#64 by rw [BitVec.add_assoc]; rfl]
      fperm hm)

public theorem hs_split_evd (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + 1992#64) 48 ⋆
      Eq ((hs.toBytes.drop 2040).At (hsPtr + 2040#64)) ⋆
      Eq ((hs.toBytes.take 1992).At hsPtr) ⋆ R) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 1992 48 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_expected_verify_data hs,
    show hsPtr + 1992#64 + 48#64 = hsPtr + 2040#64 by rw [BitVec.add_assoc]; rfl] at hf
  have hlen : (c0ArrToBytes (c0ScalarToBytes 1 8) hs.expected_verify_data).length = 48 :=
    c0ArrToByteList_length hs.expected_verify_data
  framecalc using hf

public theorem hs_repack_evd_zero (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((List.replicate 48 (0 : UInt8)).At (hsPtr + 1992#64)) ⋆
      Eq ((hs.toBytes.drop 2040).At (hsPtr + 2040#64)) ⋆
      Eq ((hs.toBytes.take 1992).At hsPtr) ⋆ R) m) :
    (Eq ((hs.set_expected_verify_data (c0ArrZero 48)).At hsPtr) ⋆ R) m :=
  sep_slice_repack hsPtr hs.toBytes (List.replicate 48 0)
    (hs.set_expected_verify_data (c0ArrZero 48)).toBytes 2752 1992 48 R m
    (SSL_HANDSHAKE.toBytes_length hs) List.length_replicate (by decide) (by decide)
    (by rw [← SSL_HANDSHAKE.set_expected_verify_data_toBytes, c0ArrToBytes_c0ArrZero])
    (by
      rw [show hsPtr + 1992#64 + 48#64 = hsPtr + 2040#64 by rw [BitVec.add_assoc]; rfl]
      fperm hm)

public theorem hs_field_bytesReadable {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {off n : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = bs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    BytesReadable ro m (hsPtr + BitVec.ofNat 64 off) bs := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm
  rw [hslice] at hf
  exact Or.inl ⟨_, hf⟩

public theorem hs_field_bytesReadable_prefix {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {off n k : Nat} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + n ≤ 2752) (hk : k ≤ n) (hslice : (hs.toBytes.drop off).take n = bs)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    BytesReadable ro m (hsPtr + BitVec.ofNat 64 off) (bs.take k) := by
  have h1 : (hs.toBytes.drop off).take k = bs.take k := by
    rw [← hslice, List.take_take, Nat.min_eq_left hk]
  exact hs_field_bytesReadable (off := off) (n := k) (by omega) h1 hm

public theorem ctx_priv_seed_memReadable {ctxPtr : BitVec 64} {ctx : SSL_SERVER_CTX}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (ctx.At ctxPtr) ⋆ R) m) :
    MemBytesReadable m (ctxPtr + 2768#64) (c0ArrToByteList ctx.cred.priv_seed) := by
  have h1 := sep_slice_focus ctxPtr ctx.toBytes 2880 2752 80 R m
    (SSL_SERVER_CTX.toBytes_length ctx) (by decide) (by decide) hm
  rw [SSL_SERVER_CTX.slice_cred ctx] at h1
  have h2 := sep_slice_focus (ctxPtr + 2752#64) ctx.cred.toBytes 80 16 32 _ m
    (BSSL_SERVER_CRED.toBytes_length ctx.cred) (by decide) (by decide) h1
  rw [BSSL_SERVER_CRED.slice_priv_seed ctx.cred,
    show ctxPtr + 2752#64 + 16#64 = ctxPtr + 2768#64 by rw [BitVec.add_assoc]; rfl] at h2
  exact ⟨_, h2⟩

/-! ## 2. `TranscriptStructMem` ↔ `SSL_TRANSCRIPT` & `SrvTrWf` Bridges -/

private theorem array_i32_to_region (p : BitVec 64) (ws : List (BitVec 32))
    (hmax : 4 * ws.length ≤ 2 ^ 64) :
    ∀ m, array (t := i32) p ws m → region p (4 * ws.length) m := by
  induction ws generalizing p with
  | nil =>
    intro m hm
    rw [List.length_nil, Nat.mul_zero, region_zero]
    exact hm
  | cons w tl ih =>
    intro m hm
    simp only [List.length_cons] at hmax
    simp only [array, List.length_cons, Nat.mul_succ, Nat.add_comm (4 * tl.length) 4] at hm ⊢
    rw [region_split (by omega)]
    have hcell : ∀ m1, cell (t := i32) p w m1 → region p 4 m1 := fun m1 h1 => by
      rw [FC.cell_i32_eq_bytes] at h1
      exact ⟨Int.toBytes 4 w.toInt, Int.toBytes_length 4 _, h1.symm⟩
    exact sep_mono2 hcell (ih (p + 4#64) (by omega)) m hm

private theorem array64_to_region (p : BitVec 64) (ws : List (BitVec 64))
    (hmax : 8 * ws.length ≤ 2 ^ 64) :
    ∀ m, array64 p ws m → region p (8 * ws.length) m := by
  induction ws generalizing p with
  | nil =>
    intro m hm
    rw [List.length_nil, Nat.mul_zero, region_zero]
    exact hm
  | cons w tl ih =>
    intro m hm
    simp only [List.length_cons] at hmax
    simp only [array64, List.length_cons, Nat.mul_succ, Nat.add_comm (8 * tl.length) 8] at hm ⊢
    rw [region_split (by omega)]
    have hcell : ∀ m1, cell64 p w m1 → region p 8 m1 := fun m1 h1 =>
      ⟨Int.toBytes 8 w.toInt, Int.toBytes_length 8 _, h1.symm⟩
    exact sep_mono2 hcell (ih (p + 8#64) (by omega)) m hm

private theorem hashCtxMem_to_region (h : Tls13Hash) (acc : List UInt8) (p : BitVec 64) :
    ∀ m, HashCtxMem h acc p m → region p 208 m := by
  cases h with
  | sha256 =>
    intro m hm
    dsimp only [HashCtxMem, Sha256CtxMem] at hm
    have h32 : ∀ (q : BitVec 64) (v : BitVec 32) m1, cell (t := i32) q v m1 → region q 4 m1 :=
      fun q v m1 h1 => by
        rw [FC.cell_i32_eq_bytes] at h1
        exact ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 _, h1.symm⟩
    have hwL : (HmacHkdf.sha256Chain acc).toWords.length = 8 := rfl
    have htL : (HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
      dsimp only [HmacHkdf.sha256Tail]; rw [List.length_drop]; omega
    have hrLt : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have ha : ∀ m1, array (t := i32) p (HmacHkdf.sha256Chain acc).toWords m1 →
        region p 32 m1 := by
      simpa [hwL] using
        array_i32_to_region p (HmacHkdf.sha256Chain acc).toWords (by rw [hwL]; decide)
    have hb : ∀ m1, Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) m1 →
        region (p + 40#64) (acc.length % 64) m1 := fun m1 h1 => ⟨_, htL, h1.symm⟩
    have h1 : (region p 32 ⋆ (region (p + 32#64) 4 ⋆ (region (p + 36#64) 4 ⋆
        (region (p + 40#64) (acc.length % 64) ⋆
        (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
        (region (p + 104#64) 4 ⋆ (region (p + 108#64) 4 ⋆ region (p + 112#64) 96))))))) m := by
      have hm' : (array (t := i32) p (HmacHkdf.sha256Chain acc).toWords ⋆
          (cell (t := i32) (p + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
          (cell (t := i32) (p + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
          (Eq ((HmacHkdf.sha256Tail acc).At (p + 40#64)) ⋆
          (region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64) ⋆
          (cell (t := i32) (p + 104#64) (BitVec.ofNat 32 (acc.length % 64)) ⋆
          (cell (t := i32) (p + 108#64) 32#32 ⋆ region (p + 112#64) 96))))))) m := by fperm hm
      exact sep_mono2 ha (sep_mono2 (h32 _ _) (sep_mono2 (h32 _ _)
        (sep_mono2 hb (sep_mono2 (fun _ h => h) (sep_mono2 (h32 _ _)
          (sep_mono2 (h32 _ _) (fun _ h => h))))))) m hm'
    have h64 : (region (p + 40#64) (acc.length % 64) ⋆
        region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64)) =
        region (p + 40#64) 64 := by
      rw [← region_split (by omega), Nat.add_sub_of_le (by omega)]
    have hall : region p 208 =
        (region p 32 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ region (p + 40#64) 64 ⋆
         region (p + 104#64) 4 ⋆ region (p + 108#64) 4 ⋆ region (p + 112#64) 96) := by
      have hsum : ([32, 4, 4, 64, 4, 4, 96] : List Nat).sum = 208 := rfl
      rw [← hsum, ← regionList_eq p _ (by decide)]
      dsimp only [regionList]; simp only [sep_emp, BitVec.add_assoc, sep_assoc]; rfl
    rw [hall, ← h64]; fperm h1
  | sha384 =>
    intro m hm
    dsimp only [HashCtxMem, Sha384CtxMem] at hm
    generalize hch : sha384Chain acc = st at hm
    have hwL : st.toList.length = 8 := by cases st; rfl
    have htL : (sha384Tail acc).length = acc.length % 128 := by
      dsimp only [sha384Tail]; rw [List.length_drop]; omega
    have hrLt : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
    have ha : ∀ m1, array64 p st.toList m1 → region p 64 m1 := fun m1 h1 => by
      have hreg := array64_to_region p st.toList (by rw [hwL]; decide) m1 h1
      rwa [hwL] at hreg
    let metaW := packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64)
    let lowW := BitVec.ofNat 64 acc.length
    have hb : ∀ m1, array64 (p + 64#64) [metaW, lowW] m1 → region (p + 64#64) 16 m1 :=
      fun m1 h1 => array64_to_region (p + 64#64) [metaW, lowW]
        (by simp only [List.length_cons, List.length_nil]; decide) m1 h1
    have hc : ∀ m1, Eq ((sha384Tail acc).At (p + 80#64)) m1 →
        region (p + 80#64) (acc.length % 128) m1 := fun m1 h1 => ⟨_, htL, h1.symm⟩
    have h1 : (region p 64 ⋆ (region (p + 64#64) 16 ⋆ (region (p + 80#64) (acc.length % 128) ⋆
        region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)) (128 - acc.length % 128)))) m := by
      have hm' : (array64 p st.toList ⋆ (array64 (p + 64#64) [metaW, lowW] ⋆
          (Eq ((sha384Tail acc).At (p + 80#64)) ⋆
          region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128))
            (128 - acc.length % 128)))) m := by
        fperm hm
      exact sep_mono2 ha (sep_mono2 hb (sep_mono2 hc (fun _ h => h))) m hm'
    have h128 : (region (p + 80#64) (acc.length % 128) ⋆
        region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128)) (128 - acc.length % 128)) =
        region (p + 80#64) 128 := by
      rw [← region_split (by omega), Nat.add_sub_of_le (by omega)]
    have hall : region p 208 = (region p 64 ⋆ region (p + 64#64) 16 ⋆ region (p + 80#64) 128) := by
      have hsum : ([64, 16, 128] : List Nat).sum = 208 := rfl
      rw [← hsum, ← regionList_eq p _ (by decide)]
      dsimp only [regionList]; simp only [sep_emp, BitVec.add_assoc, sep_assoc]; rfl
    rw [hall, ← h128]; fperm h1

set_option exponentiation.threshold 2048 in
private theorem trHdr_and_hash_to_struct (p mdPtr bufLen bufCap bufPtr : BitVec 64)
    (act err : BitVec 32) (m : Mem 64)
    (hm : (TranscriptHdrMem p mdPtr act err bufLen bufCap bufPtr ⋆ region (p + 40#64) 208) m) :
    ∃ tr : SSL_TRANSCRIPT,
      m = tr.At p ∧ tr.md = mdPtr ∧ tr.active_hash_type = act ∧ tr.error = err ∧
      tr.buffer_len = bufLen ∧ tr.buffer_cap = bufCap ∧ tr.buffer = bufPtr := by
  obtain ⟨m1, m2, hu, hd, hhdr, ⟨hbs, hlen, rfl⟩⟩ := sep_iff.mp hm
  let tr : SSL_TRANSCRIPT :=
    { md := mdPtr, active_hash_type := act, error := err,
      buffer_len := bufLen, buffer_cap := bufCap, buffer := bufPtr,
      hash := { _bytes := BitVec.ofInt 1664 (Int.ofBytes hbs) } }
  refine ⟨tr, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htrAt : Eq (tr.At p) =
      (TranscriptHdrMem p mdPtr act err bufLen bufCap bufPtr ⋆ Eq (hbs.At (p + 40#64))) := by
    have hsp : tr.toBytes =
        Int.toBytes 8 mdPtr.toInt ++ Int.toBytes 4 act.toInt ++ Int.toBytes 4 err.toInt ++
        Int.toBytes 8 bufLen.toInt ++ Int.toBytes 8 bufCap.toInt ++
        Int.toBytes 8 bufPtr.toInt ++ hbs := by
      have hhb : Int.toBytes 208 (BitVec.ofInt 1664 (Int.ofBytes hbs)).toInt = hbs :=
        FC.toBytes_ofInt_ofBytes 1664 208 rfl hlen
      have hlenTr := SSL_TRANSCRIPT.toBytes_length tr
      have hdrop : tr.toBytes.drop 40 = hbs := by
        have hhash : (tr.toBytes.drop 40).take 208 = tr.hash.toBytes :=
          SSL_TRANSCRIPT.slice_hash tr
        rw [List.take_of_length_le (by rw [List.length_drop, hlenTr]; decide)] at hhash
        rw [hhash]
        have hraw : tr.hash.toBytes = Int.toBytes 208 tr.hash._bytes.toInt := by
          have hs := bssl_hash_ctx_u.slice__bytes tr.hash
          rwa [List.take_of_length_le (by rw [bssl_hash_ctx_u.toBytes_length]; decide)] at hs
        rw [hraw]; exact hhb
      have hstep (k n : Nat) (ys : List UInt8) :
          ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
        simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
      have h0 := (List.take_append_drop 8 tr.toBytes).symm
      rw [hstep 8 4, hstep 12 4, hstep 16 8, hstep 24 8, hstep 32 8] at h0
      have hmd := SSL_TRANSCRIPT.slice_md tr
      have hact := SSL_TRANSCRIPT.slice_active_hash_type tr
      have herr := SSL_TRANSCRIPT.slice_error tr
      have hbl := SSL_TRANSCRIPT.slice_buffer_len tr
      have hbc := SSL_TRANSCRIPT.slice_buffer_cap tr
      have hbp := SSL_TRANSCRIPT.slice_buffer tr
      rw [hmd, hact, herr, hbl, hbc, hbp, hdrop] at h0
      simpa [tr, List.append_assoc] using h0
    have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
    have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
    have hc32 : ∀ (q : BitVec 64) (v : BitVec 32),
        cell (t := i32) q v = Eq ((Int.toBytes 4 v.toInt).At q) := fun q v => by
      rw [FC.cell_i32_eq_bytes]; rfl
    change Eq (tr.toBytes.At p) = _; rw [hsp]
    rw [Mem.At_append_sep _ _ p (by simp [h8, h4, hlen]),
      Mem.At_append_sep _ _ p (by simp [h8, h4]),
      Mem.At_append_sep _ _ p (by simp [h8, h4]),
      Mem.At_append_sep _ _ p (by simp [h8, h4]),
      Mem.At_append_sep _ _ p (by simp [h8, h4]),
      Mem.At_append_sep _ _ p (by simp [h8, h4])]
    simp only [List.length_append, h8, h4, ← hc32]
    dsimp only [TranscriptHdrMem]
    have h64 : ∀ (q : BitVec 64) (v : BitVec 64),
        Eq ((Int.toBytes 8 v.toInt).At q) = cell64 q v := fun _ _ => rfl
    simp only [h64]
  have hmem : Eq (tr.At p) m := by
    rw [htrAt]; exact sep_iff.mpr ⟨m1, hbs.At (p + 40#64), hu, hd, hhdr, rfl⟩
  exact hmem.symm

public theorem transcriptStructMem_to_struct {ro : RoState} {trPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {bufPtr : BitVec 64} {mTr : Mem 64}
    (h : TranscriptStructMem ro trPtr bt cid? bufPtr mTr) :
    ∃ tr : SSL_TRANSCRIPT,
      mTr = tr.At trPtr ∧ tr.buffer = bufPtr ∧
      tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap ∧
      tr.buffer_len = BitVec.ofNat 64 bt.buffer.length ∧
      TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr) := by
  have hOrig := h
  obtain ⟨hcap, hle, hbody⟩ := h
  cases hmd : bt.md? with
  | none =>
    rw [hmd] at hbody; obtain ⟨_, hbody⟩ := hbody
    by_cases herr : bt.err = true
    · simp only [herr, ↓reduceIte] at hbody
      obtain ⟨act, err, _, hmem⟩ := hbody
      obtain ⟨tr, hEq, _, _, _, hbl, hbc, hbp⟩ := trHdr_and_hash_to_struct _ _ _ _ _ _ _ _ hmem
      exact ⟨tr, hEq, hbp, hbc, hbl, hbp ▸ hEq ▸ hOrig⟩
    · simp only [Bool.eq_false_iff.mpr herr, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨tr, hEq, _, _, _, hbl, hbc, hbp⟩ := trHdr_and_hash_to_struct _ _ _ _ _ _ _ _ hbody
      exact ⟨tr, hEq, hbp, hbc, hbl, hbp ▸ hEq ▸ hOrig⟩
  | some hh =>
    rw [hmd] at hbody; obtain ⟨c, mdPtr, _, _, _, _, hbody⟩ := hbody
    by_cases herr : bt.err = true
    · simp only [herr, ↓reduceIte] at hbody
      obtain ⟨err, _, hmem⟩ := hbody
      obtain ⟨tr, hEq, _, _, _, hbl, hbc, hbp⟩ := trHdr_and_hash_to_struct _ _ _ _ _ _ _ _ hmem
      exact ⟨tr, hEq, hbp, hbc, hbl, hbp ▸ hEq ▸ hOrig⟩
    · simp only [Bool.eq_false_iff.mpr herr, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨_, hmem⟩ := hbody
      have hreg : (TranscriptHdrMem trPtr mdPtr (BitVec.ofNat 32 (cipherToId c).toNat) 0#32
          (BitVec.ofNat 64 bt.buffer.length) (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆
          region (trPtr + 40#64) 208) mTr :=
        sep_mono_r (hashCtxMem_to_region hh bt.hashedMsgs (trPtr + 40#64)) hmem
      obtain ⟨tr, hEq, _, _, _, hbl, hbc, hbp⟩ := trHdr_and_hash_to_struct _ _ _ _ _ _ _ _ hreg
      exact ⟨tr, hEq, hbp, hbc, hbl, hbp ▸ hEq ▸ hOrig⟩

public theorem trBufWf_of_struct {ro : RoState} {trPtr : BitVec 64} {bt : BufferedTranscript}
    {cid? : Option Tls13Cipher} {tr : SSL_TRANSCRIPT} {trBuf : List UInt8}
    (hst : TranscriptStructMem ro trPtr bt cid? tr.buffer (tr.At trPtr))
    (hbl : tr.buffer_len = BitVec.ofNat 64 bt.buffer.length)
    (hbc : tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap)
    (hlen : tr.buffer ≠ 0#64 → trBuf.length = bt.bufferCap) :
    TrBufWf tr trBuf := by
  by_cases h0 : tr.buffer = 0#64
  · exact Or.inl h0
  · right
    have hlt := hst.1; have hle := hst.2.1; have htrL := hlen h0
    refine ⟨by rw [hbc, htrL], ?_, by omega⟩
    rw [hbl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem load_tr_u64_of_eq {tr1 tr2 : SSL_TRANSCRIPT} {p : BitVec 64}
    (hEq : tr1.At p = tr2.At p) {off : Nat} (hfit : off + 8 ≤ 248) {v1 v2 : BitVec 64}
    (h1 : (tr1.toBytes.drop off).take 8 = Int.toBytes 8 v1.toInt)
    (h2 : (tr2.toBytes.drop off).take 8 = Int.toBytes 8 v2.toInt) : v1 = v2 := by
  have hl1 := loadVal_bits_mem_off RoState.empty p tr1.toBytes 248 off 64 v1 emp (tr1.At p)
    (SSL_TRANSCRIPT.toBytes_length tr1) hfit (by decide) h1 (by rw [sep_emp])
  have hl2 := loadVal_bits_mem_off RoState.empty p tr2.toBytes 248 off 64 v2 emp (tr2.At p)
    (SSL_TRANSCRIPT.toBytes_length tr2) hfit (by decide) h2 (by rw [sep_emp])
  rw [hEq] at hl1; rw [hl1] at hl2; exact Option.some.inj hl2

public theorem hs_transcript_fields_of_srvTrWf {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8}
    (hTr : SrvTrWf ro hsPtr hs bt cid? trBuf) :
    hs.transcript.buffer_cap = BitVec.ofNat 64 bt.bufferCap ∧
    hs.transcript.buffer_len = BitVec.ofNat 64 bt.buffer.length := by
  obtain ⟨tr, hEq, _, hbc, hbl, _⟩ := transcriptStructMem_to_struct hTr.1
  have h1 : hs.transcript.buffer_cap = tr.buffer_cap :=
    load_tr_u64_of_eq hEq (off := 24) (by decide)
      (SSL_TRANSCRIPT.slice_buffer_cap hs.transcript) (SSL_TRANSCRIPT.slice_buffer_cap tr)
  have h2 : hs.transcript.buffer_len = tr.buffer_len :=
    load_tr_u64_of_eq hEq (off := 16) (by decide)
      (SSL_TRANSCRIPT.slice_buffer_len hs.transcript) (SSL_TRANSCRIPT.slice_buffer_len tr)
  exact ⟨h1.trans hbc, h2.trans hbl⟩

public theorem trBuf_len_eq_cap {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8}
    (hTr : SrvTrWf ro hsPtr hs bt cid? trBuf) (hnn : hs.transcript.buffer ≠ 0#64) :
    trBuf.length = bt.bufferCap := by
  have ⟨hbc, _⟩ := hs_transcript_fields_of_srvTrWf hTr
  rcases hTr.2.1 with h0 | ⟨hcap, _, hlt⟩
  · exact absurd h0 hnn
  · rw [hbc] at hcap
    have hlt2 := hTr.1.1
    have hnat := congrArg BitVec.toNat hcap
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt] at hnat
    exact hnat.symm

public theorem trBufMem_to_transcriptBufMem {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8}
    (hTr : SrvTrWf ro hsPtr hs bt cid? trBuf) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (TrBufMem hs.transcript trBuf ⋆ F) m) :
    (TranscriptBufMem hs.transcript.buffer bt ⋆ F) m := by
  by_cases h0 : hs.transcript.buffer = 0#64
  · have hcap0 : bt.bufferCap = 0 := hTr.2.2.1 h0
    have hbl0 : bt.buffer.length = 0 := by have := hTr.1.2.1; omega
    have hnil : bt.buffer = [] := List.eq_nil_of_length_eq_zero hbl0
    rw [TrBufMem, ite_eq_left h0] at hm
    rw [TranscriptBufMem, hnil, hcap0, List.length_nil, Nat.sub_zero, region_zero,
      list_At_nil_eq_empty, eq_empty_eq_emp, sep_emp]
    exact hm
  · rw [TrBufMem, ite_eq_right h0] at hm
    have hcapEq : trBuf.length = bt.bufferCap := trBuf_len_eq_cap hTr h0
    have hle : bt.buffer.length ≤ trBuf.length := by have := hTr.1.2.1; omega
    have hmax : trBuf.length ≤ 2 ^ 64 := by have := hTr.1.1; omega
    have htk : trBuf.take bt.buffer.length = bt.buffer := hTr.2.2.2 h0
    change (bytes hs.transcript.buffer trBuf ⋆ F) m at hm
    rw [bytes_split_n hs.transcript.buffer trBuf bt.buffer.length hle hmax, htk] at hm
    have hdrL : (trBuf.drop bt.buffer.length).length = bt.bufferCap - bt.buffer.length := by
      rw [List.length_drop, hcapEq]
    dsimp only [TranscriptBufMem]
    framecalc using hm

public theorem transcriptBufMem_to_trBufMem {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt bt' : BufferedTranscript} {cid? : Option Tls13Cipher} {trBuf : List UInt8}
    (hTr : SrvTrWf ro hsPtr hs bt cid? trBuf) (hcapEq : bt'.bufferCap = bt.bufferCap)
    (hle' : bt'.buffer.length ≤ bt'.bufferCap) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (TranscriptBufMem hs.transcript.buffer bt' ⋆ F) m) :
    ∃ trBuf' : List UInt8,
      (hs.transcript.buffer ≠ 0#64 → trBuf'.length = bt'.bufferCap) ∧
      (hs.transcript.buffer ≠ 0#64 → trBuf'.take bt'.buffer.length = bt'.buffer) ∧
      (TrBufMem hs.transcript trBuf' ⋆ F) m := by
  by_cases h0 : hs.transcript.buffer = 0#64
  · have hcap0 : bt'.bufferCap = 0 := hcapEq.trans (hTr.2.2.1 h0)
    have hnil : bt'.buffer = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [TranscriptBufMem, hnil, hcap0, List.length_nil, Nat.sub_zero, region_zero,
      list_At_nil_eq_empty, eq_empty_eq_emp, sep_emp] at hm
    refine ⟨trBuf, fun h => absurd h0 h, fun h => absurd h0 h, ?_⟩
    rw [TrBufMem, ite_eq_left h0]; exact hm
  · dsimp only [TranscriptBufMem] at hm
    obtain ⟨tail, htailL, hm'⟩ := region_sep_elim (by fperm hm :
      (region (hs.transcript.buffer + BitVec.ofNat 64 bt'.buffer.length)
        (bt'.bufferCap - bt'.buffer.length) ⋆ (Eq (bt'.buffer.At hs.transcript.buffer) ⋆ F)) m)
    have hmax : bt'.buffer.length + tail.length ≤ 2 ^ 64 := by
      have := hTr.1.1; omega
    refine ⟨bt'.buffer ++ tail,
      fun _ => by rw [List.length_append, htailL]; omega,
      fun _ => by rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length], ?_⟩
    rw [TrBufMem, ite_eq_right h0]
    change (bytes hs.transcript.buffer (bt'.buffer ++ tail) ⋆ F) m
    rw [← bytes_append_eq hs.transcript.buffer bt'.buffer tail hmax]
    framecalc using hm'

public theorem srvTrWf_repack_transcript {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt' : BufferedTranscript} {cid?' : Option Tls13Cipher} {trBuf' : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hNull : hs.transcript.buffer = 0#64 → bt'.bufferCap = 0)
    (hLen : hs.transcript.buffer ≠ 0#64 → trBuf'.length = bt'.bufferCap)
    (hTake : hs.transcript.buffer ≠ 0#64 → trBuf'.take bt'.buffer.length = bt'.buffer)
    (hm : (TranscriptStructMem ro (hsPtr + 48#64) bt' cid?' hs.transcript.buffer ⋆
      Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
      Eq ((hs.toBytes.take 48).At hsPtr) ⋆ F) m) :
    ∃ tr' : SSL_TRANSCRIPT,
      tr'.buffer = hs.transcript.buffer ∧
      tr'.buffer_cap = BitVec.ofNat 64 bt'.bufferCap ∧
      tr'.buffer_len = BitVec.ofNat 64 bt'.buffer.length ∧
      SrvTrWf ro hsPtr (hs.set_transcript tr') bt' cid?' trBuf' ∧
      (Eq ((hs.set_transcript tr').At hsPtr) ⋆ F) m := by
  obtain ⟨mTr, mRest, hu, hd, hst, hRest⟩ := sep_iff.mp
    (by fperm hm : (TranscriptStructMem ro (hsPtr + 48#64) bt' cid?' hs.transcript.buffer ⋆
      (Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
        Eq ((hs.toBytes.take 48).At hsPtr) ⋆ F)) m)
  obtain ⟨tr', hEq, hbp, hbc, hbl, hst'⟩ := transcriptStructMem_to_struct hst
  refine ⟨tr', hbp, hbc, hbl, ?_, ?_⟩
  · refine ⟨hst',
      trBufWf_of_struct hst' hbl hbc (by change tr'.buffer ≠ 0#64 → _; rw [hbp]; exact hLen),
      by change tr'.buffer = 0#64 → _; rw [hbp]; exact hNull,
      by change tr'.buffer ≠ 0#64 → _; rw [hbp]; exact hTake⟩
  · have hcomb : (Eq (tr'.At (hsPtr + 48#64)) ⋆
        (Eq ((hs.toBytes.drop 296).At (hsPtr + 296#64)) ⋆
          Eq ((hs.toBytes.take 48).At hsPtr) ⋆ F)) m :=
      sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mRest, hEq ▸ hu, hEq ▸ hd, rfl, hRest⟩
    exact hs_repack_transcript hsPtr hs tr' (by fperm hcomb)

/-! ## 3. Pure Key Schedule, Record, AEAD, Ed25519, & Preservation Lemmas -/

public theorem c0ArrSetPrefix_take {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (hlen : bs.length ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take bs.length = bs := by
  unfold c0ArrSetPrefix
  have htot : (bs ++ (c0ArrToByteList xs).drop bs.length).length = n := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  rw [c0ArrToByteList_fromBytes n _ htot, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length]

public theorem c0ArrSetPrefix_take_len {n k : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (hk : bs.length = k) (hlen : k ≤ n) :
    (c0ArrToByteList (c0ArrSetPrefix xs bs)).take k = bs := by
  subst hk; exact c0ArrSetPrefix_take xs bs hlen

public theorem tls13RecordSeal_length (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64)
    (content : List UInt8) (ctype : UInt8) :
    (tls13RecordSeal c keys seq content ctype 0).length = content.length + 22 := by
  dsimp only [tls13RecordSeal]
  rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
    tls13PackInnerPlaintext_length]
  omega

public theorem tlsRecordSealBssl_ok_eq {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    {content : List UInt8} {ctype : UInt8} {sealed : List UInt8}
    (h : tlsRecordSealBssl c keys seq content ctype 0 = .ok sealed) :
    sealed = tls13RecordSeal c keys seq content ctype 0 ∧ sealed.length = content.length + 22 := by
  unfold tlsRecordSealBssl at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with heq; subst heq
  exact ⟨rfl, tls13RecordSeal_length c keys seq content ctype⟩

public theorem evpAeadVtableRo_of_inv_cipher {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hinv : SslAeadCtxInv ro actx c keys seq) (hro : EvpAeadCipherRo ro c) :
    EvpAeadVtableRo ro actx.ctx.aead := by
  obtain ⟨aeadPtr, haddr, _, hv⟩ := hro
  have h1 := hinv.2.2.1
  rw [haddr] at h1; injection h1 with heq; exact heq ▸ hv

public theorem srvAeadState_of_inv_cipher {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq : UInt64}
    (hinv : SslAeadCtxInv ro actx c keys seq) (hro : EvpAeadCipherRo ro c) :
    SrvAeadState ro actx (some (c, keys)) := by
  refine ⟨?_, evpAeadVtableRo_of_inv_cipher hinv hro⟩
  have hseq : UInt64.ofBitVec actx.seq = seq := by
    apply UInt64.toBitVec_inj.mp; exact hinv.2.2.2.2.2.2.2.2.2.2.1
  rwa [hseq]

public theorem srvAeadState_set_seq {ro : RoState} {actx : SSL_AEAD_CTX}
    {c : Tls13Cipher} {keys : Tls13TrafficKeys} (s' : BitVec 64)
    (h : SrvAeadState ro actx (some (c, keys))) :
    SrvAeadState ro (actx.set_seq s') (some (c, keys)) := by
  obtain ⟨hinv, hv⟩ := h
  refine ⟨?_, hv⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14⟩ := hinv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl, h12, h13, h14⟩

public theorem hsAeadVtablesRo_of_disj {ro : RoState} {m m' : Mem 64} {hs : SSL_HANDSHAKE}
    (h : HsAeadVtablesRo ro m hs) (hd : m'.inter ro.mem = ∅) : HsAeadVtablesRo ro m' hs :=
  ⟨fun hr => ⟨hd, (h.1 hr).2⟩, fun hw => ⟨hd, (h.2 hw).2⟩⟩

public theorem recBuffersAlias_false_of_hs_disj {hsPtr : BitVec 64} (hV : HsPtrValid hsPtr)
    {o1 l1 o2 l2 : Nat} (h1 : o1 + l1 ≤ 2752) (h2 : o2 + l2 ≤ 2752)
    (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) :
    recBuffersAlias (hsPtr + BitVec.ofNat 64 o1) (BitVec.ofNat 64 l1)
      (hsPtr + BitVec.ofNat 64 o2) (BitVec.ofNat 64 l2) = false := by
  have hmax := hV.2
  have ha1 : (hsPtr + BitVec.ofNat 64 o1).toNat = hsPtr.toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hsPtr.toNat + o1 < 2 ^ 64)]
  have ha2 : (hsPtr + BitVec.ofNat 64 o2).toNat = hsPtr.toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hsPtr.toNat + o2 < 2 ^ 64)]
  have hl1 : (BitVec.ofNat 64 l1).toNat = l1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl2 : (BitVec.ofNat 64 l2).toNat = l2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold recBuffersAlias
  by_cases hz : (BitVec.ofNat 64 l1 == 0#64 || BitVec.ofNat 64 l2 == 0#64) = true
  · simp [hz]
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
  have hl1Pos : 0 < l1 := Classical.byContradiction fun hc => by
    apply hz.1; apply BitVec.eq_of_toNat_eq; rw [hl1]; simp; omega
  have hl2Pos : 0 < l2 := Classical.byContradiction fun hc => by
    apply hz.2; apply BitVec.eq_of_toNat_eq; rw [hl2]; simp; omega
  have hne : hsPtr + BitVec.ofNat 64 o1 ≠ hsPtr + BitVec.ofNat 64 o2 := fun h => by
    have := congrArg BitVec.toNat h; rw [ha1, ha2] at this; omega
  rw [beq_false_of_ne hne, ite_eq_right (by decide)]
  rcases hdisj with hle12 | hle21
  · have hlt : BitVec.ult (hsPtr + BitVec.ofNat 64 o1) (hsPtr + BitVec.ofNat 64 o2) = true := by
      rw [BitVec.ult, decide_eq_true_eq, ha1, ha2]; omega
    simp only [hlt, ↓reduceIte]
    rw [BitVec.ult, decide_eq_false_iff_not, hl1]
    have hsub : ((hsPtr + BitVec.ofNat 64 o2) - (hsPtr + BitVec.ofNat 64 o1)).toNat = o2 - o1 := by
      rw [BitVec.toNat_sub, ha1, ha2]; omega
    omega
  · have hgt : BitVec.ult (hsPtr + BitVec.ofNat 64 o1) (hsPtr + BitVec.ofNat 64 o2) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, ha1, ha2]; omega
    simp only [hgt, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ult, decide_eq_false_iff_not, hl2]
    have hsub : ((hsPtr + BitVec.ofNat 64 o1) - (hsPtr + BitVec.ofNat 64 o2)).toNat = o1 - o2 := by
      rw [BitVec.toNat_sub, ha1, ha2]; omega
    omega

public theorem srvHsInstallPreserved_refl (hs : SSL_HANDSHAKE) : SrvHsInstallPreserved hs hs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem srvHsInstallPreserved_trans {h3 h2 h1 : SSL_HANDSHAKE}
    (h32 : SrvHsInstallPreserved h3 h2) (h21 : SrvHsInstallPreserved h2 h1) :
    SrvHsInstallPreserved h3 h1 :=
  ⟨h32.1.trans h21.1, h32.2.1.trans h21.2.1, h32.2.2.1.trans h21.2.2.1,
   h32.2.2.2.1.trans h21.2.2.2.1, h32.2.2.2.2.1.trans h21.2.2.2.2.1,
   h32.2.2.2.2.2.1.trans h21.2.2.2.2.2.1, h32.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.trans h21.2.2.2.2.2.2.2.2.2⟩

public theorem srvHsMetaPreserved_refl (hs : SSL_HANDSHAKE) : SrvHsMetaPreserved hs hs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl⟩

public theorem srvHsMetaPreserved_trans {h3 h2 h1 : SSL_HANDSHAKE}
    (h32 : SrvHsMetaPreserved h3 h2) (h21 : SrvHsMetaPreserved h2 h1) :
    SrvHsMetaPreserved h3 h1 :=
  ⟨h32.1.trans h21.1, h32.2.1.trans h21.2.1, h32.2.2.1.trans h21.2.2.1,
   h32.2.2.2.1.trans h21.2.2.2.1, h32.2.2.2.2.1.trans h21.2.2.2.2.1,
   h32.2.2.2.2.2.1.trans h21.2.2.2.2.2.1, h32.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem srvHsCorePreserved_refl (hs : SSL_HANDSHAKE) : SrvHsCorePreserved hs hs :=
  ⟨srvHsInstallPreserved_refl hs, srvHsMetaPreserved_refl hs,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem srvHsCorePreserved_trans {h3 h2 h1 : SSL_HANDSHAKE}
    (h32 : SrvHsCorePreserved h3 h2) (h21 : SrvHsCorePreserved h2 h1) :
    SrvHsCorePreserved h3 h1 :=
  ⟨srvHsInstallPreserved_trans h32.1 h21.1, srvHsMetaPreserved_trans h32.2.1 h21.2.1,
   h32.2.2.1.trans h21.2.2.1, h32.2.2.2.1.trans h21.2.2.2.1,
   h32.2.2.2.2.1.trans h21.2.2.2.2.1, h32.2.2.2.2.2.1.trans h21.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.1, h32.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.1.trans h21.2.2.2.2.2.2.2.2.2.2.2.1,
   h32.2.2.2.2.2.2.2.2.2.2.2.2.trans h21.2.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem srvWlim_eq_of_core {hs' hs : SSL_HANDSHAKE} (h : SrvHsCorePreserved hs' hs) :
    srvWlim hs' = srvWlim hs := by
  unfold srvWlim
  rw [h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1]

public theorem c0ArrToByteList_eq_map_u8 {n : Nat} (a : C0Arr (BitVec 8) n) :
    c0ArrToByteList a = a.toList.map UInt8.ofBitVec := by
  unfold c0ArrToByteList c0ArrToBytes c0ScalarToBytes
  induction a.toList with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, toBytes_1_bv8, List.singleton_append, ih]
    congr 1
    exact UInt8.toBitVec_inj.mp (by
      apply BitVec.eq_of_toNat_eq
      change (UInt8.ofNat x.toNat).toNat = x.toNat
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt x.isLt])

public theorem p256ClampPrivate_toByteList (priv : C0Arr (BitVec 8) 32) :
    c0ArrToByteList (p256ClampPrivate priv) = p256ClampBytes (c0ArrToByteList priv) := by
  rw [c0ArrToByteList_eq_map_u8, c0ArrToByteList_eq_map_u8]
  have hlen1 : ((p256ClampPrivate priv).toList.map UInt8.ofBitVec).length = 32 := by
    simp [C0Arr.length_toList]
  have hlen2 : (p256ClampBytes (priv.toList.map UInt8.ofBitVec)).length = 32 := by
    simp [p256ClampBytes, C0Arr.length_toList]
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have h32 : priv.toList.length = 32 := priv.length_toList
  simp only [List.getElem_map, p256ClampBytes, List.getElem_mapIdx, p256ClampPrivate, C0Arr.set,
    C0Arr.get, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [h32]
  · by_cases h31 : i = 31
    · subst h31; simp [h32]
    · simp [h0, h31, Ne.symm h0, Ne.symm h31]

public theorem trFrame_to_bytesReadableDisj {ro : RoState} {R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (h : TrFrameBytesReadable ro m R p bs) :
    BytesReadableDisj ro R m p bs := Or.inl h

public theorem trFrame_weaken_frame {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (h : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m (P ⋆ R) p bs := fun mr hmr => by
  obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hmr
  obtain ⟨R', hR'⟩ := h m2 h2
  exact ⟨Eq m1 ⋆ R', by
    have hcomb := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR'⟩
    fperm hcomb⟩

public theorem trFrame_of_eq_frame {ro : RoState} {R : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {bs : List UInt8} (hmR : R mR) (h : TrFrameBytesReadable ro m R p bs) :
    TrFrameBytesReadable ro m (Eq mR) p bs := fun mr hmr => by
  subst hmr; exact h mR hmR

public theorem ed25519SignSpec_some {seed msg : List UInt8} (hs : seed.length = 32) :
    ∃ sig64 : List UInt8, ed25519SignSpec seed msg = some sig64 ∧ sig64.length = 64 := by
  unfold ed25519SignSpec
  simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [List.length_append, Ed25519.edScalarMulAddBytes_length]
  have hbase : ∀ (s : List UInt8), (Ed25519.edScalarmultBaseSpec s).length = 32 := fun s => by
    unfold Ed25519.edScalarmultBaseSpec Ed25519.edPointEncode
    simp [Ed25519.natToLEBytes_length]
  rw [hbase]

public theorem srvEd25519Sign_eq {seed msg sig64 : List UInt8}
    (h : ed25519SignSpec seed msg = some sig64) : srvEd25519Sign seed msg = sig64 := by
  simp [srvEd25519Sign, h]

public theorem srvEd25519Sign_length {seed msg : List UInt8} (hs : seed.length = 32) :
    (srvEd25519Sign seed msg).length = 64 := by
  obtain ⟨sig64, heq, hlen⟩ := ed25519SignSpec_some (msg := msg) hs
  rw [srvEd25519Sign_eq heq]; exact hlen

public theorem tls13FinishedVerifyData_length (h : Tls13Hash) (fkey th : List UInt8) :
    (tls13FinishedVerifyData h fkey th).length = h.digestLen :=
  h.hmac_length fkey th

public theorem cipher_digestLen_cases (c : Tls13Cipher) :
    (c.hash.digestLen = 32 ∨ c.hash.digestLen = 48) ∧ (c.keyLen = 16 ∨ c.keyLen = 32) := by
  cases c <;> decide

public theorem evpAeadCipherRo_of_all {ro : RoState} (h : EvpAeadRo ro) (c : Tls13Cipher) :
    EvpAeadCipherRo ro c := by
  cases c
  · exact h.1
  · exact h.2.1
  · exact h.2.2

public theorem evpMdVtableRo_of_all {ro : RoState} (h : EvpMdRo ro) (hl : Tls13Hash) :
    EvpMdVtableRo ro hl := by
  cases hl
  · exact h.1
  · exact h.2

public theorem srv_region_merge_eq {p : BitVec 64} {bs : List UInt8} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hmax : bs.length + rem ≤ 2 ^ 64)
    (hm : (Eq (bs.At p) ⋆ region (p + BitVec.ofNat 64 bs.length) rem ⋆ R) m) :
    (region p (bs.length + rem) ⋆ R) m := by
  rw [region_split hmax]
  framecalc using hm

public theorem srv_region_merge3 {p : BitVec 64} {a : Nat} {bs : List UInt8} {c : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hmax : a + bs.length + c ≤ 2 ^ 64)
    (hm : (region p a ⋆ Eq (bs.At (p + BitVec.ofNat 64 a)) ⋆
      region (p + BitVec.ofNat 64 (a + bs.length)) c ⋆ R) m) :
    (region p (a + bs.length + c) ⋆ R) m := by
  have h1 : (region (p + BitVec.ofNat 64 a) (bs.length + c) ⋆ (region p a ⋆ R)) m := by
    refine srv_region_merge_eq (by omega) ?_
    rw [show p + BitVec.ofNat 64 a + BitVec.ofNat 64 bs.length =
        p + BitVec.ofNat 64 (a + bs.length) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
    fperm hm
  rw [Nat.add_assoc, region_split (by omega)]
  fperm h1

public theorem srv_bytes_eq_disj_preserve {p : BitVec 64} {a : List UInt8}
    {R : Mem 64 → Prop} {m roMem : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (Eq (a.At p) ⋆ R) m) :
    ∃ mR, R mR ∧ (Eq (a.At p) ⋆ Eq mR) m ∧
      (∀ (b' : List UInt8) (m1 : Mem 64), b'.length = a.length → (Eq (b'.At p) ⋆ Eq mR) m1 →
        (Eq (b'.At p) ⋆ R) m1 ∧ m1.inter roMem = ∅) := by
  obtain ⟨m1, mR, hu, hdisj, rfl, hR⟩ := sep_iff.mp hm
  refine ⟨mR, hR, sep_iff.mpr ⟨a.At p, mR, hu, hdisj, rfl, rfl⟩, fun b' m1 hb' hm1 => ?_⟩
  obtain ⟨_, _, hu1, hd1, rfl, rfl⟩ := sep_iff.mp hm1
  refine ⟨sep_iff.mpr ⟨b'.At p, mR, hu1, hd1, rfl, hR⟩, ?_⟩
  rw [← hu] at hd; rw [← hu1]
  exact inter_union_empty
    (at_inter_empty_of_len_eq hb'.symm (inter_of_union_left hd))
    (inter_of_union_right hd)

public theorem hs_update_preserves_ro_disj {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {R : Mem 64 → Prop} {m roMem : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    ∃ mR, R mR ∧ (Eq (hs.At hsPtr) ⋆ Eq mR) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m1, (Eq (hs'.At hsPtr) ⋆ Eq mR) m1 →
        (Eq (hs'.At hsPtr) ⋆ R) m1 ∧ m1.inter roMem = ∅ := by
  obtain ⟨mR, hR, hm0, hstep⟩ := srv_bytes_eq_disj_preserve (p := hsPtr) (a := hs.toBytes) hd hm
  exact ⟨mR, hR, hm0, fun hs' m1 hm1 =>
    hstep hs'.toBytes m1
      ((SSL_HANDSHAKE.toBytes_length hs').trans (SSL_HANDSHAKE.toBytes_length hs).symm) hm1⟩

public theorem bv32_neg_neg (x : BitVec 32) : -(-x) = x := by
  bv_omega

public theorem bv32_ne_one_of_neg {x : BitVec 32} (h : x.toInt < 0) : x ≠ 1#32 := by
  intro heq; subst heq; revert h; decide

public theorem bv64_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

/-! ## 4. `#assert_std3` Audits -/

#assert_std3 flt_ctx_split_hs
#assert_std3 flt_ctx_repack_hs
#assert_std3 hs_split_transcript
#assert_std3 hs_repack_transcript
#assert_std3 hs_split_write_aead
#assert_std3 hs_repack_write_aead
#assert_std3 hs_split_evd
#assert_std3 hs_repack_evd_zero
#assert_std3 hs_field_bytesReadable
#assert_std3 hs_field_bytesReadable_prefix
#assert_std3 ctx_priv_seed_memReadable
#assert_std3 transcriptStructMem_to_struct
#assert_std3 trBufWf_of_struct
#assert_std3 hs_transcript_fields_of_srvTrWf
#assert_std3 trBuf_len_eq_cap
#assert_std3 trBufMem_to_transcriptBufMem
#assert_std3 transcriptBufMem_to_trBufMem
#assert_std3 srvTrWf_repack_transcript
#assert_std3 c0ArrSetPrefix_take
#assert_std3 c0ArrSetPrefix_take_len
#assert_std3 tls13RecordSeal_length
#assert_std3 tlsRecordSealBssl_ok_eq
#assert_std3 evpAeadVtableRo_of_inv_cipher
#assert_std3 srvAeadState_of_inv_cipher
#assert_std3 srvAeadState_set_seq
#assert_std3 hsAeadVtablesRo_of_disj
#assert_std3 recBuffersAlias_false_of_hs_disj
#assert_std3 srvHsInstallPreserved_refl
#assert_std3 srvHsInstallPreserved_trans
#assert_std3 srvHsMetaPreserved_refl
#assert_std3 srvHsMetaPreserved_trans
#assert_std3 srvHsCorePreserved_refl
#assert_std3 srvHsCorePreserved_trans
#assert_std3 srvWlim_eq_of_core
#assert_std3 srvEd25519Sign_eq
#assert_std3 srvEd25519Sign_length
#assert_std3 c0ArrToByteList_eq_map_u8
#assert_std3 p256ClampPrivate_toByteList
#assert_std3 trFrame_to_bytesReadableDisj
#assert_std3 trFrame_weaken_frame
#assert_std3 trFrame_of_eq_frame
#assert_std3 ed25519SignSpec_some
#assert_std3 tls13FinishedVerifyData_length
#assert_std3 cipher_digestLen_cases
#assert_std3 evpAeadCipherRo_of_all
#assert_std3 evpMdVtableRo_of_all
#assert_std3 srv_region_merge_eq
#assert_std3 srv_region_merge3
#assert_std3 srv_bytes_eq_disj_preserve
#assert_std3 hs_update_preserves_ro_disj
#assert_std3 bv32_neg_neg
#assert_std3 bv32_ne_one_of_neg
#assert_std3 bv64_add_ofNat

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
