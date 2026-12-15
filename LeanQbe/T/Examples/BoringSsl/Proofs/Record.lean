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
import LeanQbe.T.Examples.BoringSsl.Proofs.Base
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
# FrameCalc V2.9 Verification of `BoringSsl.Record` (`Proofs.Record`)

Proves `Func.wpRoInd` functional correctness and `Func.IsSmoothCTAlloc` constant-time security
for `BoringSsl.Record` AEAD context lifecycle, nonce construction, overlap checking, and TLS 1.3
record sealing, tied directly to `BoringSsl.Spec` (`Spec.tlsRecordSealBssl`,
`Tls13.tls13RecordNonce`):
1. `rec_zero_aead_ctx_wp`: zeroes full `SSL_AEAD_CTX` (`608` B).
2. `rec_buffers_alias_wp` (+ `recBuffersAlias_iff_overlap`, `recBuffersAlias_false_of_sep`):
   overflow-safe `[a, a + a_len)` / `[b, b + b_len)` overlap check.
3. `rec_build_nonce_wp` & `rec_build_nonce_ct`: `Tls13.tls13RecordNonce fixed12 seq` +
   stack-allocation-aware SmoothCT noninterference.
4. `bssl_aead_ctx_init_wp`: cipher/IV validation, `.data.rel.ro` vtable lookup, `.callInd init`.
5. `bssl_aead_ctx_cleanup_wp`: null-safe `.callInd cleanup` + full zeroization.
6. `wpRoInd_zero_init_loop`: generic C0 large-buffer stack zero-init loop rule.
7. `bssl_tls_seal_record_wp` & `bssl_tls_seal_record_cap_wp`: full WP matching
   `Spec.tlsRecordSealBssl` across every error alert (`-80`, `-22`) and `.callInd aead->sealv`
   success path with stack wiping and `actx->seq := seq + 1`.
8. `bssl_tls_seal_record_nonvacuous`: concrete AES-128-GCM valid + alert witnesses (`#assert_std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Record

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open scoped LeanQbe.T.FC

/-! ## 1. Shared Callee Contracts & Pure Byte/Array Helpers -/

public section

/-- Functional WP contract for `bssl_memzero_u8(dst, n)`. -/
@[expose] public def bsslMemzeroSpec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = n.toNat ∧
      (bytes dst bs ⋆ R) m ∧
      ∀ m', (bytes dst (List.replicate n.toNat 0) ⋆ R) m' → Q () m'

/-- Functional WP contract for disjoint `bssl_memcpy_u8(dst, src, n)`. -/
@[expose] public def bsslMemcpySpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (oldDst srcBs : List UInt8) (R : Mem 64 → Prop),
      oldDst.length = n.toNat ∧ srcBs.length = n.toNat ∧
      (bytes dst oldDst ⋆ bytes src srcBs ⋆ R) m ∧
      ∀ m', (bytes dst srcBs ⋆ bytes src srcBs ⋆ R) m' → Q () m'

/-- Functional WP contract for self-aliased `bssl_memcpy_u8(p, p, n)`. -/
@[expose] public def bsslMemcpySelfSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    dst = src ∧ ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = n.toNat ∧
      (bytes dst bs ⋆ R) m ∧
      ∀ m', (bytes dst bs ⋆ R) m' → Q () m'

/-- Functional WP contract for `bssl_store_u16_be(p, v)`. -/
@[expose] public def bsslStoreU16BeSpec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = 2 ∧
      (bytes p old ⋆ R) m ∧
      ∀ m', (bytes p (Spec.encodeU16BE v.toNat) ⋆ R) m' → Q () m'

/-- Functional WP contract for `bssl_store_u64_be(p, v)`. -/
@[expose] public def bsslStoreU64BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop),
      old.length = 8 ∧
      (bytes p old ⋆ R) m ∧
      ∀ m', (bytes p (Tls13.u64ToBEBytes (UInt64.ofBitVec v)) ⋆ R) m' → Q () m'

/-- Constant-pointer getter contract (`bssl_evp_aead_*`, `bssl_evp_sha*`). -/
@[expose] public def constPtrSpec (ptr : BitVec 64) : Spec [] [i64] :=
  fun () m Q _ => Q (ptr, ()) m

/-- Zero-filled `C0Arr (BitVec 64) n`. -/
@[expose] public def zeroArrU64 (n : Nat) : C0Arr (BitVec 64) n :=
  ⟨List.replicate n 0#64, List.length_replicate⟩

/-- Zero-filled `C0Arr (BitVec 8) n`. -/
@[expose] public def zeroArrU8 (n : Nat) : C0Arr (BitVec 8) n :=
  ⟨List.replicate n 0#8, List.length_replicate⟩

/-- Convert a length-`n` `List UInt8` into `C0Arr (BitVec 8) n`. -/
@[expose] public def c0ArrOfBytes {n : Nat} (bs : List UInt8) (hlen : bs.length = n) :
    C0Arr (BitVec 8) n :=
  ⟨bs.map UInt8.toBitVec, by rw [List.length_map, hlen]⟩

/-- Convert `C0Arr (BitVec 8) n` into a length-`n` `List UInt8`. -/
@[expose] public def c0ArrToByteList {n : Nat} (a : C0Arr (BitVec 8) n) : List UInt8 :=
  a.toList.map UInt8.ofBitVec

/-- Zeroed `SSL_AEAD_CTX` retaining the 7 unreachable alignment padding bytes `ctx._pad0`. -/
@[expose] public def zeroSslAeadCtx (pad : BitVec 56) : SSL_AEAD_CTX :=
  { cipher_id := 0#16
    version := 0#16
    secret_len := 0#8
    fixed_nonce_len := 0#8
    variable_nonce_len := 0#8
    xor_fixed_nonce := 0#8
    seq := 0#64
    ctx := { aead := 0#64, state := zeroArrU64 70, tag_len := 0#8, _pad0 := pad }
    fixed_nonce := zeroArrU8 12
    _pad0 := 0#32 }

/-- Overflow-safe half-open interval overlap predicate matching `rec_buffers_alias`. -/
@[expose] public def recBuffersAlias (a aLen b bLen : BitVec 64) : Bool :=
  if aLen == 0#64 || bLen == 0#64 then false
  else if a == b then true
  else if a.ult b then (b - a).ult aLen
  else (a - b).ult bLen

/-- Indirect-call contract for `EVP_AEAD::init(state, key, key_len, tag_len)`. -/
@[expose] public def aeadInitSpec
    (initPost : BitVec 64 → List UInt8 → BitVec 32 → C0Arr (BitVec 64) 70 → Prop) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (statePtr, keyPtr, keyLen, tagLen, ()) m Q _ =>
    ∃ (oldStBs keyBs : List UInt8) (R : Mem 64 → Prop),
      oldStBs.length = 560 ∧ keyBs.length = keyLen.toNat ∧ tagLen = 16#64 ∧
      (bytes statePtr oldStBs ⋆ bytes keyPtr keyBs ⋆ R) m ∧
      ∀ (rc : BitVec 32) (newSt : C0Arr (BitVec 64) 70) (m' : Mem 64),
        initPost keyLen keyBs rc newSt →
        (bytes statePtr (c0ArrToBytes (c0ScalarToBytes 8 64) newSt) ⋆ bytes keyPtr keyBs ⋆ R) m' →
        Q (rc, ()) m'

/-- Indirect-call contract for `EVP_AEAD::cleanup(state)`. -/
@[expose] public def aeadCleanupSpec : Spec [i64] [] :=
  fun (statePtr, ()) m Q _ =>
    ∃ (oldStBs : List UInt8) (R : Mem 64 → Prop),
      oldStBs.length = 560 ∧
      (bytes statePtr oldStBs ⋆ R) m ∧
      ∀ m', (bytes statePtr (c0ArrToBytes (c0ScalarToBytes 8 64) (zeroArrU64 70)) ⋆ R) m' →
        Q () m'

/-- Indirect-call contract for `EVP_AEAD::sealv` matching `Tls13.tls13AeadSeal`. -/
@[expose] public def aeadSealvSpec (c : Tls13Cipher) (key : List UInt8)
    (st : C0Arr (BitVec 64) 70) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (statePtr, iovPtr, numIovs, noncePtr, adPtr, numAd, ()) m Q _ =>
    ∃ (iov : CRYPTO_IOVEC) (ad : CRYPTO_IVEC)
      (stBs inBs outOld nonceBs aadBs : List UInt8) (R : Mem 64 → Prop),
      numIovs = 1#64 ∧ numAd = 1#64 ∧
      stBs.length = 560 ∧
      stBs = c0ArrToBytes (c0ScalarToBytes 8 64) st ∧
      inBs.length = iov.len.toNat ∧
      outOld.length = inBs.length + 16 ∧
      nonceBs.length = 12 ∧
      aadBs.length = ad.len.toNat ∧
      (bytes statePtr stBs ⋆
       Eq (iov.At iovPtr) ⋆ Eq (ad.At adPtr) ⋆
       bytes iov.in inBs ⋆ bytes iov.out outOld ⋆
       bytes noncePtr nonceBs ⋆ bytes ad.in aadBs ⋆ R) m ∧
      ∀ (rc : BitVec 32) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = inBs.length + 16 →
        (rc = 0#32 ∨ (rc = 1#32 ∧ outBs = Tls13.tls13AeadSeal c key nonceBs aadBs inBs)) →
        (bytes statePtr stBs ⋆
         Eq (iov.At iovPtr) ⋆ Eq (ad.At adPtr) ⋆
         bytes iov.in inBs ⋆ bytes iov.out outBs ⋆
         bytes noncePtr nonceBs ⋆ bytes ad.in aadBs ⋆ R) m' →
        Q (rc, ()) m'

/-- Indirect-call contract for `EVP_AEAD::openv` matching `Tls13.tls13AeadOpen`. -/
@[expose] public def aeadOpenvSpec (c : Tls13Cipher) (key : List UInt8)
    (st : C0Arr (BitVec 64) 70) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (statePtr, iovPtr, numIovs, noncePtr, adPtr, numAd, ()) m Q _ =>
    ∃ (iov : CRYPTO_IOVEC) (ad : CRYPTO_IVEC)
      (stBs ctBs outOld nonceBs aadBs : List UInt8) (R : Mem 64 → Prop),
      numIovs = 1#64 ∧ numAd = 1#64 ∧
      stBs.length = 560 ∧
      stBs = c0ArrToBytes (c0ScalarToBytes 8 64) st ∧
      ctBs.length = iov.len.toNat ∧ 16 ≤ ctBs.length ∧
      outOld.length = ctBs.length - 16 ∧
      nonceBs.length = 12 ∧
      aadBs.length = ad.len.toNat ∧
      (bytes statePtr stBs ⋆
       Eq (iov.At iovPtr) ⋆ Eq (ad.At adPtr) ⋆
       bytes iov.in ctBs ⋆ bytes iov.out outOld ⋆
       bytes noncePtr nonceBs ⋆ bytes ad.in aadBs ⋆ R) m ∧
      ∀ (rc : BitVec 32) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = ctBs.length - 16 →
        ((rc = 0#32 ∧ Tls13.tls13AeadOpen c key nonceBs aadBs ctBs = none) ∨
         (rc = 1#32 ∧ Tls13.tls13AeadOpen c key nonceBs aadBs ctBs = some outBs)) →
        (bytes statePtr stBs ⋆
         Eq (iov.At iovPtr) ⋆ Eq (ad.At adPtr) ⋆
         bytes iov.in ctBs ⋆ bytes iov.out outBs ⋆
         bytes noncePtr nonceBs ⋆ bytes ad.in aadBs ⋆ R) m' →
        Q (rc, ()) m'

/-- Specification of `rec_zero_aead_ctx(actx)`. -/
@[expose] public def recZeroAeadCtxSpec : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R) m ∧
      ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q () m'

/-- Specification of `rec_buffers_alias(a, a_len, b, b_len)`. -/
@[expose] public def recBuffersAliasSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (a, aLen, b, bLen, ()) m Q _ =>
    Q (if recBuffersAlias a aLen b bLen then 1#32 else 0#32, ()) m

/-- Specification of `rec_build_nonce(nonce12, fixed12, seq)`. -/
@[expose] public def recBuildNonceSpec : Spec [i64, i64, i64] [] :=
  fun (noncePtr, fixedPtr, seq, ()) m Q _ =>
    ∃ (oldNonce fixedBs : List UInt8) (R : Mem 64 → Prop),
      oldNonce.length = 12 ∧ fixedBs.length = 12 ∧
      (bytes noncePtr oldNonce ⋆ bytes fixedPtr fixedBs ⋆ R) m ∧
      ∀ m', (bytes noncePtr (Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)) ⋆
        bytes fixedPtr fixedBs ⋆ R) m' → Q () m'

/-- Specification of `bssl_aead_ctx_cleanup(actx)` (handles null and non-null `aead`). -/
@[expose] public def bsslAeadCtxCleanupSpec (ro : RoState) : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R) m ∧
      (actx.ctx.aead ≠ 0#64 →
        ∃ (aead : EVP_AEAD) (R_ro : Mem 64 → Prop),
          m.inter ro.mem = ∅ ∧ (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem) ∧
      ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q () m'

end

/-! ## 2. Private Arithmetic, Byte-Slice, & Loop Helpers -/

private theorem sext0_mul8_add (k : Nat) :
    (BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64)).toNat + k = k := by simp

private theorem sext0_add (k : Nat) :
    (BitVec.signExtend 64 (0 : BitVec 32)).toNat + k = k := by simp

private theorem replicate_8n_eq_c0Arr_u64 (n : Nat) :
    List.replicate (8 * n) (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 8 64) (zeroArrU64 n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [h8]
    simp only [zeroArrU64, c0ArrToBytes, List.replicate_succ, List.flatMap_cons] at ih ⊢
    rw [← ih]; rfl

private theorem replicate_n_eq_c0Arr_u8 (n : Nat) :
    List.replicate n (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 1 8) (zeroArrU8 n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, zeroArrU8, c0ArrToBytes, List.flatMap_cons] at ih ⊢
    rw [← ih]; rfl

private theorem c0ScalarToBytes_1_8_eq (b : BitVec 8) :
    c0ScalarToBytes 1 8 b = [UInt8.ofBitVec b] := by
  revert b; decide

private theorem c0ArrToBytes_u8_eq {n : Nat} (a : C0Arr (BitVec 8) n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) a = c0ArrToByteList a := by
  rcases a with ⟨l, hl⟩
  dsimp only [c0ArrToBytes, c0ArrToByteList]
  clear hl
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_cons, c0ScalarToBytes_1_8_eq, List.singleton_append]
    exact congrArg (UInt8.ofBitVec b :: ·) ih

private theorem c0ArrToBytes_ofBytes {n : Nat} (bs : List UInt8) (hlen : bs.length = n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrOfBytes bs hlen) = bs := by
  rw [c0ArrToBytes_u8_eq]
  dsimp only [c0ArrToByteList, c0ArrOfBytes]
  induction bs generalizing n with
  | nil => rfl
  | cons b tl ih =>
    cases n with
    | zero => exact absurd hlen (Nat.succ_ne_zero _)
    | succ k =>
      simp only [List.map_cons]
      have hb : UInt8.ofBitVec b.toBitVec = b := by cases b; rfl
      rw [hb]
      exact congrArg (b :: ·) (ih (n := k) (by simp only [List.length_cons] at hlen; omega))

private theorem c0ArrToByteList_length {n : Nat} (a : C0Arr (BitVec 8) n) :
    (c0ArrToByteList a).length = n := by
  dsimp only [c0ArrToByteList]
  rw [List.length_map, a.length_toList]

private theorem c0ArrToByteList_ofBytes {n : Nat} (bs : List UInt8) (hlen : bs.length = n) :
    c0ArrToByteList (c0ArrOfBytes bs hlen) = bs := by
  rw [← c0ArrToBytes_u8_eq, c0ArrToBytes_ofBytes]

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem wpRoInd_loop1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} {m : Mem 64}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hstep : ∀ (J : Cont ts) (n : Nat) (xs : Tup Val ts) (ml : Mem 64),
      (∀ n' xs' m', n' < n → Inv n' xs' m' → J xs' m') →
      Inv n xs ml → wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ J : Cont ts,
      (∀ n xs ml, Inv n xs ml → J xs ml) → wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with
    | cons _ _ => exact hc.1
  have hrec : ∀ n xs ml, Inv n xs ml → J xs ml := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ml hi
      exact hcb xs ml (hstep J n xs ml (fun n' xs' m' hlt hi' => ih n' hlt xs' m' hi') hi)
  exact hentry J hrec

private theorem zext16_32_eq {x : BitVec 16} {k : Nat} (hk : k < 2 ^ 16)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 k) : x = BitVec.ofNat 16 k := by
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht ⊢
  have hx := x.isLt
  have hx32 : x.toNat < 2 ^ 32 := by omega
  have hk32 : k < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hx32, Nat.mod_eq_of_lt hk32] at ht
  rw [Nat.mod_eq_of_lt hk]; exact ht

private theorem wpCtAlloc_loop_group {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs ts : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {bodies : Tup (ContG CT.AllocWorld) [ts] → Blocks Val (ContG CT.AllocWorld) rs [ts]}
    {entry : Tup (ContG CT.AllocWorld) [ts] → Expr Val (ContG CT.AllocWorld) rs}
    {m : Mem 64} {w : CT.AllocWorld}
    (Inv : Nat → Tup Val ts → Mem 64 → CT.AllocWorld → Prop)
    (hstep : ∀ (J : ContG CT.AllocWorld ts) (n : Nat) (xs : Tup Val ts) (ml : Mem 64)
      (wl : CT.AllocWorld),
      (∀ n' xs' m' w', n' < n → Inv n' xs' m' w' → J xs' m' w') →
      Inv n xs ml wl →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml wl)
    (hentry : ∀ J : ContG CT.AllocWorld ts,
      (∀ n xs ml wl, Inv n xs ml wl → J xs ml wl) →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (entry (J, ())) m w) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.group (sig := [ts]) bodies entry) m w := by
  dsimp only [wpGen]
  intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs ml wl,
      wpGen (ObsSem.ctAlloc prof) Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml wl →
      J xs ml wl := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with
    | cons _ _ => exact hc.1
  have hrec : ∀ n xs ml wl, Inv n xs ml wl → J xs ml wl := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ml wl hi
      exact hcb xs ml wl
        (hstep J n xs ml wl (fun n' xs' m' w' hlt hi' => ih n' hlt xs' m' w' hi') hi)
  exact hentry J hrec

private theorem xorBytes_getElem : ∀ (xs ys : List UInt8) (i : Nat)
    (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < (ChaChaPoly.xorBytes xs ys).length),
    (ChaChaPoly.xorBytes xs ys)[i]'h3 = xs[i]'h1 ^^^ ys[i]'h2
  | [], _, _, h1, _, _ => absurd h1 (by simp)
  | _, [], _, _, h2, _ => absurd h2 (by simp)
  | x :: xs, y :: ys, 0, _, _, _ => rfl
  | x :: xs, y :: ys, i + 1, h1, h2, h3 =>
    xorBytes_getElem xs ys i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      (Nat.lt_of_succ_lt_succ h3)

private theorem xor_byte_zext_trunc (a b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a ^^^ BitVec.setWidth 32 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem toBytes_1_bv8 (x : BitVec 8) :
    Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] :=
  c0ScalarToBytes_1_8_eq x

private theorem list_split_at_idx (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ [xs.getD k 0] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      have hj : j < tl.length := by simp only [List.length_cons] at hk; omega
      have hgd : (x :: tl).getD (j + 1) 0 = tl.getD j 0 := rfl
      rw [hgd]
      exact congrArg (x :: ·) (ih j hj)

private theorem apply_ite_ne {α : Type} [DecidableEq α] {x y : α} {P Q : Prop}
    (hne : x ≠ y) (h : if x = y then P else Q) : Q := by
  rwa [ite_eq_right hne] at h

private theorem apply_ite_eq {α : Type} [DecidableEq α] {x y : α} {P Q : Prop}
    (heq : x = y) (h : if x = y then P else Q) : P := by
  rwa [ite_eq_left heq] at h

private theorem bytes_focus_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    (cell (t := i8) addr (bs.getD k 0).toBitVec ⋆
      (bytes p (bs.take k) ⋆
       bytes (p + BitVec.ofNat 64 (k + 1)) (bs.drop (k + 1)) ⋆ R)) m := by
  subst haddr
  have hsp : bs = bs.take k ++ ([bs.getD k 0] ++ bs.drop (k + 1)) := by
    simpa [List.append_assoc] using list_split_at_idx bs k hk
  have htL : (bs.take k).length = k := List.length_take_of_le (by omega)
  have hdL : ([bs.getD k 0] ++ bs.drop (k + 1)).length = bs.length - k := by
    simp; omega
  have h1 : (Eq ((bs.take k).At p) ⋆
      Eq (([bs.getD k 0] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆ R) m := by
    have ha := Mem.At_append_sep (bs.take k) ([bs.getD k 0] ++ bs.drop (k + 1)) p (by omega)
    rw [htL] at ha
    have hm1 : (Eq ((bs.take k ++ ([bs.getD k 0] ++ bs.drop (k + 1))).At p) ⋆ R) m := by
      rw [← hsp]; exact hm
    rw [ha] at hm1
    fperm hm1
  have h2 : (Eq ([bs.getD k 0].At (p + BitVec.ofNat 64 k)) ⋆
      Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆
      (Eq ((bs.take k).At p) ⋆ R)) m := by
    have ha := Mem.At_append_sep [bs.getD k 0] (bs.drop (k + 1)) (p + BitVec.ofNat 64 k)
      (by simp; omega)
    have hadd : p + BitVec.ofNat 64 k + BitVec.ofNat 64 ([bs.getD k 0] : List UInt8).length =
        p + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]
      apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [hadd] at ha
    have h1' : (Eq (([bs.getD k 0] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆
        (Eq ((bs.take k).At p) ⋆ R)) m := by fperm h1
    rw [ha] at h1'
    fperm h1'
  have hcell : Eq ([bs.getD k 0].At (p + BitVec.ofNat 64 k)) =
      cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec := by
    rw [cell_i8_eq_bytes, toBytes_1_bv8]
    have hbv : UInt8.ofBitVec (bs.getD k 0).toBitVec = bs.getD k 0 := by
      cases bs.getD k 0; rfl
    rw [hbv]; rfl
  rw [hcell] at h2
  change (cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec ⋆
    (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆ R)) m
  fperm h2

private theorem bytes_load_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    loadVal m i8 addr = some (bs.getD k 0).toBitVec := by
  have hf := bytes_focus_u8 hk hfit haddr hm
  rw [cell_i8_eq_bytes] at hf
  have hv := loadVal_toBytes_bits (by decide : (Ty.bits 8).bytes ≤ 2 ^ 64) hf
  simpa [BitVec.ofInt_toInt] using hv

private theorem bytes_store_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 8)
    (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    storeOk m i8 addr ∧
    (bytes p (bs.take k ++ [UInt8.ofBitVec v] ++ bs.drop (k + 1)) ⋆ R)
      (storeMem m i8 addr v) := by
  subst haddr
  have hf := bytes_focus_u8 hk hfit rfl hm
  obtain ⟨hst, hmSt⟩ := store_cell (t := i8) v (by decide) hf
  refine ⟨hst, ?_⟩
  rw [cell_i8_eq_bytes, toBytes_1_bv8] at hmSt
  have h1 : (Eq (([UInt8.ofBitVec v] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆
      (Eq ((bs.take k).At p) ⋆ R)) (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by
    have ha := Mem.At_append_sep [UInt8.ofBitVec v] (bs.drop (k + 1)) (p + BitVec.ofNat 64 k)
      (by simp; omega)
    have hadd : p + BitVec.ofNat 64 k + BitVec.ofNat 64 ([UInt8.ofBitVec v] : List UInt8).length =
        p + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]
      apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [hadd] at ha
    have hmSt' : ((Eq ([UInt8.ofBitVec v].At (p + BitVec.ofNat 64 k)) ⋆
        Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1)))) ⋆
        (Eq ((bs.take k).At p) ⋆ R)) (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by
      change (Eq ([UInt8.ofBitVec v].At (p + BitVec.ofNat 64 k)) ⋆
        (Eq ((bs.take k).At p) ⋆
          Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆ R)) _ at hmSt
      fperm hmSt
    rw [← ha] at hmSt'
    exact hmSt'
  have htL : (bs.take k).length = k := List.length_take_of_le (by omega)
  have ha := Mem.At_append_sep (bs.take k) ([UInt8.ofBitVec v] ++ bs.drop (k + 1)) p
    (by simp; omega)
  rw [htL] at ha
  have h1' : ((Eq ((bs.take k).At p) ⋆
      Eq (([UInt8.ofBitVec v] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k))) ⋆ R)
      (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by fperm h1
  rw [← ha] at h1'
  simpa [bytes, List.append_assoc] using h1'

private theorem nonce_xor_step (fixedBs seqBs : List UInt8) (k : Nat)
    (hf : fixedBs.length = 12) (_hs : seqBs.length = 8) (hk : k < 8) :
    let cur := fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
      fixedBs.drop (4 + k)
    let next := fixedBs.take 4 ++
      (List.range (k + 1)).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
      fixedBs.drop (4 + (k + 1))
    cur.take (4 + k) ++ [cur.getD (4 + k) 0 ^^^ seqBs.getD k 0] ++ cur.drop (4 + k + 1) =
      next := by
  intro cur next
  have hprefLen : (fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0)).length = 4 + k := by
    simp [hf]
  have hcurTake : cur.take (4 + k) =
      fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) := by
    dsimp only [cur]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hcurDrop : cur.drop (4 + k) = fixedBs.drop (4 + k) := by
    dsimp only [cur]
    rw [List.drop_append, hprefLen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append]
  have hcurDrop1 : cur.drop (4 + k + 1) = fixedBs.drop (4 + (k + 1)) := by
    rw [show 4 + k + 1 = (4 + k) + 1 from rfl, ← List.drop_drop, hcurDrop, List.drop_drop,
      show 4 + k + 1 = 4 + (k + 1) by omega]
  have hcurAt : cur.getD (4 + k) 0 = fixedBs.getD (4 + k) 0 := by
    have hlt : 4 + k < cur.length := by
      dsimp only [cur]; simp [hf]; omega
    have hltf : 4 + k < fixedBs.length := by omega
    rw [list_getD_eq_getElem _ _ _ hlt, list_getD_eq_getElem _ _ _ hltf]
    have hhd : (cur.drop (4 + k))[0]'(by simp [hcurDrop, hf]; omega) = cur[4 + k]'hlt := by
      simp
    have hhd2 : (fixedBs.drop (4 + k))[0]'(by simp [hf]; omega) = fixedBs[4 + k]'hltf := by
      simp
    rw [← hhd, ← hhd2]
    congr 1
  rw [hcurTake, hcurDrop1, hcurAt]
  dsimp only [next]
  rw [List.range_succ, List.map_append, List.map_singleton]
  simp only [List.append_assoc]

private theorem nonce_xor_final (fixedBs : List UInt8) (seq : UInt64) (hf : fixedBs.length = 12) :
    fixedBs.take 4 ++
      (List.range 8).map (fun j => fixedBs.getD (4 + j) 0 ^^^ (Tls13.u64ToBEBytes seq).getD j 0) ++
      fixedBs.drop 12 =
    Tls13.tls13RecordNonce fixedBs seq := by
  have hdrop : fixedBs.drop 12 = [] := List.drop_eq_nil_of_le (by omega)
  rw [hdrop, List.append_nil]
  have hseqLen : (Tls13.u64ToBEBytes seq).length = 8 := by rfl
  have hlenR : (Tls13.tls13RecordNonce fixedBs seq).length = 12 :=
    Tls13.tls13RecordNonce_length fixedBs seq hf
  have hlenL : (fixedBs.take 4 ++
      (List.range 8).map
        (fun j => fixedBs.getD (4 + j) 0 ^^^ (Tls13.u64ToBEBytes seq).getD j 0)).length = 12 := by
    simp [hf]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi12 : i < 12 := by omega
  have hpad : (List.replicate 4 (0 : UInt8) ++ Tls13.u64ToBEBytes seq).length = 12 := by
    simp [hseqLen]
  have hzip : (Tls13.tls13RecordNonce fixedBs seq)[i]'hi2 =
      fixedBs[i]'(by omega) ^^^
        (List.replicate 4 (0 : UInt8) ++ Tls13.u64ToBEBytes seq)[i]'(by omega) :=
    xorBytes_getElem fixedBs (List.replicate 4 0 ++ Tls13.u64ToBEBytes seq) i
      (by omega) (by omega) hi2
  rw [hzip]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by simp [hf]; omega), List.getElem_take]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact UInt8.xor_zero.symm
  · have hi4 : 4 ≤ i := by omega
    have hidx : i - 4 < 8 := by omega
    rw [List.getElem_append_right (by simp [hf]; omega)]
    simp only [List.length_take, hf, show min 4 12 = 4 from rfl, List.getElem_map,
      List.getElem_range]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    have h1 : fixedBs.getD (4 + (i - 4)) 0 = fixedBs[i]'(by omega) := by
      rw [show 4 + (i - 4) = i by omega, list_getD_eq_getElem _ _ _ (by omega)]
    have h2 : (Tls13.u64ToBEBytes seq).getD (i - 4) 0 =
        (Tls13.u64ToBEBytes seq)[i - 4]'(by omega) :=
      list_getD_eq_getElem _ _ _ (by omega)
    rw [h1, h2]

private theorem sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
  have hmrD : mr.inter roMem = ∅ := by
    rw [← hu] at hdisj
    rw [eq_empty_iff_forall_not_mem] at hdisj ⊢
    intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    exact hdisj k
      (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inr hk.1, hk.2⟩)
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml, ⟨hmr, hmrD⟩⟩

private theorem replicate_add_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem bytes_inter_ro_of_same_len {p : BitVec 64} {bs1 bs2 : List UInt8}
    {R : Mem 64 → Prop} {roMem m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length)
    (h1 : (bytes p bs1 ⋆ R) m1) (hd1 : m1.inter roMem = ∅)
    (h2 : (bytes p bs2 ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m2) :
    m2.inter roMem = ∅ ∧ (bytes p bs2 ⋆ R) m2 := by
  obtain ⟨ml1, _, hu1, _, hml1, _⟩ := sep_iff.mp h1
  obtain ⟨ml2, mr2, hu2, hd2, hml2, hmr2, hmr2D⟩ := sep_iff.mp h2
  dsimp only [bytes] at hml1 hml2
  have hd : m2.inter roMem = ∅ := by
    rw [← hu1, ← hml1] at hd1; rw [← hu2, ← hml2]
    rw [eq_empty_iff_forall_not_mem] at hd1 hmr2D ⊢
    intro k hk; rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
    rcases hk.1 with hkl | hkr
    · have hk1 : k ∈ bs1.At p := by rwa [mem_At_iff, ← hlen, ← mem_At_iff] at hkl
      exact hd1 k
        (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inl hk1, hk.2⟩)
    · exact hmr2D k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkr, hk.2⟩)
  exact ⟨hd, sep_iff.mpr ⟨ml2, mr2, hu2, hd2, hml2, hmr2⟩⟩

/-! ## 3. Leaf Functional Proofs (`rec_zero_aead_ctx`, `rec_buffers_alias`, `rec_build_nonce`) -/

public section

/-- `rec_zero_aead_ctx(actx)` zeroes every active field of `SSL_AEAD_CTX` (`608` B). -/
public theorem rec_zero_aead_ctx_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, recZeroAeadCtxSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_zero_aead_ctx_body xs m Q X := by
  rintro ⟨actxPtr, ⟨⟩⟩ m Q X ⟨actx, R, hm, hQ⟩
  dsimp only [Func.wpRoInd, rec_zero_aead_ctx_body]
  sym =>
    fsteps_nogrp
    fcall! hZero
    ftactic =>
      simp only [sext0_mul8_add, show (560 : BitVec 64).toNat = 560 from rfl,
        show (24 : Nat) + 560 = 584 from rfl, replicate_8n_eq_c0Arr_u64 70,
        SSL_AEAD_CTX.set_ctx_state_toBytes] at hm
    fsteps_nogrp
    fcall! hZero
    ftactic =>
      simp only [sext0_add, show (12 : BitVec 64).toNat = 12 from rfl,
        show (592 : Nat) + 12 = 604 from rfl, replicate_n_eq_c0Arr_u8 12,
        SSL_AEAD_CTX.set_fixed_nonce_toBytes] at hm
    fsteps_nogrp
    fframe

/-- `rec_buffers_alias(a, a_len, b, b_len)` returns `1` iff `[a, a+a_len)` and `[b, b+b_len)`
overlap (overflow-safe unsigned arithmetic, without touching memory). -/
public theorem rec_buffers_alias_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, recBuffersAliasSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_buffers_alias_body xs m Q X := by
  rintro ⟨a, aLen, b, bLen, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wpRoInd, rec_buffers_alias_body, recBuffersAliasSpec, recBuffersAlias] at hQ ⊢
  by_cases h1 : aLen = 0#64
  · subst h1; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hQ
    sym => fsteps_nogrp
  · have h1b : (aLen == 0#64) = false := beq_false_of_ne h1
    by_cases h2 : bLen = 0#64
    · subst h2; simp only [h1b, beq_self_eq_true, Bool.or_true, ↓reduceIte] at hQ
      sym => fsteps_nogrp
    · have h2b : (bLen == 0#64) = false := beq_false_of_ne h2
      simp only [h1b, h2b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hQ
      by_cases h3 : a = b
      · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at hQ
        sym => fsteps_nogrp
      · have h3b : (a == b) = false := beq_false_of_ne h3
        simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hQ
        by_cases h4 : a.ult b
        · simp only [h4, ↓reduceIte] at hQ
          by_cases h5 : (b - a).ult aLen
          · simp only [h5, ↓reduceIte] at hQ
            sym => fsteps_nogrp
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hQ
            sym => fsteps_nogrp
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hQ
          by_cases h5 : (a - b).ult bLen
          · simp only [h5, ↓reduceIte] at hQ
            sym => fsteps_nogrp
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hQ
            sym => fsteps_nogrp

/-- For non-wrapping buffers, `recBuffersAlias` is equivalent to standard interval overlap
`a < b + bLen ∧ b < a + aLen` with non-empty lengths. -/
public theorem recBuffersAlias_iff_overlap (a aLen b bLen : BitVec 64)
    (ha : a.toNat + aLen.toNat ≤ 2 ^ 64) (hb : b.toNat + bLen.toNat ≤ 2 ^ 64) :
    recBuffersAlias a aLen b bLen = true ↔
      (0 < aLen.toNat ∧ 0 < bLen.toNat ∧
        a.toNat < b.toNat + bLen.toNat ∧ b.toNat < a.toNat + aLen.toNat) := by
  dsimp only [recBuffersAlias]
  by_cases haz : aLen == 0#64
  · simp [haz]; intro h; have : aLen = 0#64 := eq_of_beq haz; subst this; simp at h
  · by_cases hbz : bLen == 0#64
    · simp [haz, hbz]; intro _ h; have : bLen = 0#64 := eq_of_beq hbz; subst this; simp at h
    · have haPos : 0 < aLen.toNat := Nat.pos_of_ne_zero fun h =>
        haz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hbPos : 0 < bLen.toNat := Nat.pos_of_ne_zero fun h =>
        hbz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      simp only [haz, hbz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hab : a == b
      · have heq : a = b := eq_of_beq hab
        subst heq; simp; omega
      · have hne : a.toNat ≠ b.toNat := fun h => hab (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
        simp only [hab, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.ult b
        · have hltN : a.toNat < b.toNat := by simpa [BitVec.ult] using hlt
          rw [ite_eq_left hlt]
          simp only [BitVec.ult, decide_eq_true_eq]
          have hsub : (b - a).toNat = b.toNat - a.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hltN))]
          rw [hsub]; omega
        · have hgtN : b.toNat < a.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
          rw [ite_eq_right hlt]
          simp only [BitVec.ult, decide_eq_true_eq]
          have hsub : (a - b).toNat = a.toNat - b.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hgtN))]
          rw [hsub]; omega

/-- Disjoint separation-logic buffers (`bytes a aBs ⋆ bytes b bBs`) never alias according to
`recBuffersAlias` (unconditionally, even without non-wrapping bounds). -/
public theorem recBuffersAlias_false_of_sep {a aLen b bLen : BitVec 64}
    {aBs bBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (haL : aBs.length = aLen.toNat) (hbL : bBs.length = bLen.toNat)
    (hm : (bytes a aBs ⋆ bytes b bBs ⋆ R) m) :
    recBuffersAlias a aLen b bLen = false := by
  dsimp only [recBuffersAlias]
  by_cases haz : aLen == 0#64
  · simp [haz]
  · by_cases hbz : bLen == 0#64
    · simp [haz, hbz]
    · have haPos : 0 < aLen.toNat := Nat.pos_of_ne_zero fun h =>
        haz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hbPos : 0 < bLen.toNat := Nat.pos_of_ne_zero fun h =>
        hbz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      obtain ⟨mab, _, _, _, hmab, _⟩ := sep_iff.mp hm
      obtain ⟨ma, mb, _, hdisjAB, hma, hmb⟩ := sep_iff.mp hmab
      dsimp only [bytes] at hma hmb
      have noOverlap : ∀ k, k ∈ aBs.At a → k ∈ bBs.At b → False := fun k hka hkb => by
        rw [← hma, ← hmb] at hdisjAB; rw [eq_empty_iff_forall_not_mem] at hdisjAB
        exact hdisjAB k (by rw [inter_eq, mem_inter_iff]; exact ⟨hka, hkb⟩)
      have hself : ∀ {p : BitVec 64} {xs : List UInt8}, 0 < xs.length → p ∈ xs.At p :=
        fun h => by rw [mem_At_iff]; exact ⟨0, h, by simp⟩
      have hdiff : ∀ {p q : BitVec 64} {xs : List UInt8},
          (q - p).toNat < xs.length → q ∈ xs.At p := fun {p q xs} h => by
        rw [mem_At_iff]; refine ⟨(q - p).toNat, h, ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      simp only [haz, hbz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hab : a == b
      · have heq : a = b := eq_of_beq hab
        exact False.elim (noOverlap a (hself (by omega)) (heq ▸ hself (by omega)))
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.ult b
        · simp only [hlt, ↓reduceIte]
          cases hsubB : (b - a).ult aLen with
          | false => rfl
          | true =>
            have hsub : (b - a).toNat < aLen.toNat := by simpa [BitVec.ult] using hsubB
            exact False.elim (noOverlap b (hdiff (by omega)) (hself (by omega)))
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          cases hsubB : (a - b).ult bLen with
          | false => rfl
          | true =>
            have hsub : (a - b).toNat < bLen.toNat := by simpa [BitVec.ult] using hsubB
            exact False.elim (noOverlap a (hself (by omega)) (hdiff (by omega)))

/-- `rec_build_nonce(nonce12, fixed12, seq)` computes the RFC 8446 §5.3 per-record nonce
`Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)` (`12` B XOR with big-endian `seq`). -/
public theorem rec_build_nonce_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hStoreU64 : Γ.Has "bssl_store_u64_be" bsslStoreU64BeSpec) :
    ∀ xs m Q X, recBuildNonceSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ rec_build_nonce_body xs m Q X := by
  rintro ⟨noncePtr, fixedPtr, seq, ⟨⟩⟩ m Q X ⟨oldNonce, fixedBs, R, hnoL, hfxL, hm, hQ⟩
  dsimp only [Func.wpRoInd, rec_build_nonce_body]
  let seqBs := Tls13.u64ToBEBytes (UInt64.ofBitVec seq)
  have hseqL : seqBs.length = 8 := rfl
  sym =>
    fcall! hMemcpy
    ftactic =>
      refine FC.Head.head_wpRoInd_stackalloc hm ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
      intro p seg _ hsegL _ mAll hmAll done hdone
      sym =>
        fsteps_nogrp
        fcall! hStoreU64
        fsteps_nogrp
        ftactic =>
          refine wpRoInd_loop1 (ts := [i64])
            (fun n (xs : Tup Val [i64]) ml =>
              let i := xs.1
              i.toNat ≤ 8 ∧ n = 8 - i.toNat ∧
              let cur := fixedBs.take 4 ++
                (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
                fixedBs.drop (4 + i.toNat)
              (bytes noncePtr cur ⋆ bytes fixedPtr fixedBs ⋆ bytes p seqBs ⋆ R) ml)
            ?_ ?_
          · intro J n ⟨i, ⟨⟩⟩ ml ih ⟨hiLe, hn, hml⟩
            dsimp only at hiLe hn hml
            let cur := fixedBs.take 4 ++
              (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
              fixedBs.drop (4 + i.toNat)
            have hcurL : cur.length = 12 := by dsimp only [cur]; simp [hfxL]; omega
            dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
              lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
            constructor
            · intro hltB
              have hiLt : i.toNat < 8 := by
                have hltB' : BitVec.ult i 8#64 = true := hltB
                simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hltB'; omega
              have haddr1 : noncePtr + (4#64 + i) = noncePtr + BitVec.ofNat 64 (4 + i.toNat) :=
                congrArg (noncePtr + ·) (BitVec.eq_of_toNat_eq (by wnf; omega))
              have haddr2 : p + i = p + BitVec.ofNat 64 i.toNat := by simp
              have hb1 : loadVal (roLoadMem ro.mem ml) i8 (noncePtr + (4#64 + i)) =
                  some (cur.getD (4 + i.toNat) 0).toBitVec :=
                loadVal_roLoadMem_of_mem (bytes_load_u8 (by omega) (by omega) haddr1 (by framecalc))
              have hb2 : loadVal (roLoadMem ro.mem ml) i8 (p + i) =
                  some (seqBs.getD i.toNat 0).toBitVec :=
                loadVal_roLoadMem_of_mem (bytes_load_u8 (by omega) (by omega) haddr2 (by framecalc))
              refine ⟨(cur.getD (4 + i.toNat) 0).toBitVec, hb1,
                (seqBs.getD i.toNat 0).toBitVec, hb2, ?_⟩
              let xByte : BitVec 8 :=
                (cur.getD (4 + i.toNat) 0).toBitVec ^^^ (seqBs.getD i.toNat 0).toBitVec
              have hxor : BitVec.setWidth 8
                  (BitVec.setWidth 32 (cur.getD (4 + i.toNat) 0).toBitVec ^^^
                   BitVec.setWidth 32 (seqBs.getD i.toNat 0).toBitVec) = xByte :=
                xor_byte_zext_trunc _ _
              obtain ⟨hst, hmSt⟩ := bytes_store_u8 xByte (by omega) (by omega) haddr1
                (by framecalc :
                  (bytes noncePtr cur ⋆ (bytes fixedPtr fixedBs ⋆ bytes p seqBs ⋆ R)) ml)
              refine ⟨hst, ?_⟩
              dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
                i8, i32, i64]
              rw [hxor]
              have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
                wnf; omega
              apply ih (8 - (i.toNat + 1)) (i + BitVec.signExtend 64 (1 : BitVec 32), ())
                (storeMem ml i8 (noncePtr + (4#64 + i)) xByte) (by omega)
              dsimp only
              refine ⟨by omega, by rw [hi1], ?_⟩
              rw [hi1]
              have hnext := nonce_xor_step fixedBs seqBs i.toNat hfxL hseqL hiLt
              have hxU8 : UInt8.ofBitVec xByte =
                  cur.getD (4 + i.toNat) 0 ^^^ seqBs.getD i.toNat 0 := by
                dsimp only [xByte]; simp [UInt8.ofBitVec_xor]
              rw [hxU8, hnext] at hmSt
              fperm hmSt
            · intro hgeB
              have hgeB' : BitVec.ult i 8#64 = false := hgeB
              have hi8 : i.toNat = 8 := by
                simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hgeB'; omega
              rw [hi8, show (4 : Nat) + 8 = 12 from rfl,
                nonce_xor_final fixedBs (UInt64.ofBitVec seq) hfxL] at hml
              apply hdone
              obtain ⟨m_out, hsep⟩ : ∃ m_out, (Eq m_out ⋆ region p 8) ml ∧
                  (bytes noncePtr (Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)) ⋆
                    bytes fixedPtr fixedBs ⋆ R) m_out := by
                have hml' : ((bytes noncePtr
                    (Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)) ⋆
                    bytes fixedPtr fixedBs ⋆ R) ⋆ region p 8) ml := by framecalc
                obtain ⟨m_out, mp, hu, hd, hmo, hmp⟩ := sep_iff.mp hml'
                exact ⟨m_out, sep_iff.mpr ⟨m_out, mp, hu, hd, rfl, hmp⟩, hmo⟩
              exact ⟨m_out, hsep.1, hQ m_out hsep.2⟩
          · intro J hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                apply hJ 8 (BitVec.signExtend 64 (0 : BitVec 32), ()) _
                have hz : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := by decide
                dsimp only
                refine ⟨by omega, by omega, ?_⟩
                rw [hz]
                simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
                  List.take_append_drop]
                framecalc

end

/-! ## 4. `rec_build_nonce` Constant-Time Proof (`Func.IsSmoothCTAlloc`) -/

public section

/-- Exact public leakage trace for the 8-iteration XOR loop inside `rec_build_nonce`. -/
@[expose] public def recBuildNonceLoopLeak (noncePtr seqBePtr : BitVec 64) :
    Nat → CT.LeakTrace
  | 0 => [CT.LeakEvent.branch false]
  | k + 1 =>
      let idx : BitVec 64 := BitVec.ofNat 64 (7 - k)
      [ CT.LeakEvent.branch true,
        CT.LeakEvent.load i8 (noncePtr + (4#64 + idx)),
        CT.LeakEvent.load i8 (seqBePtr + idx),
        CT.LeakEvent.store i8 (noncePtr + (4#64 + idx)) ] ++
      recBuildNonceLoopLeak noncePtr seqBePtr k

/-- Exact public leakage trace for `rec_build_nonce(noncePtr, fixedPtr, seq)` given `1` stack
allocation `seqBePtr`, strictly independent of secret `fixedBs` and `seq`. -/
@[expose] public def recBuildNonceLeak
    (copyLeak : BitVec 64 → BitVec 64 → CT.LeakTrace)
    (store64Leak : BitVec 64 → CT.LeakTrace)
    (pub : BitVec 64 × BitVec 64) : List (BitVec 64) → CT.LeakTrace
  | [seqBePtr] =>
      [CT.LeakEvent.call "bssl_memcpy_u8"] ++ copyLeak pub.1 pub.2 ++
      [CT.LeakEvent.store i64 seqBePtr, CT.LeakEvent.call "bssl_store_u64_be"] ++
      store64Leak seqBePtr ++ recBuildNonceLoopLeak pub.1 seqBePtr 8 ++ [CT.LeakEvent.retFn]
  | _ => []

/-- `rec_build_nonce_ct`: `Func.IsSmoothCTAlloc` proof that `rec_build_nonce` computes
`Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)` while leaking ONLY public pointers
`(noncePtr, fixedPtr, seqBePtr)` — strictly independent of secret `fixedBs` and `seq`! -/
public theorem rec_build_nonce_ct (Γ : WpEnvG CT.AllocWorld)
    (copyLeak : BitVec 64 → BitVec 64 → CT.LeakTrace)
    (store64Leak : BitVec 64 → CT.LeakTrace)
    (hMemcpy : ∀ noncePtr fixedPtr oldNonce fixedBs R m tr bs Q X,
      oldNonce.length = 12 → fixedBs.length = 12 →
      (bytes noncePtr oldNonce ⋆ bytes fixedPtr fixedBs ⋆ R) m →
      (∀ m', (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs ⋆ R) m' →
        Q () m' (tr ++ copyLeak noncePtr fixedPtr, bs)) →
      Γ.call "bssl_memcpy_u8" [i64, i64, i64] [] (noncePtr, fixedPtr, 12#64, ()) m (tr, bs) Q X)
    (hStore64 : ∀ p seq old R m tr bs Q X,
      old.length = 8 → (bytes p old ⋆ R) m →
      (∀ m', (bytes p (Tls13.u64ToBEBytes (UInt64.ofBitVec seq)) ⋆ R) m' →
        Q () m' (tr ++ store64Leak p, bs)) →
      Γ.call "bssl_store_u64_be" [i64, i64] [] (p, seq, ()) m (tr, bs) Q X) :
    Func.IsSmoothCTAlloc .portable Γ rec_build_nonce_body
      (fun (pub : BitVec 64 × BitVec 64)
           (sec : List UInt8 × List UInt8 × BitVec 64 × Mem 64) =>
        (pub.1, pub.2, sec.2.2.1, ()))
      (fun _ sec => sec.2.2.2)
      (fun pub sec =>
        sec.1.length = 12 ∧ sec.2.1.length = 12 ∧
        (bytes pub.1 sec.1 ⋆ bytes pub.2 sec.2.1) sec.2.2.2)
      (fun pub sec _ m' =>
        (bytes pub.1 (Tls13.tls13RecordNonce sec.2.1 (UInt64.ofBitVec sec.2.2.1)) ⋆
          bytes pub.2 sec.2.1) m')
      (fun _ => 1)
      (recBuildNonceLeak copyLeak store64Leak) := by
  rintro ⟨noncePtr, fixedPtr⟩ ⟨oldNonce, fixedBs, seq, m0⟩ tr₀ bs₀ ⟨hnoL, hfxL, hm0⟩
  dsimp only at hnoL hfxL hm0
  let seqBs := Tls13.u64ToBEBytes (UInt64.ofBitVec seq)
  have hseqL : seqBs.length = 8 := rfl
  dsimp only [Func.wpCtAlloc, Func.wpGen, rec_build_nonce_body]
  change ∃ P E,
    Γ.call "bssl_memcpy_u8" [i64, i64, i64] [] (noncePtr, fixedPtr, 12#64, ()) m0
      (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"], bs₀) P E ∧
    (∀ r m1 w1, P r m1 w1 → wpGen (ObsSem.ctAlloc .portable) Γ _ _ _ m1 w1) ∧
    (∀ g cs ys m1 w1, E g cs ys m1 w1 → False)
  refine ⟨fun _ m1 w1 =>
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs ⋆ emp) m1 ∧
      w1 = ((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr, bs₀),
    fun _ _ _ _ _ => False,
    hMemcpy noncePtr fixedPtr oldNonce fixedBs emp m0
      (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) bs₀ _ _ hnoL hfxL (by framecalc)
      (fun m1 hm1 => ⟨hm1, rfl⟩),
    ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m1 ⟨tr1, bs1⟩ ⟨hm1, hw1⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw1
  refine wpCtAlloc_stackalloc (prof := .portable) (size := 8) (align := 1)
    ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
  intro seqBePtr seg _ hsegL mAll hmAll done hdone
  have hmAllC : (cell64 seqBePtr (BitVec.ofInt 64 (Int.ofBytes seg)) ⋆
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) mAll := by
    have h1 : (bytes seqBePtr seg ⋆ (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) mAll := by
      have hm1' : (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs) m1 := by framecalc
      obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hmAll
      exact sep_iff.mpr ⟨mr, ml, (union_comm_of_disjoint mr ml (disjoint_symm hd)).trans hu,
        disjoint_symm hd, hmr, hml ▸ hm1'⟩
    framecalc
  obtain ⟨hs0, hm2⟩ := store_cell64 0#64 hmAllC
  have hzeroAdd : seqBePtr + BitVec.signExtend 64 (0 : BitVec 32) = seqBePtr := by simp
  have hm2b : (bytes seqBePtr (Int.toBytes 8 (0#64).toInt) ⋆
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) (storeMem mAll i64 seqBePtr 0#64) := by
    framecalc
  change storeOk mAll i64 seqBePtr ∧
    wpGen (ObsSem.ctAlloc .portable) Γ _ _ _ (storeMem mAll i64 seqBePtr 0#64) _
  refine ⟨hs0, ?_⟩
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _
    (.call (as := [i64, i64]) (bs := []) "bssl_store_u64_be"
      (Arg.var (seqBePtr + BitVec.signExtend 64 (0 : BitVec 32)), Arg.var seq, ()) _) _ _
  rw [hzeroAdd]
  let trPre := (tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"] ++ copyLeak noncePtr fixedPtr ++
    [CT.LeakEvent.store i64 seqBePtr] ++ [CT.LeakEvent.call "bssl_store_u64_be"] ++
    store64Leak seqBePtr)
  refine ⟨fun _ m3 w3 =>
      (bytes seqBePtr seqBs ⋆ (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs)) m3 ∧
      w3 = (((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
        [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
        [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr, bs1 ++ [seqBePtr]),
    fun _ _ _ _ _ => False,
    hStore64 seqBePtr seq (Int.toBytes 8 (0#64).toInt)
      (bytes noncePtr fixedBs ⋆ bytes fixedPtr fixedBs) _ _ _ _ _ (by decide) hm2b
      (fun m3 hm3 => ⟨hm3, rfl⟩),
    ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m3 ⟨tr3, bs3⟩ ⟨hm3, hw3⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw3
  have htr3 : (((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
      [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
      [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr) ++ [] = trPre := by
    dsimp only [trPre]; simp [List.append_assoc]
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _ (.group _ _) m3
    ((((((tr₀ ++ [CT.LeakEvent.call "bssl_memcpy_u8"]) ++ copyLeak noncePtr fixedPtr) ++
      [CT.LeakEvent.store i64 seqBePtr] ++ [] ++ []) ++
      [CT.LeakEvent.call "bssl_store_u64_be"]) ++ store64Leak seqBePtr) ++ [], bs1 ++ [seqBePtr])
  rw [htr3]
  refine wpCtAlloc_loop_group (prof := .portable) (ts := [i64])
    (fun n (xs : Tup Val [i64]) ml w =>
      let i := xs.1
      i.toNat ≤ 8 ∧ n = 8 - i.toNat ∧
      let cur := fixedBs.take 4 ++
        (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
        fixedBs.drop (4 + i.toNat)
      (bytes noncePtr cur ⋆ bytes fixedPtr fixedBs ⋆ bytes seqBePtr seqBs) ml ∧
      w.2 = bs1 ++ [seqBePtr] ∧
      w.1 ++ recBuildNonceLoopLeak noncePtr seqBePtr n =
        trPre ++ recBuildNonceLoopLeak noncePtr seqBePtr 8)
    ?_ ?_
  · intro J n ⟨i, ⟨⟩⟩ ml ⟨trL, bsL⟩ ih ⟨hiLe, hn, hml, hbsL, htrL⟩
    dsimp only at hiLe hn hml hbsL htrL; subst hbsL
    dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
      CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases, OpCode.leakEvents]
    constructor
    · intro hltB; dsimp only [liftCmp, CmpOp.evalBits] at hltB
      have hiLt : i.toNat < 8 := by simpa [BitVec.ult] using hltB
      have hnPos : n = (8 - (i.toNat + 1)) + 1 := by omega
      let cur := fixedBs.take 4 ++
        (List.range i.toNat).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
        fixedBs.drop (4 + i.toNat)
      have hcurL : cur.length = 12 := by dsimp only [cur]; simp [hfxL]; omega
      have haddr1 : noncePtr + (4#64 + i) = noncePtr + BitVec.ofNat 64 (4 + i.toNat) :=
        congrArg (noncePtr + ·) (BitVec.eq_of_toNat_eq (by wnf; omega))
      have hb1 : loadVal ml i8 (noncePtr + (4#64 + i)) = some (cur.getD (4 + i.toNat) 0).toBitVec :=
        bytes_load_u8 (by omega) (by omega) haddr1 (by framecalc)
      have hb2 : loadVal ml i8 (seqBePtr + i) = some (seqBs.getD i.toNat 0).toBitVec :=
        bytes_load_u8 (p := seqBePtr) (by omega) (by omega) (by simp) (by framecalc)
      refine ⟨(cur.getD (4 + i.toNat) 0).toBitVec, hb1, (seqBs.getD i.toNat 0).toBitVec, hb2, ?_⟩
      let xByte : BitVec 8 :=
        (cur.getD (4 + i.toNat) 0).toBitVec ^^^ (seqBs.getD i.toNat 0).toBitVec
      obtain ⟨hst, hmSt⟩ := bytes_store_u8 xByte (by omega) (by omega) haddr1
        (by framecalc : (bytes noncePtr cur ⋆ (bytes fixedPtr fixedBs ⋆ bytes seqBePtr seqBs)) ml)
      refine ⟨hst, ?_⟩
      dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases, OpCode.leakEvents]
      have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by wnf; omega
      rw [xor_byte_zext_trunc]
      apply ih (8 - (i.toNat + 1)) (i + BitVec.signExtend 64 (1 : BitVec 32), ())
        (storeMem ml i8 (noncePtr + (4#64 + i)) xByte) _ (by omega)
      dsimp only; refine ⟨by omega, by rw [hi1], ?_, rfl, ?_⟩
      · rw [hi1]
        have hxU8 : UInt8.ofBitVec xByte = cur.getD (4 + i.toNat) 0 ^^^ seqBs.getD i.toNat 0 := by
          dsimp only [xByte]; simp [UInt8.ofBitVec_xor]
        rw [hxU8, nonce_xor_step fixedBs seqBs i.toNat hfxL hseqL hiLt] at hmSt; fperm hmSt
      · rw [hnPos, recBuildNonceLoopLeak] at htrL
        rw [show BitVec.ofNat 64 (7 - (8 - (i.toNat + 1))) = i from
          BitVec.eq_of_toNat_eq (by simp; omega)] at htrL
        rw [show BitVec.ult i (8 : BitVec 64) = true from hltB]
        simpa [List.append_assoc, List.append_nil] using htrL
    · intro hgeB
      have hi8 : i.toNat = 8 := by
        have h : (i.ult 8#64) = false := hgeB
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega
      have hn0 : n = 0 := by omega
      subst hn0; rw [recBuildNonceLoopLeak] at htrL
      rw [hi8, show (4 : Nat) + 8 = 12 from rfl,
        nonce_xor_final fixedBs (UInt64.ofBitVec seq) hfxL] at hml
      apply hdone
      obtain ⟨mOut, mp, hu, hd, hmOut, hmp⟩ := sep_iff.mp
        (by framecalc : ((bytes noncePtr (Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)) ⋆
          bytes fixedPtr fixedBs) ⋆ region seqBePtr 8) ml)
      refine ⟨mOut, sep_iff.mpr ⟨mOut, mp, hu, hd, rfl, hmp⟩, ?_⟩
      dsimp only [wpGen, vals, Arg.val, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases]
      refine ⟨hmOut, [seqBePtr], rfl, rfl, ?_⟩
      dsimp only [recBuildNonceLeak]
      rw [show (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 i (8 : BitVec 64)) =
        false from hgeB]
      have htrFinal : (trL ++ [CT.LeakEvent.branch false]) ++ [CT.LeakEvent.retFn] =
          trPre ++ recBuildNonceLoopLeak noncePtr seqBePtr 8 ++ [CT.LeakEvent.retFn] := by rw [htrL]
      simpa [trPre, List.append_assoc, List.append_nil] using htrFinal
  · intro J hJ
    apply hJ 8 (BitVec.signExtend 64 (0 : BitVec 32), ()) m3 (trPre, bs1 ++ [seqBePtr])
    dsimp only; refine ⟨by decide, by decide, ?_, rfl, rfl⟩
    rw [show (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 from rfl]
    simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, List.take_append_drop]
    framecalc

end

/-! ## 5. `bssl_aead_ctx_init` & `bssl_aead_ctx_cleanup` Proofs -/

public section

/-- Result `SSL_AEAD_CTX` after successful `bssl_aead_ctx_init`. -/
@[expose] public def initSslAeadCtx (cipherId : BitVec 16) (keyLen : BitVec 64)
    (aeadPtr : BitVec 64) (newSt : C0Arr (BitVec 64) 70) (ivBs : List UInt8)
    (hiv : ivBs.length = 12) (pad : BitVec 56) : SSL_AEAD_CTX :=
  { cipher_id := cipherId
    version := 0x0304#16
    secret_len := BitVec.setWidth 8 keyLen
    fixed_nonce_len := 12#8
    variable_nonce_len := 8#8
    xor_fixed_nonce := 1#8
    seq := 0#64
    ctx := { aead := aeadPtr, state := newSt, tag_len := 16#8, _pad0 := pad }
    fixed_nonce := c0ArrOfBytes ivBs hiv
    _pad0 := 0#32 }

/-- Specification of `bssl_aead_ctx_init(actx, cipher_id, key, key_len, iv, iv_len)`:
validates pointers, `iv_len = 12`, and `cipher_id ∈ {0x1301, 0x1302, 0x1303}`, resolves the
`.data.rel.ro` `EVP_AEAD*` vtable, dispatches `.callInd aead->init`, sets `seq = 0` and
`fixed_nonce = iv` on success, and zeroes `SSL_AEAD_CTX` on failure. -/
@[expose] public def bsslAeadCtxInitSpec (ro : RoState)
    (p128 p256 pCha : BitVec 64) (v128 v256 vCha : EVP_AEAD)
    (initPost : BitVec 16 → BitVec 64 → List UInt8 → BitVec 32 → C0Arr (BitVec 64) 70 → Prop) :
    Spec [i64, i16, i64, i64, i64, i64] [i32] :=
  fun (actxPtr, cipherId, keyPtr, keyLen, ivPtr, ivLen, ()) m Q _ =>
    if actxPtr = 0#64 ∨ keyPtr = 0#64 ∨ ivPtr = 0#64 ∨ ivLen ≠ 12#64 then
      Q (0#32, ()) m
    else
      ∃ (actx : SSL_AEAD_CTX) (keyBs ivBs : List UInt8) (R : Mem 64 → Prop)
        (hivL : ivBs.length = 12),
        keyBs.length = keyLen.toNat ∧
        (Eq (actx.At actxPtr) ⋆ bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R) m ∧
        m.inter ro.mem = ∅ ∧
        (∃ R_ro, (Eq (v128.At p128) ⋆ R_ro) ro.mem) ∧
        (∃ R_ro, (Eq (v256.At p256) ⋆ R_ro) ro.mem) ∧
        (∃ R_ro, (Eq (vCha.At pCha) ⋆ R_ro) ro.mem) ∧
        if cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨ cipherId = 0x1303#16 then
          let aeadPtr :=
            if cipherId = 0x1301#16 then p128
            else if cipherId = 0x1302#16 then p256
            else pCha
          ∀ (rc : BitVec 32) (newSt : C0Arr (BitVec 64) 70) (m' : Mem 64),
            initPost cipherId keyLen keyBs rc newSt →
            (if rc = 0#32 then
               (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆
                 bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R) m' → Q (0#32, ()) m'
             else
               (Eq ((initSslAeadCtx cipherId keyLen aeadPtr newSt ivBs hivL
                     actx.ctx._pad0).At actxPtr) ⋆
                 bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R) m' → Q (1#32, ()) m')
        else
          ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆
            bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R) m' → Q (0#32, ()) m'

/-- `bssl_aead_ctx_init(actx, cipher_id, key, key_len, iv, iv_len)` validates inputs, dispatches
`.callInd aead->init`, populates `SSL_AEAD_CTX` (`seq = 0`, `fixed_nonce = iv`), and zeroes `actx`
on any post-zeroization failure (`Func.wpRoInd`). -/
public theorem bssl_aead_ctx_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p128 p256 pCha : BitVec 64) (v128 v256 vCha : EVP_AEAD)
    (initPost : BitVec 16 → BitVec 64 → List UInt8 → BitVec 32 → C0Arr (BitVec 64) 70 → Prop)
    (hZeroCtx : Γ.Has "rec_zero_aead_ctx" recZeroAeadCtxSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (h128 : Γ.Has "bssl_evp_aead_aes128_gcm" (constPtrSpec p128))
    (h256 : Γ.Has "bssl_evp_aead_aes256_gcm" (constPtrSpec p256))
    (hCha : Γ.Has "bssl_evp_aead_chacha20_poly1305" (constPtrSpec pCha))
    (hInit128 : ∀ xs m Q X, aeadInitSpec (initPost 0x1301#16) xs m Q X →
      Ψ v128.init [i64, i64, i64, i64] [i32] xs m Q X)
    (hInit256 : ∀ xs m Q X, aeadInitSpec (initPost 0x1302#16) xs m Q X →
      Ψ v256.init [i64, i64, i64, i64] [i32] xs m Q X)
    (hInitCha : ∀ xs m Q X, aeadInitSpec (initPost 0x1303#16) xs m Q X →
      Ψ vCha.init [i64, i64, i64, i64] [i32] xs m Q X) :
    ∀ xs m Q X, bsslAeadCtxInitSpec ro p128 p256 pCha v128 v256 vCha initPost xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_ctx_init_body xs m Q X := by
  rintro ⟨actxPtr, cipherId, keyPtr, keyLen, ivPtr, ivLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_ctx_init_body, bsslAeadCtxInitSpec] at hspec ⊢
  by_cases hbad : actxPtr = 0#64 ∨ keyPtr = 0#64 ∨ ivPtr = 0#64 ∨ ivLen ≠ 12#64
  · rw [ite_eq_left hbad] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨actx, keyBs, ivBs, R, hivL, hkeyL, hm, hdisj,
      ⟨R128, hro128⟩, ⟨R256, hro256⟩, ⟨RCha, hroCha⟩, hQ⟩
    have hmCarry : (Eq (actx.At actxPtr) ⋆
        (fun mr => (bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R) mr ∧ mr.inter ro.mem = ∅)) m :=
      sep_carry_ro_disj hdisj (by framecalc)
    sym =>
      fsteps_nogrp
      fcall! hZeroCtx using hmCarry
      ftactic =>
        obtain ⟨hdisj1, hm1⟩ := bytes_inter_ro_of_same_len
          (by rw [SSL_AEAD_CTX.toBytes_length, SSL_AEAD_CTX.toBytes_length])
          (by framecalc : (bytes actxPtr actx.toBytes ⋆
            (bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R)) m) hdisj hm
        clear hm
        refine FC.Head.wpRoInd_join_group (ts := [i64])
          (fun (xs : Tup Val [i64]) ml =>
            let aeadPtr := xs.1
            ml.inter ro.mem = ∅ ∧
            (bytes actxPtr (zeroSslAeadCtx actx.ctx._pad0).toBytes ⋆
              (bytes keyPtr keyBs ⋆ bytes ivPtr ivBs ⋆ R)) ml ∧
            (cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨ cipherId = 0x1303#16) ∧
            aeadPtr = (if cipherId = 0x1301#16 then p128
              else if cipherId = 0x1302#16 then p256 else pCha) ∧
            ∃ (aeadV : EVP_AEAD) (R_ro : Mem 64 → Prop),
              (Eq (aeadV.At aeadPtr) ⋆ R_ro) ro.mem ∧
              (∀ ys mu Qu Xu, aeadInitSpec (initPost cipherId) ys mu Qu Xu →
                Ψ aeadV.init [i64, i64, i64, i64] [i32] ys mu Qu Xu))
          ?_ ?_
        · rintro J ⟨aeadPtr, ⟨⟩⟩ ml ⟨hdisjL, hmL, hcidOk, haeadEq, aeadV, R_ro, hroV, hInitV⟩
          rw [ite_eq_left hcidOk] at hQ
          dsimp only at haeadEq hQ
          rw [← haeadEq] at hQ
          sym =>
            fsteps_nogrp
            fcall_ind! hInitV
            ftactic =>
              simp only [sext0_mul8_add, show (24 : Nat) + 560 = 584 from rfl,
                SSL_AEAD_CTX.set_ctx_state_toBytes] at hm
            fsteps_nogrp
            · fcall! hMemcpy
              ftactic =>
                simp only [sext0_add, show (12 : BitVec 64).toNat = 12 from rfl,
                  show (592 : Nat) + 12 = 604 from rfl] at hm
                rw [← c0ArrToBytes_ofBytes ivBs hivL, SSL_AEAD_CTX.set_fixed_nonce_toBytes,
                  c0ArrToBytes_ofBytes ivBs hivL] at hm
              fsteps_nogrp
              ftactic =>
                exact apply_ite_ne hc (hQ _ _ _ ‹initPost cipherId keyLen keyBs _ _›) (by framecalc)
            · fcall! hZeroCtx
              fsteps_nogrp
              ftactic =>
                change (bytes actxPtr (zeroSslAeadCtx actx.ctx._pad0).toBytes ⋆
                  (bytes keyPtr keyBs ⋆ (bytes ivPtr ivBs ⋆ R))) _ at hm
                exact apply_ite_eq (by simpa using hc)
                  (hQ _ _ _ ‹initPost cipherId keyLen keyBs _ _›) (by framecalc)
        · intro J hJ
          sym =>
            fsteps_nogrp
            · fcall! h128
              fsteps_nogrp
              ftactic =>
                have hcid : cipherId = 0x1301#16 := zext16_32_eq (by decide) hc
                subst hcid
                exact ⟨hdisj1, hm1, Or.inl rfl, by simp, v128, R128, hro128, hInit128⟩
            · fcall! h256
              fsteps_nogrp
              ftactic =>
                have hcid : cipherId = 0x1302#16 := zext16_32_eq (by decide) hc
                subst hcid
                exact ⟨hdisj1, hm1, Or.inr (Or.inl rfl), by simp, v256, R256, hro256, hInit256⟩
            · fcall! hCha
              fsteps_nogrp
              ftactic =>
                have hcid : cipherId = 0x1303#16 := zext16_32_eq (by decide) hc
                subst hcid
                exact ⟨hdisj1, hm1, Or.inr (Or.inr rfl), by simp, vCha, RCha, hroCha, hInitCha⟩
            · ftactic =>
                have hne128 : cipherId ≠ 0x1301#16 := by
                  intro heq; subst heq; exact ‹¬BitVec.setWidth 32 _ = 0x1301#32› rfl
                have hne256 : cipherId ≠ 0x1302#16 := by
                  intro heq; subst heq; exact ‹¬BitVec.setWidth 32 _ = 0x1302#32› rfl
                have hneCha : cipherId ≠ 0x1303#16 := by
                  intro heq; subst heq; exact hc rfl
                have hnot : ¬ (cipherId = 0x1301#16 ∨ cipherId = 0x1302#16 ∨
                    cipherId = 0x1303#16) := by
                  intro h; rcases h with rfl | rfl | rfl <;> contradiction
                rw [ite_eq_right hnot] at hQ
                exact hQ _ (by framecalc)

/-- `bssl_aead_ctx_cleanup(actx)` handles both `aead == null` (or `cleanup == null`) and
`aead != null ∧ cleanup != null` (`.callInd aead->cleanup` then zeroes `SSL_AEAD_CTX`). -/
public theorem bssl_aead_ctx_cleanup_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZeroCtx : Γ.Has "rec_zero_aead_ctx" recZeroAeadCtxSpec)
    (hCleanInd : ∀ (fnPtr : BitVec 64), fnPtr ≠ 0#64 →
      ∀ xs m Q X, aeadCleanupSpec xs m Q X → Ψ fnPtr [i64] [] xs m Q X) :
    ∀ xs m Q X, bsslAeadCtxCleanupSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_ctx_cleanup_body xs m Q X := by
  rintro ⟨actxPtr, ⟨⟩⟩ m Q X ⟨actx, R, hm, hroOpt, hQ⟩
  dsimp only [Func.wpRoInd, bssl_aead_ctx_cleanup_body]
  refine FC.Head.wpRoInd_join_group
    (fun () ml => ∃ a1 : SSL_AEAD_CTX, a1.ctx._pad0 = actx.ctx._pad0 ∧
      (Eq (a1.At actxPtr) ⋆ R) ml)
    (by
      rintro _ ⟨⟩ ml ⟨a1, hpad, hml⟩
      sym =>
        fcall! hZeroCtx
        fsteps_nogrp
        ftactic => rw [hpad] at hm; exact hm)
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hne : actx.ctx.aead ≠ 0#64 := by simpa using hc
            obtain ⟨aead, R_ro, hdisj, hro⟩ := hroOpt hne
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hclNe : aead.cleanup ≠ 0#64 := by simpa using hc
                  have hInd := hCleanInd aead.cleanup hclNe
                  sym =>
                    fsteps_nogrp
                    fcall_ind! hInd
                    ftactic =>
                      simp only [sext0_mul8_add, show (24 : Nat) + 560 = 584 from rfl,
                        SSL_AEAD_CTX.set_ctx_state_toBytes] at hm
                    fsteps_nogrp
                    ftactic => exact ⟨actx.set_ctx_state (zeroArrU64 70), rfl, hm⟩
              · ftactic => exact ⟨actx, rfl, hm⟩
        · ftactic => exact ⟨actx, rfl, hm⟩)

#assert_std3 rec_zero_aead_ctx_wp
#assert_std3 rec_buffers_alias_wp
#assert_std3 recBuffersAlias_iff_overlap
#assert_std3 recBuffersAlias_false_of_sep
#assert_std3 rec_build_nonce_wp
#assert_std3 rec_build_nonce_ct
#assert_std3 bssl_aead_ctx_init_wp
#assert_std3 bssl_aead_ctx_cleanup_wp

end

/-! ## 6. Generic Stack Zero-Init Loop & `bssl_tls_seal_record` / `bssl_tls_seal_record_cap` -/

private theorem inter_ro_bytes_same_len {p : BitVec 64} {bs1 bs2 : List UInt8} {roMem : Mem 64}
    (hlen : bs1.length = bs2.length) (hd : (bs1.At p).inter roMem = ∅) :
    (bs2.At p).inter roMem = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk
  rw [inter_eq, mem_inter_iff] at hk
  have hk1 : k ∈ bs1.At p := by
    have := hk.1; rwa [mem_At_iff, ← hlen, ← mem_At_iff] at this
  exact hd k (by rw [inter_eq, mem_inter_iff]; exact ⟨hk1, hk.2⟩)

private theorem inter_ro_sep_intro {P Q : Mem 64 → Prop} {roMem m : Mem 64}
    (hP : ∀ mp, P mp → mp.inter roMem = ∅) (hQ : ∀ mq, Q mq → mq.inter roMem = ∅)
    (hm : (P ⋆ Q) m) : m.inter roMem = ∅ := by
  obtain ⟨mp, mq, hu, _, hmp, hmq⟩ := sep_iff.mp hm
  have hdp := hP mp hmp
  have hdq := hQ mq hmq
  rw [← hu, eq_empty_iff_forall_not_mem]
  rw [eq_empty_iff_forall_not_mem] at hdp hdq
  intro k hk
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  rcases hk.1 with hkl | hkr
  · exact hdp k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkl, hk.2⟩)
  · exact hdq k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkr, hk.2⟩)

private theorem inter_ro_sep_of {P Q : Mem 64 → Prop} {roMem m : Mem 64}
    (hm : (P ⋆ Q) m)
    (hP : ∀ mp, P mp → mp.inter roMem = ∅)
    (hQ : ∀ mq, Q mq → mq.inter roMem = ∅) : m.inter roMem = ∅ :=
  inter_ro_sep_intro hP hQ hm

private theorem inter_ro_sep_elim {P Q : Mem 64 → Prop} {roMem m : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (P ⋆ Q) m) :
    ∃ mp mq, mp.union mq = m ∧ mp.inter mq = ∅ ∧
      P mp ∧ Q mq ∧ mp.inter roMem = ∅ ∧ mq.inter roMem = ∅ := by
  obtain ⟨mp, mq, hu, hdisj, hmp, hmq⟩ := sep_iff.mp hm
  have hdp : mp.inter roMem = ∅ := by
    rw [← hu] at hd; rw [eq_empty_iff_forall_not_mem] at hd ⊢
    intro k hk; rw [inter_eq, mem_inter_iff] at hk
    exact hd k (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inl hk.1, hk.2⟩)
  have hdq : mq.inter roMem = ∅ := by
    rw [← hu] at hd; rw [eq_empty_iff_forall_not_mem] at hd ⊢
    intro k hk; rw [inter_eq, mem_inter_iff] at hk
    exact hd k (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inr hk.1, hk.2⟩)
  exact ⟨mp, mq, hu, hdisj, hmp, hmq, hdp, hdq⟩

private theorem unwind_stack {P : Mem 64 → Prop} {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : (P ⋆ region p n) m) : ∃ m', (Eq m' ⋆ region p n) m ∧ P m' := by
  obtain ⟨m', mp, hu, hd, hm', hmp⟩ := sep_iff.mp hm
  exact ⟨m', sep_iff.mpr ⟨m', mp, hu, hd, rfl, hmp⟩, hm'⟩

private theorem unwind_step {P : Mem 64 → Prop} {p : BitVec 64} {n : Nat} {m : Mem 64}
    {K : Mem 64 → Prop} (hm : (P ⋆ region p n) m) (hk : ∀ m', P m' → K m') :
    ∃ m', (Eq m' ⋆ region p n) m ∧ K m' := by
  obtain ⟨m', hm', hp⟩ := unwind_stack hm
  exact ⟨m', hm', hk m' hp⟩

private def withRoDisj (R : Mem 64 → Prop) (roMem : Mem 64) : Mem 64 → Prop :=
  fun mr => R mr ∧ mr.inter roMem = ∅

private theorem sep_drop_ro_perm {P Q R : Mem 64 → Prop} {roMem : Mem 64} {m : Mem 64}
    (hm : (P ⋆ withRoDisj R roMem) m) (hperm : (P ⋆ R) m → Q m) : Q m := by
  obtain ⟨mp, mr, hu, hd, hmp, hmr⟩ := sep_iff.mp hm
  exact hperm (sep_iff.mpr ⟨mp, mr, hu, hd, hmp, hmr.1⟩)

private theorem sep_carry_ro_disj_w {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hd : m.inter roMem = ∅) (hm : (P ⋆ R) m) : (P ⋆ withRoDisj R roMem) m :=
  sep_carry_ro_disj hd hm

private theorem seal_hSealOk (c : Tls13Cipher) (key : List UInt8) (actx : SSL_AEAD_CTX)
    (ptBs : List UInt8) (ctypeAndPad ptLen : BitVec 64)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (hptL : ptBs.length = ptLen.toNat) (hptLe : ptLen.toNat ≤ 16384)
    (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat) :
    Spec.tlsRecordSealBssl c ⟨key, c0ArrToByteList actx.fixed_nonce⟩ (UInt64.ofBitVec actx.seq)
      ptBs (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)))
      (ctypeAndPad >>> 8).toNat =
      .ok (Tls13.tls13RecordSeal c ⟨key, c0ArrToByteList actx.fixed_nonce⟩
        (UInt64.ofBitVec actx.seq) ptBs
        (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)))
        (ctypeAndPad >>> 8).toNat) := by
  dsimp only [Spec.tlsRecordSealBssl]
  have hseqB : (UInt64.ofBitVec actx.seq == UInt64.ofNat (2 ^ 64 - 1)) = false :=
    beq_false_of_ne (fun h => hseqNe (congrArg UInt64.toBitVec h))
  have hctB : (UInt8.ofBitVec (BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)) == 0) = false :=
    beq_false_of_ne (fun h => hctNe (congrArg UInt8.toBitVec h))
  have hlenB : ¬ (ptBs.length + 1 + (ctypeAndPad >>> 8).toNat > Spec.tls13MaxInnerPlainLen) := by
    dsimp only [Spec.tls13MaxInnerPlainLen]; omega
  rw [ite_eq_right (by rw [hseqB]; decide), ite_eq_right (by rw [hctB]; decide),
    ite_eq_right hlenB]

private theorem seal_hdBase {actx : SSL_AEAD_CTX} {actxPtr ptPtr outRecPtr outLenPtr : BitVec 64}
    {ptBs outOld : List UInt8} {oldLen : BitVec 64} {R : Mem 64 → Prop} {m roMem : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (hm : (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outOld ⋆
      cell64 outLenPtr oldLen ⋆ R) m) :
    (actx.toBytes.At actxPtr).inter roMem = ∅ ∧ (ptBs.At ptPtr).inter roMem = ∅ ∧
    (outOld.At outRecPtr).inter roMem = ∅ ∧
    ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (Eq (actx.At actxPtr) ⋆ (bytes ptPtr ptBs ⋆
        bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆ R)) m)
    dsimp only [SSL_AEAD_CTX.At] at hmp; exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (bytes ptPtr ptBs ⋆ (Eq (actx.At actxPtr) ⋆
        bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (bytes outRecPtr outOld ⋆ (Eq (actx.At actxPtr) ⋆
        bytes ptPtr ptBs ⋆ cell64 outLenPtr oldLen ⋆ R)) m)
    exact hmp ▸ hdp
  · obtain ⟨_, _, _, _, hmp, _, hdp, _⟩ := inter_ro_sep_elim hdisj
      (by framecalc : (cell64 outLenPtr oldLen ⋆ (Eq (actx.At actxPtr) ⋆
        bytes ptPtr ptBs ⋆ bytes outRecPtr outOld ⋆ R)) m)
    rw [cell64_eq_bytes] at hmp; exact hmp ▸ hdp

private theorem bytes_nil_eq_emp (p : BitVec 64) : bytes p [] = emp := by
  funext m; apply propext; rw [emp_iff]; dsimp only [bytes]
  rw [list_At_nil_eq_empty]; exact eq_comm

private theorem repack_mem {P : Mem 64 → Prop} (Q : Mem 64 → Prop) {m : Mem 64}
    (hm : P m) (h : P m → Q m) : Q m := h hm

private theorem bytes_append_eq (p : BitVec 64) (xs ys : List UInt8)
    (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 xs.length) ys) = bytes p (xs ++ ys) :=
  (Mem.At_append_sep xs ys p hfit).symm

private theorem ssl_aead_ctx_split_state (actx : SSL_AEAD_CTX) (p : BitVec 64) :
    Eq (actx.At p) =
      (bytes p (actx.toBytes.take 24) ⋆
        (bytes (p + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
          bytes (p + 584#64) (actx.toBytes.drop 584))) := by
  have hlen : actx.toBytes.length = 608 := SSL_AEAD_CTX.toBytes_length actx
  have hst := SSL_AEAD_CTX.slice_ctx_state actx
  have hstL : (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state).length = 560 := by
    rw [← hst]; simp [hlen]
  have h1 := bytes_append_eq p (actx.toBytes.take 24) (actx.toBytes.drop 24) (by simp [hlen])
  have h2 := bytes_append_eq (p + 24#64)
    (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) (actx.toBytes.drop 584)
    (by simp [hstL, hlen])
  have ht24 : (actx.toBytes.take 24).length = 24 := by simp [hlen]
  have hadd : p + 24#64 + BitVec.ofNat 64 560 = p + 584#64 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hdrop : c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state ++ actx.toBytes.drop 584 =
      actx.toBytes.drop 24 := by
    rw [← hst]
    have := List.take_append_drop 560 (actx.toBytes.drop 24)
    simpa [List.drop_drop, show 24 + 560 = 584 from rfl] using this
  rw [hstL, hadd, hdrop] at h2
  rw [ht24, ← h2] at h1
  simpa [bytes, SSL_AEAD_CTX.At, List.take_append_drop] using h1.symm

private theorem sext3_toNat : (BitVec.signExtend 64 (3 : BitVec 32)).toNat = 3 := rfl
private theorem sext5_eq : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := rfl

private theorem hdr5_stores_eq (b0 b1 b2 b3 b4 : UInt8) :
    let s1 := Int.toBytes 4 (0#32).toInt ++ List.drop 4 [b0, b1, b2, b3, b4]
    let s2 := List.take 4 s1 ++ Int.toBytes 1 (0#8).toInt ++ List.drop (4 + 1) s1
    let s3 := Int.toBytes 1 (23#8).toInt ++ List.drop 1 s2
    let s4 := List.take 1 s3 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (1 + 1) s3
    let s5 := List.take 2 s4 ++ Int.toBytes 1 (3#8).toInt ++ List.drop (2 + 1) s4
    List.take 3 s5 = [23, 3, 3] ∧ List.drop (3 + 2) s5 = [] := ⟨rfl, rfl⟩

private theorem list_len5_eq {α : Type} {xs : List α} (h : xs.length = 5) :
    ∃ a b c d e, xs = [a, b, c, d, e] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, e, rfl⟩

private theorem ult_zero_false_toNat {x : BitVec 64}
    (h : BitVec.ult (0 : BitVec 64) x = false) : x.toNat = 0 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  omega

private theorem zext8_32_eq_zero (x : BitVec 8) :
    (BitVec.setWidth 32 x = 0#32) ↔ (x = 0#8) := by
  revert x; decide

private theorem neg_zext32_64_80 : -BitVec.setWidth 64 (80 : BitVec 32) = -80#64 := by decide
private theorem neg_zext32_64_22 : -BitVec.setWidth 64 (22 : BitVec 32) = -22#64 := by decide
private theorem neg_zext32_64_50 : -BitVec.setWidth 64 (50 : BitVec 32) = -50#64 := by decide
private theorem neg_zext32_64_70 : -BitVec.setWidth 64 (70 : BitVec 32) = -70#64 := by decide
private theorem neg_zext32_64_20 : -BitVec.setWidth 64 (20 : BitVec 32) = -20#64 := by decide
private theorem neg_zext32_64_51 : -BitVec.setWidth 64 (51 : BitVec 32) = -51#64 := by decide
private theorem neg_zext32_64_10 : -BitVec.setWidth 64 (10 : BitVec 32) = -10#64 := by decide

private theorem encodeU16BE_eq_cbsCbb (n : Nat) :
    Spec.encodeU16BE n = CbsCbb.encodeU16BE n := by
  simp [Spec.encodeU16BE, CbsCbb.encodeU16BE]

public section

/-- Generic `wpRoInd` discharge for C0's `emitZeroMemLoop` byte-zeroing loop (`size > 256`). -/
public theorem wpRoInd_zero_init_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {size : Nat} {seg : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hsize : size < 2 ^ 64) (hlen : seg.length = size)
    (hm : (bytes p seg ⋆ R) m)
    (hk : ∀ m', (bytes p (List.replicate size 0) ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun xs =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool rfl,
                  args := (Arg.var xs.1, Arg.imm (BitVec.ofNat 64 size), ()) } fun c =>
          .jnz (Arg.var c.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p, Arg.var xs.1, ()) } fun a =>
             .store (t := i8) (Arg.imm (0 : BitVec 8)) (Arg.var a.1)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var xs.1, Arg.imm (1 : BitVec 64), ()) } fun nx =>
                .jump Js.1 (Arg.var nx.1, ())))
            k) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), ()))) m := by
  refine wpRoInd_loop1 (ts := [i64])
    (fun n (xs : Tup Val [i64]) ml =>
      let i := xs.1
      i.toNat ≤ size ∧ n = size - i.toNat ∧
      (bytes p (List.replicate i.toNat 0 ++ seg.drop i.toNat) ⋆ R) ml) ?_ ?_
  · intro J n ⟨i, ⟨⟩⟩ ml ih ⟨hiLe, hn, hml⟩
    dsimp only at hiLe hn hml
    dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i8, i64]
    constructor
    · intro hltB
      have hltB' : BitVec.ult i (BitVec.ofNat 64 size) = true := hltB
      have hiLt : i.toNat < size := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsize] at hltB'; exact hltB'
      let cur := List.replicate i.toNat (0 : UInt8) ++ seg.drop i.toNat
      have hcurL : (List.replicate i.toNat (0 : UInt8) ++ seg.drop i.toNat).length = size := by
        simp [hlen]; omega
      have haddr : p + i = p + BitVec.ofNat 64 i.toNat := by simp
      obtain ⟨hst, hmSt⟩ := bytes_store_u8 (0 : BitVec 8) (k := i.toNat) (by omega) (by omega)
        haddr hml
      refine ⟨hst, ?_⟩
      have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by wnf; omega
      apply ih (size - (i.toNat + 1)) (i + (1 : BitVec 64), ())
        (storeMem ml i8 (p + i) (0 : BitVec 8)) (by omega)
      dsimp only
      refine ⟨by omega, by rw [hi1], ?_⟩
      rw [hi1]
      have hstep : cur.take i.toNat ++ [UInt8.ofBitVec (0 : BitVec 8)] ++ cur.drop (i.toNat + 1) =
          List.replicate (i.toNat + 1) 0 ++ seg.drop (i.toNat + 1) := by
        dsimp only [cur]
        have htk : (List.replicate i.toNat (0 : UInt8) ++ seg.drop i.toNat).take i.toNat =
            List.replicate i.toNat 0 := by
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hdr : (List.replicate i.toNat (0 : UInt8) ++ seg.drop i.toNat).drop (i.toNat + 1) =
            seg.drop (i.toNat + 1) := by
          rw [List.drop_append, List.length_replicate,
            List.drop_of_length_le (by simp), List.nil_append, List.drop_drop]
          congr 1; omega
        rw [htk, hdr, List.append_assoc]
        have hrep : List.replicate (i.toNat + 1) (0 : UInt8) =
            List.replicate i.toNat 0 ++ [0] := by
          rw [show i.toNat + 1 = i.toNat + 1 from rfl, List.replicate_succ']
        rw [hrep, List.append_assoc]; rfl
      rw [hstep] at hmSt
      exact hmSt
    · intro hgeB
      have hgeB' : BitVec.ult i (BitVec.ofNat 64 size) = false := hgeB
      have hiEq : i.toNat = size := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsize] at hgeB'; omega
      rw [hiEq, List.drop_eq_nil_of_le (by omega), List.append_nil] at hml
      exact hk ml hml
  · intro J hJ
    dsimp only [wpRoInd, vals, Arg.val]
    apply hJ size ((0 : BitVec 64), ()) m
    dsimp only
    exact ⟨Nat.zero_le _, by simp, by simpa using hm⟩

/-- Specification of `bssl_tls_seal_record(actx, ctype_and_pad, pt, pt_len, out_rec, out_len)`
matching `Spec.tlsRecordSealBssl` across every error alert and success path. -/
@[expose] public def bsslTlsSealRecordSpec (ro : RoState) (c : Tls13Cipher) (key : List UInt8)
    (aead : EVP_AEAD) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q _ =>
    let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
    let padZeros : BitVec 64 := ctypeAndPad >>> 8
    ∃ (actx : SSL_AEAD_CTX) (R_actx : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R_actx) m ∧
      if actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64 then
        Q (-80#64, ()) m
      else if (ptPtr = 0#64 ∧ 0 < ptLen.toNat) ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 then
        Q (-80#64, ()) m
      else if 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat then
        Q (-22#64, ()) m
      else
        let innerLen := ptLen.toNat + 1 + padZeros.toNat
        let totalLen := 5 + innerLen + 16
        if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then
          Q (-80#64, ()) m
        else
          ∃ (R_ro : Mem 64 → Prop) (ptBs outOld : List UInt8) (oldLen : BitVec 64)
            (R : Mem 64 → Prop),
            ptBs.length = ptLen.toNat ∧ outOld.length = totalLen ∧
            (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outOld ⋆
              cell64 outLenPtr oldLen ⋆ R) m ∧
            m.inter ro.mem = ∅ ∧ (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem ∧
            let keys : Tls13TrafficKeys := ⟨key, c0ArrToByteList actx.fixed_nonce⟩
            match Spec.tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
                (UInt8.ofBitVec ctype) padZeros.toNat with
            | .error _ => False
            | .ok sealedRec =>
              (∀ (outFail : List UInt8) (m' : Mem 64),
                outFail.length = totalLen →
                (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outFail ⋆
                  cell64 outLenPtr oldLen ⋆ R) m' →
                Q (-80#64, ()) m') ∧
              (∀ m',
                (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                  bytes outRecPtr sealedRec ⋆ cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
                Q (1#64, ()) m')

/-- Specification of `bssl_tls_seal_record_cap(actx, ctype_and_pad, pt, pt_len, out_rec, out_cap)`
enforcing non-null `out_cap`, record overflow (`-22`), and output buffer capacity (`-80`). -/
@[expose] public def bsslTlsSealRecordCapSpec (ro : RoState) (c : Tls13Cipher) (key : List UInt8)
    (aead : EVP_AEAD) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X =>
    if outCapPtr = 0#64 then
      Q (-80#64, ()) m
    else
      ∃ (outCap : BitVec 64) (R_cap : Mem 64 → Prop),
        (cell64 outCapPtr outCap ⋆ R_cap) m ∧
        let padZeros : BitVec 64 := ctypeAndPad >>> 8
        if 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat then
          Q (-22#64, ()) m
        else if outCap.toNat < 5 + ptLen.toNat + 1 + padZeros.toNat + 16 then
          Q (-80#64, ()) m
        else
          bsslTlsSealRecordSpec ro c key aead
            (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ()) m Q X

private theorem sext64_8_mod64 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
private theorem max_inner_m1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
    BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 = 16384 := by decide

private theorem max_inner_m1_sub (ptLen : BitVec 64) (hle : ptLen.toNat ≤ 16384) :
    (2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 = 16384 - ptLen.toNat := by
  have : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have : BitVec.toNat (16385 : BitVec 64) = 16385 := rfl
  omega

/-- Error-path helper for `bssl_tls_seal_record` (`seq = 2^64-1`, `ctype = 0`, `aead = null`,
null pointers, or inner plaintext overflow `> 16385`). -/
private theorem bssl_tls_seal_record_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outLenPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {R_actx : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hmActx : (Eq (actx.At actxPtr) ⋆ R_actx) m)
    (herr :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      ((actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧ Q (-80#64, ()) m) ∨
      (¬(actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
        ((ptPtr = 0#64 ∧ 0 < ptLen.toNat) ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64) ∧
        Q (-80#64, ()) m) ∨
      (¬(actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64) ∧
        ¬((ptPtr = 0#64 ∧ 0 < ptLen.toNat) ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64) ∧
        (16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat) ∧
        Q (-22#64, ()) m)) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  rcases herr with ⟨h1, hQ⟩ | ⟨h1, h2, hQ⟩ | ⟨h1, h2, h3, hQ⟩
  · sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | (rw [neg_zext32_64_80]; exact hQ)
        | (exfalso; rcases h1 with h | h | h
           · exact ‹¬actx.seq = 0xffffffffffffffff#64› h
           · exact ‹¬BitVec.setWidth 32 ctype = 0#32› ((zext8_32_eq_zero ctype).mpr h)
           · exact ‹¬actx.ctx.aead = 0#64› h)
  · have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h => h1 (Or.inl h)
    have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
      fun h => h1 (Or.inr (Or.inl ((zext8_32_eq_zero ctype).mp h)))
    have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => h1 (Or.inr (Or.inr h))
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first | (rw [neg_zext32_64_80]; exact hQ) | (exfalso; wnf at *; omega)
  · have hseqNe : actx.seq ≠ 0xffffffffffffffff#64 := fun h => h1 (Or.inl h)
    have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
      fun h => h1 (Or.inr (Or.inl ((zext8_32_eq_zero ctype).mp h)))
    have haeadNe : actx.ctx.aead ≠ 0#64 := fun h => h1 (Or.inr (Or.inr h))
    have hptOk : ¬ (ptPtr = 0#64 ∧ 0 < ptLen.toNat) := fun h => h2 (Or.inl h)
    have horNe : outRecPtr ≠ 0#64 := fun h => h2 (Or.inr (Or.inl h))
    have holNe : outLenPtr ≠ 0#64 := fun h => h2 (Or.inr (Or.inr h))
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | (rw [neg_zext32_64_22]; exact hQ)
        | (exfalso
           have h3' : 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat := h3
           simp only [sext64_8_mod64, max_inner_m1] at *
           have hle16 : ptLen.toNat ≤ 16384 := by omega
           simp only [max_inner_m1_sub ptLen hle16] at *
           rcases h3' with h | h <;> omega)

private theorem seal_ct_byte_eq {ptBs : List UInt8} {ptLen : BitVec 64} {ctype : BitVec 8}
    (hptL : ptBs.length = ptLen.toNat) (_hptLe : ptLen.toNat ≤ 16384) :
    (ptBs ++ List.replicate (16385 - ptLen.toNat) 0).take ptLen.toNat ++
      [UInt8.ofBitVec ctype] ++
      (ptBs ++ List.replicate (16385 - ptLen.toNat) 0).drop (ptLen.toNat + 1) =
    ptBs ++ [UInt8.ofBitVec ctype] ++ List.replicate (16385 - (ptLen.toNat + 1)) 0 := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, hptL, List.drop_of_length_le (by omega), List.nil_append,
    show ptLen.toNat + 1 - ptLen.toNat = 1 by omega, List.drop_replicate, Nat.sub_sub]

private theorem seal_hdM8 {roMem m8 : Mem 64} {actx : SSL_AEAD_CTX} {iov : CRYPTO_IOVEC}
    {adPtr iovPtr noncePtr innerBuf actxPtr ptPtr outRecPtr outLenPtr hdrPtr : BitVec 64}
    {segAd segIov segN segIn nonceBs innerPacked ptBs outOld outPostHdr aadBs : List UInt8}
    {oldLen : BitVec 64} {innerLen : Nat} {R : Mem 64 → Prop}
    (hAdL : segAd.length = 16) (hIovL : segIov.length = 24) (hNL : segN.length = 12)
    (hnonceL : nonceBs.length = 12) (hInL : segIn.length = 16385)
    (hpackL : innerPacked.length = innerLen) (h16385 : innerLen ≤ 16385)
    (houtEq : outOld.length = outPostHdr.length) (_haadL : aadBs.length = 5)
    (hdAd : (segAd.At adPtr).inter roMem = ∅) (hdIov : (segIov.At iovPtr).inter roMem = ∅)
    (hdN : (segN.At noncePtr).inter roMem = ∅) (hdIn : (segIn.At innerBuf).inter roMem = ∅)
    (hdHdr : (aadBs.At hdrPtr).inter roMem = ∅)
    (hdBase : (actx.toBytes.At actxPtr).inter roMem = ∅ ∧ (ptBs.At ptPtr).inter roMem = ∅ ∧
      (outOld.At outRecPtr).inter roMem = ∅ ∧
      ((Int.toBytes 8 oldLen.toInt).At outLenPtr).inter roMem = ∅)
    (hm8 : (Eq (iov.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
      bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
      cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ withRoDisj R roMem ⋆
      bytes adPtr segAd) m8) : m8.inter roMem = ∅ := by
  have hm8R : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
      (Eq (iov.At iovPtr) ⋆ (bytes noncePtr nonceBs ⋆
       (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
        (Eq (actx.At actxPtr) ⋆ (bytes ptPtr ptBs ⋆ (bytes outRecPtr outPostHdr ⋆
         (cell64 outLenPtr oldLen ⋆ (bytes hdrPtr aadBs ⋆ withRoDisj R roMem))))))))) m8 := by
    dsimp only [CRYPTO_IVEC.At]; rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]; framecalc using hm8
  exact inter_ro_sep_of hm8R
    (fun _ h => by
      dsimp only [CRYPTO_IVEC.At] at h
      rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL] at h; exact h ▸ hdAd)
    fun _ h => inter_ro_sep_of h
      (fun _ h => by
        dsimp only [CRYPTO_IOVEC.At] at h
        exact h ▸ inter_ro_bytes_same_len (by rw [hIovL, CRYPTO_IOVEC.toBytes_length]) hdIov)
      fun _ h => inter_ro_sep_of h
        (fun _ h => h ▸ inter_ro_bytes_same_len (by rw [hNL, hnonceL]) hdN)
        fun _ h => inter_ro_sep_of h
          (fun _ h => h ▸ inter_ro_bytes_same_len (by simp [hInL, hpackL]; omega) hdIn)
          fun _ h => inter_ro_sep_of h
            (fun _ h => by dsimp only [SSL_AEAD_CTX.At] at h; exact h ▸ hdBase.1)
            fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdBase.2.1)
              fun _ h => inter_ro_sep_of h
                (fun _ h => h ▸ inter_ro_bytes_same_len houtEq hdBase.2.2.1)
                fun _ h => inter_ro_sep_of h
                  (fun _ h => by rw [cell64_eq_bytes] at h; exact h ▸ hdBase.2.2.2)
                  fun _ h => inter_ro_sep_of h (fun _ h => h ▸ hdHdr) (fun _ h => h.2)

private theorem seal_post_seal_pack {roMem m9 : Mem 64} {actx : SSL_AEAD_CTX}
    {iovV : CRYPTO_IOVEC} {adV : CRYPTO_IVEC}
    {actxPtr iovPtr adPtr innerBuf outRecPtr noncePtr hdrPtr ptPtr outLenPtr : BitVec 64}
    {innerPacked outBs nonceBs aadBs ptBs : List UInt8} {oldLen : BitVec 64} {innerLen : Nat}
    {R : Mem 64 → Prop} (hiovIn : iovV.in = innerBuf) (hiovOut : iovV.out = outRecPtr + 5#64)
    (hadIn : adV.in = hdrPtr) (haadL : aadBs.length = 5)
    (hfit : aadBs.length + outBs.length ≤ 2 ^ 64)
    (hm9 : (bytes (actxPtr + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
      Eq (iovV.At iovPtr) ⋆ Eq (adV.At adPtr) ⋆ bytes iovV.in innerPacked ⋆
      bytes iovV.out outBs ⋆ bytes noncePtr nonceBs ⋆ bytes adV.in aadBs ⋆
      (bytes actxPtr (actx.toBytes.take 24) ⋆
       bytes (actxPtr + 584#64) (actx.toBytes.drop 584) ⋆
       bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
       bytes ptPtr ptBs ⋆ bytes outRecPtr aadBs ⋆ cell64 outLenPtr oldLen ⋆
       withRoDisj R roMem)) m9) :
    (bytes innerBuf innerPacked ⋆ (bytes noncePtr nonceBs ⋆ (Eq (actx.At actxPtr) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
      bytes ptPtr ptBs ⋆ bytes outRecPtr (aadBs ++ outBs) ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16 ⋆ R))) m9 := by
  have hOutEq : (bytes outRecPtr aadBs ⋆ bytes (outRecPtr + 5#64) outBs) =
      bytes outRecPtr (aadBs ++ outBs) := by
    have h := bytes_append_eq outRecPtr aadBs outBs hfit; rwa [haadL] at h
  rw [hiovIn, hiovOut, hadIn] at hm9
  have hmW : ((bytes innerBuf innerPacked ⋆ bytes noncePtr nonceBs ⋆ Eq (actx.At actxPtr) ⋆
      bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
      bytes ptPtr ptBs ⋆ bytes outRecPtr (aadBs ++ outBs) ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16) ⋆ withRoDisj R roMem) m9 := by
    rw [ssl_aead_ctx_split_state actx actxPtr, ← hOutEq]; framecalc using hm9
  exact sep_drop_ro_perm hmW (fun h => by fperm h)

private theorem seal_jp_pack {innerBuf : BitVec 64} {ptBs : List UInt8} {ptLen padZeros : BitVec 64}
    {ctype : BitVec 8} {F : Mem 64 → Prop} {m : Mem 64}
    (hptL : ptBs.length = ptLen.toNat) (hptLe : ptLen.toNat ≤ 16384)
    (hpadLe : padZeros.toNat ≤ 16384 - ptLen.toNat)
    (hm : (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
        List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆ F) m) :
    let innerLen := ptLen.toNat + 1 + padZeros.toNat
    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs (UInt8.ofBitVec ctype) padZeros.toNat
    let Rpad := bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype]) ⋆
      bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1) + BitVec.ofNat 64 padZeros.toNat)
        (List.replicate (16385 - innerLen) 0) ⋆ F
    (bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))
        (List.replicate padZeros.toNat 0) ⋆ Rpad) m ∧
    ∀ m', (bytes (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))
        (List.replicate padZeros.toNat 0) ⋆ Rpad) m' →
      (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆ F) m' := by
  intro innerLen innerPacked Rpad
  have hrep : List.replicate (16385 - (ptLen.toNat + 1)) (0 : UInt8) =
      List.replicate padZeros.toNat 0 ++ List.replicate (16385 - innerLen) 0 := by
    rw [← replicate_add_eq]; congr 1; dsimp only [innerLen]; omega
  have hsp1 := bytes_append_eq innerBuf (ptBs ++ [UInt8.ofBitVec ctype])
    (List.replicate (16385 - (ptLen.toNat + 1)) 0) (by simp [hptL]; omega)
  have hsp2 := bytes_append_eq (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1))
    (List.replicate padZeros.toNat 0) (List.replicate (16385 - innerLen) 0)
    (by simp [innerLen]; omega)
  rw [show (ptBs ++ [UInt8.ofBitVec ctype]).length = ptLen.toNat + 1 by simp [hptL]] at hsp1
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [← hsp1, hrep, ← hsp2, List.length_replicate] at hm; fperm hm
  · have hpackEq : ptBs ++ [UInt8.ofBitVec ctype] ++
        (List.replicate padZeros.toNat 0 ++ List.replicate (16385 - innerLen) 0) =
        innerPacked ++ List.replicate (16385 - innerLen) 0 := by
      dsimp only [innerPacked, Tls13.tls13PackInnerPlaintext]; simp [List.append_assoc]
    rw [← hpackEq, ← hrep, ← hsp1, hrep, ← hsp2, List.length_replicate]; fperm hm'

private theorem seal_jc_pack {innerBuf ptPtr : BitVec 64} {ptBs : List UInt8} {ptLen : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} (hptL : ptBs.length = ptLen.toNat)
    (hptLe : ptLen.toNat ≤ 16384)
    (hm : (bytes innerBuf (List.replicate 16385 0) ⋆ bytes ptPtr ptBs ⋆ F) m) :
    let Rcp := bytes (innerBuf + BitVec.ofNat 64 ptLen.toNat)
      (List.replicate (16385 - ptLen.toNat) 0) ⋆ F
    (bytes innerBuf (List.replicate ptLen.toNat 0) ⋆ bytes ptPtr ptBs ⋆ Rcp) m ∧
    ∀ m', (bytes innerBuf ptBs ⋆ bytes ptPtr ptBs ⋆ Rcp) m' →
      (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆ bytes ptPtr ptBs ⋆ F)
        m' := by
  intro Rcp
  have hrep : List.replicate 16385 (0 : UInt8) =
      List.replicate ptLen.toNat 0 ++ List.replicate (16385 - ptLen.toNat) 0 := by
    rw [← replicate_add_eq]; congr 1; omega
  have hsp0 := bytes_append_eq innerBuf (List.replicate ptLen.toNat 0)
    (List.replicate (16385 - ptLen.toNat) 0) (by simp; omega)
  have hsp1 := bytes_append_eq innerBuf ptBs
    (List.replicate (16385 - ptLen.toNat) 0) (by simp [hptL]; omega)
  rw [List.length_replicate] at hsp0; rw [hptL] at hsp1
  refine ⟨?_, fun m' hm' => ?_⟩
  · rw [hrep, ← hsp0] at hm; fperm hm
  · rw [← hsp1]; fperm hm'

private theorem seal_m11_pack {innerBuf noncePtr actxPtr ptPtr outRecPtr outLenPtr hdrPtr iovPtr
    adPtr : BitVec 64} {innerLen : Nat} {actx : SSL_AEAD_CTX} {ptBs outFull : List UInt8}
    {oldLen : BitVec 64} {R : Mem 64 → Prop} {m11 : Mem 64} (h16385 : innerLen ≤ 16385)
    (hm11 : (bytes noncePtr (List.replicate (12#64).toNat 0) ⋆
      (bytes innerBuf (List.replicate (BitVec.ofNat 64 innerLen).toNat 0) ⋆
       (Eq (actx.At actxPtr) ⋆
        (bytes (innerBuf + BitVec.ofNat 64 innerLen) (List.replicate (16385 - innerLen) 0) ⋆
         (bytes ptPtr ptBs ⋆ (bytes outRecPtr outFull ⋆
          (cell64 outLenPtr oldLen ⋆
           (region hdrPtr 5 ⋆ (region iovPtr 24 ⋆ (region adPtr 16 ⋆ R)))))))))) m11) :
    (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outFull ⋆ cell64 outLenPtr oldLen ⋆
      R ⋆ region hdrPtr 5 ⋆ region innerBuf 16385 ⋆ region noncePtr 12 ⋆ region iovPtr 24 ⋆
      region adPtr 16) m11 := by
  have h1 : (BitVec.ofNat 64 innerLen).toNat = innerLen := by wnf; omega
  have h2 := bytes_append_eq innerBuf (List.replicate innerLen 0)
    (List.replicate (16385 - innerLen) 0) (by simp; omega)
  rw [List.length_replicate, ← replicate_add_eq,
    show innerLen + (16385 - innerLen) = 16385 by omega] at h2
  have hm11z : (bytes innerBuf (List.replicate 16385 0) ⋆ bytes noncePtr (List.replicate 12 0) ⋆
      Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outFull ⋆ cell64 outLenPtr oldLen ⋆
      region hdrPtr 5 ⋆ region iovPtr 24 ⋆ region adPtr 16 ⋆ R) m11 := by
    rw [← h2]; rw [h1] at hm11; fperm hm11
  framecalc using hm11z

/-- Valid-path helper for `bssl_tls_seal_record` (all pre-alias checks pass), merging the
`pt == nullptr && pt_len == 0` and `pt != nullptr` paths at the C0 join group so the 5-`stackalloc`
seal body elaborates exactly once. -/
private theorem bssl_tls_seal_record_valid_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (c : Tls13Cipher) (key : List UInt8) (aead : EVP_AEAD)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hSealv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadSealvSpec c key st xs mu Qu Xu →
      Ψ aead.sealv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu)
    {actxPtr ctypeAndPad ptPtr ptLen outRecPtr outLenPtr : BitVec 64}
    {actx : SSL_AEAD_CTX} {R_actx : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hmActx : (Eq (actx.At actxPtr) ⋆ R_actx) m)
    (hseqNe : actx.seq ≠ 0xffffffffffffffff#64)
    (hctNe : BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64) ≠ 0#8)
    (haeadNe : actx.ctx.aead ≠ 0#64) (hptOk : ¬ (ptPtr = 0#64 ∧ 0 < ptLen.toNat))
    (horNe : outRecPtr ≠ 0#64) (holNe : outLenPtr ≠ 0#64)
    (hptLe : ptLen.toNat ≤ 16384) (hpadLe : (ctypeAndPad >>> 8).toNat ≤ 16384 - ptLen.toNat)
    (hpost :
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad >>> 8
      let totalLen := 5 + (ptLen.toNat + 1 + padZeros.toNat) + 16
      if recBuffersAlias ptPtr ptLen outRecPtr (BitVec.ofNat 64 totalLen) then Q (-80#64, ()) m
      else
        ∃ (R_ro : Mem 64 → Prop) (ptBs outOld : List UInt8) (oldLen : BitVec 64)
          (R : Mem 64 → Prop),
          ptBs.length = ptLen.toNat ∧ outOld.length = totalLen ∧
          (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outOld ⋆
            cell64 outLenPtr oldLen ⋆ R) m ∧
          m.inter ro.mem = ∅ ∧ (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem ∧
          let keys : Tls13TrafficKeys := ⟨key, c0ArrToByteList actx.fixed_nonce⟩
          match Spec.tlsRecordSealBssl c keys (UInt64.ofBitVec actx.seq) ptBs
              (UInt8.ofBitVec ctype) padZeros.toNat with
          | .error _ => False
          | .ok sealedRec =>
            (∀ (outFail : List UInt8) (m' : Mem 64), outFail.length = totalLen →
              (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outFail ⋆
                cell64 outLenPtr oldLen ⋆ R) m' → Q (-80#64, ()) m') ∧
            (∀ m', (Eq ((actx.set_seq (actx.seq + 1#64)).At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                bytes outRecPtr sealedRec ⋆ cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R) m' →
              Q (1#64, ()) m')) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body]
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad &&& 255#64)) ≠ 0#32 :=
    fun h => hctNe ((zext8_32_eq_zero ctype).mp h)
  let innerLen := ptLen.toNat + 1 + padZeros.toNat
  let cipherLen := innerLen + 16
  let totalLen := 5 + cipherLen
  have hCipherBv : ptLen + 1#64 + padZeros + 16#64 = BitVec.ofNat 64 cipherLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hTotalBv : 5#64 + (ptLen + 1#64 + padZeros + 16#64) = BitVec.ofNat 64 totalLen :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hNotOvf2 : ¬ ((2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 <
      (ctypeAndPad >>> ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64)).toNat) := by
    rw [max_inner_m1_sub ptLen hptLe, sext64_8_mod64]; exact Nat.not_lt.mpr hpadLe
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      refine FC.Head.wpRoInd_join_group (ts := []) (fun () _ => False)
        (by rintro _ ⟨⟩ _ hf; exact False.elim hf) (fun J1 _ => ?_)
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () _ => False)
            (by rintro _ ⟨⟩ _ hf; exact False.elim hf) (fun J2 _ => ?_)
          refine FC.Head.wpRoInd_join_group (ts := []) (fun () ml => m = ml) ?_
            (fun J2b hJ2b => by sym => fsteps_nogrp; all_goals ftactic =>
              first | exact rfl | (exfalso; wnf at *; omega))
          rintro _ ⟨⟩ ml rfl
          have htotA : 5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16 = totalLen := by
            dsimp only [totalLen, cipherLen, innerLen, padZeros]; omega
          sym =>
            fsteps_nogrp; fcall! hAlias; fstep; fstep
            · fsteps_nogrp
              ftactic =>
                have hAlT : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    true := by
                  rw [htotA, ← hTotalBv]; simp only [sext64_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_left hAlT] at hpost
                rw [neg_zext32_64_80]; exact hpost
            · ftactic =>
                have hAlF : recBuffersAlias ptPtr ptLen outRecPtr
                    (BitVec.ofNat 64 (5 + (ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat) + 16)) =
                    false := by
                  rw [htotA, ← hTotalBv]; simp only [sext64_8_mod64] at hc
                  cases ha : recBuffersAlias ptPtr ptLen outRecPtr
                      (5#64 + (ptLen + 1#64 + padZeros + 16#64)) <;>
                    first | rfl | (dsimp only [padZeros] at ha; simp [ha] at hc)
                dsimp only at hpost; rw [ite_eq_right (by rw [hAlF]; decide)] at hpost
                rcases hpost with ⟨R_ro, ptBs, outOld, oldLen, R, hptL, houtL, hmFull,
                  hdisj, hro, hSealSpec⟩
                have hSealOk := seal_hSealOk c key actx ptBs ctypeAndPad ptLen hseqNe hctNe
                  hptL hptLe hpadLe
                rw [hSealOk] at hSealSpec; rcases hSealSpec with ⟨hQFail, hQOk⟩
                let Rro : Mem 64 → Prop := withRoDisj R ro.mem
                have hmFullR : (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                    bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆ Rro) m :=
                  sep_carry_ro_disj_w hdisj hmFull
                have hdBase := seal_hdBase hdisj hmFull; clear hmActx hmFull
                refine FC.Head.head_wpRoInd_stackalloc hmFullR
                  ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                intro hdrPtr segHdr _ hHdrL hdHdr m1 hm1 doneHdr hdoneHdr
                obtain ⟨b0, b1, b2, b3, b4, rfl⟩ := list_len5_eq hHdrL
                let aadBs := Tls13.tls13RecordAad cipherLen
                have haadL : aadBs.length = 5 := Tls13.tls13RecordAad_length cipherLen
                have hCl16 : (BitVec.setWidth 16 (ptLen + (1 : BitVec 64) +
                    (ctypeAndPad >>> 8) + (16 : BitVec 64))).toNat = cipherLen := by
                  change (BitVec.setWidth 16 (ptLen + 1#64 + padZeros + 16#64)).toNat = cipherLen
                  rw [hCipherBv]; wnf; omega
                have h5le : 5 ≤ outOld.length := by omega
                sym =>
                  fsteps_nogrp; fcall! hStoreU16
                  ftactic =>
                    have ⟨hhdr3, hdrop5⟩ := hdr5_stores_eq b0 b1 b2 b3 b4
                    have hEnc : Spec.encodeU16BE (BitVec.setWidth 16
                        (ptLen + (1 : BitVec 64) + ctypeAndPad >>>
                          ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) +
                          (16 : BitVec 64))).toNat = CbsCbb.encodeU16BE cipherLen := by
                      rw [sext64_8_mod64, hCl16, ← encodeU16BE_eq_cbsCbb]
                    fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm; fold_pk at hm
                    rw [sext3_toNat, hEnc, hhdr3, hdrop5, bytes_nil_eq_emp] at hm
                    have hcomb : (bytes hdrPtr [23, 3, 3] ⋆
                        bytes (hdrPtr + 3#64) (CbsCbb.encodeU16BE cipherLen)) =
                        bytes hdrPtr aadBs :=
                      bytes_append_eq hdrPtr [23, 3, 3] (CbsCbb.encodeU16BE cipherLen)
                        (by simp [CbsCbb.encodeU16BE])
                    have hmHdr := repack_mem (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                        bytes outRecPtr outOld ⋆ cell64 outLenPtr oldLen ⋆
                        Rro ⋆ bytes hdrPtr aadBs) hm fun hm => by rw [← hcomb]; framecalc
                    clear hm hhdr3 hdrop5 hEnc hcomb
                  fsteps_nogrp; fcall! hMemcpy
                  ftactic =>
                    let outPostHdr := aadBs ++ outOld.drop 5
                    have houtPostHdrL : outPostHdr.length = totalLen := by
                      dsimp only [outPostHdr, totalLen, cipherLen, innerLen, padZeros]
                      simp [haadL, houtL]; omega
                    have hmPostHdr := repack_mem (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                        bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                        bytes hdrPtr aadBs ⋆ Rro) hm fun hm => by
                      rw [show (5 : BitVec 64).toNat = 5 from rfl] at hm; framecalc using hm
                    clear hm
                    refine FC.Head.head_wpRoInd_stackalloc hmPostHdr
                      ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                    intro innerBuf segIn _ hInL hdIn m2 hm2 doneIn hdoneIn
                    refine wpRoInd_zero_init_loop (by decide) hInL (by framecalc) ?_
                    intro m3 hm3
                    let innerPacked := Tls13.tls13PackInnerPlaintext ptBs
                      (UInt8.ofBitVec ctype) padZeros.toNat
                    have hpackL : innerPacked.length = innerLen := by
                      dsimp only [innerPacked, innerLen]
                      rw [Tls13.tls13PackInnerPlaintext_length, hptL]
                    have h16385 : innerLen ≤ 16385 := by dsimp only [innerLen, padZeros]; omega
                    have hm3Clean : (bytes innerBuf (List.replicate 16385 0) ⋆
                        Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
                        cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m3 := by
                      dsimp only [Rro] at hm3 ⊢; framecalc
                    clear hm3 hmFullR hm1 hmHdr hmPostHdr hm2
                    refine FC.Head.wpRoInd_join_group (ts := []) (fun () m4 =>
                        (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆
                          Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
                          cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m4) ?_ ?_
                    · rintro _ ⟨⟩ m4 hm4
                      have hstCt := bytes_store_u8 (p := innerBuf) (addr := innerBuf + ptLen)
                        (k := ptLen.toNat) ctype (by simp [hptL]; omega) (by simp [hptL]; omega)
                        (by simp [BitVec.ofNat_toNat])
                        (by fperm hm4 :
                          (bytes innerBuf (ptBs ++ List.replicate (16385 - ptLen.toNat) 0) ⋆
                           (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
                            cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)) m4)
                      have hm4' : (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
                          List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆ Eq (actx.At actxPtr) ⋆
                          bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
                          cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)
                          (storeMem m4 i8 (innerBuf + ptLen) ctype) := by
                        have h2 := hstCt.2; rw [seal_ct_byte_eq hptL hptLe] at h2; fperm h2
                      refine FC.Head.head_wpRoInd_let ?_
                      dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                      refine FC.Head.head_wpRoInd_store_of _ _ _ _ _ _ _ _ _ _ hstCt.1 ?_
                      clear hm4 hstCt
                      refine FC.Head.wpRoInd_join_group (ts := []) (fun () m5 =>
                          (bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0) ⋆
                            Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆ bytes outRecPtr outPostHdr ⋆
                            cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m5) ?_ ?_
                      · rintro _ ⟨⟩ m5 hm5
                        refine FC.Head.head_wpRoInd_stackalloc hm5
                          ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                        intro noncePtr segN _ hNL hdN m6 hm6 doneN hdoneN
                        let nonceBs := Tls13.tls13RecordNonce
                          (c0ArrToByteList actx.fixed_nonce) (UInt64.ofBitVec actx.seq)
                        have hnonceL : nonceBs.length = 12 :=
                          Tls13.tls13RecordNonce_length _ _ (c0ArrToByteList_length _)
                        sym =>
                          fsteps_nogrp; fcall! hNonce
                          ftactic =>
                            have hm6' := repack_mem (bytes noncePtr nonceBs ⋆
                                bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0)
                                ⋆ Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                                bytes hdrPtr aadBs ⋆ Rro) hm fun hm => by
                              rw [sext0_add, show (592 : Nat) + 12 = 604 from rfl,
                                SSL_AEAD_CTX.slice_fixed_nonce,
                                SSL_AEAD_CTX.set_fixed_nonce_toBytes,
                                c0ArrToBytes_u8_eq actx.fixed_nonce] at hm
                              rw [show actx.set_fixed_nonce actx.fixed_nonce = actx by
                                cases actx; rfl] at hm; framecalc
                            clear hm
                            refine FC.Head.head_wpRoInd_stackalloc hm6'
                              ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                            intro iovPtr segIov _ hIovL hdIov m7 hm7 doneIov hdoneIov
                            have hm7Rec : (Eq ((CRYPTO_IOVEC.fromBytes segIov).At iovPtr) ⋆
                                bytes noncePtr nonceBs ⋆
                                bytes innerBuf (innerPacked ++ List.replicate (16385 - innerLen) 0)
                                ⋆ Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                                bytes hdrPtr aadBs ⋆ Rro) m7 := by
                              dsimp only [CRYPTO_IOVEC.At]
                              rw [CRYPTO_IOVEC.toBytes_fromBytes segIov hIovL]; framecalc
                            clear hm7
                            sym =>
                              fstep; fstep; fstep; fstep; fstep; fstep; fstep
                              fstep; fstep; fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                let iovV : CRYPTO_IOVEC :=
                                  ⟨outRecPtr + 5#64, innerBuf, ptLen + 1#64 + padZeros⟩
                                refine FC.Head.head_wpRoInd_stackalloc
                                  (H := Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes innerBuf (innerPacked ++
                                      List.replicate (16385 - innerLen) 0) ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                    bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                                    bytes hdrPtr aadBs ⋆ Rro)
                                  ?_ ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                · simp only [sext64_8_mod64, BitVec.add_zero] at *; framecalc
                                intro adPtr segAd _ hAdL hdAd m8 hm8 doneAd hdoneAd
                                have hm8Rec : (Eq ((CRYPTO_IVEC.fromBytes segAd).At adPtr) ⋆
                                    Eq (iovV.At iovPtr) ⋆ bytes noncePtr nonceBs ⋆
                                    bytes innerBuf innerPacked ⋆
                                    bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                      (List.replicate (16385 - innerLen) 0) ⋆
                                    Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                    bytes outRecPtr aadBs ⋆
                                    bytes (outRecPtr + 5#64) (outOld.drop 5) ⋆
                                    cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro) m8 := by
                                  have hIS := bytes_append_eq innerBuf innerPacked
                                    (List.replicate (16385 - innerLen) 0) (by simp [hpackL]; omega)
                                  have hOS := bytes_append_eq outRecPtr aadBs (outOld.drop 5)
                                    (by simp [haadL, houtL]; omega)
                                  rw [hpackL] at hIS; rw [haadL] at hOS
                                  dsimp only [CRYPTO_IVEC.At]
                                  rw [CRYPTO_IVEC.toBytes_fromBytes segAd hAdL]
                                  rw [← hIS, ← hOS] at hm8; framecalc
                                have hdM8 : m8.inter ro.mem = ∅ :=
                                  seal_hdM8 hAdL hIovL hNL hnonceL hInL hpackL h16385
                                    (by dsimp only [totalLen, cipherLen, innerLen,
                                          padZeros] at houtPostHdrL
                                        rw [houtL, houtPostHdrL]; omega)
                                    haadL hdAd hdIov hdN hdIn
                                    (inter_ro_bytes_same_len (by simp [haadL]) hdHdr) hdBase hm8
                                clear hm8 hm3Clean hm4' hm5 hm6 hm6' hm7Rec
                                have hSealvCur := hSealv actx.ctx.state
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine FC.Head.head_wpRoInd_callInd rfl
                                      (vs := (actxPtr + 24#64, iovPtr, 1#64, noncePtr,
                                        adPtr, 1#64, ()))
                                      (by simp [vals, Arg.val, BitVec.add_zero]) ?_
                                    apply hSealvCur
                                    let adV : CRYPTO_IVEC := { «in» := hdrPtr, len := 5#64 }
                                    let Rseal : Mem 64 → Prop :=
                                      bytes actxPtr (actx.toBytes.take 24) ⋆
                                      bytes (actxPtr + 584#64) (actx.toBytes.drop 584) ⋆
                                      bytes (innerBuf + BitVec.ofNat 64 innerLen)
                                        (List.replicate (16385 - innerLen) 0) ⋆
                                      bytes ptPtr ptBs ⋆ bytes outRecPtr aadBs ⋆
                                      cell64 outLenPtr oldLen ⋆ Rro
                                    refine ⟨iovV, adV,
                                      c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state,
                                      innerPacked, outOld.drop 5, nonceBs, aadBs, Rseal,
                                      rfl, rfl,
                                      by rw [← SSL_AEAD_CTX.slice_ctx_state]
                                         simp [SSL_AEAD_CTX.toBytes_length],
                                      rfl,
                                      by rw [hpackL]; dsimp only [iovV, innerLen, padZeros]
                                         wnf; omega,
                                      by simp [houtL, hpackL, innerLen, padZeros]; omega,
                                      hnonceL, haadL, ?_, ?_⟩
                                    · dsimp only [iovV, adV, Rseal]
                                      simp only [BitVec.add_zero] at *
                                      rw [ssl_aead_ctx_split_state actx actxPtr] at *; framecalc
                                    · intro rc outBs m9 houtBsL hSealRes hm9
                                      have hmPostSeal := seal_post_seal_pack rfl rfl rfl haadL
                                        (by simp [haadL, houtBsL, hpackL, innerLen,
                                          padZeros]; omega) hm9
                                      dsimp only [iovV, adV] at hmPostSeal; clear hm9 hm8Rec
                                      refine FC.Head.head_wpRoInd_let ?_
                                      dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1,
                                        i32, i64]
                                      refine FC.Head.head_wpRoInd_let ?_
                                      dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                                      refine FC.Head.head_wpRoInd_call
                                        (vs := (innerBuf, BitVec.ofNat 64 innerLen, ()))
                                        (by
                                          simp only [vals, Arg.val,
                                            show (0 : BitVec 32) = 0#32 from rfl,
                                            Base.bv64_signExtend_zero, BitVec.add_zero,
                                            sext64_8_mod64]
                                          exact Prod.ext rfl (Prod.ext (BitVec.eq_of_toNat_eq (by
                                            dsimp only [innerLen, padZeros]; wnf; omega)) rfl))
                                        (hMemzero (innerBuf, BitVec.ofNat 64 innerLen, ()) _ _ _
                                          ⟨innerPacked, _,
                                           by rw [hpackL]; dsimp only [innerLen, padZeros]
                                              wnf; omega,
                                           hmPostSeal, fun m10 hm10 => ?_⟩)
                                      refine FC.Head.head_wpRoInd_let ?_
                                      dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1,
                                        i32, i64]
                                      refine FC.Head.head_wpRoInd_let ?_
                                      dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
                                      refine FC.Head.head_wpRoInd_call
                                        (vs := (noncePtr, 12#64, ()))
                                        (by simp [vals, Arg.val, BitVec.add_zero])
                                        (hMemzero (noncePtr, 12#64, ()) _ _ _ ⟨nonceBs, _, hnonceL,
                                          by fperm hm10, fun m11 hm11 => ?_⟩)
                                      have hm11' := seal_m11_pack h16385 hm11
                                      clear hm10 hm11 hmPostSeal
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine unwind_step
                                              (P := (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                                bytes outRecPtr (aadBs ++ outBs) ⋆
                                                cell64 outLenPtr oldLen ⋆ R) ⋆ region hdrPtr 5 ⋆
                                                region innerBuf 16385 ⋆ region noncePtr 12 ⋆
                                                region iovPtr 24)
                                              (by fperm hm11') fun mA hPA => ?_
                                            obtain ⟨mI, hmI, hPI⟩ := unwind_stack hPA
                                            obtain ⟨mN, hmN, hPN⟩ := unwind_stack hPI
                                            obtain ⟨mIn, hmIn, hPIn⟩ := unwind_stack hPN
                                            obtain ⟨mH, hmH, hPH⟩ := unwind_stack hPIn
                                            refine hdoneIov _ _ ⟨mI, hmI, hdoneN _ _ ⟨mN, hmN,
                                              hdoneIn _ _ ⟨mIn, hmIn, hdoneHdr _ _ ⟨mH, hmH, ?_⟩⟩⟩⟩
                                            rw [neg_zext32_64_80]
                                            exact hQFail (aadBs ++ outBs) mH
                                              (by simp [haadL, houtBsL, hpackL, innerLen,
                                                padZeros]; omega) hPH
                                        · ftactic =>
                                            have hOutOk : aadBs ++ outBs =
                                                Tls13.tls13RecordSeal c
                                                  ⟨key, c0ArrToByteList actx.fixed_nonce⟩
                                                  (UInt64.ofBitVec actx.seq) ptBs
                                                  (UInt8.ofBitVec ctype) padZeros.toNat := by
                                              rcases hSealRes with h0 | ⟨_, houtEq⟩
                                              · exact absurd h0 hc
                                              · dsimp only [Tls13.tls13RecordSeal]; rw [houtEq]
                                                exact congrArg (fun a => a ++
                                                  Tls13.tls13AeadSeal c key nonceBs a innerPacked)
                                                  (by dsimp only [aadBs, cipherLen]; rw [hpackL])
                                            refine unwind_step
                                              (P := (Eq ((actx.set_seq (actx.seq + 1#64)).At
                                                  actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                                bytes outRecPtr (aadBs ++ outBs) ⋆
                                                cell64 outLenPtr (BitVec.ofNat 64 totalLen) ⋆ R) ⋆
                                                region hdrPtr 5 ⋆ region innerBuf 16385 ⋆
                                                region noncePtr 12 ⋆ region iovPtr 24)
                                              ?_ fun mA hPA => ?_
                                            · rw [← hTotalBv]
                                              change ((Eq ((actx.set_seq (actx.seq + 1#64)).At
                                                actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                                bytes outRecPtr (aadBs ++ outBs) ⋆
                                                cell64 outLenPtr
                                                  (5 + (ptLen + 1 + ctypeAndPad >>> 8 + 16)) ⋆ R) ⋆
                                                region hdrPtr 5 ⋆ region innerBuf 16385 ⋆
                                                region noncePtr 12 ⋆ region iovPtr 24 ⋆
                                                region adPtr 16) _
                                              rw [← sext64_8_mod64]; framecalc
                                            · rw [hOutOk] at hPA
                                              obtain ⟨mI, hmI, hPI⟩ := unwind_stack hPA
                                              obtain ⟨mN, hmN, hPN⟩ := unwind_stack hPI
                                              obtain ⟨mIn, hmIn, hPIn⟩ := unwind_stack hPN
                                              obtain ⟨mH, hmH, hPH⟩ := unwind_stack hPIn
                                              exact hdoneIov _ _ ⟨mI, hmI, hdoneN _ _ ⟨mN, hmN,
                                                hdoneIn _ _ ⟨mIn, hmIn, hdoneHdr _ _
                                                  ⟨mH, hmH, hQOk mH hPH⟩⟩⟩⟩
                      · intro Jp hJp
                        refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                          (fun _ => ?_) (fun hc => ?_))
                        · refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let ?_)
                          refine FC.Head.head_wpRoInd_call (hint := .auto)
                            (vs := (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1), padZeros, ()))
                            (by
                              simp only [vals, Arg.val, lift2, sext64_8_mod64]
                              exact Prod.ext (congrArg (innerBuf + ·)
                                (BitVec.eq_of_toNat_eq (by wnf; omega))) rfl)
                            (hMemzero (innerBuf + BitVec.ofNat 64 (ptLen.toNat + 1), padZeros, ())
                              _ _ _ ?_)
                          have ⟨hJpIn, hJpOut⟩ := seal_jp_pack hptL hptLe hpadLe
                            (by fperm hm4' :
                              (bytes innerBuf (ptBs ++ [UInt8.ofBitVec ctype] ++
                                List.replicate (16385 - (ptLen.toNat + 1)) 0) ⋆
                               (Eq (actx.At actxPtr) ⋆ bytes ptPtr ptBs ⋆
                                bytes outRecPtr outPostHdr ⋆ cell64 outLenPtr oldLen ⋆
                                bytes hdrPtr aadBs ⋆ Rro))
                                (storeMem m4 i8 (innerBuf + ptLen) ctype))
                          refine ⟨List.replicate padZeros.toNat 0, _, List.length_replicate,
                            hJpIn, fun m' hm' => hJp () m' (by have h := hJpOut m' hm'; fperm h)⟩
                        · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                          simp only [sext64_8_mod64] at hc
                          have hpad0 : padZeros.toNat = 0 := ult_zero_false_toNat hc
                          have hpadEq : ptBs ++ [UInt8.ofBitVec ctype] ++
                              List.replicate (16385 - (ptLen.toNat + 1)) 0 =
                              innerPacked ++ List.replicate (16385 - innerLen) 0 := by
                            dsimp only [innerPacked, Tls13.tls13PackInnerPlaintext, innerLen]
                            rw [hpad0, Nat.add_zero]
                            simp only [List.replicate_zero, List.append_nil]
                          apply hJp; rw [← hpadEq]; exact hm4'
                    · intro Jc hJc
                      refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
                        (fun _ => ?_) (fun hc => ?_))
                      · refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let ?_)
                        refine FC.Head.head_wpRoInd_call (hint := .auto)
                          (vs := (innerBuf, ptPtr, ptLen, ()))
                          (by simp [vals, Arg.val, lift2, BitVec.add_zero])
                          (hMemcpy (innerBuf, ptPtr, ptLen, ()) _ _ _ ?_)
                        have ⟨hJcIn, hJcOut⟩ := seal_jc_pack hptL hptLe
                          (by fperm hm3Clean :
                            (bytes innerBuf (List.replicate 16385 0) ⋆ bytes ptPtr ptBs ⋆
                             (Eq (actx.At actxPtr) ⋆ bytes outRecPtr outPostHdr ⋆
                              cell64 outLenPtr oldLen ⋆ bytes hdrPtr aadBs ⋆ Rro)) m3)
                        refine ⟨List.replicate ptLen.toNat 0, ptBs, _, List.length_replicate,
                          hptL, hJcIn, fun m' hm' =>
                            hJc () m' (by have h := hJcOut m' hm'; fperm h)⟩
                      · dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hc
                        have hpt0 : ptLen.toNat = 0 := ult_zero_false_toNat hc
                        have hptNil : ptBs = [] := List.eq_nil_of_length_eq_zero (by omega)
                        apply hJc; rw [show ptBs ++ List.replicate (16385 - ptLen.toNat) 0 =
                          List.replicate 16385 0 by
                            rw [hptNil, hpt0, Nat.sub_zero, List.nil_append]]; exact hm3Clean

/-- `bssl_tls_seal_record` full WP matching `Spec.tlsRecordSealBssl` across every error path
(`-80` internal/null/seq-overflow/ctype=0/aliasing, `-22` overflow) and `.callInd aead->sealv`
success path with stack wiping and `actx->seq := seq + 1`. -/
public theorem bssl_tls_seal_record_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (c : Tls13Cipher) (key : List UInt8) (aead : EVP_AEAD)
    (hAlias : Γ.Has "rec_buffers_alias" recBuffersAliasSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hStoreU16 : Γ.Has "bssl_store_u16_be" bsslStoreU16BeSpec)
    (hNonce : Γ.Has "rec_build_nonce" recBuildNonceSpec)
    (hSealv : ∀ (st : C0Arr (BitVec 64) 70) xs mu Qu Xu,
      aeadSealvSpec c key st xs mu Qu Xu →
      Ψ aead.sealv [i64, i64, i64, i64, i64, i64] [i32] xs mu Qu Xu) :
    ∀ xs m Q X, bsslTlsSealRecordSpec ro c key aead xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body xs m Q X := by
  rintro ⟨actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTlsSealRecordSpec] at hspec
  rcases hspec with ⟨actx, R_actx, hmActx, hspec⟩
  let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad &&& 0xff#64)
  let padZeros : BitVec 64 := ctypeAndPad >>> 8
  by_cases h1 : actx.seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ actx.ctx.aead = 0#64
  · rw [ite_eq_left h1] at hspec
    exact bssl_tls_seal_record_err_wp ro Γ Ψ hmActx (Or.inl ⟨h1, hspec⟩)
  · rw [ite_eq_right h1] at hspec
    by_cases h2 : (ptPtr = 0#64 ∧ 0 < ptLen.toNat) ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64
    · rw [ite_eq_left h2] at hspec
      exact bssl_tls_seal_record_err_wp ro Γ Ψ hmActx (Or.inr (Or.inl ⟨h1, h2, hspec⟩))
    · rw [ite_eq_right h2] at hspec
      by_cases h3 : 16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat
      · rw [ite_eq_left h3] at hspec
        exact bssl_tls_seal_record_err_wp ro Γ Ψ hmActx (Or.inr (Or.inr ⟨h1, h2, h3, hspec⟩))
      · rw [ite_eq_right h3] at hspec
        exact bssl_tls_seal_record_valid_wp ro Γ Ψ c key aead hAlias hMemcpy hMemzero hStoreU16
          hNonce hSealv hmActx (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr (Or.inl h)))
          (fun h => h1 (Or.inr (Or.inr h))) (fun h => h2 (Or.inl h))
          (fun h => h2 (Or.inr (Or.inl h))) (fun h => h2 (Or.inr (Or.inr h)))
          (by omega) (by dsimp only [padZeros] at h3; omega) hspec

/-- `bssl_tls_seal_record_cap` checks non-null `out_len_cap`, overflow (`-22`), and output buffer
capacity (`-80`) before delegating to `bssl_tls_seal_record` (`Func.wpRoInd`). -/
public theorem bssl_tls_seal_record_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (c : Tls13Cipher) (key : List UInt8) (aead : EVP_AEAD)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro c key aead)) :
    ∀ xs m Q X, bsslTlsSealRecordCapSpec ro c key aead xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_cap_body xs m Q X := by
  rintro ⟨actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_cap_body, bsslTlsSealRecordCapSpec] at hspec ⊢
  by_cases hnull : outCapPtr = 0#64
  · rw [ite_eq_left hnull] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right hnull] at hspec
    rcases hspec with ⟨outCap, R_cap, hmCap, hspec⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          simp only [max_inner_m1] at hc
          rw [ite_eq_left (Or.inl hc)] at hspec
          rw [neg_zext32_64_22]; exact hspec
      · ftactic =>
          simp only [max_inner_m1, sext64_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          rw [max_inner_m1_sub ptLen hle] at hc
          rw [ite_eq_left (Or.inr hc)] at hspec
          rw [neg_zext32_64_22]; exact hspec
      · ftactic =>
          simp only [max_inner_m1, sext64_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          simp only [max_inner_m1_sub ptLen hle] at *
          have hnot : ¬ (16384 < ptLen.toNat ∨
              16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat) := by omega
          have hltCap : outCap.toNat < 5 + ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat + 16 := by
            have : (5 : BitVec 64).toNat = 5 := rfl; have : (1 : BitVec 64).toNat = 1 := rfl
            have : (16 : BitVec 64).toNat = 16 := rfl; omega
          rw [ite_eq_right hnot, ite_eq_left hltCap] at hspec
          rw [neg_zext32_64_80]; exact hspec
      · ftactic =>
          simp only [max_inner_m1, sext64_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          simp only [max_inner_m1_sub ptLen hle] at *
          have hnot : ¬ (16384 < ptLen.toNat ∨
              16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat) := by omega
          have hok : ¬ (outCap.toNat < 5 + ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat + 16) := by
            have : (5 : BitVec 64).toNat = 5 := rfl; have : (1 : BitVec 64).toNat = 1 := rfl
            have : (16 : BitVec 64).toNat = 16 := rfl; omega
          rw [ite_eq_right hnot, ite_eq_right hok] at hspec
          exact FC.Head.head_wpRoInd_call_ret rfl rfl (hSeal _ m Q X hspec)

/-- Concrete non-vacuous witnesses for `bssl_tls_seal_record`: valid AES-128-GCM seal matching
`Spec.tlsRecordSealBssl`, plus `-80` (sequence overflow) and `-22` (record overflow) alerts. -/
public theorem bssl_tls_seal_record_nonvacuous :
    let keys : Tls13TrafficKeys := ⟨List.replicate 16 0x11, List.replicate 12 0x22⟩
    let sealed := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 0
    Spec.tlsRecordSealBssl .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 0 = .ok sealed ∧
    sealed.length = 5 + (2 + 1 + 0) + 16 ∧
    Spec.tlsRecordSealBssl .aes128GcmSha256 keys (UInt64.ofNat (2 ^ 64 - 1)) [0x41] 0x17 0 =
      .error Spec.sslAdInternalError ∧
    Spec.tlsRecordSealBssl .aes128GcmSha256 keys 0 [0x41] 0x17 16384 =
      .error Spec.sslAdRecordOverflow ∧
    (∀ ro Γ Ψ actxPtr outRecPtr outLenPtr,
      let actx : SSL_AEAD_CTX := (zeroSslAeadCtx 0#56).set_seq 0xffffffffffffffff#64
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
        (actxPtr, 0x17#64, 0#64, 0#64, outRecPtr, outLenPtr, ()) (actx.At actxPtr)
        (fun r m' => r = (-80#64, ()) ∧ m' = actx.At actxPtr) (fun _ _ _ _ => False)) := by
  refine ⟨rfl, by simp [Tls13.tls13RecordSeal, Tls13.tls13RecordAad, CbsCbb.encodeU16BE,
    Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length], rfl, rfl, ?_⟩
  intro ro Γ Ψ actxPtr outRecPtr outLenPtr
  let actx : SSL_AEAD_CTX := (zeroSslAeadCtx 0#56).set_seq 0xffffffffffffffff#64
  have hm : (Eq (actx.At actxPtr) ⋆ emp) (actx.At actxPtr) := by rw [sep_emp]
  exact bssl_tls_seal_record_err_wp ro Γ Ψ hm (Or.inl ⟨Or.inl rfl, ⟨rfl, rfl⟩⟩)

#assert_std3 wpRoInd_zero_init_loop
#assert_std3 bssl_tls_seal_record_wp
#assert_std3 bssl_tls_seal_record_cap_wp
#assert_std3 bssl_tls_seal_record_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.Record
