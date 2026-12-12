/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Program
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity RFC 8439 ChaCha20-Poly1305 AEAD (`BoringSslProgram.lean`)

Fixes the in-place `out == in` tag-clobber bug in `ChaChaPoly/Program.lean` and matches
BoringSSL `crypto/fipsmodule/cipher/aead.cc.inc` (`check_alias`, early-error zeroization) and
`crypto/cipher/e_chacha20poly1305.cc` (`nonce_len == 12`, `max_out_len` bounds, private stack
workspace via `Expr.stackalloc 96 16`):
1. Pure mathematical specification: overflow-safe `chachaCheckAliasB`, 60-byte config layout
   `chachaBsslCfg`, `aeadChaChaBsslSealSpec` / `aeadChaChaBsslOpenSpec`, and kernel-checked
   RFC 8439 §2.8.2 KATs (`by decide`).
2. DOIT-safe PHOAS `tqbe` IR (`≤ 6` register args each):
   - `chacha_check_alias`: branchless overflow-safe alias check (`0` branches).
   - `chacha_copy_bytes`: byte copy loop for in-place test harness.
   - `aead_chacha20_poly1305_bssl_seal`: BoringSSL-fidelity AEAD seal with stack workspace.
   - `aead_chacha20_poly1305_bssl_open`: BoringSSL-fidelity constant-time in-place-safe AEAD open
     with stack workspace (`calc_tag` never aliases `ct_tag + ct_len` when `out == ct_tag`).
   - `aead_chacha20_poly1305_bssl_open_inplace_entry`: 6-arg in-place (`out == in == buf`) entry.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open LeanQbe.T LeanQbe.T.SemExt

/-! ## 1. Pure Mathematical Specification & RFC 8439 §2.8.2 KATs -/

/-- Overflow-safe BoringSSL `check_alias` semantics: permits exact in-place (`inPtr == outPtr`),
empty buffers (`inLen == 0` or `outLen == 0`), and non-overlapping disjoint buffers; rejects
partial overlap without 64-bit pointer addition overflow. -/
@[expose] public def chachaCheckAliasB (inPtr inLen outPtr outLen : BitVec 64) : Bool :=
  if inPtr == outPtr || inLen == 0#64 || outLen == 0#64 then
    true
  else if inPtr.ult outPtr then
    inLen.ule (outPtr - inPtr)
  else
    outLen.ule (inPtr - outPtr)

public theorem chachaCheckAliasB_same (p inLen outLen : BitVec 64) :
    chachaCheckAliasB p inLen p outLen = true := by
  simp [chachaCheckAliasB]

public theorem chachaCheckAliasB_disjoint_lt {inPtr inLen outPtr outLen : BitVec 64}
    (hdisj : inPtr.toNat + inLen.toNat ≤ outPtr.toNat) :
    chachaCheckAliasB inPtr inLen outPtr outLen = true := by
  unfold chachaCheckAliasB
  by_cases hbase : (inPtr == outPtr || inLen == 0#64 || outLen == 0#64) = true
  · simp [hbase]
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte]
    have hne : inPtr ≠ outPtr := by
      intro heq
      subst heq
      simp at hbase
    have hlt : inPtr.toNat < outPtr.toNat := by
      have hneNat : inPtr.toNat ≠ outPtr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    have hult : inPtr.ult outPtr = true := by
      simp [BitVec.ult, hlt]
    simp only [hult, ↓reduceIte]
    simp only [BitVec.ule, decide_eq_true_eq]
    have hsub : (outPtr - inPtr).toNat = outPtr.toNat - inPtr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))]
    omega

public theorem chachaCheckAliasB_disjoint_gt {inPtr inLen outPtr outLen : BitVec 64}
    (hdisj : outPtr.toNat + outLen.toNat ≤ inPtr.toNat) :
    chachaCheckAliasB inPtr inLen outPtr outLen = true := by
  unfold chachaCheckAliasB
  by_cases hbase : (inPtr == outPtr || inLen == 0#64 || outLen == 0#64) = true
  · simp [hbase]
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte]
    have hne : inPtr ≠ outPtr := by
      intro heq
      subst heq
      simp at hbase
    have hlt : outPtr.toNat < inPtr.toNat := by
      have hneNat : inPtr.toNat ≠ outPtr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    have hult : inPtr.ult outPtr = false := by
      simp [BitVec.ult]
      omega
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule, decide_eq_true_eq]
    have hsub : (inPtr - outPtr).toNat = inPtr.toNat - outPtr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))]
    omega

public theorem chachaCheckAliasB_partial_overlap {inPtr inLen outPtr outLen : BitVec 64}
    (hin : inLen ≠ 0#64) (hout : outLen ≠ 0#64)
    (hov : (inPtr.toNat < outPtr.toNat ∧ outPtr.toNat < inPtr.toNat + inLen.toNat) ∨
           (outPtr.toNat < inPtr.toNat ∧ inPtr.toNat < outPtr.toNat + outLen.toNat)) :
    chachaCheckAliasB inPtr inLen outPtr outLen = false := by
  unfold chachaCheckAliasB
  have hne : inPtr ≠ outPtr := by
    intro heq
    subst heq
    omega
  have hbase : (inPtr == outPtr || inLen == 0#64 || outLen == 0#64) = false := by
    simp [hne, hin, hout]
  rw [hbase]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hov with ⟨hlt, hgt⟩ | ⟨hlt, hgt⟩
  · have hult : inPtr.ult outPtr = true := by simp [BitVec.ult, hlt]
    simp only [hult, ↓reduceIte]
    have hsub : (outPtr - inPtr).toNat = outPtr.toNat - inPtr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))]
    simp only [BitVec.ule, decide_eq_false_iff_not]
    omega
  · have hult : inPtr.ult outPtr = false := by simp [BitVec.ult]; omega
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : (inPtr - outPtr).toNat = inPtr.toNat - outPtr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))]
    simp only [BitVec.ule, decide_eq_false_iff_not]
    omega

/-- 60-byte BoringSSL ChaCha20-Poly1305 call configuration buffer:
`key32 (32 B) || nonce12 (12 B) || le64(nonceLen) (8 B) || le64(maxOutLen) (8 B)`. -/
@[expose] public def chachaBsslCfg (key32 nonce12 : List UInt8) (nonceLen maxOutLen : Nat) :
    List UInt8 :=
  key32 ++ nonce12 ++ natToLEBytes 8 nonceLen ++ natToLEBytes 8 maxOutLen

public theorem chachaBsslCfg_length {key32 nonce12 : List UInt8}
    (hk : key32.length = 32) (hn : nonce12.length = 12) (nonceLen maxOutLen : Nat) :
    (chachaBsslCfg key32 nonce12 nonceLen maxOutLen).length = 60 := by
  simp [chachaBsslCfg, hk, hn, natToLEBytes_length]

/-- Pure BoringSSL-fidelity `aead_chacha20_poly1305_seal` specification enforcing runtime
`nonceLen = 12`, `pt.length ≤ aeadMaxPtLen`, and `pt.length + 16 ≤ maxOutLen`. -/
@[expose] public def aeadChaChaBsslSealSpec
    (key32 nonce12 aad pt : List UInt8) (nonceLen maxOutLen : Nat) :
    Option (List UInt8) :=
  if decide (nonceLen = 12 ∧ pt.length ≤ aeadMaxPtLen ∧ pt.length + 16 ≤ maxOutLen) then
    some (aeadSealCombined key32 nonce12 aad pt)
  else
    none

/-- Pure BoringSSL-fidelity `aead_chacha20_poly1305_open` specification enforcing runtime
`nonceLen = 12`, `16 ≤ ctTag.length`, `ctTag.length - 16 ≤ aeadMaxPtLen`, and
`ctTag.length - 16 ≤ maxOutLen`. -/
@[expose] public def aeadChaChaBsslOpenSpec
    (key32 nonce12 aad ctTag : List UInt8) (nonceLen maxOutLen : Nat) :
    Option (List UInt8) :=
  if decide (nonceLen = 12 ∧ 16 ≤ ctTag.length ∧
      ctTag.length - 16 ≤ aeadMaxPtLen ∧ ctTag.length - 16 ≤ maxOutLen) then
    let ctLen := ctTag.length - 16
    aead_chacha20_poly1305_open key32 nonce12 aad (ctTag.take ctLen) (ctTag.drop ctLen)
  else
    none

section BsslRfc8439Vectors
set_option maxRecDepth 16384

public theorem rfc8439_sec2_8_2_bssl_seal_vector :
    aeadChaChaBsslSealSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_plaintext 12 130 =
      some (rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag) := by
  decide

public theorem rfc8439_sec2_8_2_bssl_open_vector :
    aeadChaChaBsslOpenSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad (rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag) 12 114 =
      some rfc8439_aead_plaintext := by
  decide

public theorem rfc8439_sec2_8_2_bssl_seal_rejects_bad_nonce_len :
    aeadChaChaBsslSealSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_plaintext 8 130 = none := by
  decide

public theorem rfc8439_sec2_8_2_bssl_seal_rejects_short_max_out :
    aeadChaChaBsslSealSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad rfc8439_aead_plaintext 12 129 = none := by
  decide

public theorem rfc8439_sec2_8_2_bssl_open_rejects_bad_nonce_len :
    aeadChaChaBsslOpenSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad (rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag) 8 114 = none := by
  decide

public theorem rfc8439_sec2_8_2_bssl_open_rejects_short_max_out :
    aeadChaChaBsslOpenSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad (rfc8439_aead_expected_ct ++ rfc8439_aead_expected_tag) 12 113 = none := by
  decide

public theorem rfc8439_sec2_8_2_bssl_open_rejects_tamper_tag :
    let badTag := rfc8439_aead_expected_tag.set 0 (0x1a ^^^ 0x01)
    aeadChaChaBsslOpenSpec rfc8439_aead_key rfc8439_aead_nonce
      rfc8439_aead_aad (rfc8439_aead_expected_ct ++ badTag) 12 114 = none := by
  decide

end BsslRfc8439Vectors

/-! ## 2. DOIT-Safe PHOAS `tqbe` IR Functions -/

/-- `chacha_check_alias(in_p, in_len, out_p, out_len) -> rc`:
branchless (`0` branches) overflow-safe BoringSSL `check_alias`, returning `1` iff valid disjoint
or exact in-place (`in_p == out_p`) or empty, and `0` iff partial overlap. -/
@[expose] public def chachaCheckAliasBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%in_p:l, %in_len:l, %out_p:l, %out_len:l) -> l {
    %same:b = ceql %in_p, %out_p
    %in_zero:b = ceql %in_len, 0
    %out_zero:b = ceql %out_len, 0
    %lt:b = cultl %in_p, %out_p
    %diff_lt:l = sub %out_p, %in_p
    %diff_gt:l = sub %in_p, %out_p
    %ok_lt:b = culel %in_len, %diff_lt
    %ok_gt:b = culel %out_len, %diff_gt
    %ok_lt_i:l = select %ok_lt, 1, 0
    %ok_gt_i:l = select %ok_gt, 1, 0
    %disj_i:l = select %lt, %ok_lt_i, %ok_gt_i
    %same_i:l = select %same, 1, 0
    %iz_i:l = select %in_zero, 1, 0
    %oz_i:l = select %out_zero, 1, 0
    %t0:l = or %same_i, %iz_i
    %t1:l = or %t0, %oz_i
    %rc:l = or %t1, %disj_i
    ret %rc
  }

@[expose] public def chachaCheckAliasFn : Fn :=
  ⟨"chacha_check_alias", [i64, i64, i64, i64], [i64], chachaCheckAliasBody⟩

/-- `chacha_copy_bytes(dst, src, len)`: copy `len` bytes from `src[0..len)` to `dst[0..len)`. -/
@[expose] public def chachaCopyBytesBody : Func [i64, i64, i64] [] :=
  tqbe(%dst:l, %src:l, %len:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %ps:l = add %src, %i
        %pd:l = add %dst, %i
        %v:i8 = load %ps
        store %v, %pd
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

@[expose] public def chachaCopyBytesFn : Fn :=
  ⟨"chacha_copy_bytes", [i64, i64, i64], [], chachaCopyBytesBody⟩

/-- Private 96-byte aligned stack workspace body for `aead_chacha20_poly1305_bssl_seal`:
disjoint from both `out` and `pt`, supporting both disjoint and in-place (`out == pt`) calls. -/
@[expose] public def aeadChaChaBsslSealWorkK {V : Ty → Type} {L : List Ty → Type}
    (out cfg60 aad aad_len pt pt_len : V i64) : Expr V L [i64] :=
  Expr.stackalloc 96 16 (ts := [i64])
    (fun ws72 done =>
      tqbe {
        %tag_p:l = add %out, %pt_len
        %nonce12:l = add %cfg60, 32
        call $chacha20_xor_core(%out, %ws72, %pt, %pt_len, %cfg60, (1:w))
        call $chacha20_block(%ws72, %cfg60, (0:w), %nonce12)
        call $poly1305_aead_mac(%tag_p, %ws72, %aad, %aad_len, %out, %pt_len)
        call $memzero_bytes(%ws72, (88:l))
        jmp @done((1:l))
      })
    (fun (rc, ()) => Expr.ret (.var rc, ()))

/-- `aead_chacha20_poly1305_bssl_seal(out, cfg60, aad, aad_len, pt, pt_len) -> rc`:
BoringSSL-fidelity RFC 8439 §2.8 AEAD seal with `check_alias`, `nonce_len == 12`,
`pt_len ≤ aeadMaxPtLen`, `pt_len + 16 ≤ max_out_len`, early-error zeroization of
`out[0..max_out_len)`, and a private 96-byte stack workspace (`Expr.stackalloc 96 16`). -/
@[expose] public def aeadChaChaBsslSealBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %cfg60:l, %aad:l, %aad_len:l, %pt:l, %pt_len:l) -> l {
    %p_nlen:l = add %cfg60, 44
    %nonce_len:l = load %p_nlen
    %p_max:l = add %cfg60, 52
    %max_out_len:l = load %p_max
    %alias_ok:l = call $chacha_check_alias(%pt, %pt_len, %out, %max_out_len)
    %alias_bad:b = ceql %alias_ok, 0
    jnz %alias_bad, { ret 0 }, {
      @fail() {
        call $memzero_bytes(%out, %max_out_len)
        ret 0
      }
      %bad_nlen:b = cnel %nonce_len, 12
      jnz %bad_nlen, @fail(), {
        %too_long:b = cugtl %pt_len, 274877906880
        jnz %too_long, @fail(), {
          %need_len:l = add %pt_len, 16
          %short_out:b = cugtl %need_len, %max_out_len
          jnz %short_out, @fail(), {
            ⟨aeadChaChaBsslSealWorkK out cfg60 aad aad_len pt pt_len⟩
          }
        }
      }
    }
  }

@[expose] public def aeadChaChaBsslSealFn : Fn :=
  ⟨"aead_chacha20_poly1305_bssl_seal",
    [i64, i64, i64, i64, i64, i64], [i64], aeadChaChaBsslSealBody⟩

/-- Private 96-byte aligned stack workspace body for `aead_chacha20_poly1305_bssl_open`:
`ws72 = p[0..72)` and `calc_tag = p[72..88)` are strictly disjoint from `ct_tag + ct_len` even
when `out == ct_tag`, eliminating the in-place tag-clobber vulnerability. -/
@[expose] public def aeadChaChaBsslOpenWorkK {V : Ty → Type} {L : List Ty → Type}
    (out cfg60 max_out_len aad aad_len ct_tag ct_len : V i64) : Expr V L [i64] :=
  Expr.stackalloc 96 16 (ts := [i64])
    (fun ws72 done =>
      tqbe {
        %tag_in:l = add %ct_tag, %ct_len
        %calc_tag:l = add %ws72, 72
        %nonce12:l = add %cfg60, 32
        call $chacha20_block(%ws72, %cfg60, (0:w), %nonce12)
        call $poly1305_aead_mac(%calc_tag, %ws72, %aad, %aad_len, %ct_tag, %ct_len)
        %ok:l = call $ct_eq16(%tag_in, %calc_tag)
        call $chacha20_xor_core(%out, %ws72, %ct_tag, %ct_len, %cfg60, (1:w))
        %keep:b = ceql %ok, 1
        call $ct_mask_bytes(%out, %max_out_len, %keep)
        call $memzero_bytes(%ws72, (88:l))
        jmp @done(%ok)
      })
    (fun (rc, ()) => Expr.ret (.var rc, ()))

/-- `aead_chacha20_poly1305_bssl_open(out, cfg60, aad, aad_len, ct_tag, ct_tag_len) -> rc`:
BoringSSL-fidelity constant-time RFC 8439 §2.8 AEAD open with `check_alias`, `nonce_len == 12`,
`ct_tag_len ≥ 16`, `ct_len ≤ aeadMaxPtLen`, `ct_len ≤ max_out_len`, early-error zeroization of
`out[0..max_out_len)`, private 96-byte stack workspace (`Expr.stackalloc 96 16`), and branchless
`ct_mask_bytes(out, max_out_len, ok == 1)`. -/
@[expose] public def aeadChaChaBsslOpenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %cfg60:l, %aad:l, %aad_len:l, %ct_tag:l, %ct_tag_len:l) -> l {
    %p_nlen:l = add %cfg60, 44
    %nonce_len:l = load %p_nlen
    %p_max:l = add %cfg60, 52
    %max_out_len:l = load %p_max
    %alias_ok:l = call $chacha_check_alias(%ct_tag, %ct_tag_len, %out, %max_out_len)
    %alias_bad:b = ceql %alias_ok, 0
    jnz %alias_bad, { ret 0 }, {
      @fail() {
        call $memzero_bytes(%out, %max_out_len)
        ret 0
      }
      %bad_nlen:b = cnel %nonce_len, 12
      jnz %bad_nlen, @fail(), {
        %too_short:b = cultl %ct_tag_len, 16
        jnz %too_short, @fail(), {
          %ct_len:l = sub %ct_tag_len, 16
          %too_long:b = cugtl %ct_len, 274877906880
          jnz %too_long, @fail(), {
            %short_out:b = cugtl %ct_len, %max_out_len
            jnz %short_out, @fail(), {
              ⟨aeadChaChaBsslOpenWorkK out cfg60 max_out_len aad aad_len ct_tag ct_len⟩
            }
          }
        }
      }
    }
  }

@[expose] public def aeadChaChaBsslOpenFn : Fn :=
  ⟨"aead_chacha20_poly1305_bssl_open",
    [i64, i64, i64, i64, i64, i64], [i64], aeadChaChaBsslOpenBody⟩

/-- `aead_chacha20_poly1305_bssl_open_inplace_entry(buf, cfg60, aad, aad_len, src_ct_tag,
ct_tag_len) -> rc`: copies `src_ct_tag[0..ct_tag_len)` into `buf[0..ct_tag_len)` and invokes
`aead_chacha20_poly1305_bssl_open` with exact `out == in == buf`. -/
@[expose] public def aeadChaChaInplaceOpenEntryBody :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%buf:l, %cfg60:l, %aad:l, %aad_len:l, %src_ct_tag:l, %ct_tag_len:l) -> l {
    call $chacha_copy_bytes(%buf, %src_ct_tag, %ct_tag_len)
    %rc:l = call $aead_chacha20_poly1305_bssl_open(%buf, %cfg60, %aad, %aad_len, %buf, %ct_tag_len)
    ret %rc
  }

@[expose] public def aeadChaChaInplaceOpenEntryFn : Fn :=
  ⟨"aead_chacha20_poly1305_bssl_open_inplace_entry",
    [i64, i64, i64, i64, i64, i64], [i64], aeadChaChaInplaceOpenEntryBody⟩

/-! ## 3. Complete BoringSSL-Fidelity Module Bundle & Static Certificates -/

/-- Complete 21-function BoringSSL-fidelity ChaCha20-Poly1305 module in callee-first order. -/
@[expose] public def chaChaPolyBsslFns : List Fn :=
  chaChaPolyFns ++
    [ chachaCheckAliasFn
    , chachaCopyBytesFn
    , aeadChaChaBsslSealFn
    , aeadChaChaBsslOpenFn
    , aeadChaChaInplaceOpenEntryFn ]

@[expose] public def chaChaPolyBsslMod : Module := ⟨chaChaPolyBsslFns, [], [], []⟩

public theorem chachaCheckAliasBody_wf : Func.Wf chachaCheckAliasBody := by t_wf_reify
public theorem chachaCopyBytesBody_wf : Func.Wf chachaCopyBytesBody := by t_wf_reify
public theorem aeadChaChaBsslSealBody_wf : Func.Wf aeadChaChaBsslSealBody := by t_wf_reify
public theorem aeadChaChaBsslOpenBody_wf : Func.Wf aeadChaChaBsslOpenBody := by t_wf_reify
public theorem aeadChaChaInplaceOpenEntryBody_wf :
    Func.Wf aeadChaChaInplaceOpenEntryBody := by t_wf_reify

public theorem chaChaPolyBsslMod_checkAcyclic :
    chaChaPolyBsslMod.checkAcyclic = true := by t_kernel_rfl

public theorem chaChaPolyBsslMod_doitSafe :
    chaChaPolyBsslMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

end LeanQbe.T.Examples.Crypto.ChaChaPoly
