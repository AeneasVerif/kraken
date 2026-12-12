/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.FlatLemmas

/-!
# Upstream BoringSSL-Fidelity HKDF-SHA256 IR, DOIT Safety, & CT Specs (`BoringHkdf`)

Delivers exact upstream BoringSSL (`include/openssl/hkdf.h`, `crypto/fipsmodule/hkdf/hkdf.cc.inc`)
API fidelity alongside the untouched legacy `HmacHkdf` module:
1. `hkdf_extract_sha256_bssl(out_key, secret, secret_len, salt, salt_len, work)`:
   matches BoringSSL's `(secret, salt)` parameter order (`secret` / IKM **before** `salt`),
   computing `HMAC-SHA256(key = salt, msg = secret)`.
2. `hkdf_extract_sha256_bssl_outlen(out_ws, out_len, secret, secret_len, salt, salt_len)`:
   exact 6-argument BoringSSL `HKDF_extract` parameter order (with `digest = SHA-256`),
   writing `*out_len = 32` when `out_len != NULL` and cleansing the `576`-byte scratch tail.
3. `hkdf_expand_sha256_bssl(out_ws, okm_len, prk, prk_len, info, info_len)`:
   removes the legacy `prk_len < 32` rejection so all `0 ≤ prk_len < maxMsgBytes` are accepted,
   matching `crypto/fipsmodule/hkdf/hkdf.cc.inc:62-114`.
4. `bsslHmacHkdfMod` (`20` functions, `0` `stackAlloc`, `0` `extern`, `0` `.rodata`, `0` ISA
   imports), verified acyclic (`checkAcyclic = true`), well-formed (`Fn.Wf`), and statically
   DOIT-safe (`fnIsDoitSafe = true`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit

/-! ## 1. BoringSSL-Order Pure Mathematical Specs -/

/-- Upstream BoringSSL `HKDF_extract` specification: `secret` (IKM) precedes `salt`, computing
`HMAC-SHA256(key = salt, msg = secret)` (`crypto/fipsmodule/hkdf/hkdf.cc.inc:44-60`). -/
@[expose] public def hkdfExtractBssl (secret salt : List UInt8) : List UInt8 :=
  hmacSha256 salt secret

public theorem hkdfExtractBssl_eq_hkdfExtract (secret salt : List UInt8) :
    hkdfExtractBssl secret salt = hkdfExtract salt secret :=
  (hkdfExtract_eq_hmacSha256 salt secret).symm

public theorem hkdfExtractBssl_length (secret salt : List UInt8) :
    (hkdfExtractBssl secret salt).length = 32 :=
  hmacSha256_length salt secret

set_option maxRecDepth 16384 in
/-- Explicit non-commutativity witness confirming `hkdfExtractBssl secret salt` computes
`HMAC(salt, secret)` and NOT `HMAC(secret, salt)`. -/
public theorem hkdfExtractBssl_noncomm_witness :
    hkdfExtractBssl [0x0b] [0x01] = hmacSha256 [0x01] [0x0b] ∧
    hkdfExtractBssl [0x0b] [0x01] ≠ hmacSha256 [0x0b] [0x01] :=
  ⟨rfl, by decide⟩

/-- Upstream BoringSSL `HKDF_expand` admission predicate: permits **all** `0 ≤ prk_len < 2^60`
(no `prk_len < 32` rejection), matching `crypto/fipsmodule/hkdf/hkdf.cc.inc:62-114`. -/
@[expose] public def hkdfExpandBsslValid (okmLen prkLen infoLen : BitVec 64) : Prop :=
  okmLen.toNat ≤ hkdfMaxOkmBytes ∧ prkLen.toNat < maxMsgBytes ∧ infoLen.toNat < maxMsgBytes

public instance (okmLen prkLen infoLen : BitVec 64) :
    Decidable (hkdfExpandBsslValid okmLen prkLen infoLen) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Short `prk_len < 32` (including `0`, `16`, `31`) is explicitly admitted by BoringSSL. -/
public theorem hkdfExpandBsslValid_short_prk (okmLen prkLen infoLen : BitVec 64)
    (hokm : okmLen.toNat ≤ hkdfMaxOkmBytes) (hshort : prkLen.toNat < 32)
    (hinfo : infoLen.toNat < maxMsgBytes) :
    hkdfExpandBsslValid okmLen prkLen infoLen :=
  ⟨hokm, Nat.lt_trans hshort (by decide), hinfo⟩

/-- Total byte size of `out_ws` for `hkdf_extract_sha256_bssl_outlen`: `32B` PRK + `576B` work. -/
@[expose] public def hkdfExtractOutlenWsBytes : Nat := 32 + hmacWorkBytes

/-! ## 2. BoringSSL-Fidelity `tqbe` IR Functions -/

/-- BoringSSL-order `hkdf_extract_sha256_bssl(out_key, secret, secret_len, salt, salt_len, work)`:
`secret` (IKM) precedes `salt`, delegating to `hmac_sha256(out_key, salt, salt_len, secret,
secret_len, work)` and cleansing `work` (`576B`). -/
@[expose] public def hkdfExtractBsslBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_key:l, %secret:l, %secret_len:l, %salt:l, %salt_len:l, %work:l) -> l {
    %r:l = call $hmac_sha256(%out_key, %salt, %salt_len, %secret, %secret_len, %work)
    ret %r
  }

@[expose] public def hkdfExtractBsslFn : Fn :=
  ⟨"hkdf_extract_sha256_bssl", [i64, i64, i64, i64, i64, i64], [i64], hkdfExtractBsslBody⟩

/-- Exact 6-argument BoringSSL `HKDF_extract` signature (specialized to SHA-256):
`hkdf_extract_sha256_bssl_outlen(out_ws, out_len, secret, secret_len, salt, salt_len) -> 1 | 0`.
Writes 32-byte PRK at `out_ws + 0`, uses and cleanses `576`-byte scratch at `out_ws + 32`,
and stores `*out_len = 32` when `out_len != NULL`. -/
@[expose] public def hkdfExtractBsslOutlenBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_ws:l, %out_len:l, %secret:l, %secret_len:l, %salt:l, %salt_len:l) -> l {
    %work:l = add %out_ws, 32
    %r:l = call $hmac_sha256(%out_ws, %salt, %salt_len, %secret, %secret_len, %work)
    %ok:b = ceql %r, 1
    jnz %ok, {
      %has_len:b = cnel %out_len, 0
      jnz %has_len, {
        store (32:l), %out_len
        ret 1
      }, {
        ret 1
      }
    }, {
      ret 0
    }
  }

@[expose] public def hkdfExtractBsslOutlenFn : Fn :=
  ⟨"hkdf_extract_sha256_bssl_outlen", [i64, i64, i64, i64, i64, i64], [i64],
    hkdfExtractBsslOutlenBody⟩

/-- BoringSSL-fidelity `hkdf_expand_sha256_bssl(out_ws, okm_len, prk, prk_len, info, info_len)`:
accepts **all** `0 ≤ prk_len < maxMsgBytes` (no `prk_len < 32` rejection), cleanses the
`680`-byte scratch tail at `out_ws + okm_len`, and returns `1` on success / `0` on error. -/
@[expose] public def hkdfExpandBsslBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%out_ws:l, %okm_len:l, %prk:l, %prk_len:l, %info:l, %info_len:l) -> l {
    %bad_okm:b = cugtl %okm_len, 8160
    jnz %bad_okm, { ret 0 }, {
      %big_prk:b = cugel %prk_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
      jnz %big_prk, { ret 0 }, {
        %big_info:b = cugel %info_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
        jnz %big_info, { ret 0 }, {
          %ws:l = add %out_ws, %okm_len
          %zero_okm:b = ceql %okm_len, 0
          jnz %zero_okm, {
            call $hmac_memzero(%ws, (680:l))
            ret 1
          }, {
            %ctx:l = add %ws, 256
            %kblk:l = add %ws, 416
            %ipad:l = add %ws, 480
            %opad:l = add %ws, 544
            %idig:l = add %ws, 608
            %tbuf:l = add %ws, 640
            %cbuf:l = add %ws, 672
            %ipad_w:l = copy imm ⟨ipadWord64⟩
            %opad_w:l = copy imm ⟨opadWord64⟩
            call $sha256_init_k(%ws)
            call $hmac_norm_key(%kblk, %prk, %prk_len, %ws, %ctx)
            call $hmac_xor_pad64(%ipad, %kblk, %ipad_w)
            call $hmac_xor_pad64(%opad, %kblk, %opad_w)
            %okm31:l = add %okm_len, 31
            %nblk:l = lshr %okm31, 5
            loop @elp(%idx:l = 0, %plen:l = 0) -> @edone() {
              %ctr:l = add %idx, 1
              %ctr8:i8 = trunc %ctr
              store %ctr8, %cbuf
              call $sha256_init_iv(%ctx)
              %t1:l = call $sha256_ctx_update(%ctx, (0:l), %ipad, (64:l), %ws)
              %t2:l = call $sha256_ctx_update(%ctx, %t1, %tbuf, %plen, %ws)
              %t3:l = call $sha256_ctx_update(%ctx, %t2, %info, %info_len, %ws)
              %t4:l = call $sha256_ctx_update(%ctx, %t3, %cbuf, (1:l), %ws)
              call $sha256_ctx_final(%idig, %ctx, %t4, %ws)
              call $hmac_outer_hash(%tbuf, %opad, %idig, %ws, %ctx)
              %written:l = shl %idx, 5
              %rem_out:l = sub %okm_len, %written
              %is_part:b = cultl %rem_out, 32
              %take_l:l = select %is_part, %rem_out, 32
              %odst:l = add %out_ws, %written
              call $hmac_copy_bytes(%odst, %tbuf, %take_l)
              %nidx:l = add %idx, 1
              %more:b = cultl %nidx, %nblk
              jnz %more, continue @elp(%nidx, (32:l)), break @edone()
            }
            call $hmac_memzero(%ws, (680:l))
            ret 1
          }
        }
      }
    }
  }

@[expose] public def hkdfExpandBsslFn : Fn :=
  ⟨"hkdf_expand_sha256_bssl", [i64, i64, i64, i64, i64, i64], [i64], hkdfExpandBsslBody⟩

/-! ## 3. Complete BoringSSL HKDF `Module`, WF, Acyclicity, & Static DOIT Safety -/

/-- 20-function topological module combining the 17 shared SHA-256 / HMAC-SHA256 primitives
with the 3 upstream BoringSSL-fidelity HKDF-SHA256 procedures. -/
@[expose] public def bsslHmacHkdfFns : List Fn :=
  [sha256InitKFn, sha256InitIvFn, sha256StoreBeFn, ctEq32Fn, hmacMemzeroFn,
   hmacCopyBytesFn, hmacXorPad64Fn, sha256CompressWFn, sha256CompressBlocksFn,
   sha256CtxUpdateFn, sha256CtxFinalFn, sha256HashKFn, sha256HashFn, hmacNormKeyFn,
   hmacOuterHashFn, hmacSha256Fn, hmacSha256VerifyFn,
   hkdfExtractBsslFn, hkdfExtractBsslOutlenFn, hkdfExpandBsslFn]

@[expose] public def bsslHmacHkdfMod : Module := ⟨bsslHmacHkdfFns, [], [], []⟩

public theorem hkdfExtractBssl_wf : Fn.Wf hkdfExtractBsslFn := by t_wf_reify
public theorem hkdfExtractBsslOutlen_wf : Fn.Wf hkdfExtractBsslOutlenFn := by t_wf_reify
public theorem hkdfExpandBssl_wf : Fn.Wf hkdfExpandBsslFn := by t_wf_reify

public theorem bsslHmacHkdfMod_acyclic : bsslHmacHkdfMod.checkAcyclic = true := by t_kernel_rfl

public theorem bsslHmacHkdfMod_fn_wf : ∀ fn ∈ bsslHmacHkdfMod.fns, fn.Wf := fun _ h => by
  simp only [bsslHmacHkdfMod, bsslHmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sha256InitK_wf
  · exact sha256InitIv_wf
  · exact sha256StoreBe_wf
  · exact ctEq32_wf
  · exact hmacMemzero_wf
  · exact hmacCopyBytes_wf
  · exact hmacXorPad64_wf
  · exact sha256CompressW_wf
  · exact sha256CompressBlocks_wf
  · exact sha256CtxUpdate_wf
  · exact sha256CtxFinal_wf
  · exact sha256HashK_wf
  · exact sha256Hash_wf
  · exact hmacNormKey_wf
  · exact hmacOuterHash_wf
  · exact hmacSha256_wf
  · exact hmacSha256Verify_wf
  · exact hkdfExtractBssl_wf
  · exact hkdfExtractBsslOutlen_wf
  · exact hkdfExpandBssl_wf

public theorem hkdfExtractBssl_doitSafe : fnIsDoitSafe hkdfExtractBsslFn = true := by t_kernel_rfl
public theorem hkdfExtractBsslOutlen_doitSafe : fnIsDoitSafe hkdfExtractBsslOutlenFn = true := by
  t_kernel_rfl
public theorem hkdfExpandBssl_doitSafe : fnIsDoitSafe hkdfExpandBsslFn = true := by t_kernel_rfl

/-- Static DOIT safety across all 20 procedures of `bsslHmacHkdfMod`. -/
public theorem bsslHmacHkdf_all_doitSafe :
    bsslHmacHkdfMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 4. `ObsSem.ct` Public Leakage Models & CT Environment -/

@[expose] public def hkdfExtractBsslLeak
    (out_key secret secret_len salt salt_len work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha256"] ++ hmacSha256Leak out_key salt salt_len secret secret_len work

@[expose] public def hkdfExtractBsslOutlenLeak
    (out_ws out_len secret secret_len salt salt_len : BitVec 64) : LeakTrace :=
  [.call "hmac_sha256"] ++ hmacSha256Leak out_ws salt salt_len secret secret_len (out_ws + 32) ++
  if salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes then
    if out_len ≠ 0#64 then [.branch true, .branch true, .store i64 out_len]
    else [.branch true, .branch false]
  else [.branch false]

@[expose] public def hkdfExpandBsslLeak
    (out_ws okm_len prk prk_len info info_len : BitVec 64) : LeakTrace :=
  if (8160#64).ult okm_len then [.branch true]
  else if (BitVec.ofNat 64 maxMsgBytes).ule prk_len then
    [.branch false, .branch true]
  else if (BitVec.ofNat 64 maxMsgBytes).ule info_len then
    [.branch false, .branch false, .branch true]
  else if okm_len = 0#64 then
    [.branch false, .branch false, .branch false, .branch true,
     .call "hmac_memzero"] ++ hmacMemzeroLeak (out_ws + okm_len) 680#64
  else
    let ws := out_ws + okm_len; let nblk := ((okm_len + 31#64) >>> (5 : Nat)).toNat
    [.branch false, .branch false, .branch false, .branch false,
     .call "sha256_init_k"] ++ sha256InitKLeak ws ++
    [.call "hmac_norm_key"] ++ hmacNormKeyLeak (ws + 416) prk prk_len ws (ws + 256) ++
    [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 480) (ws + 416) ++
    [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 544) (ws + 416) ++
    doWhileLeak 0 nblk (hkdfExpandIterLeak out_ws okm_len info info_len) ++
    [.call "hmac_memzero"] ++ hmacMemzeroLeak ws 680#64

@[expose] public def hkdfExtractBsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_key, secret, secret_len, salt, salt_len, work, ()) m tr Q _ =>
    ctSpecCond1 (salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes)
      (region out_key 32 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆
        region work hmacWorkBytes)
      (hkdfExtractBsslLeak out_key secret secret_len salt salt_len work) Q m tr

@[expose] public def hkdfExtractBsslOutlenCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, out_len, secret, secret_len, salt, salt_len, ()) m tr Q _ =>
    ctSpecCond1 (salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes)
      (region out_ws hkdfExtractOutlenWsBytes ⋆
        (if out_len = 0#64 then emp else region out_len 8) ⋆
        region secret secret_len.toNat ⋆ region salt salt_len.toNat)
      (hkdfExtractBsslOutlenLeak out_ws out_len secret secret_len salt salt_len) Q m tr

@[expose] public def hkdfExpandBsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len, ()) m tr Q _ =>
    ctSpecCond1 (hkdfExpandBsslValid okm_len prk_len info_len)
      (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat)
      (hkdfExpandBsslLeak out_ws okm_len prk prk_len info info_len) Q m tr

/-- Closed `ObsSem.ct` environment extending `hmacHkdfCtEnv` with the 3 BoringSSL HKDF specs. -/
@[expose] public def bsslHmacHkdfCtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "hkdf_extract_sha256_bssl",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslCtSpec
    | "hkdf_extract_sha256_bssl_outlen",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslOutlenCtSpec
    | "hkdf_expand_sha256_bssl",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExpandBsslCtSpec
    | f', as', bs' => hmacHkdfCtEnv.call f' as' bs'

end LeanQbe.T.Examples.Crypto.HmacHkdf
