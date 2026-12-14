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
public import LeanQbe.T.InlineLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.Sha512.Program
public import LeanQbe.T.Examples.Crypto.Sha512.Ctx
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed BoringSSL TLS 1.3 Full Module Composition (`BoringSsl.FullMod`)

Composes the 5 formally verified BoringSSL cryptographic primitive modules
(`bsslHmacHkdfMod`, `boringSha384Mod`, `aesGcmBsslMod`, `chaChaPolyBsslMod`,
`x25519BsslMod`) together with the upstream-faithful C++0 `.data.rel.ro` TLS 1.3
handshake stack (`LibCrypto`, `Record`, `KeySchedule`, `Handshake`) into the single
self-contained closed module `bsslTls13FullMod` (`0` externs, `0` exits, `0`
`call_table`s, genuine `.fnPtr`/`.callInd` + `.roPtr` `.data.rel.ro` relocations).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.FullMod

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake

public section

/-- Non-overlapping streaming `SHA512_CTX` helpers required by RFC 8032 Ed25519. -/
@[expose] public def bsslSha512ExtraFns : List Fn :=
  [ LeanQbe.T.Examples.Crypto.Sha512.sha512InitIvFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512MemzeroFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512CopyBytesFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.opensslCleanseFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxStoreBeNFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxInitFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxUpdate208Fn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxFinal208Fn ]

/-- Non-overlapping RFC 8032 Ed25519 functions (omitting the 7 reused `X25519` field ops). -/
@[expose] public def bsslEd25519ExtraFns : List Fn :=
  LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod.fns.drop 7

/-- Topological concatenation of the verified BoringSSL cryptographic primitive
modules (`SHA-256`/`HMAC`/`HKDF`, `SHA-384`, `AES-GCM`, `ChaCha20-Poly1305`, `X25519`,
`SHA-512` streaming, `Ed25519`, and `P-256` ECDHE). -/
@[expose] public def bsslCryptoBaseFns : List Fn :=
  LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
  LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
  LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
  LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++
  bsslSha512ExtraFns ++
  bsslEd25519ExtraFns ++
  LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns

/-- Topological concatenation of the C++0 `.data.rel.ro` BoringSSL TLS 1.3 chunks. -/
@[expose] public def bsslC0ppFns : List Fn :=
  bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
  bssl_hs_prim_fns ++ bssl_hs_enc_fns ++ bssl_asym_fns ++
  bssl_hs_fsm_fns ++ bssl_wire_fns ++ bssl_srv_ch_fns ++ bssl_srv_flight_fns ++ bssl_srv_fsm_fns

/-- Complete closed BoringSSL TLS 1.3 function list in strict callee-before-caller order. -/
@[expose] public def bsslTls13FullFns : List Fn :=
  bsslCryptoBaseFns ++ bsslC0ppFns

/-- All `.rodata` and `.data.rel.ro` definitions across the BoringSSL TLS 1.3 module. -/
@[expose] public def bsslTls13AllRodata : List RodataDef :=
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod.rodata ++
  bssl_lc_core_rodata ++ bssl_lc_evp_rodata ++ bssl_rec_rodata ++
  bssl_hs_prim_rodata ++ bssl_hs_enc_rodata ++ bssl_asym_rodata ++
  bssl_hs_fsm_rodata ++ bssl_wire_rodata ++ bssl_srv_ch_rodata ++ bssl_srv_flight_rodata ++
  bssl_srv_fsm_rodata

/-- Closed BoringSSL TLS 1.3 module (`0` externs, `0` exits, real `.data.rel.ro`). -/
@[expose] public def bsslTls13FullMod : Module :=
  ⟨bsslTls13FullFns, [], [], bsslTls13AllRodata⟩

public theorem bsslTls13FullMod_externs : bsslTls13FullMod.externs = [] := rfl
public theorem bsslTls13FullMod_exits : bsslTls13FullMod.exits = [] := rfl

public theorem bsslTls13FullMod_allNamesNodup : bsslTls13FullMod.allNamesNodup :=
  Module.allNamesNodup_of_checkAllNamesNodup (by t_kernel_rfl)

public theorem bsslTls13FullMod_rodataWf : bsslTls13FullMod.rodataWf :=
  Module.rodataWf_of_checkRodataWf (by t_kernel_rfl)

public theorem bsslTls13FullMod_has_relocs :
    bsslTls13FullMod.rodata.any RodataDef.hasRelocs = true := by
  have h := bssl_hs_fsm_has_relocs
  change bssl_hs_fsm_rodata.any RodataDef.hasRelocs = true at h
  simp only [bsslTls13FullMod, bsslTls13AllRodata, List.any_append, Bool.or_eq_true]
  exact Or.inr h

mutual
  @[expose] public def bsslExprNoCallTable {rs : List Ty} :
      Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
    | .let_ _ k => bsslExprNoCallTable (k (Tup.units _))
    | .roAddr _ k | .fnAddr _ k | .load _ _ k => bsslExprNoCallTable (k ())
    | .store _ _ k => bsslExprNoCallTable k
    | .call _ (bs := bs) _ k _ => bsslExprNoCallTable (k (Tup.units bs))
    | .callTable _ _ _ _ => false
    | .callInd _ (bs := bs) _ k => bsslExprNoCallTable (k (Tup.units bs))
    | .stackalloc _ _ (ts := ts) body k =>
        bsslExprNoCallTable (body () ()) && bsslExprNoCallTable (k (Tup.units ts))
    | .jnz _ t e => bsslExprNoCallTable t && bsslExprNoCallTable e
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
    | .group (sig := sig) bodies k =>
        bsslBlocksNoCallTable (bodies (Tup.units sig)) && bsslExprNoCallTable (k (Tup.units sig))

  @[expose] public def bsslBlocksNoCallTable {rs : List Ty} :
      {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
    | _, .nil => true
    | _, .cons b bs => bsslExprNoCallTable (b (Tup.units _)) && bsslBlocksNoCallTable bs
end

@[expose] public def bsslFnNoCallTable (f : Fn) : Bool :=
  bsslExprNoCallTable (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

private theorem hmac_no_ct :
    LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem sha384_no_ct :
    LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem aes_no_ct :
    LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem chacha_no_ct :
    LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem x25519_no_ct :
    LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem sha512_no_ct :
    bsslSha512ExtraFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem ed25519_no_ct :
    bsslEd25519ExtraFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem p256_no_ct :
    LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl
private theorem c0pp_no_ct :
    bsslC0ppFns.all bsslFnNoCallTable = true := by
  t_kernel_rfl

public theorem bsslTls13FullMod_no_callTables :
    bsslTls13FullMod.fns.all bsslFnNoCallTable = true := by
  have h1 := hmac_no_ct; have h2 := sha384_no_ct; have h3 := aes_no_ct
  have h4 := chacha_no_ct; have h5 := x25519_no_ct; have h6 := sha512_no_ct
  have h7 := ed25519_no_ct; have h8 := p256_no_ct; have h9 := c0pp_no_ct
  simp only [bsslTls13FullMod, bsslTls13FullFns, bsslCryptoBaseFns, List.all_append,
    Bool.and_eq_true] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

public theorem bsslTls13FullMod_uses_callInd :
    bsslModUsesCallInd bsslTls13FullMod = true := by
  have h := bssl_hs_fsm_uses_callInd
  change bssl_hs_fsm_fns.any (fun fn => bsslTflatHasCallInd (reifyFunc fn.body)) = true at h
  simp only [bsslModUsesCallInd, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    List.any_append, Bool.or_eq_true] at h ⊢
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))

public theorem c0pp_callsOk :
    Module.checkFnsCallsOk [] [] (bsslCryptoBaseFns.map Fn.sig) bsslC0ppFns = true := by
  t_kernel_rfl

public theorem c0pp_wf : ∀ fn ∈ bsslC0ppFns, fn.Wf := by
  intro fn hmem
  simp only [bsslC0ppFns, List.mem_append] at hmem
  rcases hmem with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact bssl_lc_core_fns_wf fn h
  · exact bssl_lc_evp_fns_wf fn h
  · exact bssl_rec_fns_wf fn h
  · exact bssl_hs_prim_fns_wf fn h
  · exact bssl_hs_enc_fns_wf fn h
  · exact bssl_asym_fns_wf fn h
  · exact bssl_hs_fsm_fns_wf fn h
  · exact bssl_wire_fns_wf fn h
  · exact bssl_srv_ch_fns_wf fn h
  · exact bssl_srv_flight_fns_wf fn h
  · exact bssl_srv_fsm_fns_wf fn h

public theorem bsslTls13FullMod_roOk :
    ∀ fn ∈ bsslTls13FullMod.fns, fn.roOk bsslTls13FullMod.roNames := by
  intro fn hmem
  apply Fn.roOk_of_checkRoOk
  have h1 : LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h2 : LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h3 : LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h4 : LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h5 : LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h6 : bsslSha512ExtraFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h7 : bsslEd25519ExtraFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h8 : LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns.all
      (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have h9 : bsslC0ppFns.all (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by t_kernel_rfl
  have hall : bsslTls13FullMod.fns.all (Fn.checkRoOk bsslTls13FullMod.roNames) = true := by
    simp only [bsslTls13FullMod, bsslTls13FullFns, bsslCryptoBaseFns, List.all_append,
      Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact List.all_eq_true.mp hall fn hmem

#assert_std3 bsslTls13FullMod_externs
#assert_std3 bsslTls13FullMod_exits
#assert_std3 bsslTls13FullMod_allNamesNodup
#assert_std3 bsslTls13FullMod_rodataWf
#assert_std3 bsslTls13FullMod_has_relocs
#assert_std3 bsslTls13FullMod_no_callTables
#assert_std3 bsslTls13FullMod_uses_callInd
#assert_std3 c0pp_callsOk
#assert_std3 c0pp_wf
#assert_std3 bsslTls13FullMod_roOk

end

end LeanQbe.T.Examples.BoringSsl.FullMod
