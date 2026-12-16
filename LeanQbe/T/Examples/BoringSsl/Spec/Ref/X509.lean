/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Der

/-!
# BoringSSL Ed25519 & X.509 Chain Verification Reference Spec (`Spec.Ref.X509`)

Pure `[P-Spec]` specification of RFC 8032 Ed25519 signing/verification (`ed25519ScalarIsCanonical`,
`ed25519VerifySpec`, `ed25519SignSpec`) and X.509 v3 Ed25519 certificate & chain verification
(`verifyEd25519CertDer`, `verifyChainRev`, `verifyEd25519CertChain`) (`0` theorems, `0` `meta
import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref

/-- RFC 8032 §5.1.7 canonical scalar check `s < L` on a 32-byte little-endian scalar. -/
def ed25519ScalarIsCanonical (s32 : List UInt8) : Bool :=
  s32.length == 32 && decide (Ed25519.leBytesToNat s32 < Ed25519.edL)

/-- Pure RFC 8032 §5.1.7 Ed25519 verification matching `bssl_ed25519_verify`
(`Asymmetric.lean:127-172`). -/
def ed25519VerifySpec (pub32 msg sig64 : List UInt8) : Bool :=
  if pub32.length != 32 || sig64.length != 64 then false
  else
    let rBytes := sig64.take 32
    let sBytes := sig64.drop 32
    if !ed25519ScalarIsCanonical sBytes then false
    else match Ed25519.edPointDecode pub32, Ed25519.edPointDecode rBytes with
    | some aPt, some rPt =>
      let h64 := Sha512.Spec.sha512 (rBytes ++ pub32 ++ msg)
      let k32 := Ed25519.edScalarReduceBytes h64
      let lhsEnc := Ed25519.edScalarmultBaseSpec sBytes
      let kaPt := Ed25519.edScalarmult (Ed25519.leBytesToNat k32) aPt
      let rhsEnc := Ed25519.edPointEncode (Ed25519.edPointAdd rPt kaPt)
      lhsEnc == rhsEnc
    | _, _ => false

/-- Pure RFC 8032 §5.1.6 Ed25519 signing matching `bssl_ed25519_sign`
(`Asymmetric.lean:176-259`). -/
def ed25519SignSpec (seed32 msg : List UInt8) : Option (List UInt8) :=
  if seed32.length != 32 then none
  else
    let az := Sha512.Spec.sha512 seed32
    let aRaw := az.take 32
    let prefix32 := az.drop 32
    let aClamped := Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat (Ed25519.leBytesToNat aRaw))
    let pub32 := Ed25519.edDerivePubkeySpec aRaw
    let rHash := Sha512.Spec.sha512 (prefix32 ++ msg)
    let r32 := Ed25519.edScalarReduceBytes rHash
    let sigR := Ed25519.edScalarmultBaseSpec r32
    let kHash := Sha512.Spec.sha512 (sigR ++ pub32 ++ msg)
    let k32 := Ed25519.edScalarReduceBytes kHash
    let sigS := Ed25519.edScalarMulAddBytes k32 aClamped r32
    some (sigR ++ sigS)

/-- Verify a single DER-encoded Ed25519 certificate under `trustedCaPk32`, returning its
32-byte subject public key (`bssl_x509_verify_ed25519{_ca}_der`). -/
def verifyEd25519CertDer (certDer trustedCaPk32 : List UInt8) (requireCa : Bool) :
    Option (List UInt8) :=
  match extractEd25519Cert certDer requireCa with
  | none => none
  | some ext =>
    let tbsBytes := (certDer.drop ext.tbsOff).take ext.tbsLen
    let sigBytes := (certDer.drop ext.sigOff).take 64
    if ed25519VerifySpec trustedCaPk32 tbsBytes sigBytes then some ext.pub32 else none

def verifyChainRev : List (List UInt8) → List UInt8 → Option (List UInt8)
  | [], _ => none
  | [leaf], curPk => verifyEd25519CertDer leaf curPk false
  | ca :: rest, curPk =>
    match verifyEd25519CertDer ca curPk true with
    | none => none
    | some nextPk => verifyChainRev rest nextPk

/-- Verify a TLS 1.3 leaf-first certificate chain `[leaf, inter_1, ..., inter_k]` against
`trustedRootPk32` matching `bssl_x509_verify_peer_cert` (`Handshake.lean:139-203`):
requires `1 ≤ entries.length ≤ 16`, verifies every intermediate with `BasicConstraints CA:TRUE`,
and returns the authenticated 32-byte leaf Ed25519 public key. -/
def verifyEd25519CertChain (entries : List (List UInt8)) (trustedRootPk32 : List UInt8) :
    Option (List UInt8) :=
  if entries.isEmpty || entries.length > 16 then none
  else verifyChainRev entries.reverse trustedRootPk32

end

end LeanQbe.T.Examples.BoringSsl.Spec
