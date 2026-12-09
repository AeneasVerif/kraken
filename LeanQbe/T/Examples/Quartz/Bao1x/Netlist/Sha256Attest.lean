/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JitCecCore
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
public import LeanQbeAttest
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Lean
meta import LeanQbeAttest
meta import JitCecCore
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf

/-!
# Verified Native x86-64 SHA-256 Artifact Attestation (`Sha256Attest`)

Self-contained, `@[default_target]` verified native x86-64 SHA-256 attestation over LeanQbe's
proven `sha256HashProc` (`LeanQbe.T.Examples.Crypto.HmacHkdf.Cert.sha256HashProc` realized via
`@[native_realization] LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfReal`):

1. **Pure `<= std3` Helpers (`hexToBytes32`, `sha256Digest_eq_of_runExecPost`):**
   - Converts 64-character lowercase/uppercase hex digest strings into `List UInt8`.
   - Lifts `NativeProc.post sha256HashProc (sizedInputs #[msgSb]) obs` + 32-byte digest match
     directly to `sha256Digest msgSb.toList = expected` without ever decoding `msgSb` in Lean's
     kernel (scaling cleanly to multi-megabyte netlist files such as `9.3 MB`
     `vex-redacted-clean.v`).
2. **Reusable Fail-Closed Native-JIT Helper (`attestSha256File`):**
   - Dispatches `LeanQbe.Attest.runExec sha256HashProc #[bytes]` on verified x86-64 `hmacHkdfReal`,
     fails closed if `rc ≠ 1` or the 32-byte digest disagrees with `hexToBytes32 expectedHex`, and
     returns `(msgSbExpr, proofExpr)` proving
     `sha256Digest msgSb.toList = hexToBytes32 expectedHex`.
3. **Live In-Repo TCB Artifact Theorems (`loadedImages = 1`, `<= std3` + `1` `_native_obs` each):**
   - `tsmcSeqWrappers_sha256_verified` (`../Silicon/Cells/tsmc_seq_wrappers.v` vs
     `CellLibAudit.sha256_tsmcSeqWrappers`),
   - `tsmcSeqWrappersVendorSync_sha256_verified`
     (`../Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v` vs
     `CellLibAudit.sha256_tsmcSeqWrappersVendorSync`),
   - `stdCells51_sha256_verified` (`../Silicon/StdCells51.lean` vs
     `CellLibAudit.sha256_stdCells51Lean`).
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 50000000

namespace Sha256Attest

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit
open JitCecCore

/-! ## 1. Pure `<= std3` Hex Decoding & `sha256HashProc` Postcondition Bridge -/

@[expose] public section

/-- Decode a single ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`) into `0..15`. -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Decode a list of hexadecimal characters pairwise (big-endian nibble pairs) into bytes. -/
def hexCharsToBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (hexNibble hi * 16 + hexNibble lo) :: hexCharsToBytes rest
  | _ => []

/-- Convert a 64-character SHA-256 hexadecimal digest string into its 32-byte `List UInt8`. -/
def hexToBytes32 (hex : String) : List UInt8 :=
  hexCharsToBytes hex.toList

/-- Lift a verified `sha256HashProc` execution postcondition (`NativeProc.post sha256HashProc`)
and a kernel-checked 32-byte output match `outSb.toList = expected` directly to the pure
mathematical specification `sha256Digest msgSb.toList = expected` (`<= std3`, zero kernel decoding
of `msgSb`). -/
theorem sha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! :=
    hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

end

/-! ## 2. Reusable Fail-Closed Native-JIT Helper (`attestSha256File`) -/

meta section

private def byteToHex2 (b : UInt8) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

private def bytesToHex (ba : ByteArray) : String :=
  String.join (ba.toList.map byteToHex2)

private def destructSha256Post (hPost : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "attestSha256File: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs inArrE := insE.consumeMData
    | throwError "attestSha256File: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ inListE := inArrE.consumeMData
    | throwError "attestSha256File: expected array literal in inputs{indentExpr inArrE}"
  let msgSb := inListE.getArg! 1
  let_expr NativeObs.mk rcE outsE := obsE.consumeMData
    | throwError "attestSha256File: expected NativeObs.mk{indentExpr obsE}"
  let_expr sizedOutputs outArrE := outsE.consumeMData
    | throwError "attestSha256File: expected sizedOutputs{indentExpr outsE}"
  let_expr List.toArray _ outListE := outArrE.consumeMData
    | throwError "attestSha256File: expected array literal in outputs{indentExpr outArrE}"
  let outSb := outListE.getArg! 1
  return (msgSb, rcE, outSb)

private def hexNibbleMeta (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def hexCharsToBytesMeta : List Char → List UInt8
  | hi :: lo :: rest =>
      UInt8.ofNat (hexNibbleMeta hi * 16 + hexNibbleMeta lo) :: hexCharsToBytesMeta rest
  | _ => []

private def hexToBytes32Meta (hex : String) : List UInt8 :=
  hexCharsToBytesMeta hex.toList

/-- Execute verified x86-64 `sha256HashProc` (`NativeHmacHkdf.hmacHkdfReal`) live on raw `bytes`,
fail closed if `rc ≠ 1` or the 32-byte digest disagrees with `expectedHex`, and return
`(msgSbExpr, proofExpr)` where `proofExpr : sha256Digest msgSb.toList = hexToBytes32 expectedHex`.
-/
public def attestSha256File (thmName : Name) (bytes : ByteArray) (expectedHex : String)
    (cfg : ExecConfig := {}) : MetaM (Lean.Expr × Lean.Expr) := do
  unless expectedHex.length == 64 do
    throwError
      "attestSha256File ({thmName}): expected 64-char hex digest, got len={expectedHex.length}"
  let expectedBytes := hexToBytes32Meta expectedHex
  unless expectedBytes.length == 32 do
    throwError "attestSha256File ({thmName}): decoded expected digest length ≠ 32"
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[bytes] cfg
  unless res.rc == 1 do
    throwError "attestSha256File ({thmName}): sha256_hash returned rc={res.rc} (expected 1)"
  unless res.outputs.size == 1 do
    throwError "attestSha256File ({thmName}): expected 1 output buffer, got {res.outputs.size}"
  let gotBA := res.outputs[0]!
  unless gotBA.toList == expectedBytes do
    let msg := s!"attestSha256File ({thmName}): SHA-256 mismatch: got {bytesToHex gotBA}, " ++
      s!"expected {expectedHex}"
    throwError "{msg}"
  let (msgSb, rcE, outSb) ← destructSha256Post hPost
  let expectedE := mkApp (mkConst ``hexToBytes32) (mkStrLit expectedHex)
  let hOutTy ← mkEq (mkApp (mkConst ``SizedBytes.toList) outSb) expectedE
  let hOut := mkApp2 (mkConst ``id [.zero]) hOutTy (← mkEqRefl expectedE)
  let prf := mkApp6 (mkConst ``sha256Digest_eq_of_runExecPost)
    msgSb outSb rcE expectedE hPost hOut
  return (msgSb, prf)

private def locateSiliconFile (relPath : String) : IO String := do
  let cands :=
    [ s!"../Silicon/{relPath}"
    , s!"LeanQbe/T/Examples/Quartz/Bao1x/Silicon/{relPath}" ]
  for p in cands do
    if ← System.FilePath.pathExists p then return p
  throw <| IO.userError s!"Sha256Attest: could not locate Silicon/{relPath}"

private def declareAttestedSha256 (bytesDefName thmName : Name) (relPath : String)
    (expectedConstName : Name) (expectedHex : String) : MetaM Unit := do
  let path ← locateSiliconFile relPath
  let t0 ← IO.monoMsNow
  let bytes ← IO.FS.readBinFile path
  let tRead ← IO.monoMsNow
  let (msgSb, prf) ← attestSha256File thmName bytes expectedHex
  let tExec ← IO.monoMsNow
  addDecl <| .defnDecl
    { name := bytesDefName
    , levelParams := []
    , type := mkConst ``SizedBytes
    , value := msgSb
    , hints := .regular 0
    , safety := .safe }
  let thmTy ← mkEq
    (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesDefName)))
    (mkApp (mkConst ``hexToBytes32) (mkConst expectedConstName))
  addDecl <| .thmDecl
    { name := thmName
    , levelParams := []
    , type := thmTy
    , value := prf }
  IO.println <| s!"Sha256Attest OK [{thmName}]: {relPath} ({bytes.size} B, " ++
    s!"read={tRead - t0}ms, native_sha256={tExec - tRead}ms, digest={expectedHex.take 16}...)"

end

/-! ## 3. Live Native x86-64 SHA-256 Attestation of All 3 In-Repo TCB Artifacts -/

elab "attest_inrepo_tcb_sha256" : command => liftTermElabM do
  declareAttestedSha256
    `Sha256Attest.tsmcSeqWrappers_bytes
    `Sha256Attest.tsmcSeqWrappers_sha256_verified
    "Cells/tsmc_seq_wrappers.v"
    ``sha256_tsmcSeqWrappers
    sha256_tsmcSeqWrappers
  declareAttestedSha256
    `Sha256Attest.tsmcSeqWrappersVendorSync_bytes
    `Sha256Attest.tsmcSeqWrappersVendorSync_sha256_verified
    "Cells/tsmc_seq_wrappers_vendor_sync.v"
    ``sha256_tsmcSeqWrappersVendorSync
    sha256_tsmcSeqWrappersVendorSync
  declareAttestedSha256
    `Sha256Attest.stdCells51_bytes
    `Sha256Attest.stdCells51_sha256_verified
    "StdCells51.lean"
    ``sha256_stdCells51Lean
    sha256_stdCells51Lean

attest_inrepo_tcb_sha256

#print axioms sha256Digest_eq_of_runExecPost
#print axioms tsmcSeqWrappers_sha256_verified
#print axioms tsmcSeqWrappersVendorSync_sha256_verified
#print axioms stdCells51_sha256_verified

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 1 || (imgs == 0 && fms == 1) do
    throwError "Sha256Attest: expected 1 loaded image (hmacHkdf), got ({imgs},{fms})"
  auditStd3PlusNativeObs
    [ ``tsmcSeqWrappers_sha256_verified
    , ``tsmcSeqWrappersVendorSync_sha256_verified
    , ``stdCells51_sha256_verified ] 1
  IO.println <| s!"Sha256Attest AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "3_tcb_files_verified, strictly_std3_plus_obs=true"

end Sha256Attest
