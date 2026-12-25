/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Bao1xBioNetlist.BioNetlistLocate
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
import LeanQbe.T.Examples.Crypto.Sha256.Spec

/-!
# CI-Safe & Live Self-Test Executable for `BioNetlistLocate`

- **Always runs (CI-safe, no external netlist required):**
  1. Cross-checks `BioNetlistLocate.sha256Hex` against the 3 NIST FIPS 180-4 test vectors and
     Tier-0 `LeanQbe.T.Examples.Crypto.Sha256.sha256Digest`.
  2. Asserts fail-closed rejection on wrong size, wrong SHA-256, and unknown companion names.
  3. When `BAOCHIP_BIO_NETLIST_DIR` is unset (and no untracked local fallback exists), calls
     `readBioNetlist` directly and asserts it fails closed with an actionable error mentioning
     `"does not exist"`, `"fetch_bio_netlist.sh"`, and `"BAOCHIP_BIO_NETLIST_DIR"`.
- **Live mode (when `BAOCHIP_BIO_NETLIST_DIR` is set):**
  4. Calls `readBioNetlist (checkSha := true)` and `readBioCompanion` on all 4 public
     companions, asserting exact size and SHA-256 of all 5 external files.
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open BioNetlistLocate

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  unless cond do
    throw <| IO.userError s!"BioNetlistLocateTest FAILED: {label}"

private def checkSha256Vectors : IO Unit := do
  let vectors : List (String × String) :=
    [ ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    , ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    , ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
       "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") ]
  for (msg, expectedHex) in vectors do
    let ba := msg.toUTF8
    let gotHex := sha256Hex ba
    assertTrue s!"NIST vector `{msg}` got {gotHex} != {expectedHex}" (gotHex == expectedHex)
    let specBytes := LeanQbe.T.Examples.Crypto.Sha256.sha256Digest ba.toList
    let specHex := bytesToHex (ByteArray.mk specBytes.toArray)
    assertTrue s!"Spec agreement `{msg}` got {gotHex} != {specHex}" (gotHex == specHex)
  IO.println "OK: SHA-256 pure-Lean ByteArray implementation matches NIST FIPS 180-4 & Tier-0 spec"

private def checkNegativeValidation : IO Unit := do
  match validateBioNetlistBytes "synthetic-small" "module top; endmodule\n".toUTF8 true with
  | .ok _ => throw <| IO.userError "FAIL: validateBioNetlistBytes accepted wrong size"
  | .error e =>
    assertTrue s!"wrong-size error unexpected: {e}" (containsSubstr e "unexpected size")
  let fakeCompPin : BioArtifactPin :=
    { name := "synthetic.v", byteSize := 4, sha256Hex := bioNetlistSha256 }
  match validateBioCompanionBytes fakeCompPin "synthetic.v" "abcd".toUTF8 true with
  | .ok _ => throw <| IO.userError "FAIL: validateBioCompanionBytes accepted wrong sha256"
  | .error e =>
    assertTrue s!"wrong-sha error unexpected: {e}" (containsSubstr e "SHA-256 mismatch")
  let mut unknownRejected := false
  try
    let _ ← readBioCompanion "does_not_exist.v"
  catch e =>
    unknownRejected := containsSubstr e.toString "unknown BIO companion"
  assertTrue "readBioCompanion rejects unknown companion name" unknownRejected
  IO.println "OK: negative validation checks (size, SHA-256, unknown companion) passed"

public def main : IO Unit := do
  checkSha256Vectors
  checkNegativeValidation
  match ← bioExternalDir with
  | none =>
    let mut gotErr : Option String := none
    try
      let _ ← readBioNetlist true
    catch e =>
      gotErr := some e.toString
    match gotErr with
    | none =>
      throw <| IO.userError "FAIL: readBioNetlist succeeded without BAOCHIP_BIO_NETLIST_DIR"
    | some msg =>
      assertTrue s!"readBioNetlist error missing 'does not exist': {msg}"
        (containsSubstr msg "does not exist")
      assertTrue s!"readBioNetlist error missing 'fetch_bio_netlist.sh': {msg}"
        (containsSubstr msg "fetch_bio_netlist.sh")
      assertTrue s!"readBioNetlist error missing '{bioEnvDirVar}': {msg}"
        (containsSubstr msg bioEnvDirVar)
      IO.println s!"OK [CI mode]: readBioNetlist failed closed: {msg}"
  | some dir =>
    let t0 ← IO.monoMsNow
    let nlBytes ← readBioNetlist true
    let t1 ← IO.monoMsNow
    assertTrue s!"live netlist size {nlBytes.size} != {bioNetlistSize}"
      (nlBytes.size == bioNetlistSize)
    IO.println <| s!"OK [live mode]: {dir / bioNetlistFileName} " ++
      s!"({nlBytes.size} B, sha256={bioNetlistSha256.take 16}..., {t1 - t0}ms)"
    for pin in bioCompanionPins do
      let c0 ← IO.monoMsNow
      let cBytes ← readBioCompanion pin.name
      let c1 ← IO.monoMsNow
      assertTrue s!"companion {pin.name} size {cBytes.size} != {pin.byteSize}"
        (cBytes.size == pin.byteSize)
      IO.println <| s!"OK [live mode]: {dir / pin.name} " ++
        s!"({cBytes.size} B, sha256={pin.sha256Hex.take 16}..., {c1 - c0}ms)"
    IO.println "OK [live mode]: all 5 external BIO netlist files verified (size + SHA-256)"
