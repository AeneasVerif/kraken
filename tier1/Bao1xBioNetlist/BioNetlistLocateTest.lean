/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Bao1xBioNetlist.BioNetlistLocate
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
import LeanQbe.T.Examples.Crypto.Sha256.Spec
import LeanQbe.T.Examples.Cec.Netlist.Parser

/-!
# CI-Safe & Live Self-Test Executable for `BioNetlistLocate`

- **Always runs (CI-safe, placeholder-only):**
  1. Cross-checks `BioNetlistLocate.sha256Hex` against the 3 NIST FIPS 180-4 test vectors and
     Tier-0 `LeanQbe.T.Examples.Crypto.Sha256.sha256Digest`.
  2. Reads the checked-in placeholder `Bio/Netlist/bio_netlist_redacted.v` and asserts exact size
     (`293` B), SHA-256, `isPlaceholderBytes = true`, and rejection by both `parseDesign` and
     `parseModule` in `LeanQbe.T.Examples.Cec.Netlist.Parser` (never an empty design).
  3. Asserts fail-closed rejection on placeholder bytes, wrong size, wrong SHA-256, and unknown
     companion names.
  4. When `BAOCHIP_BIO_NETLIST_DIR` is unset, calls `readBioNetlist` directly and asserts it fails
     with an error mentioning `"placeholder"` and `"BAOCHIP_BIO_NETLIST_DIR"`.
- **Live mode (when `BAOCHIP_BIO_NETLIST_DIR` is set):**
  5. Calls `readBioNetlist (checkSha := true)` and `readBioCompanion` on all 4 non-public
     companions, asserting exact size and SHA-256 of all 5 external files.
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Cec.Netlist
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

private def checkPlaceholderAndParser : IO Unit := do
  let some phPath ← locateBioRepoAsset bioNetlistFileName
    | throw <| IO.userError s!"could not locate in-repo placeholder `{bioNetlistRepoRelPath}`"
  let phBytes ← IO.FS.readBinFile phPath
  assertTrue s!"placeholder size {phBytes.size} != {placeholderByteSize}"
    (phBytes.size == placeholderByteSize)
  assertTrue "isPlaceholderBytes on repo placeholder" (isPlaceholderBytes phBytes)
  let phSha := sha256Hex phBytes
  assertTrue s!"placeholder sha256 {phSha} != {placeholderSha256}" (phSha == placeholderSha256)
  let phStr := String.fromUTF8! phBytes
  assertTrue "placeholder string matches BioArtifacts.placeholderLine" (phStr == placeholderLine)
  match parseDesign phStr with
  | .ok d =>
    throw <| IO.userError <|
      s!"FAIL: Cec.Netlist.Parser.parseDesign silently accepted placeholder " ++
      s!"({d.modules.length} mods)"
  | .error e =>
    IO.println s!"OK: Cec.Netlist.Parser.parseDesign rejected placeholder: {e}"
  match parseModule phStr with
  | .ok m =>
    throw <| IO.userError <|
      s!"FAIL: Cec.Netlist.Parser.parseModule silently accepted placeholder " ++
      s!"(mod `{m.name}`)"
  | .error e =>
    IO.println s!"OK: Cec.Netlist.Parser.parseModule rejected placeholder: {e}"
  match validateBioNetlistBytes phPath.toString phBytes true with
  | .ok _ => throw <| IO.userError "FAIL: validateBioNetlistBytes accepted placeholder"
  | .error e =>
    assertTrue s!"placeholder error missing 'placeholder': {e}" (containsSubstr e "placeholder")
    assertTrue s!"placeholder error missing '{bioEnvDirVar}': {e}" (containsSubstr e bioEnvDirVar)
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
  IO.println "OK: placeholder, parser rejection, and negative validation checks passed"

public def main : IO Unit := do
  checkSha256Vectors
  checkPlaceholderAndParser
  match ← bioExternalDir with
  | none =>
    let mut gotErr : Option String := none
    try
      let _ ← readBioNetlist true
    catch e =>
      gotErr := some e.toString
    match gotErr with
    | none =>
      throw <| IO.userError "FAIL: readBioNetlist succeeded with only placeholder present"
    | some msg =>
      assertTrue s!"readBioNetlist error missing 'placeholder': {msg}"
        (containsSubstr msg "placeholder")
      assertTrue s!"readBioNetlist error missing '{bioEnvDirVar}': {msg}"
        (containsSubstr msg bioEnvDirVar)
      IO.println s!"OK [placeholder-only mode]: readBioNetlist failed closed: {msg}"
  | some dir =>
    let t0 ← IO.monoMsNow
    let nlBytes ← readBioNetlist true
    let t1 ← IO.monoMsNow
    assertTrue s!"live netlist size {nlBytes.size} != {bioNetlistSize}"
      (nlBytes.size == bioNetlistSize)
    assertTrue "live netlist is not placeholder" (!isPlaceholderBytes nlBytes)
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
