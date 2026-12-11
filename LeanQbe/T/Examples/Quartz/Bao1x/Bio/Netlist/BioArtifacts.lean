/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Baochip-1x BIO Subsystem Non-Public Netlist Artifact Pins (`BioArtifacts`)

Tier-0 (`Init`-only, `<= std3`) artifact pins and placeholder predicates for the Baochip-1x
BIO (`bio_bdma`) gate-level netlist and its four non-public companion files.

The real gate-level netlist (`bio_netlist_redacted.v`) and its four non-public companions
(`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) are never
committed to this repository. Instead, `bio_netlist_redacted.v` in this directory holds a
one-line Verilog-invalid placeholder (`placeholderLine`, 293 bytes), and live Tier-1 targets
locate the real artifacts via `BAOCHIP_BIO_NETLIST_DIR` and verify their sizes and SHA-256
digests against the pins recorded here.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts

public section

/-- Cryptographically pinned external non-public artifact for the BIO subsystem. -/
structure BioArtifactPin where
  name : String
  byteSize : Nat
  sha256Hex : String
  isNetlist : Bool := false
  deriving DecidableEq, Repr

/-! ## 1. Environment Variable, Relative Paths, and File Names -/

/-- Environment variable pointing to the external directory containing the real BIO netlist
and its four non-public companions. -/
@[expose] def bioEnvDirVar : String := "BAOCHIP_BIO_NETLIST_DIR"

/-- Repository-relative directory containing the in-repo placeholder and `README.md`. -/
@[expose] def bioNetlistRepoDirRelPath : String :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist"

/-- Canonical file name of the BIO gate-level netlist (external) and in-repo placeholder. -/
@[expose] def bioNetlistFileName : String := "bio_netlist_redacted.v"

/-- Repository-relative path of the in-repo one-line placeholder file. -/
@[expose] def bioNetlistRepoRelPath : String :=
  bioNetlistRepoDirRelPath ++ "/" ++ bioNetlistFileName

/-- Companion file: behavioural standard-cell models (`238` cell models). -/
@[expose] def stdcellsRtlFileName : String := "stdcells_rtl.v"

/-- Companion file: multi-bit flip-flop behavioural models. -/
@[expose] def mbdffFileName : String := "mbdff.v"

/-- Companion file: open-source bridge replacement models. -/
@[expose] def ossReplacementsFileName : String := "oss_replacements.v"

/-- Companion file: netlist integration wrapper around `bio_bdma`. -/
@[expose] def bioBdmaNetlistWrapperFileName : String := "bio_bdma_netlist_wrapper.v"

/-! ## 2. Pinned Byte Sizes and SHA-256 Digests -/

@[expose] def bioNetlistSize : Nat := 9992158
@[expose] def bioNetlistSha256 : String :=
  "1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef"

@[expose] def stdcellsRtlSize : Nat := 78181
@[expose] def stdcellsRtlSha256 : String :=
  "652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531"

@[expose] def mbdffSize : Nat := 4658
@[expose] def mbdffSha256 : String :=
  "a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff"

@[expose] def ossReplacementsSize : Nat := 11019
@[expose] def ossReplacementsSha256 : String :=
  "215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699"

@[expose] def bioBdmaNetlistWrapperSize : Nat := 78377
@[expose] def bioBdmaNetlistWrapperSha256 : String :=
  "b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c"

/-- Pin entry for the redacted BIO gate-level netlist itself. -/
@[expose] def bioNetlistPin : BioArtifactPin :=
  { name := bioNetlistFileName
  , byteSize := bioNetlistSize
  , sha256Hex := bioNetlistSha256
  , isNetlist := true }

/-- Pin entries for all four non-public BIO companion Verilog files. -/
@[expose] def bioCompanionPins : List BioArtifactPin :=
  [ { name := stdcellsRtlFileName
    , byteSize := stdcellsRtlSize
    , sha256Hex := stdcellsRtlSha256 }
  , { name := mbdffFileName
    , byteSize := mbdffSize
    , sha256Hex := mbdffSha256 }
  , { name := ossReplacementsFileName
    , byteSize := ossReplacementsSize
    , sha256Hex := ossReplacementsSha256 }
  , { name := bioBdmaNetlistWrapperFileName
    , byteSize := bioBdmaNetlistWrapperSize
    , sha256Hex := bioBdmaNetlistWrapperSha256 } ]

/-- Complete list of all five external non-public BIO artifacts (netlist + 4 companions). -/
@[expose] def allBioArtifactPins : List BioArtifactPin :=
  bioNetlistPin :: bioCompanionPins

/-- Look up a non-public BIO companion pin by exact file name. -/
@[expose] def lookupBioCompanionPin (name : String) : Option BioArtifactPin :=
  bioCompanionPins.find? (fun p => p.name == name)

/-- Look up any pinned BIO artifact (netlist or companion) by exact file name. -/
@[expose] def lookupBioArtifactPin (name : String) : Option BioArtifactPin :=
  allBioArtifactPins.find? (fun p => p.name == name)

/-! ## 3. Placeholder Constants and Detection Predicates -/

/-- Mandatory prefix of the in-repo one-line placeholder file. -/
@[expose] def placeholderPrefix : String := "PLACEHOLDER_REPLACE_ME"

/-- Exact ASCII bytes of `placeholderPrefix` (kernel-reducible, no opaque `toUTF8`). -/
@[expose] def placeholderPrefixBytes : List UInt8 :=
  placeholderPrefix.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Convert an ASCII string to a `ByteArray` in a kernel-reducible way. -/
@[expose] def asciiBytes (s : String) : ByteArray :=
  ByteArray.mk (s.toList.map (fun c => UInt8.ofNat c.toNat)).toArray

/-- Exact expected content of the checked-in one-line placeholder (`293` bytes, 1 line). -/
@[expose] def placeholderLine : String :=
  "PLACEHOLDER_REPLACE_ME: this is NOT the BIO netlist. " ++
  "Replace this file with the real bio_netlist_redacted.v " ++
  "(9992158 bytes, sha256 " ++
  "1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef) " ++
  "or set BAOCHIP_BIO_NETLIST_DIR; see README.md in this directory. " ++
  "NEVER commit the real netlist.\n"

/-- Exact byte size of `placeholderLine`. -/
@[expose] def placeholderByteSize : Nat := 293

/-- Exact SHA-256 digest of `placeholderLine`. -/
@[expose] def placeholderSha256 : String :=
  "855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad"

/-- Check that `s` is a valid 64-character lowercase hexadecimal SHA-256 digest string. -/
@[expose] def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Check whether a list of strings contains no duplicates. -/
@[expose] def hasNoDups : List String → Bool
  | [] => true
  | x :: rest => if rest.contains x then false else hasNoDups rest

/-- Character-list prefix check (kernel-reducible). -/
@[expose] def hasCharPrefix : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => p == c && hasCharPrefix ps cs

/-- Predicate holding iff string `s` begins with `placeholderPrefix`. -/
@[expose] def isPlaceholderString (s : String) : Bool :=
  hasCharPrefix placeholderPrefix.toList s.toList

/-- Byte-level prefix check for `placeholderPrefix` (total on arbitrary binary `ByteArray`s,
avoiding UTF-8 decoding and inspecting only the first `22` bytes). -/
@[expose] def hasBytePrefixAux (bs : ByteArray) : Nat → List UInt8 → Bool
  | _, [] => true
  | idx, b :: rest =>
    if h : idx < bs.size then
      bs[idx] == b && hasBytePrefixAux bs (idx + 1) rest
    else
      false

/-- Predicate holding iff raw `ByteArray` `bs` begins with the ASCII bytes of
`placeholderPrefix`. -/
@[expose] def isPlaceholderBytes (bs : ByteArray) : Bool :=
  hasBytePrefixAux bs 0 placeholderPrefixBytes

/-! ## 4. Kernel-Checked Sanity Theorems (`<= std3`) -/

set_option maxRecDepth 2048 in
theorem placeholderLine_byteSize :
    placeholderLine.length = placeholderByteSize ∧
    placeholderLine.toList.all (fun c => c.toNat < 128) = true := by decide

theorem isPlaceholderString_placeholderLine :
    isPlaceholderString placeholderLine = true := by decide

set_option maxRecDepth 2048 in
theorem isPlaceholderBytes_placeholderLine :
    isPlaceholderBytes (asciiBytes placeholderLine) = true := by decide

theorem isPlaceholderString_yosysHeader_false :
    isPlaceholderString "/* Generated by Yosys 0.9 (git sha1 1979e0b) */" = false := by decide

theorem isPlaceholderBytes_yosysHeader_false :
    isPlaceholderBytes (asciiBytes "/* Generated by Yosys 0.9 (git sha1 1979e0b) */") = false := by
  decide

theorem isPlaceholderBytes_empty_false :
    isPlaceholderBytes ByteArray.empty = false := by decide

theorem allBioArtifactPins_wellFormed :
    allBioArtifactPins.length = 5 ∧
    bioCompanionPins.length = 4 ∧
    hasNoDups (allBioArtifactPins.map (·.name)) = true ∧
    allBioArtifactPins.all (fun p => isHex64 p.sha256Hex && p.byteSize > 0) = true ∧
    isHex64 placeholderSha256 = true := by decide

theorem lookupBioCompanionPin_valid :
    (lookupBioCompanionPin stdcellsRtlFileName).isSome = true ∧
    (lookupBioCompanionPin mbdffFileName).isSome = true ∧
    (lookupBioCompanionPin ossReplacementsFileName).isSome = true ∧
    (lookupBioCompanionPin bioBdmaNetlistWrapperFileName).isSome = true ∧
    (lookupBioCompanionPin bioNetlistFileName).isNone = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
