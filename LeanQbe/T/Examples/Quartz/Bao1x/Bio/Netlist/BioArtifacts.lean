/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Baochip-1x BIO Subsystem Public External Netlist Artifact Pins (`BioArtifacts`)

Tier-0 (`Init`-only, `<= std3`) artifact pins for the public Baochip-1x BIO (`bio_bdma`)
gate-level netlist (`bio-labeled-redacted.v`) and its four public companion files
(`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) from
`baochip/bio-sim` (`netlist` branch, commit `32150da23303706d1ef943f08e6ef62a278ff9c2`,
Apache-2.0).

The ~10.4 MB gate-level netlist and its companions are kept outside git to avoid repo bloat;
run `fetch_bio_netlist.sh` in this directory and set `BAOCHIP_BIO_NETLIST_DIR` to verify live
Tier-1 targets against the exact byte sizes and SHA-256 digests pinned here.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts

public section

/-- Cryptographically pinned external public artifact for the BIO subsystem. -/
structure BioArtifactPin where
  name : String
  byteSize : Nat
  sha256Hex : String
  isNetlist : Bool := false
  deriving DecidableEq, Repr

/-! ## 1. Environment Variable, Upstream Source, and File Names -/

/-- Environment variable pointing to the external directory containing `bio-labeled-redacted.v`
and its four companion files (populated by `fetch_bio_netlist.sh`). -/
@[expose] def bioEnvDirVar : String := "BAOCHIP_BIO_NETLIST_DIR"

/-- Upstream public GitHub repository hosting the BIO gate-level netlist (Apache-2.0). -/
@[expose] def bioUpstreamRepo : String := "https://github.com/baochip/bio-sim"

/-- Pinned upstream git commit SHA on `baochip/bio-sim` (`netlist` branch). -/
@[expose] def bioUpstreamCommit : String := "32150da23303706d1ef943f08e6ef62a278ff9c2"

/-- Repository-relative directory containing `fetch_bio_netlist.sh` and `README.md`. -/
@[expose] def bioNetlistRepoDirRelPath : String :=
  "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist"

/-- Canonical file name of the public BIO gate-level netlist. -/
@[expose] def bioNetlistFileName : String := "bio-labeled-redacted.v"

/-- Repository-relative fallback path for `bio-labeled-redacted.v` (untracked / gitignored). -/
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

@[expose] def bioNetlistSize : Nat := 10399630
@[expose] def bioNetlistSha256 : String :=
  "8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483"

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

/-- Pin entry for the public BIO gate-level netlist (`bio-labeled-redacted.v`). -/
@[expose] def bioNetlistPin : BioArtifactPin :=
  { name := bioNetlistFileName
  , byteSize := bioNetlistSize
  , sha256Hex := bioNetlistSha256
  , isNetlist := true }

/-- Pin entries for all four public BIO companion Verilog files. -/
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

/-- Complete list of all five external public BIO artifacts (netlist + 4 companions). -/
@[expose] def allBioArtifactPins : List BioArtifactPin :=
  bioNetlistPin :: bioCompanionPins

/-- Look up a public BIO companion pin by exact file name. -/
@[expose] def lookupBioCompanionPin (name : String) : Option BioArtifactPin :=
  bioCompanionPins.find? (fun p => p.name == name)

/-- Look up any pinned BIO artifact (netlist or companion) by exact file name. -/
@[expose] def lookupBioArtifactPin (name : String) : Option BioArtifactPin :=
  allBioArtifactPins.find? (fun p => p.name == name)

/-! ## 3. Digest & Uniqueness Predicates -/

/-- Check that `s` is a valid 64-character lowercase hexadecimal SHA-256 digest string. -/
@[expose] def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Check whether a list of strings contains no duplicates. -/
@[expose] def hasNoDups : List String → Bool
  | [] => true
  | x :: rest => if rest.contains x then false else hasNoDups rest

/-! ## 4. Kernel-Checked Sanity Theorems (`<= std3`) -/

theorem allBioArtifactPins_wellFormed :
    allBioArtifactPins.length = 5 ∧
    bioCompanionPins.length = 4 ∧
    hasNoDups (allBioArtifactPins.map (·.name)) = true ∧
    allBioArtifactPins.all (fun p => isHex64 p.sha256Hex && p.byteSize > 0) = true := by decide

theorem lookupBioCompanionPin_valid :
    (lookupBioCompanionPin stdcellsRtlFileName).isSome = true ∧
    (lookupBioCompanionPin mbdffFileName).isSome = true ∧
    (lookupBioCompanionPin ossReplacementsFileName).isSome = true ∧
    (lookupBioCompanionPin bioBdmaNetlistWrapperFileName).isSome = true ∧
    (lookupBioCompanionPin bioNetlistFileName).isNone = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
