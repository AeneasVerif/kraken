module

public import LeanQbeAttest
public import AttestToy
meta import LeanQbeAttest
meta import AttestToy

/-!
# End-to-End and Negative Tests for the Attestation Hook (`AttestTest`)

Everything runs through the test-only entry `runAttestedWith toyPins` on the toy unit, images
and procedures of `AttestToy`, with real machine code for the host architecture.

5. Positive tests: return values, kernel-checked postcondition proofs, two entry points sharing
   ONE cached mapping (single `Code.load`), a 1 MiB input (length-only domain check), a
   nondeterministic return, and a content-keyed second image.
6. Minting from a tactic, with and without asynchronous elaboration; `#print axioms` shows only
   `std3` and `_native_obs_unpinned` axioms (the test-only prefix); minted names are unique.
7. Negative tests, each with ZERO loads and ZERO executions (trapping image, load counter
   unchanged) and each rejected for the intended reason: `sorryAx` (realization proof and
   procedure proof), custom axiom, `@[implemented_by]` override, free variable (proof and
   procedure), metavariable, wrong `Realization` type (other unit, not a realization, not a
   procedure), unpinned semantics (another family), production pins absent, no pin for the
   host, `proc.fn ∉ real.exports`, out-of-domain input (default and custom domain), wrong
   architecture, image that is not a `CodeImage.ofNat` literal, staged bootstrap from an earlier
   observation axiom (procedure via `runAttestedWith`/`runExec` and realization).
8. Pin spoofing: this file declares its own constants named `LeanQbe.T.Amd64.Native.byteSem`
   and `LeanQbe.T.Arm64.Native.byteSem`. They pass every other gate, and the production
   `runAttested` rejects them because they do not come from the pinning modules.

The genuine pinned constants are covered by `AttestPinX64Test` and `AttestPinArm64Test`.
-/

set_option autoImplicit false

namespace AttestTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest

/-! ## 5. Positive Tests -/

open Lean Meta Elab in
-- Return values, kernel-checked proofs, and ONE mapping for two entry points.
run_meta do
  let good := host ``goodX64 ``goodArm64
  let n0 ← loadedImages
  -- Entry point 1 (`toy_id`, offset 0): the first call loads the image.
  let ty ← expectRc "len" 3 (mkConst ``toyLenProc) good #[bytes [1, 2, 3]]
  unless (← loadedImages) == n0 + 1 do throwError "len: expected exactly one load"
  -- The minted statement is about exactly the bytes that were passed.
  let want ← Term.TermElabM.run' <| Term.elabTerm
    (← `(toyLenProc.post (sizedInputs #[⟨3, 0x01030201⟩]) { rc := 3#64, outs := sizedOutputs #[] }))
    none
  unless ← isDefEq ty want do throwError "len: unexpected statement {ty}"
  -- Entry point 2 (`toy_seven`, offset 4) and entry point 3 (`toy_write`, offset 12) share ONE
  -- cached mapping; `toy_write` also exercises live scratch output-buffer readback (`outs`).
  discard <| expectRc "seven" 7 (mkConst ``toySevenProc) good #[]
  let wantBytes := bytes [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
  discard <| expectRc "write scratch[0]" 0x1122334455667788
    (mkConst ``toyWriteProc) good #[] #[wantBytes]
  discard <| expectRc "len again" 0 (mkConst ``toyLenProc) good #[bytes []]
  discard <| expectRc "imm" 0xdeadbeefcafef00d (mkConst ``toyImmProc) good #[]
  discard <| expectRc "scratchLen" 4096 (mkConst ``toyScrProc) good #[bytes [1], bytes [2, 3]]
  discard <| expectRc "custom dom" 2 (mkConst ``toyEvenProc) good #[bytes [5, 6]]
  unless (← loadedImages) == n0 + 1 do
    throwError "three entry points of one image must share one mapping"
  -- A 1 MiB input: the default domain is checked on lengths only (plain reduction of
  -- `nativeArenaDom` on this literal would decode it byte by byte in the kernel).
  discard <| expectRc "len 1M" 1048576 (mkConst ``toyLenProc) good
    #[⟨Array.replicate 1048576 0xff⟩]
  -- Nondeterministic return (the arena address): any value is a valid observation.
  let (resPtr, hp) ← runAttestedWith toyPins (mkConst ``toyPtrProc) good #[bytes [1, 2, 3]]
  let p := resPtr.rc
  unless p != 0 && p % 4096 == 0 do throwError "ptr: unexpected arena address {p}"
  Meta.check hp
  -- A different image is a different cache entry; using it again is a hit.
  let good2 := host ``good2X64 ``good2Arm64
  discard <| expectRc "seven (image 2)" 7 (mkConst ``toySevenProc) good2 #[]
  discard <| expectRc "len (image 2)" 1 (mkConst ``toyLenProc) good2 #[bytes [9]]
  unless (← loadedImages) == n0 + 2 do throwError "expected exactly two loads in total"
  logInfo "attest positive tests: PASS (11 attested calls, 3 entry points share 1 mapping, \
    live output-buffer readback verified, 2 images loaded in total)"

/-! ## 6. Minting from a Tactic, with and without Asynchronous Elaboration -/

set_option Elab.async true in
/-- Two observations (two entry points) minted inside ONE asynchronously elaborated proof. -/
theorem two_entries_async :
    toyLenProc.post (sizedInputs #[⟨3, 0x01030201⟩]) { rc := 3#64, outs := sizedOutputs #[] } ∧
      toySevenProc.post (sizedInputs #[]) { rc := 7#64, outs := sizedOutputs #[] } := by
  constructor
  · toy_attest toyLenProc [1, 2, 3]
  · toy_attest toySevenProc

set_option Elab.async false in
theorem seven_sync :
    toySevenProc.post (sizedInputs #[]) { rc := 7#64, outs := sizedOutputs #[] } := by
  toy_attest toySevenProc

set_option Elab.async true in
/-- End-to-end live output-buffer round-trip: native machine code writes `0x1122334455667788`
into scratch buffer `0`, the hook reads back the 8 bytes via `abi.outs`, encodes them as a
`SizedBytes` literal, and proves `toyWriteProc.post`. -/
theorem write_scratch_roundtrip :
    toyWriteProc.post (sizedInputs #[])
      { rc := 0x1122334455667788#64
        outs := sizedOutputs #[SizedBytes.mk 8 0x011122334455667788] } := by
  toy_attest toyWriteProc

/-- The minted output-buffer observation unfolds to concrete little-endian scratch bytes. -/
theorem write_scratch_bytes :
    sizedOutputs #[SizedBytes.mk 8 0x011122334455667788] =
      #[Int.toBytes 8 (0x1122334455667788#64).toInt] :=
  write_scratch_roundtrip.2

/-- The observation is usable: the postcondition unfolds to a plain statement. -/
theorem len_is_three : (3#64 : BitVec 64) = BitVec.ofNat 64 [(1 : UInt8), 2, 3].length := by
  have h : toyLenPost (sizedInputs #[⟨3, 0x01030201⟩])
      { rc := 3#64, outs := sizedOutputs #[] } := two_entries_async.1
  have hins : sizedInputs #[⟨3, 0x01030201⟩] = #[[1, 2, 3]] := by
    simp [sizedInputs, SizedBytes.toList, decodeBytesAux]
  rw [hins] at h
  exact h

/-- A wrong claim is not provable by observation. -/
example : True := by
  fail_if_success
    have : toySevenProc.post (sizedInputs #[]) { rc := 8#64, outs := sizedOutputs #[] } := by
      toy_attest toySevenProc
  trivial

/--
info: '_private.AttestTest.0.AttestTest.two_entries_async' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 two_entries_async._native_obs_unpinned_1_1,
 two_entries_async._native_obs_unpinned_1_2]
-/
#guard_msgs in
#print axioms two_entries_async

/--
info: '_private.AttestTest.0.AttestTest.seven_sync' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 seven_sync._native_obs_unpinned_1]
-/
#guard_msgs in
#print axioms seven_sync

open Lean Meta Elab in
-- Every theorem depends on `std3` and `_native_obs_unpinned` axioms only (never the production
-- prefix `_native_obs`); every successful call minted exactly one axiom, all distinct.
run_meta do
  let isObs (n : Name) : Bool := (n.toString.splitOn "_native_obs_unpinned").length > 1
  for thm in [``two_entries_async, ``seven_sync, ``write_scratch_roundtrip, ``write_scratch_bytes,
      ``len_is_three] do
    let axs ← collectAxioms thm
    unless axs.any isObs do throwError "{thm}: no observation axiom"
    for ax in axs do
      if isObs ax then
        let some ci := (← getEnv).find? ax | throwError "{ax}: missing axiom"
        unless ci.isAxiom && ci.type.getAppFn.isConstOf ``LeanQbe.T.Native.CodeImage.Returns do
          throwError "{ax}: expected narrowed CodeImage.Returns axiom, got {ci.type}"
      else unless Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  let minted := (← getEnv).constants.fold (init := (0 : Nat)) fun k n ci =>
    if ci.isAxiom && isObs n then k + 1 else k
  unless minted == 15 do throwError "expected 15 minted observation axioms, found {minted}"
  let production := (← getEnv).constants.fold (init := (0 : Nat)) fun k n _ =>
    if (n.toString.splitOn "_native_obs").length > 1 && !isObs n then k + 1 else k
  unless production == 0 do throwError "runAttestedWith minted under the production prefix"
  logInfo "attest tactic tests: PASS (minting under Elab.async true and false, live \
    output-buffer round-trip, axioms are std3 + _native_obs_unpinned only, 15 distinct axioms, \
    0 under _native_obs)"

/-! ## 7. Negative Tests: Zero Loads, Zero Executions -/

open Lean Meta Elab LeanQbe.Native in
run_meta do
  let n0 ← loadedImages
  let trap := host ``trapX64 ``trapArm64
  let trapImg := host ``trapImgX64 ``trapImgArm64
  let lenP := mkConst ``toyLenProc
  let one := #[bytes [1, 2, 3]]
  let exportsE := mkConst ``toyExports
  let liftTy := mkApp2 (mkConst ``LiftTy) trapImg exportsE
  let realOf (lift : Expr) : Expr := mkApp3 (mkConst ``realOfLift) trapImg exportsE lift
  let run (proc real : Expr) (ins : Array ByteArray) := runAttestedWith toyPins proc real ins
  let count ← IO.mkRef 0
  let expectReject := expectReject count
  -- `sorryAx` as the realization proof.
  expectReject "sorryAx (realization)" "sorryAx" <|
    run lenP (realOf (mkApp2 (mkConst ``sorryAx [Level.zero]) liftTy (mkConst ``Bool.false))) one
  -- `sorryAx` as the procedure's WP proof (a valid realization does not help).
  let lenParts := #[mkConst ``toyUnit, mkStrLit "toy_id", mkConst ``toyLenAbi,
    mkApp2 (mkConst ``nativeArenaDom) (mkConst ``toyLenAbi) (mkConst ``maxNativeArenaBytes),
    mkConst ``toyLenPost]
  let sorrySpec := mkApp2 (mkConst ``sorryAx [Level.zero])
    (mkAppN (mkConst ``QbeCallSpec) lenParts) (mkConst ``Bool.false)
  expectReject "sorryAx (procedure)" "sorryAx" <|
    run (mkAppN (mkConst ``NativeProc.mk) (lenParts.push sorrySpec)) trap one
  -- A custom axiom as the realization proof.
  withoutModifyingEnv do
    let fake := `AttestTest.fakeLift
    addDecl (.axiomDecl { name := fake, levelParams := [], type := liftTy, isUnsafe := false })
    expectReject "custom axiom" "disallowed axiom outside std3" <|
      run lenP (realOf (mkConst fake)) one
  -- `@[implemented_by]` split brain: the kernel sees the trap text, compiled code the good one.
  withoutModifyingEnv do
    let benign := `AttestTest.benignText
    let evil := `AttestTest.evilText
    for (name, value) in [(benign, host ``trapX64Text ``trapArm64Text),
        (evil, host ``goodX64Text ``goodArm64Text)] do
      addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Nat, value,
                           hints := .regular 0, safety := .safe })
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) benign evil))
    let arm := hostArch? == some .aarch64
    let real := mkApp6 (mkConst ``toyReal)
      (mkConst (if arm then ``NativeArch.aarch64 else ``NativeArch.x86_64)) (mkConst benign)
      (mkRawNatLit (if arm then 24 else 19)) (mkConst ``toyEntries) exportsE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    expectReject "implemented_by" "@[implemented_by" <| run lenP real one
  -- A local hypothesis as the realization proof, and as the procedure.
  withLocalDeclD `h liftTy fun h => expectReject "fvar proof" "(FVar)" <| run lenP (realOf h) one
  withLocalDeclD `P (mkConst ``NativeProc) fun P =>
    expectReject "fvar proc" "(FVar)" <| run P trap one
  -- An unassigned metavariable as the realization proof.
  expectReject "mvar" "(MVar)" <| run lenP (realOf (← mkFreshExprMVar liftTy)) one
  -- Wrong `Realization` type: other unit; not a realization; procedure is not a `NativeProc`.
  expectReject "other unit" "not defeq to expected type" <|
    run (mkConst ``toyOtherUnitProc) trap one
  expectReject "not a realization" "not defeq to expected type" <| run lenP lenP one
  expectReject "not a procedure" "not defeq to expected type" <| run trap trap one
  -- Unpinned semantics: a pin table naming another semantics.
  expectReject "unpinned (other semantics)" "not defeq to expected type" <|
    runAttestedWith (fun a => some (match a with
      | .x86_64 => ``otherSemX64 | .aarch64 => ``otherSemArm64)) lenP trap one
  -- The production pins do not exist in this environment yet (section 8 declares fakes).
  expectReject "production runAttested, pins absent" "is not the constant defined in module" <|
    runAttested lenP trap one
  -- No pinned semantics for the host.
  expectReject "no pin" "no pinned semantics" <| runAttestedWith (fun _ => none) lenP trap one
  -- `proc.fn ∉ real.exports`.
  expectReject "not exported" "not an export of the realization" <|
    run (mkConst ``toySevenProc) (host ``trapIdOnlyX64 ``trapIdOnlyArm64) #[]
  -- Out-of-domain input: default domain (no buffer for `.len 0`) and custom domain (odd length).
  expectReject "out of domain" "outside the procedure's domain" <| run lenP trap #[]
  expectReject "out of custom domain" "outside the procedure's domain" <|
    run (mkConst ``toyEvenProc) trap one
  -- Wrong architecture: a realization whose image is for the other architecture.
  expectReject "wrong arch" "not for the host architecture" <|
    runAttestedWith (fun a => some (match a with
      | .x86_64 => ``toySemArm64 | .aarch64 => ``toySemX64))
      lenP (nonHost ``trapX64 ``trapArm64) one
  -- Image whose text is not `decodeByteArray` of a literal.
  expectReject "raw image" "not `decodeByteArray` of a literal" <|
    run lenP (host ``rawX64 ``rawArm64) one
  -- Staged/chained bootstrap: proofs depending on an earlier minted observation axiom
  -- (`seven_sync._native_obs_unpinned_1`) must be rejected before loading or interpreting.
  let f0 ← loadedFlatModules
  withoutModifyingEnv do
    let hSeven := mkConst ``seven_sync
    let hSevenTy ← inferType hSeven
    let stagedSpec := `AttestTest.stagedBootSpec
    let specTy := mkAppN (mkConst ``QbeCallSpec) lenParts
    let specVal := mkApp (mkLambda `_ .default hSevenTy (mkConst ``toyLen_spec)) hSeven
    addDecl (.thmDecl { name := stagedSpec, levelParams := [], type := specTy, value := specVal })
    let stagedProc := mkAppN (mkConst ``NativeProc.mk) (lenParts.push (mkConst stagedSpec))
    expectReject "staged bootstrap (proc via runAttestedWith)" "disallowed axiom outside std3" <|
      run stagedProc trap one
    expectReject "staged bootstrap (proc via runExec)" "disallowed axiom outside std3" <|
      (fun (r, h) => (⟨r.rc, r.outputs⟩, h)) <$>
        runExec stagedProc one { policy := some .interpOnly }
    let stagedLift := `AttestTest.stagedBootLift
    let trapLift ← mkAppM ``Realization.lift #[trap]
    let liftVal := mkApp (mkLambda `_ .default hSevenTy trapLift) hSeven
    addDecl (.thmDecl { name := stagedLift, levelParams := [], type := liftTy, value := liftVal })
    expectReject "staged bootstrap (realization)" "disallowed axiom outside std3" <|
      run lenP (realOf (mkConst stagedLift)) one
  unless (← loadedFlatModules) == f0 do
    throwError "CRITICAL: a FlatModule was decoded by a rejected staged-bootstrap call"
  unless (← loadedImages) == n0 do throwError "CRITICAL: an image was loaded by a negative test"
  unless (← count.get) == 21 do throwError "expected 21 rejections, counted {← count.get}"
  logInfo "attest negative tests: PASS (21 calls rejected for the intended reason, 0 images \
    loaded, 0 executions)"

/-! ## 8. Pin Spoofing -/

/-- The attack: a caller-declared constant with the NAME of the x86-64 pinned `byteSem`. -/
public def _root_.LeanQbe.T.Amd64.Native.byteSem : NativeSem := toySemX64

/-- The same for AArch64. -/
public def _root_.LeanQbe.T.Arm64.Native.byteSem : NativeSem := toySemArm64

open Lean Meta Elab LeanQbe.Native in
run_meta do
  let lenP := mkConst ``toyLenProc
  let one := #[bytes [1, 2, 3]]
  unless (pinnedSems .x86_64).1 == ``LeanQbe.T.Amd64.Native.byteSem &&
      (pinnedSems .aarch64).1 == ``LeanQbe.T.Arm64.Native.byteSem do
    throwError "the spoofed constants do not have the pinned names"
  -- The fakes pass every OTHER gate: pinned by name alone they would run and mint.
  let (resSpoof, _) ← runAttestedWith (fun a => some (pinnedSems a).1) lenP
    (host ``goodX64 ``goodArm64) one
  let rc := resSpoof.rc
  unless rc == 3 do throwError "spoofed pin: expected 3, got {rc}"
  -- The production entry rejects them before anything is loaded.
  let count ← IO.mkRef 0
  for real in [host ``trapX64 ``trapArm64, host ``goodX64 ``goodArm64] do
    expectReject count "spoofed pin" "is not the constant defined in module" <|
      runAttested lenP real one
  logInfo "attest pin-spoof test: PASS (same-named constants declared in this file pass every \
    other gate and are rejected by runAttested, 0 images loaded)"

end AttestTest
